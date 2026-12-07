package mockmesh_test

import (
	"context"
	"errors"
	"net"
	"path/filepath"
	"slices"
	"strconv"
	"strings"
	"sync"
	"sync/atomic"
	"testing"
	"time"

	"google.golang.org/grpc"
	"google.golang.org/grpc/codes"
	"google.golang.org/grpc/credentials/insecure"
	"google.golang.org/grpc/status"
	"google.golang.org/protobuf/proto"

	"retrocomp.network/coord/dnsync"
	"retrocomp.network/coord/store"
	"retrocomp.network/endpoint/db"
	"retrocomp.network/endpoint/pqdaemon"
	"retrocomp.network/endpoint/syncer"
	"retrocomp.network/endpoint/wireguard"
	rcnpb "retrocomp.network/librcn-api"
	rcndns "retrocomp.network/pkg/dns"
	"retrocomp.network/pkg/keytable"
	"retrocomp.network/pkg/pqpsk"
	"retrocomp.network/relay"
	"retrocomp.network/testing/mockmesh"
)

type epMonoClock struct {
	mu      sync.RWMutex
	elapsed time.Duration
}

func (c *epMonoClock) Now() time.Duration {
	c.mu.RLock()
	defer c.mu.RUnlock()
	return c.elapsed
}

func (c *epMonoClock) Advance(d time.Duration) {
	c.mu.Lock()
	defer c.mu.Unlock()
	c.elapsed += d
}

type epFailureNode struct {
	nodeID        uint64
	mgmtIP        uint32
	dbPath        string
	wgPub         [keytable.WGKeySize]byte
	mlkemKP       *pqpsk.KeyPair
	udpConn       net.PacketConn
	udpHost       string
	udpPort       uint32
	db            *db.Database
	backend       *wireguard.MemoryBackend
	syncer        *syncer.Syncer
	daemon        *pqdaemon.Daemon
	registerCalls atomic.Int64

	stopOnce sync.Once
	cancel   context.CancelFunc
	wg       sync.WaitGroup
}

func (e *epFailureNode) stop(t *testing.T, name string) {
	t.Helper()
	e.stopOnce.Do(func() {
		if e.cancel != nil {
			e.cancel()
		}
		if e.udpConn != nil {
			if err := e.udpConn.Close(); err != nil && !errors.Is(err, net.ErrClosed) {
				t.Errorf("udpConn(%s).Close() error: %v", name, err)
			}
		}
		e.wg.Wait()
		if e.db != nil {
			if err := e.db.Close(); err != nil {
				t.Errorf("db(%s).Close() error: %v", name, err)
			}
		}
	})
}

type epNodeOptions struct {
	name            string
	nodeID          uint64
	mgmtIP          uint32
	dbPath          string
	existingWGPub   [keytable.WGKeySize]byte
	coordClient     rcnpb.CoordinationClient
	verifier        *keytable.Verifier
	nowFn           func() time.Time
	monoNowFn       func() time.Duration
	autoRegMLKEM    bool
	startRuntimeNow bool
}

func newEndpointFailureNode(t *testing.T, parentCtx context.Context, opts epNodeOptions) *epFailureNode {
	t.Helper()

	database, err := db.New(opts.dbPath)
	if err != nil {
		t.Fatalf("db.New(%s) error: %v", opts.name, err)
	}
	mlkemKP, err := wireguard.EnsureMLKEMKeyPair(database)
	if err != nil {
		_ = database.Close() // Best-effort cleanup on setup failure.
		t.Fatalf("EnsureMLKEMKeyPair(%s) error: %v", opts.name, err)
	}
	backend := wireguard.NewMemoryBackend()
	wgPub := opts.existingWGPub
	if wgPub == ([keytable.WGKeySize]byte{}) {
		wgPub, err = backend.EnsureKeyPair()
		if err != nil {
			_ = database.Close() // Best-effort cleanup on setup failure.
			t.Fatalf("EnsureKeyPair(%s) error: %v", opts.name, err)
		}
	}

	udpConn, err := net.ListenPacket("udp4", "127.0.0.1:0")
	if err != nil {
		_ = database.Close() // Best-effort cleanup on setup failure.
		t.Fatalf("ListenPacket(%s) error: %v", opts.name, err)
	}
	udpAddr := udpConn.LocalAddr().(*net.UDPAddr)

	directResolver := func(peer *rcnpb.PeerRecord) string {
		if peer == nil || len(peer.UnderlayEndpoints) == 0 {
			return ""
		}
		u := peer.UnderlayEndpoints[0]
		if u == nil || u.Host == "" || u.Port == 0 {
			return ""
		}
		return net.JoinHostPort(u.Host, strconv.FormatUint(uint64(u.Port), 10))
	}

	var (
		s   *syncer.Syncer
		pqd *pqdaemon.Daemon
	)
	pqd, err = pqdaemon.New(pqdaemon.Config{
		SelfWGPub:                    wgPub,
		AllowInsecureUnauthenticated: true,
		SelfMLKEM:                    mlkemKP,
		RotateInterval:               10 * time.Second,
		Now:                          opts.nowFn,
		AddrResolver:                 directResolver,
		OnPSKUpdated: func(peerWGPub [32]byte, psk [32]byte) {
			// Best-effort sync; SetPeerPSK fails closed on revoked/expired peers.
			_ = s.SetPeerPSK(peerWGPub, psk)
		},
	})
	if err != nil {
		_ = udpConn.Close()  // Best-effort cleanup on setup failure.
		_ = database.Close() // Best-effort cleanup on setup failure.
		t.Fatalf("pqdaemon.New(%s) error: %v", opts.name, err)
	}

	syncCfg := syncer.Config{
		Client:           opts.coordClient,
		Verifier:         opts.verifier,
		Backend:          backend,
		DB:               database,
		SelfPubKey:       wgPub,
		Now:              opts.nowFn,
		MonoNow:          opts.monoNowFn,
		WatchdogInterval: 20 * time.Millisecond,
		BackoffBase:      20 * time.Millisecond,
		BackoffMax:       50 * time.Millisecond,
		OnKeyTableApplied: func(kt *rcnpb.KeyTable) {
			// KeyTable already validated by syncer.
			_ = pqd.UpdateKeyTable(kt)
		},
		OnLeaseExpired: func() {
			pqd.PurgeAll()
		},
	}
	if opts.autoRegMLKEM {
		syncCfg.SelfMLKEM = mlkemKP
	}
	s, err = syncer.New(syncCfg)
	if err != nil {
		_ = udpConn.Close()  // Best-effort cleanup on setup failure.
		_ = database.Close() // Best-effort cleanup on setup failure.
		t.Fatalf("syncer.New(%s) error: %v", opts.name, err)
	}

	ep := &epFailureNode{
		nodeID:  opts.nodeID,
		mgmtIP:  opts.mgmtIP,
		dbPath:  opts.dbPath,
		wgPub:   wgPub,
		mlkemKP: mlkemKP,
		udpConn: udpConn,
		udpHost: udpAddr.IP.String(),
		udpPort: uint32(udpAddr.Port),
		db:      database,
		backend: backend,
		syncer:  s,
		daemon:  pqd,
	}

	if opts.startRuntimeNow {
		ep.startRuntime(parentCtx)
	}

	t.Cleanup(func() {
		ep.stop(t, opts.name)
	})
	return ep
}

func (e *epFailureNode) startRuntime(parentCtx context.Context) {
	epCtx, epCancel := context.WithCancel(parentCtx)
	e.cancel = epCancel
	e.wg.Add(2)
	go func() {
		defer e.wg.Done()
		_ = e.syncer.Run(epCtx) // Exits with context.Canceled on epCancel.
	}()
	go func() {
		defer e.wg.Done()
		_ = e.daemon.Serve(epCtx, e.udpConn) // Exits with context.Canceled on epCancel.
	}()
}

func waitForMatchingEPPSK(
	t *testing.T,
	epA, epB *epFailureNode,
	exclude [pqpsk.PSKSize]byte,
	timeout time.Duration,
) [pqpsk.PSKSize]byte {
	t.Helper()

	epA.daemon.RotateOnce(epA.udpConn)
	epB.daemon.RotateOnce(epB.udpConn)

	deadline := time.Now().Add(timeout)
	for time.Now().Before(deadline) {
		peerBOnA, okA := epA.backend.PeerByKey(epB.wgPub)
		peerAOnB, okB := epB.backend.PeerByKey(epA.wgPub)
		if okA && okB &&
			peerBOnA.HasPresharedKey() &&
			peerBOnA.PresharedKey == peerAOnB.PresharedKey &&
			peerBOnA.PresharedKey != exclude {
			return peerBOnA.PresharedKey
		}
		time.Sleep(10 * time.Millisecond)
	}
	t.Fatalf("timed out waiting for fresh matching ML-KEM-1024 PresharedKey between node %d and node %d", epA.nodeID, epB.nodeID)
	return [pqpsk.PSKSize]byte{}
}

func startEndpointDNS(t *testing.T, parentCtx context.Context, name string, cfg rcndns.Config) (*rcndns.Server, string, func()) {
	t.Helper()

	pc, err := net.ListenPacket("udp4", "127.0.0.1:0")
	if err != nil {
		t.Fatalf("ListenPacket(%s) error: %v", name, err)
	}
	srv := rcndns.NewServer(cfg)
	srvCtx, srvCancel := context.WithCancel(parentCtx)
	var wg sync.WaitGroup
	wg.Add(1)
	go func() {
		defer wg.Done()
		_ = srv.Serve(srvCtx, pc) // Exits cleanly on srvCancel/Close.
	}()

	var stopOnce sync.Once
	stop := func() {
		stopOnce.Do(func() {
			srvCancel()
			if err := pc.Close(); err != nil && !errors.Is(err, net.ErrClosed) {
				t.Errorf("dns(%s).Close() error: %v", name, err)
			}
			wg.Wait()
		})
	}
	t.Cleanup(stop)
	return srv, pc.LocalAddr().String(), stop
}

func startFailureSimCoord(
	t *testing.T,
	tmpDir, keyID string,
	leaseTTL time.Duration,
	clk *fullStackClock,
) (*restartableSQLiteCoord, *keytable.Verifier, *grpc.ClientConn) {
	t.Helper()

	signerPath := filepath.Join(tmpDir, keyID+".json")
	signer, err := keytable.GenerateSignerV1(keyID)
	if err != nil {
		t.Fatalf("GenerateSignerV1(%q) error: %v", keyID, err)
	}
	if err := keytable.SaveSignerV1(signerPath, signer); err != nil {
		t.Fatalf("SaveSignerV1(%q) error: %v", keyID, err)
	}
	verifier, err := keytable.NewVerifier(rcnpb.CryptoSuiteVersion_CRYPTO_SUITE_VERSION_V1, signer.PublicKeyV1())
	if err != nil {
		t.Fatalf("NewVerifier(%q) error: %v", keyID, err)
	}

	coord := &restartableSQLiteCoord{
		t:          t,
		dbPath:     filepath.Join(tmpDir, keyID+".sqlite"),
		signerPath: signerPath,
		leaseTTL:   leaseTTL,
		clock:      clk,
	}
	coord.start()
	t.Cleanup(coord.stop)

	conn, err := grpc.NewClient(
		"passthrough:///bufnet",
		grpc.WithContextDialer(coord.dial),
		grpc.WithTransportCredentials(insecure.NewCredentials()),
	)
	if err != nil {
		t.Fatalf("grpc.NewClient() error: %v", err)
	}
	t.Cleanup(func() {
		if err := conn.Close(); err != nil {
			t.Errorf("grpcConn.Close() error: %v", err)
		}
	})
	return coord, verifier, conn
}

func dialPerNodeCoordClient(
	t *testing.T,
	coord *restartableSQLiteCoord,
	nodeID uint64,
	registerCounter *atomic.Int64,
) rcnpb.CoordinationClient {
	t.Helper()

	conn, err := grpc.NewClient(
		"passthrough:///bufnet",
		grpc.WithContextDialer(coord.dial),
		grpc.WithTransportCredentials(insecure.NewCredentials()),
		grpc.WithUnaryInterceptor(func(
			callCtx context.Context,
			method string,
			req, reply any,
			cc *grpc.ClientConn,
			invoker grpc.UnaryInvoker,
			opts ...grpc.CallOption,
		) error {
			if registerCounter != nil && strings.HasSuffix(method, "/RegisterMLKEMKey") {
				registerCounter.Add(1)
			}
			return invoker(mockmesh.WithNodeAuth(callCtx, nodeID), method, req, reply, cc, opts...)
		}),
	)
	if err != nil {
		t.Fatalf("grpc.NewClient(node %d) error: %v", nodeID, err)
	}
	t.Cleanup(func() {
		if err := conn.Close(); err != nil {
			t.Errorf("grpcConn(node %d).Close() error: %v", nodeID, err)
		}
	})
	return rcnpb.NewCoordinationClient(conn)
}

func startBlindRelayWithFilter(
	t *testing.T,
	parentCtx context.Context,
	coordClient rcnpb.CoordinationClient,
	verifier *keytable.Verifier,
	nowFn func() time.Time,
) (*relay.KeyTableFilter, *relay.Server, string) {
	t.Helper()

	filter, err := relay.NewKeyTableFilter(verifier, nowFn)
	if err != nil {
		t.Fatalf("relay.NewKeyTableFilter() error: %v", err)
	}
	srv, err := relay.NewServer(relay.Config{
		PeerTTL:   2 * time.Minute,
		AllowPeer: filter.AllowPeer,
		Now:       nowFn,
	})
	if err != nil {
		t.Fatalf("relay.NewServer() error: %v", err)
	}
	pc, err := net.ListenPacket("udp4", "127.0.0.1:0")
	if err != nil {
		t.Fatalf("ListenPacket(relay) error: %v", err)
	}

	relayCtx, cancelRelay := context.WithCancel(parentCtx)
	var wg sync.WaitGroup
	wg.Add(2)
	go func() {
		defer wg.Done()
		_ = filter.Watch(relayCtx, coordClient) // Exits with context.Canceled on cancelRelay.
	}()
	go func() {
		defer wg.Done()
		_ = srv.Serve(relayCtx, pc) // Exits with context.Canceled on cancelRelay.
	}()

	t.Cleanup(func() {
		cancelRelay()
		if err := pc.Close(); err != nil && !errors.Is(err, net.ErrClosed) {
			t.Errorf("relayUDP.Close() error: %v", err)
		}
		wg.Wait()
	})
	return filter, srv, pc.LocalAddr().String()
}

func signedTableEpoch(t *testing.T, skt *rcnpb.SignedKeyTable) uint64 {
	t.Helper()
	var kt rcnpb.KeyTable
	if err := proto.Unmarshal(skt.GetCanonicalPayload(), &kt); err != nil {
		t.Fatalf("proto.Unmarshal(SignedKeyTable) error: %v", err)
	}
	return kt.Epoch
}

// validateWireGuardCryptokeyPacket enforces the exact WireGuard cryptokey-routing
// checks applied by ep's reconciled MemoryBackend: unexpired lease, matching
// receiver key, active peer presence, and source IP membership in AllowedIPs.
func validateWireGuardCryptokeyPacket(ep *epFailureNode, pkt *mockmesh.DataPacket) error {
	if ep.syncer.Status().LeaseExpired {
		return mockmesh.ErrLeaseExpired
	}
	if pkt.ReceiverPubKey != ep.wgPub {
		return mockmesh.ErrRecipientMismatch
	}
	peerCfg, ok := ep.backend.PeerByKey(pkt.SenderPubKey)
	if !ok {
		return mockmesh.ErrUnknownPeer
	}
	if !slices.Contains(peerCfg.AllowedIPs, pkt.SrcIP) {
		return mockmesh.ErrSourceNotAllowed
	}
	return nil
}

func TestEndpointFailure_CrashIsolationAndRebootAntiRollback(t *testing.T) {
	t.Parallel()

	ctx, cancel := context.WithTimeout(t.Context(), 20*time.Second)
	defer cancel()

	const leaseTTL = 24 * time.Hour
	tmpDir := t.TempDir()
	clk := &fullStackClock{now: time.Unix(1_700_000_000, 0).UTC()}

	coord, verifier, grpcConn := startFailureSimCoord(t, tmpDir, "ep-crash-coord-v1", leaseTTL, clk)
	coordClient := rcnpb.NewCoordinationClient(grpcConn)

	mgmtA := keytable.IPv4(10, 253, 90, 1)
	mgmtB := keytable.IPv4(10, 253, 90, 2)
	mgmtC := keytable.IPv4(10, 253, 90, 3)

	epA := newEndpointFailureNode(t, ctx, epNodeOptions{
		name:            "crash-a",
		nodeID:          1,
		mgmtIP:          mgmtA,
		dbPath:          filepath.Join(tmpDir, "ep-crash-a.db"),
		coordClient:     coordClient,
		verifier:        verifier,
		nowFn:           clk.Now,
		startRuntimeNow: true,
	})
	epB := newEndpointFailureNode(t, ctx, epNodeOptions{
		name:            "crash-b",
		nodeID:          2,
		mgmtIP:          mgmtB,
		dbPath:          filepath.Join(tmpDir, "ep-crash-b.db"),
		coordClient:     coordClient,
		verifier:        verifier,
		nowFn:           clk.Now,
		startRuntimeNow: true,
	})
	dbPathC := filepath.Join(tmpDir, "ep-crash-c.db")
	epC := newEndpointFailureNode(t, ctx, epNodeOptions{
		name:            "crash-c",
		nodeID:          3,
		mgmtIP:          mgmtC,
		dbPath:          dbPathC,
		coordClient:     coordClient,
		verifier:        verifier,
		nowFn:           clk.Now,
		startRuntimeNow: true,
	})

	// Central RCN DNS + delegated Endpoint DNS for Node A and Node C.
	centralZone := rcndns.NewCentralRCNZone()
	_, centralAddr, _ := startEndpointDNS(t, ctx, "central-dns", rcndns.Config{
		Zone:           centralZone,
		ForwardTimeout: 250 * time.Millisecond,
	})
	charlieClientIP := keytable.IPv4(10, 128, 90, 3)
	charlieZone := rcndns.NewZoneStore("charlie.user.i.retrocomp.network.")
	charlieZone.SetRecords("amiga.charlie.user.i.retrocomp.network.", rcndns.TypeA, []rcndns.Record{
		rcndns.ARecord("amiga.charlie.user.i.retrocomp.network.", 60, charlieClientIP),
	})
	_, charlieDNSAddr, stopCharlieDNS := startEndpointDNS(t, ctx, "node-c-dns", rcndns.Config{
		Zone:           charlieZone,
		UpstreamAddr:   centralAddr,
		ForwardTimeout: 500 * time.Millisecond,
	})
	aliceZone := rcndns.NewZoneStore("alice.user.i.retrocomp.network.")
	_, aliceDNSAddr, _ := startEndpointDNS(t, ctx, "node-a-dns", rcndns.Config{
		Zone:           aliceZone,
		UpstreamAddr:   centralAddr,
		ForwardTimeout: 500 * time.Millisecond,
	})

	dnsSyncer, err := dnsync.New(dnsync.Config{
		Store: coord.Store(),
		Zone:  centralZone,
		AddrResolver: func(peer *rcnpb.PeerRecord) string {
			switch peer.Username {
			case "charlie":
				return charlieDNSAddr
			case "alice":
				return aliceDNSAddr
			default:
				return ""
			}
		},
	})
	if err != nil {
		t.Fatalf("dnsync.New() error: %v", err)
	}
	dnsSyncCtx, cancelDNSSync := context.WithCancel(ctx)
	dnsSyncDone := make(chan struct{})
	go func() {
		defer close(dnsSyncDone)
		_ = dnsSyncer.Run(dnsSyncCtx) // Exits cleanly on cancelDNSSync.
	}()
	t.Cleanup(func() {
		cancelDNSSync()
		<-dnsSyncDone
	})

	// Enroll A, B, C with real UDP underlays and ML-KEM keys, plus username delegation for C.
	enrollAll := func(ep *epFailureNode, username string) *rcnpb.SignedKeyTable {
		if _, err := coord.Store().EnrollNode(ep.nodeID, ep.wgPub, ep.mgmtIP, []*rcnpb.UnderlayEndpoint{{Host: ep.udpHost, Port: ep.udpPort}}, "us-east"); err != nil {
			t.Fatalf("EnrollNode(%d) error: %v", ep.nodeID, err)
		}
		if _, err := coord.Store().SetMLKEMCommitment(ep.nodeID, ep.mlkemKP.CommitmentSHA256()); err != nil {
			t.Fatalf("SetMLKEMCommitment(%d) error: %v", ep.nodeID, err)
		}
		skt, err := coord.Store().RegisterMLKEMKey(ep.nodeID, ep.mlkemKP.EncapsulationKeyBytes())
		if err != nil {
			t.Fatalf("RegisterMLKEMKey(%d) error: %v", ep.nodeID, err)
		}
		if username != "" {
			skt, err = coord.Store().SetUsername(ep.nodeID, username)
			if err != nil {
				t.Fatalf("SetUsername(%d, %q) error: %v", ep.nodeID, username, err)
			}
		}
		return skt
	}

	olderTable := enrollAll(epA, "alice")
	_ = enrollAll(epB, "")
	persistedTable := enrollAll(epC, "charlie")

	persistedEpoch := signedTableEpoch(t, persistedTable)
	if err := epA.syncer.WaitForEpoch(ctx, persistedEpoch); err != nil {
		t.Fatalf("epA.syncer.WaitForEpoch(%d) error: %v", persistedEpoch, err)
	}
	if err := epB.syncer.WaitForEpoch(ctx, persistedEpoch); err != nil {
		t.Fatalf("epB.syncer.WaitForEpoch(%d) error: %v", persistedEpoch, err)
	}
	if err := epC.syncer.WaitForEpoch(ctx, persistedEpoch); err != nil {
		t.Fatalf("epC.syncer.WaitForEpoch(%d) error: %v", persistedEpoch, err)
	}

	// Verify baseline: A <-> B live PQ PSK, A <-> C live PQ PSK, and delegated DNS for C works.
	pskAB1 := waitForMatchingEPPSK(t, epA, epB, [pqpsk.PSKSize]byte{}, 3*time.Second)
	assertAEADRoundTrip(t, pskAB1, epA.wgPub, epB.wgPub, mgmtA, mgmtB, []byte("baseline-a-to-b"))
	pskAC1 := waitForMatchingEPPSK(t, epA, epC, [pqpsk.PSKSize]byte{}, 3*time.Second)
	assertAEADRoundTrip(t, pskAC1, epA.wgPub, epC.wgPub, mgmtA, mgmtC, []byte("baseline-a-to-c"))

	waitUntilCond(t, 3*time.Second, "central DNS delegation for charlie", func() bool {
		ips, rcode, qErr := rcndns.QueryA(ctx, aliceDNSAddr, "amiga.charlie.user.i.retrocomp.network.")
		return qErr == nil && rcode == rcndns.RcodeNoError && slices.Equal(ips, []uint32{charlieClientIP})
	})

	// 1. Kill Node C completely (Syncer, pqdaemon, and Node C's Endpoint DNS).
	epC.stop(t, "crash-c")
	stopCharlieDNS()

	// Verify A <-> B direct P2P & live PQ PSK rotation continue with zero disruption.
	pskAB2 := waitForMatchingEPPSK(t, epA, epB, pskAB1, 3*time.Second)
	assertAEADRoundTrip(t, pskAB2, epA.wgPub, epB.wgPub, mgmtA, mgmtB, []byte("node-c-dead-a-b-unaffected"))
	if _, ok := epA.backend.PeerByKey(epB.wgPub); !ok {
		t.Fatal("epA lost healthy peer B after Node C crashed")
	}
	if _, ok := epB.backend.PeerByKey(epA.wgPub); !ok {
		t.Fatal("epB lost healthy peer A after Node C crashed")
	}

	// Verify DNS queries for Node C's host fail fast with SERVFAIL.
	dnsStart := time.Now()
	ips, rcode, err := rcndns.QueryA(ctx, aliceDNSAddr, "amiga.charlie.user.i.retrocomp.network.")
	dnsElapsed := time.Since(dnsStart)
	if err != nil {
		t.Fatalf("QueryA(offline charlie) error: %v", err)
	}
	if rcode != rcndns.RcodeServFail || len(ips) != 0 {
		t.Fatalf("QueryA(offline charlie) = (%v, %d), want (nil, SERVFAIL)", ips, rcode)
	}
	if dnsElapsed > time.Second {
		t.Errorf("QueryA(offline charlie) took %v, want fast SERVFAIL (< 1s)", dnsElapsed)
	}

	// 2. Reboot Node C from its persisted SQLite DB (fresh volatile WireGuard backend).
	epCReboot := newEndpointFailureNode(t, ctx, epNodeOptions{
		name:            "crash-c-reboot",
		nodeID:          3,
		mgmtIP:          mgmtC,
		dbPath:          dbPathC,
		existingWGPub:   epC.wgPub,
		coordClient:     coordClient,
		verifier:        verifier,
		nowFn:           clk.Now,
		startRuntimeNow: false,
	})
	if epCReboot.mlkemKP.CommitmentSHA256() != epC.mlkemKP.CommitmentSHA256() {
		t.Fatal("rebooted Node C did not reload persisted ML-KEM-1024 keypair from SQLite")
	}
	if got := epCReboot.syncer.Status().Epoch; got != persistedEpoch {
		t.Fatalf("rebooted Node C persisted epoch = %d, want %d", got, persistedEpoch)
	}

	// Verify anti-rollback across reboot: replaying any table <= persistedEpoch is rejected.
	if err := epCReboot.syncer.ApplySignedTable(olderTable); !errors.Is(err, keytable.ErrEpochRollback) {
		t.Errorf("rebooted ApplySignedTable(epoch %d) error = %v, want %v", signedTableEpoch(t, olderTable), err, keytable.ErrEpochRollback)
	}
	if err := epCReboot.syncer.ApplySignedTable(persistedTable); !errors.Is(err, keytable.ErrEpochRollback) {
		t.Errorf("rebooted ApplySignedTable(epoch %d) error = %v, want %v", persistedEpoch, err, keytable.ErrEpochRollback)
	}

	// Start rebooted Node C runtime and bump epoch via UpdateUnderlay to register its new UDP port.
	epCReboot.startRuntime(ctx)
	if _, err := coordClient.UpdateUnderlay(mockmesh.WithNodeAuth(ctx, 3), &rcnpb.UpdateUnderlayRequest{
		UnderlayEndpoints: []*rcnpb.UnderlayEndpoint{{Host: epCReboot.udpHost, Port: epCReboot.udpPort}},
	}); err != nil {
		t.Fatalf("UpdateUnderlay(rebooted Node C) error: %v", err)
	}
	nextEpoch := signedTableEpoch(t, coord.Store().Latest())
	if nextEpoch <= persistedEpoch {
		t.Fatalf("UpdateUnderlay epoch = %d, want > %d", nextEpoch, persistedEpoch)
	}

	if err := epCReboot.syncer.WaitForEpoch(ctx, nextEpoch); err != nil {
		t.Fatalf("epCReboot.syncer.WaitForEpoch(%d) error: %v", nextEpoch, err)
	}
	if err := epA.syncer.WaitForEpoch(ctx, nextEpoch); err != nil {
		t.Fatalf("epA.syncer.WaitForEpoch(%d) error: %v", nextEpoch, err)
	}

	// Verify rebooted Node C cleanly restores live ML-KEM-1024 PQ PSK with Node A.
	pskACRecovered := waitForMatchingEPPSK(t, epA, epCReboot, pskAC1, 3*time.Second)
	assertAEADRoundTrip(t, pskACRecovered, epA.wgPub, epCReboot.wgPub, mgmtA, mgmtC, []byte("post-reboot-a-to-c"))
}

func TestEndpointFailure_PiNoRTC1970ClockSkewFailClosed(t *testing.T) {
	t.Parallel()

	ctx, cancel := context.WithTimeout(t.Context(), 15*time.Second)
	defer cancel()

	const leaseTTL = 24 * time.Hour
	tmpDir := t.TempDir()
	coordClk := &fullStackClock{now: time.Unix(1_700_000_000, 0).UTC()}

	coord, verifier, grpcConn := startFailureSimCoord(t, tmpDir, "ep-nortc-coord-v1", leaseTTL, coordClk)
	coordClient := rcnpb.NewCoordinationClient(grpcConn)

	mgmtA := keytable.IPv4(10, 253, 91, 1)
	mgmtB := keytable.IPv4(10, 253, 91, 2)

	// Node A has a normal NTP-synced clock; Node B is an RTC-less Raspberry Pi
	// whose wall clock is frozen at 1970-01-01 (Unix 0) with an injectable monotonic clock.
	piWallFrozen1970 := func() time.Time { return time.Unix(0, 0).UTC() }
	piMonoClk := &epMonoClock{elapsed: 30 * time.Second}

	epA := newEndpointFailureNode(t, ctx, epNodeOptions{
		name:            "nortc-a",
		nodeID:          1,
		mgmtIP:          mgmtA,
		dbPath:          filepath.Join(tmpDir, "ep-nortc-a.db"),
		coordClient:     coordClient,
		verifier:        verifier,
		nowFn:           coordClk.Now,
		startRuntimeNow: true,
	})
	epB := newEndpointFailureNode(t, ctx, epNodeOptions{
		name:            "nortc-pi-b",
		nodeID:          2,
		mgmtIP:          mgmtB,
		dbPath:          filepath.Join(tmpDir, "ep-nortc-b.db"),
		coordClient:     coordClient,
		verifier:        verifier,
		nowFn:           piWallFrozen1970,
		monoNowFn:       piMonoClk.Now,
		startRuntimeNow: true,
	})

	if _, err := coord.Store().EnrollNode(1, epA.wgPub, mgmtA, []*rcnpb.UnderlayEndpoint{{Host: epA.udpHost, Port: epA.udpPort}}, "us-east"); err != nil {
		t.Fatalf("EnrollNode(A) error: %v", err)
	}
	if _, err := coord.Store().SetMLKEMCommitment(1, epA.mlkemKP.CommitmentSHA256()); err != nil {
		t.Fatalf("SetMLKEMCommitment(A) error: %v", err)
	}
	if _, err := coord.Store().EnrollNode(2, epB.wgPub, mgmtB, []*rcnpb.UnderlayEndpoint{{Host: epB.udpHost, Port: epB.udpPort}}, "us-east"); err != nil {
		t.Fatalf("EnrollNode(B) error: %v", err)
	}
	if _, err := coord.Store().SetMLKEMCommitment(2, epB.mlkemKP.CommitmentSHA256()); err != nil {
		t.Fatalf("SetMLKEMCommitment(B) error: %v", err)
	}
	if _, err := coord.Store().RegisterMLKEMKey(1, epA.mlkemKP.EncapsulationKeyBytes()); err != nil {
		t.Fatalf("RegisterMLKEMKey(A) error: %v", err)
	}
	if _, err := coord.Store().RegisterMLKEMKey(2, epB.mlkemKP.EncapsulationKeyBytes()); err != nil {
		t.Fatalf("RegisterMLKEMKey(B) error: %v", err)
	}

	if err := epA.syncer.WaitForEpoch(ctx, 6); err != nil {
		t.Fatalf("epA.syncer.WaitForEpoch(6) error: %v", err)
	}
	if err := epB.syncer.WaitForEpoch(ctx, 6); err != nil {
		t.Fatalf("epB.syncer.WaitForEpoch(6) error: %v", err)
	}

	// Establish live WireGuard MemoryBackend peers and live ML-KEM-1024 pqdaemon PSKs.
	psk := waitForMatchingEPPSK(t, epA, epB, [pqpsk.PSKSize]byte{}, 3*time.Second)
	assertAEADRoundTrip(t, psk, epA.wgPub, epB.wgPub, mgmtA, mgmtB, []byte("pi-1970-within-lease"))
	if got := len(epB.backend.Peers()); got != 1 {
		t.Fatalf("epB len(backend.Peers()) before expiry = %d, want 1", got)
	}
	if got := epB.daemon.PSKCount(); got != 1 {
		t.Fatalf("epB daemon.PSKCount() before expiry = %d, want 1", got)
	}

	// Right at 24h boundary, lease is still valid.
	piMonoClk.Advance(leaseTTL)
	expired, err := epB.syncer.CheckLease()
	if err != nil || expired {
		t.Fatalf("epB.CheckLease(at 24h boundary) = (%v, %v), want (false, nil)", expired, err)
	}

	// Advance monotonic clock past 24h + 1s while wall clock stays frozen at 1970-01-01.
	piMonoClk.Advance(time.Second)
	if got := piWallFrozen1970().Unix(); got != 0 {
		t.Fatalf("piWallFrozen1970().Unix() = %d, want 0", got)
	}

	expired, err = epB.syncer.CheckLease()
	if err != nil {
		t.Fatalf("epB.CheckLease(at 24h+1s mono) error: %v", err)
	}
	if !expired {
		t.Fatal("epB.CheckLease(at 24h+1s mono) = false, want true")
	}

	if st := epB.syncer.Status(); !st.LeaseExpired || st.PeerCount != 0 || st.PSKPeerCount != 0 {
		t.Errorf("epB.Status() after monotonic expiry = %+v, want LeaseExpired=true PeerCount=0 PSKPeerCount=0", st)
	}
	if got := len(epB.backend.Peers()); got != 0 {
		t.Errorf("epB len(backend.Peers()) after monotonic expiry = %d, want 0", got)
	}
	if got := epB.backend.PurgeCount(); got < 1 {
		t.Errorf("epB backend.PurgeCount() = %d, want >= 1", got)
	}
	if got := epB.daemon.PSKCount(); got != 0 {
		t.Errorf("epB daemon.PSKCount() after monotonic expiry = %d, want 0", got)
	}
	if err := epB.syncer.SetPeerPSK(epA.wgPub, psk); !errors.Is(err, keytable.ErrLeaseExpired) {
		t.Errorf("epB.SetPeerPSK() after monotonic expiry error = %v, want %v", err, keytable.ErrLeaseExpired)
	}
}

func TestEndpointFailure_SDCardLossRevokeAndReenroll(t *testing.T) {
	t.Parallel()

	ctx, cancel := context.WithTimeout(t.Context(), 20*time.Second)
	defer cancel()

	const leaseTTL = 24 * time.Hour
	tmpDir := t.TempDir()
	clk := &fullStackClock{now: time.Unix(1_700_000_000, 0).UTC()}

	coord, verifier, grpcConn := startFailureSimCoord(t, tmpDir, "ep-sdloss-coord-v1", leaseTTL, clk)
	sharedClient := rcnpb.NewCoordinationClient(grpcConn)

	relayFilter, relaySrv, relayAddr := startBlindRelayWithFilter(t, ctx, sharedClient, verifier, clk.Now)

	mgmtA := keytable.IPv4(10, 253, 92, 1)
	mgmtB := keytable.IPv4(10, 253, 92, 2)

	var regCallsA, regCallsOldB, regCallsNewB atomic.Int64
	clientA := dialPerNodeCoordClient(t, coord, 1, &regCallsA)
	clientOldB := dialPerNodeCoordClient(t, coord, 2, &regCallsOldB)
	clientNewB := dialPerNodeCoordClient(t, coord, 3, &regCallsNewB)

	epA := newEndpointFailureNode(t, ctx, epNodeOptions{
		name:            "sdloss-a",
		nodeID:          1,
		mgmtIP:          mgmtA,
		dbPath:          filepath.Join(tmpDir, "ep-sdloss-a.db"),
		coordClient:     clientA,
		verifier:        verifier,
		nowFn:           clk.Now,
		autoRegMLKEM:    true,
		startRuntimeNow: true,
	})
	epOldB := newEndpointFailureNode(t, ctx, epNodeOptions{
		name:            "sdloss-old-b",
		nodeID:          2,
		mgmtIP:          mgmtB,
		dbPath:          filepath.Join(tmpDir, "ep-sdloss-old-b.db"),
		coordClient:     clientOldB,
		verifier:        verifier,
		nowFn:           clk.Now,
		autoRegMLKEM:    true,
		startRuntimeNow: true,
	})

	// Enroll Node A and original Node B with ML-KEM commitments; auto-registration populates ML-KEM keys.
	if _, err := coord.Store().EnrollNode(1, epA.wgPub, mgmtA, []*rcnpb.UnderlayEndpoint{{Host: epA.udpHost, Port: epA.udpPort}}, "us-east"); err != nil {
		t.Fatalf("EnrollNode(A) error: %v", err)
	}
	if _, err := coord.Store().SetMLKEMCommitment(1, epA.mlkemKP.CommitmentSHA256()); err != nil {
		t.Fatalf("SetMLKEMCommitment(A) error: %v", err)
	}
	if _, err := coord.Store().EnrollNode(2, epOldB.wgPub, mgmtB, []*rcnpb.UnderlayEndpoint{{Host: epOldB.udpHost, Port: epOldB.udpPort}}, "us-east"); err != nil {
		t.Fatalf("EnrollNode(old B) error: %v", err)
	}
	if _, err := coord.Store().SetMLKEMCommitment(2, epOldB.mlkemKP.CommitmentSHA256()); err != nil {
		t.Fatalf("SetMLKEMCommitment(old B) error: %v", err)
	}

	// Wait until both A and old B have auto-registered ML-KEM keys (epochs 5 & 6)
	// and synced the resulting table before negotiating live PQ PSKs.
	if err := epA.syncer.WaitForEpoch(ctx, 6); err != nil {
		t.Fatalf("epA.syncer.WaitForEpoch(6) error: %v", err)
	}
	if err := epOldB.syncer.WaitForEpoch(ctx, 6); err != nil {
		t.Fatalf("epOldB.syncer.WaitForEpoch(6) error: %v", err)
	}
	if err := relayFilter.WaitForEpoch(ctx, 6); err != nil {
		t.Fatalf("relayFilter.WaitForEpoch(6) error: %v", err)
	}
	if regCallsA.Load() < 1 || regCallsOldB.Load() < 1 {
		t.Fatalf("initial RegisterMLKEMKey counts = (A=%d, oldB=%d), want >= 1 each", regCallsA.Load(), regCallsOldB.Load())
	}
	if !relayFilter.AllowPeer(epA.wgPub) || !relayFilter.AllowPeer(epOldB.wgPub) {
		t.Fatal("relayFilter did not authorize both initial enrolled peers")
	}
	pskOld := waitForMatchingEPPSK(t, epA, epOldB, [pqpsk.PSKSize]byte{}, 3*time.Second)
	assertAEADRoundTrip(t, pskOld, epA.wgPub, epOldB.wgPub, mgmtA, mgmtB, []byte("pre-sd-loss-a-to-old-b"))

	// Simulate SD card loss/theft: shut down original Node B, keep its stolen key material.
	stolenPubKey := epOldB.wgPub
	epOldB.stop(t, "sdloss-old-b")

	// NOC revokes lost/stolen Node B (nodeID 2), then enrolls replacement Node B' (nodeID 3)
	// with brand-new X25519 + ML-KEM-1024 keys and commitment only (testing auto-registration).
	revTable, err := coord.Store().RevokeNode(2)
	if err != nil {
		t.Fatalf("RevokeNode(old B) error: %v", err)
	}
	epNewB := newEndpointFailureNode(t, ctx, epNodeOptions{
		name:            "sdloss-new-b",
		nodeID:          3,
		mgmtIP:          mgmtB,
		dbPath:          filepath.Join(tmpDir, "ep-sdloss-new-b.db"),
		coordClient:     clientNewB,
		verifier:        verifier,
		nowFn:           clk.Now,
		autoRegMLKEM:    true,
		startRuntimeNow: true,
	})
	if epNewB.wgPub == stolenPubKey {
		t.Fatal("replacement Node B' generated identical WireGuard public key to stolen Node B")
	}
	if _, err := coord.Store().EnrollNode(3, epNewB.wgPub, mgmtB, []*rcnpb.UnderlayEndpoint{{Host: epNewB.udpHost, Port: epNewB.udpPort}}, "us-east"); err != nil {
		t.Fatalf("EnrollNode(new B') error: %v", err)
	}
	commitTable, err := coord.Store().SetMLKEMCommitment(3, epNewB.mlkemKP.CommitmentSHA256())
	if err != nil {
		t.Fatalf("SetMLKEMCommitment(new B') error: %v", err)
	}

	// Wait for Node B' to automatically register its ML-KEM key (bumping epoch > commitTable.Epoch),
	// and for Node A + relayFilter to converge.
	wantMinEpoch := signedTableEpoch(t, commitTable) + 1
	if err := epNewB.syncer.WaitForEpoch(ctx, wantMinEpoch); err != nil {
		t.Fatalf("epNewB.syncer.WaitForEpoch(%d) error: %v", wantMinEpoch, err)
	}
	if err := epA.syncer.WaitForEpoch(ctx, wantMinEpoch); err != nil {
		t.Fatalf("epA.syncer.WaitForEpoch(%d) error: %v", wantMinEpoch, err)
	}
	if err := relayFilter.WaitForEpoch(ctx, wantMinEpoch); err != nil {
		t.Fatalf("relayFilter.WaitForEpoch(%d) error: %v", wantMinEpoch, err)
	}
	if revEpoch := signedTableEpoch(t, revTable); revEpoch >= wantMinEpoch {
		t.Fatalf("revTable epoch %d >= wantMinEpoch %d", revEpoch, wantMinEpoch)
	}

	// 1. Verify stolen old_pk is permanently rejected by Node A and relay.KeyTableFilter.
	if relayFilter.AllowPeer(stolenPubKey) {
		t.Fatal("relayFilter.AllowPeer(stolen old_pk) = true, want false")
	}
	if _, ok := epA.backend.PeerByKey(stolenPubKey); ok {
		t.Fatal("epA.backend still contains stolen old_pk after revocation")
	}
	if _, ok := epA.daemon.PSK(stolenPubKey); ok {
		t.Fatal("epA.daemon still retains PSK for stolen old_pk after revocation")
	}
	if err := epA.syncer.SetPeerPSK(stolenPubKey, pskOld); !errors.Is(err, syncer.ErrPeerNotActive) {
		t.Errorf("epA.SetPeerPSK(stolen old_pk) error = %v, want %v", err, syncer.ErrPeerNotActive)
	}
	stolenPkt, err := mockmesh.CraftPacket(stolenPubKey, epA.wgPub, mgmtB, mgmtA, []byte("stolen-sd-direct"), mockmesh.DirectP2P)
	if err != nil {
		t.Fatalf("CraftPacket(stolen old_pk) error: %v", err)
	}
	if err := validateWireGuardCryptokeyPacket(epA, stolenPkt); !errors.Is(err, mockmesh.ErrUnknownPeer) {
		t.Errorf("validateWireGuardCryptokeyPacket(epA, stolen old_pk) = %v, want %v", err, mockmesh.ErrUnknownPeer)
	}

	// Verify stolen old_pk frames sent to the live blind relay are dropped as unauthorized.
	stolenRelayClient, err := relay.Dial(relayAddr, stolenPubKey)
	if err != nil {
		t.Fatalf("relay.Dial(stolen old_pk) error: %v", err)
	}
	t.Cleanup(func() {
		if closeErr := stolenRelayClient.Close(); closeErr != nil && !errors.Is(closeErr, net.ErrClosed) {
			t.Errorf("stolenRelayClient.Close() error: %v", closeErr)
		}
	})
	unauthBefore := relaySrv.Stats().DroppedUnauthorized
	if err := stolenRelayClient.Forward(epA.wgPub, []byte("stolen-sd-relay")); err != nil {
		t.Fatalf("stolenRelayClient.Forward() error: %v", err)
	}
	waitUntilCond(t, 2*time.Second, "relay drop of stolen old_pk frame", func() bool {
		return relaySrv.Stats().DroppedUnauthorized > unauthBefore
	})

	// 2. Verify replacement Node B' auto-registered its ML-KEM key, is allowed by relay,
	// and establishes direct P2P + live ML-KEM-1024 PQ PSK with Node A.
	if got := regCallsNewB.Load(); got < 1 {
		t.Errorf("replacement Node B' RegisterMLKEMKey call count = %d, want >= 1", got)
	}
	if !relayFilter.AllowPeer(epNewB.wgPub) {
		t.Fatal("relayFilter.AllowPeer(replacement new_pk) = false, want true")
	}
	pskNew := waitForMatchingEPPSK(t, epA, epNewB, pskOld, 3*time.Second)
	assertAEADRoundTrip(t, pskNew, epA.wgPub, epNewB.wgPub, mgmtA, mgmtB, []byte("post-reenroll-a-to-new-b"))
}

func TestEndpointFailure_CompromisedPiBlastRadiusBounded(t *testing.T) {
	t.Parallel()

	ctx, cancel := context.WithTimeout(t.Context(), 20*time.Second)
	defer cancel()

	const leaseTTL = 24 * time.Hour
	tmpDir := t.TempDir()
	clk := &fullStackClock{now: time.Unix(1_700_000_000, 0).UTC()}

	coord, verifier, grpcConn := startFailureSimCoord(t, tmpDir, "ep-compromised-coord-v1", leaseTTL, clk)
	coordClient := rcnpb.NewCoordinationClient(grpcConn)
	ipAllocClient := rcnpb.NewIPAllocationClient(grpcConn)

	relayFilter, relaySrv, relayAddr := startBlindRelayWithFilter(t, ctx, coordClient, verifier, clk.Now)

	mgmtA := keytable.IPv4(10, 253, 93, 1)
	mgmtB := keytable.IPv4(10, 253, 93, 2)
	mgmtC := keytable.IPv4(10, 253, 93, 3)

	epA := newEndpointFailureNode(t, ctx, epNodeOptions{
		name:            "comp-a",
		nodeID:          1,
		mgmtIP:          mgmtA,
		dbPath:          filepath.Join(tmpDir, "ep-comp-a.db"),
		coordClient:     coordClient,
		verifier:        verifier,
		nowFn:           clk.Now,
		startRuntimeNow: true,
	})
	epB := newEndpointFailureNode(t, ctx, epNodeOptions{
		name:            "comp-b",
		nodeID:          2,
		mgmtIP:          mgmtB,
		dbPath:          filepath.Join(tmpDir, "ep-comp-b.db"),
		coordClient:     coordClient,
		verifier:        verifier,
		nowFn:           clk.Now,
		startRuntimeNow: true,
	})
	epC := newEndpointFailureNode(t, ctx, epNodeOptions{
		name:            "comp-rooted-c",
		nodeID:          3,
		mgmtIP:          mgmtC,
		dbPath:          filepath.Join(tmpDir, "ep-comp-c.db"),
		coordClient:     coordClient,
		verifier:        verifier,
		nowFn:           clk.Now,
		startRuntimeNow: true,
	})

	for _, ep := range []*epFailureNode{epA, epB, epC} {
		if _, err := coord.Store().EnrollNode(ep.nodeID, ep.wgPub, ep.mgmtIP, []*rcnpb.UnderlayEndpoint{{Host: ep.udpHost, Port: ep.udpPort}}, "us-east"); err != nil {
			t.Fatalf("EnrollNode(%d) error: %v", ep.nodeID, err)
		}
		if _, err := coord.Store().SetMLKEMCommitment(ep.nodeID, ep.mlkemKP.CommitmentSHA256()); err != nil {
			t.Fatalf("SetMLKEMCommitment(%d) error: %v", ep.nodeID, err)
		}
		if _, err := coord.Store().RegisterMLKEMKey(ep.nodeID, ep.mlkemKP.EncapsulationKeyBytes()); err != nil {
			t.Fatalf("RegisterMLKEMKey(%d) error: %v", ep.nodeID, err)
		}
	}

	// Assign username "alice" and a client IP to Node A.
	if _, err := coord.Store().SetUsername(1, "alice"); err != nil {
		t.Fatalf("SetUsername(A, alice) error: %v", err)
	}
	allocResp, err := ipAllocClient.Request(mockmesh.WithNodeAuth(ctx, 1), &rcnpb.Nothing{})
	if err != nil {
		t.Fatalf("IPAllocation.Request(A) error: %v", err)
	}
	clientA := allocResp.GetAllocation().GetAddress()
	if !keytable.IsClientIP(clientA) {
		t.Fatalf("IPAllocation.Request(A) returned non-client IP %s", keytable.FormatIPv4(clientA))
	}

	baseEpoch := signedTableEpoch(t, coord.Store().Latest())
	for _, ep := range []*epFailureNode{epA, epB, epC} {
		if err := ep.syncer.WaitForEpoch(ctx, baseEpoch); err != nil {
			t.Fatalf("ep(%d).syncer.WaitForEpoch(%d) error: %v", ep.nodeID, baseEpoch, err)
		}
	}
	if err := relayFilter.WaitForEpoch(ctx, baseEpoch); err != nil {
		t.Fatalf("relayFilter.WaitForEpoch(%d) error: %v", baseEpoch, err)
	}

	// Register honest nodes A and B on the blind relay so any leaked post-revocation
	// frames from rooted Node C would actually have a delivery target if not dropped.
	relayClientA, err := relay.Dial(relayAddr, epA.wgPub)
	if err != nil {
		t.Fatalf("relay.Dial(A) error: %v", err)
	}
	t.Cleanup(func() {
		if closeErr := relayClientA.Close(); closeErr != nil && !errors.Is(closeErr, net.ErrClosed) {
			t.Errorf("relayClientA.Close() error: %v", closeErr)
		}
	})
	relayClientB, err := relay.Dial(relayAddr, epB.wgPub)
	if err != nil {
		t.Fatalf("relay.Dial(B) error: %v", err)
	}
	t.Cleanup(func() {
		if closeErr := relayClientB.Close(); closeErr != nil && !errors.Is(closeErr, net.ErrClosed) {
			t.Errorf("relayClientB.Close() error: %v", closeErr)
		}
	})
	if err := relayClientA.Register(); err != nil {
		t.Fatalf("relayClientA.Register() error: %v", err)
	}
	if err := relayClientB.Register(); err != nil {
		t.Fatalf("relayClientB.Register() error: %v", err)
	}
	waitUntilCond(t, 2*time.Second, "relay registration for A and B", func() bool {
		return relaySrv.Stats().RegisteredPackets >= 2
	})

	// Attack 1: Rooted Node C forges an unsigned SignedKeyTable and SignedKeyTableDelta -> rejected by Node A.
	forgedKT := &rcnpb.KeyTable{
		Epoch:         baseEpoch + 10,
		IssuedAtUnix:  clk.Now().Unix(),
		ExpiresAtUnix: clk.Now().Add(leaseTTL).Unix(),
		SuiteVersion:  rcnpb.CryptoSuiteVersion_CRYPTO_SUITE_VERSION_V1,
		Peers: []*rcnpb.PeerRecord{
			{NodeId: 3, WgPublicKey: epC.wgPub[:], MgmtIp: &rcnpb.Ipv4Address{Address: mgmtC}},
		},
	}
	forgedPayload, err := proto.Marshal(forgedKT)
	if err != nil {
		t.Fatalf("proto.Marshal(forgedKT) error: %v", err)
	}
	unsignedTable := &rcnpb.SignedKeyTable{
		CanonicalPayload: forgedPayload,
		SuiteVersion:     rcnpb.CryptoSuiteVersion_CRYPTO_SUITE_VERSION_V1,
	}
	if err := epA.syncer.ApplySignedTable(unsignedTable); !errors.Is(err, keytable.ErrInvalidSignatureSet) {
		t.Errorf("epA.ApplySignedTable(unsigned) error = %v, want %v", err, keytable.ErrInvalidSignatureSet)
	}
	forgedSigTable := &rcnpb.SignedKeyTable{
		CanonicalPayload: forgedPayload,
		SuiteVersion:     rcnpb.CryptoSuiteVersion_CRYPTO_SUITE_VERSION_V1,
		Signatures: []*rcnpb.Signature{
			{Algorithm: rcnpb.SignatureAlgorithm_SIGNATURE_ALGORITHM_ECDSA_P384_SHA384, KeyId: "ep-compromised-coord-v1", Signature: []byte("forged-ecdsa")},
			{Algorithm: rcnpb.SignatureAlgorithm_SIGNATURE_ALGORITHM_ML_DSA_65, KeyId: "ep-compromised-coord-v1", Signature: []byte("forged-mldsa")},
		},
	}
	if err := epA.syncer.ApplySignedTable(forgedSigTable); !errors.Is(err, keytable.ErrInvalidSignature) {
		t.Errorf("epA.ApplySignedTable(forged sig) error = %v, want %v", err, keytable.ErrInvalidSignature)
	}

	forgedDelta := &rcnpb.KeyTableDelta{
		BaseEpoch:       baseEpoch,
		NewEpoch:        baseEpoch + 1,
		IssuedAtUnix:    clk.Now().Unix(),
		ExpiresAtUnix:   clk.Now().Add(leaseTTL).Unix(),
		SuiteVersion:    rcnpb.CryptoSuiteVersion_CRYPTO_SUITE_VERSION_V1,
		RemovedNodeIds:  []uint64{1},
		FullTableSha384: make([]byte, 48),
	}
	forgedDeltaPayload, err := proto.Marshal(forgedDelta)
	if err != nil {
		t.Fatalf("proto.Marshal(forgedDelta) error: %v", err)
	}
	unsignedDelta := &rcnpb.SignedKeyTableDelta{
		CanonicalPayload: forgedDeltaPayload,
		SuiteVersion:     rcnpb.CryptoSuiteVersion_CRYPTO_SUITE_VERSION_V1,
	}
	if err := epA.syncer.ApplySignedDelta(unsignedDelta); !errors.Is(err, keytable.ErrInvalidSignatureSet) {
		t.Errorf("epA.ApplySignedDelta(unsigned) error = %v, want %v", err, keytable.ErrInvalidSignatureSet)
	}
	forgedSigDelta := &rcnpb.SignedKeyTableDelta{
		CanonicalPayload: forgedDeltaPayload,
		SuiteVersion:     rcnpb.CryptoSuiteVersion_CRYPTO_SUITE_VERSION_V1,
		Signatures: []*rcnpb.Signature{
			{Algorithm: rcnpb.SignatureAlgorithm_SIGNATURE_ALGORITHM_ECDSA_P384_SHA384, KeyId: "ep-compromised-coord-v1", Signature: []byte("forged-ecdsa")},
			{Algorithm: rcnpb.SignatureAlgorithm_SIGNATURE_ALGORITHM_ML_DSA_65, KeyId: "ep-compromised-coord-v1", Signature: []byte("forged-mldsa")},
		},
	}
	if err := epA.syncer.ApplySignedDelta(forgedSigDelta); !errors.Is(err, keytable.ErrInvalidSignature) {
		t.Errorf("epA.ApplySignedDelta(forged sig) error = %v, want %v", err, keytable.ErrInvalidSignature)
	}
	if got := epA.syncer.Status().Epoch; got != baseEpoch {
		t.Errorf("epA.Status().Epoch after forged control traffic = %d, want %d", got, baseEpoch)
	}

	// Attack 2: Rooted Node C spoofs Node A's management IP and client IP in data packets -> rejected by Node B.
	for _, spoofedIP := range []uint32{mgmtA, clientA} {
		spoofedPkt, craftErr := mockmesh.CraftPacket(epC.wgPub, epB.wgPub, spoofedIP, mgmtB, []byte("spoofed-src-from-c"), mockmesh.DirectP2P)
		if craftErr != nil {
			t.Fatalf("CraftPacket(spoofed %s) error: %v", keytable.FormatIPv4(spoofedIP), craftErr)
		}
		if err := validateWireGuardCryptokeyPacket(epB, spoofedPkt); !errors.Is(err, mockmesh.ErrSourceNotAllowed) {
			t.Errorf("epB cryptokey check(spoofed src=%s) = %v, want %v", keytable.FormatIPv4(spoofedIP), err, mockmesh.ErrSourceNotAllowed)
		}
	}

	// Attack 3: Rooted Node C attempts to release Node A's client IP via IPAllocation.Release -> codes.PermissionDenied.
	_, err = ipAllocClient.Release(mockmesh.WithNodeAuth(ctx, 3), &rcnpb.ReleaseRequest{
		Address: &rcnpb.Ipv4Address{Address: clientA},
	})
	if got := status.Code(err); got != codes.PermissionDenied {
		t.Errorf("IPAllocation.Release(Node C releasing Node A's IP) code = %v (err=%v), want %v", got, err, codes.PermissionDenied)
	}

	// Attack 4: Rooted Node C attempts to hijack Node A's username -> store.ErrUsernameInUse.
	if _, err := coord.Store().SetUsername(3, "alice"); !errors.Is(err, store.ErrUsernameInUse) {
		t.Errorf("SetUsername(Node C, alice) error = %v, want %v", err, store.ErrUsernameInUse)
	}

	// Attack 5: NOC zero-strike revokes rooted Node C -> direct & relayed flood is 100% dropped
	// by Node A, Node B, and relay.KeyTableFilter while Node A <-> Node B stay healthy.
	revTable, err := coord.Store().RevokeNode(3)
	if err != nil {
		t.Fatalf("RevokeNode(C) error: %v", err)
	}
	revEpoch := signedTableEpoch(t, revTable)
	if err := epA.syncer.WaitForEpoch(ctx, revEpoch); err != nil {
		t.Fatalf("epA.syncer.WaitForEpoch(%d) error: %v", revEpoch, err)
	}
	if err := epB.syncer.WaitForEpoch(ctx, revEpoch); err != nil {
		t.Fatalf("epB.syncer.WaitForEpoch(%d) error: %v", revEpoch, err)
	}
	if err := relayFilter.WaitForEpoch(ctx, revEpoch); err != nil {
		t.Fatalf("relayFilter.WaitForEpoch(%d) error: %v", revEpoch, err)
	}
	if relayFilter.AllowPeer(epC.wgPub) {
		t.Fatal("relayFilter still allows revoked Node C")
	}

	// Direct flood from revoked Node C to Node A and Node B: 100% dropped.
	const floodCount = 10
	for i := range floodCount {
		pktToA, craftErr := mockmesh.CraftPacket(epC.wgPub, epA.wgPub, mgmtC, mgmtA, []byte("direct-flood-a"), mockmesh.DirectP2P)
		if craftErr != nil {
			t.Fatalf("CraftPacket(flood A #%d) error: %v", i, craftErr)
		}
		if err := validateWireGuardCryptokeyPacket(epA, pktToA); !errors.Is(err, mockmesh.ErrUnknownPeer) {
			t.Fatalf("direct flood #%d to Node A error = %v, want %v", i, err, mockmesh.ErrUnknownPeer)
		}
		pktToB, craftErr := mockmesh.CraftPacket(epC.wgPub, epB.wgPub, mgmtC, mgmtB, []byte("direct-flood-b"), mockmesh.DirectP2P)
		if craftErr != nil {
			t.Fatalf("CraftPacket(flood B #%d) error: %v", i, craftErr)
		}
		if err := validateWireGuardCryptokeyPacket(epB, pktToB); !errors.Is(err, mockmesh.ErrUnknownPeer) {
			t.Fatalf("direct flood #%d to Node B error = %v, want %v", i, err, mockmesh.ErrUnknownPeer)
		}
	}

	// Relayed flood from revoked Node C through the live blind relay: 100% dropped at relay edge.
	relayClientC, err := relay.Dial(relayAddr, epC.wgPub)
	if err != nil {
		t.Fatalf("relay.Dial(C) error: %v", err)
	}
	t.Cleanup(func() {
		if closeErr := relayClientC.Close(); closeErr != nil && !errors.Is(closeErr, net.ErrClosed) {
			t.Errorf("relayClientC.Close() error: %v", closeErr)
		}
	})

	unauthBefore := relaySrv.Stats().DroppedUnauthorized
	forwardedBefore := relaySrv.Stats().ForwardedPackets
	for i := range floodCount {
		dst := epA.wgPub
		if i%2 == 1 {
			dst = epB.wgPub
		}
		if err := relayClientC.Forward(dst, []byte("relayed-flood-from-revoked-c")); err != nil {
			t.Fatalf("relayClientC.Forward(#%d) error: %v", i, err)
		}
	}
	waitUntilCond(t, 3*time.Second, "100% relay drop of revoked Node C flood", func() bool {
		return relaySrv.Stats().DroppedUnauthorized >= unauthBefore+floodCount
	})
	if got := relaySrv.Stats().ForwardedPackets; got != forwardedBefore {
		t.Errorf("relay ForwardedPackets during revoked C flood = %d, want unchanged %d", got, forwardedBefore)
	}

	// Confirm neither Node A nor Node B received any leaked relay packet from Node C.
	drainCtx, drainCancel := context.WithTimeout(ctx, 120*time.Millisecond)
	defer drainCancel()
	if sender, payload, readErr := relayClientA.ReadPacket(drainCtx); readErr == nil {
		t.Fatalf("Node A received leaked relay packet (%d bytes) from %x", len(payload), sender[:4])
	}
	drainCtxB, drainCancelB := context.WithTimeout(ctx, 120*time.Millisecond)
	defer drainCancelB()
	if sender, payload, readErr := relayClientB.ReadPacket(drainCtxB); readErr == nil {
		t.Fatalf("Node B received leaked relay packet (%d bytes) from %x", len(payload), sender[:4])
	}

	// Confirm honest peers A <-> B still establish fresh live PQ PSK cleanly after C's revocation.
	pskAB := waitForMatchingEPPSK(t, epA, epB, [pqpsk.PSKSize]byte{}, 3*time.Second)
	assertAEADRoundTrip(t, pskAB, epA.wgPub, epB.wgPub, mgmtA, mgmtB, []byte("honest-a-b-post-c-revocation"))
}
