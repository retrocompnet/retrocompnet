package mockmesh_test

import (
	"bytes"
	"context"
	"crypto/tls"
	"crypto/x509"
	"errors"
	"fmt"
	"net"
	"net/http"
	"os"
	"path/filepath"
	"slices"
	"strconv"
	"sync"
	"testing"
	"time"

	"google.golang.org/grpc"
	"google.golang.org/grpc/credentials/insecure"
	"google.golang.org/grpc/test/bufconn"
	"google.golang.org/protobuf/proto"

	"retrocomp.network/coord/auth"
	"retrocomp.network/coord/raft"
	"retrocomp.network/coord/server"
	"retrocomp.network/coord/store"
	"retrocomp.network/endpoint/db"
	"retrocomp.network/endpoint/pqdaemon"
	"retrocomp.network/endpoint/syncer"
	"retrocomp.network/endpoint/wireguard"
	rcnpb "retrocomp.network/librcn-api"
	"retrocomp.network/pkg/crdt"
	"retrocomp.network/pkg/keytable"
	"retrocomp.network/pkg/pqpsk"
	"retrocomp.network/testing/mockmesh"
)

type failureSimEndpoint struct {
	nodeID  uint64
	mgmtIP  uint32
	wgPub   [keytable.WGKeySize]byte
	mlkemKP *pqpsk.KeyPair
	udpConn net.PacketConn
	udpHost string
	udpPort uint32
	db      *db.Database
	backend *wireguard.MemoryBackend
	syncer  *syncer.Syncer
	daemon  *pqdaemon.Daemon
	cancel  context.CancelFunc
	wg      sync.WaitGroup
}

func startFailureSimEndpoint(
	t *testing.T,
	parentCtx context.Context,
	tmpDir, name string,
	nodeID uint64,
	mgmtIP uint32,
	coordClient rcnpb.CoordinationClient,
	verifier *keytable.Verifier,
	nowFn func() time.Time,
) *failureSimEndpoint {
	t.Helper()

	database, err := db.New(filepath.Join(tmpDir, "ep-"+name+".db"))
	if err != nil {
		t.Fatalf("db.New(%s) error: %v", name, err)
	}
	t.Cleanup(func() {
		if closeErr := database.Close(); closeErr != nil {
			t.Errorf("db(%s).Close() error: %v", name, closeErr)
		}
	})

	mlkemKP, err := wireguard.EnsureMLKEMKeyPair(database)
	if err != nil {
		t.Fatalf("EnsureMLKEMKeyPair(%s) error: %v", name, err)
	}
	backend := wireguard.NewMemoryBackend()
	wgPub, err := backend.EnsureKeyPair()
	if err != nil {
		t.Fatalf("EnsureKeyPair(%s) error: %v", name, err)
	}

	udpConn, err := net.ListenPacket("udp4", "127.0.0.1:0")
	if err != nil {
		t.Fatalf("ListenPacket(%s) error: %v", name, err)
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
		Now:                          nowFn,
		AddrResolver:                 directResolver,
		OnPSKUpdated: func(peerWGPub [32]byte, psk [32]byte) {
			// Best-effort sync; SetPeerPSK fails closed on revoked/expired peers.
			_ = s.SetPeerPSK(peerWGPub, psk)
		},
	})
	if err != nil {
		_ = udpConn.Close()
		t.Fatalf("pqdaemon.New(%s) error: %v", name, err)
	}

	s, err = syncer.New(syncer.Config{
		Client:           coordClient,
		Verifier:         verifier,
		Backend:          backend,
		DB:               database,
		SelfPubKey:       wgPub,
		Now:              nowFn,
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
	})
	if err != nil {
		_ = udpConn.Close()
		t.Fatalf("syncer.New(%s) error: %v", name, err)
	}

	epCtx, epCancel := context.WithCancel(parentCtx)
	ep := &failureSimEndpoint{
		nodeID:  nodeID,
		mgmtIP:  mgmtIP,
		wgPub:   wgPub,
		mlkemKP: mlkemKP,
		udpConn: udpConn,
		udpHost: udpAddr.IP.String(),
		udpPort: uint32(udpAddr.Port),
		db:      database,
		backend: backend,
		syncer:  s,
		daemon:  pqd,
		cancel:  epCancel,
	}

	ep.wg.Add(2)
	go func() {
		defer ep.wg.Done()
		_ = s.Run(epCtx) // Exits with context.Canceled on epCancel.
	}()
	go func() {
		defer ep.wg.Done()
		_ = pqd.Serve(epCtx, udpConn) // Exits with context.Canceled on epCancel.
	}()

	t.Cleanup(func() {
		epCancel()
		if closeErr := udpConn.Close(); closeErr != nil && !errors.Is(closeErr, net.ErrClosed) {
			t.Errorf("udpConn(%s).Close() error: %v", name, closeErr)
		}
		ep.wg.Wait()
	})
	return ep
}

func waitForMatchingPSK(
	t *testing.T,
	epA, epB *failureSimEndpoint,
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
	t.Fatalf("timed out waiting for fresh matching ML-KEM-1024 PresharedKey (excluding %x)", exclude[:4])
	return [pqpsk.PSKSize]byte{}
}

func assertAEADRoundTrip(
	t *testing.T,
	psk [pqpsk.PSKSize]byte,
	senderPub, receiverPub [keytable.WGKeySize]byte,
	srcIP, dstIP uint32,
	payload []byte,
) {
	t.Helper()

	sealed, err := sealWithPSK(psk, senderPub, receiverPub, srcIP, dstIP, payload)
	if err != nil {
		t.Fatalf("sealWithPSK() error: %v", err)
	}
	opened, err := openWithPSK(psk, senderPub, receiverPub, srcIP, dstIP, sealed)
	if err != nil {
		t.Fatalf("openWithPSK() error: %v", err)
	}
	if !bytes.Equal(opened, payload) {
		t.Fatalf("openWithPSK() = %q, want %q", opened, payload)
	}
}

func waitUntilCond(t *testing.T, timeout time.Duration, desc string, cond func() bool) {
	t.Helper()
	deadline := time.Now().Add(timeout)
	for time.Now().Before(deadline) {
		if cond() {
			return
		}
		time.Sleep(10 * time.Millisecond)
	}
	t.Fatalf("timed out waiting for %s", desc)
}

func copyFileAtomic(t *testing.T, src, dst string) {
	t.Helper()
	data, err := os.ReadFile(src)
	if err != nil {
		t.Fatalf("ReadFile(%q) error: %v", src, err)
	}
	if err := os.WriteFile(dst, data, 0o600); err != nil {
		t.Fatalf("WriteFile(%q) error: %v", dst, err)
	}
}

func TestCoordFailure_GracefulSurvivalAndFailClosedLeaseExpiry(t *testing.T) {
	t.Parallel()

	ctx, cancel := context.WithTimeout(t.Context(), 20*time.Second)
	defer cancel()

	const leaseTTL = 24 * time.Hour
	tmpDir := t.TempDir()
	clk := &fullStackClock{now: time.Unix(1_700_000_000, 0).UTC()}

	signerPath := filepath.Join(tmpDir, "coord-signer-v1.json")
	signer, err := keytable.GenerateSignerV1("coord-failure-survival-v1")
	if err != nil {
		t.Fatalf("GenerateSignerV1() error: %v", err)
	}
	if err := keytable.SaveSignerV1(signerPath, signer); err != nil {
		t.Fatalf("SaveSignerV1() error: %v", err)
	}
	verifier, err := keytable.NewVerifier(rcnpb.CryptoSuiteVersion_CRYPTO_SUITE_VERSION_V1, signer.PublicKeyV1())
	if err != nil {
		t.Fatalf("NewVerifier() error: %v", err)
	}

	coord := &restartableSQLiteCoord{
		t:          t,
		dbPath:     filepath.Join(tmpDir, "coord.sqlite"),
		signerPath: signerPath,
		leaseTTL:   leaseTTL,
		clock:      clk,
	}
	coord.start()
	t.Cleanup(coord.stop)

	grpcConn, err := grpc.NewClient(
		"passthrough:///bufnet",
		grpc.WithContextDialer(coord.dial),
		grpc.WithTransportCredentials(insecure.NewCredentials()),
	)
	if err != nil {
		t.Fatalf("grpc.NewClient() error: %v", err)
	}
	t.Cleanup(func() {
		if closeErr := grpcConn.Close(); closeErr != nil {
			t.Errorf("grpcConn.Close() error: %v", closeErr)
		}
	})
	coordClient := rcnpb.NewCoordinationClient(grpcConn)

	mgmtA := keytable.IPv4(10, 253, 80, 1)
	mgmtB := keytable.IPv4(10, 253, 80, 2)
	epA := startFailureSimEndpoint(t, ctx, tmpDir, "surv-a", 1, mgmtA, coordClient, verifier, clk.Now)
	epB := startFailureSimEndpoint(t, ctx, tmpDir, "surv-b", 2, mgmtB, coordClient, verifier, clk.Now)

	// Enroll both nodes with real UDP underlays and ML-KEM-1024 commitments + keys (epochs 1..6).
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

	// Confirm direct P2P & live PQ PSKs work before killing coord.
	pskInitial := waitForMatchingPSK(t, epA, epB, [pqpsk.PSKSize]byte{}, 3*time.Second)
	assertAEADRoundTrip(t, pskInitial, epA.wgPub, epB.wgPub, mgmtA, mgmtB, []byte("pre-outage-direct-p2p"))

	// Kill coord completely.
	coord.stop()

	// Phase A (t + 12h <= 24h): lease remains valid, WG peers intact, live PQ PSK rotates while coord is dead.
	clk.Advance(12 * time.Hour)
	for _, tc := range []struct {
		name string
		ep   *failureSimEndpoint
	}{{"A", epA}, {"B", epB}} {
		expired, checkErr := tc.ep.syncer.CheckLease()
		if checkErr != nil || expired {
			t.Fatalf("Phase A node %s CheckLease() = (%v, %v), want (false, nil)", tc.name, expired, checkErr)
		}
		if st := tc.ep.syncer.Status(); st.LeaseExpired {
			t.Fatalf("Phase A node %s Status().LeaseExpired = true, want false", tc.name)
		}
		if got := len(tc.ep.backend.Peers()); got != 1 {
			t.Fatalf("Phase A node %s len(backend.Peers()) = %d, want 1", tc.name, got)
		}
	}

	pskDuringOutage := waitForMatchingPSK(t, epA, epB, pskInitial, 3*time.Second)
	assertAEADRoundTrip(t, pskDuringOutage, epA.wgPub, epB.wgPub, mgmtA, mgmtB, []byte("coord-dead-t+12h-fresh-pq-psk"))

	// Phase B (t + 25h > 24h): fail-closed PurgeAllPeers() + PQ PSK zeroing while coord is still dead.
	clk.Advance(13 * time.Hour)
	for _, tc := range []struct {
		name string
		ep   *failureSimEndpoint
	}{{"A", epA}, {"B", epB}} {
		expired, checkErr := tc.ep.syncer.CheckLease()
		if checkErr != nil || !expired {
			t.Fatalf("Phase B node %s CheckLease() = (%v, %v), want (true, nil)", tc.name, expired, checkErr)
		}
		waitUntilCond(t, 2*time.Second, "node "+tc.name+" fail-closed purge", func() bool {
			return tc.ep.syncer.Status().LeaseExpired &&
				len(tc.ep.backend.Peers()) == 0 &&
				tc.ep.daemon.PSKCount() == 0
		})
	}

	// Phase C (Recovery): reopen coord from same SQLiteStore file, RefreshLease(),
	// verify monotonic epoch 7 catchup, LeaseExpired cleared, peers restored, and live PQ PSK resumes.
	coord.start()
	if _, err := coord.Store().RefreshLease(); err != nil {
		t.Fatalf("Phase C coord.Store().RefreshLease() error: %v", err)
	}

	if err := epA.syncer.WaitForEpoch(ctx, 7); err != nil {
		t.Fatalf("Phase C epA.syncer.WaitForEpoch(7) error: %v", err)
	}
	if err := epB.syncer.WaitForEpoch(ctx, 7); err != nil {
		t.Fatalf("Phase C epB.syncer.WaitForEpoch(7) error: %v", err)
	}

	for _, tc := range []struct {
		name string
		ep   *failureSimEndpoint
	}{{"A", epA}, {"B", epB}} {
		st := tc.ep.syncer.Status()
		if st.LeaseExpired {
			t.Errorf("Phase C node %s Status().LeaseExpired = true, want false", tc.name)
		}
		if st.Epoch != 7 {
			t.Errorf("Phase C node %s Status().Epoch = %d, want 7", tc.name, st.Epoch)
		}
		if got := len(tc.ep.backend.Peers()); got != 1 {
			t.Errorf("Phase C node %s len(backend.Peers()) = %d, want 1", tc.name, got)
		}
	}

	pskRecovered := waitForMatchingPSK(t, epA, epB, pskDuringOutage, 3*time.Second)
	assertAEADRoundTrip(t, pskRecovered, epA.wgPub, epB.wgPub, mgmtA, mgmtB, []byte("post-recovery-fresh-pq-psk"))
}

func TestCoordFailure_StaleBackupRollbackLockoutAndBumpEpochRecovery(t *testing.T) {
	t.Parallel()

	ctx, cancel := context.WithTimeout(t.Context(), 20*time.Second)
	defer cancel()

	const leaseTTL = 24 * time.Hour
	tmpDir := t.TempDir()
	clk := &fullStackClock{now: time.Unix(1_700_000_000, 0).UTC()}

	signerPath := filepath.Join(tmpDir, "coord-signer-v1.json")
	signer, err := keytable.GenerateSignerV1("coord-rollback-v1")
	if err != nil {
		t.Fatalf("GenerateSignerV1() error: %v", err)
	}
	if err := keytable.SaveSignerV1(signerPath, signer); err != nil {
		t.Fatalf("SaveSignerV1() error: %v", err)
	}
	verifier, err := keytable.NewVerifier(rcnpb.CryptoSuiteVersion_CRYPTO_SUITE_VERSION_V1, signer.PublicKeyV1())
	if err != nil {
		t.Fatalf("NewVerifier() error: %v", err)
	}

	liveDBPath := filepath.Join(tmpDir, "coord-live.sqlite")
	backupDBPath := filepath.Join(tmpDir, "coord-backup-epoch6.sqlite")

	coord := &restartableSQLiteCoord{
		t:          t,
		dbPath:     liveDBPath,
		signerPath: signerPath,
		leaseTTL:   leaseTTL,
		clock:      clk,
	}
	coord.start()
	t.Cleanup(coord.stop)

	grpcConn, err := grpc.NewClient(
		"passthrough:///bufnet",
		grpc.WithContextDialer(coord.dial),
		grpc.WithTransportCredentials(insecure.NewCredentials()),
	)
	if err != nil {
		t.Fatalf("grpc.NewClient() error: %v", err)
	}
	t.Cleanup(func() {
		if closeErr := grpcConn.Close(); closeErr != nil {
			t.Errorf("grpcConn.Close() error: %v", closeErr)
		}
	})
	coordClient := rcnpb.NewCoordinationClient(grpcConn)

	mgmtA := keytable.IPv4(10, 253, 81, 1)
	mgmtB := keytable.IPv4(10, 253, 81, 2)
	epA := startFailureSimEndpoint(t, ctx, tmpDir, "rb-a", 1, mgmtA, coordClient, verifier, clk.Now)
	epB := startFailureSimEndpoint(t, ctx, tmpDir, "rb-b", 2, mgmtB, coordClient, verifier, clk.Now)

	// Advance coord to epoch 6: 2 enrollments + 4 lease refreshes.
	if _, err := coord.Store().EnrollNode(1, epA.wgPub, mgmtA, []*rcnpb.UnderlayEndpoint{{Host: epA.udpHost, Port: epA.udpPort}}, "us-east"); err != nil {
		t.Fatalf("EnrollNode(A) error: %v", err)
	}
	if _, err := coord.Store().EnrollNode(2, epB.wgPub, mgmtB, []*rcnpb.UnderlayEndpoint{{Host: epB.udpHost, Port: epB.udpPort}}, "us-west"); err != nil {
		t.Fatalf("EnrollNode(B) error: %v", err)
	}
	for range 4 {
		clk.Advance(time.Minute)
		if _, err := coord.Store().RefreshLease(); err != nil {
			t.Fatalf("RefreshLease(to epoch 6) error: %v", err)
		}
	}

	// Cleanly snapshot the SQLite DB at epoch 6 (stop ensures WAL is checkpointed).
	coord.stop()
	copyFileAtomic(t, liveDBPath, backupDBPath)

	// Resume live coord and advance to epoch 10.
	coord.start()
	for range 4 {
		clk.Advance(time.Minute)
		if _, err := coord.Store().RefreshLease(); err != nil {
			t.Fatalf("RefreshLease(to epoch 10) error: %v", err)
		}
	}

	// Both live endpoints sync epoch 10 and persist coord.last_seen_epoch = 10 in SQLite.
	if err := epA.syncer.WaitForEpoch(ctx, 10); err != nil {
		t.Fatalf("epA.syncer.WaitForEpoch(10) error: %v", err)
	}
	if err := epB.syncer.WaitForEpoch(ctx, 10); err != nil {
		t.Fatalf("epB.syncer.WaitForEpoch(10) error: %v", err)
	}
	for _, tc := range []struct {
		name string
		ep   *failureSimEndpoint
	}{{"A", epA}, {"B", epB}} {
		val := tc.ep.db.GetKeyString(syncer.LastSeenEpochSettingKey)
		if val != "10" {
			t.Fatalf("node %s persisted %s = %q, want \"10\"", tc.name, syncer.LastSeenEpochSettingKey, val)
		}
	}

	// Catastrophic disk loss: restore coord from the stale epoch-6 backup DB.
	coord.stop()
	for _, suffix := range []string{"-wal", "-shm"} {
		_ = os.Remove(liveDBPath + suffix) // Remove any stale WAL/SHM sidecars before restore.
	}
	copyFileAtomic(t, backupDBPath, liveDBPath)
	coord.start()

	// Restored coord runs RefreshLease -> produces epoch 7 (valid sig + lease, but <= 10).
	clk.Advance(time.Minute)
	staleSKT, err := coord.Store().RefreshLease()
	if err != nil {
		t.Fatalf("restored coord RefreshLease() error: %v", err)
	}
	staleKT, err := verifier.VerifySignedKeyTable(staleSKT, clk.Now(), 0)
	if err != nil {
		t.Fatalf("VerifySignedKeyTable(stale epoch 7) error: %v", err)
	}
	if staleKT.Epoch != 7 {
		t.Fatalf("restored coord RefreshLease() epoch = %d, want 7", staleKT.Epoch)
	}

	// Both endpoints must reject the epoch-7 table with anti-rollback ErrEpochRollback.
	if err := epA.syncer.ApplySignedTable(staleSKT); !errors.Is(err, keytable.ErrEpochRollback) {
		t.Errorf("epA.syncer.ApplySignedTable(epoch 7) error = %v, want %v", err, keytable.ErrEpochRollback)
	}
	if err := epB.syncer.ApplySignedTable(staleSKT); !errors.Is(err, keytable.ErrEpochRollback) {
		t.Errorf("epB.syncer.ApplySignedTable(epoch 7) error = %v, want %v", err, keytable.ErrEpochRollback)
	}
	if got := epA.syncer.Status().Epoch; got != 10 {
		t.Errorf("epA.syncer.Status().Epoch after rejected rollback = %d, want 10", got)
	}
	if got := epB.syncer.Status().Epoch; got != 10 {
		t.Errorf("epB.syncer.Status().Epoch after rejected rollback = %d, want 10", got)
	}

	// Operator executes emergency BumpEpoch(100) on the restored coordinator store.
	clk.Advance(time.Minute)
	if _, err := coord.Store().BumpEpoch(100); err != nil {
		t.Fatalf("coord.Store().BumpEpoch(100) error: %v", err)
	}

	// Both endpoints immediately accept epoch 100 and persist last_seen_epoch = 100
	// without wiping endpoint state or relaxing anti-rollback.
	if err := epA.syncer.WaitForEpoch(ctx, 100); err != nil {
		t.Fatalf("epA.syncer.WaitForEpoch(100) error: %v", err)
	}
	if err := epB.syncer.WaitForEpoch(ctx, 100); err != nil {
		t.Fatalf("epB.syncer.WaitForEpoch(100) error: %v", err)
	}

	for _, tc := range []struct {
		name string
		ep   *failureSimEndpoint
	}{{"A", epA}, {"B", epB}} {
		val := tc.ep.db.GetKeyString(syncer.LastSeenEpochSettingKey)
		if val != "100" {
			t.Errorf("node %s persisted %s = %q, want \"100\"", tc.name, syncer.LastSeenEpochSettingKey, val)
		}
		if st := tc.ep.syncer.Status(); st.LeaseExpired || st.Epoch != 100 {
			t.Errorf("node %s Status() = (epoch=%d leaseExpired=%v), want (100, false)", tc.name, st.Epoch, st.LeaseExpired)
		}
		if got := len(tc.ep.backend.Peers()); got != 1 {
			t.Errorf("node %s len(backend.Peers()) = %d, want 1", tc.name, got)
		}
	}
}

func TestCoordFailure_OutOfBandCRDTRevocationDuringOutage(t *testing.T) {
	t.Parallel()

	ctx, cancel := context.WithTimeout(t.Context(), 20*time.Second)
	defer cancel()

	const leaseTTL = 24 * time.Hour
	tmpDir := t.TempDir()
	clk := &fullStackClock{now: time.Unix(1_700_000_000, 0).UTC()}

	signerPath := filepath.Join(tmpDir, "coord-signer-v1.json")
	signer, err := keytable.GenerateSignerV1("coord-crdt-outage-v1")
	if err != nil {
		t.Fatalf("GenerateSignerV1() error: %v", err)
	}
	if err := keytable.SaveSignerV1(signerPath, signer); err != nil {
		t.Fatalf("SaveSignerV1() error: %v", err)
	}
	verifier, err := keytable.NewVerifier(rcnpb.CryptoSuiteVersion_CRYPTO_SUITE_VERSION_V1, signer.PublicKeyV1())
	if err != nil {
		t.Fatalf("NewVerifier() error: %v", err)
	}

	coord := &restartableSQLiteCoord{
		t:          t,
		dbPath:     filepath.Join(tmpDir, "coord-crdt.sqlite"),
		signerPath: signerPath,
		leaseTTL:   leaseTTL,
		clock:      clk,
	}
	coord.start()
	t.Cleanup(coord.stop)

	grpcConn, err := grpc.NewClient(
		"passthrough:///bufnet",
		grpc.WithContextDialer(coord.dial),
		grpc.WithTransportCredentials(insecure.NewCredentials()),
	)
	if err != nil {
		t.Fatalf("grpc.NewClient() error: %v", err)
	}
	t.Cleanup(func() {
		if closeErr := grpcConn.Close(); closeErr != nil {
			t.Errorf("grpcConn.Close() error: %v", closeErr)
		}
	})
	coordClient := rcnpb.NewCoordinationClient(grpcConn)

	keyA := testWGKey(0x51)
	keyB := testWGKey(0x52)
	keyC := testWGKey(0x53)
	if _, err := coord.Store().EnrollNode(1, keyA, keytable.IPv4(10, 253, 82, 1), []*rcnpb.UnderlayEndpoint{{Host: "198.51.100.1", Port: 51820}}, "us-east"); err != nil {
		t.Fatalf("EnrollNode(A) error: %v", err)
	}
	if _, err := coord.Store().EnrollNode(2, keyB, keytable.IPv4(10, 253, 82, 2), []*rcnpb.UnderlayEndpoint{{Host: "198.51.100.2", Port: 51820}}, "us-east"); err != nil {
		t.Fatalf("EnrollNode(B) error: %v", err)
	}
	if _, err := coord.Store().EnrollNode(3, keyC, keytable.IPv4(10, 253, 82, 3), []*rcnpb.UnderlayEndpoint{{Host: "198.51.100.3", Port: 51820}}, "us-east"); err != nil {
		t.Fatalf("EnrollNode(C) error: %v", err)
	}

	backendA := wireguard.NewMemoryBackend()
	backendB := wireguard.NewMemoryBackend()
	syncerA, err := syncer.New(syncer.Config{
		Client:           coordClient,
		Verifier:         verifier,
		Backend:          backendA,
		SelfPubKey:       keyA,
		Now:              clk.Now,
		WatchdogInterval: 20 * time.Millisecond,
	})
	if err != nil {
		t.Fatalf("syncer.New(A) error: %v", err)
	}
	syncerB, err := syncer.New(syncer.Config{
		Client:           coordClient,
		Verifier:         verifier,
		Backend:          backendB,
		SelfPubKey:       keyB,
		Now:              clk.Now,
		WatchdogInterval: 20 * time.Millisecond,
	})
	if err != nil {
		t.Fatalf("syncer.New(B) error: %v", err)
	}

	ctxA, cancelA := context.WithCancel(ctx)
	ctxB, cancelB := context.WithCancel(ctx)
	var wgA, wgB sync.WaitGroup
	wgA.Add(1)
	go func() {
		defer wgA.Done()
		_ = syncerA.Run(ctxA)
	}()
	wgB.Add(1)
	go func() {
		defer wgB.Done()
		_ = syncerB.Run(ctxB)
	}()
	t.Cleanup(func() {
		cancelA()
		cancelB()
		wgA.Wait()
		wgB.Wait()
	})

	if err := syncerA.WaitForEpoch(ctx, 3); err != nil {
		t.Fatalf("syncerA.WaitForEpoch(3) error: %v", err)
	}
	if err := syncerB.WaitForEpoch(ctx, 3); err != nil {
		t.Fatalf("syncerB.WaitForEpoch(3) error: %v", err)
	}

	var pskA, pskC [32]byte
	for i := range pskA {
		pskA[i] = byte(0xA1 + i)
		pskC[i] = byte(0xC1 + i)
	}
	if err := syncerB.SetPeerPSK(keyA, pskA); err != nil {
		t.Fatalf("syncerB.SetPeerPSK(A) error: %v", err)
	}
	if err := syncerB.SetPeerPSK(keyC, pskC); err != nil {
		t.Fatalf("syncerB.SetPeerPSK(C) error: %v", err)
	}

	// Disconnect B from coord right before C is revoked so B misses epoch 4.
	cancelB()
	wgB.Wait()

	// Revoke Node C on coord -> Node A receives epoch 4 + coord-signed RevocationCertificate.
	if _, err := coord.Store().RevokeNode(3); err != nil {
		t.Fatalf("RevokeNode(C) error: %v", err)
	}
	if err := syncerA.WaitForEpoch(ctx, 4); err != nil {
		t.Fatalf("syncerA.WaitForEpoch(4) error: %v", err)
	}
	certs := coord.Store().RevocationCerts()
	if len(certs) != 1 || certs[0].WGPublicKey != keyC {
		t.Fatalf("coord.Store().RevocationCerts() = %+v, want 1 cert for Node C", certs)
	}
	revCertC := certs[0]
	if err := crdt.VerifyRevocationCert(verifier, revCertC); err != nil {
		t.Fatalf("crdt.VerifyRevocationCert(C) error: %v", err)
	}
	if added, err := syncerA.MergeRevocationCert(revCertC); err != nil || !added {
		t.Fatalf("syncerA.MergeRevocationCert(C) = (%v, %v), want (true, nil)", added, err)
	}

	// Kill coord completely BEFORE Node B could ever sync epoch 4.
	coord.stop()

	// Advance clock 6 hours (within 24h survival window) while coord is completely dead.
	clk.Advance(6 * time.Hour)
	if expired, err := syncerB.CheckLease(); err != nil || expired {
		t.Fatalf("syncerB.CheckLease(t+6h) = (%v, %v), want (false, nil)", expired, err)
	}
	if _, ok := backendB.PeerByKey(keyC); !ok {
		t.Fatal("Node B unexpectedly dropped Node C before receiving out-of-band cert")
	}

	// Forged revocation cert must be rejected even during coord outage.
	forged := *revCertC
	forged.RevokedEpoch++
	if added, err := syncerB.MergeRevocationCert(&forged); !errors.Is(err, keytable.ErrInvalidSignature) || added {
		t.Fatalf("syncerB.MergeRevocationCert(forged) = (%v, %v), want (false, %v)", added, err, keytable.ErrInvalidSignature)
	}

	// Node A gossips the coord-signed RevocationCertificate to Node B while coord is dead.
	gossipCerts := syncerA.Revocations().Certificates()
	if len(gossipCerts) != 1 {
		t.Fatalf("Node A Revocations().Certificates() len = %d, want 1", len(gossipCerts))
	}
	added, err := syncerB.MergeRevocationCert(gossipCerts[0])
	if err != nil || !added {
		t.Fatalf("syncerB.MergeRevocationCert(C) = (%v, %v), want (true, nil)", added, err)
	}

	// Assert Node B immediately cuts off Node C and zeroes its PSK while keeping Node A intact.
	if _, ok := backendB.PeerByKey(keyC); ok {
		t.Fatal("Node B still has revoked Node C in WireGuard backend after out-of-band revocation")
	}
	peerA, ok := backendB.PeerByKey(keyA)
	if !ok || peerA.PresharedKey != pskA {
		t.Fatalf("Node B peer A = (%+v, %v), want intact peer with pskA", peerA, ok)
	}
	if st := syncerB.Status(); st.PeerCount != 1 || st.PSKPeerCount != 1 {
		t.Fatalf("Node B Status() = (peers=%d pskPeers=%d), want (1, 1)", st.PeerCount, st.PSKPeerCount)
	}
	if err := syncerB.SetPeerPSK(keyC, pskC); !errors.Is(err, syncer.ErrPeerNotActive) {
		t.Errorf("syncerB.SetPeerPSK(revoked C) error = %v, want %v", err, syncer.ErrPeerNotActive)
	}
}

type raftCoordNode struct {
	id         raft.NodeID
	addr       string
	wal        *raft.SQLiteWAL
	sqlStore   *store.SQLiteStore
	raftStore  *raft.RaftStore
	transport  *raft.HTTPTransport
	httpServer *http.Server
	grpcLis    *bufconn.Listener
	grpcServer *grpc.Server
	cancel     context.CancelFunc
	wg         sync.WaitGroup

	mu      sync.RWMutex
	running bool
}

func (n *raftCoordNode) isRunning() bool {
	n.mu.RLock()
	defer n.mu.RUnlock()
	return n.running
}

func (n *raftCoordNode) dialGRPC(ctx context.Context) (net.Conn, error) {
	n.mu.RLock()
	running := n.running
	lis := n.grpcLis
	n.mu.RUnlock()
	if !running || lis == nil {
		return nil, net.ErrClosed
	}
	return lis.DialContext(ctx)
}

func (n *raftCoordNode) stop(t *testing.T) {
	t.Helper()
	n.mu.Lock()
	if !n.running {
		n.mu.Unlock()
		return
	}
	n.running = false
	lis := n.grpcLis
	n.grpcLis = nil
	n.mu.Unlock()

	n.cancel()
	n.grpcServer.Stop()
	if lis != nil {
		if err := lis.Close(); err != nil && !errors.Is(err, net.ErrClosed) {
			t.Errorf("replica %d grpc bufconn.Close() error: %v", n.id, err)
		}
	}
	if err := n.httpServer.Close(); err != nil && !errors.Is(err, http.ErrServerClosed) {
		t.Errorf("replica %d httpServer.Close() error: %v", n.id, err)
	}
	n.transport.Close()
	n.wg.Wait()
	if err := n.raftStore.Close(); err != nil {
		t.Errorf("replica %d raftStore.Close() error: %v", n.id, err)
	}
	if err := n.wal.Close(); err != nil {
		t.Errorf("replica %d wal.Close() error: %v", n.id, err)
	}
}

func TestCoordFailure_ThreeNodeEtcdRaftLeaderKillZeroDataDisruption(t *testing.T) {
	t.Parallel()

	ctx, cancel := context.WithTimeout(t.Context(), 30*time.Second)
	defer cancel()

	tmpDir := t.TempDir()
	signer, err := keytable.GenerateSignerV1("coord-raft-ha-v1")
	if err != nil {
		t.Fatalf("GenerateSignerV1() error: %v", err)
	}
	verifier, err := keytable.NewVerifier(rcnpb.CryptoSuiteVersion_CRYPTO_SUITE_VERSION_V1, signer.PublicKeyV1())
	if err != nil {
		t.Fatalf("NewVerifier() error: %v", err)
	}

	ca, err := auth.GenerateCA("mockmesh-raft-ca", time.Hour)
	if err != nil {
		t.Fatalf("GenerateCA() error: %v", err)
	}
	certPEM, keyPEM, err := ca.IssueServerCert([]string{"localhost"}, []net.IP{net.ParseIP("127.0.0.1")}, time.Hour)
	if err != nil {
		t.Fatalf("IssueServerCert() error: %v", err)
	}
	serverCert, err := tls.X509KeyPair(certPEM, keyPEM)
	if err != nil {
		t.Fatalf("X509KeyPair() error: %v", err)
	}
	caPool := x509.NewCertPool()
	if !caPool.AppendCertsFromPEM(ca.CertPEM) {
		t.Fatal("caPool.AppendCertsFromPEM() returned false")
	}
	serverTLS := &tls.Config{
		MinVersion:   tls.VersionTLS13,
		Certificates: []tls.Certificate{serverCert},
	}
	clientTLS := &tls.Config{
		MinVersion: tls.VersionTLS13,
		RootCAs:    caPool,
	}

	peerIDs := []raft.NodeID{1, 2, 3}
	addrs := make(map[raft.NodeID]string, len(peerIDs))
	peerAddrs := make(map[raft.NodeID]string, len(peerIDs))
	reserved := make([]net.Listener, 0, len(peerIDs))
	for _, id := range peerIDs {
		l, listenErr := net.Listen("tcp", "127.0.0.1:0")
		if listenErr != nil {
			t.Fatalf("reserve port for replica %d: %v", id, listenErr)
		}
		addrs[id] = l.Addr().String()
		peerAddrs[id] = "https://" + l.Addr().String()
		reserved = append(reserved, l)
	}
	for _, l := range reserved {
		_ = l.Close()
	}

	replicas := make(map[raft.NodeID]*raftCoordNode, len(peerIDs))
	for _, id := range peerIDs {
		repDir := filepath.Join(tmpDir, fmt.Sprintf("replica-%d", id))
		if err := os.MkdirAll(repDir, 0o700); err != nil {
			t.Fatalf("MkdirAll(%s) error: %v", repDir, err)
		}
		wal, err := raft.NewSQLiteWAL(filepath.Join(repDir, "raft-wal.db"))
		if err != nil {
			t.Fatalf("NewSQLiteWAL(%d) error: %v", id, err)
		}
		applyClock := raft.NewApplyClock(time.Now)
		sqlStore, err := store.NewSQLiteStore(filepath.Join(repDir, "coord.db"), signer, time.Hour, applyClock.Now)
		if err != nil {
			_ = wal.Close()
			t.Fatalf("NewSQLiteStore(%d) error: %v", id, err)
		}
		tr, err := raft.NewHTTPTransport(raft.HTTPTransportConfig{
			PeerAddrs: peerAddrs,
			ClientTLS: clientTLS,
			Timeout:   time.Second,
		})
		if err != nil {
			_ = sqlStore.Close()
			_ = wal.Close()
			t.Fatalf("NewHTTPTransport(%d) error: %v", id, err)
		}
		rs, err := raft.NewRaftStore(raft.RaftStoreConfig{
			NodeConfig: raft.Config{
				ID:           id,
				Peers:        peerIDs,
				Transport:    tr,
				Storage:      wal,
				TickInterval: 50 * time.Millisecond,
				RPCTimeout:   time.Second,
			},
			Backing:        sqlStore,
			ApplyClock:     applyClock,
			ProposeTimeout: 5 * time.Second,
		})
		if err != nil {
			tr.Close()
			_ = sqlStore.Close()
			_ = wal.Close()
			t.Fatalf("NewRaftStore(%d) error: %v", id, err)
		}
		coordSrv, err := server.New(rs, mockmesh.MetadataAuthenticator{})
		if err != nil {
			tr.Close()
			_ = rs.Close()
			_ = wal.Close()
			t.Fatalf("server.New(%d) error: %v", id, err)
		}

		rawLis, err := net.Listen("tcp", addrs[id])
		if err != nil {
			tr.Close()
			_ = rs.Close()
			_ = wal.Close()
			t.Fatalf("net.Listen(%d, %q) error: %v", id, addrs[id], err)
		}
		tlsLis := tls.NewListener(rawLis, serverTLS.Clone())
		httpSrv := &http.Server{
			Handler:           tr.Handler(rs.Node()),
			ReadHeaderTimeout: 2 * time.Second,
		}

		grpcLis := bufconn.Listen(1 << 20)
		grpcSrv := grpc.NewServer()
		coordSrv.Register(grpcSrv)

		repCtx, repCancel := context.WithCancel(context.Background())
		node := &raftCoordNode{
			id:         id,
			addr:       rawLis.Addr().String(),
			wal:        wal,
			sqlStore:   sqlStore,
			raftStore:  rs,
			transport:  tr,
			httpServer: httpSrv,
			grpcLis:    grpcLis,
			grpcServer: grpcSrv,
			cancel:     repCancel,
			running:    true,
		}
		node.wg.Add(3)
		go func(n *raftCoordNode) {
			defer n.wg.Done()
			if serveErr := n.httpServer.Serve(tlsLis); serveErr != nil && !errors.Is(serveErr, http.ErrServerClosed) {
				t.Errorf("replica %d http.Serve() error: %v", n.id, serveErr)
			}
		}(node)
		go func(n *raftCoordNode) {
			defer n.wg.Done()
			if runErr := n.raftStore.Run(repCtx); runErr != nil && !errors.Is(runErr, context.Canceled) {
				t.Errorf("replica %d RaftStore.Run() error: %v", n.id, runErr)
			}
		}(node)
		go func(n *raftCoordNode, l *bufconn.Listener) {
			defer n.wg.Done()
			if serveErr := n.grpcServer.Serve(l); serveErr != nil && !errors.Is(serveErr, grpc.ErrServerStopped) {
				return
			}
		}(node, grpcLis)

		replicas[id] = node
	}
	t.Cleanup(func() {
		for _, rep := range replicas {
			rep.stop(t)
		}
	})

	findLeader := func(exclude raft.NodeID) *raftCoordNode {
		t.Helper()
		deadline := time.Now().Add(8 * time.Second)
		for time.Now().Before(deadline) {
			for _, id := range peerIDs {
				rep := replicas[id]
				if id == exclude || !rep.isRunning() {
					continue
				}
				if rep.raftStore.Node().Status().Role == raft.RoleLeader {
					return rep
				}
			}
			time.Sleep(15 * time.Millisecond)
		}
		t.Fatalf("no Raft leader elected (excluding %d)", exclude)
		return nil
	}

	// VIP/failover gRPC dialer targeting the current live Raft leader.
	clusterDial := func(dialCtx context.Context, _ string) (net.Conn, error) {
		for _, id := range peerIDs {
			rep := replicas[id]
			if !rep.isRunning() {
				continue
			}
			if rep.raftStore.Node().Status().Role == raft.RoleLeader {
				return rep.dialGRPC(dialCtx)
			}
		}
		return nil, net.ErrClosed
	}

	oldLeader := findLeader(0)

	grpcConn, err := grpc.NewClient(
		"passthrough:///raft-vip",
		grpc.WithContextDialer(clusterDial),
		grpc.WithTransportCredentials(insecure.NewCredentials()),
	)
	if err != nil {
		t.Fatalf("grpc.NewClient() error: %v", err)
	}
	t.Cleanup(func() {
		if closeErr := grpcConn.Close(); closeErr != nil {
			t.Errorf("grpcConn.Close() error: %v", closeErr)
		}
	})
	coordClient := rcnpb.NewCoordinationClient(grpcConn)

	mgmtA := keytable.IPv4(10, 253, 83, 1)
	mgmtB := keytable.IPv4(10, 253, 83, 2)
	epA := startFailureSimEndpoint(t, ctx, tmpDir, "raft-a", 1, mgmtA, coordClient, verifier, time.Now)
	epB := startFailureSimEndpoint(t, ctx, tmpDir, "raft-b", 2, mgmtB, coordClient, verifier, time.Now)

	mutateOnLeader := func(exclude raft.NodeID, desc string, fn func(*raft.RaftStore) error) *raftCoordNode {
		t.Helper()
		deadline := time.Now().Add(10 * time.Second)
		for time.Now().Before(deadline) {
			leader := findLeader(exclude)
			err := fn(leader.raftStore)
			if err == nil {
				return leader
			}
			if errors.Is(err, raft.ErrNotLeader) {
				time.Sleep(25 * time.Millisecond)
				continue
			}
			t.Fatalf("%s error: %v", desc, err)
		}
		t.Fatalf("%s failed: repeated raft.ErrNotLeader", desc)
		return nil
	}

	// Enroll Node A & Node B with real UDP underlays and ML-KEM-1024 keys via Raft leader (epochs 1..6).
	oldLeader = mutateOnLeader(0, "EnrollNode(A)", func(rs *raft.RaftStore) error {
		_, err := rs.EnrollNode(1, epA.wgPub, mgmtA, []*rcnpb.UnderlayEndpoint{{Host: epA.udpHost, Port: epA.udpPort}}, "us-east")
		return err
	})
	oldLeader = mutateOnLeader(0, "SetMLKEMCommitment(A)", func(rs *raft.RaftStore) error {
		_, err := rs.SetMLKEMCommitment(1, epA.mlkemKP.CommitmentSHA256())
		return err
	})
	oldLeader = mutateOnLeader(0, "EnrollNode(B)", func(rs *raft.RaftStore) error {
		_, err := rs.EnrollNode(2, epB.wgPub, mgmtB, []*rcnpb.UnderlayEndpoint{{Host: epB.udpHost, Port: epB.udpPort}}, "us-west")
		return err
	})
	oldLeader = mutateOnLeader(0, "SetMLKEMCommitment(B)", func(rs *raft.RaftStore) error {
		_, err := rs.SetMLKEMCommitment(2, epB.mlkemKP.CommitmentSHA256())
		return err
	})
	oldLeader = mutateOnLeader(0, "RegisterMLKEMKey(A)", func(rs *raft.RaftStore) error {
		_, err := rs.RegisterMLKEMKey(1, epA.mlkemKP.EncapsulationKeyBytes())
		return err
	})
	oldLeader = mutateOnLeader(0, "RegisterMLKEMKey(B)", func(rs *raft.RaftStore) error {
		_, err := rs.RegisterMLKEMKey(2, epB.mlkemKP.EncapsulationKeyBytes())
		return err
	})

	if err := epA.syncer.WaitForEpoch(ctx, 6); err != nil {
		t.Fatalf("epA.syncer.WaitForEpoch(6) error: %v", err)
	}
	if err := epB.syncer.WaitForEpoch(ctx, 6); err != nil {
		t.Fatalf("epB.syncer.WaitForEpoch(6) error: %v", err)
	}

	// Verify live PQ PSKs and data plane before killing the Raft leader.
	pskBeforeKill := waitForMatchingPSK(t, epA, epB, [pqpsk.PSKSize]byte{}, 3*time.Second)
	assertAEADRoundTrip(t, pskBeforeKill, epA.wgPub, epB.wgPub, mgmtA, mgmtB, []byte("pre-leader-kill-data"))

	// Kill the Raft leader mid-flight.
	oldLeader = findLeader(0)
	oldLeaderID := oldLeader.id
	oldLeader.stop(t)

	// Confirm the remaining 2 replicas elect a new leader with zero split-brain.
	newLeader := findLeader(oldLeaderID)
	if newLeader.id == oldLeaderID {
		t.Fatalf("new leader ID %d equals killed leader ID", newLeader.id)
	}

	// Verify zero data-plane interruption: peers stay intact and live PQ PSK rotates cleanly.
	if len(epA.backend.Peers()) != 1 || len(epB.backend.Peers()) != 1 {
		t.Fatalf("peer counts after leader kill = (%d, %d), want (1, 1)", len(epA.backend.Peers()), len(epB.backend.Peers()))
	}
	pskDuringFailover := waitForMatchingPSK(t, epA, epB, pskBeforeKill, 3*time.Second)
	assertAEADRoundTrip(t, pskDuringFailover, epA.wgPub, epB.wgPub, mgmtA, mgmtB, []byte("during-raft-failover-data"))

	// Commit a new AllocateClientIP mutation via the newly elected Raft leader (epoch 7).
	newClientIP := keytable.IPv4(10, 128, 9, 10)
	newLeader = mutateOnLeader(oldLeaderID, "newLeader.raftStore.AllocateClientIP(1, 10.128.9.10)", func(rs *raft.RaftStore) error {
		_, err := rs.AllocateClientIP(1, newClientIP)
		return err
	})

	// Wait for both surviving Raft replicas to apply the same commit index and assert zero split-brain.
	commitIdx := newLeader.raftStore.Node().Status().CommitIndex
	waitUntilCond(t, 5*time.Second, "surviving Raft replicas convergence", func() bool {
		for _, id := range peerIDs {
			rep := replicas[id]
			if !rep.isRunning() {
				continue
			}
			if rep.raftStore.Node().Status().LastApplied < commitIdx {
				return false
			}
		}
		return true
	})

	var refKT *rcnpb.KeyTable
	for _, id := range peerIDs {
		rep := replicas[id]
		if !rep.isRunning() {
			continue
		}
		kt, vErr := verifier.VerifySignedKeyTable(rep.raftStore.Latest(), time.Now(), 0)
		if vErr != nil {
			t.Fatalf("surviving replica %d VerifySignedKeyTable() error: %v", id, vErr)
		}
		if kt.Epoch != 7 {
			t.Fatalf("surviving replica %d epoch = %d, want 7", id, kt.Epoch)
		}
		if refKT == nil {
			refKT = kt
		} else if !proto.Equal(kt, refKT) {
			t.Fatalf("surviving replica %d KeyTable diverged from replica ref (split-brain)", id)
		}
	}

	// Both endpoints automatically reconnect to the surviving leader and receive epoch 7.
	if err := epA.syncer.WaitForEpoch(ctx, 7); err != nil {
		t.Fatalf("epA.syncer.WaitForEpoch(7) error: %v", err)
	}
	if err := epB.syncer.WaitForEpoch(ctx, 7); err != nil {
		t.Fatalf("epB.syncer.WaitForEpoch(7) error: %v", err)
	}

	peerAOnB, ok := epB.backend.PeerByKey(epA.wgPub)
	if !ok {
		t.Fatal("epB.backend missing Node A after Raft failover update")
	}
	if !slices.Contains(peerAOnB.AllowedIPs, newClientIP) {
		t.Errorf("epB.backend Node A AllowedIPs = %v, want %s (%d)", peerAOnB.AllowedIPs, keytable.FormatIPv4(newClientIP), newClientIP)
	}
}
