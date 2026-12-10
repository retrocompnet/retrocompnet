package mockmesh_test

import (
	"bytes"
	"context"
	"crypto/sha256"
	"encoding/base64"
	"encoding/binary"
	"errors"
	"fmt"
	"net"
	"runtime"
	"slices"
	"strings"
	"sync"
	"sync/atomic"
	"testing"
	"time"

	"google.golang.org/grpc"
	"google.golang.org/grpc/codes"
	"google.golang.org/grpc/credentials/insecure"
	"google.golang.org/grpc/status"
	"google.golang.org/grpc/test/bufconn"
	"google.golang.org/protobuf/proto"

	"retrocomp.network/coord/server"
	"retrocomp.network/coord/store"
	"retrocomp.network/endpoint/pqdaemon"
	"retrocomp.network/endpoint/syncer"
	"retrocomp.network/endpoint/wireguard"
	rcnpb "retrocomp.network/librcn-api"
	"retrocomp.network/pkg/keytable"
	"retrocomp.network/pkg/pqpsk"
	"retrocomp.network/testing/mockmesh"
)

type atomicClock struct {
	mu  sync.RWMutex
	now time.Time
}

func newAtomicClock(start time.Time) *atomicClock {
	return &atomicClock{now: start}
}

func (c *atomicClock) Now() time.Time {
	c.mu.RLock()
	defer c.mu.RUnlock()
	return c.now
}

func (c *atomicClock) Advance(d time.Duration) {
	c.mu.Lock()
	defer c.mu.Unlock()
	c.now = c.now.Add(d)
}

func wgKeyForNode(nodeID uint64) [keytable.WGKeySize]byte {
	var buf [16]byte
	copy(buf[:8], "rcn-node")
	binary.BigEndian.PutUint64(buf[8:], nodeID)
	sum := sha256.Sum256(buf[:])
	sum[keytable.WGKeySize-1] &= 0x7f
	return sum
}

func mgmtIPForNode(nodeID uint64) uint32 {
	idx := nodeID - 1
	return keytable.IPv4(10, 253, byte(idx/250), byte(idx%250+1))
}

func underlayForNode(nodeID uint64, port uint32) []*rcnpb.UnderlayEndpoint {
	idx := nodeID - 1
	return []*rcnpb.UnderlayEndpoint{
		{
			Host: fmt.Sprintf("198.51.%d.%d", idx/250, idx%250+1),
			Port: port,
		},
	}
}

func newCompactMemoryStore(t *testing.T, clk *atomicClock, leaseTTL time.Duration) (*store.MemoryStore, *keytable.Verifier) {
	t.Helper()

	signer, err := keytable.GenerateSignerV1("coord-scale-v1")
	if err != nil {
		t.Fatalf("keytable.GenerateSignerV1() error: %v", err)
	}
	verifier, err := keytable.NewVerifier(rcnpb.CryptoSuiteVersion_CRYPTO_SUITE_VERSION_V1, signer.PublicKeyV1())
	if err != nil {
		t.Fatalf("keytable.NewVerifier() error: %v", err)
	}
	st, err := store.NewMemoryStore(signer, leaseTTL, clk.Now)
	if err != nil {
		t.Fatalf("store.NewMemoryStore() error: %v", err)
	}
	st.SetCompactBroadcast(true)
	t.Cleanup(func() {
		if err := st.Close(); err != nil {
			t.Errorf("store.Close() error: %v", err)
		}
	})
	return st, verifier
}

func enrollPeers(t *testing.T, st *store.MemoryStore, count int) {
	t.Helper()

	for i := 1; i <= count; i++ {
		id := uint64(i)
		if _, err := st.EnrollNode(id, wgKeyForNode(id), mgmtIPForNode(id), underlayForNode(id, 51820), "sjc"); err != nil {
			t.Fatalf("EnrollNode(%d) error: %v", id, err)
		}
	}
}

type switchableDialer struct {
	mu  sync.RWMutex
	lis *bufconn.Listener
}

func (d *switchableDialer) Set(lis *bufconn.Listener) {
	d.mu.Lock()
	d.lis = lis
	d.mu.Unlock()
}

func (d *switchableDialer) DialContext(ctx context.Context, _ string) (net.Conn, error) {
	d.mu.RLock()
	lis := d.lis
	d.mu.RUnlock()
	if lis == nil {
		return nil, errors.New("coord server offline")
	}
	return lis.DialContext(ctx)
}

type fullSyncMeter struct {
	inFlight atomic.Int64
	peak     atomic.Int64
}

func (m *fullSyncMeter) recordEnter() {
	cur := m.inFlight.Add(1)
	for {
		prev := m.peak.Load()
		if cur <= prev || m.peak.CompareAndSwap(prev, cur) {
			break
		}
	}
}

func (m *fullSyncMeter) recordExit() {
	m.inFlight.Add(-1)
}

func (m *fullSyncMeter) Peak() int64 {
	return m.peak.Load()
}

type meteredServerStream struct {
	grpc.ServerStream
	meter *fullSyncMeter
}

func (s *meteredServerStream) SendMsg(m any) error {
	if upd, ok := m.(*rcnpb.KeyTableUpdate); ok {
		if _, isFull := upd.Update.(*rcnpb.KeyTableUpdate_FullTable); isFull {
			s.meter.recordEnter()
			defer s.meter.recordExit()
		}
	}
	return s.ServerStream.SendMsg(m)
}

func TestScale1000PeersCompactDeltaSyncAndOnDemandMLKEM(t *testing.T) {
	const (
		peerCount           = 1000
		maxCompactFullBytes = 180 * 1024
		maxDeltaBytes       = 8 * 1024
		mutationCount       = 15
	)

	ctx, cancel := context.WithTimeout(t.Context(), 180*time.Second)
	defer cancel()

	clk := newAtomicClock(time.Unix(1_700_000_000, 0).UTC())
	st, verifier := newCompactMemoryStore(t, clk, time.Hour)

	enrollStart := time.Now()
	enrollPeers(t, st, peerCount)
	enrollElapsed := time.Since(enrollStart)

	sampledNodes := []uint64{1, 2, 500, 1000}
	sampledKeys := make(map[uint64]*pqpsk.KeyPair, len(sampledNodes))
	for _, id := range sampledNodes {
		kp, err := pqpsk.GenerateKeyPair()
		if err != nil {
			t.Fatalf("pqpsk.GenerateKeyPair(node %d) error: %v", id, err)
		}
		sampledKeys[id] = kp
		if _, err := st.SetMLKEMCommitment(id, kp.CommitmentSHA256()); err != nil {
			t.Fatalf("SetMLKEMCommitment(%d) error: %v", id, err)
		}
		if _, err := st.RegisterMLKEMKey(id, kp.EncapsulationKeyBytes()); err != nil {
			t.Fatalf("RegisterMLKEMKey(%d) error: %v", id, err)
		}
	}

	fullSnapshot := st.Latest()
	fullSize := proto.Size(fullSnapshot)
	if fullSize >= maxCompactFullBytes {
		t.Fatalf("proto.Size(fullSnapshot) = %d B, want < %d B", fullSize, maxCompactFullBytes)
	}

	initialKT := &rcnpb.KeyTable{}
	if err := proto.Unmarshal(fullSnapshot.CanonicalPayload, initialKT); err != nil {
		t.Fatalf("proto.Unmarshal(fullSnapshot) error: %v", err)
	}
	if got := len(initialKT.Peers); got != peerCount {
		t.Fatalf("len(initialKT.Peers) = %d, want %d", got, peerCount)
	}
	initialEpoch := initialKT.Epoch

	for _, id := range sampledNodes {
		var rec *rcnpb.PeerRecord
		for _, p := range initialKT.Peers {
			if p.NodeId == id {
				rec = p
				break
			}
		}
		if rec == nil {
			t.Fatalf("sampled node %d missing from compact snapshot", id)
		}
		if !rec.MlkemKeyRegistered {
			t.Errorf("node %d MlkemKeyRegistered = false, want true", id)
		}
		if len(rec.MlkemPublicKey) != 0 {
			t.Errorf("node %d embedded MlkemPublicKey len = %d, want 0 in compact broadcast mode", id, len(rec.MlkemPublicKey))
		}
		wantCommit := sampledKeys[id].CommitmentSHA256()
		if gotCommit := rec.MlkemPubkeySha256; !bytes.Equal(gotCommit, wantCommit[:]) {
			t.Errorf("node %d MlkemPubkeySha256 mismatch in compact snapshot", id)
		}
	}

	srv, err := server.New(st, mockmesh.MetadataAuthenticator{})
	if err != nil {
		t.Fatalf("server.New() error: %v", err)
	}
	lis := bufconn.Listen(4 * 1024 * 1024)
	grpcServer := grpc.NewServer()
	srv.Register(grpcServer)

	serveDone := make(chan struct{})
	go func() {
		defer close(serveDone)
		if serveErr := grpcServer.Serve(lis); serveErr != nil && !errors.Is(serveErr, grpc.ErrServerStopped) {
			t.Errorf("grpcServer.Serve() error: %v", serveErr)
		}
	}()
	t.Cleanup(func() {
		grpcServer.Stop()
		if err := lis.Close(); err != nil && !errors.Is(err, net.ErrClosed) {
			t.Errorf("lis.Close() error: %v", err)
		}
		<-serveDone
	})

	conn, err := grpc.NewClient(
		"passthrough:///bufnet",
		grpc.WithContextDialer(func(dialCtx context.Context, _ string) (net.Conn, error) {
			return lis.DialContext(dialCtx)
		}),
		grpc.WithTransportCredentials(insecure.NewCredentials()),
	)
	if err != nil {
		t.Fatalf("grpc.NewClient() error: %v", err)
	}
	t.Cleanup(func() {
		if err := conn.Close(); err != nil {
			t.Errorf("conn.Close() error: %v", err)
		}
	})
	client := rcnpb.NewCoordinationClient(conn)

	var (
		lastKTMu sync.Mutex
		lastKT   *rcnpb.KeyTable
	)
	wgBackend := wireguard.NewMemoryBackend()
	epSyncer, err := syncer.New(syncer.Config{
		Client:       client,
		Verifier:     verifier,
		Backend:      wgBackend,
		SelfPubKey:   wgKeyForNode(1),
		Now:          clk.Now,
		UseDeltaSync: true,
		BackoffBase:  10 * time.Millisecond,
		BackoffMax:   100 * time.Millisecond,
		OnKeyTableApplied: func(kt *rcnpb.KeyTable) {
			lastKTMu.Lock()
			lastKT = proto.Clone(kt).(*rcnpb.KeyTable)
			lastKTMu.Unlock()
		},
	})
	if err != nil {
		t.Fatalf("syncer.New() error: %v", err)
	}

	syncCtx, syncCancel := context.WithCancel(ctx)
	syncDone := make(chan error, 1)
	go func() {
		syncDone <- epSyncer.Run(syncCtx)
	}()
	t.Cleanup(func() {
		syncCancel()
		if runErr := <-syncDone; runErr != nil && !errors.Is(runErr, context.Canceled) {
			t.Errorf("epSyncer.Run() error: %v", runErr)
		}
		if closeErr := epSyncer.Close(); closeErr != nil {
			t.Errorf("epSyncer.Close() error: %v", closeErr)
		}
	})

	if err := epSyncer.WaitForEpoch(ctx, initialEpoch); err != nil {
		t.Fatalf("WaitForEpoch(%d) error: %v", initialEpoch, err)
	}

	// Apply 15 mutations: 7 client IP allocations, 7 underlay updates, and 1 revocation (Node 500).
	for i := uint64(2); i <= 8; i++ {
		if _, err := st.AllocateClientIP(i, keytable.IPv4(10, 128, 1, byte(i))); err != nil {
			t.Fatalf("AllocateClientIP(%d) error: %v", i, err)
		}
	}
	for i := uint64(10); i <= 16; i++ {
		if _, err := st.UpdateUnderlay(i, []*rcnpb.UnderlayEndpoint{{Host: fmt.Sprintf("203.0.113.%d", i), Port: 51821}}); err != nil {
			t.Fatalf("UpdateUnderlay(%d) error: %v", i, err)
		}
	}
	if _, err := st.RevokeNode(500); err != nil {
		t.Fatalf("RevokeNode(500) error: %v", err)
	}

	finalEpoch := initialEpoch + mutationCount
	minDeltaSize := int(^uint(0) >> 1)
	maxDeltaSize := 0
	totalDeltaBytes := 0
	for base := initialEpoch; base < finalEpoch; base++ {
		sdelta, ok := st.DeltaSince(base)
		if !ok {
			t.Fatalf("st.DeltaSince(%d) = _, false; want true", base)
		}
		sz := proto.Size(sdelta)
		if sz >= maxDeltaBytes {
			t.Errorf("proto.Size(DeltaSince(%d)) = %d B, want < %d B", base, sz, maxDeltaBytes)
		}
		if sz < minDeltaSize {
			minDeltaSize = sz
		}
		if sz > maxDeltaSize {
			maxDeltaSize = sz
		}
		totalDeltaBytes += sz
	}

	if err := epSyncer.WaitForEpoch(ctx, finalEpoch); err != nil {
		t.Fatalf("WaitForEpoch(%d) error: %v", finalEpoch, err)
	}

	stStatus := epSyncer.Status()
	if stStatus.Epoch != finalEpoch {
		t.Errorf("Status().Epoch = %d, want %d", stStatus.Epoch, finalEpoch)
	}
	if stStatus.DeltasApplied < mutationCount {
		t.Errorf("Status().DeltasApplied = %d, want >= %d", stStatus.DeltasApplied, mutationCount)
	}
	if stStatus.FullTablesApplied != 1 {
		t.Errorf("Status().FullTablesApplied = %d, want 1", stStatus.FullTablesApplied)
	}
	if stStatus.PeerCount != peerCount-2 {
		t.Errorf("Status().PeerCount (remote peers excluding self and revoked node 500) = %d, want %d", stStatus.PeerCount, peerCount-2)
	}

	lastKTMu.Lock()
	gotKT := lastKT
	lastKTMu.Unlock()
	if gotKT == nil {
		t.Fatal("OnKeyTableApplied was never invoked")
	}
	if got := len(gotKT.Peers); got != peerCount-1 {
		t.Errorf("verified KeyTable peer count = %d, want %d", got, peerCount-1)
	}
	for _, p := range gotKT.Peers {
		if p.NodeId == 500 {
			t.Errorf("revoked node 500 still present in verified KeyTable at epoch %d", gotKT.Epoch)
		}
	}
	if _, found := wgBackend.PeerByKey(wgKeyForNode(500)); found {
		t.Error("revoked node 500 still present in WireGuard backend")
	}

	// On-demand ML-KEM-1024 fetch for active Node 2 must succeed and verify against commitment.
	resp, err := client.GetPeerMLKEMKey(ctx, &rcnpb.GetPeerMLKEMKeyRequest{NodeId: 2})
	if err != nil {
		t.Fatalf("GetPeerMLKEMKey(node 2) error: %v", err)
	}
	if resp.NodeId != 2 {
		t.Errorf("GetPeerMLKEMKey(node 2).NodeId = %d, want 2", resp.NodeId)
	}
	if len(resp.MlkemPublicKey) != pqpsk.MLKEM1024PublicKeySize {
		t.Errorf("len(GetPeerMLKEMKey(node 2).MlkemPublicKey) = %d, want %d", len(resp.MlkemPublicKey), pqpsk.MLKEM1024PublicKeySize)
	}
	if _, err := pqpsk.VerifyCommitment(resp.MlkemPublicKey, sampledKeys[2].CommitmentSHA256()); err != nil {
		t.Errorf("pqpsk.VerifyCommitment(node 2) error: %v", err)
	}

	// On-demand ML-KEM-1024 fetch for revoked Node 500 must fail with codes.NotFound.
	if _, err := client.GetPeerMLKEMKey(ctx, &rcnpb.GetPeerMLKEMKeyRequest{NodeId: 500}); status.Code(err) != codes.NotFound {
		t.Errorf("GetPeerMLKEMKey(revoked node 500) code = %v (err=%v), want %v", status.Code(err), err, codes.NotFound)
	}

	t.Logf("1000-peer compact scale metrics: enroll=%v compact_snapshot=%d B (%.1f KiB) delta_min=%d B delta_avg=%d B delta_max=%d B deltas_applied=%d full_tables=%d",
		enrollElapsed.Round(time.Millisecond),
		fullSize,
		float64(fullSize)/1024.0,
		minDeltaSize,
		totalDeltaBytes/mutationCount,
		maxDeltaSize,
		stStatus.DeltasApplied,
		stStatus.FullTablesApplied,
	)
}

func TestThunderingHerdReconnectStorm(t *testing.T) {
	const (
		enrolledPeers       = 100
		clientCount         = 128
		maxConcurrentFull   = 16
		fullSyncWaitTimeout = 500 * time.Millisecond
		clientBackoffBase   = 120 * time.Millisecond
		clientBackoffMax    = 500 * time.Millisecond
		bufconnBufferBytes  = 4 * 1024 * 1024
	)

	ctx, cancel := context.WithTimeout(t.Context(), 180*time.Second)
	defer cancel()

	baselineGoroutines := runtime.NumGoroutine()

	clk := newAtomicClock(time.Unix(1_700_000_000, 0).UTC())
	st, verifier := newCompactMemoryStore(t, clk, time.Hour)
	enrollPeers(t, st, enrolledPeers)
	initialEpoch := uint64(enrolledPeers)

	dialer := &switchableDialer{}

	meter1 := &fullSyncMeter{}
	srv1, err := server.New(
		st,
		mockmesh.MetadataAuthenticator{},
		server.WithMaxConcurrentFullSyncs(maxConcurrentFull),
		server.WithFullSyncWaitTimeout(fullSyncWaitTimeout),
	)
	if err != nil {
		t.Fatalf("server.New(1) error: %v", err)
	}
	lis1 := bufconn.Listen(bufconnBufferBytes)
	grpcServer1 := grpc.NewServer(grpc.StreamInterceptor(func(srv any, ss grpc.ServerStream, info *grpc.StreamServerInfo, handler grpc.StreamHandler) error {
		return handler(srv, &meteredServerStream{ServerStream: ss, meter: meter1})
	}))
	srv1.Register(grpcServer1)
	dialer.Set(lis1)

	serveDone1 := make(chan struct{})
	go func() {
		defer close(serveDone1)
		if serveErr := grpcServer1.Serve(lis1); serveErr != nil && !errors.Is(serveErr, grpc.ErrServerStopped) {
			t.Errorf("grpcServer1.Serve() error: %v", serveErr)
		}
	}()

	var (
		restartTimeMu sync.RWMutex
		restartTime   time.Time

		reconnectMu    sync.Mutex
		reconnectTimes = make([]time.Duration, 0, clientCount)

		inFlightReconnect atomic.Int64
		peakReconnect     atomic.Int64
	)

	meter2 := &fullSyncMeter{}
	srv2, err := server.New(
		st,
		mockmesh.MetadataAuthenticator{},
		server.WithMaxConcurrentFullSyncs(maxConcurrentFull),
		server.WithFullSyncWaitTimeout(fullSyncWaitTimeout),
	)
	if err != nil {
		t.Fatalf("server.New(2) error: %v", err)
	}
	lis2 := bufconn.Listen(bufconnBufferBytes)
	grpcServer2 := grpc.NewServer(grpc.StreamInterceptor(func(srv any, ss grpc.ServerStream, info *grpc.StreamServerInfo, handler grpc.StreamHandler) error {
		if strings.HasSuffix(info.FullMethod, "/WatchKeyTableUpdates") {
			restartTimeMu.RLock()
			base := restartTime
			restartTimeMu.RUnlock()
			if !base.IsZero() {
				reconnectMu.Lock()
				reconnectTimes = append(reconnectTimes, time.Since(base))
				reconnectMu.Unlock()
			}
			cur := inFlightReconnect.Add(1)
			for {
				prev := peakReconnect.Load()
				if cur <= prev || peakReconnect.CompareAndSwap(prev, cur) {
					break
				}
			}
			defer inFlightReconnect.Add(-1)
		}
		return handler(srv, &meteredServerStream{ServerStream: ss, meter: meter2})
	}))
	srv2.Register(grpcServer2)

	conns := make([]*grpc.ClientConn, clientCount)
	syncers := make([]*syncer.Syncer, clientCount)
	syncCtx, syncCancel := context.WithCancel(ctx)
	var runWG sync.WaitGroup
	runErrs := make(chan error, clientCount)

	for i := range clientCount {
		conn, dialErr := grpc.NewClient(
			"passthrough:///bufnet",
			grpc.WithContextDialer(dialer.DialContext),
			grpc.WithTransportCredentials(insecure.NewCredentials()),
		)
		if dialErr != nil {
			t.Fatalf("grpc.NewClient(%d) error: %v", i, dialErr)
		}
		conns[i] = conn

		selfKey := wgKeyForNode(uint64(i%enrolledPeers + 1))
		s, syncErr := syncer.New(syncer.Config{
			Client:       rcnpb.NewCoordinationClient(conn),
			Verifier:     verifier,
			Backend:      wireguard.NewMemoryBackend(),
			SelfPubKey:   selfKey,
			Now:          clk.Now,
			UseDeltaSync: true,
			BackoffBase:  clientBackoffBase,
			BackoffMax:   clientBackoffMax,
		})
		if syncErr != nil {
			t.Fatalf("syncer.New(%d) error: %v", i, syncErr)
		}
		syncers[i] = s

		runWG.Add(1)
		go func(sc *syncer.Syncer) {
			defer runWG.Done()
			if rErr := sc.Run(syncCtx); rErr != nil && !errors.Is(rErr, context.Canceled) {
				runErrs <- rErr
			}
		}(s)
	}

	// Wait for all 128 clients to complete initial full sync against srv1.
	for i, s := range syncers {
		if err := s.WaitForEpoch(ctx, initialEpoch); err != nil {
			t.Fatalf("client %d WaitForEpoch(%d) before crash error: %v", i, initialEpoch, err)
		}
	}
	if peak := meter1.Peak(); peak > maxConcurrentFull {
		t.Errorf("srv1 peak concurrent full syncs = %d, want <= %d", peak, maxConcurrentFull)
	}

	// Simulate sudden coord crash/restart:
	// Point dialer to lis2 (which buffers dials cleanly until Serve starts),
	// record the crash instant, hard-stop grpcServer1 so all 128 streams break
	// at the same instant, bump the store epoch, then start grpcServer2.
	dialer.Set(lis2)
	restartTimeMu.Lock()
	restartTime = time.Now()
	restartTimeMu.Unlock()

	grpcServer1.Stop()
	if err := lis1.Close(); err != nil && !errors.Is(err, net.ErrClosed) {
		t.Fatalf("lis1.Close() error: %v", err)
	}
	<-serveDone1

	if _, err := st.RefreshLease(); err != nil {
		t.Fatalf("st.RefreshLease() error: %v", err)
	}
	postRestartEpoch := initialEpoch + 1

	serveDone2 := make(chan struct{})
	go func() {
		defer close(serveDone2)
		if serveErr := grpcServer2.Serve(lis2); serveErr != nil && !errors.Is(serveErr, grpc.ErrServerStopped) {
			t.Errorf("grpcServer2.Serve() error: %v", serveErr)
		}
	}()

	// Verify all 128/128 clients converge to postRestartEpoch cleanly.
	var convergeWG sync.WaitGroup
	convergeErrs := make(chan error, clientCount)
	for i, s := range syncers {
		convergeWG.Add(1)
		go func(idx int, sc *syncer.Syncer) {
			defer convergeWG.Done()
			if err := sc.WaitForEpoch(ctx, postRestartEpoch); err != nil {
				convergeErrs <- fmt.Errorf("client %d WaitForEpoch(%d): %w", idx, postRestartEpoch, err)
			}
		}(i, s)
	}
	convergeWG.Wait()
	close(convergeErrs)
	for err := range convergeErrs {
		t.Errorf("post-restart convergence failure: %v", err)
	}

	for i, s := range syncers {
		stSnap := s.Status()
		if stSnap.Epoch != postRestartEpoch {
			t.Errorf("client %d Status().Epoch = %d, want %d", i, stSnap.Epoch, postRestartEpoch)
		}
		if stSnap.LastError != "" {
			t.Errorf("client %d Status().LastError = %q, want empty after convergence", i, stSnap.LastError)
		}
		if stSnap.DeltasApplied < 1 {
			t.Errorf("client %d Status().DeltasApplied = %d, want >= 1", i, stSnap.DeltasApplied)
		}
	}

	if peak := meter2.Peak(); peak > maxConcurrentFull {
		t.Errorf("srv2 peak concurrent full syncs = %d, want <= %d", peak, maxConcurrentFull)
	}

	stats1 := srv1.Stats()
	stats2 := srv2.Stats()
	if stats1.FullSyncsServed < clientCount {
		t.Errorf("srv1.Stats().FullSyncsServed = %d, want >= %d", stats1.FullSyncsServed, clientCount)
	}
	if stats2.DeltasServed < clientCount {
		t.Errorf("srv2.Stats().DeltasServed = %d, want >= %d", stats2.DeltasServed, clientCount)
	}

	reconnectMu.Lock()
	samples := append([]time.Duration(nil), reconnectTimes...)
	reconnectMu.Unlock()
	if len(samples) < clientCount {
		t.Fatalf("recorded reconnect timestamps = %d, want >= %d", len(samples), clientCount)
	}
	slices.Sort(samples)
	minDelay := samples[0]
	p10Delay := samples[len(samples)/10]
	medianDelay := samples[len(samples)/2]
	p90Delay := samples[(len(samples)*9)/10]
	maxDelay := samples[len(samples)-1]
	spread := maxDelay - minDelay
	interdecile := p90Delay - p10Delay

	// Verify genuine full-jitter desynchronization proportional to clientBackoffBase
	// rather than zero-jitter or constant-delay clumping.
	if spread < clientBackoffBase/2 {
		t.Errorf("reconnect timestamp spread = %v (min=%v max=%v), want >= %v (clientBackoffBase/2)",
			spread, minDelay, maxDelay, clientBackoffBase/2)
	}
	if interdecile < clientBackoffBase/3 {
		t.Errorf("reconnect p90-p10 spread = %v (p10=%v p90=%v), want >= %v (clientBackoffBase/3)",
			interdecile, p10Delay, p90Delay, clientBackoffBase/3)
	}
	if medianDelay < clientBackoffBase/4 {
		t.Errorf("reconnect median delay = %v, want >= %v (clientBackoffBase/4)",
			medianDelay, clientBackoffBase/4)
	}
	if p90Delay < clientBackoffBase/2 {
		t.Errorf("reconnect p90 delay = %v, want >= %v (clientBackoffBase/2)",
			p90Delay, clientBackoffBase/2)
	}

	const (
		numBuckets          = 6
		minSamplesPerBucket = 4
		minPopulatedBuckets = 4
	)
	bucketWidth := clientBackoffBase / numBuckets
	bucketCounts := make(map[int]int)
	for _, d := range samples {
		bucketCounts[int(d/bucketWidth)]++
	}
	populatedBuckets := 0
	for _, count := range bucketCounts {
		if count >= minSamplesPerBucket {
			populatedBuckets++
		}
	}
	if populatedBuckets < minPopulatedBuckets {
		t.Errorf("reconnect timestamps populated %d distinct %v-wide buckets (>=%d samples each), want >= %d (bucketCounts=%v)",
			populatedBuckets, bucketWidth, minSamplesPerBucket, minPopulatedBuckets, bucketCounts)
	}

	// Cleanly shut down all 128 clients, connections, and replacement server,
	// then verify zero leaked goroutines.
	syncCancel()
	runWG.Wait()
	close(runErrs)
	for err := range runErrs {
		t.Errorf("syncer.Run() unexpected error: %v", err)
	}
	for i, s := range syncers {
		if err := s.Close(); err != nil {
			t.Errorf("syncer[%d].Close() error: %v", i, err)
		}
	}
	for i, conn := range conns {
		if err := conn.Close(); err != nil {
			t.Errorf("conn[%d].Close() error: %v", i, err)
		}
	}
	grpcServer2.Stop()
	if err := lis2.Close(); err != nil && !errors.Is(err, net.ErrClosed) {
		t.Errorf("lis2.Close() error: %v", err)
	}
	<-serveDone2

	// Allow gRPC HTTP/2 transport teardown goroutines a brief moment to settle.
	deadline := time.Now().Add(2 * time.Second)
	finalGoroutines := runtime.NumGoroutine()
	for finalGoroutines > baselineGoroutines+16 && time.Now().Before(deadline) {
		time.Sleep(20 * time.Millisecond)
		finalGoroutines = runtime.NumGoroutine()
	}
	if finalGoroutines > baselineGoroutines+16 {
		t.Errorf("goroutine leak suspected: baseline=%d final=%d (delta=%d)", baselineGoroutines, finalGoroutines, finalGoroutines-baselineGoroutines)
	}

	t.Logf("128-client reconnect storm: min=%v p10=%v median=%v p90=%v max=%v spread=%v p90-p10=%v populated_buckets=%d/%d srv1_peak_full_sync=%d/%d srv1_stats=%+v srv2_peak_full_sync=%d srv2_peak_streams=%d srv2_stats=%+v goroutines=%d->%d",
		minDelay.Round(time.Microsecond),
		p10Delay.Round(time.Microsecond),
		medianDelay.Round(time.Microsecond),
		p90Delay.Round(time.Microsecond),
		maxDelay.Round(time.Microsecond),
		spread.Round(time.Microsecond),
		interdecile.Round(time.Microsecond),
		populatedBuckets,
		numBuckets,
		meter1.Peak(),
		maxConcurrentFull,
		stats1,
		meter2.Peak(),
		peakReconnect.Load(),
		stats2,
		baselineGoroutines,
		finalGoroutines,
	)
}

func TestDebouncedWGSyncConfUnder200PeerPSKStorm(t *testing.T) {
	const (
		totalPeers     = 200
		remotePeers    = totalPeers - 1
		debounceWindow = 1000 * time.Millisecond
		maxRevokeDelay = 400 * time.Millisecond
	)

	clk := newAtomicClock(time.Unix(1_700_000_000, 0).UTC())
	st, verifier := newCompactMemoryStore(t, clk, time.Hour)
	enrollPeers(t, st, totalPeers)

	wgBackend := wireguard.NewMemoryBackend()
	epSyncer, err := syncer.New(syncer.Config{
		Verifier:         verifier,
		Backend:          wgBackend,
		SelfPubKey:       wgKeyForNode(1),
		Now:              clk.Now,
		PSKApplyDebounce: debounceWindow,
		LazyKeepalive:    true,
	})
	if err != nil {
		t.Fatalf("syncer.New() error: %v", err)
	}
	t.Cleanup(func() {
		if err := epSyncer.Close(); err != nil {
			t.Errorf("epSyncer.Close() error: %v", err)
		}
	})

	if err := epSyncer.ApplySignedTable(st.Latest()); err != nil {
		t.Fatalf("ApplySignedTable() error: %v", err)
	}
	if got := len(wgBackend.Peers()); got != remotePeers {
		t.Fatalf("len(wgBackend.Peers()) = %d, want %d", got, remotePeers)
	}

	activeIDs := []uint64{2, 50, 150}
	activePubB64 := make(map[string]bool, len(activeIDs))
	for _, id := range activeIDs {
		pub := wgKeyForNode(id)
		epSyncer.MarkPeerActive(pub)
		activePubB64[base64.StdEncoding.EncodeToString(pub[:])] = true
	}

	dummyPriv := base64.StdEncoding.EncodeToString(make([]byte, 32))
	rendered := wireguard.RenderWGConfig(dummyPriv, wireguard.DefaultListenPort, wgBackend.Peers())
	sections := strings.Split(rendered, "\n[Peer]\n")[1:]
	if len(sections) != remotePeers {
		t.Fatalf("RenderWGConfig peer sections = %d, want %d", len(sections), remotePeers)
	}

	keepaliveCount := 0
	for _, sec := range sections {
		var pubB64 string
		hasKA := false
		for _, line := range strings.Split(sec, "\n") {
			if after, ok := strings.CutPrefix(line, "PublicKey = "); ok {
				pubB64 = strings.TrimSpace(after)
			}
			if line == "PersistentKeepalive = 25" {
				hasKA = true
			}
		}
		if hasKA {
			keepaliveCount++
			if !activePubB64[pubB64] {
				t.Errorf("unexpected PersistentKeepalive = 25 emitted for idle peer %q", pubB64)
			}
		} else if activePubB64[pubB64] {
			t.Errorf("missing PersistentKeepalive = 25 for active peer %q", pubB64)
		}
	}
	if keepaliveCount != len(activeIDs) {
		t.Errorf("RenderWGConfig PersistentKeepalive count = %d, want %d", keepaliveCount, len(activeIDs))
	}

	// Fire 199 rapid SetPeerPSK calls back-to-back and verify debounce coalescing.
	beforeApply := wgBackend.ApplyCount()
	wantPSKs := make(map[[32]byte][32]byte, remotePeers)
	for id := uint64(2); id <= totalPeers; id++ {
		pub := wgKeyForNode(id)
		var psk [32]byte
		binary.BigEndian.PutUint64(psk[:8], id)
		psk[31] = 0xA5
		wantPSKs[pub] = psk
		if err := epSyncer.SetPeerPSK(pub, psk); err != nil {
			t.Fatalf("SetPeerPSK(node %d) error: %v", id, err)
		}
	}

	time.Sleep(debounceWindow + 200*time.Millisecond)

	applyDelta := wgBackend.ApplyCount() - beforeApply
	if applyDelta < 1 || applyDelta > 2 {
		t.Errorf("ApplyCount delta after 199 rapid SetPeerPSK calls = %d, want 1..2", applyDelta)
	}
	appliedPeers := wgBackend.Peers()
	if len(appliedPeers) != remotePeers {
		t.Fatalf("len(wgBackend.Peers()) after PSK storm = %d, want %d", len(appliedPeers), remotePeers)
	}
	for _, p := range appliedPeers {
		want, ok := wantPSKs[p.PublicKey]
		if !ok {
			t.Errorf("unexpected peer node %d in backend", p.NodeID)
			continue
		}
		if !p.HasPresharedKey() || p.PresharedKey != want {
			t.Errorf("peer node %d PSK mismatch after debounced flush", p.NodeID)
		}
	}

	// Pre-compute the revocation delta removing peer #10, then fire another PSK burst
	// and immediately apply the revocation delta to prove it bypasses the debounce timer.
	baseEpoch := epSyncer.Status().Epoch
	if _, err := st.RevokeNode(10); err != nil {
		t.Fatalf("RevokeNode(10) error: %v", err)
	}
	revokeDelta, ok := st.DeltaSince(baseEpoch)
	if !ok {
		t.Fatalf("st.DeltaSince(%d) = _, false; want true", baseEpoch)
	}

	for id := uint64(20); id < 70; id++ {
		pub := wgKeyForNode(id)
		var psk [32]byte
		binary.BigEndian.PutUint64(psk[:8], id)
		psk[31] = 0x5A
		if err := epSyncer.SetPeerPSK(pub, psk); err != nil {
			t.Fatalf("burst SetPeerPSK(node %d) error: %v", id, err)
		}
	}

	revokeStart := time.Now()
	if err := epSyncer.ApplySignedDelta(revokeDelta); err != nil {
		t.Fatalf("ApplySignedDelta(revoke node 10) error: %v", err)
	}
	revokeElapsed := time.Since(revokeStart)
	if revokeElapsed >= maxRevokeDelay {
		t.Errorf("revocation delta latency = %v, want < %v (must bypass %v debounce)", revokeElapsed, maxRevokeDelay, debounceWindow)
	}
	if _, stillPresent := wgBackend.PeerByKey(wgKeyForNode(10)); stillPresent {
		t.Error("revoked peer #10 still present in wgBackend.Peers() after immediate delta apply")
	}
	if got := len(wgBackend.Peers()); got != remotePeers-1 {
		t.Errorf("len(wgBackend.Peers()) after revocation = %d, want %d", got, remotePeers-1)
	}
	peer20, ok := wgBackend.PeerByKey(wgKeyForNode(20))
	if !ok {
		t.Fatal("peer #20 missing from wgBackend.Peers() after revocation")
	}
	var wantPeer20PSK [32]byte
	binary.BigEndian.PutUint64(wantPeer20PSK[:8], 20)
	wantPeer20PSK[31] = 0x5A
	if peer20.PresharedKey != wantPeer20PSK {
		t.Error("peer #20 burst PSK was not preserved when immediate revocation canceled debounce")
	}

	t.Logf("200-peer PSK storm: lazy_keepalive=%d/%d rapid_psks=%d coalesced_applies=%d revoke_delta_latency=%v",
		keepaliveCount, remotePeers, remotePeers, applyDelta, revokeElapsed.Round(time.Microsecond))
}

func TestPQDaemonStaggeredRotationAntiHerd(t *testing.T) {
	const (
		peerCount      = 100
		rotateInterval = 2 * time.Minute
		intervalSteps  = 12
		stepDuration   = 10 * time.Second
	)

	t0 := time.Unix(1_700_000_000, 0).UTC()
	clk := newAtomicClock(t0)

	// Self WG key starts with 0x00 and remote peers start with 0x10 so all 100
	// peers satisfy deterministic initiator tie-breaking (self < peer).
	var selfWGPub [keytable.WGKeySize]byte
	selfWGPub[keytable.WGKeySize-1] = 0x01
	selfMLKEM, err := pqpsk.GenerateKeyPair()
	if err != nil {
		t.Fatalf("pqpsk.GenerateKeyPair(self) error: %v", err)
	}

	var (
		rotMu        sync.Mutex
		rotatedPeers = make(map[[keytable.WGKeySize]byte]int, peerCount)
	)
	daemon, err := pqdaemon.New(pqdaemon.Config{
		SelfWGPub:                    selfWGPub,
		AllowInsecureUnauthenticated: true,
		SelfMLKEM:                    selfMLKEM,
		RotateInterval:               rotateInterval,
		StaggeredRotation:            true,
		RotationJitterFraction:       0.15,
		Now:                          clk.Now,
		SendPacket: func(peerWGPub [keytable.WGKeySize]byte, _ string, _ []byte) error {
			rotMu.Lock()
			rotatedPeers[peerWGPub]++
			rotMu.Unlock()
			return nil
		},
	})
	if err != nil {
		t.Fatalf("pqdaemon.New() error: %v", err)
	}

	peers := make([]*rcnpb.PeerRecord, 0, peerCount+1)
	selfCommit := selfMLKEM.CommitmentSHA256()
	peers = append(peers, &rcnpb.PeerRecord{
		NodeId:             1,
		WgPublicKey:        append([]byte(nil), selfWGPub[:]...),
		MgmtIp:             &rcnpb.Ipv4Address{Address: mgmtIPForNode(1)},
		MlkemPubkeySha256:  append([]byte(nil), selfCommit[:]...),
		MlkemPublicKey:     selfMLKEM.EncapsulationKeyBytes(),
		MlkemKeyRegistered: true,
	})

	peerKeys := make([][keytable.WGKeySize]byte, 0, peerCount)
	eligibleCount := 0
	for i := 1; i <= peerCount; i++ {
		id := uint64(i + 1)
		wgPub := wgKeyForNode(id)
		wgPub[0] = 0x10 | (wgPub[0] & 0x0F)
		if bytes.Compare(selfWGPub[:], wgPub[:]) < 0 {
			eligibleCount++
		}
		kp, kpErr := pqpsk.GenerateKeyPair()
		if kpErr != nil {
			t.Fatalf("pqpsk.GenerateKeyPair(peer %d) error: %v", id, kpErr)
		}
		commit := kp.CommitmentSHA256()
		peerKeys = append(peerKeys, wgPub)
		peers = append(peers, &rcnpb.PeerRecord{
			NodeId:             id,
			WgPublicKey:        append([]byte(nil), wgPub[:]...),
			MgmtIp:             &rcnpb.Ipv4Address{Address: mgmtIPForNode(id)},
			UnderlayEndpoints:  underlayForNode(id, 51820),
			MlkemPubkeySha256:  append([]byte(nil), commit[:]...),
			MlkemPublicKey:     kp.EncapsulationKeyBytes(),
			MlkemKeyRegistered: true,
		})
	}

	kt := &rcnpb.KeyTable{
		Epoch:         1,
		IssuedAtUnix:  t0.Unix(),
		ExpiresAtUnix: t0.Add(time.Hour).Unix(),
		SuiteVersion:  rcnpb.CryptoSuiteVersion_CRYPTO_SUITE_VERSION_V1,
		Peers:         peers,
	}
	if err := daemon.UpdateKeyTable(kt); err != nil {
		t.Fatalf("daemon.UpdateKeyTable() error: %v", err)
	}

	var quartiles [4]int
	quarter := rotateInterval / 4
	for i, pub := range peerKeys {
		nextAt, ok := daemon.NextRotateAt(pub)
		if !ok {
			t.Fatalf("NextRotateAt(peer %d) = _, false; want true", i)
		}
		offset := nextAt.Sub(t0)
		if offset < 0 || offset > rotateInterval {
			t.Fatalf("NextRotateAt(peer %d) offset = %v, want in [0, %v]", i, offset, rotateInterval)
		}
		q := int(offset / quarter)
		if q >= 4 {
			q = 3
		}
		quartiles[q]++
	}

	maxQuartile := 0
	for q, count := range quartiles {
		if count == 0 {
			t.Errorf("quartile %d has 0 scheduled peers, want all 4 quartiles populated (quartiles=%v)", q, quartiles)
		}
		if count > maxQuartile {
			maxQuartile = count
		}
	}
	maxAllowedQuartile := (peerCount * 45) / 100
	if maxQuartile >= maxAllowedQuartile {
		t.Errorf("max quartile count = %d (%.0f%%), want < %d (<45%%) (quartiles=%v)",
			maxQuartile, float64(maxQuartile)*100/float64(peerCount), maxAllowedQuartile, quartiles)
	}

	// Step through 12 x 10s intervals covering [t0, t0+2m] calling RotateDue.
	var intervalCounts [intervalSteps]int
	nonEmptyIntervals := 0
	maxIntervalCount := 0
	for step := range intervalSteps {
		clk.Advance(stepDuration)
		sent := daemon.RotateDue(nil)
		intervalCounts[step] = sent
		if sent > 0 {
			nonEmptyIntervals++
		}
		if sent > maxIntervalCount {
			maxIntervalCount = sent
		}
	}

	rotMu.Lock()
	uniqueRotated := len(rotatedPeers)
	rotMu.Unlock()

	if uniqueRotated != eligibleCount {
		t.Errorf("unique initiator-eligible peers rotated across 12x10s intervals = %d, want %d", uniqueRotated, eligibleCount)
	}
	if intervalCounts[0] >= eligibleCount/2 {
		t.Errorf("interval 0 rotated %d/%d peers, want smooth pacing instead of burst in interval 0 (counts=%v)",
			intervalCounts[0], eligibleCount, intervalCounts)
	}
	if nonEmptyIntervals < 8 {
		t.Errorf("non-empty rotation intervals = %d/%d, want >= 8 (counts=%v)", nonEmptyIntervals, intervalSteps, intervalCounts)
	}
	if maxIntervalCount >= eligibleCount/2 {
		t.Errorf("max single-interval rotations = %d/%d, want < %d (counts=%v)", maxIntervalCount, eligibleCount, eligibleCount/2, intervalCounts)
	}

	t.Logf("100-peer staggered PQ rotation: quartiles=%v max_quartile=%d%% interval_counts=%v unique_rotated=%d/%d",
		quartiles, maxQuartile, intervalCounts, uniqueRotated, eligibleCount)
}
