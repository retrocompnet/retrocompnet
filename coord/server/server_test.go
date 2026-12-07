package server_test

import (
	"bytes"
	"context"
	"crypto/mlkem"
	"crypto/sha256"
	"errors"
	"net"
	"path/filepath"
	"strconv"
	"sync"
	"sync/atomic"
	"testing"
	"time"

	"google.golang.org/grpc"
	"google.golang.org/grpc/codes"
	"google.golang.org/grpc/credentials/insecure"
	"google.golang.org/grpc/metadata"
	"google.golang.org/grpc/status"
	"google.golang.org/grpc/test/bufconn"

	"retrocomp.network/coord/server"
	"retrocomp.network/coord/store"
	rcnpb "retrocomp.network/librcn-api"
	"retrocomp.network/pkg/keytable"
)

const testNodeHeader = "x-rcn-node-id"

type metadataNodeAuth struct{}

func (metadataNodeAuth) AuthenticateNode(ctx context.Context) (uint64, error) {
	md, ok := metadata.FromIncomingContext(ctx)
	if !ok {
		return 0, errors.New("missing metadata")
	}
	vals := md.Get(testNodeHeader)
	if len(vals) != 1 {
		return 0, errors.New("missing node ID header")
	}
	id, err := strconv.ParseUint(vals[0], 10, 64)
	if err != nil || id == 0 {
		return 0, errors.New("invalid node ID header")
	}
	return id, nil
}

func withNodeID(ctx context.Context, nodeID uint64) context.Context {
	return metadata.NewOutgoingContext(ctx, metadata.Pairs(testNodeHeader, strconv.FormatUint(nodeID, 10)))
}

type testClock struct {
	mu  sync.Mutex
	now time.Time
}

func (c *testClock) Now() time.Time {
	c.mu.Lock()
	defer c.mu.Unlock()
	return c.now
}

func (c *testClock) Advance(d time.Duration) {
	c.mu.Lock()
	defer c.mu.Unlock()
	c.now = c.now.Add(d)
}

func testWGKey(seed byte) [keytable.WGKeySize]byte {
	var k [keytable.WGKeySize]byte
	for i := range k {
		k[i] = seed + byte(i)
	}
	return k
}

func startTestServerWithOpts(
	t *testing.T,
	wrapStore func(store.Store) store.Store,
	opts ...server.Option,
) (rcnpb.CoordinationClient, *server.Server, *store.MemoryStore, *keytable.Verifier, *testClock) {
	t.Helper()

	signer, err := keytable.GenerateSignerV1("coord-e2e-v1")
	if err != nil {
		t.Fatalf("GenerateSignerV1() error: %v", err)
	}
	verifier, err := keytable.NewVerifier(rcnpb.CryptoSuiteVersion_CRYPTO_SUITE_VERSION_V1, signer.PublicKeyV1())
	if err != nil {
		t.Fatalf("NewVerifier() error: %v", err)
	}
	clk := &testClock{now: time.Unix(1_700_000_000, 0).UTC()}
	memStore, err := store.NewMemoryStore(signer, 24*time.Hour, clk.Now)
	if err != nil {
		t.Fatalf("NewMemoryStore() error: %v", err)
	}
	var st store.Store = memStore
	if wrapStore != nil {
		st = wrapStore(st)
	}

	srv, err := server.New(st, metadataNodeAuth{}, opts...)
	if err != nil {
		t.Fatalf("server.New() error: %v", err)
	}

	lis := bufconn.Listen(1024 * 1024)
	grpcServer := grpc.NewServer()
	rcnpb.RegisterCoordinationServer(grpcServer, srv)

	serveDone := make(chan struct{})
	go func() {
		defer close(serveDone)
		if err := grpcServer.Serve(lis); err != nil && !errors.Is(err, grpc.ErrServerStopped) {
			t.Errorf("grpcServer.Serve() error: %v", err)
		}
	}()

	conn, err := grpc.NewClient(
		"passthrough:///bufnet",
		grpc.WithContextDialer(func(ctx context.Context, _ string) (net.Conn, error) {
			return lis.DialContext(ctx)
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
		grpcServer.GracefulStop()
		if err := lis.Close(); err != nil && !errors.Is(err, net.ErrClosed) {
			t.Errorf("lis.Close() error: %v", err)
		}
		<-serveDone
	})

	return rcnpb.NewCoordinationClient(conn), srv, memStore, verifier, clk
}

func startTestServer(t *testing.T) (rcnpb.CoordinationClient, *store.MemoryStore, *keytable.Verifier, *testClock) {
	t.Helper()
	client, _, st, verifier, clk := startTestServerWithOpts(t, nil)
	return client, st, verifier, clk
}

func TestNewServerValidation(t *testing.T) {
	t.Parallel()

	signer, err := keytable.GenerateSignerV1("k")
	if err != nil {
		t.Fatalf("GenerateSignerV1() error: %v", err)
	}
	st, err := store.NewMemoryStore(signer, time.Hour, nil)
	if err != nil {
		t.Fatalf("NewMemoryStore() error: %v", err)
	}

	if _, err := server.New(nil, metadataNodeAuth{}); err == nil {
		t.Error("server.New(nil store) returned nil error, want error")
	}
	if _, err := server.New(st, nil); err == nil {
		t.Error("server.New(nil auth) returned nil error, want error")
	}
}

func TestCoordinationEndToEnd(t *testing.T) {
	t.Parallel()

	client, st, verifier, clk := startTestServer(t)
	ctx, cancel := context.WithTimeout(t.Context(), 10*time.Second)
	defer cancel()

	// Unauthenticated mutating RPCs are rejected with codes.Unauthenticated.
	if _, err := client.UpdateUnderlay(ctx, &rcnpb.UpdateUnderlayRequest{}); status.Code(err) != codes.Unauthenticated {
		t.Errorf("unauthenticated UpdateUnderlay code = %v, want Unauthenticated", status.Code(err))
	}
	if _, err := client.RotateKey(ctx, &rcnpb.RotateKeyRequest{NewWgPublicKey: make([]byte, keytable.WGKeySize)}); status.Code(err) != codes.Unauthenticated {
		t.Errorf("unauthenticated RotateKey code = %v, want Unauthenticated", status.Code(err))
	}

	// Enroll node 1 before GetKeyTable so epoch >= 1 can pass strict verifier check.
	key1 := testWGKey(1)
	if _, err := st.EnrollNode(1, key1, keytable.IPv4(10, 253, 0, 1), nil, "us-east"); err != nil {
		t.Fatalf("EnrollNode(1) error: %v", err)
	}

	// GetKeyTable returns epoch 1 and verifies cleanly.
	gotInitial, err := client.GetKeyTable(ctx, &rcnpb.SyncRequest{LastSeenEpoch: 0})
	if err != nil {
		t.Fatalf("GetKeyTable() error: %v", err)
	}
	kt, err := verifier.VerifySignedKeyTable(gotInitial, clk.Now(), 0)
	if err != nil {
		t.Fatalf("VerifySignedKeyTable(initial) error: %v", err)
	}
	if kt.Epoch != 1 || len(kt.Peers) != 1 {
		t.Fatalf("initial table epoch=%d peers=%d, want epoch=1 peers=1", kt.Epoch, len(kt.Peers))
	}

	// Start WatchKeyTable from epoch 0; it must immediately emit epoch 1,
	// then stream subsequent mutations without missing or duplicating epochs.
	watchCtx, watchCancel := context.WithCancel(ctx)
	defer watchCancel()

	stream, err := client.WatchKeyTable(watchCtx, &rcnpb.SyncRequest{LastSeenEpoch: 0})
	if err != nil {
		t.Fatalf("WatchKeyTable() error: %v", err)
	}

	var lastSeen uint64
	recvVerified := func(t *testing.T) *rcnpb.KeyTable {
		t.Helper()
		skt, err := stream.Recv()
		if err != nil {
			t.Fatalf("stream.Recv() error: %v", err)
		}
		table, err := verifier.VerifySignedKeyTable(skt, clk.Now(), lastSeen)
		if err != nil {
			t.Fatalf("VerifySignedKeyTable(lastSeen=%d) error: %v", lastSeen, err)
		}
		lastSeen = table.Epoch
		return table
	}

	// Initial snapshot from WatchKeyTable: epoch 1.
	kt = recvVerified(t)
	if kt.Epoch != 1 {
		t.Fatalf("WatchKeyTable initial epoch = %d, want 1", kt.Epoch)
	}

	// Allocation -> epoch 2.
	clientIP := keytable.IPv4(10, 128, 5, 1)
	if _, err := st.AllocateClientIP(1, clientIP); err != nil {
		t.Fatalf("AllocateClientIP() error: %v", err)
	}
	kt = recvVerified(t)
	if kt.Epoch != 2 || len(kt.Peers[0].ClientIps) != 1 || kt.Peers[0].ClientIps[0].Address != clientIP {
		t.Fatalf("after AllocateClientIP: epoch=%d client_ips=%+v", kt.Epoch, kt.Peers[0].ClientIps)
	}

	// UpdateUnderlay via gRPC -> epoch 3.
	node1Ctx := withNodeID(ctx, 1)
	if _, err := client.UpdateUnderlay(node1Ctx, &rcnpb.UpdateUnderlayRequest{
		UnderlayEndpoints: []*rcnpb.UnderlayEndpoint{{Host: "198.51.100.42", Port: 51820}},
	}); err != nil {
		t.Fatalf("UpdateUnderlay() error: %v", err)
	}
	kt = recvVerified(t)
	if kt.Epoch != 3 || len(kt.Peers[0].UnderlayEndpoints) != 1 || kt.Peers[0].UnderlayEndpoints[0].Host != "198.51.100.42" {
		t.Fatalf("after UpdateUnderlay: epoch=%d underlays=%+v", kt.Epoch, kt.Peers[0].UnderlayEndpoints)
	}

	// RotateKey error checks: short key, unknown node, invalid underlay.
	if _, err := client.RotateKey(node1Ctx, &rcnpb.RotateKeyRequest{NewWgPublicKey: []byte{1, 2, 3}}); status.Code(err) != codes.InvalidArgument {
		t.Errorf("RotateKey(short key) code = %v, want InvalidArgument", status.Code(err))
	}
	if _, err := client.UpdateUnderlay(withNodeID(ctx, 999), &rcnpb.UpdateUnderlayRequest{}); status.Code(err) != codes.NotFound {
		t.Errorf("UpdateUnderlay(unknown node) code = %v, want NotFound", status.Code(err))
	}
	if _, err := client.UpdateUnderlay(node1Ctx, &rcnpb.UpdateUnderlayRequest{
		UnderlayEndpoints: []*rcnpb.UnderlayEndpoint{{Host: "", Port: 51820}},
	}); status.Code(err) != codes.InvalidArgument {
		t.Errorf("UpdateUnderlay(empty host) code = %v, want InvalidArgument", status.Code(err))
	}

	// RotateKey via gRPC -> epoch 4.
	key1New := testWGKey(77)
	rotResp, err := client.RotateKey(node1Ctx, &rcnpb.RotateKeyRequest{NewWgPublicKey: key1New[:]})
	if err != nil {
		t.Fatalf("RotateKey() error: %v", err)
	}
	if _, err := verifier.VerifySignedKeyTable(rotResp.LatestTable, clk.Now(), 3); err != nil {
		t.Fatalf("VerifySignedKeyTable(RotateKey response) error: %v", err)
	}
	kt = recvVerified(t)
	if kt.Epoch != 4 {
		t.Fatalf("after RotateKey: epoch = %d, want 4", kt.Epoch)
	}

	// Re-rotating to the revoked key must fail with AlreadyExists.
	if _, err := client.RotateKey(node1Ctx, &rcnpb.RotateKeyRequest{NewWgPublicKey: key1[:]}); status.Code(err) != codes.AlreadyExists {
		t.Errorf("RotateKey(revoked key) code = %v, want AlreadyExists", status.Code(err))
	}

	// RevokeNode -> epoch 5.
	if _, err := st.RevokeNode(1); err != nil {
		t.Fatalf("RevokeNode(1) error: %v", err)
	}
	kt = recvVerified(t)
	if kt.Epoch != 5 || len(kt.Peers) != 0 {
		t.Fatalf("after RevokeNode: epoch=%d peers=%d, want epoch=5 peers=0", kt.Epoch, len(kt.Peers))
	}

	// Advance clock past lease expiry, refresh lease -> epoch 6.
	staleTable, err := client.GetKeyTable(ctx, &rcnpb.SyncRequest{LastSeenEpoch: 0})
	if err != nil {
		t.Fatalf("GetKeyTable(before expiry) error: %v", err)
	}
	clk.Advance(25 * time.Hour)
	if _, err := verifier.VerifySignedKeyTable(staleTable, clk.Now(), 0); !errors.Is(err, keytable.ErrLeaseExpired) {
		t.Errorf("VerifySignedKeyTable(expired) error = %v, want %v", err, keytable.ErrLeaseExpired)
	}
	if _, err := st.RefreshLease(); err != nil {
		t.Fatalf("RefreshLease() error: %v", err)
	}
	kt = recvVerified(t)
	if kt.Epoch != 6 {
		t.Fatalf("after RefreshLease: epoch = %d, want 6", kt.Epoch)
	}

	// Anti-rollback check: verifying an older table against lastSeen=6 must fail.
	if _, err := verifier.VerifySignedKeyTable(gotInitial, clk.Now(), lastSeen); !errors.Is(err, keytable.ErrEpochRollback) {
		t.Errorf("VerifySignedKeyTable(rollback) error = %v, want %v", err, keytable.ErrEpochRollback)
	}

	watchCancel()
}

func TestWatchKeyTableSkipsAlreadySeenEpochAndErrors(t *testing.T) {
	t.Parallel()

	client, st, verifier, clk := startTestServer(t)
	ctx, cancel := context.WithTimeout(t.Context(), 10*time.Second)
	defer cancel()

	// Advance to epoch 1 first.
	if _, err := st.EnrollNode(1, testWGKey(10), keytable.IPv4(10, 253, 1, 1), nil, "us-west"); err != nil {
		t.Fatalf("EnrollNode(1) error: %v", err)
	}

	// RotateKey on an unknown node must return codes.NotFound.
	unknownKey := testWGKey(11)
	if _, err := client.RotateKey(withNodeID(ctx, 404), &rcnpb.RotateKeyRequest{NewWgPublicKey: unknownKey[:]}); status.Code(err) != codes.NotFound {
		t.Errorf("RotateKey(unknown node) code = %v, want NotFound", status.Code(err))
	}

	// WatchKeyTable with LastSeenEpoch == 1 must not immediately emit epoch 1;
	// it must emit epoch 2 when RefreshLease publishes epoch 2.
	watchCtx, watchCancel := context.WithCancel(ctx)
	defer watchCancel()

	stream, err := client.WatchKeyTable(watchCtx, &rcnpb.SyncRequest{LastSeenEpoch: 1})
	if err != nil {
		t.Fatalf("WatchKeyTable() error: %v", err)
	}

	type recvResult struct {
		skt *rcnpb.SignedKeyTable
		err error
	}
	resCh := make(chan recvResult, 1)
	go func() {
		skt, recvErr := stream.Recv()
		resCh <- recvResult{skt: skt, err: recvErr}
	}()

	// Ensure no stale epoch 1 arrives before epoch 2 is published.
	select {
	case res := <-resCh:
		t.Fatalf("unexpected immediate WatchKeyTable event before epoch 2: skt=%v err=%v", res.skt, res.err)
	case <-time.After(100 * time.Millisecond):
	}

	if _, err := st.RefreshLease(); err != nil {
		t.Fatalf("RefreshLease() error: %v", err)
	}

	select {
	case res := <-resCh:
		if res.err != nil {
			t.Fatalf("stream.Recv() error: %v", res.err)
		}
		kt, err := verifier.VerifySignedKeyTable(res.skt, clk.Now(), 1)
		if err != nil {
			t.Fatalf("VerifySignedKeyTable() error: %v", err)
		}
		if kt.Epoch != 2 {
			t.Errorf("received epoch = %d, want 2", kt.Epoch)
		}
	case <-time.After(2 * time.Second):
		t.Fatal("timed out waiting for epoch 2")
	}

	watchCancel()
}

func TestRegisterMLKEMKeyRPC(t *testing.T) {
	t.Parallel()

	client, st, verifier, clk := startTestServer(t)
	ctx, cancel := context.WithTimeout(t.Context(), 10*time.Second)
	defer cancel()

	dk1, err := mlkem.GenerateKey1024()
	if err != nil {
		t.Fatalf("mlkem.GenerateKey1024(1) error: %v", err)
	}
	dkWrong, err := mlkem.GenerateKey1024()
	if err != nil {
		t.Fatalf("mlkem.GenerateKey1024(wrong) error: %v", err)
	}
	ek1 := dk1.EncapsulationKey().Bytes()
	ekWrong := dkWrong.EncapsulationKey().Bytes()
	commit1 := sha256.Sum256(ek1)

	// Unauthenticated request -> Unauthenticated.
	if _, err := client.RegisterMLKEMKey(ctx, &rcnpb.RegisterMLKEMKeyRequest{MlkemPublicKey: ek1}); status.Code(err) != codes.Unauthenticated {
		t.Errorf("RegisterMLKEMKey(unauth) code = %v, want Unauthenticated", status.Code(err))
	}

	// Unknown node -> NotFound.
	if _, err := client.RegisterMLKEMKey(withNodeID(ctx, 404), &rcnpb.RegisterMLKEMKeyRequest{MlkemPublicKey: ek1}); status.Code(err) != codes.NotFound {
		t.Errorf("RegisterMLKEMKey(unknown node) code = %v, want NotFound", status.Code(err))
	}

	if _, err := st.EnrollNode(1, testWGKey(55), keytable.IPv4(10, 253, 5, 1), nil, "us-east"); err != nil {
		t.Fatalf("EnrollNode(1) error: %v", err)
	}
	node1Ctx := withNodeID(ctx, 1)

	// Malformed key -> InvalidArgument.
	if _, err := client.RegisterMLKEMKey(node1Ctx, &rcnpb.RegisterMLKEMKeyRequest{MlkemPublicKey: []byte{1, 2, 3}}); status.Code(err) != codes.InvalidArgument {
		t.Errorf("RegisterMLKEMKey(short key) code = %v, want InvalidArgument", status.Code(err))
	}

	// Enrolled node without commitment -> FailedPrecondition.
	if _, err := client.RegisterMLKEMKey(node1Ctx, &rcnpb.RegisterMLKEMKeyRequest{MlkemPublicKey: ek1}); status.Code(err) != codes.FailedPrecondition {
		t.Errorf("RegisterMLKEMKey(no commitment) code = %v, want FailedPrecondition", status.Code(err))
	}

	// Enroll SHA-256 commitment for node 1.
	if _, err := st.SetMLKEMCommitment(1, commit1); err != nil {
		t.Fatalf("SetMLKEMCommitment(1) error: %v", err)
	}

	// Wrong ML-KEM key -> PermissionDenied.
	if _, err := client.RegisterMLKEMKey(node1Ctx, &rcnpb.RegisterMLKEMKeyRequest{MlkemPublicKey: ekWrong}); status.Code(err) != codes.PermissionDenied {
		t.Errorf("RegisterMLKEMKey(mismatched key) code = %v, want PermissionDenied", status.Code(err))
	}

	// Valid ML-KEM key -> OK and verifiable SignedKeyTable containing ek1.
	resp, err := client.RegisterMLKEMKey(node1Ctx, &rcnpb.RegisterMLKEMKeyRequest{MlkemPublicKey: ek1})
	if err != nil {
		t.Fatalf("RegisterMLKEMKey(valid) error: %v", err)
	}
	kt, err := verifier.VerifySignedKeyTable(resp.LatestTable, clk.Now(), 2)
	if err != nil {
		t.Fatalf("VerifySignedKeyTable() error: %v", err)
	}
	if len(kt.Peers) != 1 || !bytes.Equal(kt.Peers[0].MlkemPublicKey, ek1) || !bytes.Equal(kt.Peers[0].MlkemPubkeySha256, commit1[:]) {
		t.Fatalf("verified peer missing expected ML-KEM key/commitment: %+v", kt.Peers)
	}
}

func TestGetPeerMLKEMKeyRPC(t *testing.T) {
	t.Parallel()

	client, _, st, verifier, clk := startTestServerWithOpts(t, nil)
	st.SetCompactBroadcast(true)

	ctx, cancel := context.WithTimeout(t.Context(), 10*time.Second)
	defer cancel()

	wgKey1 := testWGKey(71)
	if _, err := st.EnrollNode(1, wgKey1, keytable.IPv4(10, 253, 7, 1), nil, "us-west"); err != nil {
		t.Fatalf("EnrollNode(1) error: %v", err)
	}

	// Invalid args -> InvalidArgument.
	if _, err := client.GetPeerMLKEMKey(ctx, &rcnpb.GetPeerMLKEMKeyRequest{}); status.Code(err) != codes.InvalidArgument {
		t.Errorf("GetPeerMLKEMKey(empty) code = %v, want InvalidArgument", status.Code(err))
	}
	if _, err := client.GetPeerMLKEMKey(ctx, &rcnpb.GetPeerMLKEMKeyRequest{WgPublicKey: []byte{1, 2, 3}}); status.Code(err) != codes.InvalidArgument {
		t.Errorf("GetPeerMLKEMKey(short wg key) code = %v, want InvalidArgument", status.Code(err))
	}

	// Unknown or unregistered peer -> NotFound.
	if _, err := client.GetPeerMLKEMKey(ctx, &rcnpb.GetPeerMLKEMKeyRequest{NodeId: 404}); status.Code(err) != codes.NotFound {
		t.Errorf("GetPeerMLKEMKey(unknown) code = %v, want NotFound", status.Code(err))
	}
	if _, err := client.GetPeerMLKEMKey(ctx, &rcnpb.GetPeerMLKEMKeyRequest{NodeId: 1}); status.Code(err) != codes.NotFound {
		t.Errorf("GetPeerMLKEMKey(unregistered) code = %v, want NotFound", status.Code(err))
	}

	dk1, err := mlkem.GenerateKey1024()
	if err != nil {
		t.Fatalf("mlkem.GenerateKey1024() error: %v", err)
	}
	ek1 := dk1.EncapsulationKey().Bytes()
	commit1 := sha256.Sum256(ek1)

	if _, err := st.SetMLKEMCommitment(1, commit1); err != nil {
		t.Fatalf("SetMLKEMCommitment(1) error: %v", err)
	}
	if _, err := st.RegisterMLKEMKey(1, ek1); err != nil {
		t.Fatalf("RegisterMLKEMKey(1) error: %v", err)
	}

	// Compact broadcast omits raw 1,568-byte key while flagging MlkemKeyRegistered.
	skt, err := client.GetKeyTable(ctx, &rcnpb.SyncRequest{})
	if err != nil {
		t.Fatalf("GetKeyTable() error: %v", err)
	}
	kt, err := verifier.VerifySignedKeyTable(skt, clk.Now(), 0)
	if err != nil {
		t.Fatalf("VerifySignedKeyTable() error: %v", err)
	}
	if len(kt.Peers) != 1 || !kt.Peers[0].MlkemKeyRegistered || len(kt.Peers[0].MlkemPublicKey) != 0 {
		t.Fatalf("compact GetKeyTable peer = %+v, want registered without raw key", kt.Peers[0])
	}

	// Fetch by node_id and by wg_public_key.
	respByID, err := client.GetPeerMLKEMKey(ctx, &rcnpb.GetPeerMLKEMKeyRequest{NodeId: 1})
	if err != nil {
		t.Fatalf("GetPeerMLKEMKey(node_id=1) error: %v", err)
	}
	if respByID.NodeId != 1 || !bytes.Equal(respByID.MlkemPublicKey, ek1) || !bytes.Equal(respByID.MlkemPubkeySha256, commit1[:]) {
		t.Fatalf("GetPeerMLKEMKey(node_id=1) returned mismatched key/commit")
	}

	respByWG, err := client.GetPeerMLKEMKey(ctx, &rcnpb.GetPeerMLKEMKeyRequest{WgPublicKey: wgKey1[:]})
	if err != nil {
		t.Fatalf("GetPeerMLKEMKey(wg_public_key) error: %v", err)
	}
	if respByWG.NodeId != 1 || !bytes.Equal(respByWG.MlkemPublicKey, ek1) || !bytes.Equal(respByWG.MlkemPubkeySha256, commit1[:]) {
		t.Fatalf("GetPeerMLKEMKey(wg_public_key) returned mismatched key/commit")
	}

	// Revoked peer -> NotFound.
	if _, err := st.RevokeNode(1); err != nil {
		t.Fatalf("RevokeNode(1) error: %v", err)
	}
	if _, err := client.GetPeerMLKEMKey(ctx, &rcnpb.GetPeerMLKEMKeyRequest{NodeId: 1}); status.Code(err) != codes.NotFound {
		t.Errorf("GetPeerMLKEMKey(revoked) code = %v, want NotFound", status.Code(err))
	}
}

func TestWatchKeyTableUpdatesDeltaAndFallback(t *testing.T) {
	t.Parallel()

	client, srv, st, verifier, clk := startTestServerWithOpts(t, nil)
	ctx, cancel := context.WithTimeout(t.Context(), 10*time.Second)
	defer cancel()

	// Epoch 1: enroll node 1 before client connects.
	if _, err := st.EnrollNode(1, testWGKey(81), keytable.IPv4(10, 253, 8, 1), nil, "us-west"); err != nil {
		t.Fatalf("EnrollNode(1) error: %v", err)
	}

	watchCtx, watchCancel := context.WithCancel(ctx)
	stream, err := client.WatchKeyTableUpdates(watchCtx, &rcnpb.SyncRequest{LastSeenEpoch: 0})
	if err != nil {
		t.Fatalf("WatchKeyTableUpdates() error: %v", err)
	}

	// Initial frame for last_seen_epoch=0 must be a full SignedKeyTable snapshot.
	upd1, err := stream.Recv()
	if err != nil {
		t.Fatalf("stream.Recv(initial) error: %v", err)
	}
	full := upd1.GetFullTable()
	if full == nil {
		t.Fatalf("initial update = %T, want FullTable", upd1.Update)
	}
	curKT, err := verifier.VerifySignedKeyTable(full, clk.Now(), 0)
	if err != nil {
		t.Fatalf("VerifySignedKeyTable(initial) error: %v", err)
	}
	if curKT.Epoch != 1 {
		t.Fatalf("initial epoch = %d, want 1", curKT.Epoch)
	}

	// Epoch 2: enroll node 2 -> must arrive as SignedKeyTableDelta.
	if _, err := st.EnrollNode(2, testWGKey(82), keytable.IPv4(10, 253, 8, 2), nil, "eu-central"); err != nil {
		t.Fatalf("EnrollNode(2) error: %v", err)
	}
	upd2, err := stream.Recv()
	if err != nil {
		t.Fatalf("stream.Recv(epoch 2) error: %v", err)
	}
	delta2 := upd2.GetDelta()
	if delta2 == nil {
		t.Fatalf("epoch 2 update = %T, want Delta", upd2.Update)
	}
	curKT, err = verifier.VerifyAndApplyDelta(curKT, delta2, clk.Now())
	if err != nil {
		t.Fatalf("VerifyAndApplyDelta(epoch 2) error: %v", err)
	}
	if curKT.Epoch != 2 || len(curKT.Peers) != 2 {
		t.Fatalf("after delta 2: epoch=%d peers=%d, want epoch=2 peers=2", curKT.Epoch, len(curKT.Peers))
	}

	// Epoch 3: revoke node 2 -> must arrive as SignedKeyTableDelta.
	if _, err := st.RevokeNode(2); err != nil {
		t.Fatalf("RevokeNode(2) error: %v", err)
	}
	upd3, err := stream.Recv()
	if err != nil {
		t.Fatalf("stream.Recv(epoch 3) error: %v", err)
	}
	delta3 := upd3.GetDelta()
	if delta3 == nil {
		t.Fatalf("epoch 3 update = %T, want Delta", upd3.Update)
	}
	curKT, err = verifier.VerifyAndApplyDelta(curKT, delta3, clk.Now())
	if err != nil {
		t.Fatalf("VerifyAndApplyDelta(epoch 3) error: %v", err)
	}
	if curKT.Epoch != 3 || len(curKT.Peers) != 1 {
		t.Fatalf("after delta 3: epoch=%d peers=%d, want epoch=3 peers=1", curKT.Epoch, len(curKT.Peers))
	}
	watchCancel()

	// Catchup stream starting from epoch 1 receives contiguous deltas 1->2 and 2->3.
	catchupCtx, catchupCancel := context.WithCancel(ctx)
	defer catchupCancel()
	catchupStream, err := client.WatchKeyTableUpdates(catchupCtx, &rcnpb.SyncRequest{LastSeenEpoch: 1})
	if err != nil {
		t.Fatalf("WatchKeyTableUpdates(catchup) error: %v", err)
	}
	catchupKT, err := verifier.VerifySignedKeyTable(full, clk.Now(), 0)
	if err != nil {
		t.Fatalf("VerifySignedKeyTable(base) error: %v", err)
	}
	for wantEp := uint64(2); wantEp <= 3; wantEp++ {
		upd, err := catchupStream.Recv()
		if err != nil {
			t.Fatalf("catchup.Recv(epoch %d) error: %v", wantEp, err)
		}
		if upd.GetDelta() == nil {
			t.Fatalf("catchup epoch %d update = %T, want Delta", wantEp, upd.Update)
		}
		catchupKT, err = verifier.VerifyAndApplyDelta(catchupKT, upd.GetDelta(), clk.Now())
		if err != nil {
			t.Fatalf("VerifyAndApplyDelta(catchup epoch %d) error: %v", wantEp, err)
		}
		if catchupKT.Epoch != wantEp {
			t.Fatalf("catchup epoch = %d, want %d", catchupKT.Epoch, wantEp)
		}
	}
	catchupCancel()

	// Advance past DefaultDeltaHistorySize (64) to evict epoch 1 from ring buffer.
	for range store.DefaultDeltaHistorySize + 5 {
		if _, err := st.RefreshLease(); err != nil {
			t.Fatalf("RefreshLease() error: %v", err)
		}
	}

	// Lagged client requesting LastSeenEpoch=1 must fall back to FullTable snapshot.
	lagCtx, lagCancel := context.WithCancel(ctx)
	defer lagCancel()
	lagStream, err := client.WatchKeyTableUpdates(lagCtx, &rcnpb.SyncRequest{LastSeenEpoch: 1})
	if err != nil {
		t.Fatalf("WatchKeyTableUpdates(lagged) error: %v", err)
	}
	lagUpd, err := lagStream.Recv()
	if err != nil {
		t.Fatalf("lagStream.Recv() error: %v", err)
	}
	if lagUpd.GetFullTable() == nil {
		t.Fatalf("lagged client update = %T, want FullTable fallback", lagUpd.Update)
	}
	lagKT, err := verifier.VerifySignedKeyTable(lagUpd.GetFullTable(), clk.Now(), 1)
	if err != nil {
		t.Fatalf("VerifySignedKeyTable(lagged fallback) error: %v", err)
	}
	if lagKT.Epoch != uint64(3+store.DefaultDeltaHistorySize+5) {
		t.Fatalf("lagged fallback epoch = %d, want %d", lagKT.Epoch, 3+store.DefaultDeltaHistorySize+5)
	}

	stats := srv.Stats()
	if stats.FullSyncsServed < 2 {
		t.Errorf("Stats().FullSyncsServed = %d, want >= 2", stats.FullSyncsServed)
	}
	if stats.DeltasServed < 4 {
		t.Errorf("Stats().DeltasServed = %d, want >= 4", stats.DeltasServed)
	}
}

type blockingLatestStore struct {
	store.Store
	entered chan struct{}
	release chan struct{}
	active  atomic.Int32
	peak    atomic.Int32
	block   atomic.Bool
}

func (b *blockingLatestStore) Latest() *rcnpb.SignedKeyTable {
	if b.block.Load() {
		cur := b.active.Add(1)
		for {
			prev := b.peak.Load()
			if cur <= prev || b.peak.CompareAndSwap(prev, cur) {
				break
			}
		}
		b.entered <- struct{}{}
		<-b.release
		b.active.Add(-1)
	}
	return b.Store.Latest()
}

func TestFullSyncBackpressureSemaphore(t *testing.T) {
	t.Parallel()

	// Validate invalid semaphore option values in server.New.
	signer, err := keytable.GenerateSignerV1("opt-check")
	if err != nil {
		t.Fatalf("GenerateSignerV1() error: %v", err)
	}
	memSt, err := store.NewMemoryStore(signer, time.Hour, nil)
	if err != nil {
		t.Fatalf("NewMemoryStore() error: %v", err)
	}
	if _, err := server.New(memSt, metadataNodeAuth{}, server.WithMaxConcurrentFullSyncs(0)); err == nil {
		t.Error("server.New(maxConcurrentFullSyncs=0) = nil error, want error")
	}
	if _, err := server.New(memSt, metadataNodeAuth{}, server.WithFullSyncWaitTimeout(-time.Second)); err == nil {
		t.Error("server.New(fullSyncWaitTimeout=-1s) = nil error, want error")
	}

	blocker := &blockingLatestStore{
		entered: make(chan struct{}, 4),
		release: make(chan struct{}),
	}
	blocker.block.Store(true)

	client, srv, _, _, _ := startTestServerWithOpts(
		t,
		func(st store.Store) store.Store {
			blocker.Store = st
			return blocker
		},
		server.WithMaxConcurrentFullSyncs(2),
		server.WithFullSyncWaitTimeout(30*time.Millisecond),
	)

	ctx, cancel := context.WithTimeout(t.Context(), 10*time.Second)
	defer cancel()

	// Saturate both full-sync slots.
	var wg sync.WaitGroup
	errCh := make(chan error, 2)
	for range 2 {
		wg.Add(1)
		go func() {
			defer wg.Done()
			_, callErr := client.GetKeyTable(ctx, &rcnpb.SyncRequest{})
			errCh <- callErr
		}()
	}
	for range 2 {
		select {
		case <-blocker.entered:
		case <-ctx.Done():
			t.Fatal("timed out waiting for full sync holders to enter Latest()")
		}
	}

	// Third concurrent full sync must time out on the semaphore with ResourceExhausted.
	if _, err := client.GetKeyTable(ctx, &rcnpb.SyncRequest{}); status.Code(err) != codes.ResourceExhausted {
		t.Errorf("GetKeyTable(saturated) code = %v, want ResourceExhausted", status.Code(err))
	}
	if got := blocker.peak.Load(); got > 2 {
		t.Errorf("peak concurrent full syncs = %d, want <= 2", got)
	}
	if drops := srv.Stats().FullSyncBackpressureDrops; drops != 1 {
		t.Errorf("FullSyncBackpressureDrops = %d, want 1", drops)
	}

	// Release holders and verify normal requests succeed again.
	blocker.block.Store(false)
	close(blocker.release)
	wg.Wait()
	close(errCh)
	for callErr := range errCh {
		if callErr != nil {
			t.Errorf("held GetKeyTable() error = %v, want nil", callErr)
		}
	}

	if _, err := client.GetKeyTable(ctx, &rcnpb.SyncRequest{}); err != nil {
		t.Fatalf("GetKeyTable(after release) error: %v", err)
	}
	if served := srv.Stats().FullSyncsServed; served != 3 {
		t.Errorf("FullSyncsServed = %d, want 3", served)
	}
}

func TestWatchKeyTableUpdatesExternalSQLiteReload(t *testing.T) {
	t.Parallel()

	signer, err := keytable.GenerateSignerV1("coord-sqlite-watch-v1")
	if err != nil {
		t.Fatalf("GenerateSignerV1() error: %v", err)
	}
	verifier, err := keytable.NewVerifier(rcnpb.CryptoSuiteVersion_CRYPTO_SUITE_VERSION_V1, signer.PublicKeyV1())
	if err != nil {
		t.Fatalf("NewVerifier() error: %v", err)
	}
	clk := &testClock{now: time.Unix(1_700_000_000, 0).UTC()}
	dbPath := filepath.Join(t.TempDir(), "coord.db")

	coordStore, err := store.NewSQLiteStore(dbPath, signer, 24*time.Hour, clk.Now)
	if err != nil {
		t.Fatalf("NewSQLiteStore(coord) error: %v", err)
	}
	t.Cleanup(func() {
		if closeErr := coordStore.Close(); closeErr != nil {
			t.Errorf("coordStore.Close() error: %v", closeErr)
		}
	})

	// Seed peer 1 and peer 2 before the client connects.
	if _, err := coordStore.EnrollNode(1, testWGKey(181), keytable.IPv4(10, 253, 12, 1), nil, "us-east"); err != nil {
		t.Fatalf("coordStore.EnrollNode(1) error: %v", err)
	}
	if _, err := coordStore.EnrollNode(2, testWGKey(182), keytable.IPv4(10, 253, 12, 2), nil, "us-west"); err != nil {
		t.Fatalf("coordStore.EnrollNode(2) error: %v", err)
	}

	nocStore, err := store.NewSQLiteStore(dbPath, signer, 24*time.Hour, clk.Now)
	if err != nil {
		t.Fatalf("NewSQLiteStore(noc) error: %v", err)
	}
	t.Cleanup(func() {
		if closeErr := nocStore.Close(); closeErr != nil {
			t.Errorf("nocStore.Close() error: %v", closeErr)
		}
	})

	srv, err := server.New(coordStore, metadataNodeAuth{})
	if err != nil {
		t.Fatalf("server.New() error: %v", err)
	}
	lis := bufconn.Listen(1024 * 1024)
	grpcServer := grpc.NewServer()
	rcnpb.RegisterCoordinationServer(grpcServer, srv)

	serveDone := make(chan struct{})
	go func() {
		defer close(serveDone)
		if serveErr := grpcServer.Serve(lis); serveErr != nil && !errors.Is(serveErr, grpc.ErrServerStopped) {
			t.Errorf("grpcServer.Serve() error: %v", serveErr)
		}
	}()

	conn, err := grpc.NewClient(
		"passthrough:///bufnet",
		grpc.WithContextDialer(func(ctx context.Context, _ string) (net.Conn, error) {
			return lis.DialContext(ctx)
		}),
		grpc.WithTransportCredentials(insecure.NewCredentials()),
	)
	if err != nil {
		t.Fatalf("grpc.NewClient() error: %v", err)
	}
	t.Cleanup(func() {
		if closeErr := conn.Close(); closeErr != nil {
			t.Errorf("conn.Close() error: %v", closeErr)
		}
		grpcServer.GracefulStop()
		if closeErr := lis.Close(); closeErr != nil && !errors.Is(closeErr, net.ErrClosed) {
			t.Errorf("lis.Close() error: %v", closeErr)
		}
		<-serveDone
	})

	client := rcnpb.NewCoordinationClient(conn)
	ctx, cancel := context.WithTimeout(t.Context(), 10*time.Second)
	defer cancel()

	stream, err := client.WatchKeyTableUpdates(ctx, &rcnpb.SyncRequest{LastSeenEpoch: 0})
	if err != nil {
		t.Fatalf("WatchKeyTableUpdates() error: %v", err)
	}

	// Initial full snapshot at epoch 2 with peers 1 and 2.
	upd1, err := stream.Recv()
	if err != nil {
		t.Fatalf("stream.Recv(initial) error: %v", err)
	}
	if upd1.GetFullTable() == nil {
		t.Fatalf("initial update = %T, want FullTable", upd1.Update)
	}
	curKT, err := verifier.VerifySignedKeyTable(upd1.GetFullTable(), clk.Now(), 0)
	if err != nil {
		t.Fatalf("VerifySignedKeyTable(initial) error: %v", err)
	}
	if curKT.Epoch != 2 || len(curKT.Peers) != 2 {
		t.Fatalf("initial table = (epoch=%d, peers=%d), want (2, 2)", curKT.Epoch, len(curKT.Peers))
	}

	// External rcn-noc handle revokes peer 2 -> ReloadIfStale pushes a Delta to the live stream.
	if _, err := nocStore.RevokeNode(2); err != nil {
		t.Fatalf("nocStore.RevokeNode(2) error: %v", err)
	}
	reloaded, ep, err := coordStore.ReloadIfStale()
	if err != nil || !reloaded || ep != 3 {
		t.Fatalf("ReloadIfStale(revoke) = (%v, %d, %v), want (true, 3, nil)", reloaded, ep, err)
	}

	upd2, err := stream.Recv()
	if err != nil {
		t.Fatalf("stream.Recv(after external revoke) error: %v", err)
	}
	if upd2.GetDelta() == nil {
		t.Fatalf("external revoke update = %T, want Delta", upd2.Update)
	}
	curKT, err = verifier.VerifyAndApplyDelta(curKT, upd2.GetDelta(), clk.Now())
	if err != nil {
		t.Fatalf("VerifyAndApplyDelta(external revoke) error: %v", err)
	}
	if curKT.Epoch != 3 || len(curKT.Peers) != 1 || curKT.Peers[0].NodeId != 1 {
		t.Fatalf("after external revoke: epoch=%d peers=%+v, want epoch 3 with only node 1", curKT.Epoch, curKT.Peers)
	}

	// External rcn-noc handle performs a multi-epoch batch (enroll + set-username -> epoch 3 -> 5).
	if _, err := nocStore.EnrollNode(3, testWGKey(183), keytable.IPv4(10, 253, 12, 3), nil, "eu-central"); err != nil {
		t.Fatalf("nocStore.EnrollNode(3) error: %v", err)
	}
	if _, err := nocStore.SetUsername(3, "alice"); err != nil {
		t.Fatalf("nocStore.SetUsername(3, alice) error: %v", err)
	}
	reloaded, ep, err = coordStore.ReloadIfStale()
	if err != nil || !reloaded || ep != 5 {
		t.Fatalf("ReloadIfStale(multi-epoch) = (%v, %d, %v), want (true, 5, nil)", reloaded, ep, err)
	}

	upd3, err := stream.Recv()
	if err != nil {
		t.Fatalf("stream.Recv(after multi-epoch external write) error: %v", err)
	}
	if upd3.GetDelta() == nil {
		t.Fatalf("multi-epoch external update = %T, want Delta", upd3.Update)
	}
	curKT, err = verifier.VerifyAndApplyDelta(curKT, upd3.GetDelta(), clk.Now())
	if err != nil {
		t.Fatalf("VerifyAndApplyDelta(multi-epoch 3->5) error: %v", err)
	}
	if curKT.Epoch != 5 || len(curKT.Peers) != 2 || curKT.Peers[1].NodeId != 3 || curKT.Peers[1].Username != "alice" {
		t.Fatalf("after multi-epoch reload: epoch=%d peers=%+v, want epoch 5 with node 3 (alice)", curKT.Epoch, curKT.Peers)
	}
}
