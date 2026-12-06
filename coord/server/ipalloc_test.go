package server_test

import (
	"context"
	"errors"
	"io"
	"net"
	"path/filepath"
	"testing"
	"time"

	"google.golang.org/grpc"
	"google.golang.org/grpc/codes"
	"google.golang.org/grpc/credentials/insecure"
	"google.golang.org/grpc/status"
	"google.golang.org/grpc/test/bufconn"

	"retrocomp.network/coord/server"
	"retrocomp.network/coord/store"
	rcnpb "retrocomp.network/librcn-api"
	"retrocomp.network/pkg/keytable"
)

func startFullTestServer(t *testing.T, maxPerNode int) (
	rcnpb.CoordinationClient,
	rcnpb.IPAllocationClient,
	store.Store,
	*keytable.Verifier,
	*testClock,
) {
	t.Helper()

	signer, err := keytable.GenerateSignerV1("coord-ipalloc-v1")
	if err != nil {
		t.Fatalf("GenerateSignerV1() error: %v", err)
	}
	verifier, err := keytable.NewVerifier(rcnpb.CryptoSuiteVersion_CRYPTO_SUITE_VERSION_V1, signer.PublicKeyV1())
	if err != nil {
		t.Fatalf("NewVerifier() error: %v", err)
	}
	clk := &testClock{now: time.Unix(1_700_000_000, 0).UTC()}
	dbPath := filepath.Join(t.TempDir(), "ipalloc.sqlite")
	st, err := store.NewSQLiteStore(dbPath, signer, 24*time.Hour, clk.Now)
	if err != nil {
		t.Fatalf("NewSQLiteStore() error: %v", err)
	}

	srv, err := server.New(
		st,
		metadataNodeAuth{},
		server.WithMaxAllocationsPerNode(maxPerNode),
		server.WithClock(clk.Now),
	)
	if err != nil {
		t.Fatalf("server.New() error: %v", err)
	}

	lis := bufconn.Listen(1024 * 1024)
	grpcServer := grpc.NewServer()
	srv.Register(grpcServer)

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
		if err := conn.Close(); err != nil {
			t.Errorf("conn.Close() error: %v", err)
		}
		grpcServer.GracefulStop()
		if err := lis.Close(); err != nil && !errors.Is(err, net.ErrClosed) {
			t.Errorf("lis.Close() error: %v", err)
		}
		<-serveDone
		if err := st.Close(); err != nil {
			t.Errorf("store.Close() error: %v", err)
		}
	})

	return rcnpb.NewCoordinationClient(conn), rcnpb.NewIPAllocationClient(conn), st, verifier, clk
}

func TestIPAllocationLifecycleAndWatchNotification(t *testing.T) {
	t.Parallel()

	coordClient, ipClient, st, verifier, clk := startFullTestServer(t, 2)
	ctx, cancel := context.WithTimeout(t.Context(), 10*time.Second)
	defer cancel()

	// Unauthenticated calls are rejected.
	if _, err := ipClient.Request(ctx, &rcnpb.Nothing{}); status.Code(err) != codes.Unauthenticated {
		t.Errorf("unauthenticated Request code = %v, want Unauthenticated", status.Code(err))
	}
	if _, err := ipClient.Release(ctx, &rcnpb.ReleaseRequest{Address: &rcnpb.Ipv4Address{Address: keytable.IPv4(10, 128, 0, 1)}}); status.Code(err) != codes.Unauthenticated {
		t.Errorf("unauthenticated Release code = %v, want Unauthenticated", status.Code(err))
	}
	unauthStream, err := ipClient.GetAll(ctx, &rcnpb.Nothing{})
	if err != nil {
		t.Fatalf("GetAll() dial error: %v", err)
	}
	if _, err := unauthStream.Recv(); status.Code(err) != codes.Unauthenticated {
		t.Errorf("unauthenticated GetAll code = %v, want Unauthenticated", status.Code(err))
	}

	// Unknown node receives NotFound.
	if _, err := ipClient.Request(withNodeID(ctx, 404), &rcnpb.Nothing{}); status.Code(err) != codes.NotFound {
		t.Errorf("Request(unknown node) code = %v, want NotFound", status.Code(err))
	}
	if _, err := ipClient.Release(withNodeID(ctx, 404), &rcnpb.ReleaseRequest{Address: &rcnpb.Ipv4Address{Address: keytable.IPv4(10, 128, 0, 1)}}); status.Code(err) != codes.NotFound {
		t.Errorf("Release(unknown node) code = %v, want NotFound", status.Code(err))
	}

	// Enroll node 1 and node 2.
	if _, err := st.EnrollNode(1, testWGKey(1), keytable.IPv4(10, 253, 0, 1), nil, "us-east"); err != nil {
		t.Fatalf("EnrollNode(1) error: %v", err)
	}
	if _, err := st.EnrollNode(2, testWGKey(2), keytable.IPv4(10, 253, 0, 2), nil, "us-west"); err != nil {
		t.Fatalf("EnrollNode(2) error: %v", err)
	}

	// Start WatchKeyTable at epoch 2 so we verify IPAllocation immediately triggers
	// signed KeyTable updates pushed over WatchKeyTable.
	watchCtx, watchCancel := context.WithCancel(ctx)
	defer watchCancel()
	watchStream, err := coordClient.WatchKeyTable(watchCtx, &rcnpb.SyncRequest{LastSeenEpoch: 2})
	if err != nil {
		t.Fatalf("WatchKeyTable() error: %v", err)
	}
	var lastEpoch uint64 = 2
	recvWatch := func(t *testing.T) *rcnpb.KeyTable {
		t.Helper()
		skt, recvErr := watchStream.Recv()
		if recvErr != nil {
			t.Fatalf("watchStream.Recv() error: %v", recvErr)
		}
		kt, verErr := verifier.VerifySignedKeyTable(skt, clk.Now(), lastEpoch)
		if verErr != nil {
			t.Fatalf("VerifySignedKeyTable() error: %v", verErr)
		}
		lastEpoch = kt.Epoch
		return kt
	}

	node1Ctx := withNodeID(ctx, 1)
	node2Ctx := withNodeID(ctx, 2)

	// Request #1 for node 1 -> 10.128.0.1, TTL bucket 0 (2 days).
	resp1, err := ipClient.Request(node1Ctx, &rcnpb.Nothing{})
	if err != nil {
		t.Fatalf("Request(node 1 #1) error: %v", err)
	}
	if resp1.Allocation.Address != keytable.IPv4(10, 128, 0, 1) || resp1.DaysSinceAllocated != 0 || resp1.TimeToLiveDays != keytable.TTLBuckets[0] {
		t.Fatalf("resp1 = %+v, want 10.128.0.1 age=0 ttl=%d", resp1, keytable.TTLBuckets[0])
	}
	kt := recvWatch(t)
	idx, err := keytable.BuildIndex(kt)
	if err != nil {
		t.Fatalf("BuildIndex() error: %v", err)
	}
	if p, ok := idx.ByIP(resp1.Allocation.Address); !ok || p.NodeId != 1 {
		t.Fatalf("WatchKeyTable missing newly allocated IP for node 1: (%v, %v)", p, ok)
	}

	// Request #2 for node 1 -> 10.128.0.2.
	resp2, err := ipClient.Request(node1Ctx, &rcnpb.Nothing{})
	if err != nil {
		t.Fatalf("Request(node 1 #2) error: %v", err)
	}
	if resp2.Allocation.Address != keytable.IPv4(10, 128, 0, 2) {
		t.Fatalf("resp2 = %s, want 10.128.0.2", keytable.FormatIPv4(resp2.Allocation.Address))
	}
	recvWatch(t)

	// Request #3 for node 1 hits quota (2) -> ResourceExhausted.
	if _, err := ipClient.Request(node1Ctx, &rcnpb.Nothing{}); status.Code(err) != codes.ResourceExhausted {
		t.Errorf("Request(node 1 over quota) code = %v, want ResourceExhausted", status.Code(err))
	}

	// Advance clock by 3 days and promote IP #1 to bucket 1 (7 days); verify GetAll reports updated age & TTL.
	clk.Advance(3 * 24 * time.Hour)
	if _, _, _, err := st.EvaluateAllocationTTL(resp1.Allocation.Address, 5, 5, 5); err != nil {
		t.Fatalf("EvaluateAllocationTTL() error: %v", err)
	}

	getAllStream, err := ipClient.GetAll(node1Ctx, &rcnpb.Nothing{})
	if err != nil {
		t.Fatalf("GetAll(node 1) error: %v", err)
	}
	var gotAll []*rcnpb.AllocationResponse
	for {
		item, recvErr := getAllStream.Recv()
		if errors.Is(recvErr, io.EOF) {
			break
		}
		if recvErr != nil {
			t.Fatalf("GetAll.Recv() error: %v", recvErr)
		}
		gotAll = append(gotAll, item)
	}
	if len(gotAll) != 2 {
		t.Fatalf("GetAll(node 1) returned %d items, want 2", len(gotAll))
	}
	if gotAll[0].Allocation.Address != resp1.Allocation.Address || gotAll[0].DaysSinceAllocated != 3 || gotAll[0].TimeToLiveDays != keytable.TTLBuckets[1] {
		t.Errorf("gotAll[0] = %+v, want addr=10.128.0.1 days=3 ttl=%d", gotAll[0], keytable.TTLBuckets[1])
	}
	if gotAll[1].Allocation.Address != resp2.Allocation.Address || gotAll[1].DaysSinceAllocated != 3 || gotAll[1].TimeToLiveDays != keytable.TTLBuckets[0] {
		t.Errorf("gotAll[1] = %+v, want addr=10.128.0.2 days=3 ttl=%d", gotAll[1], keytable.TTLBuckets[0])
	}

	// Release validation errors: nil address, non-client subnet, unallocated IP.
	if _, err := ipClient.Release(node1Ctx, &rcnpb.ReleaseRequest{}); status.Code(err) != codes.InvalidArgument {
		t.Errorf("Release(nil address) code = %v, want InvalidArgument", status.Code(err))
	}
	if _, err := ipClient.Release(node1Ctx, &rcnpb.ReleaseRequest{Address: &rcnpb.Ipv4Address{Address: keytable.IPv4(10, 253, 0, 1)}}); status.Code(err) != codes.InvalidArgument {
		t.Errorf("Release(mgmt IP) code = %v, want InvalidArgument", status.Code(err))
	}
	if _, err := ipClient.Release(node1Ctx, &rcnpb.ReleaseRequest{Address: &rcnpb.Ipv4Address{Address: keytable.IPv4(10, 128, 9, 9)}}); status.Code(err) != codes.NotFound {
		t.Errorf("Release(unallocated IP) code = %v, want NotFound", status.Code(err))
	}

	// Cross-subscriber protection: node 2 MUST NOT be able to release node 1's IP!
	if _, err := ipClient.Release(node2Ctx, &rcnpb.ReleaseRequest{Address: resp1.Allocation}); status.Code(err) != codes.PermissionDenied {
		t.Errorf("Release(another node's IP) code = %v, want PermissionDenied", status.Code(err))
	}

	// Node 1 releases its own IP; WatchKeyTable immediately observes its removal.
	if _, err := ipClient.Release(node1Ctx, &rcnpb.ReleaseRequest{Address: resp1.Allocation}); err != nil {
		t.Fatalf("Release(own IP) error: %v", err)
	}
	// Note: clock advanced 3 days (> 24h leaseTTL) earlier, so verify with refreshed table!
	// Release created a fresh KeyTable stamped at clk.Now(), so its lease is valid for another 24h.
	ktAfterRelease := recvWatch(t)
	idxAfterRelease, err := keytable.BuildIndex(ktAfterRelease)
	if err != nil {
		t.Fatalf("BuildIndex(after release) error: %v", err)
	}
	if _, present := idxAfterRelease.ByIP(resp1.Allocation.Address); present {
		t.Errorf("released IP %s still present in WatchKeyTable update", keytable.FormatIPv4(resp1.Allocation.Address))
	}
	if p, ok := idxAfterRelease.ByIP(resp2.Allocation.Address); !ok || p.NodeId != 1 {
		t.Errorf("remaining IP %s missing after releasing other IP", keytable.FormatIPv4(resp2.Allocation.Address))
	}

	watchCancel()
}

func TestNewIPAllocationServerValidation(t *testing.T) {
	t.Parallel()

	signer, err := keytable.GenerateSignerV1("k-ipalloc")
	if err != nil {
		t.Fatalf("GenerateSignerV1() error: %v", err)
	}
	st, err := store.NewMemoryStore(signer, time.Hour, nil)
	if err != nil {
		t.Fatalf("NewMemoryStore() error: %v", err)
	}
	defer func() {
		if err := st.Close(); err != nil {
			t.Errorf("Close() error: %v", err)
		}
	}()

	if _, err := server.NewIPAllocationServer(nil, metadataNodeAuth{}, 16, nil); err == nil {
		t.Error("NewIPAllocationServer(nil store) = nil, want error")
	}
	if _, err := server.NewIPAllocationServer(st, nil, 16, nil); err == nil {
		t.Error("NewIPAllocationServer(nil auth) = nil, want error")
	}
	if _, err := server.NewIPAllocationServer(st, metadataNodeAuth{}, -1, nil); err == nil {
		t.Error("NewIPAllocationServer(negative quota) = nil, want error")
	}
	if _, err := server.New(st, metadataNodeAuth{}, server.WithMaxAllocationsPerNode(-5)); err == nil {
		t.Error("server.New(negative quota) = nil, want error")
	}
	if _, err := server.NewIPAllocationServer(st, metadataNodeAuth{}, 0, nil); err != nil {
		t.Errorf("NewIPAllocationServer(default quota) unexpected error: %v", err)
	}
}
