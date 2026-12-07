package server_test

import (
	"context"
	"errors"
	"fmt"
	"io"
	"math/rand/v2"
	"net"
	"os"
	"slices"
	"strconv"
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

func genSeed(t *testing.T) uint64 {
	t.Helper()
	var seed uint64
	if raw := os.Getenv("RCN_GEN_SEED"); raw != "" {
		parsed, err := strconv.ParseUint(raw, 0, 64)
		if err != nil {
			t.Fatalf("parse RCN_GEN_SEED=%q: %v", raw, err)
		}
		seed = parsed
	} else {
		seed = uint64(time.Now().UnixNano())
	}
	t.Logf("generative seed=%d (reproduce with RCN_GEN_SEED=%d)", seed, seed)
	return seed
}

type grpcModelNode struct {
	nodeID uint64
	pubKey [keytable.WGKeySize]byte
	mgmtIP uint32
	allocs map[uint32]time.Time
}

func freshServerKey(seed, seq uint64) [keytable.WGKeySize]byte {
	var k [keytable.WGKeySize]byte
	for i := range 8 {
		k[i] = byte(seed >> (8 * i))
		k[8+i] = byte(seq >> (8 * i))
		k[16+i] = byte((seed ^ (seq * 0x9e3779b97f4a7c15)) >> (8 * i))
		k[24+i] = byte((seed + seq*173) >> (8 * i))
	}
	return k
}

func TestGenerativeGRPCMultiClient(t *testing.T) {
	t.Parallel()

	seed := genSeed(t)
	rng := rand.New(rand.NewPCG(seed, seed^0x9e3779b97f4a7c15))

	quota := 2 + rng.IntN(5) // 2..6
	leaseTTL := time.Duration(1+rng.IntN(24)) * time.Hour

	signer, err := keytable.GenerateSignerV1("coord-grpc-gen-v1")
	if err != nil {
		t.Fatalf("seed=%d GenerateSignerV1() error: %v", seed, err)
	}
	verifier, err := keytable.NewVerifier(rcnpb.CryptoSuiteVersion_CRYPTO_SUITE_VERSION_V1, signer.PublicKeyV1())
	if err != nil {
		t.Fatalf("seed=%d NewVerifier() error: %v", seed, err)
	}
	clk := &testClock{now: time.Unix(1_700_000_000+rng.Int64N(1_000_000), 0).UTC()}
	st, err := store.NewMemoryStore(signer, leaseTTL, clk.Now)
	if err != nil {
		t.Fatalf("seed=%d NewMemoryStore() error: %v", seed, err)
	}
	t.Cleanup(func() {
		if closeErr := st.Close(); closeErr != nil {
			t.Errorf("MemoryStore.Close() error: %v", closeErr)
		}
	})

	srv, err := server.New(
		st,
		metadataNodeAuth{},
		server.WithMaxAllocationsPerNode(quota),
		server.WithClock(clk.Now),
		server.WithRotateKeyMinInterval(0),
	)
	if err != nil {
		t.Fatalf("seed=%d server.New() error: %v", seed, err)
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
		grpcServer.Stop()
		_ = lis.Close() // Best-effort cleanup on dial failure.
		<-serveDone
		t.Fatalf("seed=%d grpc.NewClient() error: %v", seed, err)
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

	coordClient := rcnpb.NewCoordinationClient(conn)
	ipClient := rcnpb.NewIPAllocationClient(conn)

	ctx, cancel := context.WithTimeout(t.Context(), 30*time.Second)
	defer cancel()

	watchCtx, watchCancel := context.WithCancel(ctx)
	defer watchCancel()

	watchStream, err := coordClient.WatchKeyTable(watchCtx, &rcnpb.SyncRequest{LastSeenEpoch: 0})
	if err != nil {
		t.Fatalf("seed=%d WatchKeyTable() error: %v", seed, err)
	}

	activeNodes := make(map[uint64]*grpcModelNode)
	var revokedNodeIDs []uint64
	var revokedKeys [][keytable.WGKeySize]byte
	usedClientIPs := make(map[uint32]uint64)
	usedMgmtIPs := make(map[uint32]struct{})

	var modelEpoch uint64
	var watchLastEpoch uint64
	var latestExpiresAt int64
	nextNodeID := uint64(1)
	nextKeySeq := uint64(1)
	nextMgmtHost := uint32(1)

	sortedActiveIDs := func() []uint64 {
		ids := make([]uint64, 0, len(activeNodes))
		for id := range activeNodes {
			ids = append(ids, id)
		}
		slices.Sort(ids)
		return ids
	}

	freshMgmtIP := func() uint32 {
		for {
			h := nextMgmtHost
			nextMgmtHost++
			ip := keytable.IPv4(10, 253, byte((h>>8)&0xff), byte(h&0xff))
			if _, used := usedMgmtIPs[ip]; !used {
				return ip
			}
		}
	}

	verifyTableMatchesModel := func(step int, label string, kt *rcnpb.KeyTable) {
		t.Helper()
		if kt.Epoch != modelEpoch {
			t.Fatalf("seed=%d step=%d %s epoch = %d, want %d", seed, step, label, kt.Epoch, modelEpoch)
		}
		idx, idxErr := keytable.BuildIndex(kt)
		if idxErr != nil {
			t.Fatalf("seed=%d step=%d %s BuildIndex() error: %v", seed, step, label, idxErr)
		}
		if len(kt.Peers) != len(activeNodes) {
			t.Fatalf("seed=%d step=%d %s peer count = %d, want %d", seed, step, label, len(kt.Peers), len(activeNodes))
		}
		for id, mn := range activeNodes {
			peer, ok := idx.ByNode(id)
			if !ok {
				t.Fatalf("seed=%d step=%d %s missing active node %d", seed, step, label, id)
			}
			byKey, ok := idx.ByKey(mn.pubKey)
			if !ok || byKey != peer {
				t.Fatalf("seed=%d step=%d %s key mismatch for node %d", seed, step, label, id)
			}
			if peer.MgmtIp.Address != mn.mgmtIP {
				t.Fatalf("seed=%d step=%d %s node %d mgmtIP = %s, want %s",
					seed, step, label, id, keytable.FormatIPv4(peer.MgmtIp.Address), keytable.FormatIPv4(mn.mgmtIP))
			}
			if len(peer.ClientIps) != len(mn.allocs) {
				t.Fatalf("seed=%d step=%d %s node %d clientIP count = %d, want %d",
					seed, step, label, id, len(peer.ClientIps), len(mn.allocs))
			}
			for _, cip := range peer.ClientIps {
				if _, owned := mn.allocs[cip.Address]; !owned {
					t.Fatalf("seed=%d step=%d %s node %d unexpected clientIP %s",
						seed, step, label, id, keytable.FormatIPv4(cip.Address))
				}
			}
		}
		for _, rk := range revokedKeys {
			if _, present := idx.ByKey(rk); present {
				t.Fatalf("seed=%d step=%d %s revoked key still present at epoch %d", seed, step, label, kt.Epoch)
			}
		}
	}

	drainWatch := func(step int) {
		t.Helper()
		for watchLastEpoch < modelEpoch {
			skt, recvErr := watchStream.Recv()
			if recvErr != nil {
				t.Fatalf("seed=%d step=%d WatchKeyTable.Recv() error: %v", seed, step, recvErr)
			}
			kt, verErr := verifier.VerifySignedKeyTable(skt, clk.Now(), watchLastEpoch)
			if verErr != nil {
				t.Fatalf("seed=%d step=%d VerifySignedKeyTable(watch, lastSeen=%d) error: %v", seed, step, watchLastEpoch, verErr)
			}
			watchLastEpoch = kt.Epoch
			if watchLastEpoch == modelEpoch {
				latestExpiresAt = kt.ExpiresAtUnix
				verifyTableMatchesModel(step, "WatchKeyTable", kt)
			}
		}
	}

	enrollNode := func(step int) {
		t.Helper()
		id := nextNodeID
		nextNodeID++
		pk := freshServerKey(seed, nextKeySeq)
		nextKeySeq++
		mgmtIP := freshMgmtIP()
		if _, enrollErr := st.EnrollNode(id, pk, mgmtIP, []*rcnpb.UnderlayEndpoint{
			{Host: fmt.Sprintf("198.51.100.%d", 1+rng.IntN(254)), Port: uint32(50000 + rng.IntN(10000))},
		}, fmt.Sprintf("region-%d", rng.IntN(3))); enrollErr != nil {
			t.Fatalf("seed=%d step=%d EnrollNode(%d) error: %v", seed, step, id, enrollErr)
		}
		modelEpoch++
		usedMgmtIPs[mgmtIP] = struct{}{}
		activeNodes[id] = &grpcModelNode{
			nodeID: id,
			pubKey: pk,
			mgmtIP: mgmtIP,
			allocs: make(map[uint32]time.Time),
		}
		drainWatch(step)
	}

	// Enroll 3 initial nodes to enable multi-client and cross-subscriber ops right away.
	for range 3 {
		enrollNode(-1)
	}

	pickBadNodeID := func() uint64 {
		if len(revokedNodeIDs) > 0 && rng.IntN(2) == 0 {
			return revokedNodeIDs[rng.IntN(len(revokedNodeIDs))]
		}
		return nextNodeID + 500 + uint64(rng.IntN(500))
	}

	const numSteps = 200
	for step := range numSteps {
		op := rng.IntN(10)
		switch op {
		case 0: // GetKeyTable
			skt, rpcErr := coordClient.GetKeyTable(ctx, &rcnpb.SyncRequest{LastSeenEpoch: 0})
			if status.Code(rpcErr) != codes.OK {
				t.Fatalf("seed=%d step=%d GetKeyTable() code = %v, want OK (err=%v)", seed, step, status.Code(rpcErr), rpcErr)
			}
			nowUnix := clk.Now().Unix()
			kt, verErr := verifier.VerifySignedKeyTable(skt, clk.Now(), modelEpoch-1)
			if nowUnix <= latestExpiresAt {
				if verErr != nil {
					t.Fatalf("seed=%d step=%d VerifySignedKeyTable(GetKeyTable, valid) error: %v", seed, step, verErr)
				}
				verifyTableMatchesModel(step, "GetKeyTable", kt)
			} else if !errors.Is(verErr, keytable.ErrLeaseExpired) {
				t.Fatalf("seed=%d step=%d VerifySignedKeyTable(GetKeyTable, expired) error = %v, want %v",
					seed, step, verErr, keytable.ErrLeaseExpired)
			}

		case 1: // UpdateUnderlay (valid, unauthenticated, unknown node, invalid underlay)
			ids := sortedActiveIDs()
			switch rng.IntN(4) {
			case 0: // Unauthenticated
				_, rpcErr := coordClient.UpdateUnderlay(ctx, &rcnpb.UpdateUnderlayRequest{
					UnderlayEndpoints: []*rcnpb.UnderlayEndpoint{{Host: "203.0.113.1", Port: 51820}},
				})
				if got := status.Code(rpcErr); got != codes.Unauthenticated {
					t.Fatalf("seed=%d step=%d UpdateUnderlay(unauth) code = %v, want Unauthenticated", seed, step, got)
				}
			case 1: // Unknown or revoked node
				badID := pickBadNodeID()
				_, rpcErr := coordClient.UpdateUnderlay(withNodeID(ctx, badID), &rcnpb.UpdateUnderlayRequest{
					UnderlayEndpoints: []*rcnpb.UnderlayEndpoint{{Host: "203.0.113.2", Port: 51820}},
				})
				if got := status.Code(rpcErr); got != codes.NotFound {
					t.Fatalf("seed=%d step=%d UpdateUnderlay(unknown %d) code = %v, want NotFound", seed, step, badID, got)
				}
			case 2: // Invalid underlay on active node
				nid := ids[rng.IntN(len(ids))]
				badEp := &rcnpb.UnderlayEndpoint{Host: "", Port: 51820}
				if rng.IntN(2) == 0 {
					badEp = &rcnpb.UnderlayEndpoint{Host: "203.0.113.9", Port: 70000}
				}
				_, rpcErr := coordClient.UpdateUnderlay(withNodeID(ctx, nid), &rcnpb.UpdateUnderlayRequest{
					UnderlayEndpoints: []*rcnpb.UnderlayEndpoint{badEp},
				})
				if got := status.Code(rpcErr); got != codes.InvalidArgument {
					t.Fatalf("seed=%d step=%d UpdateUnderlay(invalid) code = %v, want InvalidArgument", seed, step, got)
				}
			default: // Valid update
				nid := ids[rng.IntN(len(ids))]
				_, rpcErr := coordClient.UpdateUnderlay(withNodeID(ctx, nid), &rcnpb.UpdateUnderlayRequest{
					UnderlayEndpoints: []*rcnpb.UnderlayEndpoint{
						{Host: fmt.Sprintf("203.0.113.%d", 1+rng.IntN(254)), Port: uint32(40000 + rng.IntN(20000))},
					},
				})
				if got := status.Code(rpcErr); got != codes.OK {
					t.Fatalf("seed=%d step=%d UpdateUnderlay(valid node %d) code = %v, want OK (err=%v)", seed, step, nid, got, rpcErr)
				}
				modelEpoch++
				drainWatch(step)
			}

		case 2: // RotateKey (valid, unauthenticated, bad length, reused key, unknown node)
			ids := sortedActiveIDs()
			switch rng.IntN(5) {
			case 0: // Unauthenticated
				k := freshServerKey(seed, nextKeySeq)
				_, rpcErr := coordClient.RotateKey(ctx, &rcnpb.RotateKeyRequest{NewWgPublicKey: k[:]})
				if got := status.Code(rpcErr); got != codes.Unauthenticated {
					t.Fatalf("seed=%d step=%d RotateKey(unauth) code = %v, want Unauthenticated", seed, step, got)
				}
			case 1: // Invalid key length
				nid := ids[rng.IntN(len(ids))]
				badLen := rng.IntN(keytable.WGKeySize)
				if rng.IntN(2) == 0 {
					badLen = keytable.WGKeySize + 1 + rng.IntN(16)
				}
				_, rpcErr := coordClient.RotateKey(withNodeID(ctx, nid), &rcnpb.RotateKeyRequest{
					NewWgPublicKey: make([]byte, badLen),
				})
				if got := status.Code(rpcErr); got != codes.InvalidArgument {
					t.Fatalf("seed=%d step=%d RotateKey(badLen=%d) code = %v, want InvalidArgument", seed, step, badLen, got)
				}
			case 2: // Reused key (active or previously revoked)
				nid := ids[rng.IntN(len(ids))]
				var reused [keytable.WGKeySize]byte
				if len(revokedKeys) > 0 && rng.IntN(2) == 0 {
					reused = revokedKeys[rng.IntN(len(revokedKeys))]
				} else {
					otherID := ids[rng.IntN(len(ids))]
					reused = activeNodes[otherID].pubKey
				}
				_, rpcErr := coordClient.RotateKey(withNodeID(ctx, nid), &rcnpb.RotateKeyRequest{NewWgPublicKey: reused[:]})
				if got := status.Code(rpcErr); got != codes.AlreadyExists {
					t.Fatalf("seed=%d step=%d RotateKey(reused) code = %v, want AlreadyExists", seed, step, got)
				}
			case 3: // Unknown / revoked node
				badID := pickBadNodeID()
				k := freshServerKey(seed, nextKeySeq)
				_, rpcErr := coordClient.RotateKey(withNodeID(ctx, badID), &rcnpb.RotateKeyRequest{NewWgPublicKey: k[:]})
				if got := status.Code(rpcErr); got != codes.NotFound {
					t.Fatalf("seed=%d step=%d RotateKey(unknown %d) code = %v, want NotFound", seed, step, badID, got)
				}
			default: // Valid rotation
				nid := ids[rng.IntN(len(ids))]
				oldKey := activeNodes[nid].pubKey
				newKey := freshServerKey(seed, nextKeySeq)
				nextKeySeq++
				prevEpoch := modelEpoch
				resp, rpcErr := coordClient.RotateKey(withNodeID(ctx, nid), &rcnpb.RotateKeyRequest{NewWgPublicKey: newKey[:]})
				if got := status.Code(rpcErr); got != codes.OK {
					t.Fatalf("seed=%d step=%d RotateKey(valid node %d) code = %v, want OK (err=%v)", seed, step, nid, got, rpcErr)
				}
				modelEpoch++
				revokedKeys = append(revokedKeys, oldKey)
				activeNodes[nid].pubKey = newKey

				kt, verErr := verifier.VerifySignedKeyTable(resp.LatestTable, clk.Now(), prevEpoch)
				if verErr != nil {
					t.Fatalf("seed=%d step=%d VerifySignedKeyTable(RotateKey resp) error: %v", seed, step, verErr)
				}
				verifyTableMatchesModel(step, "RotateKey", kt)
				drainWatch(step)
			}

		case 3, 4: // IPAllocation.Request (up to & beyond quota, unauth, unknown)
			ids := sortedActiveIDs()
			switch rng.IntN(5) {
			case 0: // Unauthenticated
				_, rpcErr := ipClient.Request(ctx, &rcnpb.Nothing{})
				if got := status.Code(rpcErr); got != codes.Unauthenticated {
					t.Fatalf("seed=%d step=%d IPAllocation.Request(unauth) code = %v, want Unauthenticated", seed, step, got)
				}
			case 1: // Unknown / revoked node
				badID := pickBadNodeID()
				_, rpcErr := ipClient.Request(withNodeID(ctx, badID), &rcnpb.Nothing{})
				if got := status.Code(rpcErr); got != codes.NotFound {
					t.Fatalf("seed=%d step=%d IPAllocation.Request(unknown %d) code = %v, want NotFound", seed, step, badID, got)
				}
			default: // Authenticated active node (exercises both OK and ResourceExhausted!)
				nid := ids[rng.IntN(len(ids))]
				node := activeNodes[nid]
				resp, rpcErr := ipClient.Request(withNodeID(ctx, nid), &rcnpb.Nothing{})
				if len(node.allocs) >= quota {
					if got := status.Code(rpcErr); got != codes.ResourceExhausted {
						t.Fatalf("seed=%d step=%d IPAllocation.Request(node %d at quota %d) code = %v, want ResourceExhausted",
							seed, step, nid, quota, got)
					}
				} else {
					if got := status.Code(rpcErr); got != codes.OK {
						t.Fatalf("seed=%d step=%d IPAllocation.Request(node %d, %d/%d) code = %v, want OK (err=%v)",
							seed, step, nid, len(node.allocs), quota, got, rpcErr)
					}
					addr := resp.GetAllocation().GetAddress()
					if !keytable.IsClientIP(addr) {
						t.Fatalf("seed=%d step=%d Request allocated non-client IP %s", seed, step, keytable.FormatIPv4(addr))
					}
					if prevOwner, dup := usedClientIPs[addr]; dup {
						t.Fatalf("seed=%d step=%d Request allocated already-used IP %s (owner=%d)",
							seed, step, keytable.FormatIPv4(addr), prevOwner)
					}
					if resp.TimeToLiveDays != keytable.TTLBuckets[0] {
						t.Fatalf("seed=%d step=%d Request TTL = %d, want %d", seed, step, resp.TimeToLiveDays, keytable.TTLBuckets[0])
					}
					modelEpoch++
					node.allocs[addr] = clk.Now().UTC()
					usedClientIPs[addr] = nid
					drainWatch(step)
				}
			}

		case 5, 6: // IPAllocation.Release (own IP, cross-subscriber denial, non-existent, invalid, unauth)
			ids := sortedActiveIDs()
			switch rng.IntN(6) {
			case 0: // Unauthenticated
				_, rpcErr := ipClient.Release(ctx, &rcnpb.ReleaseRequest{
					Address: &rcnpb.Ipv4Address{Address: keytable.IPv4(10, 128, 0, 1)},
				})
				if got := status.Code(rpcErr); got != codes.Unauthenticated {
					t.Fatalf("seed=%d step=%d IPAllocation.Release(unauth) code = %v, want Unauthenticated", seed, step, got)
				}
			case 1: // Invalid argument (nil address or non-client IP)
				nid := ids[rng.IntN(len(ids))]
				req := &rcnpb.ReleaseRequest{}
				if rng.IntN(2) == 0 {
					req.Address = &rcnpb.Ipv4Address{Address: keytable.IPv4(10, 253, 0, 1)}
				}
				_, rpcErr := ipClient.Release(withNodeID(ctx, nid), req)
				if got := status.Code(rpcErr); got != codes.InvalidArgument {
					t.Fatalf("seed=%d step=%d IPAllocation.Release(invalid) code = %v, want InvalidArgument", seed, step, got)
				}
			case 2: // Non-existent / unallocated client IP
				nid := ids[rng.IntN(len(ids))]
				var unalloc uint32
				for {
					cand := keytable.IPv4(10, 128+byte(rng.IntN(64)), byte(1+rng.IntN(250)), byte(1+rng.IntN(250)))
					if _, used := usedClientIPs[cand]; !used {
						unalloc = cand
						break
					}
				}
				_, rpcErr := ipClient.Release(withNodeID(ctx, nid), &rcnpb.ReleaseRequest{
					Address: &rcnpb.Ipv4Address{Address: unalloc},
				})
				if got := status.Code(rpcErr); got != codes.NotFound {
					t.Fatalf("seed=%d step=%d IPAllocation.Release(unallocated %s) code = %v, want NotFound",
						seed, step, keytable.FormatIPv4(unalloc), got)
				}
			case 3: // Cross-subscriber IP release -> PermissionDenied
				if len(usedClientIPs) == 0 || len(ids) < 2 {
					break
				}
				var ownedIPs []uint32
				for ip := range usedClientIPs {
					ownedIPs = append(ownedIPs, ip)
				}
				slices.Sort(ownedIPs)
				targetIP := ownedIPs[rng.IntN(len(ownedIPs))]
				ownerID := usedClientIPs[targetIP]
				var otherID uint64
				for _, id := range ids {
					if id != ownerID {
						otherID = id
						break
					}
				}
				_, rpcErr := ipClient.Release(withNodeID(ctx, otherID), &rcnpb.ReleaseRequest{
					Address: &rcnpb.Ipv4Address{Address: targetIP},
				})
				if got := status.Code(rpcErr); got != codes.PermissionDenied {
					t.Fatalf("seed=%d step=%d IPAllocation.Release(cross-subscriber node %d releasing %s owned by %d) code = %v, want PermissionDenied",
						seed, step, otherID, keytable.FormatIPv4(targetIP), ownerID, got)
				}
			case 4: // Unknown/revoked caller node
				badID := pickBadNodeID()
				_, rpcErr := ipClient.Release(withNodeID(ctx, badID), &rcnpb.ReleaseRequest{
					Address: &rcnpb.Ipv4Address{Address: keytable.IPv4(10, 128, 0, 1)},
				})
				if got := status.Code(rpcErr); got != codes.NotFound {
					t.Fatalf("seed=%d step=%d IPAllocation.Release(unknown node %d) code = %v, want NotFound", seed, step, badID, got)
				}
			default: // Own IP release -> OK
				var owners []uint64
				for _, id := range ids {
					if len(activeNodes[id].allocs) > 0 {
						owners = append(owners, id)
					}
				}
				if len(owners) == 0 {
					break
				}
				nid := owners[rng.IntN(len(owners))]
				cips := make([]uint32, 0, len(activeNodes[nid].allocs))
				for ip := range activeNodes[nid].allocs {
					cips = append(cips, ip)
				}
				slices.Sort(cips)
				targetIP := cips[rng.IntN(len(cips))]
				_, rpcErr := ipClient.Release(withNodeID(ctx, nid), &rcnpb.ReleaseRequest{
					Address: &rcnpb.Ipv4Address{Address: targetIP},
				})
				if got := status.Code(rpcErr); got != codes.OK {
					t.Fatalf("seed=%d step=%d IPAllocation.Release(own IP %s on node %d) code = %v, want OK (err=%v)",
						seed, step, keytable.FormatIPv4(targetIP), nid, got, rpcErr)
				}
				modelEpoch++
				delete(activeNodes[nid].allocs, targetIP)
				delete(usedClientIPs, targetIP)
				drainWatch(step)
			}

		case 7: // IPAllocation.GetAll (active, unauth, unknown)
			ids := sortedActiveIDs()
			switch rng.IntN(4) {
			case 0: // Unauthenticated
				stream, rpcErr := ipClient.GetAll(ctx, &rcnpb.Nothing{})
				if rpcErr != nil {
					t.Fatalf("seed=%d step=%d GetAll(unauth) dial error: %v", seed, step, rpcErr)
				}
				_, recvErr := stream.Recv()
				if got := status.Code(recvErr); got != codes.Unauthenticated {
					t.Fatalf("seed=%d step=%d GetAll(unauth) code = %v, want Unauthenticated", seed, step, got)
				}
			case 1: // Unknown / revoked node
				badID := pickBadNodeID()
				stream, rpcErr := ipClient.GetAll(withNodeID(ctx, badID), &rcnpb.Nothing{})
				if rpcErr != nil {
					t.Fatalf("seed=%d step=%d GetAll(unknown) dial error: %v", seed, step, rpcErr)
				}
				_, recvErr := stream.Recv()
				if got := status.Code(recvErr); got != codes.NotFound {
					t.Fatalf("seed=%d step=%d GetAll(unknown %d) code = %v, want NotFound", seed, step, badID, got)
				}
			default: // Authenticated active node: verify exact shadow match
				nid := ids[rng.IntN(len(ids))]
				node := activeNodes[nid]
				stream, rpcErr := ipClient.GetAll(withNodeID(ctx, nid), &rcnpb.Nothing{})
				if rpcErr != nil {
					t.Fatalf("seed=%d step=%d GetAll(node %d) dial error: %v", seed, step, nid, rpcErr)
				}
				var gotAll []*rcnpb.AllocationResponse
				for {
					item, recvErr := stream.Recv()
					if errors.Is(recvErr, io.EOF) {
						break
					}
					if recvErr != nil {
						t.Fatalf("seed=%d step=%d GetAll(node %d).Recv() error: %v", seed, step, nid, recvErr)
					}
					gotAll = append(gotAll, item)
				}

				wantIPs := make([]uint32, 0, len(node.allocs))
				for ip := range node.allocs {
					wantIPs = append(wantIPs, ip)
				}
				slices.Sort(wantIPs)

				if len(gotAll) != len(wantIPs) {
					t.Fatalf("seed=%d step=%d GetAll(node %d) len = %d, want %d", seed, step, nid, len(gotAll), len(wantIPs))
				}
				now := clk.Now().UTC()
				for i, wantIP := range wantIPs {
					gotItem := gotAll[i]
					if gotItem.GetAllocation().GetAddress() != wantIP {
						t.Fatalf("seed=%d step=%d GetAll(node %d)[%d] = %s, want %s",
							seed, step, nid, i, keytable.FormatIPv4(gotItem.GetAllocation().GetAddress()), keytable.FormatIPv4(wantIP))
					}
					var wantDays uint32
					allocAt := node.allocs[wantIP]
					if now.After(allocAt) {
						wantDays = uint32(now.Sub(allocAt) / (24 * time.Hour))
					}
					if gotItem.DaysSinceAllocated != wantDays {
						t.Fatalf("seed=%d step=%d GetAll(node %d)[%d] DaysSinceAllocated = %d, want %d",
							seed, step, nid, i, gotItem.DaysSinceAllocated, wantDays)
					}
					if gotItem.TimeToLiveDays != keytable.TTLBuckets[0] {
						t.Fatalf("seed=%d step=%d GetAll(node %d)[%d] TimeToLiveDays = %d, want %d",
							seed, step, nid, i, gotItem.TimeToLiveDays, keytable.TTLBuckets[0])
					}
				}
			}

		case 8: // Server EnrollNode / RevokeNode / RefreshLease
			switch rng.IntN(3) {
			case 0: // EnrollNode
				if len(activeNodes) < 7 {
					enrollNode(step)
				} else {
					if _, refErr := st.RefreshLease(); refErr != nil {
						t.Fatalf("seed=%d step=%d RefreshLease() error: %v", seed, step, refErr)
					}
					modelEpoch++
					drainWatch(step)
				}
			case 1: // RevokeNode (keep at least 2 active nodes for cross-subscriber ops)
				ids := sortedActiveIDs()
				if len(ids) > 2 {
					nid := ids[rng.IntN(len(ids))]
					node := activeNodes[nid]
					if _, revErr := st.RevokeNode(nid); revErr != nil {
						t.Fatalf("seed=%d step=%d RevokeNode(%d) error: %v", seed, step, nid, revErr)
					}
					modelEpoch++
					revokedKeys = append(revokedKeys, node.pubKey)
					revokedNodeIDs = append(revokedNodeIDs, nid)
					delete(usedMgmtIPs, node.mgmtIP)
					for cip := range node.allocs {
						delete(usedClientIPs, cip)
					}
					delete(activeNodes, nid)
					drainWatch(step)
				}
			case 2: // RefreshLease
				if _, refErr := st.RefreshLease(); refErr != nil {
					t.Fatalf("seed=%d step=%d RefreshLease() error: %v", seed, step, refErr)
				}
				modelEpoch++
				drainWatch(step)
			}

		case 9: // Clock Tick
			var delta time.Duration
			switch rng.IntN(3) {
			case 0:
				delta = leaseTTL + time.Duration(1+rng.IntN(120))*time.Second
			case 1:
				delta = time.Duration(1+rng.IntN(3)) * 24 * time.Hour
			default:
				delta = time.Duration(1+rng.IntN(30)) * time.Minute
			}
			clk.Advance(delta)
		}
	}

	watchCancel()
}
