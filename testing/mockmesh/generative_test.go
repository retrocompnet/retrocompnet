package mockmesh_test

import (
	"bytes"
	"context"
	"fmt"
	"math/rand/v2"
	"os"
	"slices"
	"strconv"
	"testing"
	"time"

	"google.golang.org/grpc/codes"
	"google.golang.org/grpc/status"
	"google.golang.org/protobuf/proto"

	"retrocomp.network/coord/server"
	rcnpb "retrocomp.network/librcn-api"
	"retrocomp.network/pkg/keytable"
	"retrocomp.network/testing/mockmesh"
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

type meshModelNode struct {
	node          *mockmesh.MockNode
	nodeID        uint64
	mgmtIP        uint32
	clientIPs     []uint32
	active        bool
	connected     bool
	hasRotated    bool
	lastRotatedAt time.Time
}

type revokedKeyRecord struct {
	pubKey    [keytable.WGKeySize]byte
	srcIP     uint32
	revEpoch  uint64
	revokedAt time.Time
}

func freshMeshKey(seed, seq uint64) [keytable.WGKeySize]byte {
	var k [keytable.WGKeySize]byte
	for i := range 8 {
		k[i] = byte(seed >> (8 * i))
		k[8+i] = byte(seq >> (8 * i))
		k[16+i] = byte((seed ^ (seq * 0x9e3779b97f4a7c15)) >> (8 * i))
		k[24+i] = byte((seed + seq*199) >> (8 * i))
	}
	return k
}

func TestGenerativeMultiNodeMockMesh(t *testing.T) {
	t.Parallel()

	seed := genSeed(t)
	rng := rand.New(rand.NewPCG(seed, seed^0x9e3779b97f4a7c15))

	ctx, cancel := context.WithTimeout(t.Context(), 30*time.Second)
	defer cancel()

	leaseTTL := time.Duration(10+rng.IntN(51)) * time.Minute
	mesh := startTestMesh(t, leaseTTL)

	epochExpires := make(map[uint64]int64)
	var currentEpoch uint64
	var latestExpiresAt int64

	recordTable := func(step int, skt *rcnpb.SignedKeyTable) uint64 {
		t.Helper()
		kt := &rcnpb.KeyTable{}
		if err := proto.Unmarshal(skt.CanonicalPayload, kt); err != nil {
			t.Fatalf("seed=%d step=%d unmarshal CanonicalPayload: %v", seed, step, err)
		}
		epochExpires[kt.Epoch] = kt.ExpiresAtUnix
		if kt.Epoch > currentEpoch {
			currentEpoch = kt.Epoch
			latestExpiresAt = kt.ExpiresAtUnix
		}
		return kt.Epoch
	}

	nextKeySeq := uint64(1)
	nodes := make([]*meshModelNode, 0, 4)
	for i := range 4 {
		nodeID := uint64(i + 1)
		pk := freshMeshKey(seed, nextKeySeq)
		nextKeySeq++
		mgmtIP := keytable.IPv4(10, 253, 0, byte(i+1))
		n, err := mesh.EnrollNode(
			nodeID,
			pk,
			mgmtIP,
			[]*rcnpb.UnderlayEndpoint{{Host: fmt.Sprintf("198.51.100.%d", i+1), Port: uint32(51820 + i)}},
			fmt.Sprintf("region-%d", i%2),
		)
		if err != nil {
			t.Fatalf("seed=%d EnrollNode(%d) error: %v", seed, nodeID, err)
		}
		recordTable(-1, mesh.Store().Latest())
		nodes = append(nodes, &meshModelNode{
			node:      n,
			nodeID:    nodeID,
			mgmtIP:    mgmtIP,
			active:    true,
			connected: true,
		})
	}

	for _, mn := range nodes {
		if err := mn.node.StartWatch(ctx); err != nil {
			t.Fatalf("seed=%d node %d StartWatch() error: %v", seed, mn.nodeID, err)
		}
	}
	for _, mn := range nodes {
		if err := mn.node.WaitForEpoch(ctx, currentEpoch); err != nil {
			t.Fatalf("seed=%d node %d WaitForEpoch(%d) error: %v", seed, mn.nodeID, currentEpoch, err)
		}
	}

	syncConnectedNodes := func(step int) {
		t.Helper()
		if mesh.Now().Unix() > latestExpiresAt {
			return
		}
		for _, mn := range nodes {
			if mn.connected {
				if err := mn.node.WaitForEpoch(ctx, currentEpoch); err != nil {
					t.Fatalf("seed=%d step=%d node %d WaitForEpoch(%d) error: %v",
						seed, step, mn.nodeID, currentEpoch, err)
				}
			}
		}
	}

	usedClientIPs := make(map[uint32]struct{})
	var revokedKeys []revokedKeyRecord
	nextClientHost := uint32(1)

	freshClientIP := func() uint32 {
		for {
			h := nextClientHost
			nextClientHost++
			second := byte(128 + ((h >> 16) % 64))
			ip := keytable.IPv4(10, second, byte((h>>8)&0xff), byte(h&0xff))
			if _, used := usedClientIPs[ip]; !used {
				return ip
			}
		}
	}

	pickOwnedIP := func(mn *meshModelNode) uint32 {
		if len(mn.clientIPs) > 0 && rng.IntN(2) == 0 {
			return mn.clientIPs[rng.IntN(len(mn.clientIPs))]
		}
		return mn.mgmtIP
	}

	activeNodesList := func() []*meshModelNode {
		var out []*meshModelNode
		for _, mn := range nodes {
			if mn.active {
				out = append(out, mn)
			}
		}
		return out
	}

	syncedReadyNodes := func() []*meshModelNode {
		nowUnix := mesh.Now().Unix()
		var out []*meshModelNode
		for _, mn := range nodes {
			if !mn.active || !mn.connected {
				continue
			}
			ep := mn.node.LastEpoch()
			if ep != currentEpoch {
				continue
			}
			if exp, ok := epochExpires[ep]; ok && nowUnix <= exp {
				out = append(out, mn)
			}
		}
		return out
	}

	assertCoordZero := func(step int, ctxLabel string) {
		t.Helper()
		if got := mesh.Transport().Stats().CoordDataPackets; got != 0 {
			t.Fatalf("seed=%d step=%d (%s): CoordDataPackets = %d, want 0 (no_central_data_transit)",
				seed, step, ctxLabel, got)
		}
		if got := mesh.CoordRPCStats().NonControlPlaneRPCs; got != 0 {
			t.Fatalf("seed=%d step=%d (%s): NonControlPlaneRPCs = %d, want 0 (no_central_data_transit)",
				seed, step, ctxLabel, got)
		}
	}

	checkOutsiderPacket := func(step int, dst *meshModelNode, mode mockmesh.TransitMode) {
		t.Helper()
		outsiderKey := freshMeshKey(seed^0xdeadbeef, uint64(step)+nextKeySeq+10_000)
		outsiderIP := keytable.IPv4(10, 253, 250, byte(1+rng.IntN(200)))
		pkt, err := mockmesh.CraftPacket(outsiderKey, dst.node.PubKey(), outsiderIP, dst.mgmtIP, []byte("outsider-spoof"), mode)
		if err != nil {
			t.Fatalf("seed=%d step=%d CraftPacket(outsider) error: %v", seed, step, err)
		}
		if _, err := mesh.Transport().TransmitTo(dst.node, pkt); err == nil {
			t.Fatalf("seed=%d step=%d outsider spoofed packet unexpectedly accepted by node %d (mode=%d)",
				seed, step, dst.nodeID, mode)
		}
		assertCoordZero(step, "outsider")
	}

	checkTamperedRelay := func(step int, src, dst *meshModelNode) {
		t.Helper()
		mesh.Transport().SetRelayTamperHook(func(pkt *mockmesh.DataPacket) {
			if len(pkt.Ciphertext) > 0 {
				idx := rng.IntN(len(pkt.Ciphertext))
				pkt.Ciphertext[idx] ^= byte(1 << uint(rng.IntN(8)))
			}
		})
		defer mesh.Transport().SetRelayTamperHook(nil)

		srcIP := pickOwnedIP(src)
		dstIP := pickOwnedIP(dst)
		if _, err := src.node.SendPacket(srcIP, dstIP, []byte("tampered-relay-frame"), mockmesh.BlindRelay); err == nil {
			t.Fatalf("seed=%d step=%d tampered BlindRelay packet from node %d to node %d unexpectedly accepted",
				seed, step, src.nodeID, dst.nodeID)
		}
		assertCoordZero(step, "tampered_relay")
	}

	checkRevokedFlood := func(step int, rk revokedKeyRecord, dst *meshModelNode, mode mockmesh.TransitMode) {
		t.Helper()
		dstEpoch := dst.node.LastEpoch()
		now := mesh.Now()
		mustRejectSynced := dstEpoch >= rk.revEpoch
		mustRejectPartitioned := now.After(rk.revokedAt.Add(leaseTTL))
		if !mustRejectSynced && !mustRejectPartitioned {
			return
		}
		pkt, err := mockmesh.CraftPacket(rk.pubKey, dst.node.PubKey(), rk.srcIP, dst.mgmtIP, []byte("revoked-flood"), mode)
		if err != nil {
			t.Fatalf("seed=%d step=%d CraftPacket(revoked) error: %v", seed, step, err)
		}
		if _, err := mesh.Transport().TransmitTo(dst.node, pkt); err == nil {
			t.Fatalf("seed=%d step=%d revoked key (revEpoch=%d revAt=%d) packet accepted by node %d (dstEpoch=%d connected=%v now=%d)",
				seed, step, rk.revEpoch, rk.revokedAt.Unix(), dst.nodeID, dstEpoch, dst.connected, now.Unix())
		}
		assertCoordZero(step, "revoked_flood")
	}

	verifyStepInvariants := func(step int) {
		t.Helper()
		assertCoordZero(step, "step_start")

		// 1. Outsider spoofed packets are NEVER accepted.
		mode := mockmesh.DirectP2P
		if rng.IntN(2) == 0 {
			mode = mockmesh.BlindRelay
		}
		checkOutsiderPacket(step, nodes[rng.IntN(len(nodes))], mode)

		// 2. Revocation enforcement (both post-sync and bounded under partition).
		for _, rk := range revokedKeys {
			for _, dst := range nodes {
				rmode := mockmesh.DirectP2P
				if rng.IntN(2) == 0 {
					rmode = mockmesh.BlindRelay
				}
				checkRevokedFlood(step, rk, dst, rmode)
			}
		}

		// 3. Two active, connected, synced nodes with non-expired leases succeed on
		// both DirectP2P and BlindRelay, and reject tampered BlindRelay packets.
		ready := syncedReadyNodes()
		if len(ready) >= 2 {
			i := rng.IntN(len(ready))
			j := (i + 1 + rng.IntN(len(ready)-1)) % len(ready)
			src, dst := ready[i], ready[j]
			srcIP := pickOwnedIP(src)
			dstIP := pickOwnedIP(dst)

			directMsg := fmt.Appendf(nil, "direct-step-%d-%d->%d", step, src.nodeID, dst.nodeID)
			got, err := src.node.SendPacket(srcIP, dstIP, directMsg, mockmesh.DirectP2P)
			if err != nil {
				t.Fatalf("seed=%d step=%d DirectP2P %d->%d (%s->%s) error: %v",
					seed, step, src.nodeID, dst.nodeID, keytable.FormatIPv4(srcIP), keytable.FormatIPv4(dstIP), err)
			}
			if !bytes.Equal(got, directMsg) {
				t.Fatalf("seed=%d step=%d DirectP2P payload = %q, want %q", seed, step, got, directMsg)
			}
			assertCoordZero(step, "direct_p2p")

			relayMsg := fmt.Appendf(nil, "relay-step-%d-%d->%d", step, src.nodeID, dst.nodeID)
			got, err = src.node.SendPacket(srcIP, dstIP, relayMsg, mockmesh.BlindRelay)
			if err != nil {
				t.Fatalf("seed=%d step=%d BlindRelay %d->%d (%s->%s) error: %v",
					seed, step, src.nodeID, dst.nodeID, keytable.FormatIPv4(srcIP), keytable.FormatIPv4(dstIP), err)
			}
			if !bytes.Equal(got, relayMsg) {
				t.Fatalf("seed=%d step=%d BlindRelay payload = %q, want %q", seed, step, got, relayMsg)
			}
			assertCoordZero(step, "blind_relay")

			checkTamperedRelay(step, src, dst)
		}
	}

	const numSteps = 150
	for step := range numSteps {
		op := rng.IntN(12)
		switch op {
		case 0: // AllocateClientIP
			active := activeNodesList()
			target := active[rng.IntN(len(active))]
			cip := freshClientIP()
			skt, err := mesh.Store().AllocateClientIP(target.nodeID, cip)
			if err != nil {
				t.Fatalf("seed=%d step=%d AllocateClientIP(%d) error: %v", seed, step, target.nodeID, err)
			}
			usedClientIPs[cip] = struct{}{}
			target.clientIPs = append(target.clientIPs, cip)
			recordTable(step, skt)
			syncConnectedNodes(step)

		case 1: // ReleaseClientIP
			var candidates []*meshModelNode
			for _, mn := range nodes {
				if mn.active && len(mn.clientIPs) > 0 {
					candidates = append(candidates, mn)
				}
			}
			if len(candidates) == 0 {
				break
			}
			target := candidates[rng.IntN(len(candidates))]
			idx := rng.IntN(len(target.clientIPs))
			cip := target.clientIPs[idx]
			skt, err := mesh.Store().ReleaseClientIP(target.nodeID, cip)
			if err != nil {
				t.Fatalf("seed=%d step=%d ReleaseClientIP(%d) error: %v", seed, step, target.nodeID, err)
			}
			target.clientIPs = slices.Delete(target.clientIPs, idx, idx+1)
			delete(usedClientIPs, cip)
			recordTable(step, skt)
			syncConnectedNodes(step)

		case 2: // UpdateUnderlay
			active := activeNodesList()
			target := active[rng.IntN(len(active))]
			if err := target.node.UpdateUnderlay(ctx, []*rcnpb.UnderlayEndpoint{
				{Host: fmt.Sprintf("203.0.113.%d", 1+rng.IntN(254)), Port: uint32(40000 + rng.IntN(20000))},
			}); err != nil {
				t.Fatalf("seed=%d step=%d node %d UpdateUnderlay() error: %v", seed, step, target.nodeID, err)
			}
			recordTable(step, mesh.Store().Latest())
			syncConnectedNodes(step)

		case 3: // RotateKey on an active connected node
			var connectedActive []*meshModelNode
			for _, mn := range nodes {
				if mn.active && mn.connected {
					connectedActive = append(connectedActive, mn)
				}
			}
			if len(connectedActive) == 0 {
				break
			}
			target := connectedActive[rng.IntN(len(connectedActive))]
			oldKey := target.node.PubKey()
			newKey := freshMeshKey(seed, nextKeySeq)
			nextKeySeq++
			revTime := mesh.Now()
			rateLimited := target.hasRotated && revTime.Sub(target.lastRotatedAt) < server.DefaultRotateKeyMinInterval
			skt, err := target.node.RotateKey(ctx, newKey)
			if rateLimited {
				if status.Code(err) != codes.ResourceExhausted {
					t.Fatalf("seed=%d step=%d node %d rate-limited RotateKey() code = %v (err=%v), want ResourceExhausted",
						seed, step, target.nodeID, status.Code(err), err)
				}
				break
			}
			if err != nil {
				t.Fatalf("seed=%d step=%d node %d RotateKey() error: %v", seed, step, target.nodeID, err)
			}
			target.hasRotated = true
			target.lastRotatedAt = revTime
			revEp := recordTable(step, skt)
			revokedKeys = append(revokedKeys, revokedKeyRecord{
				pubKey:    oldKey,
				srcIP:     target.mgmtIP,
				revEpoch:  revEp,
				revokedAt: revTime,
			})
			syncConnectedNodes(step)

		case 4: // RevokeNode (keep >= 2 active nodes so P2P connectivity stays testable)
			active := activeNodesList()
			if len(active) <= 2 {
				break
			}
			target := active[rng.IntN(len(active))]
			oldKey := target.node.PubKey()
			revTime := mesh.Now()
			skt, err := mesh.Store().RevokeNode(target.nodeID)
			if err != nil {
				t.Fatalf("seed=%d step=%d RevokeNode(%d) error: %v", seed, step, target.nodeID, err)
			}
			revEp := recordTable(step, skt)
			revokedKeys = append(revokedKeys, revokedKeyRecord{
				pubKey:    oldKey,
				srcIP:     target.mgmtIP,
				revEpoch:  revEp,
				revokedAt: revTime,
			})
			for _, cip := range target.clientIPs {
				delete(usedClientIPs, cip)
			}
			target.clientIPs = nil
			target.active = false
			syncConnectedNodes(step)

		case 5: // RefreshLease
			skt, err := mesh.Store().RefreshLease()
			if err != nil {
				t.Fatalf("seed=%d step=%d RefreshLease() error: %v", seed, step, err)
			}
			recordTable(step, skt)
			syncConnectedNodes(step)

		case 6: // AdvanceClock (including jumps past leaseTTL to trigger partitioned fail-closed expiry)
			var delta time.Duration
			if rng.IntN(3) == 0 {
				delta = leaseTTL + time.Duration(1+rng.IntN(90))*time.Second
			} else {
				delta = time.Duration(1+rng.IntN(8)) * time.Minute
			}
			mesh.AdvanceClock(delta)

		case 7: // Disconnect / Reconnect (network partition creation & healing)
			target := nodes[rng.IntN(len(nodes))]
			if target.connected {
				target.node.Disconnect()
				target.connected = false
			} else {
				if err := target.node.Reconnect(ctx); err != nil {
					t.Fatalf("seed=%d step=%d node %d Reconnect() error: %v", seed, step, target.nodeID, err)
				}
				target.connected = true
				if mesh.Now().Unix() <= latestExpiresAt {
					if err := target.node.WaitForEpoch(ctx, currentEpoch); err != nil {
						t.Fatalf("seed=%d step=%d node %d WaitForEpoch(%d) after Reconnect error: %v",
							seed, step, target.nodeID, currentEpoch, err)
					}
				}
			}

		case 8: // Random SendPacket across DirectP2P or BlindRelay (may succeed or fail if partitioned/revoked/expired)
			src := nodes[rng.IntN(len(nodes))]
			dst := nodes[rng.IntN(len(nodes))]
			if src == dst {
				dst = nodes[(rng.IntN(len(nodes)-1)+1)%len(nodes)]
				if src == dst {
					break
				}
			}
			mode := mockmesh.DirectP2P
			if rng.IntN(2) == 0 {
				mode = mockmesh.BlindRelay
			}
			srcIP := pickOwnedIP(src)
			dstIP := pickOwnedIP(dst)
			payload := fmt.Appendf(nil, "rand-pkt-%d", step)
			got, sendErr := src.node.SendPacket(srcIP, dstIP, payload, mode)
			nowUnix := mesh.Now().Unix()
			bothReady := src.active && dst.active &&
				src.connected && dst.connected &&
				src.node.LastEpoch() == currentEpoch &&
				dst.node.LastEpoch() == currentEpoch &&
				nowUnix <= epochExpires[src.node.LastEpoch()] &&
				nowUnix <= epochExpires[dst.node.LastEpoch()]
			if bothReady {
				if sendErr != nil {
					t.Fatalf("seed=%d step=%d ready SendPacket(%d->%d, mode=%d) error: %v",
						seed, step, src.nodeID, dst.nodeID, mode, sendErr)
				}
				if !bytes.Equal(got, payload) {
					t.Fatalf("seed=%d step=%d SendPacket payload = %q, want %q", seed, step, got, payload)
				}
			}
			assertCoordZero(step, "random_send")

		case 9: // Random BlindRelay ciphertext tampering
			src := nodes[rng.IntN(len(nodes))]
			dst := nodes[rng.IntN(len(nodes))]
			checkTamperedRelay(step, src, dst)

		case 10: // Random outsider spoofed packet
			dst := nodes[rng.IntN(len(nodes))]
			mode := mockmesh.DirectP2P
			if rng.IntN(2) == 0 {
				mode = mockmesh.BlindRelay
			}
			checkOutsiderPacket(step, dst, mode)

		case 11: // Random revoked-key flood packet
			if len(revokedKeys) == 0 {
				break
			}
			rk := revokedKeys[rng.IntN(len(revokedKeys))]
			dst := nodes[rng.IntN(len(nodes))]
			mode := mockmesh.DirectP2P
			if rng.IntN(2) == 0 {
				mode = mockmesh.BlindRelay
			}
			checkRevokedFlood(step, rk, dst, mode)
		}

		verifyStepInvariants(step)
	}

	if got := mesh.CoordRPCStats().ControlPlaneRPCs; got == 0 {
		t.Fatalf("seed=%d CoordRPCStats.ControlPlaneRPCs = 0, want > 0", seed)
	}
}
