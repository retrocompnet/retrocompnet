package mockmesh_test

import (
	"bytes"
	"context"
	"crypto/aes"
	"crypto/cipher"
	"crypto/rand"
	"encoding/base64"
	"encoding/binary"
	"errors"
	"fmt"
	"io"
	"net"
	"net/http"
	"net/http/httptest"
	"net/netip"
	"os"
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
	"google.golang.org/grpc/metadata"
	"google.golang.org/grpc/status"
	"google.golang.org/grpc/test/bufconn"

	"retrocomp.network/coord/dnsync"
	"retrocomp.network/coord/reaper"
	"retrocomp.network/coord/server"
	"retrocomp.network/coord/store"
	"retrocomp.network/coord/stun"
	"retrocomp.network/endpoint/controllers"
	"retrocomp.network/endpoint/db"
	"retrocomp.network/endpoint/pqdaemon"
	"retrocomp.network/endpoint/probe"
	"retrocomp.network/endpoint/syncer"
	"retrocomp.network/endpoint/traversal"
	"retrocomp.network/endpoint/wireguard"
	rcnpb "retrocomp.network/librcn-api"
	"retrocomp.network/pkg/crdt"
	rcndns "retrocomp.network/pkg/dns"
	"retrocomp.network/pkg/keytable"
	"retrocomp.network/pkg/merkle"
	"retrocomp.network/pkg/pqpsk"
	"retrocomp.network/relay"
	"retrocomp.network/testing/mockmesh"
)

func testWGKey(seed byte) [keytable.WGKeySize]byte {
	var k [keytable.WGKeySize]byte
	for i := range k {
		k[i] = seed + byte(i*3+1)
	}
	k[keytable.WGKeySize-1] &= 0x7f
	return k
}

func startTestMesh(t *testing.T, leaseTTL time.Duration) *mockmesh.MockMesh {
	t.Helper()
	mesh, err := mockmesh.NewMockMesh(leaseTTL)
	if err != nil {
		t.Fatalf("NewMockMesh() error: %v", err)
	}
	t.Cleanup(func() {
		if err := mesh.Close(); err != nil {
			t.Errorf("mesh.Close() error: %v", err)
		}
	})
	return mesh
}

func TestTwoNodeDirectP2PCommunication(t *testing.T) {
	t.Parallel()

	ctx, cancel := context.WithTimeout(t.Context(), 10*time.Second)
	defer cancel()

	mesh := startTestMesh(t, time.Hour)

	mgmtA := keytable.IPv4(10, 253, 0, 1)
	mgmtB := keytable.IPv4(10, 253, 0, 2)
	nodeA, err := mesh.EnrollNode(1, testWGKey(1), mgmtA, []*rcnpb.UnderlayEndpoint{{Host: "198.51.100.1", Port: 51820}}, "us-east")
	if err != nil {
		t.Fatalf("EnrollNode(A) error: %v", err)
	}
	nodeB, err := mesh.EnrollNode(2, testWGKey(2), mgmtB, []*rcnpb.UnderlayEndpoint{{Host: "198.51.100.2", Port: 51820}}, "us-west")
	if err != nil {
		t.Fatalf("EnrollNode(B) error: %v", err)
	}

	if err := nodeA.StartWatch(ctx); err != nil {
		t.Fatalf("nodeA.StartWatch() error: %v", err)
	}
	if err := nodeB.StartWatch(ctx); err != nil {
		t.Fatalf("nodeB.StartWatch() error: %v", err)
	}
	if err := nodeA.WaitForEpoch(ctx, 2); err != nil {
		t.Fatalf("nodeA.WaitForEpoch(2) error: %v", err)
	}
	if err := nodeB.WaitForEpoch(ctx, 2); err != nil {
		t.Fatalf("nodeB.WaitForEpoch(2) error: %v", err)
	}

	// Bidirectional DirectP2P packets across management IPs.
	msgAB := []byte("ping-mgmt-a-to-b")
	got, err := nodeA.SendPacket(mgmtA, mgmtB, msgAB, mockmesh.DirectP2P)
	if err != nil {
		t.Fatalf("SendPacket(mgmt A->B) error: %v", err)
	}
	if !bytes.Equal(got, msgAB) {
		t.Fatalf("SendPacket(mgmt A->B) delivered %q, want %q", got, msgAB)
	}

	msgBA := []byte("pong-mgmt-b-to-a")
	got, err = nodeB.SendPacket(mgmtB, mgmtA, msgBA, mockmesh.DirectP2P)
	if err != nil {
		t.Fatalf("SendPacket(mgmt B->A) error: %v", err)
	}
	if !bytes.Equal(got, msgBA) {
		t.Fatalf("SendPacket(mgmt B->A) delivered %q, want %q", got, msgBA)
	}

	// Allocate client IPs on both nodes and verify live push + DirectP2P delivery.
	clientA := keytable.IPv4(10, 128, 1, 10)
	clientB := keytable.IPv4(10, 128, 2, 20)
	if _, err := mesh.Store().AllocateClientIP(1, clientA); err != nil {
		t.Fatalf("AllocateClientIP(A) error: %v", err)
	}
	if _, err := mesh.Store().AllocateClientIP(2, clientB); err != nil {
		t.Fatalf("AllocateClientIP(B) error: %v", err)
	}
	if err := nodeA.WaitForEpoch(ctx, 4); err != nil {
		t.Fatalf("nodeA.WaitForEpoch(4) error: %v", err)
	}
	if err := nodeB.WaitForEpoch(ctx, 4); err != nil {
		t.Fatalf("nodeB.WaitForEpoch(4) error: %v", err)
	}

	retroMsg := []byte("bbs-frame-apple2-to-amiga")
	got, err = nodeA.SendPacket(clientA, clientB, retroMsg, mockmesh.DirectP2P)
	if err != nil {
		t.Fatalf("SendPacket(client A->B) error: %v", err)
	}
	if !bytes.Equal(got, retroMsg) {
		t.Fatalf("SendPacket(client A->B) delivered %q, want %q", got, retroMsg)
	}

	retroReply := []byte("bbs-reply-amiga-to-apple2")
	got, err = nodeB.SendPacket(clientB, clientA, retroReply, mockmesh.DirectP2P)
	if err != nil {
		t.Fatalf("SendPacket(client B->A) error: %v", err)
	}
	if !bytes.Equal(got, retroReply) {
		t.Fatalf("SendPacket(client B->A) delivered %q, want %q", got, retroReply)
	}

	// Release clientA and verify immediate rejection on both sender and receiver.
	if _, err := mesh.Store().ReleaseClientIP(1, clientA); err != nil {
		t.Fatalf("ReleaseClientIP(A) error: %v", err)
	}
	if err := nodeA.WaitForEpoch(ctx, 5); err != nil {
		t.Fatalf("nodeA.WaitForEpoch(5) error: %v", err)
	}
	if err := nodeB.WaitForEpoch(ctx, 5); err != nil {
		t.Fatalf("nodeB.WaitForEpoch(5) error: %v", err)
	}

	if _, err := nodeA.SendPacket(clientA, clientB, []byte("stale-src"), mockmesh.DirectP2P); !errors.Is(err, mockmesh.ErrSourceNotAllowed) {
		t.Errorf("SendPacket(released srcIP) error = %v, want %v", err, mockmesh.ErrSourceNotAllowed)
	}
	if _, err := nodeB.SendPacket(clientB, clientA, []byte("stale-dst"), mockmesh.DirectP2P); !errors.Is(err, mockmesh.ErrUnknownPeer) {
		t.Errorf("SendPacket(released dstIP) error = %v, want %v", err, mockmesh.ErrUnknownPeer)
	}
	spoofed, err := mockmesh.CraftPacket(nodeA.PubKey(), nodeB.PubKey(), clientA, clientB, []byte("forged-src"), mockmesh.DirectP2P)
	if err != nil {
		t.Fatalf("CraftPacket() error: %v", err)
	}
	if _, err := mesh.Transport().TransmitTo(nodeB, spoofed); !errors.Is(err, mockmesh.ErrSourceNotAllowed) {
		t.Errorf("ReceivePacket(released srcIP) error = %v, want %v", err, mockmesh.ErrSourceNotAllowed)
	}

	// Verify zero data packets touched coord and all went direct P2P.
	stats := mesh.Transport().Stats()
	if stats.CoordDataPackets != 0 {
		t.Errorf("TransportStats.CoordDataPackets = %d, want 0", stats.CoordDataPackets)
	}
	if stats.DirectPackets != 5 {
		t.Errorf("TransportStats.DirectPackets = %d, want 5", stats.DirectPackets)
	}
	if stats.RelayPackets != 0 {
		t.Errorf("TransportStats.RelayPackets = %d, want 0", stats.RelayPackets)
	}
	rpcStats := mesh.CoordRPCStats()
	if rpcStats.ControlPlaneRPCs == 0 {
		t.Error("CoordRPCStats.ControlPlaneRPCs = 0, want > 0")
	}
	if rpcStats.NonControlPlaneRPCs != 0 {
		t.Errorf("CoordRPCStats.NonControlPlaneRPCs = %d, want 0", rpcStats.NonControlPlaneRPCs)
	}
}

func TestTwoNodeKeyRotationAndUnderlayUpdate(t *testing.T) {
	t.Parallel()

	ctx, cancel := context.WithTimeout(t.Context(), 10*time.Second)
	defer cancel()

	mesh := startTestMesh(t, time.Hour)

	mgmtA := keytable.IPv4(10, 253, 1, 1)
	mgmtB := keytable.IPv4(10, 253, 1, 2)
	oldKeyA := testWGKey(10)
	newKeyA := testWGKey(11)

	nodeA, err := mesh.EnrollNode(1, oldKeyA, mgmtA, []*rcnpb.UnderlayEndpoint{{Host: "198.51.100.10", Port: 51820}}, "us-east")
	if err != nil {
		t.Fatalf("EnrollNode(A) error: %v", err)
	}
	nodeB, err := mesh.EnrollNode(2, testWGKey(20), mgmtB, []*rcnpb.UnderlayEndpoint{{Host: "198.51.100.20", Port: 51820}}, "us-east")
	if err != nil {
		t.Fatalf("EnrollNode(B) error: %v", err)
	}

	if err := nodeA.StartWatch(ctx); err != nil {
		t.Fatalf("nodeA.StartWatch() error: %v", err)
	}
	if err := nodeB.StartWatch(ctx); err != nil {
		t.Fatalf("nodeB.StartWatch() error: %v", err)
	}
	if err := nodeA.WaitForEpoch(ctx, 2); err != nil {
		t.Fatalf("nodeA.WaitForEpoch(2) error: %v", err)
	}
	if err := nodeB.WaitForEpoch(ctx, 2); err != nil {
		t.Fatalf("nodeB.WaitForEpoch(2) error: %v", err)
	}

	// UpdateUnderlay over real gRPC -> epoch 3.
	if err := nodeA.UpdateUnderlay(ctx, []*rcnpb.UnderlayEndpoint{{Host: "203.0.113.42", Port: 51821}}); err != nil {
		t.Fatalf("nodeA.UpdateUnderlay() error: %v", err)
	}
	if err := nodeB.WaitForEpoch(ctx, 3); err != nil {
		t.Fatalf("nodeB.WaitForEpoch(3) error: %v", err)
	}
	peerA, ok := nodeB.Index().ByNode(1)
	if !ok || len(peerA.UnderlayEndpoints) != 1 || peerA.UnderlayEndpoints[0].Host != "203.0.113.42" || peerA.UnderlayEndpoints[0].Port != 51821 {
		t.Fatalf("nodeB saw unexpected underlay for nodeA: %+v", peerA)
	}

	// RotateKey over real gRPC -> epoch 4.
	if _, err := nodeA.RotateKey(ctx, newKeyA); err != nil {
		t.Fatalf("nodeA.RotateKey() error: %v", err)
	}
	if err := nodeB.WaitForEpoch(ctx, 4); err != nil {
		t.Fatalf("nodeB.WaitForEpoch(4) error: %v", err)
	}

	// Old key must be rejected by nodeB.
	oldPkt, err := mockmesh.CraftPacket(oldKeyA, nodeB.PubKey(), mgmtA, mgmtB, []byte("from-old-key"), mockmesh.DirectP2P)
	if err != nil {
		t.Fatalf("CraftPacket(oldKeyA) error: %v", err)
	}
	if _, err := mesh.Transport().TransmitTo(nodeB, oldPkt); !errors.Is(err, mockmesh.ErrUnknownPeer) {
		t.Errorf("TransmitTo(nodeB, oldKeyA) error = %v, want %v", err, mockmesh.ErrUnknownPeer)
	}

	// New key must deliver cleanly in both directions.
	wantAB := []byte("hello-with-rotated-key")
	got, err := nodeA.SendPacket(mgmtA, mgmtB, wantAB, mockmesh.DirectP2P)
	if err != nil {
		t.Fatalf("SendPacket(new key A->B) error: %v", err)
	}
	if !bytes.Equal(got, wantAB) {
		t.Fatalf("SendPacket(new key A->B) = %q, want %q", got, wantAB)
	}

	wantBA := []byte("ack-rotated-key")
	got, err = nodeB.SendPacket(mgmtB, mgmtA, wantBA, mockmesh.DirectP2P)
	if err != nil {
		t.Fatalf("SendPacket(new key B->A) error: %v", err)
	}
	if !bytes.Equal(got, wantBA) {
		t.Fatalf("SendPacket(new key B->A) = %q, want %q", got, wantBA)
	}
}

func TestTwoNodeRevocationAndPartitionedLeaseExpiry(t *testing.T) {
	t.Parallel()

	t.Run("immediate_post_sync_revocation", func(t *testing.T) {
		t.Parallel()

		ctx, cancel := context.WithTimeout(t.Context(), 10*time.Second)
		defer cancel()

		mesh := startTestMesh(t, time.Hour)
		mgmtA := keytable.IPv4(10, 253, 2, 1)
		mgmtB := keytable.IPv4(10, 253, 2, 2)
		keyA := testWGKey(30)

		nodeA, err := mesh.EnrollNode(1, keyA, mgmtA, nil, "us-east")
		if err != nil {
			t.Fatalf("EnrollNode(A) error: %v", err)
		}
		nodeB, err := mesh.EnrollNode(2, testWGKey(31), mgmtB, nil, "us-east")
		if err != nil {
			t.Fatalf("EnrollNode(B) error: %v", err)
		}
		if err := nodeA.StartWatch(ctx); err != nil {
			t.Fatalf("nodeA.StartWatch() error: %v", err)
		}
		if err := nodeB.StartWatch(ctx); err != nil {
			t.Fatalf("nodeB.StartWatch() error: %v", err)
		}
		if err := nodeA.WaitForEpoch(ctx, 2); err != nil {
			t.Fatalf("nodeA.WaitForEpoch(2) error: %v", err)
		}
		if err := nodeB.WaitForEpoch(ctx, 2); err != nil {
			t.Fatalf("nodeB.WaitForEpoch(2) error: %v", err)
		}

		// Revoke node A -> epoch 3; node B syncs immediately.
		if _, err := mesh.Store().RevokeNode(1); err != nil {
			t.Fatalf("RevokeNode(1) error: %v", err)
		}
		if err := nodeB.WaitForEpoch(ctx, 3); err != nil {
			t.Fatalf("nodeB.WaitForEpoch(3) error: %v", err)
		}

		// Compromised revoked node A attempting to send directly to node B is rejected.
		pkt, err := mockmesh.CraftPacket(keyA, nodeB.PubKey(), mgmtA, mgmtB, []byte("revoked-flood"), mockmesh.DirectP2P)
		if err != nil {
			t.Fatalf("CraftPacket() error: %v", err)
		}
		if _, err := mesh.Transport().TransmitTo(nodeB, pkt); !errors.Is(err, mockmesh.ErrUnknownPeer) {
			t.Errorf("nodeB.ReceivePacket(revoked nodeA) error = %v, want %v", err, mockmesh.ErrUnknownPeer)
		}
	})

	t.Run("bounded_revocation_under_partition", func(t *testing.T) {
		t.Parallel()

		ctx, cancel := context.WithTimeout(t.Context(), 10*time.Second)
		defer cancel()

		const leaseTTL = 30 * time.Minute
		mesh := startTestMesh(t, leaseTTL)
		mgmtA := keytable.IPv4(10, 253, 3, 1)
		mgmtB := keytable.IPv4(10, 253, 3, 2)
		keyA := testWGKey(40)

		nodeA, err := mesh.EnrollNode(1, keyA, mgmtA, nil, "us-east")
		if err != nil {
			t.Fatalf("EnrollNode(A) error: %v", err)
		}
		nodeB, err := mesh.EnrollNode(2, testWGKey(41), mgmtB, nil, "us-east")
		if err != nil {
			t.Fatalf("EnrollNode(B) error: %v", err)
		}
		if err := nodeA.StartWatch(ctx); err != nil {
			t.Fatalf("nodeA.StartWatch() error: %v", err)
		}
		if err := nodeB.StartWatch(ctx); err != nil {
			t.Fatalf("nodeB.StartWatch() error: %v", err)
		}
		if err := nodeA.WaitForEpoch(ctx, 2); err != nil {
			t.Fatalf("nodeA.WaitForEpoch(2) error: %v", err)
		}
		if err := nodeB.WaitForEpoch(ctx, 2); err != nil {
			t.Fatalf("nodeB.WaitForEpoch(2) error: %v", err)
		}

		// Partition node B from coord before revoking node A.
		nodeB.Disconnect()

		if _, err := mesh.Store().RevokeNode(1); err != nil {
			t.Fatalf("RevokeNode(1) error: %v", err)
		}
		if got := nodeB.LastEpoch(); got != 2 {
			t.Fatalf("partitioned nodeB epoch = %d, want 2", got)
		}

		// Advance clock past LEASE_TTL: node B must fail closed even though it never synced epoch 3.
		mesh.AdvanceClock(leaseTTL + time.Second)
		pkt, err := mockmesh.CraftPacket(keyA, nodeB.PubKey(), mgmtA, mgmtB, []byte("post-ttl-revoked"), mockmesh.DirectP2P)
		if err != nil {
			t.Fatalf("CraftPacket() error: %v", err)
		}
		if _, err := mesh.Transport().TransmitTo(nodeB, pkt); !errors.Is(err, mockmesh.ErrLeaseExpired) {
			t.Errorf("partitioned nodeB after LEASE_TTL error = %v, want %v", err, mockmesh.ErrLeaseExpired)
		}

		// Reconnect node B and publish a refreshed lease -> node B converges to epoch 4.
		if err := nodeB.Reconnect(ctx); err != nil {
			t.Fatalf("nodeB.Reconnect() error: %v", err)
		}
		if _, err := mesh.Store().RefreshLease(); err != nil {
			t.Fatalf("RefreshLease() error: %v", err)
		}
		if err := nodeB.WaitForEpoch(ctx, 4); err != nil {
			t.Fatalf("nodeB.WaitForEpoch(4) error: %v", err)
		}
		if _, ok := nodeB.Index().ByKey(keyA); ok {
			t.Fatal("reconnected nodeB still has revoked keyA in verified index")
		}
		if _, err := mesh.Transport().TransmitTo(nodeB, pkt); !errors.Is(err, mockmesh.ErrUnknownPeer) {
			t.Errorf("converged nodeB.ReceivePacket(revoked nodeA) error = %v, want %v", err, mockmesh.ErrUnknownPeer)
		}
	})
}

func TestTwoNodeBlindRelayFallback(t *testing.T) {
	t.Parallel()

	ctx, cancel := context.WithTimeout(t.Context(), 10*time.Second)
	defer cancel()

	mesh := startTestMesh(t, time.Hour)
	mgmtA := keytable.IPv4(10, 253, 4, 1)
	mgmtB := keytable.IPv4(10, 253, 4, 2)
	keyA := testWGKey(50)

	nodeA, err := mesh.EnrollNode(1, keyA, mgmtA, nil, "eu-central")
	if err != nil {
		t.Fatalf("EnrollNode(A) error: %v", err)
	}
	nodeB, err := mesh.EnrollNode(2, testWGKey(51), mgmtB, nil, "eu-central")
	if err != nil {
		t.Fatalf("EnrollNode(B) error: %v", err)
	}
	if err := nodeA.StartWatch(ctx); err != nil {
		t.Fatalf("nodeA.StartWatch() error: %v", err)
	}
	if err := nodeB.StartWatch(ctx); err != nil {
		t.Fatalf("nodeB.StartWatch() error: %v", err)
	}
	if err := nodeA.WaitForEpoch(ctx, 2); err != nil {
		t.Fatalf("nodeA.WaitForEpoch(2) error: %v", err)
	}
	if err := nodeB.WaitForEpoch(ctx, 2); err != nil {
		t.Fatalf("nodeB.WaitForEpoch(2) error: %v", err)
	}

	// Normal BlindRelay delivery succeeds in both directions.
	msg := []byte("blind-relay-encrypted-frame")
	got, err := nodeA.SendPacket(mgmtA, mgmtB, msg, mockmesh.BlindRelay)
	if err != nil {
		t.Fatalf("SendPacket(BlindRelay A->B) error: %v", err)
	}
	if !bytes.Equal(got, msg) {
		t.Fatalf("SendPacket(BlindRelay A->B) = %q, want %q", got, msg)
	}

	reply := []byte("blind-relay-reply")
	got, err = nodeB.SendPacket(mgmtB, mgmtA, reply, mockmesh.BlindRelay)
	if err != nil {
		t.Fatalf("SendPacket(BlindRelay B->A) error: %v", err)
	}
	if !bytes.Equal(got, reply) {
		t.Fatalf("SendPacket(BlindRelay B->A) = %q, want %q", got, reply)
	}

	// Untrusted relay ciphertext tampering must be rejected by AEAD.
	mesh.Transport().SetRelayTamperHook(func(pkt *mockmesh.DataPacket) {
		if len(pkt.Ciphertext) > 0 {
			pkt.Ciphertext[0] ^= 0xff
		}
	})
	if _, err := nodeA.SendPacket(mgmtA, mgmtB, []byte("tamper-target"), mockmesh.BlindRelay); !errors.Is(err, mockmesh.ErrAEADOpenFailed) {
		t.Errorf("SendPacket(tampered BlindRelay) error = %v, want %v", err, mockmesh.ErrAEADOpenFailed)
	}
	mesh.Transport().SetRelayTamperHook(nil)

	// Revoking node A blocks relayed delivery too.
	if _, err := mesh.Store().RevokeNode(1); err != nil {
		t.Fatalf("RevokeNode(1) error: %v", err)
	}
	if err := nodeB.WaitForEpoch(ctx, 3); err != nil {
		t.Fatalf("nodeB.WaitForEpoch(3) error: %v", err)
	}

	revokedRelayPkt, err := mockmesh.CraftPacket(keyA, nodeB.PubKey(), mgmtA, mgmtB, []byte("revoked-via-relay"), mockmesh.BlindRelay)
	if err != nil {
		t.Fatalf("CraftPacket() error: %v", err)
	}
	if _, err := mesh.Transport().TransmitTo(nodeB, revokedRelayPkt); !errors.Is(err, mockmesh.ErrUnknownPeer) {
		t.Errorf("TransmitTo(BlindRelay, revoked nodeA) error = %v, want %v", err, mockmesh.ErrUnknownPeer)
	}

	stats := mesh.Transport().Stats()
	if stats.CoordDataPackets != 0 {
		t.Errorf("TransportStats.CoordDataPackets = %d, want 0", stats.CoordDataPackets)
	}
	if stats.RelayPackets != 4 {
		t.Errorf("TransportStats.RelayPackets = %d, want 4", stats.RelayPackets)
	}
	if stats.DirectPackets != 0 {
		t.Errorf("TransportStats.DirectPackets = %d, want 0", stats.DirectPackets)
	}
	rpcStats := mesh.CoordRPCStats()
	if rpcStats.ControlPlaneRPCs == 0 {
		t.Error("CoordRPCStats.ControlPlaneRPCs = 0, want > 0")
	}
	if rpcStats.NonControlPlaneRPCs != 0 {
		t.Errorf("CoordRPCStats.NonControlPlaneRPCs = %d, want 0", rpcStats.NonControlPlaneRPCs)
	}
}

func TestCoordDataTransitRejectedAndCounted(t *testing.T) {
	t.Parallel()

	ctx, cancel := context.WithTimeout(t.Context(), 10*time.Second)
	defer cancel()

	mesh := startTestMesh(t, time.Hour)
	mgmtA := keytable.IPv4(10, 253, 9, 1)
	mgmtB := keytable.IPv4(10, 253, 9, 2)

	nodeA, err := mesh.EnrollNode(1, testWGKey(70), mgmtA, nil, "us-east")
	if err != nil {
		t.Fatalf("EnrollNode(A) error: %v", err)
	}
	nodeB, err := mesh.EnrollNode(2, testWGKey(71), mgmtB, nil, "us-east")
	if err != nil {
		t.Fatalf("EnrollNode(B) error: %v", err)
	}
	if err := nodeA.StartWatch(ctx); err != nil {
		t.Fatalf("nodeA.StartWatch() error: %v", err)
	}
	if err := nodeB.StartWatch(ctx); err != nil {
		t.Fatalf("nodeB.StartWatch() error: %v", err)
	}
	if err := nodeA.WaitForEpoch(ctx, 2); err != nil {
		t.Fatalf("nodeA.WaitForEpoch(2) error: %v", err)
	}
	if err := nodeB.WaitForEpoch(ctx, 2); err != nil {
		t.Fatalf("nodeB.WaitForEpoch(2) error: %v", err)
	}

	if got := mesh.Transport().Stats().CoordDataPackets; got != 0 {
		t.Fatalf("initial CoordDataPackets = %d, want 0", got)
	}
	initRPC := mesh.CoordRPCStats()
	if initRPC.ControlPlaneRPCs < 2 {
		t.Fatalf("initial ControlPlaneRPCs = %d, want >= 2", initRPC.ControlPlaneRPCs)
	}
	if initRPC.NonControlPlaneRPCs != 0 {
		t.Fatalf("initial NonControlPlaneRPCs = %d, want 0", initRPC.NonControlPlaneRPCs)
	}

	// 1. Attempting CentralCoord transit via SendPacket must fail and increment CoordDataPackets.
	if _, err := nodeA.SendPacket(mgmtA, mgmtB, []byte("forbidden-coord-data"), mockmesh.CentralCoord); !errors.Is(err, mockmesh.ErrCentralTransitForbidden) {
		t.Fatalf("SendPacket(CentralCoord) error = %v, want %v", err, mockmesh.ErrCentralTransitForbidden)
	}
	stats := mesh.Transport().Stats()
	if stats.CoordDataPackets != 1 {
		t.Fatalf("CoordDataPackets after SendPacket(CentralCoord) = %d, want 1", stats.CoordDataPackets)
	}
	if stats.DirectPackets != 0 || stats.RelayPackets != 0 {
		t.Errorf("unexpected DirectPackets=%d RelayPackets=%d after CentralCoord attempt, want 0/0", stats.DirectPackets, stats.RelayPackets)
	}
	if got := len(nodeB.Received()); got != 0 {
		t.Errorf("nodeB.Received() count = %d after forbidden CentralCoord send, want 0", got)
	}

	// 2. Direct TransmitTo with CentralCoord must also fail and increment CoordDataPackets.
	pkt, err := mockmesh.CraftPacket(nodeA.PubKey(), nodeB.PubKey(), mgmtA, mgmtB, []byte("direct-central-attempt"), mockmesh.CentralCoord)
	if err != nil {
		t.Fatalf("CraftPacket() error: %v", err)
	}
	if _, err := mesh.Transport().TransmitTo(nodeB, pkt); !errors.Is(err, mockmesh.ErrCentralTransitForbidden) {
		t.Fatalf("TransmitTo(CentralCoord) error = %v, want %v", err, mockmesh.ErrCentralTransitForbidden)
	}
	if got := mesh.Transport().Stats().CoordDataPackets; got != 2 {
		t.Fatalf("CoordDataPackets after TransmitTo(CentralCoord) = %d, want 2", got)
	}

	// 3. Invoking a non-control-plane RPC on the coordination gRPC server must be
	// rejected by the interceptor and increment both NonControlPlaneRPCs and CoordDataPackets.
	invokeErr := mesh.Conn().Invoke(ctx, "/network.retrocomp.data.DataPlane/ForwardPacket", &rcnpb.Nothing{}, &rcnpb.Nothing{})
	if invokeErr == nil {
		t.Fatal("non-control-plane gRPC Invoke unexpectedly succeeded")
	}
	afterBadRPC := mesh.CoordRPCStats()
	if afterBadRPC.NonControlPlaneRPCs != 1 {
		t.Fatalf("NonControlPlaneRPCs after data-plane RPC = %d, want 1", afterBadRPC.NonControlPlaneRPCs)
	}
	if got := mesh.Transport().Stats().CoordDataPackets; got != 3 {
		t.Fatalf("CoordDataPackets after data-plane RPC = %d, want 3", got)
	}

	// 4. Legitimate control-plane RPCs increment ControlPlaneRPCs without affecting data-plane counters.
	if _, err := mesh.Client().GetKeyTable(ctx, &rcnpb.SyncRequest{}); err != nil {
		t.Fatalf("GetKeyTable() error: %v", err)
	}
	afterGoodRPC := mesh.CoordRPCStats()
	if afterGoodRPC.ControlPlaneRPCs != afterBadRPC.ControlPlaneRPCs+1 {
		t.Errorf("ControlPlaneRPCs = %d, want %d", afterGoodRPC.ControlPlaneRPCs, afterBadRPC.ControlPlaneRPCs+1)
	}
	if afterGoodRPC.NonControlPlaneRPCs != 1 {
		t.Errorf("NonControlPlaneRPCs = %d, want 1", afterGoodRPC.NonControlPlaneRPCs)
	}
	if got := mesh.Transport().Stats().CoordDataPackets; got != 3 {
		t.Errorf("CoordDataPackets = %d, want 3", got)
	}
}

func TestCoordAPIEndpointsFunctional(t *testing.T) {
	t.Parallel()

	ctx, cancel := context.WithTimeout(t.Context(), 10*time.Second)
	defer cancel()

	mesh := startTestMesh(t, time.Hour)
	client := mesh.Client()
	verifier := mesh.Verifier()

	// 1. GetKeyTable before and after enrollment.
	initSKT, err := client.GetKeyTable(ctx, &rcnpb.SyncRequest{LastSeenEpoch: 0})
	if err != nil {
		t.Fatalf("GetKeyTable(initial) error: %v", err)
	}
	if initSKT == nil || len(initSKT.CanonicalPayload) == 0 {
		t.Fatal("GetKeyTable(initial) returned empty signed key table")
	}

	key1 := testWGKey(60)
	key2 := testWGKey(61)
	if _, err := mesh.Store().EnrollNode(1, key1, keytable.IPv4(10, 253, 5, 1), nil, "us-east"); err != nil {
		t.Fatalf("EnrollNode(1) error: %v", err)
	}
	if _, err := mesh.Store().EnrollNode(2, key2, keytable.IPv4(10, 253, 5, 2), nil, "us-west"); err != nil {
		t.Fatalf("EnrollNode(2) error: %v", err)
	}

	skt2, err := client.GetKeyTable(ctx, &rcnpb.SyncRequest{LastSeenEpoch: 0})
	if err != nil {
		t.Fatalf("GetKeyTable(epoch 2) error: %v", err)
	}
	kt2, err := verifier.VerifySignedKeyTable(skt2, mesh.Now(), 0)
	if err != nil {
		t.Fatalf("VerifySignedKeyTable(epoch 2) error: %v", err)
	}
	if kt2.Epoch != 2 || len(kt2.Peers) != 2 {
		t.Fatalf("GetKeyTable(epoch 2) got epoch=%d peers=%d, want epoch=2 peers=2", kt2.Epoch, len(kt2.Peers))
	}

	// 2. WatchKeyTable: concurrent watchers + LastSeenEpoch catchup.
	watchCtx, watchCancel := context.WithCancel(ctx)
	defer watchCancel()

	const numConcurrentWatchers = 3
	streams := make([]rcnpb.Coordination_WatchKeyTableClient, numConcurrentWatchers)
	// Watcher 0 starts at LastSeenEpoch=0 (must catch up immediately to epoch 2).
	// Watchers 1 and 2 start at LastSeenEpoch=2 (must wait for epoch 3).
	lastSeenStarts := []uint64{0, 2, 2}
	for i := range numConcurrentWatchers {
		s, watchErr := client.WatchKeyTable(watchCtx, &rcnpb.SyncRequest{LastSeenEpoch: lastSeenStarts[i]})
		if watchErr != nil {
			t.Fatalf("WatchKeyTable(watcher %d) error: %v", i, watchErr)
		}
		streams[i] = s
	}

	// Watcher 0 must immediately receive epoch 2 catchup.
	catchupSKT, err := streams[0].Recv()
	if err != nil {
		t.Fatalf("watcher 0 catchup Recv() error: %v", err)
	}
	catchupKT, err := verifier.VerifySignedKeyTable(catchupSKT, mesh.Now(), 0)
	if err != nil {
		t.Fatalf("VerifySignedKeyTable(watcher 0 catchup) error: %v", err)
	}
	if catchupKT.Epoch != 2 {
		t.Fatalf("watcher 0 catchup epoch = %d, want 2", catchupKT.Epoch)
	}

	// Publish epoch 3 via UpdateUnderlay and verify all 3 concurrent watchers receive epoch 3.
	var wg sync.WaitGroup
	recvErrs := make([]error, numConcurrentWatchers)
	recvEpochs := make([]uint64, numConcurrentWatchers)
	for i := range numConcurrentWatchers {
		wg.Add(1)
		go func(idx int) {
			defer wg.Done()
			skt, rErr := streams[idx].Recv()
			if rErr != nil {
				recvErrs[idx] = rErr
				return
			}
			kt, vErr := verifier.VerifySignedKeyTable(skt, mesh.Now(), 2)
			if vErr != nil {
				recvErrs[idx] = vErr
				return
			}
			recvEpochs[idx] = kt.Epoch
		}(i)
	}

	// 3. UpdateUnderlay: auth, unauth, invalid metadata, not-found, invalid underlay.
	if _, err := client.UpdateUnderlay(ctx, &rcnpb.UpdateUnderlayRequest{}); status.Code(err) != codes.Unauthenticated {
		t.Errorf("UpdateUnderlay(no auth) code = %v, want Unauthenticated", status.Code(err))
	}
	badMetaCtx := metadata.NewOutgoingContext(ctx, metadata.Pairs(mockmesh.NodeIDHeader, "0"))
	if _, err := client.UpdateUnderlay(badMetaCtx, &rcnpb.UpdateUnderlayRequest{}); status.Code(err) != codes.Unauthenticated {
		t.Errorf("UpdateUnderlay(zero node ID) code = %v, want Unauthenticated", status.Code(err))
	}
	if _, err := client.UpdateUnderlay(mockmesh.WithNodeAuth(ctx, 999), &rcnpb.UpdateUnderlayRequest{}); status.Code(err) != codes.NotFound {
		t.Errorf("UpdateUnderlay(unknown node) code = %v, want NotFound", status.Code(err))
	}
	node1Ctx := mockmesh.WithNodeAuth(ctx, 1)
	if _, err := client.UpdateUnderlay(node1Ctx, &rcnpb.UpdateUnderlayRequest{
		UnderlayEndpoints: []*rcnpb.UnderlayEndpoint{{Host: "", Port: 51820}},
	}); status.Code(err) != codes.InvalidArgument {
		t.Errorf("UpdateUnderlay(empty host) code = %v, want InvalidArgument", status.Code(err))
	}
	if _, err := client.UpdateUnderlay(node1Ctx, &rcnpb.UpdateUnderlayRequest{
		UnderlayEndpoints: []*rcnpb.UnderlayEndpoint{{Host: "198.51.100.9", Port: 70000}},
	}); status.Code(err) != codes.InvalidArgument {
		t.Errorf("UpdateUnderlay(port > 65535) code = %v, want InvalidArgument", status.Code(err))
	}
	if _, err := client.UpdateUnderlay(node1Ctx, &rcnpb.UpdateUnderlayRequest{
		UnderlayEndpoints: []*rcnpb.UnderlayEndpoint{{Host: "198.51.100.9", Port: 51820}},
	}); err != nil {
		t.Fatalf("UpdateUnderlay(valid) error: %v", err)
	}

	wg.Wait()
	for i := range numConcurrentWatchers {
		if recvErrs[i] != nil {
			t.Fatalf("concurrent watcher %d error: %v", i, recvErrs[i])
		}
		if recvEpochs[i] != 3 {
			t.Errorf("concurrent watcher %d epoch = %d, want 3", i, recvEpochs[i])
		}
	}
	watchCancel()

	// 4. RotateKey: unauth, bad-key-len, not-found, reused-key, and valid rotation.
	freshKey := testWGKey(62)
	if _, err := client.RotateKey(ctx, &rcnpb.RotateKeyRequest{NewWgPublicKey: freshKey[:]}); status.Code(err) != codes.Unauthenticated {
		t.Errorf("RotateKey(unauth) code = %v, want Unauthenticated", status.Code(err))
	}
	for _, badLen := range []int{0, 16, 33} {
		if _, err := client.RotateKey(node1Ctx, &rcnpb.RotateKeyRequest{NewWgPublicKey: make([]byte, badLen)}); status.Code(err) != codes.InvalidArgument {
			t.Errorf("RotateKey(key len %d) code = %v, want InvalidArgument", badLen, status.Code(err))
		}
	}
	if _, err := client.RotateKey(mockmesh.WithNodeAuth(ctx, 999), &rcnpb.RotateKeyRequest{NewWgPublicKey: freshKey[:]}); status.Code(err) != codes.NotFound {
		t.Errorf("RotateKey(unknown node) code = %v, want NotFound", status.Code(err))
	}
	if _, err := client.RotateKey(node1Ctx, &rcnpb.RotateKeyRequest{NewWgPublicKey: key2[:]}); status.Code(err) != codes.AlreadyExists {
		t.Errorf("RotateKey(other node's active key) code = %v, want AlreadyExists", status.Code(err))
	}
	mesh.AdvanceClock(server.DefaultRotateKeyMinInterval)

	rotResp, err := client.RotateKey(node1Ctx, &rcnpb.RotateKeyRequest{NewWgPublicKey: freshKey[:]})
	if err != nil {
		t.Fatalf("RotateKey(valid) error: %v", err)
	}
	rotKT, err := verifier.VerifySignedKeyTable(rotResp.LatestTable, mesh.Now(), 3)
	if err != nil {
		t.Fatalf("VerifySignedKeyTable(RotateKey response) error: %v", err)
	}
	if rotKT.Epoch != 4 {
		t.Errorf("RotateKey response epoch = %d, want 4", rotKT.Epoch)
	}
	// An immediate second RotateKey for the same node must be rate-limited.
	if _, err := client.RotateKey(node1Ctx, &rcnpb.RotateKeyRequest{NewWgPublicKey: key1[:]}); status.Code(err) != codes.ResourceExhausted {
		t.Errorf("RotateKey(immediate second rotation) code = %v, want ResourceExhausted", status.Code(err))
	}
	// Once the per-node RotateKey rate-limit window elapses, rotating back to
	// the just-revoked key1 must be rejected with AlreadyExists.
	mesh.AdvanceClock(server.DefaultRotateKeyMinInterval)
	if _, err := client.RotateKey(node1Ctx, &rcnpb.RotateKeyRequest{NewWgPublicKey: key1[:]}); status.Code(err) != codes.AlreadyExists {
		t.Errorf("RotateKey(revoked key1) code = %v, want AlreadyExists", status.Code(err))
	}
}

type fullStackClock struct {
	mu  sync.RWMutex
	now time.Time
}

func (c *fullStackClock) Now() time.Time {
	c.mu.RLock()
	defer c.mu.RUnlock()
	return c.now
}

func (c *fullStackClock) Advance(d time.Duration) {
	c.mu.Lock()
	defer c.mu.Unlock()
	c.now = c.now.Add(d)
}

type restartableSQLiteCoord struct {
	t          *testing.T
	dbPath     string
	signerPath string
	leaseTTL   time.Duration
	clock      *fullStackClock

	mu         sync.RWMutex
	lis        *bufconn.Listener
	store      *store.SQLiteStore
	grpcServer *grpc.Server
	serveDone  chan struct{}
	transport  *mockmesh.MockTransport
	rpcMonitor *mockmesh.CoordTrafficMonitor
}

func (c *restartableSQLiteCoord) dial(ctx context.Context, _ string) (net.Conn, error) {
	c.mu.RLock()
	lis := c.lis
	c.mu.RUnlock()
	if lis == nil {
		return nil, net.ErrClosed
	}
	return lis.DialContext(ctx)
}

func (c *restartableSQLiteCoord) start() {
	c.t.Helper()

	signer, err := keytable.LoadSignerV1(c.signerPath)
	if err != nil {
		c.t.Fatalf("LoadSignerV1(%q) error: %v", c.signerPath, err)
	}
	st, err := store.NewSQLiteStore(c.dbPath, signer, c.leaseTTL, c.clock.Now)
	if err != nil {
		c.t.Fatalf("NewSQLiteStore(%q) error: %v", c.dbPath, err)
	}
	srv, err := server.New(st, mockmesh.MetadataAuthenticator{}, server.WithClock(c.clock.Now))
	if err != nil {
		_ = st.Close() // Best-effort cleanup on server init failure.
		c.t.Fatalf("server.New() error: %v", err)
	}

	c.mu.Lock()
	if c.transport == nil {
		c.transport = mockmesh.NewMockTransport()
	}
	if c.rpcMonitor == nil {
		c.rpcMonitor = mockmesh.NewCoordTrafficMonitor(c.transport)
	}
	rpcMonitor := c.rpcMonitor
	c.mu.Unlock()

	lis := bufconn.Listen(1024 * 1024)
	grpcServer := grpc.NewServer(rpcMonitor.ServerOptions()...)
	srv.Register(grpcServer)

	serveDone := make(chan struct{})
	go func() {
		defer close(serveDone)
		if serveErr := grpcServer.Serve(lis); serveErr != nil && !errors.Is(serveErr, grpc.ErrServerStopped) {
			return
		}
	}()

	c.mu.Lock()
	c.lis = lis
	c.store = st
	c.grpcServer = grpcServer
	c.serveDone = serveDone
	c.mu.Unlock()
}

func (c *restartableSQLiteCoord) stop() {
	c.t.Helper()

	c.mu.Lock()
	lis := c.lis
	st := c.store
	grpcServer := c.grpcServer
	serveDone := c.serveDone
	c.lis = nil
	c.store = nil
	c.grpcServer = nil
	c.serveDone = nil
	c.mu.Unlock()

	if grpcServer != nil {
		grpcServer.Stop()
	}
	if lis != nil {
		if err := lis.Close(); err != nil && !errors.Is(err, net.ErrClosed) {
			c.t.Errorf("bufconn.Close() error: %v", err)
		}
	}
	if serveDone != nil {
		<-serveDone
	}
	if st != nil {
		if err := st.Close(); err != nil {
			c.t.Errorf("SQLiteStore.Close() error: %v", err)
		}
	}
}

func (c *restartableSQLiteCoord) Store() *store.SQLiteStore {
	c.mu.RLock()
	defer c.mu.RUnlock()
	return c.store
}

func (c *restartableSQLiteCoord) Transport() *mockmesh.MockTransport {
	c.mu.RLock()
	defer c.mu.RUnlock()
	return c.transport
}

func (c *restartableSQLiteCoord) RPCStats() mockmesh.CoordRPCStats {
	c.mu.RLock()
	mon := c.rpcMonitor
	c.mu.RUnlock()
	if mon == nil {
		return mockmesh.CoordRPCStats{}
	}
	return mon.Stats()
}

func TestTwoNodeFullStackSQLiteCoordAndEndpointSyncers(t *testing.T) {
	t.Parallel()

	ctx, cancel := context.WithTimeout(t.Context(), 15*time.Second)
	defer cancel()

	const leaseTTL = 30 * time.Minute
	tmpDir := t.TempDir()
	clk := &fullStackClock{now: time.Unix(1_700_000_000, 0).UTC()}

	// Persist authority signing & verification keys to disk in t.TempDir().
	signerPath := filepath.Join(tmpDir, "coord-signer-v1.json")
	pubKeyPath := filepath.Join(tmpDir, "coord-pubkey-v1.json")
	generatedSigner, err := keytable.GenerateSignerV1("coord-fullstack-v1")
	if err != nil {
		t.Fatalf("GenerateSignerV1() error: %v", err)
	}
	if err := keytable.SaveSignerV1(signerPath, generatedSigner); err != nil {
		t.Fatalf("SaveSignerV1() error: %v", err)
	}
	if err := keytable.SavePublicKeyV1(pubKeyPath, generatedSigner.PublicKeyV1()); err != nil {
		t.Fatalf("SavePublicKeyV1() error: %v", err)
	}

	pinnedPub, err := keytable.LoadPublicKeyV1(pubKeyPath)
	if err != nil {
		t.Fatalf("LoadPublicKeyV1() error: %v", err)
	}
	verifier, err := keytable.NewVerifier(rcnpb.CryptoSuiteVersion_CRYPTO_SUITE_VERSION_V1, pinnedPub)
	if err != nil {
		t.Fatalf("NewVerifier() error: %v", err)
	}

	coord := &restartableSQLiteCoord{
		t:          t,
		dbPath:     filepath.Join(tmpDir, "coord.db"),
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
			t.Errorf("conn.Close() error: %v", err)
		}
	})

	coordClient := rcnpb.NewCoordinationClient(conn)
	ipAllocClient := rcnpb.NewIPAllocationClient(conn)

	// Open separate endpoint SQLite DBs and MemoryBackends for Node A and Node B.
	dbAPath := filepath.Join(tmpDir, "endpoint-a.db")
	dbBPath := filepath.Join(tmpDir, "endpoint-b.db")
	dbA, err := db.New(dbAPath)
	if err != nil {
		t.Fatalf("db.New(A) error: %v", err)
	}
	t.Cleanup(func() {
		if err := dbA.Close(); err != nil {
			t.Errorf("dbA.Close() error: %v", err)
		}
	})
	dbB, err := db.New(dbBPath)
	if err != nil {
		t.Fatalf("db.New(B) error: %v", err)
	}

	backendA := wireguard.NewMemoryBackend()
	pubA, err := backendA.EnsureKeyPair()
	if err != nil {
		t.Fatalf("backendA.EnsureKeyPair() error: %v", err)
	}
	backendB := wireguard.NewMemoryBackend()
	pubB, err := backendB.EnsureKeyPair()
	if err != nil {
		t.Fatalf("backendB.EnsureKeyPair() error: %v", err)
	}

	syncerA, err := syncer.New(syncer.Config{
		Client:           coordClient,
		Verifier:         verifier,
		Backend:          backendA,
		DB:               dbA,
		SelfPubKey:       pubA,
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
		DB:               dbB,
		SelfPubKey:       pubB,
		Now:              clk.Now,
		WatchdogInterval: 20 * time.Millisecond,
	})
	if err != nil {
		t.Fatalf("syncer.New(B) error: %v", err)
	}

	ctxA, cancelA := context.WithCancel(ctx)
	doneA := make(chan struct{})
	go func() {
		defer close(doneA)
		_ = syncerA.Run(ctxA) // Exits with context.Canceled on cancelA.
	}()
	t.Cleanup(func() {
		cancelA()
		<-doneA
	})

	ctxB, cancelB := context.WithCancel(ctx)
	doneB := make(chan struct{})
	go func() {
		defer close(doneB)
		_ = syncerB.Run(ctxB) // Exits with context.Canceled on cancelB.
	}()
	t.Cleanup(func() {
		cancelB()
		<-doneB
	})

	// Step 1: Enroll Node A and Node B -> both Syncers converge to epoch 2.
	mgmtA := keytable.IPv4(10, 253, 10, 1)
	mgmtB := keytable.IPv4(10, 253, 10, 2)
	if _, err := coord.Store().EnrollNode(1, pubA, mgmtA, []*rcnpb.UnderlayEndpoint{{Host: "198.51.100.1", Port: 51820}}, "us-east"); err != nil {
		t.Fatalf("EnrollNode(A) error: %v", err)
	}
	sktEpoch2, err := coord.Store().EnrollNode(2, pubB, mgmtB, []*rcnpb.UnderlayEndpoint{{Host: "198.51.100.2", Port: 51820}}, "us-west")
	if err != nil {
		t.Fatalf("EnrollNode(B) error: %v", err)
	}

	if err := syncerA.WaitForEpoch(ctx, 2); err != nil {
		t.Fatalf("syncerA.WaitForEpoch(2) error: %v", err)
	}
	if err := syncerB.WaitForEpoch(ctx, 2); err != nil {
		t.Fatalf("syncerB.WaitForEpoch(2) error: %v", err)
	}

	peerBOnA, ok := backendA.PeerByKey(pubB)
	if !ok || !slices.Equal(peerBOnA.AllowedIPs, []uint32{mgmtB}) {
		t.Fatalf("backendA peer B = (%+v, %v), want AllowedIPs=[%s]", peerBOnA, ok, keytable.FormatIPv4(mgmtB))
	}
	peerAOnB, ok := backendB.PeerByKey(pubA)
	if !ok || !slices.Equal(peerAOnB.AllowedIPs, []uint32{mgmtA}) {
		t.Fatalf("backendB peer A = (%+v, %v), want AllowedIPs=[%s]", peerAOnB, ok, keytable.FormatIPv4(mgmtA))
	}

	// Step 2: Node A requests a client IP over gRPC -> 10.128.0.1 allocated (epoch 3).
	nodeACtx := mockmesh.WithNodeAuth(ctx, 1)
	allocResp, err := ipAllocClient.Request(nodeACtx, &rcnpb.Nothing{})
	if err != nil {
		t.Fatalf("IPAllocation.Request(A) error: %v", err)
	}
	wantClientIP := keytable.IPv4(10, 128, 0, 1)
	if allocResp.GetAllocation().GetAddress() != wantClientIP {
		t.Fatalf("IPAllocation.Request(A) = %s, want %s", keytable.FormatIPv4(allocResp.GetAllocation().GetAddress()), keytable.FormatIPv4(wantClientIP))
	}

	if err := syncerA.WaitForEpoch(ctx, 3); err != nil {
		t.Fatalf("syncerA.WaitForEpoch(3) error: %v", err)
	}
	if err := syncerB.WaitForEpoch(ctx, 3); err != nil {
		t.Fatalf("syncerB.WaitForEpoch(3) error: %v", err)
	}
	peerAOnB, ok = backendB.PeerByKey(pubA)
	if !ok || !slices.Equal(peerAOnB.AllowedIPs, []uint32{mgmtA, wantClientIP}) {
		t.Fatalf("backendB peer A after Request = (%+v, %v), want AllowedIPs=[%s, %s]",
			peerAOnB, ok, keytable.FormatIPv4(mgmtA), keytable.FormatIPv4(wantClientIP))
	}

	// Step 3: Restart coord SQLiteStore (Close -> NewSQLiteStore), verify monotonic
	// epoch continuity, then call IPAllocation.GetAll + Release over gRPC.
	coord.stop()
	coord.start()
	conn.ResetConnectBackoff()

	latestAfterRestart, err := verifier.VerifySignedKeyTable(coord.Store().Latest(), clk.Now(), 2)
	if err != nil {
		t.Fatalf("VerifySignedKeyTable(restarted coord Latest) error: %v", err)
	}
	if latestAfterRestart.Epoch != 3 {
		t.Fatalf("restarted coord epoch = %d, want 3", latestAfterRestart.Epoch)
	}

	getAllStream, err := ipAllocClient.GetAll(nodeACtx, &rcnpb.Nothing{}, grpc.WaitForReady(true))
	if err != nil {
		t.Fatalf("IPAllocation.GetAll(A) error: %v", err)
	}
	var gotAllocs []uint32
	for {
		item, recvErr := getAllStream.Recv()
		if errors.Is(recvErr, io.EOF) {
			break
		}
		if recvErr != nil {
			t.Fatalf("IPAllocation.GetAll.Recv() error: %v", recvErr)
		}
		gotAllocs = append(gotAllocs, item.GetAllocation().GetAddress())
	}
	if !slices.Equal(gotAllocs, []uint32{wantClientIP}) {
		t.Fatalf("IPAllocation.GetAll(A) = %v, want [%s]", gotAllocs, keytable.FormatIPv4(wantClientIP))
	}

	if _, err := ipAllocClient.Release(nodeACtx, &rcnpb.ReleaseRequest{
		Address: &rcnpb.Ipv4Address{Address: wantClientIP},
	}, grpc.WaitForReady(true)); err != nil {
		t.Fatalf("IPAllocation.Release(A) error: %v", err)
	}
	if err := syncerB.WaitForEpoch(ctx, 4); err != nil {
		t.Fatalf("syncerB.WaitForEpoch(4) after restart+release error: %v", err)
	}
	peerAOnB, ok = backendB.PeerByKey(pubA)
	if !ok || !slices.Equal(peerAOnB.AllowedIPs, []uint32{mgmtA}) {
		t.Fatalf("backendB peer A after Release = (%+v, %v), want only mgmt IP %s", peerAOnB, ok, keytable.FormatIPv4(mgmtA))
	}

	// Step 4: Partition Node B, revoke Node A on coord (epoch 5), advance clock
	// past LEASE_TTL, and verify Node B purges fail-closed + persists anti-rollback epoch.
	cancelB()
	<-doneB

	if _, err := coord.Store().RevokeNode(1); err != nil {
		t.Fatalf("RevokeNode(1) error: %v", err)
	}

	clk.Advance(leaseTTL + time.Second)
	expired, err := syncerB.CheckLease()
	if err != nil || !expired {
		t.Fatalf("syncerB.CheckLease() = (%v, %v), want (true, nil)", expired, err)
	}
	if got := backendB.Peers(); len(got) != 0 {
		t.Fatalf("backendB.Peers() after lease expiry = %+v, want empty (fail-closed)", got)
	}
	if got := backendB.PurgeCount(); got < 1 {
		t.Fatalf("backendB.PurgeCount() = %d, want >= 1", got)
	}
	if st := syncerB.Status(); !st.LeaseExpired || st.PeerCount != 0 {
		t.Fatalf("syncerB.Status() after lease expiry = %+v, want LeaseExpired=true PeerCount=0", st)
	}

	// Restart Node B's SQLite DB and Syncer and verify persisted last_seen_epoch = 4
	// survives restart and rejects replayed older epoch 2.
	if err := dbB.Close(); err != nil {
		t.Fatalf("dbB.Close() error: %v", err)
	}
	dbB2, err := db.New(dbBPath)
	if err != nil {
		t.Fatalf("db.New(B restart) error: %v", err)
	}
	t.Cleanup(func() {
		if err := dbB2.Close(); err != nil {
			t.Errorf("dbB2.Close() error: %v", err)
		}
	})
	syncerB2, err := syncer.New(syncer.Config{
		Client:           coordClient,
		Verifier:         verifier,
		Backend:          backendB,
		DB:               dbB2,
		SelfPubKey:       pubB,
		Now:              clk.Now,
		WatchdogInterval: 20 * time.Millisecond,
	})
	if err != nil {
		t.Fatalf("syncer.New(B restart) error: %v", err)
	}
	if got := syncerB2.Status().Epoch; got != 4 {
		t.Fatalf("restarted syncerB2.Status().Epoch = %d, want 4", got)
	}
	if err := syncerB2.ApplySignedTable(sktEpoch2); !errors.Is(err, keytable.ErrEpochRollback) {
		t.Errorf("restarted syncerB2.ApplySignedTable(epoch 2) error = %v, want %v", err, keytable.ErrEpochRollback)
	}

	// Step 5: Reconnect restarted Node B and publish RefreshLease (epoch 6) ->
	// Node B converges to epoch 6 with revoked Node A absent.
	ctxB2, cancelB2 := context.WithCancel(ctx)
	doneB2 := make(chan struct{})
	go func() {
		defer close(doneB2)
		_ = syncerB2.Run(ctxB2) // Exits with context.Canceled on cancelB2.
	}()
	t.Cleanup(func() {
		cancelB2()
		<-doneB2
	})

	if _, err := coord.Store().RefreshLease(); err != nil {
		t.Fatalf("RefreshLease() error: %v", err)
	}
	if err := syncerB2.WaitForEpoch(ctx, 6); err != nil {
		t.Fatalf("syncerB2.WaitForEpoch(6) error: %v", err)
	}
	if got := backendB.Peers(); len(got) != 0 {
		t.Fatalf("backendB.Peers() after post-revocation convergence = %+v, want empty (Node A revoked)", got)
	}
	if st := syncerB2.Status(); st.Epoch != 6 || st.LeaseExpired || st.PeerCount != 0 {
		t.Fatalf("syncerB2.Status() after convergence = %+v, want Epoch=6 LeaseExpired=false PeerCount=0", st)
	}
}

func TestTwoNodeOptionAMLKEMCommitmentAndWireGuardPSK(t *testing.T) {
	t.Parallel()

	ctx, cancel := context.WithTimeout(t.Context(), 15*time.Second)
	defer cancel()

	const leaseTTL = 30 * time.Minute
	tmpDir := t.TempDir()
	clk := &fullStackClock{now: time.Unix(1_700_000_000, 0).UTC()}

	signerPath := filepath.Join(tmpDir, "coord-signer-v1.json")
	signer, err := keytable.GenerateSignerV1("coord-option-a-v1")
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
		dbPath:     filepath.Join(tmpDir, "coord-option-a.db"),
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
			t.Errorf("conn.Close() error: %v", err)
		}
	})
	coordClient := rcnpb.NewCoordinationClient(conn)

	// Generate real WireGuard and ML-KEM-1024 keypairs on Node A and Node B
	// (persisted through each endpoint's SQLite DB via EnsureMLKEMKeyPair).
	dbA, err := db.New(filepath.Join(tmpDir, "endpoint-a.db"))
	if err != nil {
		t.Fatalf("db.New(A) error: %v", err)
	}
	t.Cleanup(func() {
		if err := dbA.Close(); err != nil {
			t.Errorf("dbA.Close() error: %v", err)
		}
	})
	dbB, err := db.New(filepath.Join(tmpDir, "endpoint-b.db"))
	if err != nil {
		t.Fatalf("db.New(B) error: %v", err)
	}
	t.Cleanup(func() {
		if err := dbB.Close(); err != nil {
			t.Errorf("dbB.Close() error: %v", err)
		}
	})

	kpA, err := wireguard.EnsureMLKEMKeyPair(dbA)
	if err != nil {
		t.Fatalf("EnsureMLKEMKeyPair(A) error: %v", err)
	}
	kpB, err := wireguard.EnsureMLKEMKeyPair(dbB)
	if err != nil {
		t.Fatalf("EnsureMLKEMKeyPair(B) error: %v", err)
	}
	rogueKP, err := pqpsk.GenerateKeyPair()
	if err != nil {
		t.Fatalf("GenerateKeyPair(rogue) error: %v", err)
	}

	wgBackendA := wireguard.NewMemoryBackend()
	pubA, err := wgBackendA.EnsureKeyPair()
	if err != nil {
		t.Fatalf("wgBackendA.EnsureKeyPair() error: %v", err)
	}
	wgBackendB := wireguard.NewMemoryBackend()
	pubB, err := wgBackendB.EnsureKeyPair()
	if err != nil {
		t.Fatalf("wgBackendB.EnsureKeyPair() error: %v", err)
	}

	// Step 1: In-person NOC enrollment on SQLiteStore with WireGuard public keys
	// and 32-byte SHA-256(mlkem_public_key) commitments.
	mgmtA := keytable.IPv4(10, 253, 20, 1)
	mgmtB := keytable.IPv4(10, 253, 20, 2)
	if _, err := coord.Store().EnrollNode(1, pubA, mgmtA, []*rcnpb.UnderlayEndpoint{{Host: "198.51.100.21", Port: 51820}}, "us-east"); err != nil {
		t.Fatalf("EnrollNode(A) error: %v", err)
	}
	if _, err := coord.Store().SetMLKEMCommitment(1, kpA.CommitmentSHA256()); err != nil {
		t.Fatalf("SetMLKEMCommitment(A) error: %v", err)
	}
	if _, err := coord.Store().EnrollNode(2, pubB, mgmtB, []*rcnpb.UnderlayEndpoint{{Host: "198.51.100.22", Port: 51820}}, "us-west"); err != nil {
		t.Fatalf("EnrollNode(B) error: %v", err)
	}
	if _, err := coord.Store().SetMLKEMCommitment(2, kpB.CommitmentSHA256()); err != nil {
		t.Fatalf("SetMLKEMCommitment(B) error: %v", err)
	}

	// Start live WatchKeyTable streams for both Node A and Node B from epoch 0.
	watchCtx, watchCancel := context.WithCancel(ctx)
	defer watchCancel()

	streamA, err := coordClient.WatchKeyTable(watchCtx, &rcnpb.SyncRequest{LastSeenEpoch: 0})
	if err != nil {
		t.Fatalf("WatchKeyTable(A) error: %v", err)
	}
	streamB, err := coordClient.WatchKeyTable(watchCtx, &rcnpb.SyncRequest{LastSeenEpoch: 0})
	if err != nil {
		t.Fatalf("WatchKeyTable(B) error: %v", err)
	}

	waitForTable := func(
		t *testing.T,
		name string,
		stream rcnpb.Coordination_WatchKeyTableClient,
		lastSeen *uint64,
		wantEpoch uint64,
	) *rcnpb.KeyTable {
		t.Helper()
		for {
			skt, recvErr := stream.Recv()
			if recvErr != nil {
				t.Fatalf("%s WatchKeyTable.Recv() error: %v", name, recvErr)
			}
			kt, verifyErr := verifier.VerifySignedKeyTable(skt, clk.Now(), *lastSeen)
			if verifyErr != nil {
				t.Fatalf("%s VerifySignedKeyTable(lastSeen=%d) error: %v", name, *lastSeen, verifyErr)
			}
			*lastSeen = kt.Epoch
			if kt.Epoch >= wantEpoch {
				return kt
			}
		}
	}

	var lastSeenA, lastSeenB uint64
	_ = waitForTable(t, "NodeA", streamA, &lastSeenA, 4)
	_ = waitForTable(t, "NodeB", streamB, &lastSeenB, 4)

	// Step 2: Node A attempting RegisterMLKEMKey with a mismatched key MUST fail
	// with codes.PermissionDenied.
	nodeACtx := mockmesh.WithNodeAuth(ctx, 1)
	nodeBCtx := mockmesh.WithNodeAuth(ctx, 2)
	if _, err := coordClient.RegisterMLKEMKey(nodeACtx, &rcnpb.RegisterMLKEMKeyRequest{
		MlkemPublicKey: rogueKP.EncapsulationKeyBytes(),
	}); status.Code(err) != codes.PermissionDenied {
		t.Fatalf("RegisterMLKEMKey(Node A wrong key) code = %v, want PermissionDenied", status.Code(err))
	}

	// Step 3: Both Node A and Node B register their real 1,568-byte ML-KEM-1024
	// encapsulation keys -> epochs 5 and 6.
	if _, err := coordClient.RegisterMLKEMKey(nodeACtx, &rcnpb.RegisterMLKEMKeyRequest{
		MlkemPublicKey: kpA.EncapsulationKeyBytes(),
	}); err != nil {
		t.Fatalf("RegisterMLKEMKey(Node A valid) error: %v", err)
	}
	if _, err := coordClient.RegisterMLKEMKey(nodeBCtx, &rcnpb.RegisterMLKEMKeyRequest{
		MlkemPublicKey: kpB.EncapsulationKeyBytes(),
	}); err != nil {
		t.Fatalf("RegisterMLKEMKey(Node B valid) error: %v", err)
	}

	ktA := waitForTable(t, "NodeA", streamA, &lastSeenA, 6)
	ktB := waitForTable(t, "NodeB", streamB, &lastSeenB, 6)
	watchCancel()

	idxA, err := keytable.BuildIndex(ktA)
	if err != nil {
		t.Fatalf("BuildIndex(ktA) error: %v", err)
	}
	idxB, err := keytable.BuildIndex(ktB)
	if err != nil {
		t.Fatalf("BuildIndex(ktB) error: %v", err)
	}

	peerBSeenByA, ok := idxA.ByNode(2)
	if !ok {
		t.Fatal("Node A KeyTable missing Node B")
	}
	peerASeenByB, ok := idxB.ByNode(1)
	if !ok {
		t.Fatal("Node B KeyTable missing Node A")
	}

	var commitBFromA, commitAFromB [pqpsk.CommitmentSize]byte
	copy(commitBFromA[:], peerBSeenByA.MlkemPubkeySha256)
	copy(commitAFromB[:], peerASeenByB.MlkemPubkeySha256)

	ekBVerified, err := pqpsk.VerifyCommitment(peerBSeenByA.MlkemPublicKey, commitBFromA)
	if err != nil {
		t.Fatalf("Node A VerifyCommitment(Node B) error: %v", err)
	}
	ekAVerified, err := pqpsk.VerifyCommitment(peerASeenByB.MlkemPublicKey, commitAFromB)
	if err != nil {
		t.Fatalf("Node B VerifyCommitment(Node A) error: %v", err)
	}

	// Step 4: Direct P2P mutual ML-KEM-1024 handshake (Initiate -> Respond -> Finalize).
	idA := pqpsk.PeerIdentity{WGPublicKey: pubA, MLKEMCommitment: kpA.CommitmentSHA256()}
	idB := pqpsk.PeerIdentity{WGPublicKey: pubB, MLKEMCommitment: kpB.CommitmentSHA256()}

	ssAB, ctAB, err := pqpsk.Initiate(ekBVerified)
	if err != nil {
		t.Fatalf("pqpsk.Initiate(A->B) error: %v", err)
	}
	ctBA, pskB, err := pqpsk.Respond(kpB, ekAVerified, ctAB, idB, idA, ktB.Epoch)
	if err != nil {
		t.Fatalf("pqpsk.Respond(B) error: %v", err)
	}
	pskA, err := pqpsk.Finalize(kpA, ssAB, ctBA, idA, idB, ktA.Epoch)
	if err != nil {
		t.Fatalf("pqpsk.Finalize(A) error: %v", err)
	}
	if pskA != pskB {
		t.Fatalf("pairwise PSK mismatch: pskA=%x pskB=%x", pskA, pskB)
	}
	if pskA == ([pqpsk.PSKSize]byte{}) {
		t.Fatal("derived pairwise PSK is all-zero")
	}

	// Step 5: Install PSK into reconciled WireGuard PeerConfig and verify RenderWGConfig.
	reconciledA, err := wireguard.Reconcile(ktA, pubA)
	if err != nil {
		t.Fatalf("wireguard.Reconcile(A) error: %v", err)
	}
	if len(reconciledA) != 1 || reconciledA[0].NodeID != 2 {
		t.Fatalf("reconciledA = %+v, want single peer Node 2", reconciledA)
	}
	reconciledA[0].PresharedKey = pskA
	if err := wgBackendA.ApplyPeers(reconciledA); err != nil {
		t.Fatalf("wgBackendA.ApplyPeers() error: %v", err)
	}

	wgCfg := wireguard.RenderWGConfig("dGVzdC1wcml2YXRlLWtleQ==", wireguard.DefaultListenPort, wgBackendA.Peers())
	wantPSKLine := "PresharedKey = " + base64.StdEncoding.EncodeToString(pskA[:])
	if !strings.Contains(wgCfg, wantPSKLine) {
		t.Fatalf("RenderWGConfig() missing %q:\n%s", wantPSKLine, wgCfg)
	}
	if !strings.Contains(wgCfg, "ListenPort = 51820\n") {
		t.Fatalf("RenderWGConfig() missing ListenPort = 51820:\n%s", wgCfg)
	}
}

func TestTwoNodeLiveUDPPQPSKDaemon(t *testing.T) {
	t.Parallel()

	ctx, cancel := context.WithTimeout(t.Context(), 15*time.Second)
	defer cancel()

	const (
		leaseTTL       = 30 * time.Minute
		rotateInterval = 150 * time.Millisecond
	)
	tmpDir := t.TempDir()
	clk := &fullStackClock{now: time.Unix(1_700_000_000, 0).UTC()}

	signerPath := filepath.Join(tmpDir, "coord-signer-v1.json")
	signer, err := keytable.GenerateSignerV1("coord-pqdaemon-live-v1")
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
		dbPath:     filepath.Join(tmpDir, "coord-pqdaemon.db"),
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
			t.Errorf("conn.Close() error: %v", err)
		}
	})
	coordClient := rcnpb.NewCoordinationClient(conn)

	underlayResolver := func(peer *rcnpb.PeerRecord) string {
		if peer == nil || len(peer.UnderlayEndpoints) == 0 {
			return ""
		}
		ep := peer.UnderlayEndpoints[0]
		return net.JoinHostPort(ep.Host, strconv.FormatUint(uint64(ep.Port), 10))
	}

	type liveEndpoint struct {
		db      *db.Database
		backend *wireguard.MemoryBackend
		wgPub   [keytable.WGKeySize]byte
		mlkemKP *pqpsk.KeyPair
		syncer  *syncer.Syncer
		daemon  *pqdaemon.Daemon
		udpConn net.PacketConn
		udpPort uint32
		cancel  context.CancelFunc
		done    chan struct{}
	}

	startLiveEndpoint := func(name string) *liveEndpoint {
		t.Helper()

		database, err := db.New(filepath.Join(tmpDir, "endpoint-"+name+".db"))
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

		udpConn, err := net.ListenPacket("udp", "127.0.0.1:0")
		if err != nil {
			t.Fatalf("ListenPacket(%s) error: %v", name, err)
		}
		t.Cleanup(func() {
			if closeErr := udpConn.Close(); closeErr != nil && !errors.Is(closeErr, net.ErrClosed) {
				t.Errorf("udpConn(%s).Close() error: %v", name, closeErr)
			}
		})

		var (
			s   *syncer.Syncer
			pqd *pqdaemon.Daemon
		)
		pqd, err = pqdaemon.New(pqdaemon.Config{
			SelfWGPub:                    wgPub,
			AllowInsecureUnauthenticated: true,
			SelfMLKEM:                    mlkemKP,
			RotateInterval:               rotateInterval,
			AddrResolver:                 underlayResolver,
			OnPSKUpdated: func(peerWGPub [32]byte, psk [32]byte) {
				// Best-effort sync; SetPeerPSK fails closed on revoked/expired peers.
				_ = s.SetPeerPSK(peerWGPub, psk)
			},
		})
		if err != nil {
			t.Fatalf("pqdaemon.New(%s) error: %v", name, err)
		}
		s, err = syncer.New(syncer.Config{
			Client:           coordClient,
			Verifier:         verifier,
			Backend:          backend,
			DB:               database,
			SelfPubKey:       wgPub,
			Now:              clk.Now,
			WatchdogInterval: 20 * time.Millisecond,
			OnKeyTableApplied: func(kt *rcnpb.KeyTable) {
				// KeyTable already validated by syncer.
				_ = pqd.UpdateKeyTable(kt)
			},
			OnLeaseExpired: func() {
				pqd.PurgeAll()
			},
		})
		if err != nil {
			t.Fatalf("syncer.New(%s) error: %v", name, err)
		}

		epCtx, epCancel := context.WithCancel(ctx)
		done := make(chan struct{})
		var epWG sync.WaitGroup
		epWG.Add(2)
		go func() {
			defer epWG.Done()
			_ = s.Run(epCtx) // Exits with context.Canceled on epCancel.
		}()
		go func() {
			defer epWG.Done()
			_ = pqd.Serve(epCtx, udpConn) // Exits with context.Canceled on epCancel.
		}()
		go func() {
			epWG.Wait()
			close(done)
		}()

		t.Cleanup(func() {
			epCancel()
			<-done
		})

		return &liveEndpoint{
			db:      database,
			backend: backend,
			wgPub:   wgPub,
			mlkemKP: mlkemKP,
			syncer:  s,
			daemon:  pqd,
			udpConn: udpConn,
			udpPort: uint32(udpConn.LocalAddr().(*net.UDPAddr).Port),
			cancel:  epCancel,
			done:    done,
		}
	}

	epA := startLiveEndpoint("a")
	epB := startLiveEndpoint("b")

	// Enroll Node A and Node B with in-person ML-KEM-1024 commitments and their real loopback UDP ports.
	if _, err := coord.Store().EnrollNode(1, epA.wgPub, keytable.IPv4(10, 253, 30, 1), []*rcnpb.UnderlayEndpoint{{Host: "127.0.0.1", Port: epA.udpPort}}, "us-east"); err != nil {
		t.Fatalf("EnrollNode(A) error: %v", err)
	}
	if _, err := coord.Store().SetMLKEMCommitment(1, epA.mlkemKP.CommitmentSHA256()); err != nil {
		t.Fatalf("SetMLKEMCommitment(A) error: %v", err)
	}
	if _, err := coord.Store().EnrollNode(2, epB.wgPub, keytable.IPv4(10, 253, 30, 2), []*rcnpb.UnderlayEndpoint{{Host: "127.0.0.1", Port: epB.udpPort}}, "us-west"); err != nil {
		t.Fatalf("EnrollNode(B) error: %v", err)
	}
	if _, err := coord.Store().SetMLKEMCommitment(2, epB.mlkemKP.CommitmentSHA256()); err != nil {
		t.Fatalf("SetMLKEMCommitment(B) error: %v", err)
	}

	// Register both ML-KEM-1024 encapsulation keys over real gRPC -> epochs 5 and 6.
	if _, err := coordClient.RegisterMLKEMKey(mockmesh.WithNodeAuth(ctx, 1), &rcnpb.RegisterMLKEMKeyRequest{
		MlkemPublicKey: epA.mlkemKP.EncapsulationKeyBytes(),
	}); err != nil {
		t.Fatalf("RegisterMLKEMKey(A) error: %v", err)
	}
	if _, err := coordClient.RegisterMLKEMKey(mockmesh.WithNodeAuth(ctx, 2), &rcnpb.RegisterMLKEMKeyRequest{
		MlkemPublicKey: epB.mlkemKP.EncapsulationKeyBytes(),
	}); err != nil {
		t.Fatalf("RegisterMLKEMKey(B) error: %v", err)
	}

	if err := epA.syncer.WaitForEpoch(ctx, 6); err != nil {
		t.Fatalf("epA.syncer.WaitForEpoch(6) error: %v", err)
	}
	if err := epB.syncer.WaitForEpoch(ctx, 6); err != nil {
		t.Fatalf("epB.syncer.WaitForEpoch(6) error: %v", err)
	}

	waitMatchingBackendPSK := func(left, right *liveEndpoint, prev [pqpsk.PSKSize]byte) [pqpsk.PSKSize]byte {
		t.Helper()
		deadline := time.Now().Add(5 * time.Second)
		for time.Now().Before(deadline) {
			peerR, okL := left.backend.PeerByKey(right.wgPub)
			peerL, okR := right.backend.PeerByKey(left.wgPub)
			if okL && okR &&
				peerR.HasPresharedKey() &&
				peerR.PresharedKey == peerL.PresharedKey &&
				peerR.PresharedKey != prev {
				return peerR.PresharedKey
			}
			time.Sleep(10 * time.Millisecond)
		}
		peerR, okL := left.backend.PeerByKey(right.wgPub)
		peerL, okR := right.backend.PeerByKey(left.wgPub)
		t.Fatalf("timed out waiting for matching backend PSK (okL=%v okR=%v pskL=%x pskR=%x prev=%x)",
			okL, okR, peerR.PresharedKey, peerL.PresharedKey, prev)
		return [pqpsk.PSKSize]byte{}
	}

	// 1. Both WireGuard MemoryBackends automatically receive identical non-zero 32-byte PSKs over live UDP.
	firstPSK := waitMatchingBackendPSK(epA, epB, [pqpsk.PSKSize]byte{})
	if got := epA.syncer.Status().PSKPeerCount; got != 1 {
		t.Errorf("epA.syncer.Status().PSKPeerCount = %d, want 1", got)
	}
	if got := epB.syncer.Status().PSKPeerCount; got != 1 {
		t.Errorf("epB.syncer.Status().PSKPeerCount = %d, want 1", got)
	}

	// 2. Subsequent rotation tick installs a fresh, different matching 32-byte PSK on both nodes.
	secondPSK := waitMatchingBackendPSK(epA, epB, firstPSK)
	if secondPSK == firstPSK {
		t.Fatalf("rotated PSK did not change: %x", secondPSK)
	}

	// 3. Revoking Node A automatically removes Node A and zeroes its PSK on Node B.
	if _, err := coord.Store().RevokeNode(1); err != nil {
		t.Fatalf("RevokeNode(A) error: %v", err)
	}
	if err := epB.syncer.WaitForEpoch(ctx, 7); err != nil {
		t.Fatalf("epB.syncer.WaitForEpoch(7) error: %v", err)
	}
	if _, ok := epB.backend.PeerByKey(epA.wgPub); ok {
		t.Fatal("epB.backend still contains revoked Node A")
	}
	if _, ok := epB.daemon.PSK(epA.wgPub); ok {
		t.Fatal("epB.daemon still holds PSK for revoked Node A")
	}
	if got := epB.daemon.PSKCount(); got != 0 {
		t.Errorf("epB.daemon.PSKCount() after Node A revocation = %d, want 0", got)
	}
	if got := epB.syncer.Status().PSKPeerCount; got != 0 {
		t.Errorf("epB.syncer.Status().PSKPeerCount after Node A revocation = %d, want 0", got)
	}

	// 4. Enroll Node C, establish live UDP PSK with Node B, partition Node B, advance
	// clock past LEASE_TTL, and verify CheckLease purges BOTH backend peers AND daemon PSKs.
	epC := startLiveEndpoint("c")
	if _, err := coord.Store().EnrollNode(3, epC.wgPub, keytable.IPv4(10, 253, 30, 3), []*rcnpb.UnderlayEndpoint{{Host: "127.0.0.1", Port: epC.udpPort}}, "eu-west"); err != nil {
		t.Fatalf("EnrollNode(C) error: %v", err)
	}
	if _, err := coord.Store().SetMLKEMCommitment(3, epC.mlkemKP.CommitmentSHA256()); err != nil {
		t.Fatalf("SetMLKEMCommitment(C) error: %v", err)
	}
	if _, err := coordClient.RegisterMLKEMKey(mockmesh.WithNodeAuth(ctx, 3), &rcnpb.RegisterMLKEMKeyRequest{
		MlkemPublicKey: epC.mlkemKP.EncapsulationKeyBytes(),
	}); err != nil {
		t.Fatalf("RegisterMLKEMKey(C) error: %v", err)
	}

	if err := epB.syncer.WaitForEpoch(ctx, 10); err != nil {
		t.Fatalf("epB.syncer.WaitForEpoch(10) error: %v", err)
	}
	if err := epC.syncer.WaitForEpoch(ctx, 10); err != nil {
		t.Fatalf("epC.syncer.WaitForEpoch(10) error: %v", err)
	}
	_ = waitMatchingBackendPSK(epB, epC, [pqpsk.PSKSize]byte{})
	if got := epB.daemon.PSKCount(); got != 1 {
		t.Fatalf("epB.daemon.PSKCount() with Node C = %d, want 1", got)
	}

	// Partition Node B from coord and UDP network, then expire its lease fail-closed.
	epB.cancel()
	<-epB.done

	clk.Advance(leaseTTL + time.Second)
	expired, err := epB.syncer.CheckLease()
	if err != nil || !expired {
		t.Fatalf("epB.syncer.CheckLease() = (%v, %v), want (true, nil)", expired, err)
	}
	if got := epB.backend.Peers(); len(got) != 0 {
		t.Errorf("epB.backend.Peers() after lease expiry = %+v, want empty", got)
	}
	if got := epB.daemon.PSKCount(); got != 0 {
		t.Errorf("epB.daemon.PSKCount() after lease expiry = %d, want 0", got)
	}
	if st := epB.syncer.Status(); !st.LeaseExpired || st.PeerCount != 0 || st.PSKPeerCount != 0 {
		t.Errorf("epB.syncer.Status() after lease expiry = %+v, want LeaseExpired=true PeerCount=0 PSKPeerCount=0", st)
	}
}

type relayedPacket struct {
	sender  [keytable.WGKeySize]byte
	payload []byte
	from    *net.UDPAddr
}

// relayPacketConn adapts a relay.Client into a net.PacketConn for pqdaemon so
// two symmetric-NAT nodes with NO direct UDP path exchange ML-KEM-1024
// handshakes and AEAD data frames exclusively through a real UDP blind relay.
type relayPacketConn struct {
	client    *relay.Client
	localAddr *net.UDPAddr

	mu        sync.RWMutex
	addrToKey map[string][keytable.WGKeySize]byte
	keyToAddr map[[keytable.WGKeySize]byte]*net.UDPAddr
	readDead  time.Time

	closeOnce sync.Once
	closedCh  chan struct{}
	pqCh      chan relayedPacket
	dataCh    chan relayedPacket
}

func newRelayPacketConn(client *relay.Client, mgmtIP uint32) *relayPacketConn {
	ip := net.IPv4(byte(mgmtIP>>24), byte(mgmtIP>>16), byte(mgmtIP>>8), byte(mgmtIP))
	return &relayPacketConn{
		client:    client,
		localAddr: &net.UDPAddr{IP: ip, Port: int(pqdaemon.DefaultPeerUDPPort)},
		addrToKey: make(map[string][keytable.WGKeySize]byte),
		keyToAddr: make(map[[keytable.WGKeySize]byte]*net.UDPAddr),
		closedCh:  make(chan struct{}),
		pqCh:      make(chan relayedPacket, 64),
		dataCh:    make(chan relayedPacket, 64),
	}
}

func (c *relayPacketConn) updatePeers(kt *rcnpb.KeyTable) {
	nextAddrToKey := make(map[string][keytable.WGKeySize]byte, len(kt.Peers))
	nextKeyToAddr := make(map[[keytable.WGKeySize]byte]*net.UDPAddr, len(kt.Peers))
	for _, p := range kt.Peers {
		if len(p.WgPublicKey) != keytable.WGKeySize || p.MgmtIp == nil {
			continue
		}
		var pub [keytable.WGKeySize]byte
		copy(pub[:], p.WgPublicKey)
		ipVal := p.MgmtIp.Address
		udpAddr := &net.UDPAddr{
			IP:   net.IPv4(byte(ipVal>>24), byte(ipVal>>16), byte(ipVal>>8), byte(ipVal)),
			Port: int(pqdaemon.DefaultPeerUDPPort),
		}
		nextAddrToKey[udpAddr.String()] = pub
		nextKeyToAddr[pub] = udpAddr
	}
	c.mu.Lock()
	c.addrToKey = nextAddrToKey
	c.keyToAddr = nextKeyToAddr
	c.mu.Unlock()
}

func (c *relayPacketConn) pump(ctx context.Context) {
	for {
		sender, payload, err := c.client.ReadPacket(ctx)
		if err != nil {
			return
		}
		c.mu.RLock()
		from := c.keyToAddr[sender]
		c.mu.RUnlock()
		if from == nil {
			from = &net.UDPAddr{IP: net.IPv4(10, 253, 255, 254), Port: int(pqdaemon.DefaultPeerUDPPort)}
		}
		pkt := relayedPacket{sender: sender, payload: payload, from: from}
		targetCh := c.dataCh
		if len(payload) >= len(pqdaemon.Magic) && bytes.Equal(payload[:len(pqdaemon.Magic)], pqdaemon.Magic[:]) {
			targetCh = c.pqCh
		}
		select {
		case targetCh <- pkt:
		case <-c.closedCh:
			return
		case <-ctx.Done():
			return
		}
	}
}

func (c *relayPacketConn) ReadFrom(p []byte) (int, net.Addr, error) {
	c.mu.RLock()
	deadline := c.readDead
	c.mu.RUnlock()

	var timer *time.Timer
	var timerCh <-chan time.Time
	if !deadline.IsZero() {
		wait := time.Until(deadline)
		if wait <= 0 {
			return 0, nil, os.ErrDeadlineExceeded
		}
		timer = time.NewTimer(wait)
		defer timer.Stop()
		timerCh = timer.C
	}

	select {
	case pkt := <-c.pqCh:
		n := copy(p, pkt.payload)
		return n, pkt.from, nil
	case <-c.closedCh:
		return 0, nil, net.ErrClosed
	case <-timerCh:
		return 0, nil, os.ErrDeadlineExceeded
	}
}

func (c *relayPacketConn) WriteTo(p []byte, addr net.Addr) (int, error) {
	if addr == nil {
		return 0, errors.New("relay packet conn: nil destination address")
	}
	c.mu.RLock()
	dstPub, ok := c.addrToKey[addr.String()]
	c.mu.RUnlock()
	if !ok {
		return 0, errors.New("relay packet conn: unknown peer address")
	}
	if err := c.client.Forward(dstPub, p); err != nil {
		return 0, err
	}
	return len(p), nil
}

func (c *relayPacketConn) Close() error {
	c.closeOnce.Do(func() {
		close(c.closedCh)
	})
	return nil
}

func (c *relayPacketConn) LocalAddr() net.Addr {
	return c.localAddr
}

func (c *relayPacketConn) SetDeadline(t time.Time) error {
	return c.SetReadDeadline(t)
}

func (c *relayPacketConn) SetReadDeadline(t time.Time) error {
	c.mu.Lock()
	c.readDead = t
	c.mu.Unlock()
	return nil
}

func (c *relayPacketConn) SetWriteDeadline(time.Time) error {
	return nil
}

func sealWithPSK(
	psk [pqpsk.PSKSize]byte,
	senderPub, receiverPub [keytable.WGKeySize]byte,
	srcIP, dstIP uint32,
	plaintext []byte,
) ([]byte, error) {
	block, err := aes.NewCipher(psk[:])
	if err != nil {
		return nil, err
	}
	aead, err := cipher.NewGCM(block)
	if err != nil {
		return nil, err
	}
	nonce := make([]byte, aead.NonceSize())
	if _, err := rand.Read(nonce); err != nil {
		return nil, err
	}
	aad := make([]byte, 2*keytable.WGKeySize+8)
	copy(aad[0:keytable.WGKeySize], senderPub[:])
	copy(aad[keytable.WGKeySize:2*keytable.WGKeySize], receiverPub[:])
	binary.BigEndian.PutUint32(aad[2*keytable.WGKeySize:2*keytable.WGKeySize+4], srcIP)
	binary.BigEndian.PutUint32(aad[2*keytable.WGKeySize+4:2*keytable.WGKeySize+8], dstIP)
	return aead.Seal(nonce, nonce, plaintext, aad), nil
}

func openWithPSK(
	psk [pqpsk.PSKSize]byte,
	senderPub, receiverPub [keytable.WGKeySize]byte,
	srcIP, dstIP uint32,
	opaque []byte,
) ([]byte, error) {
	block, err := aes.NewCipher(psk[:])
	if err != nil {
		return nil, err
	}
	aead, err := cipher.NewGCM(block)
	if err != nil {
		return nil, err
	}
	if len(opaque) < aead.NonceSize() {
		return nil, errors.New("ciphertext shorter than AEAD nonce")
	}
	aad := make([]byte, 2*keytable.WGKeySize+8)
	copy(aad[0:keytable.WGKeySize], senderPub[:])
	copy(aad[keytable.WGKeySize:2*keytable.WGKeySize], receiverPub[:])
	binary.BigEndian.PutUint32(aad[2*keytable.WGKeySize:2*keytable.WGKeySize+4], srcIP)
	binary.BigEndian.PutUint32(aad[2*keytable.WGKeySize+4:2*keytable.WGKeySize+8], dstIP)
	return aead.Open(nil, opaque[:aead.NonceSize()], opaque[aead.NonceSize():], aad)
}

func TestTwoNodeLiveUDPBlindRelayAndPQPSK(t *testing.T) {
	t.Parallel()

	ctx, cancel := context.WithTimeout(t.Context(), 15*time.Second)
	defer cancel()

	const (
		leaseTTL       = 30 * time.Minute
		rotateInterval = 10 * time.Second
	)
	tmpDir := t.TempDir()
	clk := &fullStackClock{now: time.Unix(1_700_000_000, 0).UTC()}

	signerPath := filepath.Join(tmpDir, "coord-signer-v1.json")
	signer, err := keytable.GenerateSignerV1("coord-blind-relay-v1")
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

	// Real SQLiteStore + coord/server serving Coordination and IPAllocation.
	coord := &restartableSQLiteCoord{
		t:          t,
		dbPath:     filepath.Join(tmpDir, "coord-blind-relay.db"),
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
	ipAllocClient := rcnpb.NewIPAllocationClient(grpcConn)

	// Real blind relay on loopback UDP protected by a live KeyTableFilter streaming from coord.
	relayFilter, err := relay.NewKeyTableFilter(verifier, clk.Now)
	if err != nil {
		t.Fatalf("relay.NewKeyTableFilter() error: %v", err)
	}
	relaySrv, err := relay.NewServer(relay.Config{
		PeerTTL:   2 * time.Minute,
		AllowPeer: relayFilter.AllowPeer,
		Now:       clk.Now,
	})
	if err != nil {
		t.Fatalf("relay.NewServer() error: %v", err)
	}
	relayUDP, err := net.ListenPacket("udp4", "127.0.0.1:0")
	if err != nil {
		t.Fatalf("ListenPacket(relay) error: %v", err)
	}
	t.Cleanup(func() {
		if closeErr := relayUDP.Close(); closeErr != nil && !errors.Is(closeErr, net.ErrClosed) {
			t.Errorf("relayUDP.Close() error: %v", closeErr)
		}
	})

	relayCtx, cancelRelay := context.WithCancel(ctx)
	var relayWG sync.WaitGroup
	relayWG.Add(2)
	go func() {
		defer relayWG.Done()
		_ = relayFilter.Watch(relayCtx, coordClient) // Exits with context.Canceled on cancelRelay.
	}()
	go func() {
		defer relayWG.Done()
		_ = relaySrv.Serve(relayCtx, relayUDP) // Exits with context.Canceled on cancelRelay.
	}()
	t.Cleanup(func() {
		cancelRelay()
		relayWG.Wait()
	})
	relayAddr := relayUDP.LocalAddr().String()

	// Virtual overlay resolver: forces all pqdaemon packets through the blind relay
	// (no direct peer-to-peer UDP path exists).
	overlayResolver := func(peer *rcnpb.PeerRecord) string {
		if peer == nil || peer.MgmtIp == nil || peer.MgmtIp.Address == 0 {
			return ""
		}
		return net.JoinHostPort(keytable.FormatIPv4(peer.MgmtIp.Address), strconv.FormatUint(uint64(pqdaemon.DefaultPeerUDPPort), 10))
	}

	type relayedEndpoint struct {
		mgmtIP      uint32
		wgPub       [keytable.WGKeySize]byte
		mlkemKP     *pqpsk.KeyPair
		backend     *wireguard.MemoryBackend
		syncer      *syncer.Syncer
		daemon      *pqdaemon.Daemon
		relayClient *relay.Client
		relayConn   *relayPacketConn
	}

	startRelayedEndpoint := func(name string, mgmtIP uint32) *relayedEndpoint {
		t.Helper()

		database, err := db.New(filepath.Join(tmpDir, "endpoint-"+name+".db"))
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

		rClient, err := relay.Dial(relayAddr, wgPub)
		if err != nil {
			t.Fatalf("relay.Dial(%s) error: %v", name, err)
		}
		t.Cleanup(func() {
			if closeErr := rClient.Close(); closeErr != nil && !errors.Is(closeErr, net.ErrClosed) {
				t.Errorf("relayClient(%s).Close() error: %v", name, closeErr)
			}
		})
		rConn := newRelayPacketConn(rClient, mgmtIP)
		t.Cleanup(func() {
			if closeErr := rConn.Close(); closeErr != nil {
				t.Errorf("relayConn(%s).Close() error: %v", name, closeErr)
			}
		})

		var (
			s   *syncer.Syncer
			pqd *pqdaemon.Daemon
		)
		pqd, err = pqdaemon.New(pqdaemon.Config{
			SelfWGPub:                    wgPub,
			AllowInsecureUnauthenticated: true,
			SelfMLKEM:                    mlkemKP,
			RotateInterval:               rotateInterval,
			Now:                          clk.Now,
			AddrResolver:                 overlayResolver,
			OnPSKUpdated: func(peerWGPub [32]byte, psk [32]byte) {
				// Best-effort sync; SetPeerPSK fails closed on revoked/expired peers.
				_ = s.SetPeerPSK(peerWGPub, psk)
			},
		})
		if err != nil {
			t.Fatalf("pqdaemon.New(%s) error: %v", name, err)
		}
		s, err = syncer.New(syncer.Config{
			Client:           coordClient,
			Verifier:         verifier,
			Backend:          backend,
			DB:               database,
			SelfPubKey:       wgPub,
			Now:              clk.Now,
			WatchdogInterval: 20 * time.Millisecond,
			OnKeyTableApplied: func(kt *rcnpb.KeyTable) {
				rConn.updatePeers(kt)
				// KeyTable already validated by syncer.
				_ = pqd.UpdateKeyTable(kt)
			},
			OnLeaseExpired: func() {
				pqd.PurgeAll()
			},
		})
		if err != nil {
			t.Fatalf("syncer.New(%s) error: %v", name, err)
		}

		epCtx, epCancel := context.WithCancel(ctx)
		var epWG sync.WaitGroup
		epWG.Add(3)
		go func() {
			defer epWG.Done()
			rConn.pump(epCtx)
		}()
		go func() {
			defer epWG.Done()
			_ = s.Run(epCtx) // Exits with context.Canceled on epCancel.
		}()
		go func() {
			defer epWG.Done()
			_ = pqd.Serve(epCtx, rConn) // Exits with context.Canceled on epCancel.
		}()
		t.Cleanup(func() {
			epCancel()
			// relayPacketConn.Close only closes closedCh and always returns nil.
			_ = rConn.Close()
			epWG.Wait()
		})

		return &relayedEndpoint{
			mgmtIP:      mgmtIP,
			wgPub:       wgPub,
			mlkemKP:     mlkemKP,
			backend:     backend,
			syncer:      s,
			daemon:      pqd,
			relayClient: rClient,
			relayConn:   rConn,
		}
	}

	mgmtA := keytable.IPv4(10, 253, 40, 1)
	mgmtB := keytable.IPv4(10, 253, 40, 2)
	epA := startRelayedEndpoint("relay-a", mgmtA)
	epB := startRelayedEndpoint("relay-b", mgmtB)

	// Enroll both nodes with NO direct underlay endpoints (symmetric NAT scenario)
	// and register their in-person ML-KEM-1024 commitments + encapsulation keys.
	if _, err := coord.Store().EnrollNode(1, epA.wgPub, mgmtA, nil, "us-east"); err != nil {
		t.Fatalf("EnrollNode(A) error: %v", err)
	}
	if _, err := coord.Store().SetMLKEMCommitment(1, epA.mlkemKP.CommitmentSHA256()); err != nil {
		t.Fatalf("SetMLKEMCommitment(A) error: %v", err)
	}
	if _, err := coord.Store().EnrollNode(2, epB.wgPub, mgmtB, nil, "us-east"); err != nil {
		t.Fatalf("EnrollNode(B) error: %v", err)
	}
	if _, err := coord.Store().SetMLKEMCommitment(2, epB.mlkemKP.CommitmentSHA256()); err != nil {
		t.Fatalf("SetMLKEMCommitment(B) error: %v", err)
	}
	if _, err := coordClient.RegisterMLKEMKey(mockmesh.WithNodeAuth(ctx, 1), &rcnpb.RegisterMLKEMKeyRequest{
		MlkemPublicKey: epA.mlkemKP.EncapsulationKeyBytes(),
	}); err != nil {
		t.Fatalf("RegisterMLKEMKey(A) error: %v", err)
	}
	if _, err := coordClient.RegisterMLKEMKey(mockmesh.WithNodeAuth(ctx, 2), &rcnpb.RegisterMLKEMKeyRequest{
		MlkemPublicKey: epB.mlkemKP.EncapsulationKeyBytes(),
	}); err != nil {
		t.Fatalf("RegisterMLKEMKey(B) error: %v", err)
	}
	// Exercise IPAllocation on the same coord server (epoch 7).
	allocResp, err := ipAllocClient.Request(mockmesh.WithNodeAuth(ctx, 1), &rcnpb.Nothing{})
	if err != nil {
		t.Fatalf("IPAllocation.Request(A) error: %v", err)
	}
	clientIPA := allocResp.GetAllocation().GetAddress()
	if clientIPA == 0 {
		t.Fatal("IPAllocation.Request(A) returned zero IP")
	}

	if err := relayFilter.WaitForEpoch(ctx, 7); err != nil {
		t.Fatalf("relayFilter.WaitForEpoch(7) error: %v", err)
	}
	if err := epA.syncer.WaitForEpoch(ctx, 7); err != nil {
		t.Fatalf("epA.syncer.WaitForEpoch(7) error: %v", err)
	}
	if err := epB.syncer.WaitForEpoch(ctx, 7); err != nil {
		t.Fatalf("epB.syncer.WaitForEpoch(7) error: %v", err)
	}

	// Register both symmetric-NAT endpoints with the real UDP blind relay.
	if err := epA.relayClient.Register(); err != nil {
		t.Fatalf("epA.relayClient.Register() error: %v", err)
	}
	if err := epB.relayClient.Register(); err != nil {
		t.Fatalf("epB.relayClient.Register() error: %v", err)
	}
	regDeadline := time.Now().Add(3 * time.Second)
	for relaySrv.ActivePeers() < 2 && time.Now().Before(regDeadline) {
		time.Sleep(5 * time.Millisecond)
	}
	if got := relaySrv.ActivePeers(); got != 2 {
		t.Fatalf("relaySrv.ActivePeers() = %d, want 2", got)
	}

	// Drive the initial ML-KEM-1024 handshake deterministically now that both
	// peers have synced epoch 7 and registered on the blind relay; because
	// rotateInterval >= 1s enables staggered rotation with clk pinned, this
	// avoids waiting on random stagger delays or rotating mid-AEAD check.
	epA.daemon.RotateOnce(epA.relayConn)
	epB.daemon.RotateOnce(epB.relayConn)

	// 1. Both nodes automatically derive identical non-zero 32-byte ML-KEM-1024
	// WireGuard PresharedKeys purely through the blind relay and install them
	// into wireguard.MemoryBackend.
	var psk [pqpsk.PSKSize]byte
	pskDeadline := time.Now().Add(5 * time.Second)
	for time.Now().Before(pskDeadline) {
		peerBOnA, okA := epA.backend.PeerByKey(epB.wgPub)
		peerAOnB, okB := epB.backend.PeerByKey(epA.wgPub)
		if okA && okB && peerBOnA.HasPresharedKey() && peerBOnA.PresharedKey == peerAOnB.PresharedKey {
			psk = peerBOnA.PresharedKey
			break
		}
		time.Sleep(10 * time.Millisecond)
	}
	if psk == ([pqpsk.PSKSize]byte{}) {
		t.Fatal("timed out waiting for matching ML-KEM-1024 PresharedKey through blind relay")
	}

	// 2. Exchange AEAD-encrypted payloads end-to-end through the real UDP blind
	// relay using the negotiated ML-KEM-1024 PSK, asserting verbatim delivery,
	// relay.Stats().ForwardedPackets >= 4, and CoordDataPackets == 0.
	plainAB := []byte("retro-apple2-bbs-frame-over-blind-relay")
	opaqueAB, err := sealWithPSK(psk, epA.wgPub, epB.wgPub, clientIPA, mgmtB, plainAB)
	if err != nil {
		t.Fatalf("sealWithPSK(A->B) error: %v", err)
	}
	if err := epA.relayClient.Forward(epB.wgPub, opaqueAB); err != nil {
		t.Fatalf("epA.relayClient.Forward(A->B) error: %v", err)
	}
	select {
	case got := <-epB.relayConn.dataCh:
		if got.sender != epA.wgPub {
			t.Fatalf("Node B received data from unexpected sender")
		}
		if !bytes.Equal(got.payload, opaqueAB) {
			t.Fatal("blind relay mutated opaque AEAD payload A->B")
		}
		peerAOnB, ok := epB.backend.PeerByKey(epA.wgPub)
		if !ok {
			t.Fatal("epB.backend missing Node A")
		}
		decrypted, openErr := openWithPSK(peerAOnB.PresharedKey, epA.wgPub, epB.wgPub, clientIPA, mgmtB, got.payload)
		if openErr != nil {
			t.Fatalf("openWithPSK(A->B) error: %v", openErr)
		}
		if !bytes.Equal(decrypted, plainAB) {
			t.Fatalf("decrypted A->B = %q, want %q", decrypted, plainAB)
		}
	case <-time.After(3 * time.Second):
		t.Fatal("timed out waiting for AEAD payload A->B through blind relay")
	}

	plainBA := []byte("retro-amiga-bbs-reply-over-blind-relay")
	peerAOnB, ok := epB.backend.PeerByKey(epA.wgPub)
	if !ok {
		t.Fatal("epB.backend missing Node A before reply")
	}
	opaqueBA, err := sealWithPSK(peerAOnB.PresharedKey, epB.wgPub, epA.wgPub, mgmtB, clientIPA, plainBA)
	if err != nil {
		t.Fatalf("sealWithPSK(B->A) error: %v", err)
	}
	if err := epB.relayClient.Forward(epA.wgPub, opaqueBA); err != nil {
		t.Fatalf("epB.relayClient.Forward(B->A) error: %v", err)
	}
	select {
	case got := <-epA.relayConn.dataCh:
		if got.sender != epB.wgPub {
			t.Fatalf("Node A received data from unexpected sender")
		}
		if !bytes.Equal(got.payload, opaqueBA) {
			t.Fatal("blind relay mutated opaque AEAD payload B->A")
		}
		peerBOnA, ok := epA.backend.PeerByKey(epB.wgPub)
		if !ok {
			t.Fatal("epA.backend missing Node B")
		}
		decrypted, openErr := openWithPSK(peerBOnA.PresharedKey, epB.wgPub, epA.wgPub, mgmtB, clientIPA, got.payload)
		if openErr != nil {
			t.Fatalf("openWithPSK(B->A) error: %v", openErr)
		}
		if !bytes.Equal(decrypted, plainBA) {
			t.Fatalf("decrypted B->A = %q, want %q", decrypted, plainBA)
		}
	case <-time.After(3 * time.Second):
		t.Fatal("timed out waiting for AEAD payload B->A through blind relay")
	}

	relayStats := relaySrv.Stats()
	if relayStats.ForwardedPackets < 4 {
		t.Errorf("relay.Stats().ForwardedPackets = %d, want >= 4", relayStats.ForwardedPackets)
	}
	// Coordination server only handles gRPC control plane; verify via the real
	// gRPC traffic monitor and transport counters that control-plane RPCs were
	// served while zero data-plane traffic transited coord.
	rpcStats := coord.RPCStats()
	if rpcStats.ControlPlaneRPCs == 0 {
		t.Error("coord.RPCStats().ControlPlaneRPCs = 0, want > 0")
	}
	if rpcStats.NonControlPlaneRPCs != 0 {
		t.Errorf("coord.RPCStats().NonControlPlaneRPCs = %d, want 0", rpcStats.NonControlPlaneRPCs)
	}
	transportStats := coord.Transport().Stats()
	if transportStats.CoordDataPackets != 0 {
		t.Errorf("coord.Transport().Stats().CoordDataPackets = %d, want 0", transportStats.CoordDataPackets)
	}

	// 3. Revoke Node A on coord -> blind relay's KeyTableFilter syncs and drops
	// Node A's subsequent relay frames at the relay edge (DroppedUnauthorized > 0),
	// while Node B's Syncer simultaneously removes Node A and zeroes its PSK.
	if _, err := coord.Store().RevokeNode(1); err != nil {
		t.Fatalf("RevokeNode(A) error: %v", err)
	}
	if err := relayFilter.WaitForEpoch(ctx, 8); err != nil {
		t.Fatalf("relayFilter.WaitForEpoch(8) error: %v", err)
	}
	if err := epB.syncer.WaitForEpoch(ctx, 8); err != nil {
		t.Fatalf("epB.syncer.WaitForEpoch(8) error: %v", err)
	}

	if relayFilter.AllowPeer(epA.wgPub) {
		t.Fatal("relayFilter still allows revoked Node A")
	}
	if !relayFilter.AllowPeer(epB.wgPub) {
		t.Fatal("relayFilter unexpectedly rejected active Node B")
	}

	// Drain any pre-revocation data packets, then send from revoked Node A.
	for len(epB.relayConn.dataCh) > 0 {
		<-epB.relayConn.dataCh
	}
	beforeUnauth := relaySrv.Stats().DroppedUnauthorized
	if err := epA.relayClient.Forward(epB.wgPub, []byte("post-revocation-node-a-frame")); err != nil {
		t.Fatalf("epA.relayClient.Forward(revoked) error: %v", err)
	}

	dropDeadline := time.Now().Add(3 * time.Second)
	for relaySrv.Stats().DroppedUnauthorized <= beforeUnauth && time.Now().Before(dropDeadline) {
		time.Sleep(5 * time.Millisecond)
	}
	if got := relaySrv.Stats().DroppedUnauthorized; got <= beforeUnauth {
		t.Fatalf("relay.Stats().DroppedUnauthorized = %d, want > %d", got, beforeUnauth)
	}

	select {
	case leaked := <-epB.relayConn.dataCh:
		t.Fatalf("Node B unexpectedly received %d bytes from revoked Node A through blind relay", len(leaked.payload))
	case <-time.After(100 * time.Millisecond):
	}

	if _, ok := epB.backend.PeerByKey(epA.wgPub); ok {
		t.Fatal("epB.backend still contains revoked Node A")
	}
	if _, ok := epB.daemon.PSK(epA.wgPub); ok {
		t.Fatal("epB.daemon still holds PSK for revoked Node A")
	}
	if got := epB.daemon.PSKCount(); got != 0 {
		t.Errorf("epB.daemon.PSKCount() = %d, want 0", got)
	}
	if got := epB.syncer.Status().PSKPeerCount; got != 0 {
		t.Errorf("epB.syncer.Status().PSKPeerCount = %d, want 0", got)
	}
}

func TestTwoNodeSplitHorizonDNSDelegation(t *testing.T) {
	t.Parallel()

	ctx, cancel := context.WithTimeout(t.Context(), 10*time.Second)
	defer cancel()

	startDNS := func(name string, cfg rcndns.Config) (*rcndns.Server, string, func()) {
		t.Helper()
		pc, err := net.ListenPacket("udp4", "127.0.0.1:0")
		if err != nil {
			t.Fatalf("ListenPacket(%s) error: %v", name, err)
		}
		srv := rcndns.NewServer(cfg)
		srvCtx, srvCancel := context.WithCancel(ctx)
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
				if closeErr := pc.Close(); closeErr != nil && !errors.Is(closeErr, net.ErrClosed) {
					t.Errorf("%s UDP close error: %v", name, closeErr)
				}
				wg.Wait()
			})
		}
		t.Cleanup(stop)
		return srv, pc.LocalAddr().String(), stop
	}

	// 1. Central RCN DNS authoritative for i.retrocomp.network.
	centralZone := rcndns.NewCentralRCNZone()
	centralSrv, centralAddr, _ := startDNS("central-dns", rcndns.Config{
		Zone:           centralZone,
		ForwardTimeout: 250 * time.Millisecond,
	})

	// 2. Node B's Endpoint DNS authoritative for bob.user.i.retrocomp.network.,
	// forwarding non-local queries upstream to central DNS.
	bobZone := rcndns.NewZoneStore("bob.user.i.retrocomp.network.")
	bobZone.SetRecords("crystaldragon.bob.user.i.retrocomp.network.", rcndns.TypeA, []rcndns.Record{
		rcndns.ARecord("crystaldragon.bob.user.i.retrocomp.network.", 60, keytable.IPv4(10, 128, 0, 2)),
	})
	_, bobDNSAddr, stopBobDNS := startDNS("node-b-dns", rcndns.Config{
		Zone:           bobZone,
		UpstreamAddr:   centralAddr,
		ForwardTimeout: 500 * time.Millisecond,
	})

	// 3. Node A's Endpoint DNS authoritative for alice.user.i.retrocomp.network.,
	// forwarding non-local queries upstream to central DNS.
	aliceZone := rcndns.NewZoneStore("alice.user.i.retrocomp.network.")
	aliceZone.SetRecords("apple2.alice.user.i.retrocomp.network.", rcndns.TypeA, []rcndns.Record{
		rcndns.ARecord("apple2.alice.user.i.retrocomp.network.", 60, keytable.IPv4(10, 128, 0, 1)),
	})
	aliceSrv, aliceDNSAddr, _ := startDNS("node-a-dns", rcndns.Config{
		Zone:           aliceZone,
		UpstreamAddr:   centralAddr,
		ForwardTimeout: 500 * time.Millisecond,
	})

	// Delegate bob.user.i.retrocomp.network. on central DNS to Node B's UDP address.
	centralZone.SetDelegation(rcndns.Delegation{
		Zone:           "bob.user.i.retrocomp.network.",
		NameserverAddr: bobDNSAddr,
		NameserverHost: "ns.bob.user.i.retrocomp.network.",
		GlueIP:         keytable.IPv4(10, 253, 0, 2),
	})

	// Verify 1: Querying Node A's DNS for mgmt.svc.i.retrocomp.network. forwards
	// to central DNS and returns 10.254.254.254.
	ips, rcode, err := rcndns.QueryA(ctx, aliceDNSAddr, "mgmt.svc.i.retrocomp.network.")
	if err != nil {
		t.Fatalf("QueryA(Node A -> mgmt) error: %v", err)
	}
	if rcode != rcndns.RcodeNoError || !slices.Equal(ips, []uint32{keytable.RPCServerIP}) {
		t.Fatalf("QueryA(Node A -> mgmt) = (%v, %d), want ([%s], NOERROR)", ips, rcode, keytable.FormatIPv4(keytable.RPCServerIP))
	}

	// Verify 2: Querying Node A's DNS for crystaldragon.bob.user.i.retrocomp.network.
	// forwards to central DNS -> delegates to Node B's DNS -> returns 10.128.0.2.
	ips, rcode, err = rcndns.QueryA(ctx, aliceDNSAddr, "crystaldragon.bob.user.i.retrocomp.network.")
	if err != nil {
		t.Fatalf("QueryA(Node A -> crystaldragon.bob) error: %v", err)
	}
	if rcode != rcndns.RcodeNoError || !slices.Equal(ips, []uint32{keytable.IPv4(10, 128, 0, 2)}) {
		t.Fatalf("QueryA(Node A -> crystaldragon.bob) = (%v, %d), want ([10.128.0.2], NOERROR)", ips, rcode)
	}

	// Verify 3: Shutting down Node B's DNS causes Node A's query for
	// crystaldragon.bob.user.i.retrocomp.network. to fail fast with SERVFAIL.
	stopBobDNS()

	start := time.Now()
	ips, rcode, err = rcndns.QueryA(ctx, aliceDNSAddr, "crystaldragon.bob.user.i.retrocomp.network.")
	elapsed := time.Since(start)
	if err != nil {
		t.Fatalf("QueryA(Node A -> offline bob) error: %v", err)
	}
	if rcode != rcndns.RcodeServFail || len(ips) != 0 {
		t.Fatalf("QueryA(Node A -> offline bob) = (%v, %d), want (nil, SERVFAIL)", ips, rcode)
	}
	if elapsed > time.Second {
		t.Errorf("QueryA(Node A -> offline bob) took %v, want fast SERVFAIL (< 1s)", elapsed)
	}

	if st := centralSrv.Stats(); st.DelegatedForwards != 2 || st.DelegationFailures != 1 {
		t.Errorf("centralSrv.Stats() = %+v, want DelegatedForwards=2 DelegationFailures=1", st)
	}
	if st := aliceSrv.Stats(); st.UpstreamForwards != 3 {
		t.Errorf("aliceSrv.Stats() = %+v, want UpstreamForwards=3", st)
	}
}

func TestTwoNodeAutomaticSTUNAndRelayFallbackPQPSK(t *testing.T) {
	t.Parallel()

	ctx, cancel := context.WithTimeout(t.Context(), 15*time.Second)
	defer cancel()

	const (
		leaseTTL       = 30 * time.Minute
		rotateInterval = 250 * time.Millisecond
	)
	tmpDir := t.TempDir()
	clk := &fullStackClock{now: time.Unix(1_700_000_000, 0).UTC()}

	signerPath := filepath.Join(tmpDir, "coord-signer-v1.json")
	signer, err := keytable.GenerateSignerV1("coord-stun-relay-v1")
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

	// 1. Real SQLiteStore + coord/server over bufconn.
	coord := &restartableSQLiteCoord{
		t:          t,
		dbPath:     filepath.Join(tmpDir, "coord-stun-relay.db"),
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

	// 2. Real STUN server on loopback UDP.
	stunPC, err := net.ListenPacket("udp4", "127.0.0.1:0")
	if err != nil {
		t.Fatalf("ListenPacket(stun) error: %v", err)
	}
	stunUDP, ok := stunPC.(*net.UDPConn)
	if !ok {
		_ = stunPC.Close() // Non-UDP listener cannot serve STUN.
		t.Fatal("ListenPacket(stun) did not return *net.UDPConn")
	}
	stunSrv := stun.NewServer()

	// 3. Real blind relay server on loopback UDP protected by live KeyTableFilter.
	relayFilter, err := relay.NewKeyTableFilter(verifier, clk.Now)
	if err != nil {
		_ = stunUDP.Close()
		t.Fatalf("relay.NewKeyTableFilter() error: %v", err)
	}
	relaySrv, err := relay.NewServer(relay.Config{
		PeerTTL:   2 * time.Minute,
		AllowPeer: relayFilter.AllowPeer,
		Now:       clk.Now,
	})
	if err != nil {
		_ = stunUDP.Close()
		t.Fatalf("relay.NewServer() error: %v", err)
	}
	relayUDP, err := net.ListenPacket("udp4", "127.0.0.1:0")
	if err != nil {
		_ = stunUDP.Close()
		t.Fatalf("ListenPacket(relay) error: %v", err)
	}

	infraCtx, cancelInfra := context.WithCancel(ctx)
	var infraWG sync.WaitGroup
	infraWG.Add(3)
	go func() {
		defer infraWG.Done()
		_ = stunSrv.Serve(infraCtx, stunUDP) // Exits cleanly on cancelInfra.
	}()
	go func() {
		defer infraWG.Done()
		_ = relayFilter.Watch(infraCtx, coordClient) // Exits cleanly on cancelInfra.
	}()
	go func() {
		defer infraWG.Done()
		_ = relaySrv.Serve(infraCtx, relayUDP) // Exits cleanly on cancelInfra.
	}()
	t.Cleanup(func() {
		cancelInfra()
		if closeErr := stunUDP.Close(); closeErr != nil && !errors.Is(closeErr, net.ErrClosed) {
			t.Errorf("stunUDP.Close() error: %v", closeErr)
		}
		if closeErr := relayUDP.Close(); closeErr != nil && !errors.Is(closeErr, net.ErrClosed) {
			t.Errorf("relayUDP.Close() error: %v", closeErr)
		}
		infraWG.Wait()
	})

	stunAddr := stunUDP.LocalAddr().String()
	relayAddr := relayUDP.LocalAddr().String()

	type autoTraversalEndpoint struct {
		nodeID        uint64
		wgPub         [keytable.WGKeySize]byte
		mlkemKP       *pqpsk.KeyPair
		backend       *wireguard.MemoryBackend
		syncer        *syncer.Syncer
		daemon        *pqdaemon.Daemon
		stunRefresher *traversal.STUNRefresher
		relayFallback *traversal.RelayFallback
		blockedSends  atomic.Uint64
	}

	createEndpoint := func(name string, nodeID uint64) *autoTraversalEndpoint {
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

		publicUnderlayIP := netip.MustParseAddr("198.51.100.1")
		loopbackIPv4 := netip.MustParseAddr("127.0.0.1")
		stunRef, err := traversal.NewSTUNRefresher(traversal.STUNConfig{
			STUNAddr:    stunAddr,
			CoordClient: coordClient,
			Interval:    time.Minute,
			Timeout:     3 * time.Second,
			DiscoverFn: func(probeCtx context.Context, addr string) (netip.AddrPort, error) {
				discovered, discErr := stun.DiscoverUnderlay(probeCtx, addr)
				if discErr != nil {
					return netip.AddrPort{}, discErr
				}
				if discovered.Addr().Unmap() != loopbackIPv4 || discovered.Port() == 0 {
					return netip.AddrPort{}, fmt.Errorf("local STUN server returned %s, want 127.0.0.1:<port>", discovered)
				}
				// Map the local loopback source IP observed by the in-process STUN
				// server to a public TEST-NET-2 IP while preserving the real STUN
				// protocol exchange and STUNRefresher's production loopback rejection.
				return netip.AddrPortFrom(publicUnderlayIP, discovered.Port()), nil
			},
		})
		if err != nil {
			t.Fatalf("NewSTUNRefresher(%s) error: %v", name, err)
		}

		rf, err := traversal.NewRelayFallback(traversal.RelayConfig{
			RelayAddr:           relayAddr,
			SelfWGPub:           wgPub,
			KeepaliveInterval:   500 * time.Millisecond,
			DirectFailThreshold: 2,
		})
		if err != nil {
			t.Fatalf("NewRelayFallback(%s) error: %v", name, err)
		}

		ep := &autoTraversalEndpoint{
			nodeID:        nodeID,
			wgPub:         wgPub,
			mlkemKP:       mlkemKP,
			backend:       backend,
			stunRefresher: stunRef,
			relayFallback: rf,
		}

		var (
			s   *syncer.Syncer
			pqd *pqdaemon.Daemon
		)
		pqd, err = pqdaemon.New(pqdaemon.Config{
			SelfWGPub:                    wgPub,
			AllowInsecureUnauthenticated: true,
			SelfMLKEM:                    mlkemKP,
			RotateInterval:               rotateInterval,
			SendPacket: func(peerWGPub [32]byte, directAddr string, pkt []byte) error {
				// Simulate symmetric NAT blocking direct peer-to-peer UDP sends.
				blockedDirect := func(string, []byte) error {
					ep.blockedSends.Add(1)
					return errors.New("simulated symmetric NAT: direct UDP blocked")
				}
				_, sendErr := rf.SendToPeer(peerWGPub, directAddr, blockedDirect, pkt)
				return sendErr
			},
			OnPSKUpdated: func(peerWGPub [32]byte, psk [32]byte) {
				// Best-effort sync; SetPeerPSK fails closed on revoked/expired peers.
				_ = s.SetPeerPSK(peerWGPub, psk)
			},
		})
		if err != nil {
			t.Fatalf("pqdaemon.New(%s) error: %v", name, err)
		}

		s, err = syncer.New(syncer.Config{
			Client:           coordClient,
			Verifier:         verifier,
			Backend:          backend,
			DB:               database,
			SelfPubKey:       wgPub,
			Now:              clk.Now,
			WatchdogInterval: 20 * time.Millisecond,
			OnKeyTableApplied: func(kt *rcnpb.KeyTable) {
				// KeyTable already validated by syncer.
				_ = pqd.UpdateKeyTable(kt)
			},
			OnLeaseExpired: func() {
				pqd.PurgeAll()
			},
		})
		if err != nil {
			t.Fatalf("syncer.New(%s) error: %v", name, err)
		}

		ep.daemon = pqd
		ep.syncer = s
		return ep
	}

	epA := createEndpoint("node-a", 1)
	epB := createEndpoint("node-b", 2)

	// 4. Enroll both nodes into coord with ML-KEM-1024 commitments and public keys (epochs 1..6).
	mgmtA := keytable.IPv4(10, 253, 50, 1)
	mgmtB := keytable.IPv4(10, 253, 50, 2)
	if _, err := coord.Store().EnrollNode(1, epA.wgPub, mgmtA, nil, "us-east"); err != nil {
		t.Fatalf("EnrollNode(A) error: %v", err)
	}
	if _, err := coord.Store().SetMLKEMCommitment(1, epA.mlkemKP.CommitmentSHA256()); err != nil {
		t.Fatalf("SetMLKEMCommitment(A) error: %v", err)
	}
	if _, err := coord.Store().EnrollNode(2, epB.wgPub, mgmtB, nil, "us-east"); err != nil {
		t.Fatalf("EnrollNode(B) error: %v", err)
	}
	if _, err := coord.Store().SetMLKEMCommitment(2, epB.mlkemKP.CommitmentSHA256()); err != nil {
		t.Fatalf("SetMLKEMCommitment(B) error: %v", err)
	}
	if _, err := coordClient.RegisterMLKEMKey(mockmesh.WithNodeAuth(ctx, 1), &rcnpb.RegisterMLKEMKeyRequest{
		MlkemPublicKey: epA.mlkemKP.EncapsulationKeyBytes(),
	}); err != nil {
		t.Fatalf("RegisterMLKEMKey(A) error: %v", err)
	}
	if _, err := coordClient.RegisterMLKEMKey(mockmesh.WithNodeAuth(ctx, 2), &rcnpb.RegisterMLKEMKeyRequest{
		MlkemPublicKey: epB.mlkemKP.EncapsulationKeyBytes(),
	}); err != nil {
		t.Fatalf("RegisterMLKEMKey(B) error: %v", err)
	}

	// 5. Run live STUNRefresher on both nodes: each discovers its UDP underlay
	// against the real STUN server and publishes UpdateUnderlay to coord (epochs 7..8).
	underlayA, updatedA, err := epA.stunRefresher.RefreshOnce(mockmesh.WithNodeAuth(ctx, epA.nodeID))
	if err != nil || !updatedA {
		t.Fatalf("epA.stunRefresher.RefreshOnce() = (%s, %v, %v), want (valid, true, nil)", underlayA, updatedA, err)
	}
	underlayB, updatedB, err := epB.stunRefresher.RefreshOnce(mockmesh.WithNodeAuth(ctx, epB.nodeID))
	if err != nil || !updatedB {
		t.Fatalf("epB.stunRefresher.RefreshOnce() = (%s, %v, %v), want (valid, true, nil)", underlayB, updatedB, err)
	}
	if !strings.HasPrefix(underlayA.String(), "198.51.100.1:") || !strings.HasPrefix(underlayB.String(), "198.51.100.1:") {
		t.Fatalf("discovered STUN underlays = (%s, %s), want mapped TEST-NET-2 198.51.100.1:<port>", underlayA, underlayB)
	}
	if got := stunSrv.Responses.Load(); got < 2 {
		t.Fatalf("stunSrv.Responses = %d, want >= 2", got)
	}

	// Confirm both discovered STUN underlays are persisted in coord's signed KeyTable.
	skt, err := coordClient.GetKeyTable(ctx, &rcnpb.SyncRequest{LastSeenEpoch: 0})
	if err != nil {
		t.Fatalf("GetKeyTable() error: %v", err)
	}
	kt, err := verifier.VerifySignedKeyTable(skt, clk.Now(), 0)
	if err != nil {
		t.Fatalf("VerifySignedKeyTable() error: %v", err)
	}
	idx, err := keytable.BuildIndex(kt)
	if err != nil {
		t.Fatalf("BuildIndex() error: %v", err)
	}
	recA, okA := idx.ByNode(1)
	recB, okB := idx.ByNode(2)
	if !okA || len(recA.UnderlayEndpoints) != 1 || recA.UnderlayEndpoints[0].Host != underlayA.Addr().String() || recA.UnderlayEndpoints[0].Port != uint32(underlayA.Port()) {
		t.Fatalf("coord KeyTable underlay for Node A = %+v, want %s", recA, underlayA)
	}
	if !okB || len(recB.UnderlayEndpoints) != 1 || recB.UnderlayEndpoints[0].Host != underlayB.Addr().String() || recB.UnderlayEndpoints[0].Port != uint32(underlayB.Port()) {
		t.Fatalf("coord KeyTable underlay for Node B = %+v, want %s", recB, underlayB)
	}

	// Wait for the live relay KeyTableFilter to authorize both enrolled nodes.
	if err := relayFilter.WaitForEpoch(ctx, 8); err != nil {
		t.Fatalf("relayFilter.WaitForEpoch(8) error: %v", err)
	}

	// 6. Connect and register both endpoints on the blind relay before starting
	// Syncer and pqdaemon loops so the initial automatic failover handshake finds
	// both peers already registered on relaySrv.
	if err := epA.relayFallback.Connect(ctx); err != nil {
		t.Fatalf("epA.relayFallback.Connect() error: %v", err)
	}
	if err := epB.relayFallback.Connect(ctx); err != nil {
		t.Fatalf("epB.relayFallback.Connect() error: %v", err)
	}
	regDeadline := time.Now().Add(3 * time.Second)
	for relaySrv.ActivePeers() < 2 && time.Now().Before(regDeadline) {
		time.Sleep(5 * time.Millisecond)
	}
	if got := relaySrv.ActivePeers(); got != 2 {
		t.Fatalf("relaySrv.ActivePeers() = %d, want 2", got)
	}

	startLoops := func(name string, ep *autoTraversalEndpoint) {
		t.Helper()

		pqUDP, listenErr := net.ListenPacket("udp4", "127.0.0.1:0")
		if listenErr != nil {
			t.Fatalf("ListenPacket(pq %s) error: %v", name, listenErr)
		}

		epCtx, epCancel := context.WithCancel(ctx)
		var wg sync.WaitGroup
		wg.Add(3)
		go func() {
			defer wg.Done()
			_ = ep.relayFallback.Run(epCtx, func(_ [32]byte, payload []byte) ([]byte, error) {
				return ep.daemon.HandlePacket(payload, nil)
			})
		}()
		go func() {
			defer wg.Done()
			_ = ep.syncer.Run(epCtx) // Exits with context.Canceled on epCancel.
		}()
		go func() {
			defer wg.Done()
			_ = ep.daemon.Serve(epCtx, pqUDP) // Exits with context.Canceled on epCancel.
		}()
		t.Cleanup(func() {
			epCancel()
			if closeErr := pqUDP.Close(); closeErr != nil && !errors.Is(closeErr, net.ErrClosed) {
				t.Errorf("pqUDP(%s).Close() error: %v", name, closeErr)
			}
			wg.Wait()
		})
	}

	startLoops("node-a", epA)
	startLoops("node-b", epB)

	if err := epA.syncer.WaitForEpoch(ctx, 8); err != nil {
		t.Fatalf("epA.syncer.WaitForEpoch(8) error: %v", err)
	}
	if err := epB.syncer.WaitForEpoch(ctx, 8); err != nil {
		t.Fatalf("epB.syncer.WaitForEpoch(8) error: %v", err)
	}

	// 7. Assert pqdaemon automatically fails over its ML-KEM-1024 handshake onto
	// the live blind relay and both WireGuard MemoryBackends install identical
	// non-zero 32-byte PresharedKeys.
	var psk [pqpsk.PSKSize]byte
	pskDeadline := time.Now().Add(5 * time.Second)
	for time.Now().Before(pskDeadline) {
		peerBOnA, hasA := epA.backend.PeerByKey(epB.wgPub)
		peerAOnB, hasB := epB.backend.PeerByKey(epA.wgPub)
		if hasA && hasB && peerBOnA.HasPresharedKey() && peerBOnA.PresharedKey == peerAOnB.PresharedKey {
			psk = peerBOnA.PresharedKey
			break
		}
		time.Sleep(10 * time.Millisecond)
	}
	if psk == ([pqpsk.PSKSize]byte{}) {
		t.Fatal("timed out waiting for automatic blind-relay fallback ML-KEM-1024 PresharedKey agreement")
	}

	stA := epA.relayFallback.Status()
	stB := epB.relayFallback.Status()
	if !stA.RelayConnected || stA.RelayedPacketsSent == 0 || stA.RelayedPacketsRecv == 0 {
		t.Errorf("epA.relayFallback.Status() = %+v, want RelayConnected=true Sent>0 Recv>0", stA)
	}
	if !stB.RelayConnected || stB.RelayedPacketsSent == 0 || stB.RelayedPacketsRecv == 0 {
		t.Errorf("epB.relayFallback.Status() = %+v, want RelayConnected=true Sent>0 Recv>0", stB)
	}
	if epA.blockedSends.Load()+epB.blockedSends.Load() == 0 {
		t.Error("expected at least one blocked direct UDP attempt triggering automatic blind-relay failover")
	}
	if got := relaySrv.Stats().ForwardedPackets; got < 2 {
		t.Errorf("relaySrv.Stats().ForwardedPackets = %d, want >= 2", got)
	}
}

func TestTwoNodeDynamicDNSDelegationLifecycle(t *testing.T) {
	t.Parallel()

	ctx, cancel := context.WithTimeout(t.Context(), 10*time.Second)
	defer cancel()

	tmpDir := t.TempDir()
	clk := &fullStackClock{now: time.Unix(1_700_000_000, 0).UTC()}

	signerPath := filepath.Join(tmpDir, "coord-signer-v1.json")
	signer, err := keytable.GenerateSignerV1("coord-dynamic-dns-v1")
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

	// 1. Real SQLiteStore + coord/server over bufconn.
	coord := &restartableSQLiteCoord{
		t:          t,
		dbPath:     filepath.Join(tmpDir, "coord-dns-lifecycle.db"),
		signerPath: signerPath,
		leaseTTL:   30 * time.Minute,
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

	startDNS := func(name string, cfg rcndns.Config) (*rcndns.Server, string) {
		t.Helper()
		pc, err := net.ListenPacket("udp4", "127.0.0.1:0")
		if err != nil {
			t.Fatalf("ListenPacket(%s) error: %v", name, err)
		}
		srv := rcndns.NewServer(cfg)
		srvCtx, srvCancel := context.WithCancel(ctx)
		var wg sync.WaitGroup
		wg.Add(1)
		go func() {
			defer wg.Done()
			_ = srv.Serve(srvCtx, pc) // Exits cleanly on srvCancel/Close.
		}()
		t.Cleanup(func() {
			srvCancel()
			if closeErr := pc.Close(); closeErr != nil && !errors.Is(closeErr, net.ErrClosed) {
				t.Errorf("%s UDP close error: %v", name, closeErr)
			}
			wg.Wait()
		})
		return srv, pc.LocalAddr().String()
	}

	// 2. Central pkg/dns.Server with NewCentralRCNZone().
	centralZone := rcndns.NewCentralRCNZone()
	centralSrv, centralAddr := startDNS("central-dns", rcndns.Config{
		Zone:           centralZone,
		ForwardTimeout: 500 * time.Millisecond,
	})

	// 3. Node B's Endpoint DNS authoritative for bob.user.i.retrocomp.network.
	bobZone := rcndns.NewZoneStore("bob.user.i.retrocomp.network.")
	bobZone.SetRecords("crystaldragon.bob.user.i.retrocomp.network.", rcndns.TypeA, []rcndns.Record{
		rcndns.ARecord("crystaldragon.bob.user.i.retrocomp.network.", 60, keytable.IPv4(10, 128, 0, 2)),
	})
	_, bobDNSAddr := startDNS("node-b-dns", rcndns.Config{
		Zone:           bobZone,
		UpstreamAddr:   centralAddr,
		ForwardTimeout: 500 * time.Millisecond,
	})

	// 4. Node A's Endpoint DNS (upstream = central DNS).
	aliceZone := rcndns.NewZoneStore("alice.user.i.retrocomp.network.")
	_, aliceDNSAddr := startDNS("node-a-dns", rcndns.Config{
		Zone:           aliceZone,
		UpstreamAddr:   centralAddr,
		ForwardTimeout: 500 * time.Millisecond,
	})

	// 5. Live coord/dnsync.Syncer watching SQLiteStore and updating centralZone.
	mgmtB := keytable.IPv4(10, 253, 60, 2)
	dnsSyncer, err := dnsync.New(dnsync.Config{
		Store: coord.Store(),
		Zone:  centralZone,
		AddrResolver: func(peer *rcnpb.PeerRecord) string {
			if peer.MgmtIp != nil && peer.MgmtIp.Address == mgmtB {
				return bobDNSAddr
			}
			return ""
		},
	})
	if err != nil {
		t.Fatalf("dnsync.New() error: %v", err)
	}
	syncCtx, cancelSync := context.WithCancel(ctx)
	var syncWG sync.WaitGroup
	syncWG.Add(1)
	go func() {
		defer syncWG.Done()
		_ = dnsSyncer.Run(syncCtx) // Exits cleanly on cancelSync.
	}()
	t.Cleanup(func() {
		cancelSync()
		syncWG.Wait()
	})
	if err := dnsSyncer.WaitForDelegationCount(ctx, 0); err != nil {
		t.Fatalf("WaitForDelegationCount(0) error: %v", err)
	}

	// Step 1: Before bob is enrolled/named, querying crystaldragon.bob.user.i.retrocomp.network.
	// via Node A returns NXDOMAIN.
	ips, rcode, err := rcndns.QueryA(ctx, aliceDNSAddr, "crystaldragon.bob.user.i.retrocomp.network.")
	if err != nil {
		t.Fatalf("QueryA(step 1 before enroll) error: %v", err)
	}
	if rcode != rcndns.RcodeNXDomain || len(ips) != 0 {
		t.Fatalf("QueryA(step 1 before enroll) = (%v, %d), want (nil, NXDOMAIN)", ips, rcode)
	}

	// Step 2: NOC enrolls Node B and assigns username "bob" on SQLiteStore ->
	// dnsync.Syncer automatically pushes bob.user.i.retrocomp.network. to central DNS ->
	// querying crystaldragon.bob.user.i.retrocomp.network. via Node A resolves 10.128.0.2!
	if _, err := coord.Store().EnrollNode(2, testWGKey(82), mgmtB, nil, "us-east"); err != nil {
		t.Fatalf("EnrollNode(Node B) error: %v", err)
	}
	if _, err := coord.Store().SetUsername(2, "bob"); err != nil {
		t.Fatalf("SetUsername(Node B, bob) error: %v", err)
	}

	// Confirm coord/server publishes the verified KeyTable carrying username "bob".
	skt, err := coordClient.GetKeyTable(ctx, &rcnpb.SyncRequest{LastSeenEpoch: 0})
	if err != nil {
		t.Fatalf("GetKeyTable() error: %v", err)
	}
	kt, err := verifier.VerifySignedKeyTable(skt, clk.Now(), 0)
	if err != nil {
		t.Fatalf("VerifySignedKeyTable() error: %v", err)
	}
	if len(kt.Peers) != 1 || kt.Peers[0].Username != "bob" {
		t.Fatalf("coord KeyTable peers = %+v, want Node B with username bob", kt.Peers)
	}

	if err := dnsSyncer.WaitForZone(ctx, "bob.user.i.retrocomp.network.", true); err != nil {
		t.Fatalf("WaitForZone(bob, true) error: %v", err)
	}
	ips, rcode, err = rcndns.QueryA(ctx, aliceDNSAddr, "crystaldragon.bob.user.i.retrocomp.network.")
	if err != nil {
		t.Fatalf("QueryA(step 2 after SetUsername) error: %v", err)
	}
	if rcode != rcndns.RcodeNoError || !slices.Equal(ips, []uint32{keytable.IPv4(10, 128, 0, 2)}) {
		t.Fatalf("QueryA(step 2 after SetUsername) = (%v, %d), want ([10.128.0.2], NOERROR)", ips, rcode)
	}

	// Step 3: NOC revokes Node B on SQLiteStore -> dnsync.Syncer automatically
	// strips bob.user.i.retrocomp.network. from central DNS -> querying via Node A
	// immediately returns NXDOMAIN with zero manual DNS reload!
	if _, err := coord.Store().RevokeNode(2); err != nil {
		t.Fatalf("RevokeNode(Node B) error: %v", err)
	}
	if err := dnsSyncer.WaitForZone(ctx, "bob.user.i.retrocomp.network.", false); err != nil {
		t.Fatalf("WaitForZone(bob, false) error: %v", err)
	}
	ips, rcode, err = rcndns.QueryA(ctx, aliceDNSAddr, "crystaldragon.bob.user.i.retrocomp.network.")
	if err != nil {
		t.Fatalf("QueryA(step 3 after RevokeNode) error: %v", err)
	}
	if rcode != rcndns.RcodeNXDomain || len(ips) != 0 {
		t.Fatalf("QueryA(step 3 after RevokeNode) = (%v, %d), want (nil, NXDOMAIN)", ips, rcode)
	}

	if st := centralSrv.Stats(); st.DelegatedForwards != 1 || st.NXDomains != 2 {
		t.Errorf("centralSrv.Stats() = %+v, want DelegatedForwards=1 NXDomains=2", st)
	}
}

func TestTwoNodeWGBridgeOverLiveBlindRelay(t *testing.T) {
	t.Parallel()

	ctx, cancel := context.WithTimeout(t.Context(), 15*time.Second)
	defer cancel()

	tmpDir := t.TempDir()
	clk := &fullStackClock{now: time.Unix(1_700_000_000, 0).UTC()}

	signerPath := filepath.Join(tmpDir, "coord-signer-v1.json")
	signer, err := keytable.GenerateSignerV1("coord-wgbridge-v1")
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
		dbPath:     filepath.Join(tmpDir, "coord-wgbridge.db"),
		signerPath: signerPath,
		leaseTTL:   30 * time.Minute,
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

	// Start a live blind relay server guarded by a verified KeyTableFilter.
	relayFilter, err := relay.NewKeyTableFilter(verifier, clk.Now)
	if err != nil {
		t.Fatalf("relay.NewKeyTableFilter() error: %v", err)
	}
	relaySrv, err := relay.NewServer(relay.Config{
		PeerTTL:   time.Minute,
		AllowPeer: relayFilter.AllowPeer,
		Now:       clk.Now,
	})
	if err != nil {
		t.Fatalf("relay.NewServer() error: %v", err)
	}
	relayPC, err := net.ListenPacket("udp4", "127.0.0.1:0")
	if err != nil {
		t.Fatalf("ListenPacket(relay) error: %v", err)
	}
	relayCtx, relayCancel := context.WithCancel(ctx)
	var relayWG sync.WaitGroup
	relayWG.Add(2)
	go func() {
		defer relayWG.Done()
		_ = relayFilter.Watch(relayCtx, coordClient) // Exits on relayCancel.
	}()
	go func() {
		defer relayWG.Done()
		_ = relaySrv.Serve(relayCtx, relayPC) // Exits on relayCancel.
	}()
	t.Cleanup(func() {
		relayCancel()
		if closeErr := relayPC.Close(); closeErr != nil && !errors.Is(closeErr, net.ErrClosed) {
			t.Errorf("relayPC.Close() error: %v", closeErr)
		}
		relayWG.Wait()
	})
	relayAddr := relayPC.LocalAddr().String()

	type bridgedNode struct {
		nodeID  uint64
		mgmtIP  uint32
		pub     [keytable.WGKeySize]byte
		backend *wireguard.MemoryBackend
		wgConn  *net.UDPConn
		relay   *traversal.RelayFallback
		bridge  *traversal.WGBridge
		syncer  *syncer.Syncer
	}

	makeNode := func(name string, nodeID uint64, mgmtIP uint32) *bridgedNode {
		t.Helper()

		backend := wireguard.NewMemoryBackend()
		pub, err := backend.EnsureKeyPair()
		if err != nil {
			t.Fatalf("EnsureKeyPair(%s) error: %v", name, err)
		}
		wgConn, err := net.ListenUDP("udp4", &net.UDPAddr{IP: net.IPv4(127, 0, 0, 1), Port: 0})
		if err != nil {
			t.Fatalf("ListenUDP(wg %s) error: %v", name, err)
		}
		rf, err := traversal.NewRelayFallback(traversal.RelayConfig{
			RelayAddr:           relayAddr,
			SelfWGPub:           pub,
			KeepaliveInterval:   100 * time.Millisecond,
			DirectFailThreshold: 1,
		})
		if err != nil {
			_ = wgConn.Close()
			t.Fatalf("NewRelayFallback(%s) error: %v", name, err)
		}
		br, err := traversal.NewWGBridge(wgConn.LocalAddr().String(), rf.SendViaRelay)
		if err != nil {
			_ = wgConn.Close()
			t.Fatalf("NewWGBridge(%s) error: %v", name, err)
		}
		s, err := syncer.New(syncer.Config{
			Client:           coordClient,
			Verifier:         verifier,
			Backend:          backend,
			SelfPubKey:       pub,
			Now:              clk.Now,
			WatchdogInterval: 20 * time.Millisecond,
			EndpointOverride: func(peer wireguard.PeerConfig) []string {
				if rf.PathFor(peer.PublicKey) != traversal.PathBlindRelay {
					return nil
				}
				ep, ensureErr := br.EnsurePeer(peer.PublicKey)
				if ensureErr != nil {
					return nil
				}
				return []string{ep}
			},
		})
		if err != nil {
			_ = br.Close()
			_ = wgConn.Close()
			t.Fatalf("syncer.New(%s) error: %v", name, err)
		}

		if err := rf.Connect(ctx); err != nil {
			_ = br.Close()
			_ = wgConn.Close()
			t.Fatalf("rf.Connect(%s) error: %v", name, err)
		}
		nodeCtx, nodeCancel := context.WithCancel(ctx)
		var wg sync.WaitGroup
		wg.Add(2)
		go func() {
			defer wg.Done()
			_ = rf.Run(nodeCtx, func(sender [32]byte, payload []byte) ([]byte, error) {
				return nil, br.DeliverFromRelay(sender, payload)
			})
		}()
		go func() {
			defer wg.Done()
			_ = s.Run(nodeCtx)
		}()
		t.Cleanup(func() {
			nodeCancel()
			wg.Wait()
			if closeErr := br.Close(); closeErr != nil {
				t.Errorf("bridge(%s).Close() error: %v", name, closeErr)
			}
			if closeErr := wgConn.Close(); closeErr != nil && !errors.Is(closeErr, net.ErrClosed) {
				t.Errorf("wgConn(%s).Close() error: %v", name, closeErr)
			}
		})

		return &bridgedNode{
			nodeID:  nodeID,
			mgmtIP:  mgmtIP,
			pub:     pub,
			backend: backend,
			wgConn:  wgConn,
			relay:   rf,
			bridge:  br,
			syncer:  s,
		}
	}

	mgmtA := keytable.IPv4(10, 253, 60, 1)
	mgmtB := keytable.IPv4(10, 253, 60, 2)
	nodeA := makeNode("node-a", 1, mgmtA)
	nodeB := makeNode("node-b", 2, mgmtB)

	if _, err := coord.Store().EnrollNode(1, nodeA.pub, mgmtA, []*rcnpb.UnderlayEndpoint{{Host: "198.51.100.1", Port: 51820}}, "us-east"); err != nil {
		t.Fatalf("EnrollNode(A) error: %v", err)
	}
	if _, err := coord.Store().EnrollNode(2, nodeB.pub, mgmtB, []*rcnpb.UnderlayEndpoint{{Host: "198.51.100.2", Port: 51820}}, "us-east"); err != nil {
		t.Fatalf("EnrollNode(B) error: %v", err)
	}

	if err := relayFilter.WaitForEpoch(ctx, 2); err != nil {
		t.Fatalf("relayFilter.WaitForEpoch(2) error: %v", err)
	}
	if err := nodeA.syncer.WaitForEpoch(ctx, 2); err != nil {
		t.Fatalf("nodeA.syncer.WaitForEpoch(2) error: %v", err)
	}
	if err := nodeB.syncer.WaitForEpoch(ctx, 2); err != nil {
		t.Fatalf("nodeB.syncer.WaitForEpoch(2) error: %v", err)
	}

	// Verify Syncer automatically called EnsureInterface with each node's mgmt IP.
	if got := nodeA.backend.InterfaceMgmtIP(); got != mgmtA {
		t.Errorf("nodeA.backend.InterfaceMgmtIP() = %s, want %s", keytable.FormatIPv4(got), keytable.FormatIPv4(mgmtA))
	}
	if got := nodeB.backend.InterfaceMgmtIP(); got != mgmtB {
		t.Errorf("nodeB.backend.InterfaceMgmtIP() = %s, want %s", keytable.FormatIPv4(got), keytable.FormatIPv4(mgmtB))
	}

	// Wait for both nodes to register on the relay server.
	regDeadline := time.Now().Add(3 * time.Second)
	for relaySrv.ActivePeers() < 2 && time.Now().Before(regDeadline) {
		time.Sleep(5 * time.Millisecond)
	}
	if got := relaySrv.ActivePeers(); got != 2 {
		t.Fatalf("relaySrv.ActivePeers() = %d, want 2", got)
	}

	// Trigger symmetric-NAT failover on both nodes and reapply WireGuard peer endpoints.
	nodeA.relay.RecordDirectFailure(nodeB.pub)
	nodeB.relay.RecordDirectFailure(nodeA.pub)
	if err := nodeA.syncer.ReapplyPeers(); err != nil {
		t.Fatalf("nodeA.syncer.ReapplyPeers() error: %v", err)
	}
	if err := nodeB.syncer.ReapplyPeers(); err != nil {
		t.Fatalf("nodeB.syncer.ReapplyPeers() error: %v", err)
	}

	peerBOnA, ok := nodeA.backend.PeerByKey(nodeB.pub)
	if !ok || len(peerBOnA.Endpoints) != 1 || !strings.HasPrefix(peerBOnA.Endpoints[0], "127.0.0.1:") {
		t.Fatalf("nodeA peer B endpoints after failover = %+v (ok=%v), want 127.0.0.1:<bridgePort>", peerBOnA.Endpoints, ok)
	}
	peerAOnB, ok := nodeB.backend.PeerByKey(nodeA.pub)
	if !ok || len(peerAOnB.Endpoints) != 1 || !strings.HasPrefix(peerAOnB.Endpoints[0], "127.0.0.1:") {
		t.Fatalf("nodeB peer A endpoints after failover = %+v (ok=%v), want 127.0.0.1:<bridgePort>", peerAOnB.Endpoints, ok)
	}

	// Send opaque WireGuard ciphertext from wg0_A -> WGBridge_A -> relay.Server -> WGBridge_B -> wg0_B and back.
	dstA, err := net.ResolveUDPAddr("udp4", peerBOnA.Endpoints[0])
	if err != nil {
		t.Fatalf("ResolveUDPAddr(A->B bridge) error: %v", err)
	}
	dstB, err := net.ResolveUDPAddr("udp4", peerAOnB.Endpoints[0])
	if err != nil {
		t.Fatalf("ResolveUDPAddr(B->A bridge) error: %v", err)
	}

	pktAB := append([]byte{0x04, 0x00, 0x00, 0x00}, []byte("wg-encrypted-frame-a-to-b")...)
	if _, err := nodeA.wgConn.WriteToUDP(pktAB, dstA); err != nil {
		t.Fatalf("nodeA.wgConn.WriteToUDP() error: %v", err)
	}
	buf := make([]byte, 4096)
	if err := nodeB.wgConn.SetReadDeadline(time.Now().Add(2 * time.Second)); err != nil {
		t.Fatalf("nodeB.wgConn.SetReadDeadline() error: %v", err)
	}
	n, fromB, err := nodeB.wgConn.ReadFromUDP(buf)
	if err != nil {
		t.Fatalf("nodeB.wgConn.ReadFromUDP() error: %v", err)
	}
	if !bytes.Equal(buf[:n], pktAB) {
		t.Fatalf("nodeB wg0 received %x, want %x", buf[:n], pktAB)
	}
	if fromB.String() != peerAOnB.Endpoints[0] {
		t.Errorf("nodeB wg0 saw src %s, want %s", fromB.String(), peerAOnB.Endpoints[0])
	}

	pktBA := append([]byte{0x04, 0x00, 0x00, 0x00}, []byte("wg-encrypted-frame-b-to-a")...)
	if _, err := nodeB.wgConn.WriteToUDP(pktBA, dstB); err != nil {
		t.Fatalf("nodeB.wgConn.WriteToUDP() error: %v", err)
	}
	if err := nodeA.wgConn.SetReadDeadline(time.Now().Add(2 * time.Second)); err != nil {
		t.Fatalf("nodeA.wgConn.SetReadDeadline() error: %v", err)
	}
	n, fromA, err := nodeA.wgConn.ReadFromUDP(buf)
	if err != nil {
		t.Fatalf("nodeA.wgConn.ReadFromUDP() error: %v", err)
	}
	if !bytes.Equal(buf[:n], pktBA) {
		t.Fatalf("nodeA wg0 received %x, want %x", buf[:n], pktBA)
	}
	if fromA.String() != peerBOnA.Endpoints[0] {
		t.Errorf("nodeA wg0 saw src %s, want %s", fromA.String(), peerBOnA.Endpoints[0])
	}
}

func TestTwoNodeAutoMLKEMBootstrapAndLivePQPSK(t *testing.T) {
	t.Parallel()

	ctx, cancel := context.WithTimeout(t.Context(), 15*time.Second)
	defer cancel()

	const (
		leaseTTL       = 30 * time.Minute
		rotateInterval = 100 * time.Millisecond
	)
	tmpDir := t.TempDir()
	clk := &fullStackClock{now: time.Unix(1_700_000_000, 0).UTC()}

	signerPath := filepath.Join(tmpDir, "coord-signer-v1.json")
	signer, err := keytable.GenerateSignerV1("coord-auto-mlkem-v1")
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

	// Real SQLiteStore + coord/server registering both Coordination and IPAllocation.
	coord := &restartableSQLiteCoord{
		t:          t,
		dbPath:     filepath.Join(tmpDir, "coord-auto-mlkem.db"),
		signerPath: signerPath,
		leaseTTL:   leaseTTL,
		clock:      clk,
	}
	coord.start()
	t.Cleanup(coord.stop)

	underlayResolver := func(peer *rcnpb.PeerRecord) string {
		if peer == nil || len(peer.UnderlayEndpoints) == 0 {
			return ""
		}
		ep := peer.UnderlayEndpoints[0]
		return net.JoinHostPort(ep.Host, strconv.FormatUint(uint64(ep.Port), 10))
	}

	type autoMLKEMEndpoint struct {
		nodeID        uint64
		wgPub         [keytable.WGKeySize]byte
		mlkemKP       *pqpsk.KeyPair
		backend       *wireguard.MemoryBackend
		syncer        *syncer.Syncer
		daemon        *pqdaemon.Daemon
		udpConn       net.PacketConn
		udpPort       uint32
		registerCalls atomic.Int64

		tableMu      sync.RWMutex
		lastApplied  *rcnpb.KeyTable
		startRuntime func()
	}

	makeEndpoint := func(name string, nodeID uint64) *autoMLKEMEndpoint {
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
		t.Cleanup(func() {
			if closeErr := udpConn.Close(); closeErr != nil && !errors.Is(closeErr, net.ErrClosed) {
				t.Errorf("udpConn(%s).Close() error: %v", name, closeErr)
			}
		})

		ep := &autoMLKEMEndpoint{
			nodeID:  nodeID,
			wgPub:   wgPub,
			mlkemKP: mlkemKP,
			backend: backend,
			udpConn: udpConn,
			udpPort: uint32(udpConn.LocalAddr().(*net.UDPAddr).Port),
		}

		// Per-node gRPC channel attaching node identity metadata and counting
		// automatic RegisterMLKEMKey RPC invocations.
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
				if strings.HasSuffix(method, "/RegisterMLKEMKey") {
					ep.registerCalls.Add(1)
				}
				return invoker(mockmesh.WithNodeAuth(callCtx, nodeID), method, req, reply, cc, opts...)
			}),
		)
		if err != nil {
			t.Fatalf("grpc.NewClient(%s) error: %v", name, err)
		}
		t.Cleanup(func() {
			if closeErr := conn.Close(); closeErr != nil {
				t.Errorf("grpcConn(%s).Close() error: %v", name, closeErr)
			}
		})

		var (
			s   *syncer.Syncer
			pqd *pqdaemon.Daemon
		)
		pqd, err = pqdaemon.New(pqdaemon.Config{
			SelfWGPub:                    wgPub,
			AllowInsecureUnauthenticated: true,
			SelfMLKEM:                    mlkemKP,
			RotateInterval:               rotateInterval,
			AddrResolver:                 underlayResolver,
			OnPSKUpdated: func(peerWGPub [32]byte, psk [32]byte) {
				// Best-effort sync; SetPeerPSK fails closed on revoked/expired peers.
				_ = s.SetPeerPSK(peerWGPub, psk)
			},
		})
		if err != nil {
			t.Fatalf("pqdaemon.New(%s) error: %v", name, err)
		}

		s, err = syncer.New(syncer.Config{
			Client:           rcnpb.NewCoordinationClient(conn),
			Verifier:         verifier,
			Backend:          backend,
			DB:               database,
			SelfPubKey:       wgPub,
			SelfMLKEM:        mlkemKP,
			Now:              clk.Now,
			WatchdogInterval: 20 * time.Millisecond,
			OnKeyTableApplied: func(kt *rcnpb.KeyTable) {
				ep.tableMu.Lock()
				ep.lastApplied = kt
				ep.tableMu.Unlock()
				// KeyTable is already cryptographically verified by syncer.
				_ = pqd.UpdateKeyTable(kt)
			},
			OnLeaseExpired: func() {
				pqd.PurgeAll()
			},
		})
		if err != nil {
			t.Fatalf("syncer.New(%s) error: %v", name, err)
		}

		ep.syncer = s
		ep.daemon = pqd

		ep.startRuntime = func() {
			epCtx, epCancel := context.WithCancel(ctx)
			var epWG sync.WaitGroup
			epWG.Add(2)
			go func() {
				defer epWG.Done()
				_ = s.Run(epCtx) // Exits with context.Canceled on epCancel.
			}()
			go func() {
				defer epWG.Done()
				_ = pqd.Serve(epCtx, udpConn) // Exits with context.Canceled on epCancel.
			}()
			t.Cleanup(func() {
				epCancel()
				if closeErr := udpConn.Close(); closeErr != nil && !errors.Is(closeErr, net.ErrClosed) {
					t.Errorf("udpConn(%s).Close() error: %v", name, closeErr)
				}
				epWG.Wait()
			})
		}

		return ep
	}

	epA := makeEndpoint("node-a", 1)
	epB := makeEndpoint("node-b", 2)

	// Enroll Node A and Node B with ONLY their 32-byte in-person SHA-256 ML-KEM-1024
	// commitments (epochs 1..4). Do NOT call RegisterMLKEMKey manually.
	mgmtA := keytable.IPv4(10, 253, 70, 1)
	mgmtB := keytable.IPv4(10, 253, 70, 2)
	if _, err := coord.Store().EnrollNode(1, epA.wgPub, mgmtA, []*rcnpb.UnderlayEndpoint{{Host: "127.0.0.1", Port: epA.udpPort}}, "us-east"); err != nil {
		t.Fatalf("EnrollNode(A) error: %v", err)
	}
	if _, err := coord.Store().SetMLKEMCommitment(1, epA.mlkemKP.CommitmentSHA256()); err != nil {
		t.Fatalf("SetMLKEMCommitment(A) error: %v", err)
	}
	if _, err := coord.Store().EnrollNode(2, epB.wgPub, mgmtB, []*rcnpb.UnderlayEndpoint{{Host: "127.0.0.1", Port: epB.udpPort}}, "us-west"); err != nil {
		t.Fatalf("EnrollNode(B) error: %v", err)
	}
	if _, err := coord.Store().SetMLKEMCommitment(2, epB.mlkemKP.CommitmentSHA256()); err != nil {
		t.Fatalf("SetMLKEMCommitment(B) error: %v", err)
	}

	// Confirm neither peer has a registered ML-KEM public key prior to starting Syncers.
	prePeers, err := coord.Store().ListPeers()
	if err != nil {
		t.Fatalf("ListPeers(before start) error: %v", err)
	}
	if len(prePeers) != 2 {
		t.Fatalf("len(ListPeers()) = %d, want 2", len(prePeers))
	}
	for _, p := range prePeers {
		if len(p.MlkemPubkeySha256) != pqpsk.CommitmentSize {
			t.Fatalf("peer %d commitment len = %d, want %d", p.NodeId, len(p.MlkemPubkeySha256), pqpsk.CommitmentSize)
		}
		if len(p.MlkemPublicKey) != 0 {
			t.Fatalf("peer %d unexpectedly has MlkemPublicKey (%d bytes) before Syncer auto-bootstrap", p.NodeId, len(p.MlkemPublicKey))
		}
	}

	// Start both Syncers and pqdaemons: each Syncer must automatically invoke
	// RegisterMLKEMKey (epochs 5 and 6) and learn the remote peer's verified
	// 1,568-byte ML-KEM-1024 public key via WatchKeyTable.
	epA.startRuntime()
	epB.startRuntime()

	if err := epA.syncer.WaitForEpoch(ctx, 6); err != nil {
		t.Fatalf("epA.syncer.WaitForEpoch(6) error: %v", err)
	}
	if err := epB.syncer.WaitForEpoch(ctx, 6); err != nil {
		t.Fatalf("epB.syncer.WaitForEpoch(6) error: %v", err)
	}

	if got := epA.registerCalls.Load(); got != 1 {
		t.Errorf("Node A RegisterMLKEMKey call count = %d, want 1", got)
	}
	if got := epB.registerCalls.Load(); got != 1 {
		t.Errorf("Node B RegisterMLKEMKey call count = %d, want 1", got)
	}

	verifyPeerMLKEMReceived := func(observer *autoMLKEMEndpoint, targetNodeID uint64, wantKP *pqpsk.KeyPair) {
		t.Helper()
		observer.tableMu.RLock()
		kt := observer.lastApplied
		observer.tableMu.RUnlock()
		if kt == nil {
			t.Fatalf("node %d has nil lastApplied KeyTable", observer.nodeID)
		}
		idx, idxErr := keytable.BuildIndex(kt)
		if idxErr != nil {
			t.Fatalf("BuildIndex(node %d KeyTable) error: %v", observer.nodeID, idxErr)
		}
		peerRec, ok := idx.ByNode(targetNodeID)
		if !ok {
			t.Fatalf("node %d KeyTable missing peer %d", observer.nodeID, targetNodeID)
		}
		if len(peerRec.MlkemPublicKey) != pqpsk.MLKEM1024PublicKeySize {
			t.Fatalf("node %d saw peer %d MlkemPublicKey len = %d, want %d", observer.nodeID, targetNodeID, len(peerRec.MlkemPublicKey), pqpsk.MLKEM1024PublicKeySize)
		}
		if !bytes.Equal(peerRec.MlkemPublicKey, wantKP.EncapsulationKeyBytes()) {
			t.Fatalf("node %d saw peer %d MlkemPublicKey mismatch", observer.nodeID, targetNodeID)
		}
		if _, verifyErr := pqpsk.VerifyCommitment(peerRec.MlkemPublicKey, wantKP.CommitmentSHA256()); verifyErr != nil {
			t.Fatalf("VerifyCommitment(node %d -> peer %d) error: %v", observer.nodeID, targetNodeID, verifyErr)
		}
	}
	verifyPeerMLKEMReceived(epA, 2, epB.mlkemKP)
	verifyPeerMLKEMReceived(epB, 1, epA.mlkemKP)

	// Wait for both pqdaemons to automatically complete a live loopback UDP
	// ML-KEM-1024 handshake and install identical non-zero 32-byte WireGuard PSKs.
	var agreedPSK [pqpsk.PSKSize]byte
	deadline := time.Now().Add(5 * time.Second)
	for time.Now().Before(deadline) {
		peerBOnA, hasA := epA.backend.PeerByKey(epB.wgPub)
		peerAOnB, hasB := epB.backend.PeerByKey(epA.wgPub)
		if hasA && hasB && peerBOnA.HasPresharedKey() && peerBOnA.PresharedKey == peerAOnB.PresharedKey {
			agreedPSK = peerBOnA.PresharedKey
			break
		}
		time.Sleep(10 * time.Millisecond)
	}
	if agreedPSK == ([pqpsk.PSKSize]byte{}) {
		t.Fatal("timed out waiting for automatic live UDP ML-KEM-1024 PresharedKey agreement")
	}

	if got := epA.syncer.Status().PSKPeerCount; got != 1 {
		t.Errorf("epA.syncer.Status().PSKPeerCount = %d, want 1", got)
	}
	if got := epB.syncer.Status().PSKPeerCount; got != 1 {
		t.Errorf("epB.syncer.Status().PSKPeerCount = %d, want 1", got)
	}
	pskA, okA := epA.daemon.PSK(epB.wgPub)
	pskB, okB := epB.daemon.PSK(epA.wgPub)
	if !okA || !okB || pskA != agreedPSK || pskB != agreedPSK {
		t.Errorf("daemon PSKs = (%x/%v, %x/%v), want both equal to backend PSK %x", pskA, okA, pskB, okB, agreedPSK)
	}
}

func TestEndpointProbeMetricsScrapedByCoordReaper(t *testing.T) {
	t.Parallel()

	ctx, cancel := context.WithTimeout(t.Context(), 15*time.Second)
	defer cancel()

	// Use a lease TTL longer than the 30-day neglect window so Latest() remains
	// verifiable across step-by-step clock advances.
	const leaseTTL = 60 * 24 * time.Hour
	tmpDir := t.TempDir()
	clk := &fullStackClock{now: time.Date(2026, 6, 1, 0, 0, 0, 0, time.UTC)}

	signerPath := filepath.Join(tmpDir, "coord-signer-v1.json")
	signer, err := keytable.GenerateSignerV1("coord-reaper-e2e-v1")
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

	// 1. Real SQLiteStore + coord/server with injectable clock.
	coord := &restartableSQLiteCoord{
		t:          t,
		dbPath:     filepath.Join(tmpDir, "coord-reaper-e2e.db"),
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

	// 2. Enroll Node A with two client allocations (active retro VAX 10.128.0.1 and
	// idle/dead client 10.128.0.2), plus Node B which will remain unreachable.
	keyA := testWGKey(91)
	keyB := testWGKey(92)
	mgmtA := keytable.IPv4(10, 253, 80, 1)
	mgmtB := keytable.IPv4(10, 253, 80, 2)
	vaxIP := keytable.IPv4(10, 128, 0, 1)
	deadIP := keytable.IPv4(10, 128, 0, 2)

	if _, err := coord.Store().EnrollNode(1, keyA, mgmtA, nil, "us-east"); err != nil {
		t.Fatalf("EnrollNode(Node A) error: %v", err)
	}
	if _, err := coord.Store().AllocateClientIP(1, vaxIP); err != nil {
		t.Fatalf("AllocateClientIP(VAX %s) error: %v", keytable.FormatIPv4(vaxIP), err)
	}
	if _, err := coord.Store().AllocateClientIP(1, deadIP); err != nil {
		t.Fatalf("AllocateClientIP(dead %s) error: %v", keytable.FormatIPv4(deadIP), err)
	}
	if _, err := coord.Store().EnrollNode(2, keyB, mgmtB, nil, "eu-west"); err != nil {
		t.Fatalf("EnrollNode(Node B) error: %v", err)
	}

	// 3. Wire Node A's real endpoint/probe.Prober + endpoint/controllers.MetricsHandler
	// served over a real httptest.NewServer at /metrics.
	const (
		vaxLANIP  = "192.168.10.11"
		deadLANIP = "192.168.10.12"
	)
	var vaxRxPackets atomic.Uint64
	vaxRxPackets.Store(128)

	prober := probe.New(probe.Config{
		MappingsProvider: func() []wireguard.NATMapping {
			return []wireguard.NATMapping{
				{OverlayClientIP: vaxIP, LocalLANIP: vaxLANIP},
				{OverlayClientIP: deadIP, LocalLANIP: deadLANIP},
			}
		},
		PingFn: func(_ context.Context, lanIP string) bool {
			return lanIP == vaxLANIP
		},
		CounterFn: func(_ context.Context) (map[uint32]uint64, error) {
			return map[uint32]uint64{
				vaxIP:  vaxRxPackets.Load(),
				deadIP: 0,
			}, nil
		},
		Now: clk.Now,
	})

	// Record live probe observations: healthy pings + incoming packets for 10.128.0.1,
	// zero successful pings and zero packets for 10.128.0.2.
	snap := prober.ProbeOnce(ctx)
	if len(snap) != 2 {
		t.Fatalf("prober.ProbeOnce() len = %d, want 2", len(snap))
	}
	if snap[0].OverlayIP != vaxIP || snap[0].PingsOK != 1 || snap[0].PingsTotal != 1 || snap[0].RxPackets != 128 {
		t.Fatalf("prober snapshot[VAX] = %+v, want PingsOK=1 PingsTotal=1 RxPackets=128", snap[0])
	}
	if snap[1].OverlayIP != deadIP || snap[1].PingsOK != 0 || snap[1].PingsTotal != 1 || snap[1].RxPackets != 0 {
		t.Fatalf("prober snapshot[dead] = %+v, want PingsOK=0 PingsTotal=1 RxPackets=0", snap[1])
	}

	metricsHandler := controllers.NewMetricsHandler(nil, nil)
	metricsHandler.SetAllocationStatsProvider(prober)
	mux := http.NewServeMux()
	mux.Handle("/metrics", metricsHandler)

	nodeASrv := httptest.NewServer(mux)
	t.Cleanup(nodeASrv.Close)

	nodeAAddr := nodeASrv.Listener.Addr().String()
	_, portStr, err := net.SplitHostPort(nodeAAddr)
	if err != nil {
		t.Fatalf("SplitHostPort(%q) error: %v", nodeAAddr, err)
	}
	nodeAPort, err := strconv.Atoi(portStr)
	if err != nil {
		t.Fatalf("Atoi(%q) error: %v", portStr, err)
	}

	// Reserve and immediately close a loopback TCP port to simulate unreachable Node B.
	closedLn, err := net.Listen("tcp4", "127.0.0.1:0")
	if err != nil {
		t.Fatalf("net.Listen(closed Node B port) error: %v", err)
	}
	closedBAddr := closedLn.Addr().String()
	if err := closedLn.Close(); err != nil {
		t.Fatalf("closedLn.Close() error: %v", err)
	}

	// 4. Wire coord/reaper.Reaper with real reaper.HTTPScraper routing Node A's mgmt IP
	// to its live httptest /metrics endpoint and Node B's mgmt IP to the closed port.
	mgmtAStr := keytable.FormatIPv4(mgmtA)
	mgmtBStr := keytable.FormatIPv4(mgmtB)
	baseDialer := &net.Dialer{Timeout: 2 * time.Second}
	scrapeClient := &http.Client{
		Timeout: 2 * time.Second,
		Transport: &http.Transport{
			DialContext: func(dialCtx context.Context, network, addr string) (net.Conn, error) {
				host, _, splitErr := net.SplitHostPort(addr)
				if splitErr != nil {
					return nil, splitErr
				}
				switch host {
				case mgmtAStr:
					return baseDialer.DialContext(dialCtx, network, nodeAAddr)
				case mgmtBStr:
					return baseDialer.DialContext(dialCtx, network, closedBAddr)
				default:
					return nil, fmt.Errorf("unexpected scrape target host %q", host)
				}
			},
		},
	}
	t.Cleanup(scrapeClient.CloseIdleConnections)

	r, err := reaper.New(reaper.Config{
		Store:      coord.Store(),
		Scrape:     reaper.HTTPScraper(scrapeClient, nodeAPort),
		NeglectTTL: reaper.DefaultNeglectTTL,
		Now:        clk.Now,
	})
	if err != nil {
		t.Fatalf("reaper.New() error: %v", err)
	}

	// Step 1 (Day 0): Initial sweep observes Node A alive and initializes Node B's neglect timer.
	res, err := r.SweepOnce(ctx)
	if err != nil {
		t.Fatalf("SweepOnce(day 0) error: %v", err)
	}
	if res.PeersScraped != 2 || res.PeersAlive != 1 || res.AllocationsEvaluated != 0 || len(res.NeglectRevoked) != 0 {
		t.Fatalf("SweepOnce(day 0) = %+v, want PeersScraped=2 PeersAlive=1 AllocationsEvaluated=0 NeglectRevoked=[]", res)
	}

	// Step 2 (Day 1): Bucket 0 (2 days) has not elapsed yet; neither allocation is evaluated.
	clk.Advance(24 * time.Hour)
	res, err = r.SweepOnce(ctx)
	if err != nil {
		t.Fatalf("SweepOnce(day 1) error: %v", err)
	}
	if res.PeersAlive != 1 || res.AllocationsEvaluated != 0 || len(res.NeglectRevoked) != 0 {
		t.Fatalf("SweepOnce(day 1) = %+v, want PeersAlive=1 AllocationsEvaluated=0 NeglectRevoked=[]", res)
	}

	// Step 3 (Day 2): Bucket 0 (2 days) elapses.
	// - 10.128.0.1 (healthy retro VAX) promotes from bucket 0 (2d) -> bucket 1 (7d).
	// - 10.128.0.2 (idle/dead client) is deallocated and removed from Latest().
	clk.Advance(24 * time.Hour)
	res, err = r.SweepOnce(ctx)
	if err != nil {
		t.Fatalf("SweepOnce(day 2) error: %v", err)
	}
	if res.PeersAlive != 1 || res.AllocationsEvaluated != 2 || res.AllocationsPromoted != 1 || res.AllocationsDemoted != 0 {
		t.Fatalf("SweepOnce(day 2) = %+v, want PeersAlive=1 Evaluated=2 Promoted=1 Demoted=0", res)
	}
	if !slices.Equal(res.AllocationsDeallocated, []uint32{deadIP}) {
		t.Fatalf("SweepOnce(day 2) AllocationsDeallocated = %v, want [%s]", res.AllocationsDeallocated, keytable.FormatIPv4(deadIP))
	}

	allocs, err := coord.Store().ListAllocations(1)
	if err != nil {
		t.Fatalf("ListAllocations(Node A) error: %v", err)
	}
	if len(allocs) != 1 || allocs[0].Address != vaxIP || allocs[0].BucketIdx != 1 {
		t.Fatalf("ListAllocations(Node A) after day 2 = %+v, want single allocation %s at bucket 1 (%d days)", allocs, keytable.FormatIPv4(vaxIP), keytable.TTLBuckets[1])
	}

	day2SKT, err := coordClient.GetKeyTable(ctx, &rcnpb.SyncRequest{LastSeenEpoch: 0})
	if err != nil {
		t.Fatalf("GetKeyTable(day 2) error: %v", err)
	}
	day2KT, err := verifier.VerifySignedKeyTable(day2SKT, clk.Now(), 0)
	if err != nil {
		t.Fatalf("VerifySignedKeyTable(day 2) error: %v", err)
	}
	day2Idx, err := keytable.BuildIndex(day2KT)
	if err != nil {
		t.Fatalf("BuildIndex(day 2) error: %v", err)
	}
	recA, ok := day2Idx.ByNode(1)
	if !ok {
		t.Fatal("day 2 Latest() missing Node A")
	}
	if len(recA.ClientIps) != 1 || recA.ClientIps[0].Address != vaxIP {
		t.Fatalf("day 2 Node A ClientIps = %+v, want only %s (with %s removed)", recA.ClientIps, keytable.FormatIPv4(vaxIP), keytable.FormatIPv4(deadIP))
	}
	if _, ok := day2Idx.ByNode(2); !ok {
		t.Fatal("day 2 Latest() prematurely removed Node B before NeglectTTL")
	}

	// Step 4 (Day 30 exact): Node B is at the exact 30-day NeglectTTL boundary and
	// survives until strictly past DefaultNeglectTTL.
	clk.Advance(28 * 24 * time.Hour)
	res, err = r.SweepOnce(ctx)
	if err != nil {
		t.Fatalf("SweepOnce(day 30 exact) error: %v", err)
	}
	if res.PeersAlive != 1 || len(res.NeglectRevoked) != 0 {
		t.Fatalf("SweepOnce(day 30 exact) = %+v, want PeersAlive=1 NeglectRevoked=[]", res)
	}

	// Step 5 (Day 30 + 1s > DefaultNeglectTTL): Node B is automatically revoked by Reaper
	// and removed from Latest(), while Node A remains active and healthy.
	clk.Advance(time.Second)
	res, err = r.SweepOnce(ctx)
	if err != nil {
		t.Fatalf("SweepOnce(day 30+1s) error: %v", err)
	}
	if res.PeersAlive != 1 {
		t.Errorf("SweepOnce(day 30+1s) PeersAlive = %d, want 1", res.PeersAlive)
	}
	if !slices.Equal(res.NeglectRevoked, []uint64{2}) {
		t.Fatalf("SweepOnce(day 30+1s) NeglectRevoked = %v, want [2]", res.NeglectRevoked)
	}

	if _, _, revokedB := coord.Store().IsRevoked(keyB); !revokedB {
		t.Fatal("IsRevoked(Node B) = false, want true")
	}
	if _, _, revokedA := coord.Store().IsRevoked(keyA); revokedA {
		t.Fatal("IsRevoked(Node A) = true, want false")
	}

	finalKT, err := verifier.VerifySignedKeyTable(coord.Store().Latest(), clk.Now(), day2KT.Epoch)
	if err != nil {
		t.Fatalf("VerifySignedKeyTable(after Node B neglect revocation) error: %v", err)
	}
	if len(finalKT.Peers) != 1 || finalKT.Peers[0].NodeId != 1 {
		t.Fatalf("Latest() peers after neglect revocation = %+v, want only Node A (node 1)", finalKT.Peers)
	}
	if len(finalKT.Peers[0].ClientIps) != 1 || finalKT.Peers[0].ClientIps[0].Address != vaxIP {
		t.Fatalf("Latest() Node A ClientIps = %+v, want healthy %s", finalKT.Peers[0].ClientIps, keytable.FormatIPv4(vaxIP))
	}

	stats := r.Stats()
	if stats.NeglectRevocations != 1 || stats.AllocationsDeallocated != 1 {
		t.Errorf("reaper.Stats() = %+v, want NeglectRevocations=1 AllocationsDeallocated=1", stats)
	}
}

func TestTwoNodeOutOfBandCRDTRevocationAndMerkleAntiEntropy(t *testing.T) {
	t.Parallel()

	ctx, cancel := context.WithTimeout(context.Background(), 20*time.Second)
	defer cancel()

	baseTime := time.Date(2026, 6, 1, 12, 0, 0, 0, time.UTC)
	nowFn := func() time.Time { return baseTime }

	signer, err := keytable.GenerateSignerV1("crdt-merkle-e2e-v1")
	if err != nil {
		t.Fatalf("GenerateSignerV1() error = %v", err)
	}
	verifier, err := keytable.NewVerifier(rcnpb.CryptoSuiteVersion_CRYPTO_SUITE_VERSION_V1, signer.PublicKeyV1())
	if err != nil {
		t.Fatalf("NewVerifier() error = %v", err)
	}

	dbPath := filepath.Join(t.TempDir(), "coord-crdt-merkle.db")
	sqlStore, err := store.NewSQLiteStore(dbPath, signer, time.Hour, nowFn)
	if err != nil {
		t.Fatalf("NewSQLiteStore() error = %v", err)
	}
	t.Cleanup(func() {
		if closeErr := sqlStore.Close(); closeErr != nil {
			t.Errorf("sqlStore.Close() error = %v", closeErr)
		}
	})

	coordSrv, err := server.New(sqlStore, mockmesh.MetadataAuthenticator{})
	if err != nil {
		t.Fatalf("server.New() error = %v", err)
	}

	lis := bufconn.Listen(1 << 20)
	grpcSrv := grpc.NewServer()
	coordSrv.Register(grpcSrv)
	go func() {
		_ = grpcSrv.Serve(lis)
	}()
	t.Cleanup(func() {
		grpcSrv.Stop()
		_ = lis.Close()
	})

	conn, err := grpc.NewClient(
		"passthrough:///bufnet",
		grpc.WithContextDialer(func(dialCtx context.Context, _ string) (net.Conn, error) {
			return lis.DialContext(dialCtx)
		}),
		grpc.WithTransportCredentials(insecure.NewCredentials()),
	)
	if err != nil {
		t.Fatalf("grpc.NewClient() error = %v", err)
	}
	t.Cleanup(func() {
		if closeErr := conn.Close(); closeErr != nil {
			t.Errorf("conn.Close() error = %v", closeErr)
		}
	})
	coordClient := rcnpb.NewCoordinationClient(conn)

	// Step 1: Enroll 3 nodes (A=1, B=2, C=3) on SQLiteStore + coord/server.
	keyA := testWGKey(0x11)
	keyB := testWGKey(0x22)
	keyC := testWGKey(0x33)

	if _, err := sqlStore.EnrollNode(1, keyA, keytable.IPv4(10, 253, 70, 1), []*rcnpb.UnderlayEndpoint{{Host: "198.51.100.1", Port: 51820}}, "us-east"); err != nil {
		t.Fatalf("EnrollNode(A) error = %v", err)
	}
	if _, err := sqlStore.EnrollNode(2, keyB, keytable.IPv4(10, 253, 70, 2), []*rcnpb.UnderlayEndpoint{{Host: "198.51.100.2", Port: 51820}}, "us-east"); err != nil {
		t.Fatalf("EnrollNode(B) error = %v", err)
	}
	if _, err := sqlStore.EnrollNode(3, keyC, keytable.IPv4(10, 253, 70, 3), []*rcnpb.UnderlayEndpoint{{Host: "198.51.100.3", Port: 51820}}, "us-east"); err != nil {
		t.Fatalf("EnrollNode(C) error = %v", err)
	}

	const epochE uint64 = 3

	backendA := wireguard.NewMemoryBackend()
	backendB := wireguard.NewMemoryBackend()

	syncerA, err := syncer.New(syncer.Config{
		Client:           coordClient,
		Verifier:         verifier,
		Backend:          backendA,
		SelfPubKey:       keyA,
		Now:              nowFn,
		WatchdogInterval: 20 * time.Millisecond,
	})
	if err != nil {
		t.Fatalf("syncer.New(A) error = %v", err)
	}
	syncerB, err := syncer.New(syncer.Config{
		Client:           coordClient,
		Verifier:         verifier,
		Backend:          backendB,
		SelfPubKey:       keyB,
		Now:              nowFn,
		WatchdogInterval: 20 * time.Millisecond,
	})
	if err != nil {
		t.Fatalf("syncer.New(B) error = %v", err)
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

	// Sync both A and B to epoch E.
	if err := syncerA.WaitForEpoch(ctx, epochE); err != nil {
		t.Fatalf("syncerA.WaitForEpoch(%d) error = %v", epochE, err)
	}
	if err := syncerB.WaitForEpoch(ctx, epochE); err != nil {
		t.Fatalf("syncerB.WaitForEpoch(%d) error = %v", epochE, err)
	}

	// Install active WireGuard PSKs on B for peers A and C.
	var pskA, pskC [32]byte
	for i := range pskA {
		pskA[i] = byte(0xA0 + i)
		pskC[i] = byte(0xC0 + i)
	}
	if err := syncerB.SetPeerPSK(keyA, pskA); err != nil {
		t.Fatalf("syncerB.SetPeerPSK(A) error = %v", err)
	}
	if err := syncerB.SetPeerPSK(keyC, pskC); err != nil {
		t.Fatalf("syncerB.SetPeerPSK(C) error = %v", err)
	}
	peerCBefore, ok := backendB.PeerByKey(keyC)
	if !ok || peerCBefore.PresharedKey != pskC {
		t.Fatalf("backendB.PeerByKey(C) before revocation = (%+v, %v), want active peer with pskC", peerCBefore, ok)
	}

	// Step 2: Partition B from coord so B stays offline at stale epoch E.
	cancelB()
	wgB.Wait()

	// Step 3: Revoke C on coord at epoch E+1 -> coord signs a RevocationCertificate.
	if _, err := sqlStore.RevokeNode(3); err != nil {
		t.Fatalf("sqlStore.RevokeNode(C) error = %v", err)
	}
	certs := sqlStore.RevocationCerts()
	if len(certs) != 1 || certs[0].WGPublicKey != keyC || certs[0].RevokedEpoch != epochE+1 {
		t.Fatalf("sqlStore.RevocationCerts() = %+v, want 1 cert for C at epoch %d", certs, epochE+1)
	}
	revCertC := certs[0]
	if err := crdt.VerifyRevocationCert(verifier, revCertC); err != nil {
		t.Fatalf("crdt.VerifyRevocationCert(revCertC) error = %v", err)
	}

	// Connected A receives epoch E+1 from coord and removes C.
	if err := syncerA.WaitForEpoch(ctx, epochE+1); err != nil {
		t.Fatalf("syncerA.WaitForEpoch(%d) error = %v", epochE+1, err)
	}
	if _, ok := backendA.PeerByKey(keyC); ok {
		t.Fatal("connected node A still has revoked peer C in backendA")
	}

	// Partitioned B is still at stale epoch E and still has C active until out-of-band CRDT gossip arrives.
	if st := syncerB.Status(); st.Epoch != epochE {
		t.Fatalf("partitioned B epoch = %d, want stale epoch %d", st.Epoch, epochE)
	}
	if _, ok := backendB.PeerByKey(keyC); !ok {
		t.Fatal("partitioned B lost peer C before out-of-band revocation delivery")
	}

	// Step 4: A forwards the signed RevocationCertificate out-of-band to partitioned B.
	applyCountBefore := backendB.ApplyCount()
	added, err := syncerB.MergeRevocationCert(revCertC)
	if err != nil || !added {
		t.Fatalf("syncerB.MergeRevocationCert(revCertC) = (%v, %v), want (true, nil)", added, err)
	}
	if backendB.ApplyCount() != applyCountBefore+1 {
		t.Fatalf("backendB.ApplyCount() = %d, want %d (immediate apply)", backendB.ApplyCount(), applyCountBefore+1)
	}
	if _, ok := backendB.PeerByKey(keyC); ok {
		t.Fatal("revoked peer C still present in backendB after MergeRevocationCert")
	}
	peerAAfter, ok := backendB.PeerByKey(keyA)
	if !ok || peerAAfter.PresharedKey != pskA {
		t.Fatalf("unrevoked peer A on B after C revocation = (%+v, %v), want intact pskA", peerAAfter, ok)
	}
	stB := syncerB.Status()
	if stB.Epoch != epochE || stB.PeerCount != 1 || stB.PSKPeerCount != 1 {
		t.Fatalf("partitioned B Status() after out-of-band revocation = (epoch=%d peers=%d pskPeers=%d), want (%d, 1, 1)",
			stB.Epoch, stB.PeerCount, stB.PSKPeerCount, epochE)
	}
	if err := syncerB.SetPeerPSK(keyC, pskC); !errors.Is(err, syncer.ErrPeerNotActive) {
		t.Fatalf("syncerB.SetPeerPSK(revoked C) error = %v, want %v", err, syncer.ErrPeerNotActive)
	}

	// Step 5: Capture lagging node's KeyTable at epoch E+1 (2 peers: A and B),
	// enroll 20 more peers on coord, build Merkle tree + SignedMerkleRoot, and
	// reconcile via merkle.ReconcileAntiEntropy fetching only the 20 new leaves.
	laggingKT, err := verifier.VerifySignedKeyTable(sqlStore.Latest(), nowFn(), 0)
	if err != nil {
		t.Fatalf("VerifySignedKeyTable(lagging) error = %v", err)
	}
	if len(laggingKT.Peers) != 2 {
		t.Fatalf("len(laggingKT.Peers) = %d, want 2", len(laggingKT.Peers))
	}

	const newPeerCount = 20
	for i := 0; i < newPeerCount; i++ {
		nodeID := uint64(101 + i)
		pub := testWGKey(byte(0x40 + i))
		mgmtIP := keytable.IPv4(10, 253, 71, byte(1+i))
		underlay := []*rcnpb.UnderlayEndpoint{{Host: fmt.Sprintf("203.0.113.%d", 1+i), Port: 51820}}
		if _, err := sqlStore.EnrollNode(nodeID, pub, mgmtIP, underlay, "us-west"); err != nil {
			t.Fatalf("EnrollNode(%d) error = %v", nodeID, err)
		}
	}

	coordKT, err := verifier.VerifySignedKeyTable(sqlStore.Latest(), nowFn(), laggingKT.Epoch)
	if err != nil {
		t.Fatalf("VerifySignedKeyTable(coord after 20 enrollments) error = %v", err)
	}
	if len(coordKT.Peers) != 2+newPeerCount {
		t.Fatalf("len(coordKT.Peers) = %d, want %d", len(coordKT.Peers), 2+newPeerCount)
	}

	coordTree, err := merkle.BuildFromKeyTable(coordKT)
	if err != nil {
		t.Fatalf("merkle.BuildFromKeyTable(coordKT) error = %v", err)
	}
	signedRoot, err := merkle.SignMerkleRoot(signer, coordTree, coordKT.IssuedAtUnix, coordKT.ExpiresAtUnix)
	if err != nil {
		t.Fatalf("merkle.SignMerkleRoot() error = %v", err)
	}

	peersByID := make(map[uint64]*rcnpb.PeerRecord, len(coordKT.Peers))
	remotePeerIDs := make([]uint64, 0, len(coordKT.Peers))
	for _, p := range coordKT.Peers {
		peersByID[p.NodeId] = p
		remotePeerIDs = append(remotePeerIDs, p.NodeId)
	}

	fetchedIDs := make(map[uint64]bool, newPeerCount)
	fetchPeer := func(nodeID uint64) (*rcnpb.PeerRecord, *merkle.Proof, error) {
		peer, ok := peersByID[nodeID]
		if !ok {
			return nil, nil, merkle.ErrPeerNotFound
		}
		proof, err := coordTree.InclusionProof(nodeID)
		if err != nil {
			return nil, nil, err
		}
		fetchedIDs[nodeID] = true
		return peer, proof, nil
	}

	ihave := &merkle.IHaveMsg{
		Root:            *signedRoot,
		RevocationCount: len(sqlStore.RevocationCerts()),
	}
	reconciledKT, fetchedCount, err := merkle.ReconcileAntiEntropy(verifier, laggingKT, ihave, fetchPeer, remotePeerIDs, nowFn())
	if err != nil {
		t.Fatalf("merkle.ReconcileAntiEntropy() error = %v", err)
	}
	if fetchedCount != newPeerCount {
		t.Fatalf("ReconcileAntiEntropy() fetchedCount = %d, want %d (only newly enrolled peers)", fetchedCount, newPeerCount)
	}
	if fetchedIDs[1] || fetchedIDs[2] {
		t.Errorf("ReconcileAntiEntropy() unexpectedly refetched unchanged peers A/B: fetchedIDs=%v", fetchedIDs)
	}

	if err := keytable.ValidateKeyTable(reconciledKT); err != nil {
		t.Fatalf("ValidateKeyTable(reconciledKT) error = %v", err)
	}
	reconciledTree, err := merkle.BuildFromKeyTable(reconciledKT)
	if err != nil {
		t.Fatalf("merkle.BuildFromKeyTable(reconciledKT) error = %v", err)
	}
	if reconciledTree.Root() != coordTree.Root() {
		t.Fatalf("reconciled Merkle root = %x, want %x", reconciledTree.Root(), coordTree.Root())
	}
	if reconciledKT.Epoch != coordKT.Epoch || len(reconciledKT.Peers) != len(coordKT.Peers) {
		t.Fatalf("reconciledKT = (epoch=%d peers=%d), want (epoch=%d peers=%d)",
			reconciledKT.Epoch, len(reconciledKT.Peers), coordKT.Epoch, len(coordKT.Peers))
	}
}
