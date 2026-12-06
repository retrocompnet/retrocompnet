package raft

import (
	"context"
	"crypto/rand"
	"encoding/binary"
	"errors"
	mathrand "math/rand/v2"
	"sync"

	"go.etcd.io/raft/v3/raftpb"
	"google.golang.org/protobuf/proto"
)

var (
	// ErrPeerUnreachable is returned by Network when the target peer is not
	// registered or is partitioned/isolated from the sender.
	ErrPeerUnreachable = errors.New("raft: peer unreachable")

	// ErrPacketDropped is returned by Network when a message is dropped due to
	// the configured packet drop rate.
	ErrPacketDropped = errors.New("raft: packet dropped")
)

type link struct {
	from NodeID
	to   NodeID
}

// Network is a thread-safe in-memory Transport supporting network partitions,
// node isolation, and probabilistic packet drops for testing Raft clusters.
type Network struct {
	mu       sync.Mutex
	nodes    map[NodeID]*Node
	blocked  map[link]bool
	isolated map[NodeID]bool
	dropRate float64
	rng      *mathrand.Rand
}

var _ Transport = (*Network)(nil)

// NewNetwork creates a new in-memory Network with a random seed.
func NewNetwork() *Network {
	var seedBuf [16]byte
	var s1, s2 uint64
	if _, err := rand.Read(seedBuf[:]); err == nil {
		s1 = binary.LittleEndian.Uint64(seedBuf[:8])
		s2 = binary.LittleEndian.Uint64(seedBuf[8:])
	} else {
		// Fallback deterministic seed if crypto/rand is unavailable.
		s1 = 0x9e3779b97f4a7c15
		s2 = 0xbf58476d1ce4e5b9
	}
	return newNetwork(s1, s2)
}

// NewNetworkWithSeed creates a new in-memory Network with a deterministic seed
// for reproducible packet-drop tests.
func NewNetworkWithSeed(seed uint64) *Network {
	return newNetwork(seed, seed^0x9e3779b97f4a7c15)
}

func newNetwork(s1, s2 uint64) *Network {
	return &Network{
		nodes:    make(map[NodeID]*Node),
		blocked:  make(map[link]bool),
		isolated: make(map[NodeID]bool),
		rng:      mathrand.New(mathrand.NewPCG(s1, s2)),
	}
}

// Register attaches node to the network so peers can deliver messages to it.
func (net *Network) Register(node *Node) {
	net.mu.Lock()
	defer net.mu.Unlock()
	net.nodes[node.cfg.ID] = node
}

// Unregister detaches a node from the network so messages targeting it fail
// with ErrPeerUnreachable.
func (net *Network) Unregister(id NodeID) {
	net.mu.Lock()
	defer net.mu.Unlock()
	delete(net.nodes, id)
}

// Partition blocks bidirectional message traffic between every node in groupA
// and every node in groupB. Call HealAll to restore full connectivity.
func (net *Network) Partition(groupA, groupB []NodeID) {
	net.mu.Lock()
	defer net.mu.Unlock()
	for _, a := range groupA {
		for _, b := range groupB {
			if a == b {
				continue
			}
			net.blocked[link{from: a, to: b}] = true
			net.blocked[link{from: b, to: a}] = true
		}
	}
}

// Isolate blocks all inbound and outbound message traffic for id.
func (net *Network) Isolate(id NodeID) {
	net.mu.Lock()
	defer net.mu.Unlock()
	net.isolated[id] = true
}

// Heal removes isolation and directional blocks involving id.
func (net *Network) Heal(id NodeID) {
	net.mu.Lock()
	defer net.mu.Unlock()
	delete(net.isolated, id)
	for l := range net.blocked {
		if l.from == id || l.to == id {
			delete(net.blocked, l)
		}
	}
}

// HealAll clears all partitions and node isolations.
func (net *Network) HealAll() {
	net.mu.Lock()
	defer net.mu.Unlock()
	clear(net.blocked)
	clear(net.isolated)
}

// DropRate sets the probability in [0.0, 1.0] that any message is dropped with
// ErrPacketDropped. Values outside [0.0, 1.0] are clamped.
func (net *Network) DropRate(rate float64) {
	net.mu.Lock()
	defer net.mu.Unlock()
	if rate < 0 {
		rate = 0
	} else if rate > 1 {
		rate = 1
	}
	net.dropRate = rate
}

// Send delivers msg to peer NodeID(msg.GetTo()) unless ctx is cancelled, or
// the link is partitioned, isolated, unregistered, or dropped.
func (net *Network) Send(ctx context.Context, msg *raftpb.Message) error {
	if err := ctx.Err(); err != nil {
		return err
	}
	if msg == nil {
		return errors.New("raft: cannot send nil message")
	}
	from := NodeID(msg.GetFrom())
	to := NodeID(msg.GetTo())
	peer, err := net.resolveTarget(from, to)
	if err != nil {
		return err
	}
	// Clone the protobuf message across the transport boundary to mimic wire
	// serialization and prevent aliasing between sender and receiver logs.
	cloned, ok := proto.Clone(msg).(*raftpb.Message)
	if !ok {
		return errors.New("raft: failed to clone message")
	}
	return peer.Step(ctx, cloned)
}

func (net *Network) resolveTarget(from, to NodeID) (*Node, error) {
	net.mu.Lock()
	defer net.mu.Unlock()

	if net.isolated[from] || net.isolated[to] {
		return nil, ErrPeerUnreachable
	}
	if net.blocked[link{from: from, to: to}] {
		return nil, ErrPeerUnreachable
	}
	peer, ok := net.nodes[to]
	if !ok {
		return nil, ErrPeerUnreachable
	}
	if net.dropRate > 0 && net.rng.Float64() < net.dropRate {
		return nil, ErrPacketDropped
	}
	return peer, nil
}
