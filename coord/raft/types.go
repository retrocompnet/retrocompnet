// Package raft implements Raft consensus for coordinator clusters backed by
// go.etcd.io/raft/v3.
package raft

import (
	"context"
	"errors"
	"fmt"

	"go.etcd.io/raft/v3/raftpb"
)

// NodeID uniquely identifies a node in a Raft cluster. Zero is reserved to
// represent "no node" (unknown leader or no vote cast).
type NodeID uint64

// Role represents a Raft node's current consensus role.
type Role int

const (
	// RoleFollower indicates the node passively replicates log entries from a
	// leader and votes in elections.
	RoleFollower Role = iota
	// RoleCandidate indicates the node is soliciting votes (or pre-votes) to
	// become leader.
	RoleCandidate
	// RoleLeader indicates the node accepts client proposals and replicates log
	// entries to followers.
	RoleLeader
)

// String returns the human-readable name of the role.
func (r Role) String() string {
	switch r {
	case RoleFollower:
		return "follower"
	case RoleCandidate:
		return "candidate"
	case RoleLeader:
		return "leader"
	default:
		return fmt.Sprintf("Role(%d)", int(r))
	}
}

// LogEntry is a committed normal command entry in the replicated Raft log.
type LogEntry struct {
	Index   uint64
	Term    uint64
	Command []byte
}

// Transport delivers etcd Raft protocol messages between cluster peers.
// Implementations must be safe for concurrent use by multiple goroutines.
type Transport interface {
	// Send delivers msg to peer NodeID(msg.GetTo()).
	Send(ctx context.Context, msg *raftpb.Message) error
}

// Storage durably persists a Raft node's HardState (term, vote, commit),
// replicated log entries, and snapshots across restarts. Implementations must
// be safe for concurrent use.
type Storage interface {
	// Load restores the persisted HardState, log entries, and optional Snapshot.
	// On an empty store, Load returns (nil, nil, nil, nil).
	Load() (hardState *raftpb.HardState, entries []*raftpb.Entry, snapshot *raftpb.Snapshot, err error)
	// Save atomically persists any non-empty HardState, log entries (truncating
	// conflicting suffixes at or after entries[0].Index), and optional Snapshot.
	Save(hardState *raftpb.HardState, entries []*raftpb.Entry, snapshot *raftpb.Snapshot) error
	// Close releases underlying storage resources.
	Close() error
}

// ApplyFunc applies a committed normal log entry to the replicated state
// machine. Raft invokes ApplyFunc strictly sequentially in ascending Index
// order.
type ApplyFunc func(entry LogEntry) error

// Status is a point-in-time snapshot of a Node's consensus state.
type Status struct {
	ID          NodeID
	Role        Role
	Term        uint64
	LeaderID    NodeID
	CommitIndex uint64
	LastApplied uint64
	// LogLen is the index of the last entry stored in the local Raft log.
	LogLen uint64
}

var (
	// ErrNotLeader is returned when a leader-only operation is invoked on a
	// non-leader node, or when a leader loses leadership before committing a
	// proposal. Callers may inspect the leader hint using errors.As with
	// *NotLeaderError.
	ErrNotLeader = errors.New("raft: node is not leader")

	// ErrNodeStopped is returned when an operation is invoked on or aborted by
	// a stopped node.
	ErrNodeStopped = errors.New("raft: node stopped")

	// ErrAlreadyRunning is returned when Run is invoked while another Run call
	// is already active on the same node.
	ErrAlreadyRunning = errors.New("raft: node already running")
)

// NotLeaderError wraps ErrNotLeader with the node's current leader hint (0 if
// no leader is currently known).
type NotLeaderError struct {
	LeaderID NodeID
}

// Error implements error.
func (e *NotLeaderError) Error() string {
	if e.LeaderID == 0 {
		return ErrNotLeader.Error()
	}
	return fmt.Sprintf("%s (leader hint: %d)", ErrNotLeader.Error(), e.LeaderID)
}

// Unwrap returns ErrNotLeader so errors.Is(err, ErrNotLeader) succeeds.
func (e *NotLeaderError) Unwrap() error {
	return ErrNotLeader
}
