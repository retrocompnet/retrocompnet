// Package raft implements a pure-Go Raft consensus protocol for coordinator
// clusters.
package raft

import (
	"bytes"
	"context"
	"errors"
	"fmt"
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
	// RoleCandidate indicates the node is soliciting votes to become leader.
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

// LogEntry is a single entry in the replicated Raft log. Entries are 1-indexed;
// index 0 is reserved for the internal sentinel entry {Index: 0, Term: 0}.
type LogEntry struct {
	Index   uint64
	Term    uint64
	Command []byte
}

func cloneLogEntry(e LogEntry) LogEntry {
	return LogEntry{
		Index:   e.Index,
		Term:    e.Term,
		Command: bytes.Clone(e.Command),
	}
}

func cloneLogEntries(entries []LogEntry) []LogEntry {
	if len(entries) == 0 {
		return nil
	}
	out := make([]LogEntry, len(entries))
	for i, e := range entries {
		out[i] = cloneLogEntry(e)
	}
	return out
}

// RequestVoteArgs holds the arguments for the Raft RequestVote RPC (Section 5.2).
type RequestVoteArgs struct {
	Term         uint64
	CandidateID  NodeID
	LastLogIndex uint64
	LastLogTerm  uint64
}

// RequestVoteReply holds the response for the Raft RequestVote RPC.
type RequestVoteReply struct {
	Term        uint64
	VoteGranted bool
}

// AppendEntriesArgs holds the arguments for the Raft AppendEntries RPC (Section 5.3).
type AppendEntriesArgs struct {
	Term         uint64
	LeaderID     NodeID
	PrevLogIndex uint64
	PrevLogTerm  uint64
	Entries      []LogEntry
	LeaderCommit uint64
}

// AppendEntriesReply holds the response for the Raft AppendEntries RPC,
// including fast-rollback hints (ConflictIndex and ConflictTerm) when Success
// is false.
type AppendEntriesReply struct {
	Term          uint64
	Success       bool
	ConflictIndex uint64
	ConflictTerm  uint64
}

// Transport delivers Raft RPCs between cluster peers. Implementations must be
// safe for concurrent use by multiple goroutines.
type Transport interface {
	// SendRequestVote sends a RequestVote RPC to target.
	SendRequestVote(ctx context.Context, target NodeID, args RequestVoteArgs) (RequestVoteReply, error)
	// SendAppendEntries sends an AppendEntries RPC to target.
	SendAppendEntries(ctx context.Context, target NodeID, args AppendEntriesArgs) (AppendEntriesReply, error)
}

// Storage durably persists a Raft node's hard state (currentTerm, votedFor)
// and replicated log entries across restarts. Log entries passed to SaveState
// and returned by Load are 1-indexed (excluding the internal index-0 sentinel).
// Implementations must be safe for concurrent use.
type Storage interface {
	// Load restores the persisted currentTerm, votedFor, and 1-indexed log
	// entries. On an empty store, Load returns (0, 0, nil, nil).
	Load() (term uint64, votedFor NodeID, log []LogEntry, err error)
	// SaveState atomically persists term, votedFor, and the full 1-indexed log.
	SaveState(term uint64, votedFor NodeID, log []LogEntry) error
	// Close releases underlying storage resources.
	Close() error
}

// ApplyFunc applies a committed log entry to the replicated state machine.
// Raft invokes ApplyFunc strictly sequentially in ascending Index order.
type ApplyFunc func(entry LogEntry) error

// Status is a point-in-time snapshot of a Node's consensus state.
type Status struct {
	ID          NodeID
	Role        Role
	Term        uint64
	LeaderID    NodeID
	CommitIndex uint64
	LastApplied uint64
	// LogLen is the number of non-sentinel entries in the log (equal to the
	// index of the last log entry).
	LogLen uint64
}

var (
	// ErrNotLeader is returned when a leader-only operation is invoked on a
	// non-leader node, or when a leader loses leadership before committing a
	// proposal. Callers may inspect the leader hint using errors.As with
	// *NotLeaderError.
	ErrNotLeader = errors.New("raft: node is not leader")

	// ErrNodeStopped is returned when a pending operation is aborted because
	// the node's Run loop terminated.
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
