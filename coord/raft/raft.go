package raft

import (
	"bytes"
	"context"
	"crypto/rand"
	"encoding/binary"
	"errors"
	"fmt"
	mathrand "math/rand/v2"
	"slices"
	"sync"
	"time"
)

const (
	defaultElectionTimeoutMin = 150 * time.Millisecond
	defaultElectionTimeoutMax = 300 * time.Millisecond
	defaultHeartbeatInterval  = 50 * time.Millisecond
	defaultRPCTimeout         = 100 * time.Millisecond
)

// Config configures a Raft Node.
type Config struct {
	// ID is this node's unique, non-zero identifier.
	ID NodeID
	// Peers lists all cluster member IDs, including ID. Entries must be
	// non-zero and unique.
	Peers []NodeID
	// Transport sends Raft RPCs to peer nodes. Must be non-nil.
	Transport Transport
	// Storage optionally persists currentTerm, votedFor, and log entries
	// synchronously before RPC replies and elections. When nil, state is kept
	// in memory only.
	Storage Storage
	// Apply is invoked sequentially for every committed log entry. If nil,
	// committed entries are marked applied without calling a state machine.
	Apply ApplyFunc
	// ElectionTimeoutMin is the lower bound of the randomized per-term election
	// timeout. Defaults to 150ms when zero.
	ElectionTimeoutMin time.Duration
	// ElectionTimeoutMax is the upper bound of the randomized per-term election
	// timeout. Defaults to 300ms (or 2*ElectionTimeoutMin when Min is set).
	ElectionTimeoutMax time.Duration
	// HeartbeatInterval is how frequently a leader sends heartbeats when idle.
	// Defaults to 50ms when zero.
	HeartbeatInterval time.Duration
	// RPCTimeout bounds each outbound RequestVote and AppendEntries RPC.
	// Defaults to 100ms when zero.
	RPCTimeout time.Duration
}

type proposeResult struct {
	entry LogEntry
	err   error
}

type proposeWaiter struct {
	term uint64
	ch   chan proposeResult
}

// Node is a single member of a Raft consensus cluster. All exported methods are
// safe for concurrent use.
type Node struct {
	cfg   Config
	peers []NodeID

	// applyMu serializes state-machine Apply invocations so Apply is never
	// called while holding mu. Lock order is always applyMu -> mu.
	applyMu sync.Mutex

	mu sync.Mutex
	// Persistent Raft state (Figure 2).
	currentTerm uint64
	votedFor    NodeID
	log         []LogEntry // log[0] is sentinel {Index: 0, Term: 0}

	// Volatile Raft state.
	role        Role
	leaderID    NodeID
	commitIndex uint64
	lastApplied uint64
	nextIndex   map[NodeID]uint64
	matchIndex  map[NodeID]uint64

	// Replication & lifecycle coordination.
	running        bool
	lastContact    time.Time
	lastApplyErr   error
	lastPersistErr error
	waiters        map[uint64]*proposeWaiter
	replicating    map[NodeID]bool
	needReplicate  map[NodeID]bool
	rng            *mathrand.Rand

	electionResetCh chan struct{}
	replicateCh     chan struct{}
	roleChangedCh   chan struct{}
}

// New validates cfg and creates a new Raft Node initialized as a follower.
// Call Run to start election timers and leader heartbeats.
func New(cfg Config) (*Node, error) {
	if cfg.ID == 0 {
		return nil, errors.New("raft: node ID must be non-zero")
	}
	if len(cfg.Peers) == 0 {
		return nil, errors.New("raft: peers must be non-empty")
	}
	if cfg.Transport == nil {
		return nil, errors.New("raft: transport must be non-nil")
	}

	seen := make(map[NodeID]struct{}, len(cfg.Peers))
	foundSelf := false
	for _, p := range cfg.Peers {
		if p == 0 {
			return nil, errors.New("raft: peer ID must be non-zero")
		}
		if _, dup := seen[p]; dup {
			return nil, fmt.Errorf("raft: duplicate peer ID %d", p)
		}
		seen[p] = struct{}{}
		if p == cfg.ID {
			foundSelf = true
		}
	}
	if !foundSelf {
		return nil, fmt.Errorf("raft: peers must include self ID %d", cfg.ID)
	}

	if cfg.ElectionTimeoutMin < 0 || cfg.ElectionTimeoutMax < 0 {
		return nil, errors.New("raft: election timeouts must be non-negative")
	}
	if cfg.ElectionTimeoutMin == 0 {
		cfg.ElectionTimeoutMin = defaultElectionTimeoutMin
	}
	if cfg.ElectionTimeoutMax == 0 {
		if cfg.ElectionTimeoutMin == defaultElectionTimeoutMin {
			cfg.ElectionTimeoutMax = defaultElectionTimeoutMax
		} else {
			cfg.ElectionTimeoutMax = 2 * cfg.ElectionTimeoutMin
		}
	}
	if cfg.ElectionTimeoutMax < cfg.ElectionTimeoutMin {
		return nil, fmt.Errorf("raft: election timeout max (%v) < min (%v)", cfg.ElectionTimeoutMax, cfg.ElectionTimeoutMin)
	}
	if cfg.HeartbeatInterval < 0 {
		return nil, errors.New("raft: heartbeat interval must be non-negative")
	}
	if cfg.HeartbeatInterval == 0 {
		cfg.HeartbeatInterval = defaultHeartbeatInterval
	}
	if cfg.RPCTimeout < 0 {
		return nil, errors.New("raft: RPC timeout must be non-negative")
	}
	if cfg.RPCTimeout == 0 {
		cfg.RPCTimeout = defaultRPCTimeout
	}

	var seedBuf [16]byte
	if _, err := rand.Read(seedBuf[:]); err != nil {
		return nil, fmt.Errorf("raft: seed election rng: %w", err)
	}
	s1 := binary.LittleEndian.Uint64(seedBuf[:8])
	s2 := binary.LittleEndian.Uint64(seedBuf[8:])

	peers := slices.Clone(cfg.Peers)
	cfg.Peers = peers

	currentTerm := uint64(0)
	votedFor := NodeID(0)
	log := []LogEntry{{Index: 0, Term: 0}}
	if cfg.Storage != nil {
		term, vf, entries, err := cfg.Storage.Load()
		if err != nil {
			return nil, fmt.Errorf("raft: load storage: %w", err)
		}
		for i, e := range entries {
			wantIdx := uint64(i + 1)
			if e.Index != wantIdx {
				return nil, fmt.Errorf("raft: storage log entry %d has index %d, want %d", i, e.Index, wantIdx)
			}
			log = append(log, cloneLogEntry(e))
		}
		currentTerm = term
		votedFor = vf
	}

	return &Node{
		cfg:             cfg,
		peers:           peers,
		currentTerm:     currentTerm,
		votedFor:        votedFor,
		log:             log,
		role:            RoleFollower,
		nextIndex:       make(map[NodeID]uint64, len(peers)),
		matchIndex:      make(map[NodeID]uint64, len(peers)),
		waiters:         make(map[uint64]*proposeWaiter),
		replicating:     make(map[NodeID]bool, len(peers)),
		needReplicate:   make(map[NodeID]bool, len(peers)),
		rng:             mathrand.New(mathrand.NewPCG(s1, s2)),
		electionResetCh: make(chan struct{}, 1),
		replicateCh:     make(chan struct{}, 1),
		roleChangedCh:   make(chan struct{}, 1),
	}, nil
}

// Status returns a consistent point-in-time snapshot of the node's state.
func (n *Node) Status() Status {
	n.mu.Lock()
	defer n.mu.Unlock()
	return Status{
		ID:          n.cfg.ID,
		Role:        n.role,
		Term:        n.currentTerm,
		LeaderID:    n.leaderID,
		CommitIndex: n.commitIndex,
		LastApplied: n.lastApplied,
		LogLen:      n.lastLogIndexLocked(),
	}
}

// LogSnapshot returns a deep copy of all non-sentinel log entries
// (indices 1..LogLen).
func (n *Node) LogSnapshot() []LogEntry {
	n.mu.Lock()
	defer n.mu.Unlock()
	return cloneLogEntries(n.log[1:])
}

// HandleRequestVote processes an incoming RequestVote RPC according to Raft
// Sections 5.2 and 5.4.1, enforcing at-most-one-vote-per-term and the
// up-to-date log restriction.
func (n *Node) HandleRequestVote(args RequestVoteArgs) RequestVoteReply {
	n.mu.Lock()
	defer n.mu.Unlock()

	if args.Term < n.currentTerm {
		return RequestVoteReply{Term: n.currentTerm, VoteGranted: false}
	}

	prevTerm, prevVotedFor := n.currentTerm, n.votedFor
	prevRole, prevLeader := n.role, n.leaderID
	dirty := false

	if args.Term > n.currentTerm {
		n.becomeFollowerLocked(args.Term, 0)
		dirty = true
	}

	if args.CandidateID == 0 {
		if dirty {
			if err := n.persistLocked(); err != nil {
				n.currentTerm, n.votedFor = prevTerm, prevVotedFor
				n.role, n.leaderID = prevRole, prevLeader
			}
		}
		return RequestVoteReply{Term: n.currentTerm, VoteGranted: false}
	}

	canVote := n.votedFor == 0 || n.votedFor == args.CandidateID
	lastIdx, lastTerm := n.lastLogIndexAndTermLocked()
	logUpToDate := args.LastLogTerm > lastTerm || (args.LastLogTerm == lastTerm && args.LastLogIndex >= lastIdx)
	grant := canVote && logUpToDate

	if grant && n.votedFor != args.CandidateID {
		n.votedFor = args.CandidateID
		dirty = true
	}

	if dirty {
		if err := n.persistLocked(); err != nil {
			n.currentTerm, n.votedFor = prevTerm, prevVotedFor
			n.role, n.leaderID = prevRole, prevLeader
			return RequestVoteReply{Term: n.currentTerm, VoteGranted: false}
		}
	}

	if grant {
		n.resetElectionTimerLocked()
		return RequestVoteReply{Term: n.currentTerm, VoteGranted: true}
	}
	return RequestVoteReply{Term: n.currentTerm, VoteGranted: false}
}

// HandleAppendEntries processes an incoming AppendEntries RPC according to Raft
// Section 5.3, verifying log consistency, truncating only conflicting
// uncommitted entries, advancing commitIndex, and applying newly committed
// entries sequentially.
func (n *Node) HandleAppendEntries(args AppendEntriesArgs) AppendEntriesReply {
	n.mu.Lock()

	if args.Term < n.currentTerm {
		reply := AppendEntriesReply{Term: n.currentTerm, Success: false}
		n.mu.Unlock()
		return reply
	}

	prevTerm, prevVotedFor := n.currentTerm, n.votedFor
	dirty := false

	if args.Term > n.currentTerm {
		n.becomeFollowerLocked(args.Term, args.LeaderID)
		dirty = true
	} else {
		if n.role != RoleFollower {
			n.stepDownSameTermLocked(args.LeaderID)
		} else {
			n.leaderID = args.LeaderID
		}
	}
	n.resetElectionTimerLocked()

	lastIdx := n.lastLogIndexLocked()
	if args.PrevLogIndex > lastIdx {
		if dirty {
			if err := n.persistLocked(); err != nil {
				n.currentTerm, n.votedFor = prevTerm, prevVotedFor
			}
		}
		reply := AppendEntriesReply{
			Term:          n.currentTerm,
			Success:       false,
			ConflictIndex: lastIdx + 1,
		}
		n.mu.Unlock()
		return reply
	}

	if n.log[args.PrevLogIndex].Term != args.PrevLogTerm {
		conflictTerm := n.log[args.PrevLogIndex].Term
		conflictIdx := args.PrevLogIndex
		for conflictIdx > 1 && n.log[conflictIdx-1].Term == conflictTerm {
			conflictIdx--
		}
		if dirty {
			if err := n.persistLocked(); err != nil {
				n.currentTerm, n.votedFor = prevTerm, prevVotedFor
			}
		}
		reply := AppendEntriesReply{
			Term:          n.currentTerm,
			Success:       false,
			ConflictIndex: conflictIdx,
			ConflictTerm:  conflictTerm,
		}
		n.mu.Unlock()
		return reply
	}

	prevLogLen := len(n.log)
	var truncatedTail []LogEntry
	truncatedAt := -1

	for i, entry := range args.Entries {
		idx := args.PrevLogIndex + 1 + uint64(i)
		entry.Index = idx
		if idx <= n.lastLogIndexLocked() {
			if n.log[idx].Term != entry.Term {
				// Committed entries must never be truncated or overwritten.
				if idx <= n.commitIndex {
					if truncatedAt >= 0 {
						n.log = append(n.log[:truncatedAt], truncatedTail...)
					} else {
						n.log = n.log[:prevLogLen]
					}
					if dirty && prevTerm != n.currentTerm {
						if err := n.persistLocked(); err != nil {
							n.currentTerm, n.votedFor = prevTerm, prevVotedFor
						}
					}
					reply := AppendEntriesReply{
						Term:          n.currentTerm,
						Success:       false,
						ConflictIndex: n.commitIndex + 1,
					}
					n.mu.Unlock()
					return reply
				}
				if truncatedAt < 0 {
					truncatedAt = int(idx)
					truncatedTail = cloneLogEntries(n.log[idx:])
				}
				n.log = n.log[:idx]
				n.log = append(n.log, cloneLogEntry(entry))
				dirty = true
			}
		} else {
			n.log = append(n.log, cloneLogEntry(entry))
			dirty = true
		}
	}

	if dirty {
		if err := n.persistLocked(); err != nil {
			if truncatedAt >= 0 {
				n.log = append(n.log[:truncatedAt], truncatedTail...)
			} else {
				n.log = n.log[:prevLogLen]
			}
			n.currentTerm, n.votedFor = prevTerm, prevVotedFor
			reply := AppendEntriesReply{Term: n.currentTerm, Success: false}
			n.mu.Unlock()
			return reply
		}
	}

	shouldApply := false
	lastNewEntryIdx := args.PrevLogIndex + uint64(len(args.Entries))
	if args.LeaderCommit > n.commitIndex {
		newCommit := min(args.LeaderCommit, lastNewEntryIdx)
		if newCommit > n.commitIndex {
			n.commitIndex = newCommit
			shouldApply = true
		}
	}

	reply := AppendEntriesReply{Term: n.currentTerm, Success: true}
	n.mu.Unlock()

	if shouldApply {
		n.applyCommitted()
	}
	return reply
}

// Propose appends command to the leader's log and blocks until a strict
// majority quorum commits the entry and Apply completes, or until ctx is
// cancelled or the node loses leadership.
//
// If the node is not the leader, Propose returns *NotLeaderError (matching
// ErrNotLeader via errors.Is) containing the known leader hint.
func (n *Node) Propose(ctx context.Context, command []byte) (LogEntry, error) {
	if err := ctx.Err(); err != nil {
		return LogEntry{}, err
	}

	n.mu.Lock()
	if n.role != RoleLeader {
		hint := n.leaderID
		n.mu.Unlock()
		return LogEntry{}, &NotLeaderError{LeaderID: hint}
	}

	idx := n.lastLogIndexLocked() + 1
	term := n.currentTerm
	entry := LogEntry{
		Index:   idx,
		Term:    term,
		Command: bytes.Clone(command),
	}
	n.log = append(n.log, entry)
	if err := n.persistLocked(); err != nil {
		n.log = n.log[:len(n.log)-1]
		n.mu.Unlock()
		return LogEntry{}, fmt.Errorf("raft: persist proposed entry: %w", err)
	}

	ch := make(chan proposeResult, 1)
	n.waiters[idx] = &proposeWaiter{term: term, ch: ch}

	if len(n.peers) == 1 {
		advanced := n.advanceCommitIndexLocked()
		n.mu.Unlock()
		if advanced {
			n.applyCommitted()
		}
		res := <-ch
		return res.entry, res.err
	}

	n.signalLocked(n.replicateCh)
	n.mu.Unlock()

	select {
	case res := <-ch:
		return res.entry, res.err
	case <-ctx.Done():
		n.mu.Lock()
		if w, ok := n.waiters[idx]; ok && w.ch == ch {
			delete(n.waiters, idx)
		}
		n.mu.Unlock()
		return LogEntry{}, ctx.Err()
	}
}

// Run drives the node's election timers and leader heartbeat/replication loop
// until ctx is cancelled. All background RPC goroutines are awaited before Run
// returns. A stopped node may be restarted by calling Run again with a fresh
// context.
func (n *Node) Run(ctx context.Context) error {
	n.mu.Lock()
	if n.running {
		n.mu.Unlock()
		return ErrAlreadyRunning
	}
	n.running = true
	n.lastContact = time.Now()
	n.mu.Unlock()

	runCtx, runCancel := context.WithCancel(ctx)
	var wg sync.WaitGroup

	defer func() {
		runCancel()
		wg.Wait()
		n.mu.Lock()
		n.running = false
		n.role = RoleFollower
		n.leaderID = 0
		n.failWaitersLocked(ErrNodeStopped)
		n.mu.Unlock()
	}()

	for {
		if runCtx.Err() != nil {
			return ctx.Err()
		}

		n.mu.Lock()
		role := n.role
		n.mu.Unlock()

		if role == RoleLeader {
			n.runLeaderLoop(runCtx, &wg)
		} else {
			n.runElectionLoop(runCtx, &wg)
		}
	}
}

func (n *Node) runElectionLoop(ctx context.Context, wg *sync.WaitGroup) {
	timeout := n.nextElectionTimeout()
	timer := time.NewTimer(timeout)
	defer timer.Stop()

	for {
		select {
		case <-ctx.Done():
			return
		case <-n.roleChangedCh:
			return
		case <-n.electionResetCh:
			if !timer.Stop() {
				select {
				case <-timer.C:
				default:
				}
			}
			timeout = n.nextElectionTimeout()
			timer.Reset(timeout)
		case <-timer.C:
			n.mu.Lock()
			if n.role == RoleLeader {
				n.mu.Unlock()
				return
			}
			// Guard against a heartbeat that arrived just as the timer fired.
			elapsed := time.Since(n.lastContact)
			if elapsed < timeout {
				remaining := timeout - elapsed
				n.mu.Unlock()
				timer.Reset(remaining)
				continue
			}
			n.mu.Unlock()

			n.startElection(ctx, wg)

			n.mu.Lock()
			isLeader := n.role == RoleLeader
			n.mu.Unlock()
			if isLeader {
				return
			}
			timeout = n.nextElectionTimeout()
			timer.Reset(timeout)
		}
	}
}

func (n *Node) runLeaderLoop(ctx context.Context, wg *sync.WaitGroup) {
	// Assert leadership immediately upon election.
	n.broadcastAppendEntries(ctx, wg)

	ticker := time.NewTicker(n.cfg.HeartbeatInterval)
	defer ticker.Stop()

	for {
		select {
		case <-ctx.Done():
			return
		case <-n.roleChangedCh:
			n.mu.Lock()
			stillLeader := n.role == RoleLeader
			n.mu.Unlock()
			if !stillLeader {
				return
			}
		case <-n.replicateCh:
			n.broadcastAppendEntries(ctx, wg)
		case <-ticker.C:
			n.broadcastAppendEntries(ctx, wg)
		}
	}
}

func (n *Node) startElection(ctx context.Context, wg *sync.WaitGroup) {
	n.mu.Lock()
	if n.role == RoleLeader {
		n.mu.Unlock()
		return
	}
	prevTerm, prevVotedFor := n.currentTerm, n.votedFor
	prevRole, prevLeader := n.role, n.leaderID

	n.currentTerm++
	n.role = RoleCandidate
	n.votedFor = n.cfg.ID
	n.leaderID = 0
	if err := n.persistLocked(); err != nil {
		n.currentTerm, n.votedFor = prevTerm, prevVotedFor
		n.role, n.leaderID = prevRole, prevLeader
		n.mu.Unlock()
		return
	}
	n.lastContact = time.Now()

	term := n.currentTerm
	lastIdx, lastTerm := n.lastLogIndexAndTermLocked()

	if len(n.peers) == 1 {
		n.becomeLeaderLocked()
		n.mu.Unlock()
		return
	}
	n.mu.Unlock()

	args := RequestVoteArgs{
		Term:         term,
		CandidateID:  n.cfg.ID,
		LastLogIndex: lastIdx,
		LastLogTerm:  lastTerm,
	}

	votes := 1 // self vote
	for _, peer := range n.peers {
		if peer == n.cfg.ID {
			continue
		}
		wg.Add(1)
		go func(target NodeID) {
			defer wg.Done()
			rpcCtx, cancel := context.WithTimeout(ctx, n.cfg.RPCTimeout)
			defer cancel()

			reply, err := n.cfg.Transport.SendRequestVote(rpcCtx, target, args)
			if err != nil {
				return
			}

			n.mu.Lock()
			defer n.mu.Unlock()

			if reply.Term > n.currentTerm {
				n.becomeFollowerLocked(reply.Term, 0)
				_ = n.persistLocked() // Recorded in n.lastPersistErr; stepping down cannot be undone.
				return
			}
			if n.role != RoleCandidate || n.currentTerm != term {
				return
			}
			if !reply.VoteGranted {
				return
			}
			votes++
			if 2*votes > len(n.peers) {
				n.becomeLeaderLocked()
			}
		}(peer)
	}
}

func (n *Node) broadcastAppendEntries(ctx context.Context, wg *sync.WaitGroup) {
	for _, peer := range n.peers {
		if peer == n.cfg.ID {
			continue
		}

		n.mu.Lock()
		if n.role != RoleLeader {
			n.mu.Unlock()
			return
		}
		if n.replicating[peer] {
			n.needReplicate[peer] = true
			n.mu.Unlock()
			continue
		}
		n.replicating[peer] = true
		n.needReplicate[peer] = false
		n.mu.Unlock()

		wg.Add(1)
		go func(target NodeID) {
			defer wg.Done()
			n.replicatePeerLoop(ctx, target)
		}(peer)
	}
}

func (n *Node) replicatePeerLoop(ctx context.Context, target NodeID) {
	for {
		if ctx.Err() != nil {
			n.finishReplicating(target)
			return
		}

		n.mu.Lock()
		if n.role != RoleLeader {
			n.replicating[target] = false
			n.needReplicate[target] = false
			n.mu.Unlock()
			return
		}
		nextIdx := n.nextIndex[target]
		lastIdx := n.lastLogIndexLocked()
		if nextIdx < 1 {
			nextIdx = 1
		}
		if nextIdx > lastIdx+1 {
			nextIdx = lastIdx + 1
		}
		prevIdx := nextIdx - 1
		prevTerm := n.log[prevIdx].Term
		entries := cloneLogEntries(n.log[nextIdx:])
		args := AppendEntriesArgs{
			Term:         n.currentTerm,
			LeaderID:     n.cfg.ID,
			PrevLogIndex: prevIdx,
			PrevLogTerm:  prevTerm,
			Entries:      entries,
			LeaderCommit: n.commitIndex,
		}
		n.mu.Unlock()

		rpcCtx, cancel := context.WithTimeout(ctx, n.cfg.RPCTimeout)
		reply, err := n.cfg.Transport.SendAppendEntries(rpcCtx, target, args)
		cancel()

		if err != nil {
			n.finishReplicating(target)
			return
		}

		shouldApply := false
		shouldContinue := false

		n.mu.Lock()
		if reply.Term > n.currentTerm {
			n.becomeFollowerLocked(reply.Term, 0)
			_ = n.persistLocked() // Recorded in n.lastPersistErr; stepping down cannot be undone.
			n.replicating[target] = false
			n.needReplicate[target] = false
			n.mu.Unlock()
			return
		}
		if n.role != RoleLeader || n.currentTerm != args.Term {
			n.replicating[target] = false
			n.needReplicate[target] = false
			n.mu.Unlock()
			return
		}

		if reply.Success {
			newMatch := args.PrevLogIndex + uint64(len(args.Entries))
			if newMatch > n.matchIndex[target] {
				n.matchIndex[target] = newMatch
			}
			if newMatch+1 > n.nextIndex[target] {
				n.nextIndex[target] = newMatch + 1
			}
			if n.advanceCommitIndexLocked() {
				shouldApply = true
				n.signalLocked(n.replicateCh)
			}
			if n.needReplicate[target] || n.nextIndex[target] <= n.lastLogIndexLocked() {
				n.needReplicate[target] = false
				shouldContinue = true
			} else {
				n.replicating[target] = false
			}
		} else {
			prevNext := n.nextIndex[target]
			n.rollbackNextIndexLocked(target, reply)
			if n.nextIndex[target] < prevNext {
				n.needReplicate[target] = false
				shouldContinue = true
			} else if n.needReplicate[target] {
				n.needReplicate[target] = false
				shouldContinue = true
			} else {
				n.replicating[target] = false
			}
		}
		n.mu.Unlock()

		if shouldApply {
			n.applyCommitted()
		}
		if !shouldContinue {
			return
		}
	}
}

func (n *Node) finishReplicating(target NodeID) {
	n.mu.Lock()
	n.replicating[target] = false
	n.needReplicate[target] = false
	n.mu.Unlock()
}

func (n *Node) rollbackNextIndexLocked(target NodeID, reply AppendEntriesReply) {
	if reply.ConflictTerm == 0 {
		if reply.ConflictIndex > 0 {
			n.nextIndex[target] = reply.ConflictIndex
		} else {
			n.nextIndex[target] = 1
		}
		return
	}

	lastWithTerm := uint64(0)
	for i := n.lastLogIndexLocked(); i >= 1; i-- {
		if n.log[i].Term == reply.ConflictTerm {
			lastWithTerm = i
			break
		}
	}
	if lastWithTerm > 0 {
		n.nextIndex[target] = lastWithTerm + 1
	} else if reply.ConflictIndex > 0 {
		n.nextIndex[target] = reply.ConflictIndex
	} else {
		n.nextIndex[target] = 1
	}
}

func (n *Node) advanceCommitIndexLocked() bool {
	if n.role != RoleLeader {
		return false
	}
	lastIdx := n.lastLogIndexLocked()
	for idx := lastIdx; idx > n.commitIndex; idx-- {
		// Raft Section 5.4.2: a leader may only commit entries from its own
		// term by quorum counting; prior-term entries commit indirectly.
		if n.log[idx].Term != n.currentTerm {
			continue
		}
		matchCount := 1 // self
		for _, peer := range n.peers {
			if peer == n.cfg.ID {
				continue
			}
			if n.matchIndex[peer] >= idx {
				matchCount++
			}
		}
		if 2*matchCount > len(n.peers) {
			n.commitIndex = idx
			return true
		}
	}
	return false
}

func (n *Node) applyCommitted() {
	n.applyMu.Lock()
	defer n.applyMu.Unlock()

	for {
		n.mu.Lock()
		if n.lastApplied >= n.commitIndex {
			n.mu.Unlock()
			return
		}
		nextIdx := n.lastApplied + 1
		entry := cloneLogEntry(n.log[nextIdx])
		n.mu.Unlock()

		var applyErr error
		if n.cfg.Apply != nil {
			applyErr = n.cfg.Apply(entry)
		}

		n.mu.Lock()
		n.lastApplied = nextIdx
		if applyErr != nil {
			n.lastApplyErr = applyErr
		}
		if w, ok := n.waiters[nextIdx]; ok {
			delete(n.waiters, nextIdx)
			if entry.Term == w.term {
				w.ch <- proposeResult{entry: cloneLogEntry(entry), err: applyErr}
			} else {
				w.ch <- proposeResult{err: &NotLeaderError{LeaderID: n.leaderID}}
			}
		}
		n.mu.Unlock()
	}
}

func (n *Node) becomeFollowerLocked(term uint64, leaderID NodeID) {
	wasLeader := n.role == RoleLeader
	n.currentTerm = term
	n.votedFor = 0
	n.role = RoleFollower
	n.leaderID = leaderID
	n.failWaitersLocked(&NotLeaderError{LeaderID: leaderID})
	if wasLeader {
		n.signalLocked(n.roleChangedCh)
	}
}

func (n *Node) stepDownSameTermLocked(leaderID NodeID) {
	wasLeader := n.role == RoleLeader
	n.role = RoleFollower
	n.leaderID = leaderID
	n.failWaitersLocked(&NotLeaderError{LeaderID: leaderID})
	if wasLeader {
		n.signalLocked(n.roleChangedCh)
	}
}

func (n *Node) becomeLeaderLocked() {
	n.role = RoleLeader
	n.leaderID = n.cfg.ID
	lastIdx := n.lastLogIndexLocked()
	for _, peer := range n.peers {
		n.nextIndex[peer] = lastIdx + 1
		n.matchIndex[peer] = 0
	}
	n.matchIndex[n.cfg.ID] = lastIdx
	n.signalLocked(n.roleChangedCh)
}

func (n *Node) failWaitersLocked(err error) {
	for idx, w := range n.waiters {
		w.ch <- proposeResult{err: err}
		delete(n.waiters, idx)
	}
}

func (n *Node) resetElectionTimerLocked() {
	n.lastContact = time.Now()
	n.signalLocked(n.electionResetCh)
}

func (n *Node) nextElectionTimeout() time.Duration {
	n.mu.Lock()
	defer n.mu.Unlock()
	spread := n.cfg.ElectionTimeoutMax - n.cfg.ElectionTimeoutMin
	if spread <= 0 {
		return n.cfg.ElectionTimeoutMin
	}
	return n.cfg.ElectionTimeoutMin + time.Duration(n.rng.Int64N(int64(spread)+1))
}

func (n *Node) lastLogIndexLocked() uint64 {
	return uint64(len(n.log) - 1)
}

func (n *Node) lastLogIndexAndTermLocked() (uint64, uint64) {
	idx := uint64(len(n.log) - 1)
	return idx, n.log[idx].Term
}

func (n *Node) persistLocked() error {
	if n.cfg.Storage == nil {
		return nil
	}
	err := n.cfg.Storage.SaveState(n.currentTerm, n.votedFor, n.log[1:])
	if err != nil {
		n.lastPersistErr = err
	}
	return err
}

func (n *Node) signalLocked(ch chan struct{}) {
	select {
	case ch <- struct{}{}:
	default:
	}
}
