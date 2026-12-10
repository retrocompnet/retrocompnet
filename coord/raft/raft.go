package raft

import (
	"bytes"
	"context"
	"crypto/rand"
	"encoding/binary"
	"errors"
	"fmt"
	"log/slog"
	"slices"
	"sync"
	"sync/atomic"
	"time"

	etcdraft "go.etcd.io/raft/v3"
	"go.etcd.io/raft/v3/raftpb"
	"google.golang.org/protobuf/proto"
)

const (
	defaultTickInterval    = 25 * time.Millisecond
	defaultElectionTick    = 10
	defaultHeartbeatTick   = 1
	defaultRPCTimeout      = time.Second
	defaultMaxSizePerMsg   = 1 << 20
	defaultMaxInflightMsgs = 256
	peerSendQueueSize      = 256

	// Binary framing header prepended to user proposals so committed entries
	// can be matched back to the originating Node.Propose waiter with zero
	// reflection overhead:
	//   v1 (legacy): 2-byte magic + 1-byte version + 8-byte originID +
	//                8-byte proposalID (19 bytes; decoded with sessionID=0).
	//   v2 (current): 2-byte magic + 1-byte version + 8-byte originID +
	//                 8-byte boot sessionID + 8-byte proposalID (27 bytes).
	proposalFrameMagic0    = 0x52 // 'R'
	proposalFrameMagic1    = 0x43 // 'C'
	proposalFrameVersionV1 = 0x01
	proposalHeaderLenV1    = 19
	proposalFrameVersionV2 = 0x02
	proposalHeaderLenV2    = 27
)

// Config configures a Raft Node backed by go.etcd.io/raft/v3.
type Config struct {
	// ID is this node's unique, non-zero identifier.
	ID NodeID
	// Peers lists all initial cluster voter IDs, including ID. Entries must be
	// non-zero and unique.
	Peers []NodeID
	// Transport delivers etcd Raft messages to peer nodes. Must be non-nil.
	Transport Transport
	// Storage optionally persists HardState, log entries, and snapshots
	// synchronously before sending outbound messages or applying committed
	// entries. When nil, state is kept in memory only.
	Storage Storage
	// Apply is invoked sequentially for every committed non-empty normal entry.
	// If nil, committed entries are marked applied without calling a state
	// machine.
	Apply ApplyFunc
	// TickInterval is the period of the logical Raft clock driving elections
	// and heartbeats. Defaults to 25ms when zero.
	TickInterval time.Duration
	// ElectionTick is the number of ticks without leader contact before
	// starting an election. Must be greater than HeartbeatTick. Defaults to 10
	// when zero.
	ElectionTick int
	// HeartbeatTick is the number of ticks between leader heartbeats. Defaults
	// to 1 when zero.
	HeartbeatTick int
	// RPCTimeout bounds each outbound Transport.Send call. Defaults to 1s when
	// zero.
	RPCTimeout time.Duration
	// Logger optionally receives internal etcd Raft log messages. When nil,
	// internal etcd Raft logs are discarded.
	Logger *slog.Logger
}

type proposeResult struct {
	entry LogEntry
	err   error
}

// Node is a single member of a Raft consensus cluster backed by
// go.etcd.io/raft/v3. All exported methods are safe for concurrent use.
type Node struct {
	cfg        Config
	peers      []NodeID
	memStorage *etcdraft.MemoryStorage
	sessionID  uint64

	nextProposalID atomic.Uint64

	mu          sync.Mutex
	etcdNode    etcdraft.Node
	running     bool
	role        Role
	term        uint64
	leaderID    NodeID
	commitIndex uint64
	lastApplied uint64
	logLen      uint64
	waiters     map[uint64]chan proposeResult
}

// New validates cfg, hydrates the in-memory etcd Raft storage from cfg.Storage
// (if provided), and returns a Node ready for Run.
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

	if cfg.TickInterval < 0 {
		return nil, errors.New("raft: tick interval must be non-negative")
	}
	if cfg.TickInterval == 0 {
		cfg.TickInterval = defaultTickInterval
	}
	if cfg.ElectionTick < 0 {
		return nil, errors.New("raft: election tick must be non-negative")
	}
	if cfg.HeartbeatTick < 0 {
		return nil, errors.New("raft: heartbeat tick must be non-negative")
	}
	if cfg.HeartbeatTick == 0 {
		cfg.HeartbeatTick = defaultHeartbeatTick
	}
	if cfg.ElectionTick == 0 {
		cfg.ElectionTick = defaultElectionTick
	}
	if cfg.ElectionTick <= cfg.HeartbeatTick {
		return nil, fmt.Errorf("raft: election tick (%d) must be greater than heartbeat tick (%d)", cfg.ElectionTick, cfg.HeartbeatTick)
	}
	if cfg.RPCTimeout < 0 {
		return nil, errors.New("raft: RPC timeout must be non-negative")
	}
	if cfg.RPCTimeout == 0 {
		cfg.RPCTimeout = defaultRPCTimeout
	}

	peers := slices.Clone(cfg.Peers)
	slices.Sort(peers)
	cfg.Peers = peers

	memStorage := etcdraft.NewMemoryStorage()
	voters := make([]uint64, len(peers))
	for i, p := range peers {
		voters[i] = uint64(p)
	}

	var hs *raftpb.HardState
	var entries []*raftpb.Entry
	var snap *raftpb.Snapshot
	if cfg.Storage != nil {
		var err error
		hs, entries, snap, err = cfg.Storage.Load()
		if err != nil {
			return nil, fmt.Errorf("raft: load storage: %w", err)
		}
	}

	if !etcdraft.IsEmptySnap(snap) {
		if err := memStorage.ApplySnapshot(snap); err != nil {
			return nil, fmt.Errorf("raft: restore snapshot: %w", err)
		}
	} else {
		// Seed initial voter membership via an empty bootstrap snapshot
		// (index 0, term 0) as recommended by go.etcd.io/raft/v3 so fresh
		// clusters and crash-restarted nodes share one RestartNode path
		// without injecting synthetic ConfChange entries into indices 1..N.
		bootstrapSnap := &raftpb.Snapshot{
			Metadata: &raftpb.SnapshotMetadata{
				ConfState: &raftpb.ConfState{Voters: voters},
			},
		}
		if err := memStorage.ApplySnapshot(bootstrapSnap); err != nil {
			return nil, fmt.Errorf("raft: bootstrap conf state: %w", err)
		}
	}

	if !etcdraft.IsEmptyHardState(hs) {
		if err := memStorage.SetHardState(hs); err != nil {
			return nil, fmt.Errorf("raft: restore hard state: %w", err)
		}
	}

	if len(entries) > 0 {
		firstIdx, err := memStorage.FirstIndex()
		if err != nil {
			return nil, fmt.Errorf("raft: storage first index: %w", err)
		}
		if entries[0].GetIndex() > firstIdx {
			return nil, fmt.Errorf("raft: storage entries start at index %d, want <= %d", entries[0].GetIndex(), firstIdx)
		}
		for i := 1; i < len(entries); i++ {
			if entries[i].GetIndex() != entries[i-1].GetIndex()+1 {
				return nil, fmt.Errorf("raft: storage entries non-contiguous at %d -> %d", entries[i-1].GetIndex(), entries[i].GetIndex())
			}
		}
		if err := memStorage.Append(entries); err != nil {
			return nil, fmt.Errorf("raft: restore log entries: %w", err)
		}
	}

	lastIdx, err := memStorage.LastIndex()
	if err != nil {
		return nil, fmt.Errorf("raft: storage last index: %w", err)
	}
	sessionID, err := randomNonZeroUint64()
	if err != nil {
		return nil, fmt.Errorf("raft: generate boot session ID: %w", err)
	}

	return &Node{
		cfg:         cfg,
		peers:       peers,
		memStorage:  memStorage,
		sessionID:   sessionID,
		role:        RoleFollower,
		term:        hs.GetTerm(),
		commitIndex: hs.GetCommit(),
		lastApplied: snap.GetMetadata().GetIndex(),
		logLen:      lastIdx,
		waiters:     make(map[uint64]chan proposeResult),
	}, nil
}

// Status returns a consistent point-in-time snapshot of the node's state.
func (n *Node) Status() Status {
	n.mu.Lock()
	defer n.mu.Unlock()
	return Status{
		ID:          n.cfg.ID,
		Role:        n.role,
		Term:        n.term,
		LeaderID:    n.leaderID,
		CommitIndex: n.commitIndex,
		LastApplied: n.lastApplied,
		LogLen:      n.logLen,
	}
}

// LogSnapshot returns a deep copy of all non-empty normal command entries
// currently stored in the local Raft log, with internal proposal framing
// stripped.
func (n *Node) LogSnapshot() []LogEntry {
	firstIdx, err := n.memStorage.FirstIndex()
	if err != nil {
		return nil
	}
	lastIdx, err := n.memStorage.LastIndex()
	if err != nil || lastIdx < firstIdx {
		return nil
	}
	raw, err := n.memStorage.Entries(firstIdx, lastIdx+1, ^uint64(0))
	if err != nil {
		return nil
	}
	out := make([]LogEntry, 0, len(raw))
	for _, e := range raw {
		if e.GetType() != raftpb.EntryNormal || len(e.GetData()) == 0 {
			continue
		}
		_, _, _, cmd := unframeProposal(e.GetData())
		out = append(out, LogEntry{
			Index:   e.GetIndex(),
			Term:    e.GetTerm(),
			Command: bytes.Clone(cmd),
		})
	}
	return out
}

// Step feeds an inbound etcd Raft peer message into the running Raft state
// machine. Returns ErrNodeStopped if the node is not currently running.
func (n *Node) Step(ctx context.Context, msg *raftpb.Message) error {
	if msg == nil {
		return errors.New("raft: cannot step nil message")
	}
	n.mu.Lock()
	en := n.etcdNode
	n.mu.Unlock()
	if en == nil {
		return ErrNodeStopped
	}
	err := en.Step(ctx, msg)
	if errors.Is(err, etcdraft.ErrStopped) {
		return ErrNodeStopped
	}
	return err
}

// Propose submits command to the leader's Raft log and blocks until a strict
// majority quorum commits the entry and Apply completes, or until ctx is
// cancelled, the node loses leadership, or Run stops.
//
// If the node is not the leader, Propose returns *NotLeaderError (matching
// ErrNotLeader via errors.Is) containing the known leader hint.
func (n *Node) Propose(ctx context.Context, command []byte) (LogEntry, error) {
	if err := ctx.Err(); err != nil {
		return LogEntry{}, err
	}

	proposalID := n.nextProposalID.Add(1)
	framed := frameProposal(n.cfg.ID, n.sessionID, proposalID, command)
	ch := make(chan proposeResult, 1)

	n.mu.Lock()
	if !n.running || n.etcdNode == nil {
		n.mu.Unlock()
		return LogEntry{}, &NotLeaderError{}
	}
	if n.role != RoleLeader {
		hint := n.leaderID
		n.mu.Unlock()
		return LogEntry{}, &NotLeaderError{LeaderID: hint}
	}
	en := n.etcdNode
	n.waiters[proposalID] = ch
	n.mu.Unlock()

	if err := en.Propose(ctx, framed); err != nil {
		n.removeWaiter(proposalID, ch)
		select {
		case res := <-ch:
			return res.entry, res.err
		default:
		}
		if errors.Is(err, etcdraft.ErrStopped) {
			return LogEntry{}, ErrNodeStopped
		}
		if errors.Is(err, etcdraft.ErrProposalDropped) {
			return LogEntry{}, &NotLeaderError{LeaderID: n.currentLeaderHint()}
		}
		return LogEntry{}, err
	}

	select {
	case res := <-ch:
		return res.entry, res.err
	case <-ctx.Done():
		n.removeWaiter(proposalID, ch)
		return LogEntry{}, ctx.Err()
	}
}

func (n *Node) removeWaiter(proposalID uint64, ch chan proposeResult) {
	n.mu.Lock()
	if cur, ok := n.waiters[proposalID]; ok && cur == ch {
		delete(n.waiters, proposalID)
	}
	n.mu.Unlock()
}

func (n *Node) currentLeaderHint() NodeID {
	n.mu.Lock()
	defer n.mu.Unlock()
	return n.leaderID
}

// Run drives the etcd Raft logical clock, Ready persistence/apply loop, and
// asynchronous peer message delivery until ctx is cancelled. All background
// goroutines are awaited before Run returns. A stopped node may be restarted
// by calling Run again with a fresh context.
func (n *Node) Run(ctx context.Context) error {
	n.mu.Lock()
	if n.running {
		n.mu.Unlock()
		return ErrAlreadyRunning
	}

	hs, _, err := n.memStorage.InitialState()
	if err != nil {
		n.mu.Unlock()
		return fmt.Errorf("raft: read initial state: %w", err)
	}
	firstIdx, err := n.memStorage.FirstIndex()
	if err != nil {
		n.mu.Unlock()
		return fmt.Errorf("raft: read first index: %w", err)
	}

	// Only pass Applied when it lies strictly inside (firstIdx-1, commit].
	// etcd raft panics if Applied is outside [prevApplied, committed].
	var applied uint64
	if n.lastApplied >= firstIdx && n.lastApplied <= hs.GetCommit() {
		applied = n.lastApplied
	}

	etcdCfg := &etcdraft.Config{
		ID:                        uint64(n.cfg.ID),
		ElectionTick:              n.cfg.ElectionTick,
		HeartbeatTick:             n.cfg.HeartbeatTick,
		Storage:                   n.memStorage,
		Applied:                   applied,
		MaxSizePerMsg:             defaultMaxSizePerMsg,
		MaxInflightMsgs:           defaultMaxInflightMsgs,
		CheckQuorum:               true,
		PreVote:                   true,
		DisableProposalForwarding: true,
		Logger:                    &slogRaftLogger{logger: n.cfg.Logger},
	}
	en := etcdraft.RestartNode(etcdCfg)
	n.etcdNode = en
	n.running = true
	n.mu.Unlock()

	runCtx, runCancel := context.WithCancel(ctx)
	var wg sync.WaitGroup

	peerQueues := make(map[NodeID]chan *raftpb.Message, len(n.peers))
	for _, peerID := range n.peers {
		if peerID == n.cfg.ID {
			continue
		}
		q := make(chan *raftpb.Message, peerSendQueueSize)
		peerQueues[peerID] = q
		wg.Add(1)
		go func(queue <-chan *raftpb.Message) {
			defer wg.Done()
			n.runPeerSender(runCtx, en, queue)
		}(q)
	}

	ticker := time.NewTicker(n.cfg.TickInterval)

	defer func() {
		ticker.Stop()
		runCancel()
		en.Stop()
		wg.Wait()

		n.mu.Lock()
		n.etcdNode = nil
		n.running = false
		n.role = RoleFollower
		n.leaderID = 0
		n.failWaitersLocked(ErrNodeStopped)
		n.mu.Unlock()
	}()

	for {
		select {
		case <-runCtx.Done():
			return ctx.Err()
		case <-ticker.C:
			en.Tick()
		case rd := <-en.Ready():
			if err := n.handleReady(runCtx, en, rd, peerQueues, &wg); err != nil {
				return err
			}
			en.Advance()
		}
	}
}

func (n *Node) handleReady(
	ctx context.Context,
	en etcdraft.Node,
	rd etcdraft.Ready,
	peerQueues map[NodeID]chan *raftpb.Message,
	wg *sync.WaitGroup,
) error {
	// 1. Strict Raft durability: persist HardState, Entries, and Snapshot to
	// stable storage BEFORE updating memory storage, sending outbound messages,
	// or applying committed entries.
	if n.cfg.Storage != nil {
		if err := n.cfg.Storage.Save(rd.HardState, rd.Entries, rd.Snapshot); err != nil {
			return fmt.Errorf("raft: persist ready state: %w", err)
		}
	}

	// 2. Mirror persisted state into etcd MemoryStorage.
	if !etcdraft.IsEmptySnap(rd.Snapshot) {
		if err := n.memStorage.ApplySnapshot(rd.Snapshot); err != nil {
			return fmt.Errorf("raft: apply snapshot to memory storage: %w", err)
		}
	}
	if len(rd.Entries) > 0 {
		if err := n.memStorage.Append(rd.Entries); err != nil {
			return fmt.Errorf("raft: append entries to memory storage: %w", err)
		}
	}
	if !etcdraft.IsEmptyHardState(rd.HardState) {
		if err := n.memStorage.SetHardState(rd.HardState); err != nil {
			return fmt.Errorf("raft: set hard state in memory storage: %w", err)
		}
	}

	lastIdx, err := n.memStorage.LastIndex()
	if err != nil {
		return fmt.Errorf("raft: read last index: %w", err)
	}

	// Update cached status fields before sending messages / applying.
	n.mu.Lock()
	if rd.SoftState != nil {
		n.role = roleFromEtcdState(rd.SoftState.RaftState)
		n.leaderID = NodeID(rd.SoftState.Lead)
	}
	if !etcdraft.IsEmptyHardState(rd.HardState) {
		n.term = rd.HardState.GetTerm()
		n.commitIndex = rd.HardState.GetCommit()
	}
	n.logLen = lastIdx
	if !etcdraft.IsEmptySnap(rd.Snapshot) {
		snapIdx := rd.Snapshot.GetMetadata().GetIndex()
		if snapIdx > n.lastApplied {
			n.lastApplied = snapIdx
		}
	}
	n.mu.Unlock()

	// 3. Dispatch outbound messages asynchronously without blocking Ready.
	for _, msg := range rd.Messages {
		target := NodeID(msg.GetTo())
		if q, ok := peerQueues[target]; ok {
			select {
			case q <- msg:
			default:
				// Queue is saturated (peer stalled or dead); report unreachable
				// asynchronously so the Ready loop never blocks.
				targetID := msg.GetTo()
				isSnap := msg.GetType() == raftpb.MsgSnap
				wg.Add(1)
				go func() {
					defer wg.Done()
					en.ReportUnreachable(targetID)
					if isSnap {
						en.ReportSnapshot(targetID, etcdraft.SnapshotFailure)
					}
				}()
			}
			continue
		}
		// Fallback for messages targeting a peer outside the initial map.
		m := msg
		wg.Add(1)
		go func() {
			defer wg.Done()
			n.sendOne(ctx, en, m)
		}()
	}

	// 4. Apply committed entries strictly sequentially.
	for _, entry := range rd.CommittedEntries {
		switch entry.GetType() {
		case raftpb.EntryConfChange:
			var cc raftpb.ConfChange
			if err := proto.Unmarshal(entry.GetData(), &cc); err != nil {
				return fmt.Errorf("raft: decode conf change at index %d: %w", entry.GetIndex(), err)
			}
			en.ApplyConfChange(&cc)
		case raftpb.EntryConfChangeV2:
			var cc raftpb.ConfChangeV2
			if err := proto.Unmarshal(entry.GetData(), &cc); err != nil {
				return fmt.Errorf("raft: decode conf change v2 at index %d: %w", entry.GetIndex(), err)
			}
			en.ApplyConfChange(&cc)
		case raftpb.EntryNormal:
			if len(entry.GetData()) > 0 {
				originID, sessionID, proposalID, cmd := unframeProposal(entry.GetData())
				logEntry := LogEntry{
					Index:   entry.GetIndex(),
					Term:    entry.GetTerm(),
					Command: bytes.Clone(cmd),
				}
				var applyErr error
				if n.cfg.Apply != nil {
					applyErr = n.cfg.Apply(logEntry)
				}
				if applyErr == nil {
					n.mu.Lock()
					if entry.GetIndex() > n.lastApplied {
						n.lastApplied = entry.GetIndex()
					}
					n.mu.Unlock()
				}
				if originID == n.cfg.ID && sessionID == n.sessionID && proposalID != 0 {
					n.deliverWaiter(proposalID, proposeResult{
						entry: logEntry,
						err:   applyErr,
					})
				}
				if applyErr != nil {
					return fmt.Errorf("raft: apply entry at index %d: %w", entry.GetIndex(), applyErr)
				}
				continue
			}
		}

		n.mu.Lock()
		if entry.GetIndex() > n.lastApplied {
			n.lastApplied = entry.GetIndex()
		}
		n.mu.Unlock()
	}

	// 5. After delivering any proposals committed in this Ready, if this node
	// is no longer leader, fail any remaining uncommitted proposal waiters
	// immediately with the latest leader hint.
	n.mu.Lock()
	if n.role != RoleLeader && len(n.waiters) > 0 {
		n.failWaitersLocked(&NotLeaderError{LeaderID: n.leaderID})
	}
	n.mu.Unlock()

	return nil
}

func (n *Node) runPeerSender(ctx context.Context, en etcdraft.Node, queue <-chan *raftpb.Message) {
	for {
		select {
		case <-ctx.Done():
			return
		case msg := <-queue:
			n.sendOne(ctx, en, msg)
		}
	}
}

func (n *Node) sendOne(ctx context.Context, en etcdraft.Node, msg *raftpb.Message) {
	sendCtx, cancel := context.WithTimeout(ctx, n.cfg.RPCTimeout)
	err := n.cfg.Transport.Send(sendCtx, msg)
	cancel()
	if err != nil {
		if ctx.Err() != nil {
			return
		}
		en.ReportUnreachable(msg.GetTo())
		if msg.GetType() == raftpb.MsgSnap {
			en.ReportSnapshot(msg.GetTo(), etcdraft.SnapshotFailure)
		}
	}
}

func (n *Node) deliverWaiter(proposalID uint64, res proposeResult) {
	n.mu.Lock()
	ch, ok := n.waiters[proposalID]
	if ok {
		ch <- res
		delete(n.waiters, proposalID)
	}
	n.mu.Unlock()
}

func (n *Node) failWaitersLocked(err error) {
	for id, ch := range n.waiters {
		ch <- proposeResult{err: err}
		delete(n.waiters, id)
	}
}

func roleFromEtcdState(st etcdraft.StateType) Role {
	switch st {
	case etcdraft.StateLeader:
		return RoleLeader
	case etcdraft.StateCandidate, etcdraft.StatePreCandidate:
		return RoleCandidate
	default:
		return RoleFollower
	}
}

func frameProposal(originID NodeID, sessionID, proposalID uint64, command []byte) []byte {
	buf := make([]byte, proposalHeaderLenV2+len(command))
	buf[0] = proposalFrameMagic0
	buf[1] = proposalFrameMagic1
	buf[2] = proposalFrameVersionV2
	binary.BigEndian.PutUint64(buf[3:11], uint64(originID))
	binary.BigEndian.PutUint64(buf[11:19], sessionID)
	binary.BigEndian.PutUint64(buf[19:27], proposalID)
	copy(buf[proposalHeaderLenV2:], command)
	return buf
}

func unframeProposal(data []byte) (NodeID, uint64, uint64, []byte) {
	if len(data) >= proposalHeaderLenV2 &&
		data[0] == proposalFrameMagic0 &&
		data[1] == proposalFrameMagic1 &&
		data[2] == proposalFrameVersionV2 {
		originID := NodeID(binary.BigEndian.Uint64(data[3:11]))
		sessionID := binary.BigEndian.Uint64(data[11:19])
		proposalID := binary.BigEndian.Uint64(data[19:27])
		return originID, sessionID, proposalID, data[proposalHeaderLenV2:]
	}
	if len(data) >= proposalHeaderLenV1 &&
		data[0] == proposalFrameMagic0 &&
		data[1] == proposalFrameMagic1 &&
		data[2] == proposalFrameVersionV1 {
		originID := NodeID(binary.BigEndian.Uint64(data[3:11]))
		proposalID := binary.BigEndian.Uint64(data[11:19])
		return originID, 0, proposalID, data[proposalHeaderLenV1:]
	}
	return 0, 0, 0, data
}

func randomNonZeroUint64() (uint64, error) {
	var buf [8]byte
	for {
		if _, err := rand.Read(buf[:]); err != nil {
			return 0, err
		}
		if v := binary.BigEndian.Uint64(buf[:]); v != 0 {
			return v, nil
		}
	}
}

type slogRaftLogger struct {
	logger *slog.Logger
}

func (l *slogRaftLogger) Debug(v ...any) {
	if l.logger != nil {
		l.logger.Debug(fmt.Sprint(v...))
	}
}

func (l *slogRaftLogger) Debugf(format string, v ...any) {
	if l.logger != nil {
		l.logger.Debug(fmt.Sprintf(format, v...))
	}
}

func (l *slogRaftLogger) Error(v ...any) {
	if l.logger != nil {
		l.logger.Error(fmt.Sprint(v...))
	}
}

func (l *slogRaftLogger) Errorf(format string, v ...any) {
	if l.logger != nil {
		l.logger.Error(fmt.Sprintf(format, v...))
	}
}

func (l *slogRaftLogger) Info(v ...any) {
	if l.logger != nil {
		l.logger.Info(fmt.Sprint(v...))
	}
}

func (l *slogRaftLogger) Infof(format string, v ...any) {
	if l.logger != nil {
		l.logger.Info(fmt.Sprintf(format, v...))
	}
}

func (l *slogRaftLogger) Warning(v ...any) {
	if l.logger != nil {
		l.logger.Warn(fmt.Sprint(v...))
	}
}

func (l *slogRaftLogger) Warningf(format string, v ...any) {
	if l.logger != nil {
		l.logger.Warn(fmt.Sprintf(format, v...))
	}
}

func (l *slogRaftLogger) Fatal(v ...any) {
	msg := fmt.Sprint(v...)
	if l.logger != nil {
		l.logger.Error(msg)
	}
	panic(msg)
}

func (l *slogRaftLogger) Fatalf(format string, v ...any) {
	msg := fmt.Sprintf(format, v...)
	if l.logger != nil {
		l.logger.Error(msg)
	}
	panic(msg)
}

func (l *slogRaftLogger) Panic(v ...any) {
	msg := fmt.Sprint(v...)
	if l.logger != nil {
		l.logger.Error(msg)
	}
	panic(msg)
}

func (l *slogRaftLogger) Panicf(format string, v ...any) {
	msg := fmt.Sprintf(format, v...)
	if l.logger != nil {
		l.logger.Error(msg)
	}
	panic(msg)
}
