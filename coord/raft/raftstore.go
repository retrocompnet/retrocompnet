package raft

import (
	"bytes"
	"context"
	"encoding/json"
	"errors"
	"fmt"
	"sync"
	"sync/atomic"
	"time"

	"google.golang.org/protobuf/proto"

	"retrocomp.network/coord/store"
	rcnpb "retrocomp.network/librcn-api"
	"retrocomp.network/pkg/crdt"
	"retrocomp.network/pkg/keytable"
)

const (
	defaultProposeTimeout = 5 * time.Second
	// maxRaftProposalBytes caps marshaled raftCommand JSON payloads far below
	// HTTPTransport's 4 MiB maxStepBodyBytes so an oversized command can never
	// enter the Raft log and wedge peer replication with HTTP 413.
	maxRaftProposalBytes = 256 << 10 // 256 KiB
)

// ApplyClock supplies wall-clock timestamps to a backing store while allowing
// RaftStore to pin the clock to each committed command's deterministic
// AppliedAtUnix timestamp during log application. All methods are safe for
// concurrent use.
type ApplyClock struct {
	mu       sync.RWMutex
	base     func() time.Time
	override time.Time
	pinned   bool
}

// NewApplyClock returns an ApplyClock backed by base (or time.Now when base is nil).
func NewApplyClock(base func() time.Time) *ApplyClock {
	if base == nil {
		base = time.Now
	}
	return &ApplyClock{base: base}
}

// Now returns the pinned apply timestamp when inside a Raft apply callback, or
// the underlying base clock otherwise.
func (c *ApplyClock) Now() time.Time {
	c.mu.RLock()
	if c.pinned {
		ts := c.override
		c.mu.RUnlock()
		return ts
	}
	base := c.base
	c.mu.RUnlock()
	return base()
}

// BaseNow returns the current time from the underlying unpinned base clock.
func (c *ApplyClock) BaseNow() time.Time {
	c.mu.RLock()
	base := c.base
	c.mu.RUnlock()
	return base()
}

// Pin overrides Now to return t until Unpin is called.
func (c *ApplyClock) Pin(t time.Time) {
	c.mu.Lock()
	c.override = t
	c.pinned = true
	c.mu.Unlock()
}

// Unpin clears any active timestamp override.
func (c *ApplyClock) Unpin() {
	c.mu.Lock()
	c.pinned = false
	c.override = time.Time{}
	c.mu.Unlock()
}

// RaftStoreConfig configures a RaftStore.
type RaftStoreConfig struct {
	// NodeConfig configures the underlying Raft consensus Node.
	// NodeConfig.Apply must be nil because RaftStore installs its own Apply callback.
	NodeConfig Config
	// Backing is the local store.Store state machine (typically *store.SQLiteStore
	// or *store.MemoryStore) that executes committed Raft commands and serves
	// read-only and CRDT methods. Must be non-nil.
	Backing store.Store
	// AppliedStorage optionally persists the highest applied Raft log index so
	// durable backing stores do not re-apply entries on restart. If nil,
	// NodeConfig.Storage is used automatically when it implements
	// AppliedIndexStorage and Backing is not an ephemeral *store.MemoryStore.
	AppliedStorage AppliedIndexStorage
	// ApplyClock optionally overrides the local backing store's clock during
	// deterministic log apply using each command's AppliedAtUnix timestamp.
	ApplyClock *ApplyClock
	// ProposeTimeout bounds each write mutation's Raft quorum commit wait.
	// Defaults to 5s when zero.
	ProposeTimeout time.Duration
}

type raftCommandKind string

const (
	cmdEnrollNode            raftCommandKind = "enroll_node"
	cmdAllocateClientIP      raftCommandKind = "allocate_client_ip"
	cmdAllocateNextClientIP  raftCommandKind = "allocate_next_client_ip"
	cmdReleaseClientIP       raftCommandKind = "release_client_ip"
	cmdEvaluateAllocationTTL raftCommandKind = "evaluate_allocation_ttl"
	cmdUpdateUnderlay        raftCommandKind = "update_underlay"
	cmdSetMLKEMCommitment    raftCommandKind = "set_mlkem_commitment"
	cmdRegisterMLKEMKey      raftCommandKind = "register_mlkem_key"
	cmdSetUsername           raftCommandKind = "set_username"
	cmdRevokeNode            raftCommandKind = "revoke_node"
	cmdRotateKey             raftCommandKind = "rotate_key"
	cmdRefreshLease          raftCommandKind = "refresh_lease"
	cmdBumpEpoch             raftCommandKind = "bump_epoch"
)

type raftUnderlay struct {
	Host string `json:"host"`
	Port uint32 `json:"port"`
}

type raftCommand struct {
	Kind          raftCommandKind `json:"kind"`
	OriginNodeID  NodeID          `json:"origin_node_id,omitempty"`
	SessionID     uint64          `json:"session_id,omitempty"`
	CommandSeq    uint64          `json:"command_seq,omitempty"`
	AppliedAtUnix int64           `json:"applied_at_unix"`

	NodeID      uint64         `json:"node_id,omitempty"`
	WGPubKey    []byte         `json:"wg_pub_key,omitempty"`
	MgmtIP      uint32         `json:"mgmt_ip,omitempty"`
	Underlays   []raftUnderlay `json:"underlays,omitempty"`
	RelayRegion string         `json:"relay_region,omitempty"`
	ClientIP    uint32         `json:"client_ip,omitempty"`
	MaxPerNode  int            `json:"max_per_node,omitempty"`
	PktCount    uint64         `json:"pkt_count,omitempty"`
	PingsOK     uint64         `json:"pings_ok,omitempty"`
	PingsTotal  uint64         `json:"pings_total,omitempty"`
	Commitment  []byte         `json:"commitment,omitempty"`
	MLKEMPubKey []byte         `json:"mlkem_pub_key,omitempty"`
	Username    string         `json:"username,omitempty"`
	MinEpoch    uint64         `json:"min_epoch,omitempty"`
}

type applyResult struct {
	signed        *rcnpb.SignedKeyTable
	allocInfo     store.AllocationInfo
	deallocated   bool
	nextBucketIdx int
	err           error
}

type atomicAppliedIndexStore interface {
	RaftLastApplied() (uint64, error)
	SetPendingRaftIndex(index uint64)
	ClearPendingRaftIndex() bool
	SaveRaftLastApplied(index uint64) error
}

// RaftStore implements coord/store.Store by replicating all write mutations
// through a Raft consensus cluster and applying committed log entries
// deterministically to a local backing store.Store. Read-only queries and CRDT
// operations delegate directly to the local backing store. All methods are
// safe for concurrent use.
type RaftStore struct {
	node           *Node
	backing        store.Store
	atomicStore    atomicAppliedIndexStore
	appliedStorage AppliedIndexStorage
	applyClock     *ApplyClock
	proposeTimeout time.Duration
	sessionID      uint64

	nextSeq atomic.Uint64

	// lastApplied is accessed only from the serialized Raft Apply callback
	// (and initialized in NewRaftStore before Run starts).
	lastApplied uint64

	pendingMu sync.Mutex
	pending   map[uint64]chan applyResult
}

var _ store.Store = (*RaftStore)(nil)

// NewRaftStore constructs a RaftStore and its underlying Raft Node. Call Run
// to start Raft elections and replication.
func NewRaftStore(cfg RaftStoreConfig) (*RaftStore, error) {
	if cfg.Backing == nil {
		return nil, errors.New("raft: backing store is required")
	}
	if cfg.NodeConfig.Apply != nil {
		return nil, errors.New("raft: NodeConfig.Apply must be nil for RaftStore")
	}
	if cfg.ProposeTimeout < 0 {
		return nil, fmt.Errorf("raft: propose timeout must be non-negative, got %v", cfg.ProposeTimeout)
	}
	proposeTimeout := cfg.ProposeTimeout
	if proposeTimeout == 0 {
		proposeTimeout = defaultProposeTimeout
	}

	appliedStorage := cfg.AppliedStorage
	if appliedStorage == nil {
		if _, isMem := cfg.Backing.(*store.MemoryStore); !isMem {
			if as, ok := cfg.NodeConfig.Storage.(AppliedIndexStorage); ok {
				appliedStorage = as
			}
		}
	}

	var lastApplied uint64
	if appliedStorage != nil {
		loaded, err := appliedStorage.LoadLastApplied()
		if err != nil {
			return nil, fmt.Errorf("raft: load last applied index: %w", err)
		}
		lastApplied = loaded
	}
	var atomicStore atomicAppliedIndexStore
	if as, ok := cfg.Backing.(atomicAppliedIndexStore); ok {
		atomicStore = as
		loaded, err := as.RaftLastApplied()
		if err != nil {
			return nil, fmt.Errorf("raft: load backing store last applied index: %w", err)
		}
		if loaded > lastApplied {
			lastApplied = loaded
		}
	}
	sessionID, err := randomNonZeroUint64()
	if err != nil {
		return nil, fmt.Errorf("raft: generate store boot session ID: %w", err)
	}

	rs := &RaftStore{
		backing:        cfg.Backing,
		atomicStore:    atomicStore,
		appliedStorage: appliedStorage,
		applyClock:     cfg.ApplyClock,
		proposeTimeout: proposeTimeout,
		sessionID:      sessionID,
		lastApplied:    lastApplied,
		pending:        make(map[uint64]chan applyResult),
	}

	nodeCfg := cfg.NodeConfig
	nodeCfg.Apply = rs.applyEntry
	node, err := New(nodeCfg)
	if err != nil {
		return nil, err
	}
	rs.node = node
	return rs, nil
}

// Node returns the underlying Raft consensus Node (for registering on an
// HTTPTransport handler or inspecting consensus Status).
func (rs *RaftStore) Node() *Node {
	return rs.node
}

// Run drives the underlying Raft Node until ctx is cancelled.
func (rs *RaftStore) Run(ctx context.Context) error {
	return rs.node.Run(ctx)
}

func (rs *RaftStore) propose(cmd raftCommand) (applyResult, error) {
	seq := rs.nextSeq.Add(1)
	cmd.OriginNodeID = rs.node.cfg.ID
	cmd.SessionID = rs.sessionID
	cmd.CommandSeq = seq
	if rs.applyClock != nil {
		cmd.AppliedAtUnix = rs.applyClock.BaseNow().UTC().Truncate(time.Second).Unix()
	} else {
		cmd.AppliedAtUnix = time.Now().UTC().Truncate(time.Second).Unix()
	}

	payload, err := json.Marshal(cmd)
	if err != nil {
		return applyResult{}, fmt.Errorf("raft: marshal store command %q: %w", cmd.Kind, err)
	}
	if len(payload) > maxRaftProposalBytes {
		return applyResult{}, fmt.Errorf(
			"%w: raft: store command %q encoded size %d exceeds maximum %d bytes",
			store.ErrInvalidInput,
			cmd.Kind,
			len(payload),
			maxRaftProposalBytes,
		)
	}

	resCh := make(chan applyResult, 1)
	rs.pendingMu.Lock()
	rs.pending[seq] = resCh
	rs.pendingMu.Unlock()
	defer func() {
		rs.pendingMu.Lock()
		delete(rs.pending, seq)
		rs.pendingMu.Unlock()
	}()

	ctx, cancel := context.WithTimeout(context.Background(), rs.proposeTimeout)
	defer cancel()

	if _, err := rs.node.Propose(ctx, payload); err != nil {
		return applyResult{}, err
	}

	select {
	case res := <-resCh:
		return res, res.err
	default:
		return applyResult{}, errors.New("raft: committed entry completed without apply result")
	}
}

func (rs *RaftStore) applyEntry(entry LogEntry) error {
	if entry.Index <= rs.lastApplied {
		return nil
	}

	var cmd raftCommand
	if err := json.Unmarshal(entry.Command, &cmd); err != nil {
		return fmt.Errorf("raft: decode store command at index %d: %w", entry.Index, err)
	}

	if rs.applyClock != nil && cmd.AppliedAtUnix != 0 {
		rs.applyClock.Pin(time.Unix(cmd.AppliedAtUnix, 0).UTC())
		defer rs.applyClock.Unpin()
	}

	var savedInBacking bool
	if rs.atomicStore != nil {
		rs.atomicStore.SetPendingRaftIndex(entry.Index)
	}
	res := rs.execCommand(cmd)
	if rs.atomicStore != nil {
		savedInBacking = rs.atomicStore.ClearPendingRaftIndex()
	}

	if res.err != nil && !isDomainStoreError(res.err) {
		rs.deliverResult(cmd, applyResult{err: res.err})
		return res.err
	}

	if rs.atomicStore != nil && !savedInBacking {
		if err := rs.atomicStore.SaveRaftLastApplied(entry.Index); err != nil {
			rs.deliverResult(cmd, applyResult{err: err})
			return err
		}
	}
	if rs.appliedStorage != nil {
		if err := rs.appliedStorage.SaveLastApplied(entry.Index); err != nil {
			rs.deliverResult(cmd, applyResult{err: err})
			return err
		}
	}

	rs.lastApplied = entry.Index
	rs.deliverResult(cmd, res)
	return nil
}

func (rs *RaftStore) deliverResult(cmd raftCommand, res applyResult) {
	if cmd.OriginNodeID != rs.node.cfg.ID || cmd.SessionID != rs.sessionID || cmd.CommandSeq == 0 {
		return
	}
	rs.pendingMu.Lock()
	ch, ok := rs.pending[cmd.CommandSeq]
	if ok {
		delete(rs.pending, cmd.CommandSeq)
	}
	rs.pendingMu.Unlock()
	if ok {
		ch <- res
	}
}

func isDomainStoreError(err error) bool {
	return errors.Is(err, store.ErrInvalidConfig) ||
		errors.Is(err, store.ErrInvalidNodeID) ||
		errors.Is(err, store.ErrNodeExists) ||
		errors.Is(err, store.ErrNodeNotFound) ||
		errors.Is(err, store.ErrKeyAlreadyUsed) ||
		errors.Is(err, store.ErrInvalidIP) ||
		errors.Is(err, store.ErrIPInUse) ||
		errors.Is(err, store.ErrIPNotOwned) ||
		errors.Is(err, store.ErrInvalidUnderlay) ||
		errors.Is(err, store.ErrQuotaExceeded) ||
		errors.Is(err, store.ErrSubnetExhausted) ||
		errors.Is(err, store.ErrAllocationNotFound) ||
		errors.Is(err, store.ErrInvalidInput) ||
		errors.Is(err, store.ErrCommitmentMismatch) ||
		errors.Is(err, store.ErrNoMLKEMCommitment) ||
		errors.Is(err, store.ErrCommitmentInUse) ||
		errors.Is(err, store.ErrMLKEMKeyInUse) ||
		errors.Is(err, store.ErrMLKEMKeyNotRegistered) ||
		errors.Is(err, store.ErrUsernameInUse) ||
		errors.Is(err, keytable.ErrInvalidNodeID) ||
		errors.Is(err, keytable.ErrInvalidWGKey) ||
		errors.Is(err, keytable.ErrInvalidMgmtIP) ||
		errors.Is(err, keytable.ErrInvalidClientIP) ||
		errors.Is(err, keytable.ErrDuplicateClientIP) ||
		errors.Is(err, keytable.ErrInvalidUnderlay) ||
		errors.Is(err, keytable.ErrInvalidUsername) ||
		errors.Is(err, keytable.ErrInvalidRelayRegion) ||
		errors.Is(err, keytable.ErrInvalidMLKEMKey) ||
		errors.Is(err, keytable.ErrInvalidMLKEMCommitment) ||
		errors.Is(err, keytable.ErrMLKEMCommitmentMissing) ||
		errors.Is(err, keytable.ErrMLKEMCommitmentMismatch) ||
		errors.Is(err, keytable.ErrDuplicateWGKey) ||
		errors.Is(err, keytable.ErrDuplicateNodeID) ||
		errors.Is(err, keytable.ErrDuplicateMLKEMKey) ||
		errors.Is(err, keytable.ErrDuplicateMLKEMCommitment) ||
		errors.Is(err, keytable.ErrDuplicateUsername) ||
		errors.Is(err, keytable.ErrOverlappingIP) ||
		errors.Is(err, keytable.ErrInvalidLease) ||
		errors.Is(err, keytable.ErrUnsortedPeers)
}

func (rs *RaftStore) execCommand(cmd raftCommand) applyResult {
	switch cmd.Kind {
	case cmdEnrollNode:
		var pub [32]byte
		if len(cmd.WGPubKey) != len(pub) {
			return applyResult{err: fmt.Errorf("%w: raft: invalid wg_pub_key length %d", store.ErrInvalidInput, len(cmd.WGPubKey))}
		}
		copy(pub[:], cmd.WGPubKey)
		signed, err := rs.backing.EnrollNode(cmd.NodeID, pub, cmd.MgmtIP, fromRaftUnderlays(cmd.Underlays), cmd.RelayRegion)
		return applyResult{signed: signed, err: err}

	case cmdAllocateClientIP:
		signed, err := rs.backing.AllocateClientIP(cmd.NodeID, cmd.ClientIP)
		return applyResult{signed: signed, err: err}

	case cmdAllocateNextClientIP:
		info, signed, err := rs.backing.AllocateNextClientIP(cmd.NodeID, cmd.MaxPerNode)
		return applyResult{allocInfo: info, signed: signed, err: err}

	case cmdReleaseClientIP:
		signed, err := rs.backing.ReleaseClientIP(cmd.NodeID, cmd.ClientIP)
		return applyResult{signed: signed, err: err}

	case cmdEvaluateAllocationTTL:
		dealloc, nextBucket, signed, err := rs.backing.EvaluateAllocationTTL(cmd.ClientIP, cmd.PktCount, cmd.PingsOK, cmd.PingsTotal)
		return applyResult{deallocated: dealloc, nextBucketIdx: nextBucket, signed: signed, err: err}

	case cmdUpdateUnderlay:
		signed, err := rs.backing.UpdateUnderlay(cmd.NodeID, fromRaftUnderlays(cmd.Underlays))
		return applyResult{signed: signed, err: err}

	case cmdSetMLKEMCommitment:
		var commitment [32]byte
		if len(cmd.Commitment) != len(commitment) {
			return applyResult{err: fmt.Errorf("%w: raft: invalid commitment length %d", store.ErrInvalidInput, len(cmd.Commitment))}
		}
		copy(commitment[:], cmd.Commitment)
		signed, err := rs.backing.SetMLKEMCommitment(cmd.NodeID, commitment)
		return applyResult{signed: signed, err: err}

	case cmdRegisterMLKEMKey:
		signed, err := rs.backing.RegisterMLKEMKey(cmd.NodeID, bytes.Clone(cmd.MLKEMPubKey))
		return applyResult{signed: signed, err: err}

	case cmdSetUsername:
		signed, err := rs.backing.SetUsername(cmd.NodeID, cmd.Username)
		return applyResult{signed: signed, err: err}

	case cmdRevokeNode:
		signed, err := rs.backing.RevokeNode(cmd.NodeID)
		return applyResult{signed: signed, err: err}

	case cmdRotateKey:
		var newPub [32]byte
		if len(cmd.WGPubKey) != len(newPub) {
			return applyResult{err: fmt.Errorf("%w: raft: invalid rotated wg_pub_key length %d", store.ErrInvalidInput, len(cmd.WGPubKey))}
		}
		copy(newPub[:], cmd.WGPubKey)
		signed, err := rs.backing.RotateKey(cmd.NodeID, newPub)
		return applyResult{signed: signed, err: err}

	case cmdRefreshLease:
		signed, err := rs.backing.RefreshLease()
		return applyResult{signed: signed, err: err}

	case cmdBumpEpoch:
		signed, err := rs.backing.BumpEpoch(cmd.MinEpoch)
		return applyResult{signed: signed, err: err}

	default:
		return applyResult{err: fmt.Errorf("raft: unknown store command kind %q", cmd.Kind)}
	}
}

func toRaftUnderlays(in []*rcnpb.UnderlayEndpoint) []raftUnderlay {
	if len(in) == 0 {
		return nil
	}
	out := make([]raftUnderlay, len(in))
	for i, u := range in {
		if u == nil {
			continue
		}
		out[i] = raftUnderlay{Host: u.Host, Port: u.Port}
	}
	return out
}

func fromRaftUnderlays(in []raftUnderlay) []*rcnpb.UnderlayEndpoint {
	if len(in) == 0 {
		return nil
	}
	out := make([]*rcnpb.UnderlayEndpoint, len(in))
	for i, u := range in {
		out[i] = &rcnpb.UnderlayEndpoint{Host: u.Host, Port: u.Port}
	}
	return out
}

// EnrollNode replicates node enrollment through Raft consensus.
func (rs *RaftStore) EnrollNode(
	nodeID uint64,
	wgPubKey [32]byte,
	mgmtIP uint32,
	underlays []*rcnpb.UnderlayEndpoint,
	relayRegion string,
) (*rcnpb.SignedKeyTable, error) {
	res, err := rs.propose(raftCommand{
		Kind:        cmdEnrollNode,
		NodeID:      nodeID,
		WGPubKey:    bytes.Clone(wgPubKey[:]),
		MgmtIP:      mgmtIP,
		Underlays:   toRaftUnderlays(underlays),
		RelayRegion: relayRegion,
	})
	if err != nil {
		return nil, err
	}
	return res.signed, nil
}

// AllocateClientIP replicates a specific client overlay IP allocation through Raft.
func (rs *RaftStore) AllocateClientIP(nodeID uint64, clientIP uint32) (*rcnpb.SignedKeyTable, error) {
	res, err := rs.propose(raftCommand{
		Kind:     cmdAllocateClientIP,
		NodeID:   nodeID,
		ClientIP: clientIP,
	})
	if err != nil {
		return nil, err
	}
	return res.signed, nil
}

// AllocateNextClientIP replicates deterministic lowest-unused client IP allocation through Raft.
func (rs *RaftStore) AllocateNextClientIP(nodeID uint64, maxPerNode int) (store.AllocationInfo, *rcnpb.SignedKeyTable, error) {
	res, err := rs.propose(raftCommand{
		Kind:       cmdAllocateNextClientIP,
		NodeID:     nodeID,
		MaxPerNode: maxPerNode,
	})
	if err != nil {
		return store.AllocationInfo{}, nil, err
	}
	return res.allocInfo, res.signed, nil
}

// ReleaseClientIP replicates client overlay IP release through Raft.
func (rs *RaftStore) ReleaseClientIP(nodeID uint64, clientIP uint32) (*rcnpb.SignedKeyTable, error) {
	res, err := rs.propose(raftCommand{
		Kind:     cmdReleaseClientIP,
		NodeID:   nodeID,
		ClientIP: clientIP,
	})
	if err != nil {
		return nil, err
	}
	return res.signed, nil
}

// EvaluateAllocationTTL replicates an allocation TTL evaluation step through Raft.
func (rs *RaftStore) EvaluateAllocationTTL(
	clientIP uint32,
	pktCount, pingsOK, pingsTotal uint64,
) (bool, int, *rcnpb.SignedKeyTable, error) {
	res, err := rs.propose(raftCommand{
		Kind:       cmdEvaluateAllocationTTL,
		ClientIP:   clientIP,
		PktCount:   pktCount,
		PingsOK:    pingsOK,
		PingsTotal: pingsTotal,
	})
	if err != nil {
		return false, 0, nil, err
	}
	return res.deallocated, res.nextBucketIdx, res.signed, nil
}

// UpdateUnderlay replicates an underlay endpoint update through Raft.
func (rs *RaftStore) UpdateUnderlay(nodeID uint64, underlays []*rcnpb.UnderlayEndpoint) (*rcnpb.SignedKeyTable, error) {
	res, err := rs.propose(raftCommand{
		Kind:      cmdUpdateUnderlay,
		NodeID:    nodeID,
		Underlays: toRaftUnderlays(underlays),
	})
	if err != nil {
		return nil, err
	}
	return res.signed, nil
}

// SetMLKEMCommitment replicates an ML-KEM-1024 commitment update through Raft.
func (rs *RaftStore) SetMLKEMCommitment(nodeID uint64, commitment [32]byte) (*rcnpb.SignedKeyTable, error) {
	res, err := rs.propose(raftCommand{
		Kind:       cmdSetMLKEMCommitment,
		NodeID:     nodeID,
		Commitment: bytes.Clone(commitment[:]),
	})
	if err != nil {
		return nil, err
	}
	return res.signed, nil
}

// RegisterMLKEMKey replicates an ML-KEM-1024 public key registration through Raft.
func (rs *RaftStore) RegisterMLKEMKey(nodeID uint64, mlkemPubKey []byte) (*rcnpb.SignedKeyTable, error) {
	res, err := rs.propose(raftCommand{
		Kind:        cmdRegisterMLKEMKey,
		NodeID:      nodeID,
		MLKEMPubKey: bytes.Clone(mlkemPubKey),
	})
	if err != nil {
		return nil, err
	}
	return res.signed, nil
}

// SetUsername replicates a peer username assignment through Raft.
func (rs *RaftStore) SetUsername(nodeID uint64, username string) (*rcnpb.SignedKeyTable, error) {
	res, err := rs.propose(raftCommand{
		Kind:     cmdSetUsername,
		NodeID:   nodeID,
		Username: username,
	})
	if err != nil {
		return nil, err
	}
	return res.signed, nil
}

// RevokeNode replicates permanent node revocation through Raft.
func (rs *RaftStore) RevokeNode(nodeID uint64) (*rcnpb.SignedKeyTable, error) {
	res, err := rs.propose(raftCommand{
		Kind:   cmdRevokeNode,
		NodeID: nodeID,
	})
	if err != nil {
		return nil, err
	}
	return res.signed, nil
}

// RotateKey replicates WireGuard static key rotation through Raft.
func (rs *RaftStore) RotateKey(nodeID uint64, newWGPubKey [32]byte) (*rcnpb.SignedKeyTable, error) {
	res, err := rs.propose(raftCommand{
		Kind:     cmdRotateKey,
		NodeID:   nodeID,
		WGPubKey: bytes.Clone(newWGPubKey[:]),
	})
	if err != nil {
		return nil, err
	}
	return res.signed, nil
}

// RefreshLease replicates a KeyTable lease refresh through Raft.
func (rs *RaftStore) RefreshLease() (*rcnpb.SignedKeyTable, error) {
	res, err := rs.propose(raftCommand{
		Kind: cmdRefreshLease,
	})
	if err != nil {
		return nil, err
	}
	return res.signed, nil
}

// BumpEpoch replicates an emergency KeyTable epoch jump to minEpoch through Raft.
func (rs *RaftStore) BumpEpoch(minEpoch uint64) (*rcnpb.SignedKeyTable, error) {
	res, err := rs.propose(raftCommand{
		Kind:     cmdBumpEpoch,
		MinEpoch: minEpoch,
	})
	if err != nil {
		return nil, err
	}
	return res.signed, nil
}

// ListAllocations delegates to the local backing store.
func (rs *RaftStore) ListAllocations(nodeID uint64) ([]store.AllocationInfo, error) {
	return rs.backing.ListAllocations(nodeID)
}

// Latest delegates to the local backing store.
func (rs *RaftStore) Latest() *rcnpb.SignedKeyTable {
	return rs.backing.Latest()
}

type latestEpochReader interface {
	LatestEpoch() uint64
}

// LatestEpoch returns the local backing store's current KeyTable epoch in O(1)
// without cloning or unmarshaling when supported.
func (rs *RaftStore) LatestEpoch() uint64 {
	if er, ok := rs.backing.(latestEpochReader); ok {
		return er.LatestEpoch()
	}
	if skt := rs.backing.Latest(); skt != nil {
		kt := &rcnpb.KeyTable{}
		if err := proto.Unmarshal(skt.CanonicalPayload, kt); err == nil {
			return kt.Epoch
		}
	}
	return 0
}

// DeltaSince delegates to the local backing store.
func (rs *RaftStore) DeltaSince(baseEpoch uint64) (*rcnpb.SignedKeyTableDelta, bool) {
	return rs.backing.DeltaSince(baseEpoch)
}

// GetPeerMLKEMKey delegates to the local backing store.
func (rs *RaftStore) GetPeerMLKEMKey(nodeID uint64, wgPubKey []byte) (uint64, []byte, []byte, error) {
	return rs.backing.GetPeerMLKEMKey(nodeID, wgPubKey)
}

// IsRevoked delegates to the local backing store.
func (rs *RaftStore) IsRevoked(wgPubKey [32]byte) (uint64, time.Time, bool) {
	return rs.backing.IsRevoked(wgPubKey)
}

// ListPeers delegates to the local backing store.
func (rs *RaftStore) ListPeers() ([]*rcnpb.PeerRecord, error) {
	return rs.backing.ListPeers()
}

// ListRevoked delegates to the local backing store.
func (rs *RaftStore) ListRevoked() ([]store.RevocationRecord, error) {
	return rs.backing.ListRevoked()
}

// RevocationCerts delegates to the local backing store.
func (rs *RaftStore) RevocationCerts() []*crdt.RevocationCertificate {
	return rs.backing.RevocationCerts()
}

// UpdateLocatorCRDT delegates to the local backing store.
func (rs *RaftStore) UpdateLocatorCRDT(loc crdt.Locator) bool {
	return rs.backing.UpdateLocatorCRDT(loc)
}

// Locators delegates to the local backing store.
func (rs *RaftStore) Locators() *crdt.LocatorLWWMap {
	return rs.backing.Locators()
}

type trySubscriber interface {
	TrySubscribe() (<-chan *rcnpb.SignedKeyTable, func(), error)
}

type internalSubscriber interface {
	SubscribeInternal() (<-chan *rcnpb.SignedKeyTable, func())
}

// TrySubscribe delegates to the local backing store so Raft mode enforces
// DefaultMaxSubscribers on external watch streams.
func (rs *RaftStore) TrySubscribe() (<-chan *rcnpb.SignedKeyTable, func(), error) {
	if ts, ok := rs.backing.(trySubscriber); ok {
		return ts.TrySubscribe()
	}
	ch, unsub := rs.backing.Subscribe()
	return ch, unsub, nil
}

// SubscribeInternal delegates to the local backing store's cap-exempt internal
// subscription so internal consumers (such as dnsync) are never starved by
// external watch stream floods.
func (rs *RaftStore) SubscribeInternal() (<-chan *rcnpb.SignedKeyTable, func()) {
	if is, ok := rs.backing.(internalSubscriber); ok {
		return is.SubscribeInternal()
	}
	return rs.backing.Subscribe()
}

// Subscribe delegates to the local backing store.
func (rs *RaftStore) Subscribe() (<-chan *rcnpb.SignedKeyTable, func()) {
	return rs.backing.Subscribe()
}

// Close closes the local backing store. Callers retain ownership of any Storage
// passed in NodeConfig and should close it separately after Run exits.
func (rs *RaftStore) Close() error {
	return rs.backing.Close()
}
