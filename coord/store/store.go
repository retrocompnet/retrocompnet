// Package store implements the coordination state machine for the Retrocomp
// Network (RCN) Central Coordination Server, matching the server transitions
// and safety invariants in formal/DistributedNetwork.v and
// formal/AllocationTTL.v. Both an in-memory Store (MemoryStore) and a durable
// SQLite-backed Store (SQLiteStore) are provided.
package store

import (
	"bytes"
	"cmp"
	"crypto/mlkem"
	"crypto/sha256"
	"crypto/subtle"
	"errors"
	"fmt"
	"net/netip"
	"slices"
	"strings"
	"sync"
	"time"

	"google.golang.org/protobuf/proto"

	rcnpb "retrocomp.network/librcn-api"
	"retrocomp.network/pkg/crdt"
	"retrocomp.network/pkg/keytable"
)

const (
	// DefaultDeltaHistorySize is the number of consecutive signed KeyTableDelta
	// transitions retained in memory by a Store for incremental
	// WatchKeyTableUpdates catchup before falling back to a full snapshot.
	DefaultDeltaHistorySize = 64

	// MaxUnderlayEndpointsPerPeer caps the number of underlay UDP endpoints a
	// single peer may advertise, preventing oversized KeyTable payloads.
	MaxUnderlayEndpointsPerPeer = keytable.MaxUnderlayEndpointsPerPeer

	// DefaultMaxSubscribers bounds the number of concurrent Subscribe listeners
	// per Store to protect against watch-stream fan-out exhaustion.
	DefaultMaxSubscribers = 4096

	firstClientHostIP uint32 = 10<<24 | 128<<16 | 0<<8 | 1
	lastClientHostIP  uint32 = 10<<24 | 191<<16 | 255<<8 | 254
)

// Store operation sentinel errors.
var (
	ErrInvalidConfig         = errors.New("store: invalid configuration")
	ErrInvalidNodeID         = errors.New("store: node_id must be non-zero")
	ErrNodeExists            = errors.New("store: node_id already enrolled")
	ErrNodeNotFound          = errors.New("store: node_id not found")
	ErrKeyAlreadyUsed        = errors.New("store: wg_public_key was already enrolled or revoked")
	ErrInvalidIP             = errors.New("store: overlay IP is outside the required subnet")
	ErrIPInUse               = errors.New("store: overlay IP is already allocated")
	ErrIPNotOwned            = errors.New("store: client IP is not owned by node")
	ErrInvalidUnderlay       = errors.New("store: invalid underlay endpoint")
	ErrQuotaExceeded         = errors.New("store: node client IP allocation quota exceeded")
	ErrSubnetExhausted       = errors.New("store: client subnet has no available IP addresses")
	ErrAllocationNotFound    = errors.New("store: client IP allocation not found")
	ErrInvalidInput          = errors.New("store: invalid input")
	ErrCommitmentMismatch    = errors.New("store: mlkem_public_key does not match enrolled SHA-256 commitment")
	ErrNoMLKEMCommitment     = errors.New("store: node has no enrolled ML-KEM-1024 commitment")
	ErrCommitmentInUse       = errors.New("store: mlkem_pubkey_sha256 commitment is already assigned to another peer")
	ErrMLKEMKeyInUse         = errors.New("store: mlkem_public_key is already registered by another peer")
	ErrMLKEMKeyNotRegistered = errors.New("store: peer has not registered an ML-KEM-1024 public key")
	ErrUsernameInUse         = errors.New("store: username is already assigned to another peer")
	ErrTooManySubscribers    = errors.New("store: maximum concurrent subscribers reached")
)

// AllocationInfo records metadata for a single client overlay IP allocation.
type AllocationInfo struct {
	Address         uint32
	NodeID          uint64
	AllocatedAt     time.Time
	BucketIdx       int
	LastEvaluatedAt time.Time
}

// RevocationRecord records a permanently revoked WireGuard static public key.
type RevocationRecord struct {
	WGPublicKey [keytable.WGKeySize]byte
	Epoch       uint64
	RevokedAt   time.Time
}

// Store is the persistence and state-machine contract for the RCN Central
// Coordination Server. All implementations must be safe for concurrent use.
type Store interface {
	EnrollNode(nodeID uint64, wgPubKey [32]byte, mgmtIP uint32, underlays []*rcnpb.UnderlayEndpoint, relayRegion string) (*rcnpb.SignedKeyTable, error)
	AllocateClientIP(nodeID uint64, clientIP uint32) (*rcnpb.SignedKeyTable, error)
	AllocateNextClientIP(nodeID uint64, maxPerNode int) (AllocationInfo, *rcnpb.SignedKeyTable, error)
	ReleaseClientIP(nodeID uint64, clientIP uint32) (*rcnpb.SignedKeyTable, error)
	ListAllocations(nodeID uint64) ([]AllocationInfo, error)
	EvaluateAllocationTTL(clientIP uint32, pktCount, pingsOK, pingsTotal uint64) (deallocated bool, nextBucketIdx int, signed *rcnpb.SignedKeyTable, err error)
	UpdateUnderlay(nodeID uint64, underlays []*rcnpb.UnderlayEndpoint) (*rcnpb.SignedKeyTable, error)
	SetMLKEMCommitment(nodeID uint64, commitment [32]byte) (*rcnpb.SignedKeyTable, error)
	RegisterMLKEMKey(nodeID uint64, mlkemPubKey []byte) (*rcnpb.SignedKeyTable, error)
	SetUsername(nodeID uint64, username string) (*rcnpb.SignedKeyTable, error)
	RevokeNode(nodeID uint64) (*rcnpb.SignedKeyTable, error)
	RotateKey(nodeID uint64, newWGPubKey [32]byte) (*rcnpb.SignedKeyTable, error)
	RefreshLease() (*rcnpb.SignedKeyTable, error)
	BumpEpoch(minEpoch uint64) (*rcnpb.SignedKeyTable, error)
	Latest() *rcnpb.SignedKeyTable
	DeltaSince(baseEpoch uint64) (*rcnpb.SignedKeyTableDelta, bool)
	GetPeerMLKEMKey(nodeID uint64, wgPubKey []byte) (resolvedNodeID uint64, mlkemPubKey []byte, commitment []byte, err error)
	IsRevoked(wgPubKey [32]byte) (epoch uint64, revokedAt time.Time, ok bool)
	ListPeers() ([]*rcnpb.PeerRecord, error)
	ListRevoked() ([]RevocationRecord, error)
	RevocationCerts() []*crdt.RevocationCertificate
	UpdateLocatorCRDT(loc crdt.Locator) bool
	Locators() *crdt.LocatorLWWMap
	Subscribe() (<-chan *rcnpb.SignedKeyTable, func())
	Close() error
}

var _ Store = (*MemoryStore)(nil)

type revocationEntry struct {
	epoch     uint64
	revokedAt time.Time
}

// MemoryStore is a concurrency-safe in-memory coordination store that produces
// epoch-monotonic, time-leased CRYPTO_SUITE_VERSION_V1 SignedKeyTables and fans
// snapshots out to active watch subscribers without blocking mutations.
type MemoryStore struct {
	signer      *keytable.SignerV1
	verifier    *keytable.Verifier
	leaseTTL    time.Duration
	now         func() time.Time
	revocations *crdt.RevocationGSet
	locators    *crdt.LocatorLWWMap

	mu               sync.RWMutex
	epoch            uint64
	peers            map[uint64]*rcnpb.PeerRecord
	allocations      map[uint32]AllocationInfo
	everNodes        map[uint64]struct{}
	everKeys         map[[keytable.WGKeySize]byte]struct{}
	revoked          map[[keytable.WGKeySize]byte]revocationEntry
	latest           *rcnpb.SignedKeyTable
	latestKT         *rcnpb.KeyTable
	deltas           *deltaRing
	compactBroadcast bool
	subs             *subscriberHub
}

// NewMemoryStore initializes a MemoryStore at epoch 0 with an empty signed
// KeyTable stamped at [now(), now()+leaseTTL]. If now is nil, time.Now is used.
func NewMemoryStore(signer *keytable.SignerV1, leaseTTL time.Duration, now func() time.Time) (*MemoryStore, error) {
	if signer == nil {
		return nil, fmt.Errorf("%w: signer is required", ErrInvalidConfig)
	}
	if leaseTTL <= 0 {
		return nil, fmt.Errorf("%w: leaseTTL must be positive", ErrInvalidConfig)
	}
	if now == nil {
		now = time.Now
	}

	verifier, err := keytable.NewVerifier(rcnpb.CryptoSuiteVersion_CRYPTO_SUITE_VERSION_V1, signer.PublicKeyV1())
	if err != nil {
		return nil, fmt.Errorf("create store verifier: %w", err)
	}

	s := &MemoryStore{
		signer:      signer,
		verifier:    verifier,
		leaseTTL:    leaseTTL,
		now:         now,
		revocations: crdt.NewRevocationGSet(),
		locators:    crdt.NewLocatorLWWMap(),
		peers:       make(map[uint64]*rcnpb.PeerRecord),
		allocations: make(map[uint32]AllocationInfo),
		everNodes:   make(map[uint64]struct{}),
		everKeys:    make(map[[keytable.WGKeySize]byte]struct{}),
		revoked:     make(map[[keytable.WGKeySize]byte]revocationEntry),
		deltas:      newDeltaRing(DefaultDeltaHistorySize),
		subs:        newSubscriberHub(DefaultMaxSubscribers),
	}

	ts := s.now().UTC().Truncate(time.Second)
	initTable := &rcnpb.KeyTable{
		Epoch:         0,
		IssuedAtUnix:  ts.Unix(),
		ExpiresAtUnix: ts.Add(s.leaseTTL).Unix(),
		SuiteVersion:  rcnpb.CryptoSuiteVersion_CRYPTO_SUITE_VERSION_V1,
	}
	signed, err := s.signer.SignKeyTable(initTable)
	if err != nil {
		return nil, fmt.Errorf("sign initial key table: %w", err)
	}
	s.latest = signed
	s.latestKT = initTable
	return s, nil
}

// SetCompactBroadcast configures whether subsequent broadcast KeyTables and
// KeyTableDeltas omit 1,568-byte ML-KEM-1024 public keys while keeping
// MlkemKeyRegistered and the 32-byte SHA-256 commitment. Full ML-KEM keys
// remain stored in memory for GetPeerMLKEMKey.
func (s *MemoryStore) SetCompactBroadcast(enabled bool) {
	s.mu.Lock()
	defer s.mu.Unlock()
	s.compactBroadcast = enabled
}

// SetMaxSubscribers overrides the maximum number of concurrent Subscribe
// listeners allowed on this MemoryStore. Non-positive values restore
// DefaultMaxSubscribers.
func (s *MemoryStore) SetMaxSubscribers(limit int) {
	s.subs.setMax(limit)
}

// EnrollNode enrolls a new node with a fresh nodeID, a never-before-used
// WireGuard public key, and an unused management overlay IP (Step_EnrollNode).
func (s *MemoryStore) EnrollNode(
	nodeID uint64,
	wgPubKey [keytable.WGKeySize]byte,
	mgmtIP uint32,
	underlays []*rcnpb.UnderlayEndpoint,
	relayRegion string,
) (*rcnpb.SignedKeyTable, error) {
	if nodeID == 0 {
		return nil, ErrInvalidNodeID
	}
	if err := keytable.ValidateWGPublicKey(wgPubKey[:]); err != nil {
		return nil, err
	}
	if !keytable.IsMgmtIP(mgmtIP) {
		return nil, fmt.Errorf("%w: %s is not in management subnet", ErrInvalidIP, keytable.FormatIPv4(mgmtIP))
	}
	clonedUnderlays, err := cloneUnderlays(underlays)
	if err != nil {
		return nil, err
	}
	if err := keytable.ValidateRelayRegion(relayRegion); err != nil {
		return nil, fmt.Errorf("%w: %w", ErrInvalidInput, err)
	}

	var broadcastCand *signedCandidate
	defer func() {
		if broadcastCand != nil {
			s.subs.broadcast(broadcastCand.epoch, broadcastCand.signed)
		}
	}()

	s.mu.Lock()
	defer s.mu.Unlock()

	if _, exists := s.everNodes[nodeID]; exists {
		return nil, fmt.Errorf("%w: %d", ErrNodeExists, nodeID)
	}
	if _, used := s.everKeys[wgPubKey]; used {
		return nil, ErrKeyAlreadyUsed
	}
	if !s.ipUnusedLocked(mgmtIP) {
		return nil, fmt.Errorf("%w: %s", ErrIPInUse, keytable.FormatIPv4(mgmtIP))
	}

	rec := &rcnpb.PeerRecord{
		NodeId:            nodeID,
		WgPublicKey:       append([]byte(nil), wgPubKey[:]...),
		MgmtIp:            &rcnpb.Ipv4Address{Address: mgmtIP},
		UnderlayEndpoints: clonedUnderlays,
		RelayRegion:       relayRegion,
	}

	candidatePeers := s.snapshotPeersLocked()
	candidatePeers = append(candidatePeers, proto.Clone(rec).(*rcnpb.PeerRecord))
	cand, err := s.signCandidateLocked(candidatePeers)
	if err != nil {
		return nil, err
	}

	s.peers[nodeID] = rec
	s.everNodes[nodeID] = struct{}{}
	s.everKeys[wgPubKey] = struct{}{}
	s.commitLocked(cand)
	broadcastCand = &cand
	return cloneSignedKeyTable(cand.signed), nil
}

// AllocateClientIP assigns an unused client overlay IP (10.128.0.0/10) to an
// enrolled node (Step_AllocateClientIP).
func (s *MemoryStore) AllocateClientIP(nodeID uint64, clientIP uint32) (*rcnpb.SignedKeyTable, error) {
	if !keytable.IsClientIP(clientIP) {
		return nil, fmt.Errorf("%w: %s is not in client subnet", ErrInvalidIP, keytable.FormatIPv4(clientIP))
	}

	var broadcastCand *signedCandidate
	defer func() {
		if broadcastCand != nil {
			s.subs.broadcast(broadcastCand.epoch, broadcastCand.signed)
		}
	}()

	s.mu.Lock()
	defer s.mu.Unlock()

	peer, ok := s.peers[nodeID]
	if !ok {
		return nil, fmt.Errorf("%w: %d", ErrNodeNotFound, nodeID)
	}
	if !s.ipUnusedLocked(clientIP) {
		return nil, fmt.Errorf("%w: %s", ErrIPInUse, keytable.FormatIPv4(clientIP))
	}

	updated := proto.Clone(peer).(*rcnpb.PeerRecord)
	updated.ClientIps = append(updated.ClientIps, &rcnpb.Ipv4Address{Address: clientIP})
	sortPeerClientIPs(updated)

	candidatePeers := s.snapshotPeersWithOverrideLocked(nodeID, updated)
	cand, err := s.signCandidateLocked(candidatePeers)
	if err != nil {
		return nil, err
	}

	s.peers[nodeID] = updated
	s.allocations[clientIP] = AllocationInfo{
		Address:         clientIP,
		NodeID:          nodeID,
		AllocatedAt:     cand.ts,
		BucketIdx:       0,
		LastEvaluatedAt: cand.ts,
	}
	s.commitLocked(cand)
	broadcastCand = &cand
	return cloneSignedKeyTable(cand.signed), nil
}

// AllocateNextClientIP picks the lowest unused client host IP starting at
// 10.128.0.1 and assigns it to nodeID. If maxPerNode > 0 and nodeID already
// holds at least maxPerNode client IPs, ErrQuotaExceeded is returned.
func (s *MemoryStore) AllocateNextClientIP(nodeID uint64, maxPerNode int) (AllocationInfo, *rcnpb.SignedKeyTable, error) {
	var broadcastCand *signedCandidate
	defer func() {
		if broadcastCand != nil {
			s.subs.broadcast(broadcastCand.epoch, broadcastCand.signed)
		}
	}()

	s.mu.Lock()
	defer s.mu.Unlock()

	peer, ok := s.peers[nodeID]
	if !ok {
		return AllocationInfo{}, nil, fmt.Errorf("%w: %d", ErrNodeNotFound, nodeID)
	}
	if maxPerNode > 0 && len(peer.ClientIps) >= maxPerNode {
		return AllocationInfo{}, nil, fmt.Errorf("%w: node %d already holds %d/%d client IPs", ErrQuotaExceeded, nodeID, len(peer.ClientIps), maxPerNode)
	}

	var nextIP uint32
	found := false
	for candidate := firstClientHostIP; candidate <= lastClientHostIP; candidate++ {
		if _, used := s.allocations[candidate]; !used {
			nextIP = candidate
			found = true
			break
		}
	}
	if !found {
		return AllocationInfo{}, nil, ErrSubnetExhausted
	}

	updated := proto.Clone(peer).(*rcnpb.PeerRecord)
	updated.ClientIps = append(updated.ClientIps, &rcnpb.Ipv4Address{Address: nextIP})
	sortPeerClientIPs(updated)

	candidatePeers := s.snapshotPeersWithOverrideLocked(nodeID, updated)
	cand, err := s.signCandidateLocked(candidatePeers)
	if err != nil {
		return AllocationInfo{}, nil, err
	}

	info := AllocationInfo{
		Address:         nextIP,
		NodeID:          nodeID,
		AllocatedAt:     cand.ts,
		BucketIdx:       0,
		LastEvaluatedAt: cand.ts,
	}
	s.peers[nodeID] = updated
	s.allocations[nextIP] = info
	s.commitLocked(cand)
	broadcastCand = &cand
	return info, cloneSignedKeyTable(cand.signed), nil
}

// ReleaseClientIP releases a client overlay IP currently owned by nodeID
// (Step_ReleaseClientIP).
func (s *MemoryStore) ReleaseClientIP(nodeID uint64, clientIP uint32) (*rcnpb.SignedKeyTable, error) {
	var broadcastCand *signedCandidate
	defer func() {
		if broadcastCand != nil {
			s.subs.broadcast(broadcastCand.epoch, broadcastCand.signed)
		}
	}()

	s.mu.Lock()
	defer s.mu.Unlock()

	peer, ok := s.peers[nodeID]
	if !ok {
		return nil, fmt.Errorf("%w: %d", ErrNodeNotFound, nodeID)
	}

	idx := -1
	for i, cip := range peer.ClientIps {
		if cip.Address == clientIP {
			idx = i
			break
		}
	}
	if idx < 0 {
		return nil, fmt.Errorf("%w: node %d does not own %s", ErrIPNotOwned, nodeID, keytable.FormatIPv4(clientIP))
	}

	updated := proto.Clone(peer).(*rcnpb.PeerRecord)
	updated.ClientIps = append(updated.ClientIps[:idx], updated.ClientIps[idx+1:]...)

	candidatePeers := s.snapshotPeersWithOverrideLocked(nodeID, updated)
	cand, err := s.signCandidateLocked(candidatePeers)
	if err != nil {
		return nil, err
	}

	s.peers[nodeID] = updated
	delete(s.allocations, clientIP)
	s.commitLocked(cand)
	broadcastCand = &cand
	return cloneSignedKeyTable(cand.signed), nil
}

// ListAllocations returns all client IP allocations currently held by nodeID,
// sorted by IPv4 address ascending.
func (s *MemoryStore) ListAllocations(nodeID uint64) ([]AllocationInfo, error) {
	s.mu.RLock()
	defer s.mu.RUnlock()

	if _, ok := s.peers[nodeID]; !ok {
		return nil, fmt.Errorf("%w: %d", ErrNodeNotFound, nodeID)
	}

	var out []AllocationInfo
	for _, info := range s.allocations {
		if info.NodeID == nodeID {
			out = append(out, info)
		}
	}
	slices.SortFunc(out, func(a, b AllocationInfo) int {
		return cmp.Compare(a.Address, b.Address)
	})
	return out, nil
}

// EvaluateAllocationTTL applies one TTL measurement period to clientIP using
// keytable.PeriodHealthy and keytable.StepTTL. If the allocation is kept, its
// bucket index and LastEvaluatedAt are updated without advancing the KeyTable
// epoch and signed is nil. If the allocation is deallocated, clientIP is
// removed from its owning peer and a newly signed KeyTable is returned.
func (s *MemoryStore) EvaluateAllocationTTL(
	clientIP uint32,
	pktCount, pingsOK, pingsTotal uint64,
) (deallocated bool, nextBucketIdx int, signed *rcnpb.SignedKeyTable, err error) {
	var broadcastCand *signedCandidate
	defer func() {
		if broadcastCand != nil {
			s.subs.broadcast(broadcastCand.epoch, broadcastCand.signed)
		}
	}()

	s.mu.Lock()
	defer s.mu.Unlock()

	info, ok := s.allocations[clientIP]
	if !ok {
		return false, 0, nil, fmt.Errorf("%w: %s", ErrAllocationNotFound, keytable.FormatIPv4(clientIP))
	}

	healthy := keytable.PeriodHealthy(pktCount, pingsOK, pingsTotal)
	nextIdx, keep := keytable.StepTTL(info.BucketIdx, healthy)
	ts := s.now().UTC().Truncate(time.Second)

	if keep {
		info.BucketIdx = nextIdx
		info.LastEvaluatedAt = ts
		s.allocations[clientIP] = info
		return false, nextIdx, nil, nil
	}

	peer, ok := s.peers[info.NodeID]
	if !ok {
		return false, 0, nil, fmt.Errorf("%w: %d", ErrNodeNotFound, info.NodeID)
	}
	updated := proto.Clone(peer).(*rcnpb.PeerRecord)
	updated.ClientIps = removeClientIP(updated.ClientIps, clientIP)

	candidatePeers := s.snapshotPeersWithOverrideLocked(info.NodeID, updated)
	cand, err := s.signCandidateLocked(candidatePeers)
	if err != nil {
		return false, 0, nil, err
	}

	s.peers[info.NodeID] = updated
	delete(s.allocations, clientIP)
	s.commitLocked(cand)
	broadcastCand = &cand
	return true, 0, cloneSignedKeyTable(cand.signed), nil
}

// UpdateUnderlay replaces the advertised underlay UDP endpoints for nodeID
// (Step_UpdateUnderlay).
func (s *MemoryStore) UpdateUnderlay(nodeID uint64, underlays []*rcnpb.UnderlayEndpoint) (*rcnpb.SignedKeyTable, error) {
	clonedUnderlays, err := cloneUnderlays(underlays)
	if err != nil {
		return nil, err
	}

	var broadcastCand *signedCandidate
	defer func() {
		if broadcastCand != nil {
			s.subs.broadcast(broadcastCand.epoch, broadcastCand.signed)
		}
	}()

	s.mu.Lock()
	defer s.mu.Unlock()

	peer, ok := s.peers[nodeID]
	if !ok {
		return nil, fmt.Errorf("%w: %d", ErrNodeNotFound, nodeID)
	}

	updated := proto.Clone(peer).(*rcnpb.PeerRecord)
	updated.UnderlayEndpoints = clonedUnderlays

	candidatePeers := s.snapshotPeersWithOverrideLocked(nodeID, updated)
	cand, err := s.signCandidateLocked(candidatePeers)
	if err != nil {
		return nil, err
	}

	s.peers[nodeID] = updated
	s.commitLocked(cand)
	broadcastCand = &cand
	return cloneSignedKeyTable(cand.signed), nil
}

// SetMLKEMCommitment records or updates nodeID's in-person enrolled 32-byte
// SHA-256 ML-KEM-1024 public key commitment. If the new commitment no longer
// matches an already-registered ML-KEM public key on nodeID, the registered
// key is cleared until the peer re-registers.
func (s *MemoryStore) SetMLKEMCommitment(nodeID uint64, commitment [32]byte) (*rcnpb.SignedKeyTable, error) {
	if commitment == ([32]byte{}) {
		return nil, fmt.Errorf("%w: mlkem_pubkey_sha256 commitment must be non-zero", ErrInvalidInput)
	}

	var broadcastCand *signedCandidate
	defer func() {
		if broadcastCand != nil {
			s.subs.broadcast(broadcastCand.epoch, broadcastCand.signed)
		}
	}()

	s.mu.Lock()
	defer s.mu.Unlock()

	peer, ok := s.peers[nodeID]
	if !ok {
		return nil, fmt.Errorf("%w: %d", ErrNodeNotFound, nodeID)
	}
	for id, other := range s.peers {
		if id != nodeID && bytes.Equal(other.MlkemPubkeySha256, commitment[:]) {
			return nil, fmt.Errorf("%w: node %d", ErrCommitmentInUse, id)
		}
	}

	updated := proto.Clone(peer).(*rcnpb.PeerRecord)
	updated.MlkemPubkeySha256 = append([]byte(nil), commitment[:]...)
	if len(updated.MlkemPublicKey) > 0 {
		sum := sha256.Sum256(updated.MlkemPublicKey)
		if subtle.ConstantTimeCompare(sum[:], commitment[:]) != 1 {
			updated.MlkemPublicKey = nil
			updated.MlkemKeyRegistered = false
		}
	}

	candidatePeers := s.snapshotPeersWithOverrideLocked(nodeID, updated)
	cand, err := s.signCandidateLocked(candidatePeers)
	if err != nil {
		return nil, err
	}

	s.peers[nodeID] = updated
	s.commitLocked(cand)
	broadcastCand = &cand
	return cloneSignedKeyTable(cand.signed), nil
}

// RegisterMLKEMKey verifies that mlkemPubKey is a valid 1,568-byte ML-KEM-1024
// encapsulation key matching nodeID's enrolled SHA-256 commitment and unused
// by any other peer, then publishes it in a newly signed KeyTable.
func (s *MemoryStore) RegisterMLKEMKey(nodeID uint64, mlkemPubKey []byte) (*rcnpb.SignedKeyTable, error) {
	if len(mlkemPubKey) != keytable.MLKEMPublicKeySize {
		return nil, fmt.Errorf("%w: mlkem_public_key must be %d bytes, got %d", ErrInvalidInput, keytable.MLKEMPublicKeySize, len(mlkemPubKey))
	}
	if _, err := mlkem.NewEncapsulationKey1024(mlkemPubKey); err != nil {
		return nil, fmt.Errorf("%w: invalid ML-KEM-1024 encapsulation key: %v", ErrInvalidInput, err)
	}
	sum := sha256.Sum256(mlkemPubKey)

	var broadcastCand *signedCandidate
	defer func() {
		if broadcastCand != nil {
			s.subs.broadcast(broadcastCand.epoch, broadcastCand.signed)
		}
	}()

	s.mu.Lock()
	defer s.mu.Unlock()

	peer, ok := s.peers[nodeID]
	if !ok {
		return nil, fmt.Errorf("%w: %d", ErrNodeNotFound, nodeID)
	}
	if len(peer.MlkemPubkeySha256) != keytable.MLKEMCommitmentSize {
		return nil, fmt.Errorf("%w: node %d", ErrNoMLKEMCommitment, nodeID)
	}
	if subtle.ConstantTimeCompare(sum[:], peer.MlkemPubkeySha256) != 1 {
		return nil, fmt.Errorf("%w: node %d", ErrCommitmentMismatch, nodeID)
	}
	for id, other := range s.peers {
		if id != nodeID && bytes.Equal(other.MlkemPublicKey, mlkemPubKey) {
			return nil, fmt.Errorf("%w: node %d", ErrMLKEMKeyInUse, id)
		}
	}

	updated := proto.Clone(peer).(*rcnpb.PeerRecord)
	updated.MlkemPublicKey = append([]byte(nil), mlkemPubKey...)
	updated.MlkemKeyRegistered = true

	candidatePeers := s.snapshotPeersWithOverrideLocked(nodeID, updated)
	cand, err := s.signCandidateLocked(candidatePeers)
	if err != nil {
		return nil, err
	}

	s.peers[nodeID] = updated
	s.commitLocked(cand)
	broadcastCand = &cand
	return cloneSignedKeyTable(cand.signed), nil
}

// SetUsername assigns or clears nodeID's optional DNS username label under
// user.i.retrocomp.network. Passing an empty username clears the delegation.
func (s *MemoryStore) SetUsername(nodeID uint64, username string) (*rcnpb.SignedKeyTable, error) {
	if username != "" {
		if err := keytable.ValidateUsername(username); err != nil {
			return nil, fmt.Errorf("%w: %w", ErrInvalidInput, err)
		}
	}

	var broadcastCand *signedCandidate
	defer func() {
		if broadcastCand != nil {
			s.subs.broadcast(broadcastCand.epoch, broadcastCand.signed)
		}
	}()

	s.mu.Lock()
	defer s.mu.Unlock()

	peer, ok := s.peers[nodeID]
	if !ok {
		return nil, fmt.Errorf("%w: %d", ErrNodeNotFound, nodeID)
	}
	if username != "" {
		for id, other := range s.peers {
			if id != nodeID && other.Username == username {
				return nil, fmt.Errorf("%w: %q owned by node %d", ErrUsernameInUse, username, id)
			}
		}
	}

	updated := proto.Clone(peer).(*rcnpb.PeerRecord)
	updated.Username = username

	candidatePeers := s.snapshotPeersWithOverrideLocked(nodeID, updated)
	cand, err := s.signCandidateLocked(candidatePeers)
	if err != nil {
		return nil, err
	}

	s.peers[nodeID] = updated
	s.commitLocked(cand)
	broadcastCand = &cand
	return cloneSignedKeyTable(cand.signed), nil
}

// RevokeNode removes nodeID from the active key table, drops all of its client
// IP allocations, and permanently records its WireGuard public key as revoked
// (Step_RevokeNode).
func (s *MemoryStore) RevokeNode(nodeID uint64) (*rcnpb.SignedKeyTable, error) {
	var broadcastCand *signedCandidate
	defer func() {
		if broadcastCand != nil {
			s.subs.broadcast(broadcastCand.epoch, broadcastCand.signed)
		}
	}()

	s.mu.Lock()
	defer s.mu.Unlock()

	peer, ok := s.peers[nodeID]
	if !ok {
		return nil, fmt.Errorf("%w: %d", ErrNodeNotFound, nodeID)
	}

	var oldKey [keytable.WGKeySize]byte
	copy(oldKey[:], peer.WgPublicKey)

	candidatePeers := s.snapshotPeersWithoutLocked(nodeID)
	cand, err := s.signCandidateLocked(candidatePeers)
	if err != nil {
		return nil, err
	}
	revCert, err := crdt.SignRevocationCert(s.signer, oldKey, cand.epoch, cand.ts)
	if err != nil {
		return nil, err
	}
	if _, err := s.revocations.AddVerified(s.verifier, revCert); err != nil {
		return nil, err
	}

	for _, cip := range peer.ClientIps {
		delete(s.allocations, cip.Address)
	}
	delete(s.peers, nodeID)
	s.revoked[oldKey] = revocationEntry{epoch: cand.epoch, revokedAt: cand.ts}
	s.commitLocked(cand)
	broadcastCand = &cand
	return cloneSignedKeyTable(cand.signed), nil
}

// RotateKey atomically replaces nodeID's WireGuard public key with a fresh
// never-before-used key and permanently revokes the previous key (Step_KeyRotate).
func (s *MemoryStore) RotateKey(nodeID uint64, newWGPubKey [keytable.WGKeySize]byte) (*rcnpb.SignedKeyTable, error) {
	if err := keytable.ValidateWGPublicKey(newWGPubKey[:]); err != nil {
		return nil, err
	}

	var broadcastCand *signedCandidate
	defer func() {
		if broadcastCand != nil {
			s.subs.broadcast(broadcastCand.epoch, broadcastCand.signed)
		}
	}()

	s.mu.Lock()
	defer s.mu.Unlock()

	peer, ok := s.peers[nodeID]
	if !ok {
		return nil, fmt.Errorf("%w: %d", ErrNodeNotFound, nodeID)
	}
	if _, used := s.everKeys[newWGPubKey]; used {
		return nil, ErrKeyAlreadyUsed
	}

	var oldKey [keytable.WGKeySize]byte
	copy(oldKey[:], peer.WgPublicKey)

	updated := proto.Clone(peer).(*rcnpb.PeerRecord)
	updated.WgPublicKey = append([]byte(nil), newWGPubKey[:]...)

	candidatePeers := s.snapshotPeersWithOverrideLocked(nodeID, updated)
	cand, err := s.signCandidateLocked(candidatePeers)
	if err != nil {
		return nil, err
	}
	revCert, err := crdt.SignRevocationCert(s.signer, oldKey, cand.epoch, cand.ts)
	if err != nil {
		return nil, err
	}
	if _, err := s.revocations.AddVerified(s.verifier, revCert); err != nil {
		return nil, err
	}

	s.peers[nodeID] = updated
	s.everKeys[newWGPubKey] = struct{}{}
	s.revoked[oldKey] = revocationEntry{epoch: cand.epoch, revokedAt: cand.ts}
	s.commitLocked(cand)
	broadcastCand = &cand
	return cloneSignedKeyTable(cand.signed), nil
}

// RefreshLease advances the epoch and re-signs the current peer set with a
// fresh [now, now+leaseTTL] lease window (Step_RefreshLease).
func (s *MemoryStore) RefreshLease() (*rcnpb.SignedKeyTable, error) {
	var broadcastCand *signedCandidate
	defer func() {
		if broadcastCand != nil {
			s.subs.broadcast(broadcastCand.epoch, broadcastCand.signed)
		}
	}()

	s.mu.Lock()
	defer s.mu.Unlock()

	candidatePeers := s.snapshotPeersLocked()
	cand, err := s.signCandidateLocked(candidatePeers)
	if err != nil {
		return nil, err
	}

	s.commitLocked(cand)
	broadcastCand = &cand
	return cloneSignedKeyTable(cand.signed), nil
}

// BumpEpoch jumps the KeyTable epoch straight to minEpoch and re-signs the
// current peer set with a fresh [now, now+leaseTTL] lease window. It is used
// during disaster recovery after restoring a stale backup so endpoints with a
// higher persisted last_seen_epoch can converge without relaxing anti-rollback.
// Returns ErrInvalidInput if minEpoch does not strictly exceed the current epoch.
func (s *MemoryStore) BumpEpoch(minEpoch uint64) (*rcnpb.SignedKeyTable, error) {
	var broadcastCand *signedCandidate
	defer func() {
		if broadcastCand != nil {
			s.subs.broadcast(broadcastCand.epoch, broadcastCand.signed)
		}
	}()

	s.mu.Lock()
	defer s.mu.Unlock()

	if minEpoch <= s.epoch {
		return nil, fmt.Errorf("%w: target epoch %d must exceed current epoch %d", ErrInvalidInput, minEpoch, s.epoch)
	}

	candidatePeers := s.snapshotPeersLocked()
	cand, err := s.signCandidateAtEpochLocked(candidatePeers, minEpoch)
	if err != nil {
		return nil, err
	}

	s.commitLocked(cand)
	broadcastCand = &cand
	return cloneSignedKeyTable(cand.signed), nil
}

// Latest returns a defensive copy of the most recently signed KeyTable.
func (s *MemoryStore) Latest() *rcnpb.SignedKeyTable {
	s.mu.RLock()
	defer s.mu.RUnlock()
	return cloneSignedKeyTable(s.latest)
}

// LatestEpoch returns the epoch of the most recently signed KeyTable in O(1)
// without cloning or unmarshaling the protobuf payload.
func (s *MemoryStore) LatestEpoch() uint64 {
	s.mu.RLock()
	defer s.mu.RUnlock()
	return s.epoch
}

// DeltaSince returns a defensive copy of the signed incremental delta starting
// at baseEpoch if it is still present in the bounded delta ring buffer.
func (s *MemoryStore) DeltaSince(baseEpoch uint64) (*rcnpb.SignedKeyTableDelta, bool) {
	s.mu.RLock()
	defer s.mu.RUnlock()
	return s.deltas.get(baseEpoch)
}

// GetPeerMLKEMKey looks up an active non-revoked peer by nodeID (or by
// wgPubKey when nodeID == 0) and returns its registered 1,568-byte ML-KEM-1024
// encapsulation key and 32-byte SHA-256 commitment.
func (s *MemoryStore) GetPeerMLKEMKey(nodeID uint64, wgPubKey []byte) (resolvedNodeID uint64, mlkemPubKey []byte, commitment []byte, err error) {
	if err := validatePeerMLKEMLookupArgs(nodeID, wgPubKey); err != nil {
		return 0, nil, nil, err
	}

	s.mu.RLock()
	defer s.mu.RUnlock()

	var peer *rcnpb.PeerRecord
	if nodeID != 0 {
		p, ok := s.peers[nodeID]
		if !ok {
			return 0, nil, nil, fmt.Errorf("%w: %d", ErrNodeNotFound, nodeID)
		}
		if len(wgPubKey) == keytable.WGKeySize && !bytes.Equal(p.WgPublicKey, wgPubKey) {
			return 0, nil, nil, fmt.Errorf("%w: %d", ErrNodeNotFound, nodeID)
		}
		peer = p
	} else {
		for _, p := range s.peers {
			if bytes.Equal(p.WgPublicKey, wgPubKey) {
				peer = p
				break
			}
		}
		if peer == nil {
			return 0, nil, nil, ErrNodeNotFound
		}
	}

	if len(peer.MlkemPublicKey) == 0 {
		return 0, nil, nil, fmt.Errorf("%w: node %d", ErrMLKEMKeyNotRegistered, peer.NodeId)
	}
	return peer.NodeId, append([]byte(nil), peer.MlkemPublicKey...), append([]byte(nil), peer.MlkemPubkeySha256...), nil
}

// IsRevoked reports whether wgPubKey was permanently revoked via RevokeNode or
// RotateKey, along with the revocation epoch and UTC timestamp.
func (s *MemoryStore) IsRevoked(wgPubKey [keytable.WGKeySize]byte) (epoch uint64, revokedAt time.Time, ok bool) {
	s.mu.RLock()
	defer s.mu.RUnlock()
	rec, found := s.revoked[wgPubKey]
	if !found {
		return 0, time.Time{}, false
	}
	return rec.epoch, rec.revokedAt, true
}

// ListPeers returns defensive copies of all currently enrolled peers sorted by
// NodeId ascending.
func (s *MemoryStore) ListPeers() ([]*rcnpb.PeerRecord, error) {
	s.mu.RLock()
	defer s.mu.RUnlock()

	peers := s.snapshotPeersLocked()
	slices.SortFunc(peers, func(a, b *rcnpb.PeerRecord) int {
		return cmp.Compare(a.NodeId, b.NodeId)
	})
	return peers, nil
}

// ListRevoked returns all permanently revoked WireGuard keys sorted by
// revocation epoch ascending, with public key bytes as a tiebreaker.
func (s *MemoryStore) ListRevoked() ([]RevocationRecord, error) {
	s.mu.RLock()
	defer s.mu.RUnlock()

	out := make([]RevocationRecord, 0, len(s.revoked))
	for key, rec := range s.revoked {
		out = append(out, RevocationRecord{
			WGPublicKey: key,
			Epoch:       rec.epoch,
			RevokedAt:   rec.revokedAt,
		})
	}
	sortRevocations(out)
	return out, nil
}

// RevocationCerts returns all authority-signed revocation certificates stored
// in the store's RevocationGSet CRDT, deterministically sorted.
func (s *MemoryStore) RevocationCerts() []*crdt.RevocationCertificate {
	return s.revocations.Certificates()
}

// UpdateLocatorCRDT updates a peer's STUN underlay locator in the store's
// LocatorLWWMap CRDT without bumping the global KeyTable epoch.
func (s *MemoryStore) UpdateLocatorCRDT(loc crdt.Locator) bool {
	return s.locators.Upsert(loc)
}

// Locators returns the store's concurrency-safe LocatorLWWMap CRDT.
func (s *MemoryStore) Locators() *crdt.LocatorLWWMap {
	return s.locators
}

// TrySubscribe registers a latest-wins snapshot channel that receives newly
// signed KeyTables on every mutation, returning ErrTooManySubscribers if the
// store's concurrent subscriber cap has been reached.
func (s *MemoryStore) TrySubscribe() (<-chan *rcnpb.SignedKeyTable, func(), error) {
	return s.subs.trySubscribe()
}

// Subscribe registers a latest-wins snapshot channel that receives newly signed
// KeyTables on every mutation. Callers MUST invoke the returned unsubscribe
// function when finished to release resources. If the store's subscriber cap is
// reached, a closed channel and no-op unsubscribe function are returned.
func (s *MemoryStore) Subscribe() (<-chan *rcnpb.SignedKeyTable, func()) {
	return s.subs.subscribe()
}

// SubscribeInternal registers a cap-exempt latest-wins snapshot channel for
// trusted internal subsystems (such as embedded DNS sync) so external watch
// stream floods cannot starve internal updates. Callers MUST invoke the
// returned unsubscribe function when finished to release resources.
func (s *MemoryStore) SubscribeInternal() (<-chan *rcnpb.SignedKeyTable, func()) {
	return s.subs.subscribeInternal()
}

// Close closes all active subscriber channels and releases in-memory watch
// registrations.
func (s *MemoryStore) Close() error {
	s.subs.closeAll()
	return nil
}

func (s *MemoryStore) ipUnusedLocked(ip uint32) bool {
	if _, alloc := s.allocations[ip]; alloc {
		return false
	}
	for _, p := range s.peers {
		if p.MgmtIp.Address == ip {
			return false
		}
		for _, cip := range p.ClientIps {
			if cip.Address == ip {
				return false
			}
		}
	}
	return true
}

func (s *MemoryStore) snapshotPeersLocked() []*rcnpb.PeerRecord {
	out := make([]*rcnpb.PeerRecord, 0, len(s.peers))
	for _, p := range s.peers {
		out = append(out, proto.Clone(p).(*rcnpb.PeerRecord))
	}
	return out
}

func (s *MemoryStore) snapshotPeersWithOverrideLocked(nodeID uint64, override *rcnpb.PeerRecord) []*rcnpb.PeerRecord {
	out := make([]*rcnpb.PeerRecord, 0, len(s.peers))
	for id, p := range s.peers {
		if id == nodeID {
			out = append(out, proto.Clone(override).(*rcnpb.PeerRecord))
			continue
		}
		out = append(out, proto.Clone(p).(*rcnpb.PeerRecord))
	}
	return out
}

func (s *MemoryStore) snapshotPeersWithoutLocked(nodeID uint64) []*rcnpb.PeerRecord {
	out := make([]*rcnpb.PeerRecord, 0, len(s.peers)-1)
	for id, p := range s.peers {
		if id == nodeID {
			continue
		}
		out = append(out, proto.Clone(p).(*rcnpb.PeerRecord))
	}
	return out
}

type signedCandidate struct {
	epoch       uint64
	ts          time.Time
	kt          *rcnpb.KeyTable
	signed      *rcnpb.SignedKeyTable
	signedDelta *rcnpb.SignedKeyTableDelta
}

func (s *MemoryStore) signCandidateLocked(peers []*rcnpb.PeerRecord) (signedCandidate, error) {
	return s.signCandidateAtEpochLocked(peers, s.epoch+1)
}

func (s *MemoryStore) signCandidateAtEpochLocked(peers []*rcnpb.PeerRecord, newEpoch uint64) (signedCandidate, error) {
	slices.SortFunc(peers, func(a, b *rcnpb.PeerRecord) int {
		return cmp.Compare(a.NodeId, b.NodeId)
	})
	ts := s.now().UTC().Truncate(time.Second)
	kt := &rcnpb.KeyTable{
		Epoch:         newEpoch,
		IssuedAtUnix:  ts.Unix(),
		ExpiresAtUnix: ts.Add(s.leaseTTL).Unix(),
		Peers:         peers,
		SuiteVersion:  rcnpb.CryptoSuiteVersion_CRYPTO_SUITE_VERSION_V1,
	}
	if s.compactBroadcast {
		kt = keytable.CompactKeyTable(kt)
	}
	signed, err := s.signer.SignKeyTable(kt)
	if err != nil {
		return signedCandidate{}, err
	}
	delta, err := keytable.ComputeDelta(s.latestKT, kt)
	if err != nil {
		return signedCandidate{}, fmt.Errorf("compute key table delta: %w", err)
	}
	signedDelta, err := s.signer.SignKeyTableDelta(delta)
	if err != nil {
		return signedCandidate{}, fmt.Errorf("sign key table delta: %w", err)
	}
	return signedCandidate{
		epoch:       newEpoch,
		ts:          ts,
		kt:          kt,
		signed:      signed,
		signedDelta: signedDelta,
	}, nil
}

func (s *MemoryStore) commitLocked(c signedCandidate) {
	baseEpoch := s.epoch
	s.epoch = c.epoch
	s.latest = c.signed
	s.latestKT = c.kt
	s.deltas.put(baseEpoch, c.signedDelta)
}

func validatePeerMLKEMLookupArgs(nodeID uint64, wgPubKey []byte) error {
	if nodeID == 0 && len(wgPubKey) == 0 {
		return fmt.Errorf("%w: node_id or wg_public_key is required", ErrInvalidInput)
	}
	if len(wgPubKey) > 0 && len(wgPubKey) != keytable.WGKeySize {
		return fmt.Errorf("%w: wg_public_key must be %d bytes, got %d", ErrInvalidInput, keytable.WGKeySize, len(wgPubKey))
	}
	return nil
}

type deltaRing struct {
	cap    int
	order  []uint64
	head   int
	count  int
	byBase map[uint64]*rcnpb.SignedKeyTableDelta
}

func newDeltaRing(capacity int) *deltaRing {
	return &deltaRing{
		cap:    capacity,
		order:  make([]uint64, capacity),
		byBase: make(map[uint64]*rcnpb.SignedKeyTableDelta, capacity),
	}
}

func (r *deltaRing) put(baseEpoch uint64, sdelta *rcnpb.SignedKeyTableDelta) {
	if r == nil || r.cap <= 0 || sdelta == nil {
		return
	}
	if _, exists := r.byBase[baseEpoch]; exists {
		r.byBase[baseEpoch] = sdelta
		return
	}
	if r.count == r.cap {
		evict := r.order[r.head]
		delete(r.byBase, evict)
		r.order[r.head] = baseEpoch
		r.head = (r.head + 1) % r.cap
	} else {
		idx := (r.head + r.count) % r.cap
		r.order[idx] = baseEpoch
		r.count++
	}
	r.byBase[baseEpoch] = sdelta
}

func (r *deltaRing) get(baseEpoch uint64) (*rcnpb.SignedKeyTableDelta, bool) {
	if r == nil {
		return nil, false
	}
	d, ok := r.byBase[baseEpoch]
	if !ok {
		return nil, false
	}
	return proto.Clone(d).(*rcnpb.SignedKeyTableDelta), true
}

type subscriber struct {
	mu        sync.Mutex
	closed    bool
	lastEpoch uint64
	ch        chan *rcnpb.SignedKeyTable
}

func (sub *subscriber) deliver(epoch uint64, cloned *rcnpb.SignedKeyTable) {
	sub.mu.Lock()
	defer sub.mu.Unlock()
	if sub.closed || epoch <= sub.lastEpoch {
		return
	}
	sub.lastEpoch = epoch
	// Non-blocking latest-wins fan-out: replace any unread older snapshot
	// without re-cloning.
	select {
	case sub.ch <- cloned:
	default:
		select {
		case <-sub.ch:
		default:
		}
		select {
		case sub.ch <- cloned:
		default:
		}
	}
}

func (sub *subscriber) close() {
	sub.mu.Lock()
	if !sub.closed {
		sub.closed = true
		close(sub.ch)
	}
	sub.mu.Unlock()
}

type subscriberHub struct {
	mu           sync.RWMutex
	maxSubs      int
	closed       bool
	nextID       uint64
	subs         map[uint64]*subscriber
	internalSubs map[uint64]*subscriber
}

func newSubscriberHub(maxSubs int) *subscriberHub {
	if maxSubs <= 0 {
		maxSubs = DefaultMaxSubscribers
	}
	return &subscriberHub{
		maxSubs:      maxSubs,
		subs:         make(map[uint64]*subscriber),
		internalSubs: make(map[uint64]*subscriber),
	}
}

func (h *subscriberHub) setMax(limit int) {
	if limit <= 0 {
		limit = DefaultMaxSubscribers
	}
	h.mu.Lock()
	h.maxSubs = limit
	h.mu.Unlock()
}

func (h *subscriberHub) trySubscribe() (<-chan *rcnpb.SignedKeyTable, func(), error) {
	h.mu.Lock()
	if h.closed {
		h.mu.Unlock()
		ch := make(chan *rcnpb.SignedKeyTable)
		close(ch)
		return ch, func() {}, nil
	}
	if len(h.subs) >= h.maxSubs {
		h.mu.Unlock()
		return nil, nil, ErrTooManySubscribers
	}
	id := h.nextID
	h.nextID++
	sub := &subscriber{ch: make(chan *rcnpb.SignedKeyTable, 1)}
	h.subs[id] = sub
	h.mu.Unlock()

	var once sync.Once
	unsubscribe := func() {
		once.Do(func() {
			h.mu.Lock()
			delete(h.subs, id)
			h.mu.Unlock()
			sub.close()
		})
	}
	return sub.ch, unsubscribe, nil
}

func (h *subscriberHub) subscribe() (<-chan *rcnpb.SignedKeyTable, func()) {
	ch, unsub, err := h.trySubscribe()
	if err != nil {
		closedCh := make(chan *rcnpb.SignedKeyTable)
		close(closedCh)
		return closedCh, func() {}
	}
	return ch, unsub
}

func (h *subscriberHub) subscribeInternal() (<-chan *rcnpb.SignedKeyTable, func()) {
	h.mu.Lock()
	if h.closed {
		h.mu.Unlock()
		ch := make(chan *rcnpb.SignedKeyTable)
		close(ch)
		return ch, func() {}
	}
	id := h.nextID
	h.nextID++
	sub := &subscriber{ch: make(chan *rcnpb.SignedKeyTable, 1)}
	h.internalSubs[id] = sub
	h.mu.Unlock()

	var once sync.Once
	unsubscribe := func() {
		once.Do(func() {
			h.mu.Lock()
			delete(h.internalSubs, id)
			h.mu.Unlock()
			sub.close()
		})
	}
	return sub.ch, unsubscribe
}

func (h *subscriberHub) broadcast(epoch uint64, signed *rcnpb.SignedKeyTable) {
	h.mu.RLock()
	total := len(h.subs) + len(h.internalSubs)
	if total == 0 {
		h.mu.RUnlock()
		return
	}
	targets := make([]*subscriber, 0, total)
	for _, sub := range h.subs {
		targets = append(targets, sub)
	}
	for _, sub := range h.internalSubs {
		targets = append(targets, sub)
	}
	h.mu.RUnlock()

	for _, sub := range targets {
		sub.deliver(epoch, cloneSignedKeyTable(signed))
	}
}

func (h *subscriberHub) closeAll() {
	h.mu.Lock()
	h.closed = true
	subs := h.subs
	internalSubs := h.internalSubs
	h.subs = nil
	h.internalSubs = nil
	h.mu.Unlock()

	for _, sub := range subs {
		sub.close()
	}
	for _, sub := range internalSubs {
		sub.close()
	}
}

func sortPeerClientIPs(p *rcnpb.PeerRecord) {
	slices.SortFunc(p.ClientIps, func(a, b *rcnpb.Ipv4Address) int {
		return cmp.Compare(a.Address, b.Address)
	})
}

func removeClientIP(cips []*rcnpb.Ipv4Address, target uint32) []*rcnpb.Ipv4Address {
	out := make([]*rcnpb.Ipv4Address, 0, len(cips))
	for _, cip := range cips {
		if cip.Address != target {
			out = append(out, cip)
		}
	}
	return out
}

func sortRevocations(recs []RevocationRecord) {
	slices.SortFunc(recs, func(a, b RevocationRecord) int {
		if c := cmp.Compare(a.Epoch, b.Epoch); c != 0 {
			return c
		}
		return bytes.Compare(a.WGPublicKey[:], b.WGPublicKey[:])
	})
}

func cloneUnderlays(in []*rcnpb.UnderlayEndpoint) ([]*rcnpb.UnderlayEndpoint, error) {
	if len(in) == 0 {
		return nil, nil
	}
	if len(in) > MaxUnderlayEndpointsPerPeer {
		return nil, fmt.Errorf("%w: too many underlay endpoints (%d > %d)", ErrInvalidUnderlay, len(in), MaxUnderlayEndpointsPerPeer)
	}
	out := make([]*rcnpb.UnderlayEndpoint, len(in))
	for i, u := range in {
		if u == nil || !isValidUnderlayHost(u.Host) || u.Port == 0 || u.Port > 65535 {
			return nil, fmt.Errorf("%w: entry %d", ErrInvalidUnderlay, i)
		}
		out[i] = proto.Clone(u).(*rcnpb.UnderlayEndpoint)
	}
	return out, nil
}

func isValidUnderlayHost(host string) bool {
	if host == "" || len(host) > 253 {
		return false
	}
	for i := range len(host) {
		b := host[i]
		if b <= 0x20 || b >= 0x7f || b == '[' || b == ']' {
			return false
		}
	}
	if addr, err := netip.ParseAddr(host); err == nil {
		return addr.Zone() == ""
	}
	if host[0] == '.' || host[len(host)-1] == '.' {
		return false
	}
	labels := strings.Split(host, ".")
	for _, label := range labels {
		if len(label) == 0 || len(label) > 63 {
			return false
		}
		if label[0] == '-' || label[len(label)-1] == '-' {
			return false
		}
		for i := range len(label) {
			c := label[i]
			isAlpha := (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z')
			isDigit := c >= '0' && c <= '9'
			if !isAlpha && !isDigit && c != '-' {
				return false
			}
		}
	}
	lastLabel := labels[len(labels)-1]
	allDigits := true
	for i := range len(lastLabel) {
		if lastLabel[i] < '0' || lastLabel[i] > '9' {
			allDigits = false
			break
		}
	}
	return !allDigits
}

func cloneSignedKeyTable(skt *rcnpb.SignedKeyTable) *rcnpb.SignedKeyTable {
	return proto.Clone(skt).(*rcnpb.SignedKeyTable)
}
