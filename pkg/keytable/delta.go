package keytable

import (
	"cmp"
	"crypto/sha512"
	"crypto/subtle"
	"errors"
	"fmt"
	"slices"
	"time"

	"google.golang.org/protobuf/proto"

	rcnpb "retrocomp.network/librcn-api"
)

// V1DeltaDomainContext is the fixed domain-separation context for
// CRYPTO_SUITE_VERSION_V1 signatures over canonical KeyTableDelta payloads.
// It is distinct from V1DomainContext ("rcn-keytable-v1") and OTA signing
// contexts so full-table and delta signatures can never be confused.
const V1DeltaDomainContext = "rcn-keytable-delta-v1"

// Delta validation and verification sentinel errors.
var (
	ErrNilDelta               = errors.New("keytable: key table delta is nil")
	ErrNilSignedDelta         = errors.New("keytable: signed key table delta is nil")
	ErrDeltaBaseEpochMismatch = errors.New("keytable: delta base_epoch does not match base key table epoch")
	ErrDeltaEpochOrder        = errors.New("keytable: delta new_epoch must be strictly greater than base_epoch")
	ErrDeltaDigestMismatch    = errors.New("keytable: applied key table SHA-384 does not match full_table_sha384")
	ErrInvalidDelta           = errors.New("keytable: invalid key table delta")
)

// CompactKeyTable returns a deep clone of kt with the 1,568-byte
// MlkemPublicKey stripped from every peer record while setting
// MlkemKeyRegistered to true whenever a key was registered and preserving the
// 32-byte MlkemPubkeySha256 commitment.
func CompactKeyTable(kt *rcnpb.KeyTable) *rcnpb.KeyTable {
	if kt == nil {
		return nil
	}
	out := proto.Clone(kt).(*rcnpb.KeyTable)
	for _, p := range out.Peers {
		if p == nil {
			continue
		}
		if len(p.MlkemPublicKey) > 0 {
			p.MlkemKeyRegistered = true
			p.MlkemPublicKey = nil
		}
	}
	return out
}

// CanonicalKeyTableSHA384 returns the SHA-384 digest of the deterministic
// protobuf serialization of kt.
func CanonicalKeyTableSHA384(kt *rcnpb.KeyTable) ([sha512.Size384]byte, error) {
	if kt == nil {
		return [sha512.Size384]byte{}, ErrNilKeyTable
	}
	raw, err := proto.MarshalOptions{Deterministic: true}.Marshal(kt)
	if err != nil {
		return [sha512.Size384]byte{}, fmt.Errorf("marshal key table: %w", err)
	}
	return sha512.Sum384(raw), nil
}

// ComputeDelta validates prev and next, requires next.Epoch > prev.Epoch, and
// constructs a minimal deterministic KeyTableDelta transitioning prev to next.
// UpsertedPeers and RemovedNodeIds are sorted ascending by node ID, and
// FullTableSha384 commits to the canonical sorted form of next.
func ComputeDelta(prev, next *rcnpb.KeyTable) (*rcnpb.KeyTableDelta, error) {
	if err := ValidateKeyTable(prev); err != nil {
		return nil, fmt.Errorf("validate prev key table: %w", err)
	}
	if err := ValidateKeyTable(next); err != nil {
		return nil, fmt.Errorf("validate next key table: %w", err)
	}
	if next.Epoch <= prev.Epoch {
		return nil, fmt.Errorf("%w: next=%d prev=%d", ErrDeltaEpochOrder, next.Epoch, prev.Epoch)
	}

	prevByID := make(map[uint64]*rcnpb.PeerRecord, len(prev.Peers))
	for _, p := range prev.Peers {
		prevByID[p.NodeId] = p
	}
	nextByID := make(map[uint64]*rcnpb.PeerRecord, len(next.Peers))
	for _, p := range next.Peers {
		nextByID[p.NodeId] = p
	}

	var upserted []*rcnpb.PeerRecord
	for _, np := range next.Peers {
		pp, exists := prevByID[np.NodeId]
		if !exists || !proto.Equal(pp, np) {
			upserted = append(upserted, proto.Clone(np).(*rcnpb.PeerRecord))
		}
	}
	slices.SortFunc(upserted, func(a, b *rcnpb.PeerRecord) int {
		return cmp.Compare(a.NodeId, b.NodeId)
	})

	var removed []uint64
	for _, pp := range prev.Peers {
		if _, exists := nextByID[pp.NodeId]; !exists {
			removed = append(removed, pp.NodeId)
		}
	}
	slices.Sort(removed)

	canonicalNext := proto.Clone(next).(*rcnpb.KeyTable)
	slices.SortFunc(canonicalNext.Peers, func(a, b *rcnpb.PeerRecord) int {
		return cmp.Compare(a.NodeId, b.NodeId)
	})
	digest, err := CanonicalKeyTableSHA384(canonicalNext)
	if err != nil {
		return nil, err
	}

	return &rcnpb.KeyTableDelta{
		BaseEpoch:       prev.Epoch,
		NewEpoch:        next.Epoch,
		IssuedAtUnix:    next.IssuedAtUnix,
		ExpiresAtUnix:   next.ExpiresAtUnix,
		SuiteVersion:    next.SuiteVersion,
		UpsertedPeers:   upserted,
		RemovedNodeIds:  removed,
		FullTableSha384: digest[:],
	}, nil
}

// ValidateKeyTableDelta verifies structural invariants on delta.
func ValidateKeyTableDelta(delta *rcnpb.KeyTableDelta) error {
	if delta == nil {
		return ErrNilDelta
	}
	if delta.NewEpoch <= delta.BaseEpoch {
		return fmt.Errorf("%w: new=%d base=%d", ErrDeltaEpochOrder, delta.NewEpoch, delta.BaseEpoch)
	}
	if delta.ExpiresAtUnix <= delta.IssuedAtUnix {
		return fmt.Errorf("%w: issued=%d expires=%d", ErrInvalidLease, delta.IssuedAtUnix, delta.ExpiresAtUnix)
	}
	if len(delta.FullTableSha384) != sha512.Size384 {
		return fmt.Errorf("%w: full_table_sha384 must be %d bytes, got %d", ErrInvalidDelta, sha512.Size384, len(delta.FullTableSha384))
	}

	removed := make(map[uint64]struct{}, len(delta.RemovedNodeIds))
	var prevRemoved uint64
	for i, id := range delta.RemovedNodeIds {
		if id == 0 {
			return fmt.Errorf("%w: removed node_id must be non-zero", ErrInvalidDelta)
		}
		if _, dup := removed[id]; dup {
			return fmt.Errorf("%w: duplicate removed node_id %d", ErrInvalidDelta, id)
		}
		if i > 0 && id < prevRemoved {
			return fmt.Errorf("%w: removed node_id %d follows %d", ErrUnsortedPeers, id, prevRemoved)
		}
		prevRemoved = id
		removed[id] = struct{}{}
	}

	upserted := make(map[uint64]struct{}, len(delta.UpsertedPeers))
	var prevUpserted uint64
	for i, p := range delta.UpsertedPeers {
		if err := ValidatePeerRecord(p); err != nil {
			return err
		}
		if _, dup := upserted[p.NodeId]; dup {
			return fmt.Errorf("%w: duplicate upserted node_id %d", ErrInvalidDelta, p.NodeId)
		}
		if i > 0 && p.NodeId < prevUpserted {
			return fmt.Errorf("%w: upserted node_id %d follows %d", ErrUnsortedPeers, p.NodeId, prevUpserted)
		}
		if _, both := removed[p.NodeId]; both {
			return fmt.Errorf("%w: node_id %d appears in both upserted and removed", ErrInvalidDelta, p.NodeId)
		}
		prevUpserted = p.NodeId
		upserted[p.NodeId] = struct{}{}
	}
	return nil
}

// ApplyDelta applies delta onto base, verifies in constant time that
// CanonicalKeyTableSHA384(next) equals delta.FullTableSha384, and then
// validates the resulting KeyTable fail-closed. Checking the digest first
// ensures that a diverged local base table surfaces as ErrDeltaDigestMismatch
// rather than a peer collision error, allowing callers to trigger an immediate
// full-table resync.
func ApplyDelta(base *rcnpb.KeyTable, delta *rcnpb.KeyTableDelta) (*rcnpb.KeyTable, error) {
	if err := ValidateKeyTable(base); err != nil {
		return nil, fmt.Errorf("validate base key table: %w", err)
	}
	if err := ValidateKeyTableDelta(delta); err != nil {
		return nil, err
	}
	if base.Epoch != delta.BaseEpoch {
		return nil, fmt.Errorf("%w: base=%d delta.base=%d", ErrDeltaBaseEpochMismatch, base.Epoch, delta.BaseEpoch)
	}

	peersByID := make(map[uint64]*rcnpb.PeerRecord, len(base.Peers)+len(delta.UpsertedPeers))
	for _, p := range base.Peers {
		peersByID[p.NodeId] = proto.Clone(p).(*rcnpb.PeerRecord)
	}
	for _, id := range delta.RemovedNodeIds {
		delete(peersByID, id)
	}
	for _, p := range delta.UpsertedPeers {
		peersByID[p.NodeId] = proto.Clone(p).(*rcnpb.PeerRecord)
	}

	peers := make([]*rcnpb.PeerRecord, 0, len(peersByID))
	for _, p := range peersByID {
		peers = append(peers, p)
	}
	slices.SortFunc(peers, func(a, b *rcnpb.PeerRecord) int {
		return cmp.Compare(a.NodeId, b.NodeId)
	})

	next := &rcnpb.KeyTable{
		Epoch:         delta.NewEpoch,
		IssuedAtUnix:  delta.IssuedAtUnix,
		ExpiresAtUnix: delta.ExpiresAtUnix,
		Peers:         peers,
		SuiteVersion:  delta.SuiteVersion,
	}
	gotDigest, err := CanonicalKeyTableSHA384(next)
	if err != nil {
		return nil, err
	}
	if subtle.ConstantTimeCompare(gotDigest[:], delta.FullTableSha384) != 1 {
		return nil, ErrDeltaDigestMismatch
	}
	if err := ValidateKeyTable(next); err != nil {
		return nil, err
	}
	return next, nil
}

// SignKeyTableDelta validates delta, deterministically marshals it, and signs
// the payload under V1DeltaDomainContext using CRYPTO_SUITE_VERSION_V1.
func (s *SignerV1) SignKeyTableDelta(delta *rcnpb.KeyTableDelta) (*rcnpb.SignedKeyTableDelta, error) {
	if err := ValidateKeyTableDelta(delta); err != nil {
		return nil, err
	}
	if delta.SuiteVersion != rcnpb.CryptoSuiteVersion_CRYPTO_SUITE_VERSION_V1 {
		return nil, fmt.Errorf("%w: expected V1, got %v", ErrInvalidSuiteVersion, delta.SuiteVersion)
	}

	payload, err := proto.MarshalOptions{Deterministic: true}.Marshal(delta)
	if err != nil {
		return nil, fmt.Errorf("marshal key table delta: %w", err)
	}

	ecdsaSig, mldsaSig, err := s.SignPayloadV1(V1DeltaDomainContext, payload)
	if err != nil {
		return nil, err
	}

	return &rcnpb.SignedKeyTableDelta{
		CanonicalPayload: payload,
		SuiteVersion:     rcnpb.CryptoSuiteVersion_CRYPTO_SUITE_VERSION_V1,
		Signatures: []*rcnpb.Signature{
			{
				Algorithm: rcnpb.SignatureAlgorithm_SIGNATURE_ALGORITHM_ECDSA_P384_SHA384,
				KeyId:     s.keyID,
				Signature: ecdsaSig,
			},
			{
				Algorithm: rcnpb.SignatureAlgorithm_SIGNATURE_ALGORITHM_ML_DSA_65,
				KeyId:     s.keyID,
				Signature: mldsaSig,
			},
		},
	}, nil
}

// VerifyAndApplyDelta performs fail-closed verification of sdelta under
// V1DeltaDomainContext and applies it onto base:
//  1. Rejects nil sdelta and enforces sdelta.SuiteVersion >= minSuite and a known immutable suite.
//  2. Verifies the exact required hybrid signature set from a single pinned key ID.
//  3. Unmarshals CanonicalPayload and checks inner SuiteVersion matches envelope.
//  4. Enforces lease validity (now.Unix() <= delta.ExpiresAtUnix).
//  5. Validates structural delta invariants (ValidateKeyTableDelta).
//  6. Requires non-nil base, enforces strict epoch monotonicity (delta.NewEpoch > base.Epoch),
//     applies delta to base, verifies FullTableSha384, and validates WF_KeyTable.
func (v *Verifier) VerifyAndApplyDelta(base *rcnpb.KeyTable, sdelta *rcnpb.SignedKeyTableDelta, now time.Time) (*rcnpb.KeyTable, error) {
	if sdelta == nil {
		return nil, ErrNilSignedDelta
	}
	if sdelta.SuiteVersion < v.minSuite {
		return nil, fmt.Errorf("%w: got %v, minimum %v", ErrSuiteDowngrade, sdelta.SuiteVersion, v.minSuite)
	}

	switch sdelta.SuiteVersion {
	case rcnpb.CryptoSuiteVersion_CRYPTO_SUITE_VERSION_V1:
		if err := v.verifyV1SignaturesForDomain(V1DeltaDomainContext, sdelta.CanonicalPayload, sdelta.Signatures); err != nil {
			return nil, err
		}
	default:
		return nil, fmt.Errorf("%w: %v", ErrInvalidSuiteVersion, sdelta.SuiteVersion)
	}

	delta := &rcnpb.KeyTableDelta{}
	if err := proto.Unmarshal(sdelta.CanonicalPayload, delta); err != nil {
		return nil, fmt.Errorf("unmarshal key table delta payload: %w", err)
	}
	if delta.SuiteVersion != sdelta.SuiteVersion {
		return nil, fmt.Errorf("%w: envelope=%v payload=%v", ErrSuiteMismatch, sdelta.SuiteVersion, delta.SuiteVersion)
	}
	if now.Unix() > delta.ExpiresAtUnix {
		return nil, fmt.Errorf("%w: now=%d expires=%d", ErrLeaseExpired, now.Unix(), delta.ExpiresAtUnix)
	}
	if err := ValidateKeyTableDelta(delta); err != nil {
		return nil, err
	}
	if base == nil {
		return nil, ErrNilKeyTable
	}
	if delta.NewEpoch <= base.Epoch {
		return nil, fmt.Errorf("%w: got %d, base %d", ErrEpochRollback, delta.NewEpoch, base.Epoch)
	}
	return ApplyDelta(base, delta)
}
