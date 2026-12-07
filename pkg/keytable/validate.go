package keytable

import (
	"crypto/mlkem"
	"crypto/sha256"
	"crypto/subtle"
	"errors"
	"fmt"
	"net/netip"
	"strings"

	rcnpb "retrocomp.network/librcn-api"
)

const (
	// WGKeySize is the byte length of a WireGuard Curve25519 static public key.
	WGKeySize = 32

	// MLKEMPublicKeySize is the byte length of an ML-KEM-1024 encapsulation key.
	MLKEMPublicKeySize = mlkem.EncapsulationKeySize1024

	// MLKEMCommitmentSize is the byte length of a SHA-256 ML-KEM public key commitment.
	MLKEMCommitmentSize = sha256.Size

	// MaxUsernameLen is the maximum length of a DNS username label (RFC 1035).
	MaxUsernameLen = 63

	// MaxRelayRegionLen is the maximum byte length of a PeerRecord relay_region.
	MaxRelayRegionLen = 64

	// MaxUnderlayEndpointsPerPeer caps the number of underlay endpoints allowed
	// per PeerRecord.
	MaxUnderlayEndpointsPerPeer = 16
)

// Validation sentinel errors returned by ValidateUsername, ValidateRelayRegion,
// ValidatePeerRecord, ValidateKeyTable, and BuildIndex.
var (
	ErrNilKeyTable              = errors.New("keytable: key table is nil")
	ErrNilPeerRecord            = errors.New("keytable: peer record is nil")
	ErrInvalidNodeID            = errors.New("keytable: node_id must be non-zero")
	ErrInvalidWGKey             = errors.New("keytable: wg_public_key must be 32 bytes")
	ErrInvalidMgmtIP            = errors.New("keytable: mgmt_ip must be in management subnet 10.253.0.0/16")
	ErrInvalidClientIP          = errors.New("keytable: client_ip must be in client subnet 10.128.0.0/10")
	ErrDuplicateClientIP        = errors.New("keytable: duplicate client_ip within peer record")
	ErrInvalidMLKEMCommitment   = errors.New("keytable: mlkem_pubkey_sha256 must be 32 bytes")
	ErrInvalidMLKEMKey          = errors.New("keytable: mlkem_public_key must be a valid 1568-byte ML-KEM-1024 encapsulation key")
	ErrMLKEMCommitmentMissing   = errors.New("keytable: mlkem_public_key requires a 32-byte mlkem_pubkey_sha256 commitment")
	ErrMLKEMCommitmentMismatch  = errors.New("keytable: mlkem_public_key does not match mlkem_pubkey_sha256 commitment")
	ErrInvalidUsername          = errors.New("keytable: username must be a 1-63 char lowercase RFC 1035 label")
	ErrInvalidRelayRegion       = errors.New("keytable: invalid relay region")
	ErrInvalidUnderlay          = errors.New("keytable: invalid underlay endpoint")
	ErrInvalidLease             = errors.New("keytable: expires_at_unix must be > issued_at_unix")
	ErrDuplicateNodeID          = errors.New("keytable: duplicate node_id in key table")
	ErrDuplicateWGKey           = errors.New("keytable: duplicate wg_public_key in key table")
	ErrDuplicateMLKEMKey        = errors.New("keytable: duplicate mlkem_public_key in key table")
	ErrDuplicateMLKEMCommitment = errors.New("keytable: duplicate mlkem_pubkey_sha256 in key table")
	ErrDuplicateUsername        = errors.New("keytable: duplicate username in key table")
	ErrOverlappingIP            = errors.New("keytable: overlay IP owned by multiple peers")
	ErrUnsortedPeers            = errors.New("keytable: peers are not strictly sorted by node_id ascending")
)

// x25519LowOrderPoints lists all 7 canonical Curve25519 u-coordinates in
// [0, 2^255) that have small order (1, 2, 4, or 8) on Curve25519 or its
// quadratic twist (RFC 7748 Section 5). ValidateWGPublicKey rejects both all
// non-canonical encodings (bit 255 set or u >= 2^255 - 19) and every entry in
// this table.
var x25519LowOrderPoints = [...][WGKeySize]byte{
	// 0 (order 2 on E)
	{
		0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
		0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
		0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
		0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
	},
	// 1 (order 4 on E)
	{
		0x01, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
		0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
		0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
		0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
	},
	// order 8 on E
	{
		0xe0, 0xeb, 0x7a, 0x7c, 0x3b, 0x41, 0xb8, 0xae,
		0x16, 0x56, 0xe3, 0xfa, 0xf1, 0x9f, 0xc4, 0x6a,
		0xda, 0x09, 0x8d, 0xeb, 0x9c, 0x32, 0xb1, 0xfd,
		0x86, 0x62, 0x05, 0x16, 0x5f, 0x49, 0xb8, 0x00,
	},
	// order 8 on E
	{
		0x5f, 0x9c, 0x95, 0xbc, 0xa3, 0x50, 0x8c, 0x24,
		0xb1, 0xd0, 0xb1, 0x55, 0x9c, 0x83, 0xef, 0x5b,
		0x04, 0x44, 0x5c, 0xc4, 0x58, 0x1c, 0x8e, 0x86,
		0xd8, 0x22, 0x4e, 0xdd, 0xd0, 0x9f, 0x11, 0x57,
	},
	// p - 1 = 2^255 - 20 (order 4 on twist E')
	{
		0xec, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
		0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
		0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
		0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0x7f,
	},
	// p = 2^255 - 19 ≡ 0 (mod p)
	{
		0xed, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
		0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
		0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
		0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0x7f,
	},
	// p + 1 = 2^255 - 18 ≡ 1 (mod p)
	{
		0xee, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
		0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
		0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
		0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0x7f,
	},
}

// isNonCanonicalX25519 reports whether raw (length WGKeySize) is a
// non-canonical X25519 u-coordinate encoding: either bit 255 is set
// (raw[31]&0x80 != 0) or the little-endian integer u >= 2^255 - 19
// (raw[31] == 0x7f, raw[1..30] == 0xff, and raw[0] >= 0xed).
func isNonCanonicalX25519(raw []byte) bool {
	if raw[WGKeySize-1]&0x80 != 0 {
		return true
	}
	if raw[WGKeySize-1] != 0x7f || raw[0] < 0xed {
		return false
	}
	for i := 1; i < WGKeySize-1; i++ {
		if raw[i] != 0xff {
			return false
		}
	}
	return true
}

// ValidateWGPublicKey verifies that raw is a canonically encoded 32-byte
// WireGuard Curve25519 static public key (bit 255 clear and u < 2^255 - 19)
// and is neither the all-zero key nor any RFC 7748 X25519 low-order point.
func ValidateWGPublicKey(raw []byte) error {
	if len(raw) != WGKeySize {
		return fmt.Errorf("%w: got %d bytes", ErrInvalidWGKey, len(raw))
	}
	if isNonCanonicalX25519(raw) {
		return fmt.Errorf("%w: non-canonical X25519 public key encoding", ErrInvalidWGKey)
	}
	for i := range x25519LowOrderPoints {
		if subtle.ConstantTimeCompare(raw, x25519LowOrderPoints[i][:]) == 1 {
			return fmt.Errorf("%w: rejected low-order X25519 point", ErrInvalidWGKey)
		}
	}
	return nil
}

// ValidateUsername reports whether u is a valid lowercase RFC 1035 subdomain
// label: 1 to 63 ASCII characters from [a-z0-9-] with no leading or trailing
// hyphen.
func ValidateUsername(u string) error {
	if len(u) == 0 || len(u) > MaxUsernameLen {
		return fmt.Errorf("%w: length %d", ErrInvalidUsername, len(u))
	}
	if u[0] == '-' || u[len(u)-1] == '-' {
		return fmt.Errorf("%w: %q must not start or end with '-'", ErrInvalidUsername, u)
	}
	for i := range len(u) {
		c := u[i]
		isLower := c >= 'a' && c <= 'z'
		isDigit := c >= '0' && c <= '9'
		if !isLower && !isDigit && c != '-' {
			return fmt.Errorf("%w: invalid character %q in %q", ErrInvalidUsername, c, u)
		}
	}
	return nil
}

// ValidateRelayRegion reports whether region is either empty (unassigned) or a
// valid 1..64 ASCII character region identifier from [a-z0-9-] starting and
// ending with [a-z0-9].
func ValidateRelayRegion(region string) error {
	if region == "" {
		return nil
	}
	if len(region) > MaxRelayRegionLen {
		return fmt.Errorf("%w: length %d exceeds maximum %d", ErrInvalidRelayRegion, len(region), MaxRelayRegionLen)
	}
	if region[0] == '-' || region[len(region)-1] == '-' {
		return fmt.Errorf("%w: %q must not start or end with '-'", ErrInvalidRelayRegion, region)
	}
	for i := range len(region) {
		c := region[i]
		isLower := c >= 'a' && c <= 'z'
		isDigit := c >= '0' && c <= '9'
		if !isLower && !isDigit && c != '-' {
			return fmt.Errorf("%w: invalid character %q in %q", ErrInvalidRelayRegion, c, region)
		}
	}
	return nil
}

// ValidateUnderlayHost verifies that host is either a valid IP literal without
// a zone ID or a strict RFC-1123 DNS hostname (1..253 ASCII bytes of
// [a-zA-Z0-9.-], 1..63 byte labels with no leading or trailing hyphen, and a
// non-all-numeric final label). It rejects empty strings, brackets, ports,
// whitespace, newlines, and control characters.
func ValidateUnderlayHost(host string) error {
	if host == "" {
		return fmt.Errorf("%w: empty host", ErrInvalidUnderlay)
	}
	if addr, err := netip.ParseAddr(host); err == nil {
		if addr.Zone() != "" {
			return fmt.Errorf("%w: IP address %q must not include zone ID", ErrInvalidUnderlay, host)
		}
		return nil
	}
	if len(host) > 253 {
		return fmt.Errorf("%w: hostname length %d exceeds 253", ErrInvalidUnderlay, len(host))
	}
	labels := strings.Split(host, ".")
	for _, label := range labels {
		if len(label) == 0 || len(label) > 63 {
			return fmt.Errorf("%w: invalid hostname label length %d in %q", ErrInvalidUnderlay, len(label), host)
		}
		if label[0] == '-' || label[len(label)-1] == '-' {
			return fmt.Errorf("%w: hostname label %q must not start or end with '-'", ErrInvalidUnderlay, label)
		}
		for i := range len(label) {
			c := label[i]
			isAlpha := (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z')
			isDigit := c >= '0' && c <= '9'
			if !isAlpha && !isDigit && c != '-' {
				return fmt.Errorf("%w: invalid character %q in hostname %q", ErrInvalidUnderlay, c, host)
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
	if allDigits {
		return fmt.Errorf("%w: final hostname label %q must not be all-numeric", ErrInvalidUnderlay, lastLabel)
	}
	return nil
}

// ValidatePeerRecord verifies the per-peer well-formedness invariant
// (WF_PeerRecord in formal/KeyTable.v) on p.
func ValidatePeerRecord(p *rcnpb.PeerRecord) error {
	if p == nil {
		return ErrNilPeerRecord
	}
	if p.NodeId == 0 {
		return ErrInvalidNodeID
	}
	if err := ValidateWGPublicKey(p.WgPublicKey); err != nil {
		return err
	}
	if p.MgmtIp == nil || !IsMgmtIP(p.MgmtIp.Address) {
		if p.MgmtIp == nil {
			return fmt.Errorf("%w: missing", ErrInvalidMgmtIP)
		}
		return fmt.Errorf("%w: %s", ErrInvalidMgmtIP, FormatIPv4(p.MgmtIp.Address))
	}
	seenClientIPs := make(map[uint32]struct{}, len(p.ClientIps))
	for _, cip := range p.ClientIps {
		if cip == nil || !IsClientIP(cip.Address) {
			if cip == nil {
				return fmt.Errorf("%w: missing", ErrInvalidClientIP)
			}
			return fmt.Errorf("%w: %s", ErrInvalidClientIP, FormatIPv4(cip.Address))
		}
		if _, dup := seenClientIPs[cip.Address]; dup {
			return fmt.Errorf("%w: %s", ErrDuplicateClientIP, FormatIPv4(cip.Address))
		}
		seenClientIPs[cip.Address] = struct{}{}
	}
	if len(p.MlkemPubkeySha256) > 0 && len(p.MlkemPubkeySha256) != MLKEMCommitmentSize {
		return fmt.Errorf("%w: got %d bytes", ErrInvalidMLKEMCommitment, len(p.MlkemPubkeySha256))
	}
	if p.MlkemKeyRegistered && len(p.MlkemPubkeySha256) != MLKEMCommitmentSize {
		return fmt.Errorf("%w: node %d", ErrMLKEMCommitmentMissing, p.NodeId)
	}
	if len(p.MlkemPublicKey) > 0 {
		if len(p.MlkemPubkeySha256) != MLKEMCommitmentSize {
			return fmt.Errorf("%w: node %d", ErrMLKEMCommitmentMissing, p.NodeId)
		}
		if len(p.MlkemPublicKey) != MLKEMPublicKeySize {
			return fmt.Errorf("%w: got %d bytes", ErrInvalidMLKEMKey, len(p.MlkemPublicKey))
		}
		if _, err := mlkem.NewEncapsulationKey1024(p.MlkemPublicKey); err != nil {
			return fmt.Errorf("%w: %v", ErrInvalidMLKEMKey, err)
		}
		sum := sha256.Sum256(p.MlkemPublicKey)
		if subtle.ConstantTimeCompare(sum[:], p.MlkemPubkeySha256) != 1 {
			return fmt.Errorf("%w: node %d", ErrMLKEMCommitmentMismatch, p.NodeId)
		}
	}
	if p.Username != "" {
		if err := ValidateUsername(p.Username); err != nil {
			return err
		}
	}
	if err := ValidateRelayRegion(p.GetRelayRegion()); err != nil {
		return err
	}
	if len(p.UnderlayEndpoints) > MaxUnderlayEndpointsPerPeer {
		return fmt.Errorf("%w: %d endpoints exceeds maximum %d", ErrInvalidUnderlay, len(p.UnderlayEndpoints), MaxUnderlayEndpointsPerPeer)
	}
	for i, ep := range p.UnderlayEndpoints {
		if ep == nil {
			return fmt.Errorf("%w: entry %d is nil", ErrInvalidUnderlay, i)
		}
		if err := ValidateUnderlayHost(ep.Host); err != nil {
			return fmt.Errorf("underlay entry %d: %w", i, err)
		}
		if ep.Port == 0 || ep.Port > 65535 {
			return fmt.Errorf("%w: entry %d port %d out of range [1, 65535]", ErrInvalidUnderlay, i, ep.Port)
		}
	}
	return nil
}

// ValidateKeyTable verifies the global key table well-formedness invariants
// (WF_KeyTable plus lease ordering in formal/KeyTable.v) on kt.
func ValidateKeyTable(kt *rcnpb.KeyTable) error {
	if kt == nil {
		return ErrNilKeyTable
	}
	if kt.ExpiresAtUnix <= kt.IssuedAtUnix {
		return fmt.Errorf("%w: issued=%d expires=%d", ErrInvalidLease, kt.IssuedAtUnix, kt.ExpiresAtUnix)
	}

	seenNodes := make(map[uint64]struct{}, len(kt.Peers))
	seenKeys := make(map[[WGKeySize]byte]struct{}, len(kt.Peers))
	seenMLKEMKeys := make(map[string]struct{}, len(kt.Peers))
	seenMLKEMCommits := make(map[[MLKEMCommitmentSize]byte]struct{}, len(kt.Peers))
	seenUsernames := make(map[string]uint64, len(kt.Peers))
	seenIPs := make(map[uint32]uint64, len(kt.Peers))

	var prevNodeID uint64
	for i, p := range kt.Peers {
		if err := ValidatePeerRecord(p); err != nil {
			return err
		}
		if _, dup := seenNodes[p.NodeId]; dup {
			return fmt.Errorf("%w: %d", ErrDuplicateNodeID, p.NodeId)
		}
		if i > 0 && p.NodeId < prevNodeID {
			return fmt.Errorf("%w: node_id %d follows %d", ErrUnsortedPeers, p.NodeId, prevNodeID)
		}
		prevNodeID = p.NodeId
		seenNodes[p.NodeId] = struct{}{}

		var pk [WGKeySize]byte
		copy(pk[:], p.WgPublicKey)
		if _, dup := seenKeys[pk]; dup {
			return fmt.Errorf("%w: node %d", ErrDuplicateWGKey, p.NodeId)
		}
		seenKeys[pk] = struct{}{}

		if len(p.MlkemPublicKey) > 0 {
			mk := string(p.MlkemPublicKey)
			if _, dup := seenMLKEMKeys[mk]; dup {
				return fmt.Errorf("%w: node %d", ErrDuplicateMLKEMKey, p.NodeId)
			}
			seenMLKEMKeys[mk] = struct{}{}
		}

		if len(p.MlkemPubkeySha256) > 0 {
			var commit [MLKEMCommitmentSize]byte
			copy(commit[:], p.MlkemPubkeySha256)
			if _, dup := seenMLKEMCommits[commit]; dup {
				return fmt.Errorf("%w: node %d", ErrDuplicateMLKEMCommitment, p.NodeId)
			}
			seenMLKEMCommits[commit] = struct{}{}
		}

		if p.Username != "" {
			if owner, dup := seenUsernames[p.Username]; dup {
				return fmt.Errorf("%w: %q claimed by nodes %d and %d", ErrDuplicateUsername, p.Username, owner, p.NodeId)
			}
			seenUsernames[p.Username] = p.NodeId
		}

		mgmtIP := p.MgmtIp.Address
		if owner, exists := seenIPs[mgmtIP]; exists {
			return fmt.Errorf("%w: %s claimed by nodes %d and %d", ErrOverlappingIP, FormatIPv4(mgmtIP), owner, p.NodeId)
		}
		seenIPs[mgmtIP] = p.NodeId

		for _, cip := range p.ClientIps {
			if owner, exists := seenIPs[cip.Address]; exists {
				return fmt.Errorf("%w: %s claimed by nodes %d and %d", ErrOverlappingIP, FormatIPv4(cip.Address), owner, p.NodeId)
			}
			seenIPs[cip.Address] = p.NodeId
		}
	}
	return nil
}

// Index provides O(1) read-only lookups over a validated KeyTable by node ID,
// WireGuard public key, or owned overlay IP ({mgmt_ip} U client_ips).
type Index struct {
	byNode map[uint64]*rcnpb.PeerRecord
	byKey  map[[WGKeySize]byte]*rcnpb.PeerRecord
	byIP   map[uint32]*rcnpb.PeerRecord
}

// BuildIndex validates kt with ValidateKeyTable and constructs an O(1) Index.
func BuildIndex(kt *rcnpb.KeyTable) (*Index, error) {
	if err := ValidateKeyTable(kt); err != nil {
		return nil, err
	}

	ipCount := len(kt.Peers)
	for _, p := range kt.Peers {
		ipCount += len(p.ClientIps)
	}

	idx := &Index{
		byNode: make(map[uint64]*rcnpb.PeerRecord, len(kt.Peers)),
		byKey:  make(map[[WGKeySize]byte]*rcnpb.PeerRecord, len(kt.Peers)),
		byIP:   make(map[uint32]*rcnpb.PeerRecord, ipCount),
	}
	for _, p := range kt.Peers {
		idx.byNode[p.NodeId] = p

		var pk [WGKeySize]byte
		copy(pk[:], p.WgPublicKey)
		idx.byKey[pk] = p

		idx.byIP[p.MgmtIp.Address] = p
		for _, cip := range p.ClientIps {
			idx.byIP[cip.Address] = p
		}
	}
	return idx, nil
}

// ByNode returns the PeerRecord with the given nodeID, if present.
func (idx *Index) ByNode(nodeID uint64) (*rcnpb.PeerRecord, bool) {
	if idx == nil {
		return nil, false
	}
	p, ok := idx.byNode[nodeID]
	return p, ok
}

// ByKey returns the PeerRecord with the given 32-byte WireGuard public key, if present.
func (idx *Index) ByKey(pubKey [WGKeySize]byte) (*rcnpb.PeerRecord, bool) {
	if idx == nil {
		return nil, false
	}
	p, ok := idx.byKey[pubKey]
	return p, ok
}

// ByIP returns the unique PeerRecord whose AllowedIPs contain ip, if present.
func (idx *Index) ByIP(ip uint32) (*rcnpb.PeerRecord, bool) {
	if idx == nil {
		return nil, false
	}
	p, ok := idx.byIP[ip]
	return p, ok
}
