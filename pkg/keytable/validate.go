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
)

// Validation sentinel errors returned by ValidateUsername, ValidatePeerRecord,
// ValidateKeyTable, and BuildIndex.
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
	ErrInvalidUnderlay          = errors.New("keytable: invalid underlay endpoint")
	ErrInvalidLease             = errors.New("keytable: expires_at_unix must be > issued_at_unix")
	ErrDuplicateNodeID          = errors.New("keytable: duplicate node_id in key table")
	ErrDuplicateWGKey           = errors.New("keytable: duplicate wg_public_key in key table")
	ErrDuplicateMLKEMKey        = errors.New("keytable: duplicate mlkem_public_key in key table")
	ErrDuplicateMLKEMCommitment = errors.New("keytable: duplicate mlkem_pubkey_sha256 in key table")
	ErrDuplicateUsername        = errors.New("keytable: duplicate username in key table")
	ErrOverlappingIP            = errors.New("keytable: overlay IP owned by multiple peers")
)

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
	if len(p.WgPublicKey) != WGKeySize {
		return fmt.Errorf("%w: got %d bytes", ErrInvalidWGKey, len(p.WgPublicKey))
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

	for _, p := range kt.Peers {
		if err := ValidatePeerRecord(p); err != nil {
			return err
		}
		if _, dup := seenNodes[p.NodeId]; dup {
			return fmt.Errorf("%w: %d", ErrDuplicateNodeID, p.NodeId)
		}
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
