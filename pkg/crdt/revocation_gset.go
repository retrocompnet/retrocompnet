// Package crdt implements conflict-free replicated data types (CRDTs) for the
// Retrocomp Network control plane: a signed Grow-Only Set for permanent key
// revocations, a Last-Write-Wins Map for underlay locators, and a Max-Register
// for peer liveness observations.
package crdt

import (
	"bytes"
	"cmp"
	"encoding/binary"
	"errors"
	"fmt"
	"slices"
	"sync"
	"time"

	"retrocomp.network/pkg/keytable"
)

// RevocationDomainContext is the fixed domain-separation context for
// CRYPTO_SUITE_VERSION_V1 signatures over RevocationCertificate payloads.
// It is distinct from KeyTable ("rcn-keytable-v1"), KeyTableDelta
// ("rcn-keytable-delta-v1"), and OTA signing contexts.
const RevocationDomainContext = "rcn-revoke-v1"

// Revocation certificate sentinel errors.
var (
	ErrNilSigner         = errors.New("crdt: signer is required")
	ErrNilVerifier       = errors.New("crdt: verifier is required")
	ErrNilRevocationCert = errors.New("crdt: revocation certificate is nil")
)

const revocationPayloadSize = keytable.WGKeySize + 8 + 8

// RevocationCertificate is a dual-signed (ECDSA-P384 + ML-DSA-65) permanent
// revocation record for a WireGuard static public key.
type RevocationCertificate struct {
	WGPublicKey   [32]byte
	RevokedEpoch  uint64
	RevokedAtUnix int64
	KeyID         string
	ECDSASig      []byte
	MLDSASig      []byte
}

func encodeRevocationPayload(wgPub [32]byte, epoch uint64, revokedAtUnix int64) []byte {
	buf := make([]byte, revocationPayloadSize)
	copy(buf[:32], wgPub[:])
	binary.BigEndian.PutUint64(buf[32:40], epoch)
	binary.BigEndian.PutUint64(buf[40:48], uint64(revokedAtUnix))
	return buf
}

// SignRevocationCert creates a CRYPTO_SUITE_VERSION_V1 hybrid-signed
// RevocationCertificate under RevocationDomainContext ("rcn-revoke-v1").
func SignRevocationCert(signer *keytable.SignerV1, wgPub [32]byte, epoch uint64, revokedAt time.Time) (*RevocationCertificate, error) {
	if signer == nil {
		return nil, ErrNilSigner
	}
	revokedAtUnix := revokedAt.UTC().Unix()
	payload := encodeRevocationPayload(wgPub, epoch, revokedAtUnix)
	ecdsaSig, mldsaSig, err := signer.SignPayloadV1(RevocationDomainContext, payload)
	if err != nil {
		return nil, fmt.Errorf("sign revocation certificate: %w", err)
	}
	return &RevocationCertificate{
		WGPublicKey:   wgPub,
		RevokedEpoch:  epoch,
		RevokedAtUnix: revokedAtUnix,
		KeyID:         signer.KeyID(),
		ECDSASig:      ecdsaSig,
		MLDSASig:      mldsaSig,
	}, nil
}

// VerifyRevocationCert verifies both the ECDSA-P384-SHA384 and ML-DSA-65
// signatures on cert under RevocationDomainContext ("rcn-revoke-v1") against
// verifier's pinned authority public keys.
func VerifyRevocationCert(verifier *keytable.Verifier, cert *RevocationCertificate) error {
	if verifier == nil {
		return ErrNilVerifier
	}
	if cert == nil {
		return ErrNilRevocationCert
	}
	payload := encodeRevocationPayload(cert.WGPublicKey, cert.RevokedEpoch, cert.RevokedAtUnix)
	return verifier.VerifyPayloadV1(RevocationDomainContext, cert.KeyID, payload, cert.ECDSASig, cert.MLDSASig)
}

func cloneRevocationCert(cert *RevocationCertificate) *RevocationCertificate {
	if cert == nil {
		return nil
	}
	return &RevocationCertificate{
		WGPublicKey:   cert.WGPublicKey,
		RevokedEpoch:  cert.RevokedEpoch,
		RevokedAtUnix: cert.RevokedAtUnix,
		KeyID:         cert.KeyID,
		ECDSASig:      bytes.Clone(cert.ECDSASig),
		MLDSASig:      bytes.Clone(cert.MLDSASig),
	}
}

// compareRevocationCert defines a strict total order on RevocationCertificate
// values for the same WGPublicKey so Merge is commutative, associative, and
// idempotent even if two distinct valid certificates exist for one key.
func compareRevocationCert(a, b *RevocationCertificate) int {
	if c := cmp.Compare(a.RevokedEpoch, b.RevokedEpoch); c != 0 {
		return c
	}
	if c := cmp.Compare(a.RevokedAtUnix, b.RevokedAtUnix); c != 0 {
		return c
	}
	if c := cmp.Compare(a.KeyID, b.KeyID); c != 0 {
		return c
	}
	if c := bytes.Compare(a.ECDSASig, b.ECDSASig); c != 0 {
		return c
	}
	return bytes.Compare(a.MLDSASig, b.MLDSASig)
}

func sortRevocationCerts(certs []*RevocationCertificate) {
	slices.SortFunc(certs, func(a, b *RevocationCertificate) int {
		if c := bytes.Compare(a.WGPublicKey[:], b.WGPublicKey[:]); c != 0 {
			return c
		}
		return compareRevocationCert(a, b)
	})
}

// RevocationGSet is a concurrency-safe Grow-Only Set (G-Set) CRDT of
// authority-signed WireGuard key revocation certificates.
type RevocationGSet struct {
	mu    sync.RWMutex
	certs map[[32]byte]*RevocationCertificate
}

// NewRevocationGSet returns an empty RevocationGSet.
func NewRevocationGSet() *RevocationGSet {
	return &RevocationGSet{
		certs: make(map[[32]byte]*RevocationCertificate),
	}
}

// AddVerified verifies cert against verifier and inserts it into the G-Set.
// It returns added=true iff cert.WGPublicKey was not already present in the set.
func (g *RevocationGSet) AddVerified(verifier *keytable.Verifier, cert *RevocationCertificate) (bool, error) {
	if err := VerifyRevocationCert(verifier, cert); err != nil {
		return false, err
	}
	cloned := cloneRevocationCert(cert)

	g.mu.Lock()
	defer g.mu.Unlock()

	if g.certs == nil {
		g.certs = make(map[[32]byte]*RevocationCertificate)
	}
	existing, exists := g.certs[cloned.WGPublicKey]
	if !exists {
		g.certs[cloned.WGPublicKey] = cloned
		return true, nil
	}
	if compareRevocationCert(cloned, existing) > 0 {
		g.certs[cloned.WGPublicKey] = cloned
	}
	return false, nil
}

// Merge computes the set union of g and other, strictly verifying every
// certificate in other against verifier before mutating g. It returns the count
// of newly revoked keys added to g.
func (g *RevocationGSet) Merge(verifier *keytable.Verifier, other *RevocationGSet) (int, error) {
	if verifier == nil {
		return 0, ErrNilVerifier
	}
	if other == nil {
		return 0, nil
	}

	// Snapshot other before locking g to avoid lock-ordering deadlocks when
	// merging concurrently or merging a set into itself.
	incoming := other.Certificates()
	for _, cert := range incoming {
		if err := VerifyRevocationCert(verifier, cert); err != nil {
			return 0, err
		}
	}

	g.mu.Lock()
	defer g.mu.Unlock()

	if g.certs == nil {
		g.certs = make(map[[32]byte]*RevocationCertificate, len(incoming))
	}
	added := 0
	for _, cert := range incoming {
		existing, exists := g.certs[cert.WGPublicKey]
		if !exists {
			g.certs[cert.WGPublicKey] = cert
			added++
			continue
		}
		if compareRevocationCert(cert, existing) > 0 {
			g.certs[cert.WGPublicKey] = cert
		}
	}
	return added, nil
}

// IsRevoked reports whether wgPub is present in the revocation G-Set.
func (g *RevocationGSet) IsRevoked(wgPub [32]byte) bool {
	if g == nil {
		return false
	}
	g.mu.RLock()
	defer g.mu.RUnlock()
	_, ok := g.certs[wgPub]
	return ok
}

// Certificates returns defensive copies of all revocation certificates in g,
// deterministically sorted by WGPublicKey and then RevokedEpoch.
func (g *RevocationGSet) Certificates() []*RevocationCertificate {
	if g == nil {
		return nil
	}
	g.mu.RLock()
	out := make([]*RevocationCertificate, 0, len(g.certs))
	for _, cert := range g.certs {
		out = append(out, cloneRevocationCert(cert))
	}
	g.mu.RUnlock()

	sortRevocationCerts(out)
	return out
}

// Diff returns defensive copies of all certificates in g whose WGPublicKey is
// not marked true in known, deterministically sorted by WGPublicKey and then
// RevokedEpoch.
func (g *RevocationGSet) Diff(known map[[32]byte]bool) []*RevocationCertificate {
	if g == nil {
		return nil
	}
	g.mu.RLock()
	var out []*RevocationCertificate
	for key, cert := range g.certs {
		if !known[key] {
			out = append(out, cloneRevocationCert(cert))
		}
	}
	g.mu.RUnlock()

	sortRevocationCerts(out)
	return out
}

// Len returns the number of revoked WireGuard public keys in g.
func (g *RevocationGSet) Len() int {
	if g == nil {
		return 0
	}
	g.mu.RLock()
	defer g.mu.RUnlock()
	return len(g.certs)
}
