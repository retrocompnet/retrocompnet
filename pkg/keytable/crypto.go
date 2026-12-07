package keytable

import (
	"bytes"
	"crypto/ecdsa"
	"crypto/elliptic"
	"crypto/mldsa"
	"crypto/rand"
	"crypto/sha512"
	"encoding/asn1"
	"errors"
	"fmt"
	"math/big"
	"strings"
	"time"

	"google.golang.org/protobuf/proto"

	rcnpb "retrocomp.network/librcn-api"
)

// V1DomainContext is the fixed domain-separation context for CRYPTO_SUITE_VERSION_V1
// signatures over canonical KeyTable payloads.
const V1DomainContext = "rcn-keytable-v1"

// Signing and verification sentinel errors.
var (
	ErrEmptyKeyID          = errors.New("keytable: key_id must be non-empty")
	ErrEmptyDomain         = errors.New("keytable: domain context must be non-empty")
	ErrInvalidDomain       = errors.New("keytable: domain context must not contain NUL bytes")
	ErrInvalidKey          = errors.New("keytable: invalid signing or verification key")
	ErrNilSignedKeyTable   = errors.New("keytable: signed key table is nil")
	ErrInvalidSuiteVersion = errors.New("keytable: unsupported crypto suite version")
	ErrSuiteDowngrade      = errors.New("keytable: crypto suite version below minimum floor")
	ErrSuiteMismatch       = errors.New("keytable: inner KeyTable suite_version does not match envelope")
	ErrInvalidSignatureSet = errors.New("keytable: signature set does not match suite requirements")
	ErrUnknownKeyID        = errors.New("keytable: unknown signing key_id")
	ErrInvalidSignature    = errors.New("keytable: signature verification failed")
	ErrEpochRollback       = errors.New("keytable: key table epoch is not strictly greater than last seen")
	ErrLeaseExpired        = errors.New("keytable: key table lease has expired")
)

// PublicKeyV1 holds the pinned hybrid verification keys for a CRYPTO_SUITE_VERSION_V1
// coordination authority key ID.
type PublicKeyV1 struct {
	KeyID string
	ECDSA *ecdsa.PublicKey
	MLDSA *mldsa.PublicKey
}

func validatePublicKeyV1(pk *PublicKeyV1) error {
	if pk == nil {
		return fmt.Errorf("%w: nil public key", ErrInvalidKey)
	}
	if pk.KeyID == "" {
		return ErrEmptyKeyID
	}
	if pk.ECDSA == nil || pk.ECDSA.Curve != elliptic.P384() {
		return fmt.Errorf("%w: ECDSA key must use NIST P-384", ErrInvalidKey)
	}
	if pk.MLDSA == nil || pk.MLDSA.Parameters() != mldsa.MLDSA65() {
		return fmt.Errorf("%w: ML-DSA key must use ML-DSA-65", ErrInvalidKey)
	}
	return nil
}

// SignerV1 signs KeyTables using CRYPTO_SUITE_VERSION_V1 (ECDSA P-384 with
// SHA-384 plus ML-DSA-65). A SignerV1 is safe for concurrent use.
type SignerV1 struct {
	keyID    string
	ecdsaKey *ecdsa.PrivateKey
	mldsaKey *mldsa.PrivateKey
}

// GenerateSignerV1 creates a fresh CRYPTO_SUITE_VERSION_V1 hybrid signing keypair.
func GenerateSignerV1(keyID string) (*SignerV1, error) {
	if keyID == "" {
		return nil, ErrEmptyKeyID
	}
	ecdsaKey, err := ecdsa.GenerateKey(elliptic.P384(), rand.Reader)
	if err != nil {
		return nil, fmt.Errorf("generate ECDSA P-384 key: %w", err)
	}
	mldsaKey, err := mldsa.GenerateKey(mldsa.MLDSA65())
	if err != nil {
		return nil, fmt.Errorf("generate ML-DSA-65 key: %w", err)
	}
	return NewSignerV1(keyID, ecdsaKey, mldsaKey)
}

// NewSignerV1 wraps existing ECDSA P-384 and ML-DSA-65 private keys into a SignerV1.
func NewSignerV1(keyID string, ecdsaKey *ecdsa.PrivateKey, mldsaKey *mldsa.PrivateKey) (*SignerV1, error) {
	if keyID == "" {
		return nil, ErrEmptyKeyID
	}
	if ecdsaKey == nil || ecdsaKey.Curve != elliptic.P384() {
		return nil, fmt.Errorf("%w: ECDSA private key must use NIST P-384", ErrInvalidKey)
	}
	if mldsaKey == nil || mldsaKey.PublicKey().Parameters() != mldsa.MLDSA65() {
		return nil, fmt.Errorf("%w: ML-DSA private key must use ML-DSA-65", ErrInvalidKey)
	}
	return &SignerV1{
		keyID:    keyID,
		ecdsaKey: ecdsaKey,
		mldsaKey: mldsaKey,
	}, nil
}

// KeyID returns the signer's key identifier.
func (s *SignerV1) KeyID() string {
	return s.keyID
}

// PublicKeyV1 returns the corresponding hybrid verification public key.
func (s *SignerV1) PublicKeyV1() *PublicKeyV1 {
	return &PublicKeyV1{
		KeyID: s.keyID,
		ECDSA: &s.ecdsaKey.PublicKey,
		MLDSA: s.mldsaKey.PublicKey(),
	}
}

// SignPayloadV1 signs payload under a required non-empty domain-separation
// context using CRYPTO_SUITE_VERSION_V1 (ECDSA P-384 with SHA-384 plus
// ML-DSA-65). Signatures produced under one domain cannot verify under another.
// ECDSA-P384 signatures are normalized to canonical DER low-S form
// (1 <= s <= (n-1)/2).
func (s *SignerV1) SignPayloadV1(domain string, payload []byte) (ecdsaSig, mldsaSig []byte, err error) {
	if err := validateDomain(domain); err != nil {
		return nil, nil, err
	}

	digest := v1ECDSADigestForDomain(domain, payload)
	rawECDSASig, err := ecdsa.SignASN1(rand.Reader, s.ecdsaKey, digest[:])
	if err != nil {
		return nil, nil, fmt.Errorf("sign ECDSA-P384: %w", err)
	}
	ecdsaSig, err = normalizeECDSAP384LowS(rawECDSASig)
	if err != nil {
		return nil, nil, fmt.Errorf("normalize ECDSA-P384 signature: %w", err)
	}

	mldsaSig, err = s.mldsaKey.Sign(rand.Reader, payload, &mldsa.Options{Context: domain})
	if err != nil {
		return nil, nil, fmt.Errorf("sign ML-DSA-65: %w", err)
	}
	return ecdsaSig, mldsaSig, nil
}

// SignKeyTable validates kt, deterministically marshals it, and produces a
// CRYPTO_SUITE_VERSION_V1 SignedKeyTable carrying both ECDSA-P384-SHA384 and
// ML-DSA-65 signatures.
func (s *SignerV1) SignKeyTable(kt *rcnpb.KeyTable) (*rcnpb.SignedKeyTable, error) {
	if err := ValidateKeyTable(kt); err != nil {
		return nil, err
	}
	if kt.SuiteVersion != rcnpb.CryptoSuiteVersion_CRYPTO_SUITE_VERSION_V1 {
		return nil, fmt.Errorf("%w: expected V1, got %v", ErrInvalidSuiteVersion, kt.SuiteVersion)
	}

	payload, err := proto.MarshalOptions{Deterministic: true}.Marshal(kt)
	if err != nil {
		return nil, fmt.Errorf("marshal key table: %w", err)
	}

	ecdsaSig, mldsaSig, err := s.SignPayloadV1(V1DomainContext, payload)
	if err != nil {
		return nil, err
	}

	return &rcnpb.SignedKeyTable{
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

// Verifier verifies SignedKeyTable envelopes fail-closed against a pinned set
// of authority public keys and a minimum CryptoSuiteVersion floor. A Verifier
// is safe for concurrent use.
type Verifier struct {
	keys     map[string]*PublicKeyV1
	minSuite rcnpb.CryptoSuiteVersion
}

// NewVerifier constructs a Verifier enforcing minSuite (defaulting to
// CRYPTO_SUITE_VERSION_V1 when UNSPECIFIED) with the given pinned keys.
func NewVerifier(minSuite rcnpb.CryptoSuiteVersion, keys ...*PublicKeyV1) (*Verifier, error) {
	if minSuite == rcnpb.CryptoSuiteVersion_CRYPTO_SUITE_VERSION_UNSPECIFIED {
		minSuite = rcnpb.CryptoSuiteVersion_CRYPTO_SUITE_VERSION_V1
	}
	if minSuite != rcnpb.CryptoSuiteVersion_CRYPTO_SUITE_VERSION_V1 {
		return nil, fmt.Errorf("%w: %v", ErrInvalidSuiteVersion, minSuite)
	}
	if len(keys) == 0 {
		return nil, fmt.Errorf("%w: at least one pinned public key is required", ErrInvalidKey)
	}

	pinned := make(map[string]*PublicKeyV1, len(keys))
	for _, k := range keys {
		if err := validatePublicKeyV1(k); err != nil {
			return nil, err
		}
		if _, dup := pinned[k.KeyID]; dup {
			return nil, fmt.Errorf("%w: duplicate key_id %q", ErrInvalidKey, k.KeyID)
		}
		pinned[k.KeyID] = &PublicKeyV1{
			KeyID: k.KeyID,
			ECDSA: k.ECDSA,
			MLDSA: k.MLDSA,
		}
	}
	return &Verifier{
		keys:     pinned,
		minSuite: minSuite,
	}, nil
}

// VerifySignedKeyTable performs fail-closed verification of skt:
//  1. Enforces skt.SuiteVersion >= minSuite and a known immutable suite.
//  2. Verifies the exact required hybrid signature set from a single pinned key ID.
//  3. Unmarshals CanonicalPayload and checks inner SuiteVersion matches envelope.
//  4. Enforces strict epoch monotonicity (kt.Epoch > lastSeenEpoch).
//  5. Enforces lease validity (now.Unix() <= kt.ExpiresAtUnix).
//  6. Validates WF_KeyTable invariants via ValidateKeyTable.
func (v *Verifier) VerifySignedKeyTable(skt *rcnpb.SignedKeyTable, now time.Time, lastSeenEpoch uint64) (*rcnpb.KeyTable, error) {
	if skt == nil {
		return nil, ErrNilSignedKeyTable
	}
	if skt.SuiteVersion < v.minSuite {
		return nil, fmt.Errorf("%w: got %v, minimum %v", ErrSuiteDowngrade, skt.SuiteVersion, v.minSuite)
	}

	switch skt.SuiteVersion {
	case rcnpb.CryptoSuiteVersion_CRYPTO_SUITE_VERSION_V1:
		if err := v.verifyV1Signatures(skt); err != nil {
			return nil, err
		}
	default:
		return nil, fmt.Errorf("%w: %v", ErrInvalidSuiteVersion, skt.SuiteVersion)
	}

	kt := &rcnpb.KeyTable{}
	if err := proto.Unmarshal(skt.CanonicalPayload, kt); err != nil {
		return nil, fmt.Errorf("unmarshal key table payload: %w", err)
	}
	if kt.SuiteVersion != skt.SuiteVersion {
		return nil, fmt.Errorf("%w: envelope=%v payload=%v", ErrSuiteMismatch, skt.SuiteVersion, kt.SuiteVersion)
	}
	if kt.Epoch <= lastSeenEpoch {
		return nil, fmt.Errorf("%w: got %d, last seen %d", ErrEpochRollback, kt.Epoch, lastSeenEpoch)
	}
	if now.Unix() > kt.ExpiresAtUnix {
		return nil, fmt.Errorf("%w: now=%d expires=%d", ErrLeaseExpired, now.Unix(), kt.ExpiresAtUnix)
	}
	if err := ValidateKeyTable(kt); err != nil {
		return nil, err
	}
	return kt, nil
}

// VerifyPayloadV1 verifies both ECDSA-P384-SHA384 and ML-DSA-65 signatures
// over payload under a required non-empty domain-separation context using the
// pinned public key identified by keyID.
func (v *Verifier) VerifyPayloadV1(domain, keyID string, payload, ecdsaSig, mldsaSig []byte) error {
	if err := validateDomain(domain); err != nil {
		return err
	}
	if keyID == "" {
		return ErrEmptyKeyID
	}

	pk, ok := v.keys[keyID]
	if !ok {
		return fmt.Errorf("%w: %q", ErrUnknownKeyID, keyID)
	}
	if len(ecdsaSig) == 0 || len(mldsaSig) == 0 {
		return fmt.Errorf("%w: both ECDSA-P384-SHA384 and ML-DSA-65 signatures are required", ErrInvalidSignature)
	}
	if err := validateCanonicalECDSAP384LowS(ecdsaSig); err != nil {
		return err
	}

	digest := v1ECDSADigestForDomain(domain, payload)
	if !ecdsa.VerifyASN1(pk.ECDSA, digest[:], ecdsaSig) {
		return fmt.Errorf("%w: ECDSA-P384-SHA384 check failed", ErrInvalidSignature)
	}
	if err := mldsa.Verify(pk.MLDSA, payload, mldsaSig, &mldsa.Options{Context: domain}); err != nil {
		return fmt.Errorf("%w: ML-DSA-65 check failed: %v", ErrInvalidSignature, err)
	}
	return nil
}

func (v *Verifier) verifyV1Signatures(skt *rcnpb.SignedKeyTable) error {
	return v.verifyV1SignaturesForDomain(V1DomainContext, skt.CanonicalPayload, skt.Signatures)
}

func (v *Verifier) verifyV1SignaturesForDomain(domain string, payload []byte, sigs []*rcnpb.Signature) error {
	if len(sigs) != 2 {
		return fmt.Errorf("%w: V1 requires exactly 2 signatures, got %d", ErrInvalidSignatureSet, len(sigs))
	}

	var ecdsaSig, mldsaSig *rcnpb.Signature
	for _, sig := range sigs {
		if sig == nil {
			return fmt.Errorf("%w: nil signature entry", ErrInvalidSignatureSet)
		}
		switch sig.Algorithm {
		case rcnpb.SignatureAlgorithm_SIGNATURE_ALGORITHM_ECDSA_P384_SHA384:
			if ecdsaSig != nil {
				return fmt.Errorf("%w: duplicate ECDSA-P384-SHA384 signature", ErrInvalidSignatureSet)
			}
			ecdsaSig = sig
		case rcnpb.SignatureAlgorithm_SIGNATURE_ALGORITHM_ML_DSA_65:
			if mldsaSig != nil {
				return fmt.Errorf("%w: duplicate ML-DSA-65 signature", ErrInvalidSignatureSet)
			}
			mldsaSig = sig
		default:
			return fmt.Errorf("%w: unexpected algorithm %v for V1", ErrInvalidSignatureSet, sig.Algorithm)
		}
	}
	if ecdsaSig == nil || mldsaSig == nil {
		return fmt.Errorf("%w: V1 requires both ECDSA-P384-SHA384 and ML-DSA-65", ErrInvalidSignatureSet)
	}
	if ecdsaSig.KeyId == "" || ecdsaSig.KeyId != mldsaSig.KeyId {
		return fmt.Errorf("%w: mismatched or empty key_id (%q vs %q)", ErrInvalidSignatureSet, ecdsaSig.KeyId, mldsaSig.KeyId)
	}

	return v.VerifyPayloadV1(domain, ecdsaSig.KeyId, payload, ecdsaSig.Signature, mldsaSig.Signature)
}

var (
	p384Order     = elliptic.P384().Params().N
	p384HalfOrder = new(big.Int).Rsh(p384Order, 1)
)

const maxCanonicalP384ECDSASigBytes = 104

type ecdsaSignatureASN1 struct {
	R, S *big.Int
}

func validateDomain(domain string) error {
	if domain == "" {
		return ErrEmptyDomain
	}
	if strings.IndexByte(domain, 0) >= 0 {
		return ErrInvalidDomain
	}
	return nil
}

func normalizeECDSAP384LowS(sig []byte) ([]byte, error) {
	var parsed ecdsaSignatureASN1
	rest, err := asn1.Unmarshal(sig, &parsed)
	if err != nil || len(rest) != 0 || parsed.R == nil || parsed.S == nil {
		return nil, fmt.Errorf("%w: malformed ECDSA ASN.1 signature", ErrInvalidSignature)
	}
	if parsed.R.Sign() <= 0 || parsed.R.Cmp(p384Order) >= 0 {
		return nil, fmt.Errorf("%w: ECDSA r out of range", ErrInvalidSignature)
	}
	if parsed.S.Sign() <= 0 || parsed.S.Cmp(p384Order) >= 0 {
		return nil, fmt.Errorf("%w: ECDSA s out of range", ErrInvalidSignature)
	}
	if parsed.S.Cmp(p384HalfOrder) > 0 {
		parsed.S = new(big.Int).Sub(p384Order, parsed.S)
	}
	canonical, err := asn1.Marshal(parsed)
	if err != nil {
		return nil, fmt.Errorf("marshal canonical ECDSA ASN.1 signature: %w", err)
	}
	return canonical, nil
}

func validateCanonicalECDSAP384LowS(sig []byte) error {
	if len(sig) == 0 || len(sig) > maxCanonicalP384ECDSASigBytes {
		return fmt.Errorf("%w: ECDSA signature length %d out of range", ErrInvalidSignature, len(sig))
	}
	var parsed ecdsaSignatureASN1
	rest, err := asn1.Unmarshal(sig, &parsed)
	if err != nil || len(rest) != 0 || parsed.R == nil || parsed.S == nil {
		return fmt.Errorf("%w: malformed ECDSA ASN.1 signature", ErrInvalidSignature)
	}
	if parsed.R.Sign() <= 0 || parsed.R.Cmp(p384Order) >= 0 {
		return fmt.Errorf("%w: ECDSA r out of range", ErrInvalidSignature)
	}
	if parsed.S.Sign() <= 0 || parsed.S.Cmp(p384HalfOrder) > 0 {
		return fmt.Errorf("%w: ECDSA s must be canonical low-S", ErrInvalidSignature)
	}
	canonical, err := asn1.Marshal(parsed)
	if err != nil || !bytes.Equal(canonical, sig) {
		return fmt.Errorf("%w: non-canonical ECDSA DER signature", ErrInvalidSignature)
	}
	return nil
}

func v1ECDSADigestForDomain(domain string, payload []byte) [sha512.Size384]byte {
	h := sha512.New384()
	// hash.Hash.Write never returns an error.
	_, _ = h.Write([]byte(domain))
	_, _ = h.Write([]byte{0x00})
	_, _ = h.Write(payload)
	var digest [sha512.Size384]byte
	h.Sum(digest[:0])
	return digest
}
