package keytable

import (
	"bytes"
	"crypto/ecdsa"
	"crypto/elliptic"
	"crypto/mldsa"
	"crypto/x509"
	"encoding/json"
	"encoding/pem"
	"errors"
	"fmt"
	"io"
	"os"
	"path/filepath"

	rcnpb "retrocomp.network/librcn-api"
)

const (
	v1SuiteVersionName = "CRYPTO_SUITE_VERSION_V1"
	pemPrivateKeyType  = "PRIVATE KEY"
	pemPublicKeyType   = "PUBLIC KEY"
)

type signerV1File struct {
	KeyID           string `json:"key_id"`
	SuiteVersion    string `json:"suite_version"`
	ECDSAPrivatePEM string `json:"ecdsa_private_pem"`
	MLDSA65Seed     []byte `json:"mldsa65_seed"`
}

type publicKeyV1File struct {
	KeyID          string `json:"key_id"`
	SuiteVersion   string `json:"suite_version"`
	ECDSAPublicPEM string `json:"ecdsa_public_pem"`
	MLDSA65Public  []byte `json:"mldsa65_public"`
}

// SaveSignerV1 atomically serializes s to path with mode 0600. It writes to a
// temporary file in the target directory, fsyncs it, and renames it into place
// so crashes never leave a partially written private key file.
func SaveSignerV1(path string, s *SignerV1) error {
	if path == "" {
		return fmt.Errorf("%w: file path must be non-empty", ErrInvalidKey)
	}
	if s == nil {
		return fmt.Errorf("%w: nil signer", ErrInvalidKey)
	}
	if s.keyID == "" {
		return ErrEmptyKeyID
	}
	if s.ecdsaKey == nil || s.ecdsaKey.Curve != elliptic.P384() {
		return fmt.Errorf("%w: ECDSA private key must use NIST P-384", ErrInvalidKey)
	}
	if s.mldsaKey == nil || s.mldsaKey.PublicKey().Parameters() != mldsa.MLDSA65() {
		return fmt.Errorf("%w: ML-DSA private key must use ML-DSA-65", ErrInvalidKey)
	}

	ecdsaDER, err := x509.MarshalPKCS8PrivateKey(s.ecdsaKey)
	if err != nil {
		return fmt.Errorf("marshal ECDSA P-384 private key: %w", err)
	}
	ecdsaPEM := pem.EncodeToMemory(&pem.Block{
		Type:  pemPrivateKeyType,
		Bytes: ecdsaDER,
	})

	seed := s.mldsaKey.Bytes()
	if len(seed) != mldsa.PrivateKeySize {
		return fmt.Errorf("%w: unexpected ML-DSA-65 seed length %d", ErrInvalidKey, len(seed))
	}

	doc := signerV1File{
		KeyID:           s.keyID,
		SuiteVersion:    rcnpb.CryptoSuiteVersion_CRYPTO_SUITE_VERSION_V1.String(),
		ECDSAPrivatePEM: string(ecdsaPEM),
		MLDSA65Seed:     seed,
	}
	raw, err := json.MarshalIndent(doc, "", "  ")
	if err != nil {
		return fmt.Errorf("marshal signer file: %w", err)
	}
	raw = append(raw, '\n')

	return atomicWriteFile(path, raw, 0o600)
}

// LoadSignerV1 reads and strictly validates a CRYPTO_SUITE_VERSION_V1 signing
// key file previously written by SaveSignerV1.
func LoadSignerV1(path string) (*SignerV1, error) {
	raw, err := os.ReadFile(path)
	if err != nil {
		return nil, fmt.Errorf("read signer file: %w", err)
	}
	return unmarshalSignerV1(raw)
}

func unmarshalSignerV1(raw []byte) (*SignerV1, error) {
	var doc signerV1File
	if err := decodeStrictJSON(raw, &doc); err != nil {
		return nil, fmt.Errorf("%w: parse signer file: %v", ErrInvalidKey, err)
	}
	if doc.SuiteVersion != v1SuiteVersionName {
		return nil, fmt.Errorf("%w: got %q, want %q", ErrInvalidSuiteVersion, doc.SuiteVersion, v1SuiteVersionName)
	}
	if doc.KeyID == "" {
		return nil, ErrEmptyKeyID
	}

	block, rest := pem.Decode([]byte(doc.ECDSAPrivatePEM))
	if block == nil || block.Type != pemPrivateKeyType || len(bytes.TrimSpace(rest)) != 0 {
		return nil, fmt.Errorf("%w: invalid ECDSA PKCS#8 PEM block", ErrInvalidKey)
	}
	parsedKey, err := x509.ParsePKCS8PrivateKey(block.Bytes)
	if err != nil {
		return nil, fmt.Errorf("%w: parse ECDSA PKCS#8 private key: %v", ErrInvalidKey, err)
	}
	ecdsaKey, ok := parsedKey.(*ecdsa.PrivateKey)
	if !ok || ecdsaKey.Curve != elliptic.P384() {
		return nil, fmt.Errorf("%w: ECDSA private key must use NIST P-384", ErrInvalidKey)
	}

	if len(doc.MLDSA65Seed) != mldsa.PrivateKeySize {
		return nil, fmt.Errorf("%w: ML-DSA-65 seed must be %d bytes, got %d", ErrInvalidKey, mldsa.PrivateKeySize, len(doc.MLDSA65Seed))
	}
	mldsaKey, err := mldsa.NewPrivateKey(mldsa.MLDSA65(), doc.MLDSA65Seed)
	if err != nil {
		return nil, fmt.Errorf("%w: construct ML-DSA-65 private key: %v", ErrInvalidKey, err)
	}

	return NewSignerV1(doc.KeyID, ecdsaKey, mldsaKey)
}

// SavePublicKeyV1 atomically serializes pk to path with mode 0644 for pinning
// on endpoints.
func SavePublicKeyV1(path string, pk *PublicKeyV1) error {
	if path == "" {
		return fmt.Errorf("%w: file path must be non-empty", ErrInvalidKey)
	}
	if err := validatePublicKeyV1(pk); err != nil {
		return err
	}

	ecdsaDER, err := x509.MarshalPKIXPublicKey(pk.ECDSA)
	if err != nil {
		return fmt.Errorf("marshal ECDSA P-384 public key: %w", err)
	}
	ecdsaPEM := pem.EncodeToMemory(&pem.Block{
		Type:  pemPublicKeyType,
		Bytes: ecdsaDER,
	})

	doc := publicKeyV1File{
		KeyID:          pk.KeyID,
		SuiteVersion:   rcnpb.CryptoSuiteVersion_CRYPTO_SUITE_VERSION_V1.String(),
		ECDSAPublicPEM: string(ecdsaPEM),
		MLDSA65Public:  pk.MLDSA.Bytes(),
	}
	raw, err := json.MarshalIndent(doc, "", "  ")
	if err != nil {
		return fmt.Errorf("marshal public key file: %w", err)
	}
	raw = append(raw, '\n')

	return atomicWriteFile(path, raw, 0o644)
}

// LoadPublicKeyV1 reads and strictly validates a CRYPTO_SUITE_VERSION_V1 public
// key bundle previously written by SavePublicKeyV1.
func LoadPublicKeyV1(path string) (*PublicKeyV1, error) {
	raw, err := os.ReadFile(path)
	if err != nil {
		return nil, fmt.Errorf("read public key file: %w", err)
	}
	return unmarshalPublicKeyV1(raw)
}

func unmarshalPublicKeyV1(raw []byte) (*PublicKeyV1, error) {
	var doc publicKeyV1File
	if err := decodeStrictJSON(raw, &doc); err != nil {
		return nil, fmt.Errorf("%w: parse public key file: %v", ErrInvalidKey, err)
	}
	if doc.SuiteVersion != v1SuiteVersionName {
		return nil, fmt.Errorf("%w: got %q, want %q", ErrInvalidSuiteVersion, doc.SuiteVersion, v1SuiteVersionName)
	}
	if doc.KeyID == "" {
		return nil, ErrEmptyKeyID
	}

	block, rest := pem.Decode([]byte(doc.ECDSAPublicPEM))
	if block == nil || block.Type != pemPublicKeyType || len(bytes.TrimSpace(rest)) != 0 {
		return nil, fmt.Errorf("%w: invalid ECDSA PKIX PEM block", ErrInvalidKey)
	}
	parsedPub, err := x509.ParsePKIXPublicKey(block.Bytes)
	if err != nil {
		return nil, fmt.Errorf("%w: parse ECDSA PKIX public key: %v", ErrInvalidKey, err)
	}
	ecdsaPub, ok := parsedPub.(*ecdsa.PublicKey)
	if !ok || ecdsaPub.Curve != elliptic.P384() {
		return nil, fmt.Errorf("%w: ECDSA public key must use NIST P-384", ErrInvalidKey)
	}

	mldsaPub, err := mldsa.NewPublicKey(mldsa.MLDSA65(), doc.MLDSA65Public)
	if err != nil {
		return nil, fmt.Errorf("%w: parse ML-DSA-65 public key: %v", ErrInvalidKey, err)
	}

	pk := &PublicKeyV1{
		KeyID: doc.KeyID,
		ECDSA: ecdsaPub,
		MLDSA: mldsaPub,
	}
	if err := validatePublicKeyV1(pk); err != nil {
		return nil, err
	}
	return pk, nil
}

func decodeStrictJSON(raw []byte, dst any) error {
	dec := json.NewDecoder(bytes.NewReader(raw))
	dec.DisallowUnknownFields()
	if err := dec.Decode(dst); err != nil {
		return err
	}
	var trailing any
	if err := dec.Decode(&trailing); !errors.Is(err, io.EOF) {
		return errors.New("unexpected trailing data after JSON object")
	}
	return nil
}

func atomicWriteFile(path string, data []byte, perm os.FileMode) error {
	dir := filepath.Dir(path)
	tmp, err := os.CreateTemp(dir, ".rcn-key-*.tmp")
	if err != nil {
		return fmt.Errorf("create temp key file: %w", err)
	}
	tmpPath := tmp.Name()
	committed := false
	closed := false
	defer func() {
		if !closed {
			_ = tmp.Close() // Best-effort cleanup on error path.
		}
		if !committed {
			_ = os.Remove(tmpPath) // Best-effort cleanup of uncommitted temp file.
		}
	}()

	if err := tmp.Chmod(perm); err != nil {
		return fmt.Errorf("chmod temp key file: %w", err)
	}
	if _, err := tmp.Write(data); err != nil {
		return fmt.Errorf("write temp key file: %w", err)
	}
	if err := tmp.Sync(); err != nil {
		return fmt.Errorf("sync temp key file: %w", err)
	}
	if err := tmp.Close(); err != nil {
		closed = true
		return fmt.Errorf("close temp key file: %w", err)
	}
	closed = true

	if err := os.Rename(tmpPath, path); err != nil {
		return fmt.Errorf("rename temp key file: %w", err)
	}
	committed = true
	return nil
}
