package keytable

import (
	"bytes"
	"crypto/ecdsa"
	"crypto/elliptic"
	"crypto/mldsa"
	"crypto/x509"
	"encoding/base64"
	"encoding/json"
	"encoding/pem"
	"errors"
	"fmt"
	"io"
	"os"
	"path/filepath"
	"unicode/utf16"
	"unicode/utf8"

	rcnpb "retrocomp.network/librcn-api"
)

// MaxKeyFileBytes caps the maximum size of serialized signer and public key
// JSON files loaded from disk.
const MaxKeyFileBytes = 64 << 10

// ErrKeyFileTooLarge is returned when a key file exceeds MaxKeyFileBytes.
var ErrKeyFileTooLarge = errors.New("keytable: key file exceeds maximum size")

const (
	v1SuiteVersionName  = "CRYPTO_SUITE_VERSION_V1"
	pemPrivateKeyType   = "PRIVATE KEY"
	pemPublicKeyType    = "PUBLIC KEY"
	pemPrivateKeyHeader = "-----BEGIN " + pemPrivateKeyType + "-----\n"
	pemPrivateKeyFooter = "-----END " + pemPrivateKeyType + "-----\n"
	pemLineWidth        = 64
)

func pemPrivateKeyEncodedLen(derLen int) int {
	b64Len := base64.StdEncoding.EncodedLen(derLen)
	lines := (b64Len + pemLineWidth - 1) / pemLineWidth
	return len(pemPrivateKeyHeader) + b64Len + lines + len(pemPrivateKeyFooter)
}

func appendPEMPrivateKey(dst, der []byte) []byte {
	b64DER := make([]byte, base64.StdEncoding.EncodedLen(len(der)))
	defer clear(b64DER)
	base64.StdEncoding.Encode(b64DER, der)

	dst = append(dst, pemPrivateKeyHeader...)
	for off := 0; off < len(b64DER); off += pemLineWidth {
		end := min(off+pemLineWidth, len(b64DER))
		dst = append(dst, b64DER[off:end]...)
		dst = append(dst, '\n')
	}
	return append(dst, pemPrivateKeyFooter...)
}

// secretStringBytes marshals and unmarshals a JSON string directly to/from a
// zeroable byte slice so private PEM material is never copied into an
// immutable Go string.
type secretStringBytes []byte

func appendJSONEscapedByte(dst []byte, b byte) ([]byte, bool) {
	switch b {
	case '"':
		return append(dst, '\\', '"'), true
	case '\\':
		return append(dst, '\\', '\\'), true
	case '\b':
		return append(dst, '\\', 'b'), true
	case '\f':
		return append(dst, '\\', 'f'), true
	case '\n':
		return append(dst, '\\', 'n'), true
	case '\r':
		return append(dst, '\\', 'r'), true
	case '\t':
		return append(dst, '\\', 't'), true
	default:
		if b < 0x20 {
			const hexDigits = "0123456789abcdef"
			return append(dst, '\\', 'u', '0', '0', hexDigits[b>>4], hexDigits[b&0x0f]), true
		}
		return dst, false
	}
}

func appendJSONStringBytes(dst, src []byte) []byte {
	dst = append(dst, '"')
	for i := 0; i < len(src); {
		if b := src[i]; b < utf8.RuneSelf {
			if next, escaped := appendJSONEscapedByte(dst, b); escaped {
				dst = next
			} else {
				dst = append(dst, b)
			}
			i++
			continue
		}
		r, size := utf8.DecodeRune(src[i:])
		if r == utf8.RuneError && size == 1 {
			dst = append(dst, `\ufffd`...)
			i++
			continue
		}
		if r == '\u2028' {
			dst = append(dst, `\u2028`...)
			i += size
			continue
		}
		if r == '\u2029' {
			dst = append(dst, `\u2029`...)
			i += size
			continue
		}
		dst = append(dst, src[i:i+size]...)
		i += size
	}
	return append(dst, '"')
}

func (s secretStringBytes) MarshalJSON() ([]byte, error) {
	return appendJSONStringBytes(make([]byte, 0, len(s)+16), s), nil
}

func (s *secretStringBytes) UnmarshalJSON(data []byte) error {
	if len(data) < 2 || data[0] != '"' || data[len(data)-1] != '"' {
		return errors.New("expected JSON string")
	}
	inner := data[1 : len(data)-1]
	out := make([]byte, 0, len(inner))
	clearOnErr := true
	defer func() {
		if clearOnErr {
			clear(out)
		}
	}()
	for i := 0; i < len(inner); i++ {
		b := inner[i]
		if b < 0x20 {
			return errors.New("unescaped control character in JSON string")
		}
		if b != '\\' {
			out = append(out, b)
			continue
		}
		i++
		if i >= len(inner) {
			return errors.New("truncated escape sequence in JSON string")
		}
		switch inner[i] {
		case '"', '\\', '/':
			out = append(out, inner[i])
		case 'b':
			out = append(out, '\b')
		case 'f':
			out = append(out, '\f')
		case 'n':
			out = append(out, '\n')
		case 'r':
			out = append(out, '\r')
		case 't':
			out = append(out, '\t')
		case 'u':
			if i+4 >= len(inner) {
				return errors.New("truncated unicode escape in JSON string")
			}
			r1, ok := parseHex4(inner[i+1 : i+5])
			if !ok {
				return errors.New("invalid unicode escape in JSON string")
			}
			i += 4
			r := rune(r1)
			if r >= 0xd800 && r <= 0xdbff && i+6 < len(inner) && inner[i+1] == '\\' && inner[i+2] == 'u' {
				if r2, ok := parseHex4(inner[i+3 : i+7]); ok && r2 >= 0xdc00 && r2 <= 0xdfff {
					r = utf16.DecodeRune(r, rune(r2))
					i += 6
				}
			}
			out = utf8.AppendRune(out, r)
		default:
			return fmt.Errorf("invalid escape sequence \\%c in JSON string", inner[i])
		}
	}
	clear(*s)
	*s = out
	clearOnErr = false
	return nil
}

func parseHex4(b []byte) (uint16, bool) {
	var v uint16
	for _, c := range b {
		v <<= 4
		switch {
		case c >= '0' && c <= '9':
			v |= uint16(c - '0')
		case c >= 'a' && c <= 'f':
			v |= uint16(c - 'a' + 10)
		case c >= 'A' && c <= 'F':
			v |= uint16(c - 'A' + 10)
		default:
			return 0, false
		}
	}
	return v, true
}

type signerV1File struct {
	KeyID           string            `json:"key_id"`
	SuiteVersion    string            `json:"suite_version"`
	ECDSAPrivatePEM secretStringBytes `json:"ecdsa_private_pem"`
	MLDSA65Seed     []byte            `json:"mldsa65_seed"`
}

var signerV1AllowedFields = map[string]struct{}{
	"key_id":            {},
	"suite_version":     {},
	"ecdsa_private_pem": {},
	"mldsa65_seed":      {},
}

type publicKeyV1File struct {
	KeyID          string `json:"key_id"`
	SuiteVersion   string `json:"suite_version"`
	ECDSAPublicPEM string `json:"ecdsa_public_pem"`
	MLDSA65Public  []byte `json:"mldsa65_public"`
}

var publicKeyV1AllowedFields = map[string]struct{}{
	"key_id":           {},
	"suite_version":    {},
	"ecdsa_public_pem": {},
	"mldsa65_public":   {},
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
	defer clear(ecdsaDER)
	ecdsaPEM := appendPEMPrivateKey(make([]byte, 0, pemPrivateKeyEncodedLen(len(ecdsaDER))), ecdsaDER)
	defer clear(ecdsaPEM[:cap(ecdsaPEM)])

	seed := s.mldsaKey.Bytes()
	defer clear(seed)
	if len(seed) != mldsa.PrivateKeySize {
		return fmt.Errorf("%w: unexpected ML-DSA-65 seed length %d", ErrInvalidKey, len(seed))
	}

	suiteVersion := rcnpb.CryptoSuiteVersion_CRYPTO_SUITE_VERSION_V1.String()
	b64Seed := make([]byte, base64.StdEncoding.EncodedLen(len(seed)))
	defer clear(b64Seed)
	base64.StdEncoding.Encode(b64Seed, seed)

	// Format the fixed-schema JSON directly into a single pre-allocated buffer
	// so encoding/json never copies private key bytes into pooled encodeStates.
	// Worst-case JSON escaping expands each byte to 6 bytes (\u00xx).
	bufCap := 256 + len(s.keyID)*6 + len(suiteVersion)*6 + len(ecdsaPEM)*6 + len(b64Seed)
	if bufCap < 4096 {
		bufCap = 4096
	}
	buf := make([]byte, 0, bufCap)
	defer func() {
		clear(buf[:cap(buf)])
	}()

	buf = append(buf, "{\n  \"key_id\": "...)
	buf = appendJSONStringBytes(buf, []byte(s.keyID))
	buf = append(buf, ",\n  \"suite_version\": "...)
	buf = appendJSONStringBytes(buf, []byte(suiteVersion))
	buf = append(buf, ",\n  \"ecdsa_private_pem\": "...)
	buf = appendJSONStringBytes(buf, ecdsaPEM)
	buf = append(buf, ",\n  \"mldsa65_seed\": \""...)
	buf = append(buf, b64Seed...)
	buf = append(buf, "\"\n}\n"...)

	return atomicWriteFile(path, buf, 0o600)
}

// LoadSignerV1 reads and strictly validates a CRYPTO_SUITE_VERSION_V1 signing
// key file previously written by SaveSignerV1.
func LoadSignerV1(path string) (*SignerV1, error) {
	raw, err := readKeyFileCapped(path)
	if err != nil {
		return nil, fmt.Errorf("read signer file: %w", err)
	}
	defer clear(raw[:cap(raw)])
	return unmarshalSignerV1(raw)
}

func unmarshalSignerV1(raw []byte) (*SignerV1, error) {
	var doc signerV1File
	defer func() {
		clear(doc.ECDSAPrivatePEM)
		clear(doc.MLDSA65Seed)
	}()
	if err := decodeStrictJSON(raw, &doc, signerV1AllowedFields); err != nil {
		return nil, fmt.Errorf("%w: parse signer file: %v", ErrInvalidKey, err)
	}
	if doc.SuiteVersion != v1SuiteVersionName {
		return nil, fmt.Errorf("%w: got %q, want %q", ErrInvalidSuiteVersion, doc.SuiteVersion, v1SuiteVersionName)
	}
	if doc.KeyID == "" {
		return nil, ErrEmptyKeyID
	}

	block, rest := pem.Decode(doc.ECDSAPrivatePEM)
	if block != nil {
		defer clear(block.Bytes)
	}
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
	raw, err := readKeyFileCapped(path)
	if err != nil {
		return nil, fmt.Errorf("read public key file: %w", err)
	}
	return unmarshalPublicKeyV1(raw)
}

func readKeyFileCapped(path string) ([]byte, error) {
	f, err := os.Open(path)
	if err != nil {
		return nil, err
	}
	defer func() {
		// Read-only file; close error cannot affect bytes already read.
		_ = f.Close()
	}()

	if info, err := f.Stat(); err == nil {
		if info.IsDir() {
			return nil, fmt.Errorf("%w: %q is a directory", ErrInvalidKey, path)
		}
		if info.Mode().IsRegular() && info.Size() > MaxKeyFileBytes {
			return nil, fmt.Errorf("%w: %w (%d bytes > %d)", ErrInvalidKey, ErrKeyFileTooLarge, info.Size(), MaxKeyFileBytes)
		}
	}

	// Read directly into a single pre-allocated buffer to avoid io.ReadAll's
	// intermediate reallocations stranding private key bytes on the heap.
	buf := make([]byte, 0, MaxKeyFileBytes+1)
	for {
		n, readErr := f.Read(buf[len(buf):cap(buf)])
		if n > 0 {
			buf = buf[:len(buf)+n]
			if len(buf) > MaxKeyFileBytes {
				clear(buf[:cap(buf)])
				return nil, fmt.Errorf("%w: %w (> %d bytes)", ErrInvalidKey, ErrKeyFileTooLarge, MaxKeyFileBytes)
			}
		}
		if readErr != nil {
			if errors.Is(readErr, io.EOF) {
				break
			}
			clear(buf[:cap(buf)])
			return nil, readErr
		}
	}
	return buf, nil
}

func unmarshalPublicKeyV1(raw []byte) (*PublicKeyV1, error) {
	var doc publicKeyV1File
	if err := decodeStrictJSON(raw, &doc, publicKeyV1AllowedFields); err != nil {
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

type discardJSONValue struct{}

func (*discardJSONValue) UnmarshalJSON([]byte) error { return nil }

// decodeStrictJSON parses a single top-level JSON object directly from raw via
// json.Unmarshal (avoiding json.NewDecoder's unzeroed internal read buffer),
// rejecting trailing data, non-object JSON values, and unknown fields.
func decodeStrictJSON(raw []byte, dst any, allowedFields map[string]struct{}) error {
	var fields map[string]discardJSONValue
	if err := json.Unmarshal(raw, &fields); err != nil {
		return err
	}
	if fields == nil {
		return errors.New("expected JSON object")
	}
	for k := range fields {
		if _, ok := allowedFields[k]; !ok {
			return fmt.Errorf("unknown field %q", k)
		}
	}
	return json.Unmarshal(raw, dst)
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
