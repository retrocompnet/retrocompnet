package keytable_test

import (
	"crypto/ecdsa"
	"crypto/elliptic"
	"crypto/mldsa"
	"crypto/rand"
	"crypto/x509"
	"encoding/json"
	"encoding/pem"
	"errors"
	"os"
	"path/filepath"
	"testing"
	"time"

	rcnpb "retrocomp.network/librcn-api"
	"retrocomp.network/pkg/keytable"
)

func TestSaveAndLoadSignerAndPublicKeyRoundTrip(t *testing.T) {
	t.Parallel()

	dir := t.TempDir()
	keyPath := filepath.Join(dir, "coord-v1.key.json")
	pubPath := filepath.Join(dir, "coord-v1.pub.json")

	origSigner, err := keytable.GenerateSignerV1("coord-persistent-v1")
	if err != nil {
		t.Fatalf("GenerateSignerV1() error: %v", err)
	}

	now := time.Unix(1_700_000_000, 0).UTC()
	kt1 := makeValidKeyTable(1, now.Unix(), now.Add(time.Hour).Unix())
	signedBeforeSave, err := origSigner.SignKeyTable(kt1)
	if err != nil {
		t.Fatalf("SignKeyTable(before save) error: %v", err)
	}

	if err := keytable.SaveSignerV1(keyPath, origSigner); err != nil {
		t.Fatalf("SaveSignerV1() error: %v", err)
	}
	if err := keytable.SavePublicKeyV1(pubPath, origSigner.PublicKeyV1()); err != nil {
		t.Fatalf("SavePublicKeyV1() error: %v", err)
	}

	// Verify strict file permissions: 0600 for private key, 0644 for public key.
	keyInfo, err := os.Stat(keyPath)
	if err != nil {
		t.Fatalf("os.Stat(%q) error: %v", keyPath, err)
	}
	if got := keyInfo.Mode().Perm(); got != 0o600 {
		t.Errorf("private key file permissions = %04o, want 0600", got)
	}
	pubInfo, err := os.Stat(pubPath)
	if err != nil {
		t.Fatalf("os.Stat(%q) error: %v", pubPath, err)
	}
	if got := pubInfo.Mode().Perm(); got != 0o644 {
		t.Errorf("public key file permissions = %04o, want 0644", got)
	}

	loadedSigner, err := keytable.LoadSignerV1(keyPath)
	if err != nil {
		t.Fatalf("LoadSignerV1() error: %v", err)
	}
	if got, want := loadedSigner.KeyID(), origSigner.KeyID(); got != want {
		t.Errorf("loadedSigner.KeyID() = %q, want %q", got, want)
	}

	loadedPub, err := keytable.LoadPublicKeyV1(pubPath)
	if err != nil {
		t.Fatalf("LoadPublicKeyV1() error: %v", err)
	}
	if got, want := loadedPub.KeyID, origSigner.KeyID(); got != want {
		t.Errorf("loadedPub.KeyID = %q, want %q", got, want)
	}

	// Signature created before save must verify with loaded public key.
	loadedVerifier, err := keytable.NewVerifier(rcnpb.CryptoSuiteVersion_CRYPTO_SUITE_VERSION_V1, loadedPub)
	if err != nil {
		t.Fatalf("NewVerifier(loadedPub) error: %v", err)
	}
	if _, err := loadedVerifier.VerifySignedKeyTable(signedBeforeSave, now, 0); err != nil {
		t.Fatalf("VerifySignedKeyTable(signed before save with loaded pub) error: %v", err)
	}

	// Signature created after load must verify with original public key.
	kt2 := makeValidKeyTable(2, now.Unix(), now.Add(time.Hour).Unix())
	signedAfterLoad, err := loadedSigner.SignKeyTable(kt2)
	if err != nil {
		t.Fatalf("loadedSigner.SignKeyTable() error: %v", err)
	}
	origVerifier, err := keytable.NewVerifier(rcnpb.CryptoSuiteVersion_CRYPTO_SUITE_VERSION_V1, origSigner.PublicKeyV1())
	if err != nil {
		t.Fatalf("NewVerifier(origPub) error: %v", err)
	}
	if _, err := origVerifier.VerifySignedKeyTable(signedAfterLoad, now, 1); err != nil {
		t.Fatalf("VerifySignedKeyTable(signed after load with orig pub) error: %v", err)
	}
}

func TestSaveKeyFileValidationErrors(t *testing.T) {
	t.Parallel()

	dir := t.TempDir()
	signer, err := keytable.GenerateSignerV1("k-val")
	if err != nil {
		t.Fatalf("GenerateSignerV1() error: %v", err)
	}

	if err := keytable.SaveSignerV1("", signer); !errors.Is(err, keytable.ErrInvalidKey) {
		t.Errorf("SaveSignerV1(empty path) error = %v, want %v", err, keytable.ErrInvalidKey)
	}
	if err := keytable.SaveSignerV1(filepath.Join(dir, "nil.key"), nil); !errors.Is(err, keytable.ErrInvalidKey) {
		t.Errorf("SaveSignerV1(nil signer) error = %v, want %v", err, keytable.ErrInvalidKey)
	}
	if err := keytable.SavePublicKeyV1("", signer.PublicKeyV1()); !errors.Is(err, keytable.ErrInvalidKey) {
		t.Errorf("SavePublicKeyV1(empty path) error = %v, want %v", err, keytable.ErrInvalidKey)
	}
	if err := keytable.SavePublicKeyV1(filepath.Join(dir, "nil.pub"), nil); !errors.Is(err, keytable.ErrInvalidKey) {
		t.Errorf("SavePublicKeyV1(nil pk) error = %v, want %v", err, keytable.ErrInvalidKey)
	}
}

func TestLoadSignerV1Rejections(t *testing.T) {
	t.Parallel()

	dir := t.TempDir()
	validSigner, err := keytable.GenerateSignerV1("coord-valid")
	if err != nil {
		t.Fatalf("GenerateSignerV1() error: %v", err)
	}
	validPath := filepath.Join(dir, "valid.key.json")
	if err := keytable.SaveSignerV1(validPath, validSigner); err != nil {
		t.Fatalf("SaveSignerV1() error: %v", err)
	}
	validRaw, err := os.ReadFile(validPath)
	if err != nil {
		t.Fatalf("os.ReadFile() error: %v", err)
	}

	p256Key, err := ecdsa.GenerateKey(elliptic.P256(), rand.Reader)
	if err != nil {
		t.Fatalf("generate P-256 key: %v", err)
	}
	p256DER, err := x509.MarshalPKCS8PrivateKey(p256Key)
	if err != nil {
		t.Fatalf("marshal P-256 key: %v", err)
	}
	p256PEM := string(pem.EncodeToMemory(&pem.Block{Type: "PRIVATE KEY", Bytes: p256DER}))

	mutateJSON := func(t *testing.T, fn func(m map[string]any)) []byte {
		t.Helper()
		var m map[string]any
		if err := json.Unmarshal(validRaw, &m); err != nil {
			t.Fatalf("json.Unmarshal(validRaw) error: %v", err)
		}
		fn(m)
		out, err := json.Marshal(m)
		if err != nil {
			t.Fatalf("json.Marshal() error: %v", err)
		}
		return out
	}

	tests := []struct {
		name    string
		content []byte
		wantErr error
	}{
		{
			name:    "corrupt_json",
			content: []byte("{not valid json"),
			wantErr: keytable.ErrInvalidKey,
		},
		{
			name:    "trailing_garbage",
			content: append(append([]byte(nil), validRaw...), []byte(`{"extra":1}`)...),
			wantErr: keytable.ErrInvalidKey,
		},
		{
			name: "unknown_field",
			content: mutateJSON(t, func(m map[string]any) {
				m["unexpected"] = true
			}),
			wantErr: keytable.ErrInvalidKey,
		},
		{
			name: "wrong_suite_version",
			content: mutateJSON(t, func(m map[string]any) {
				m["suite_version"] = "CRYPTO_SUITE_VERSION_UNSPECIFIED"
			}),
			wantErr: keytable.ErrInvalidSuiteVersion,
		},
		{
			name: "empty_key_id",
			content: mutateJSON(t, func(m map[string]any) {
				m["key_id"] = ""
			}),
			wantErr: keytable.ErrEmptyKeyID,
		},
		{
			name: "wrong_curve_p256",
			content: mutateJSON(t, func(m map[string]any) {
				m["ecdsa_private_pem"] = p256PEM
			}),
			wantErr: keytable.ErrInvalidKey,
		},
		{
			name: "invalid_pem",
			content: mutateJSON(t, func(m map[string]any) {
				m["ecdsa_private_pem"] = "not a pem block"
			}),
			wantErr: keytable.ErrInvalidKey,
		},
		{
			name: "trailing_pem_data",
			content: mutateJSON(t, func(m map[string]any) {
				m["ecdsa_private_pem"] = m["ecdsa_private_pem"].(string) + "extra"
			}),
			wantErr: keytable.ErrInvalidKey,
		},
		{
			name: "short_mldsa_seed",
			content: mutateJSON(t, func(m map[string]any) {
				m["mldsa65_seed"] = []byte{1, 2, 3, 4}
			}),
			wantErr: keytable.ErrInvalidKey,
		},
		{
			name: "long_mldsa_seed",
			content: mutateJSON(t, func(m map[string]any) {
				m["mldsa65_seed"] = make([]byte, 33)
			}),
			wantErr: keytable.ErrInvalidKey,
		},
	}

	for _, tt := range tests {
		t.Run(tt.name, func(t *testing.T) {
			t.Parallel()
			p := filepath.Join(t.TempDir(), "bad.key.json")
			if err := os.WriteFile(p, tt.content, 0o600); err != nil {
				t.Fatalf("os.WriteFile() error: %v", err)
			}
			_, err := keytable.LoadSignerV1(p)
			if !errors.Is(err, tt.wantErr) {
				t.Errorf("LoadSignerV1(%s) error = %v, want %v", tt.name, err, tt.wantErr)
			}
		})
	}

	if _, err := keytable.LoadSignerV1(filepath.Join(dir, "missing.key.json")); err == nil {
		t.Error("LoadSignerV1(missing file) = nil, want error")
	}
}

func TestLoadPublicKeyV1Rejections(t *testing.T) {
	t.Parallel()

	dir := t.TempDir()
	validSigner, err := keytable.GenerateSignerV1("coord-pub-valid")
	if err != nil {
		t.Fatalf("GenerateSignerV1() error: %v", err)
	}
	validPath := filepath.Join(dir, "valid.pub.json")
	if err := keytable.SavePublicKeyV1(validPath, validSigner.PublicKeyV1()); err != nil {
		t.Fatalf("SavePublicKeyV1() error: %v", err)
	}
	validRaw, err := os.ReadFile(validPath)
	if err != nil {
		t.Fatalf("os.ReadFile() error: %v", err)
	}

	p256Key, err := ecdsa.GenerateKey(elliptic.P256(), rand.Reader)
	if err != nil {
		t.Fatalf("generate P-256 key: %v", err)
	}
	p256PubDER, err := x509.MarshalPKIXPublicKey(&p256Key.PublicKey)
	if err != nil {
		t.Fatalf("marshal P-256 pub: %v", err)
	}
	p256PubPEM := string(pem.EncodeToMemory(&pem.Block{Type: "PUBLIC KEY", Bytes: p256PubDER}))

	mldsa44Key, err := mldsa.GenerateKey(mldsa.MLDSA44())
	if err != nil {
		t.Fatalf("generate ML-DSA-44 key: %v", err)
	}

	mutateJSON := func(t *testing.T, fn func(m map[string]any)) []byte {
		t.Helper()
		var m map[string]any
		if err := json.Unmarshal(validRaw, &m); err != nil {
			t.Fatalf("json.Unmarshal(validRaw) error: %v", err)
		}
		fn(m)
		out, err := json.Marshal(m)
		if err != nil {
			t.Fatalf("json.Marshal() error: %v", err)
		}
		return out
	}

	tests := []struct {
		name    string
		content []byte
		wantErr error
	}{
		{
			name:    "corrupt_json",
			content: []byte("not-json"),
			wantErr: keytable.ErrInvalidKey,
		},
		{
			name: "wrong_suite_version",
			content: mutateJSON(t, func(m map[string]any) {
				m["suite_version"] = "V2"
			}),
			wantErr: keytable.ErrInvalidSuiteVersion,
		},
		{
			name: "empty_key_id",
			content: mutateJSON(t, func(m map[string]any) {
				m["key_id"] = ""
			}),
			wantErr: keytable.ErrEmptyKeyID,
		},
		{
			name: "wrong_curve_p256",
			content: mutateJSON(t, func(m map[string]any) {
				m["ecdsa_public_pem"] = p256PubPEM
			}),
			wantErr: keytable.ErrInvalidKey,
		},
		{
			name: "wrong_mldsa_params",
			content: mutateJSON(t, func(m map[string]any) {
				m["mldsa65_public"] = mldsa44Key.PublicKey().Bytes()
			}),
			wantErr: keytable.ErrInvalidKey,
		},
		{
			name: "truncated_mldsa_pub",
			content: mutateJSON(t, func(m map[string]any) {
				m["mldsa65_public"] = []byte{1, 2, 3}
			}),
			wantErr: keytable.ErrInvalidKey,
		},
		{
			name: "invalid_pem",
			content: mutateJSON(t, func(m map[string]any) {
				m["ecdsa_public_pem"] = "not-a-pem"
			}),
			wantErr: keytable.ErrInvalidKey,
		},
		{
			name:    "trailing_garbage",
			content: append(append([]byte(nil), validRaw...), []byte(`{"extra":true}`)...),
			wantErr: keytable.ErrInvalidKey,
		},
	}

	for _, tt := range tests {
		t.Run(tt.name, func(t *testing.T) {
			t.Parallel()
			p := filepath.Join(t.TempDir(), "bad.pub.json")
			if err := os.WriteFile(p, tt.content, 0o644); err != nil {
				t.Fatalf("os.WriteFile() error: %v", err)
			}
			_, err := keytable.LoadPublicKeyV1(p)
			if !errors.Is(err, tt.wantErr) {
				t.Errorf("LoadPublicKeyV1(%s) error = %v, want %v", tt.name, err, tt.wantErr)
			}
		})
	}

	if _, err := keytable.LoadPublicKeyV1(filepath.Join(dir, "missing.pub.json")); err == nil {
		t.Error("LoadPublicKeyV1(missing file) = nil, want error")
	}
}
