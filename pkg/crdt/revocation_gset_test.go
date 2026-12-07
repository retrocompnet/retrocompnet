package crdt_test

import (
	"bytes"
	"crypto/elliptic"
	"encoding/asn1"
	"errors"
	"math/big"
	"testing"
	"time"

	rcnpb "retrocomp.network/librcn-api"
	"retrocomp.network/pkg/crdt"
	"retrocomp.network/pkg/keytable"
)

func TestRevocationGSetRejectsMalleatedECDSASignature(t *testing.T) {
	t.Parallel()

	signer, err := keytable.GenerateSignerV1("coord-revoke-malleate-v1")
	if err != nil {
		t.Fatalf("GenerateSignerV1() error: %v", err)
	}
	verifier, err := keytable.NewVerifier(rcnpb.CryptoSuiteVersion_CRYPTO_SUITE_VERSION_V1, signer.PublicKeyV1())
	if err != nil {
		t.Fatalf("NewVerifier() error: %v", err)
	}

	var pub [32]byte
	for i := range pub {
		pub[i] = 77 + byte(i*7)
	}
	ts := time.Unix(1_700_000_500, 0).UTC()

	origCert, err := crdt.SignRevocationCert(signer, pub, 10, ts)
	if err != nil {
		t.Fatalf("SignRevocationCert() error: %v", err)
	}

	g := crdt.NewRevocationGSet()
	added, err := g.AddVerified(verifier, origCert)
	if err != nil || !added {
		t.Fatalf("AddVerified(orig) = (%v, %v), want (true, nil)", added, err)
	}

	// Malleate ECDSA signature (r, s) -> (r, n - s) to produce a high-S variant.
	type asn1Sig struct {
		R, S *big.Int
	}
	var parsed asn1Sig
	if rest, err := asn1.Unmarshal(origCert.ECDSASig, &parsed); err != nil || len(rest) != 0 {
		t.Fatalf("asn1.Unmarshal(origCert.ECDSASig) failed: err=%v rest=%d", err, len(rest))
	}
	p384N := elliptic.P384().Params().N
	malleatedSig, err := asn1.Marshal(asn1Sig{
		R: parsed.R,
		S: new(big.Int).Sub(p384N, parsed.S),
	})
	if err != nil {
		t.Fatalf("asn1.Marshal(high-S) error: %v", err)
	}
	if bytes.Equal(malleatedSig, origCert.ECDSASig) {
		t.Fatal("malleated high-S signature unexpectedly equals original low-S signature")
	}

	malleatedCert := &crdt.RevocationCertificate{
		WGPublicKey:   origCert.WGPublicKey,
		RevokedEpoch:  origCert.RevokedEpoch,
		RevokedAtUnix: origCert.RevokedAtUnix,
		KeyID:         origCert.KeyID,
		ECDSASig:      malleatedSig,
		MLDSASig:      bytes.Clone(origCert.MLDSASig),
	}

	if err := crdt.VerifyRevocationCert(verifier, malleatedCert); !errors.Is(err, keytable.ErrInvalidSignature) {
		t.Errorf("VerifyRevocationCert(malleated high-S) error = %v, want %v", err, keytable.ErrInvalidSignature)
	}

	added, err = g.AddVerified(verifier, malleatedCert)
	if !errors.Is(err, keytable.ErrInvalidSignature) || added {
		t.Errorf("AddVerified(malleated high-S) = (%v, %v), want (false, %v)", added, err, keytable.ErrInvalidSignature)
	}

	// Verify the stored certificate in the G-Set was NOT overwritten.
	certs := g.Certificates()
	if len(certs) != 1 {
		t.Fatalf("len(Certificates()) = %d, want 1", len(certs))
	}
	if !bytes.Equal(certs[0].ECDSASig, origCert.ECDSASig) {
		t.Fatal("stored RevocationCertificate ECDSASig was overwritten by malleated signature")
	}

	// Non-canonical DER encoding (long-form SEQUENCE length) must also be rejected.
	nonCanonSig := make([]byte, 0, len(origCert.ECDSASig)+1)
	nonCanonSig = append(nonCanonSig, origCert.ECDSASig[0], 0x81, origCert.ECDSASig[1])
	nonCanonSig = append(nonCanonSig, origCert.ECDSASig[2:]...)
	nonCanonCert := &crdt.RevocationCertificate{
		WGPublicKey:   origCert.WGPublicKey,
		RevokedEpoch:  origCert.RevokedEpoch,
		RevokedAtUnix: origCert.RevokedAtUnix,
		KeyID:         origCert.KeyID,
		ECDSASig:      nonCanonSig,
		MLDSASig:      bytes.Clone(origCert.MLDSASig),
	}
	if added, err := g.AddVerified(verifier, nonCanonCert); !errors.Is(err, keytable.ErrInvalidSignature) || added {
		t.Errorf("AddVerified(non-canonical DER) = (%v, %v), want (false, %v)", added, err, keytable.ErrInvalidSignature)
	}
}
