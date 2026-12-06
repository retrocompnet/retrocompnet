//go:build seedgen

package main

import (
	"crypto/ecdsa"
	"crypto/elliptic"
	"crypto/sha256"
	"crypto/x509"
	"encoding/base64"
	"encoding/binary"
	"encoding/json"
	"encoding/pem"
	"fmt"
	"math"
	"os"
	"path/filepath"
	"strings"
	"time"

	"google.golang.org/protobuf/proto"

	rcnpb "retrocomp.network/librcn-api"
	"retrocomp.network/pkg/keytable"
)

func makeWGKey(seed byte) []byte {
	k := make([]byte, keytable.WGKeySize)
	for i := range k {
		k[i] = seed + byte(i)*3 + 1
	}
	return k
}

func makeValidMultiPeerKeyTable(epoch uint64, issued, expires int64) *rcnpb.KeyTable {
	return &rcnpb.KeyTable{
		Epoch:         epoch,
		IssuedAtUnix:  issued,
		ExpiresAtUnix: expires,
		SuiteVersion:  rcnpb.CryptoSuiteVersion_CRYPTO_SUITE_VERSION_V1,
		Peers: []*rcnpb.PeerRecord{
			{
				NodeId:      1,
				WgPublicKey: makeWGKey(1),
				MgmtIp:      &rcnpb.Ipv4Address{Address: keytable.IPv4(10, 253, 0, 1)},
				ClientIps: []*rcnpb.Ipv4Address{
					{Address: keytable.IPv4(10, 128, 0, 1)},
					{Address: keytable.IPv4(10, 191, 255, 254)},
				},
				UnderlayEndpoints: []*rcnpb.UnderlayEndpoint{
					{Host: "203.0.113.1", Port: 51820},
				},
				RelayRegion: "us-east",
			},
			{
				NodeId:      2,
				WgPublicKey: makeWGKey(2),
				MgmtIp:      &rcnpb.Ipv4Address{Address: keytable.IPv4(10, 253, 255, 254)},
				ClientIps: []*rcnpb.Ipv4Address{
					{Address: keytable.IPv4(10, 129, 10, 5)},
				},
				UnderlayEndpoints: []*rcnpb.UnderlayEndpoint{
					{Host: "198.51.100.42", Port: 51821},
				},
				RelayRegion: "eu-west",
			},
			{
				NodeId:      3,
				WgPublicKey: makeWGKey(3),
				MgmtIp:      &rcnpb.Ipv4Address{Address: keytable.IPv4(10, 253, 42, 7)},
				RelayRegion: "ap-northeast",
			},
		},
	}
}

func mustMarshal(m proto.Message) []byte {
	b, err := proto.MarshalOptions{Deterministic: true}.Marshal(m)
	if err != nil {
		panic(fmt.Sprintf("marshal seed: %v", err))
	}
	return b
}

func mustWriteSeed(dir, name string, data []byte) {
	if err := os.MkdirAll(dir, 0o755); err != nil {
		panic(fmt.Sprintf("mkdir %s: %v", dir, err))
	}
	p := filepath.Join(dir, name)
	if err := os.WriteFile(p, data, 0o644); err != nil {
		panic(fmt.Sprintf("write %s: %v", p, err))
	}
}

func generateValidateSeeds(dir string) {
	now := fuzzFixedNowUnix

	// Valid tables.
	mustWriteSeed(dir, "01_valid_empty.pb", mustMarshal(&rcnpb.KeyTable{
		Epoch:         1,
		IssuedAtUnix:  now,
		ExpiresAtUnix: now,
		SuiteVersion:  rcnpb.CryptoSuiteVersion_CRYPTO_SUITE_VERSION_V1,
	}))

	mustWriteSeed(dir, "02_valid_single_boundary.pb", mustMarshal(&rcnpb.KeyTable{
		Epoch:         2,
		IssuedAtUnix:  now - 60,
		ExpiresAtUnix: now + 3600,
		SuiteVersion:  rcnpb.CryptoSuiteVersion_CRYPTO_SUITE_VERSION_V1,
		Peers: []*rcnpb.PeerRecord{
			{
				NodeId:      math.MaxUint64,
				WgPublicKey: makeWGKey(10),
				MgmtIp:      &rcnpb.Ipv4Address{Address: keytable.IPv4(10, 253, 0, 0)},
				ClientIps: []*rcnpb.Ipv4Address{
					{Address: keytable.IPv4(10, 128, 0, 0)},
					{Address: keytable.IPv4(10, 191, 255, 255)},
				},
			},
		},
	}))

	mustWriteSeed(dir, "03_valid_multi_peer.pb", mustMarshal(makeValidMultiPeerKeyTable(11, now-60, now+3600)))

	// Edge-case invalid tables exercising every ValidateKeyTable rejection branch.
	mustWriteSeed(dir, "04_invalid_lease.pb", mustMarshal(&rcnpb.KeyTable{
		Epoch:         3,
		IssuedAtUnix:  now + 10,
		ExpiresAtUnix: now,
		SuiteVersion:  rcnpb.CryptoSuiteVersion_CRYPTO_SUITE_VERSION_V1,
	}))

	ktZeroNode := makeValidMultiPeerKeyTable(4, now, now+60)
	ktZeroNode.Peers[0].NodeId = 0
	mustWriteSeed(dir, "05_invalid_zero_node.pb", mustMarshal(ktZeroNode))

	ktBadKey := makeValidMultiPeerKeyTable(5, now, now+60)
	ktBadKey.Peers[0].WgPublicKey = []byte{1, 2, 3, 4}
	mustWriteSeed(dir, "06_invalid_wg_key_len.pb", mustMarshal(ktBadKey))

	ktBadMgmt := makeValidMultiPeerKeyTable(6, now, now+60)
	ktBadMgmt.Peers[0].MgmtIp = &rcnpb.Ipv4Address{Address: keytable.RPCServerIP}
	mustWriteSeed(dir, "07_invalid_mgmt_ip.pb", mustMarshal(ktBadMgmt))

	ktBadClient := makeValidMultiPeerKeyTable(7, now, now+60)
	ktBadClient.Peers[0].ClientIps[0] = &rcnpb.Ipv4Address{Address: keytable.IPv4(10, 253, 1, 1)}
	mustWriteSeed(dir, "08_invalid_client_ip.pb", mustMarshal(ktBadClient))

	ktDupClient := makeValidMultiPeerKeyTable(8, now, now+60)
	ktDupClient.Peers[0].ClientIps = append(ktDupClient.Peers[0].ClientIps, &rcnpb.Ipv4Address{Address: keytable.IPv4(10, 128, 0, 1)})
	mustWriteSeed(dir, "09_invalid_dup_client_ip.pb", mustMarshal(ktDupClient))

	ktDupNode := makeValidMultiPeerKeyTable(9, now, now+60)
	ktDupNode.Peers[1].NodeId = ktDupNode.Peers[0].NodeId
	mustWriteSeed(dir, "10_invalid_dup_node.pb", mustMarshal(ktDupNode))

	ktDupKey := makeValidMultiPeerKeyTable(10, now, now+60)
	ktDupKey.Peers[1].WgPublicKey = append([]byte(nil), ktDupKey.Peers[0].WgPublicKey...)
	mustWriteSeed(dir, "11_invalid_dup_wg_key.pb", mustMarshal(ktDupKey))

	ktOverlapIP := makeValidMultiPeerKeyTable(11, now, now+60)
	ktOverlapIP.Peers[1].ClientIps = append(ktOverlapIP.Peers[1].ClientIps, &rcnpb.Ipv4Address{Address: keytable.IPv4(10, 128, 0, 1)})
	mustWriteSeed(dir, "12_invalid_overlap_ip.pb", mustMarshal(ktOverlapIP))

	// Raw boundary input targeting PeriodHealthy max uint64 & StepTTL negative bucket.
	var edge [32]byte
	binary.BigEndian.PutUint32(edge[0:4], keytable.DNSServerIP)
	binary.LittleEndian.PutUint64(edge[4:12], 1)
	binary.LittleEndian.PutUint64(edge[12:20], 1<<63)
	binary.LittleEndian.PutUint64(edge[20:28], math.MaxUint64)
	binary.LittleEndian.PutUint32(edge[28:32], 0xffffffff) // -1
	mustWriteSeed(dir, "13_edge_ttl_max_u64.bin", edge[:])
}

func generateVerifySeeds(dir string, signer *keytable.SignerV1) {
	now := fuzzFixedNowUnix

	sign := func(kt *rcnpb.KeyTable) *rcnpb.SignedKeyTable {
		skt, err := signer.SignKeyTable(kt)
		if err != nil {
			panic(fmt.Sprintf("SignKeyTable failed for seed: %v", err))
		}
		return skt
	}

	// 1. Valid signed multi-peer KeyTable (passes full VerifySignedKeyTable!).
	validSKT := sign(makeValidMultiPeerKeyTable(fuzzLastSeenEpoch+1, now-60, now+3600))
	mustWriteSeed(dir, "01_valid_signed_multi.pb", mustMarshal(validSKT))

	// 2. Valid signed empty KeyTable right at lease boundary (now == expires).
	emptySKT := sign(&rcnpb.KeyTable{
		Epoch:         fuzzLastSeenEpoch + 2,
		IssuedAtUnix:  now - 10,
		ExpiresAtUnix: now,
		SuiteVersion:  rcnpb.CryptoSuiteVersion_CRYPTO_SUITE_VERSION_V1,
	})
	mustWriteSeed(dir, "02_valid_signed_empty_boundary.pb", mustMarshal(emptySKT))

	// 3. Valid signatures, epoch rollback (epoch == fuzzLastSeenEpoch).
	rollbackSKT := sign(makeValidMultiPeerKeyTable(fuzzLastSeenEpoch, now-60, now+3600))
	mustWriteSeed(dir, "03_invalid_epoch_rollback.pb", mustMarshal(rollbackSKT))

	// 4. Valid signatures, expired lease (expires == now - 1).
	expiredSKT := sign(makeValidMultiPeerKeyTable(fuzzLastSeenEpoch+3, now-3600, now-1))
	mustWriteSeed(dir, "04_invalid_lease_expired.pb", mustMarshal(expiredSKT))

	// 5. Corrupted ECDSA signature.
	badECDSA := proto.Clone(validSKT).(*rcnpb.SignedKeyTable)
	badECDSA.Signatures[0].Signature[len(badECDSA.Signatures[0].Signature)-1] ^= 0x01
	mustWriteSeed(dir, "05_invalid_bad_ecdsa.pb", mustMarshal(badECDSA))

	// 6. Corrupted ML-DSA-65 signature.
	badMLDSA := proto.Clone(validSKT).(*rcnpb.SignedKeyTable)
	badMLDSA.Signatures[1].Signature[len(badMLDSA.Signatures[1].Signature)-1] ^= 0x01
	mustWriteSeed(dir, "06_invalid_bad_mldsa.pb", mustMarshal(badMLDSA))

	// 7. Missing ML-DSA-65 signature (1 signature only).
	missingSig := proto.Clone(validSKT).(*rcnpb.SignedKeyTable)
	missingSig.Signatures = missingSig.Signatures[:1]
	mustWriteSeed(dir, "07_invalid_missing_sig.pb", mustMarshal(missingSig))

	// 8. Unknown signing key_id.
	unknownKey := proto.Clone(validSKT).(*rcnpb.SignedKeyTable)
	unknownKey.Signatures[0].KeyId = "unknown-authority-v1"
	unknownKey.Signatures[1].KeyId = "unknown-authority-v1"
	mustWriteSeed(dir, "08_invalid_unknown_key_id.pb", mustMarshal(unknownKey))

	// 9. Suite downgrade (UNSPECIFIED).
	downgrade := proto.Clone(validSKT).(*rcnpb.SignedKeyTable)
	downgrade.SuiteVersion = rcnpb.CryptoSuiteVersion_CRYPTO_SUITE_VERSION_UNSPECIFIED
	mustWriteSeed(dir, "09_invalid_suite_downgrade.pb", mustMarshal(downgrade))

	// 10. Unknown future suite version.
	unknownSuite := proto.Clone(validSKT).(*rcnpb.SignedKeyTable)
	unknownSuite.SuiteVersion = rcnpb.CryptoSuiteVersion(99)
	mustWriteSeed(dir, "10_invalid_suite_unknown.pb", mustMarshal(unknownSuite))

	// 11. Tampered canonical payload after signing.
	tampered := proto.Clone(validSKT).(*rcnpb.SignedKeyTable)
	if len(tampered.CanonicalPayload) > 0 {
		tampered.CanonicalPayload[0] ^= 0xff
	}
	mustWriteSeed(dir, "11_invalid_tampered_payload.pb", mustMarshal(tampered))
}

func generateKeyFileSeeds(dir string, signer *keytable.SignerV1) {
	tmpDir, err := os.MkdirTemp("", "rcn-afl-seedgen-*")
	if err != nil {
		panic(fmt.Sprintf("create temp dir for keyfile seeds: %v", err))
	}
	defer os.RemoveAll(tmpDir)

	signerPath := filepath.Join(tmpDir, "signer.json")
	if err := keytable.SaveSignerV1(signerPath, signer); err != nil {
		panic(fmt.Sprintf("SaveSignerV1 for seed: %v", err))
	}
	validSignerRaw, err := os.ReadFile(signerPath)
	if err != nil {
		panic(fmt.Sprintf("read valid signer seed: %v", err))
	}

	pubPath := filepath.Join(tmpDir, "public.json")
	if err := keytable.SavePublicKeyV1(pubPath, signer.PublicKeyV1()); err != nil {
		panic(fmt.Sprintf("SavePublicKeyV1 for seed: %v", err))
	}
	validPubRaw, err := os.ReadFile(pubPath)
	if err != nil {
		panic(fmt.Sprintf("read valid public key seed: %v", err))
	}

	// 1-2. Valid signer and public key bundles.
	mustWriteSeed(dir, "01_valid_signer.json", validSignerRaw)
	mustWriteSeed(dir, "02_valid_public.json", validPubRaw)

	var signerDoc map[string]any
	if err := json.Unmarshal(validSignerRaw, &signerDoc); err != nil {
		panic(fmt.Sprintf("unmarshal valid signer seed: %v", err))
	}
	var pubDoc map[string]any
	if err := json.Unmarshal(validPubRaw, &pubDoc); err != nil {
		panic(fmt.Sprintf("unmarshal valid public seed: %v", err))
	}

	cloneMap := func(src map[string]any) map[string]any {
		dst := make(map[string]any, len(src))
		for k, v := range src {
			dst[k] = v
		}
		return dst
	}
	mustJSON := func(v any) []byte {
		b, err := json.MarshalIndent(v, "", "  ")
		if err != nil {
			panic(fmt.Sprintf("marshal JSON seed: %v", err))
		}
		return append(b, '\n')
	}

	// 3. Corrupt PEM in signer file.
	corruptPEMSigner := cloneMap(signerDoc)
	corruptPEMSigner["ecdsa_private_pem"] = "-----BEGIN PRIVATE KEY-----\nnot-valid-base64!!!\n-----END PRIVATE KEY-----\n"
	mustWriteSeed(dir, "03_invalid_corrupt_pem_signer.json", mustJSON(corruptPEMSigner))

	// 4. Corrupt PEM (wrong type + trailing data) in public key file.
	corruptPEMPub := cloneMap(pubDoc)
	corruptPEMPub["ecdsa_public_pem"] = strings.Replace(pubDoc["ecdsa_public_pem"].(string), "PUBLIC KEY", "EC PUBLIC KEY", 2) + "trailing"
	mustWriteSeed(dir, "04_invalid_corrupt_pem_public.json", mustJSON(corruptPEMPub))

	// 5. Truncated ML-DSA-65 seed (16 bytes instead of 32).
	truncSeed := cloneMap(signerDoc)
	truncSeed["mldsa65_seed"] = base64.StdEncoding.EncodeToString(make([]byte, 16))
	mustWriteSeed(dir, "05_invalid_truncated_seed.json", mustJSON(truncSeed))

	// 6. Truncated ML-DSA-65 public key.
	truncPub := cloneMap(pubDoc)
	truncPub["mldsa65_public"] = base64.StdEncoding.EncodeToString(make([]byte, 64))
	mustWriteSeed(dir, "06_invalid_truncated_mldsa_pub.json", mustJSON(truncPub))

	// 7. Wrong suite version in signer file.
	wrongSuiteSigner := cloneMap(signerDoc)
	wrongSuiteSigner["suite_version"] = "CRYPTO_SUITE_VERSION_UNSPECIFIED"
	mustWriteSeed(dir, "07_invalid_wrong_suite_signer.json", mustJSON(wrongSuiteSigner))

	// 8. Wrong suite version in public key file.
	wrongSuitePub := cloneMap(pubDoc)
	wrongSuitePub["suite_version"] = "CRYPTO_SUITE_VERSION_V2"
	mustWriteSeed(dir, "08_invalid_wrong_suite_public.json", mustJSON(wrongSuitePub))

	// 9. Empty key_id.
	emptyKeyID := cloneMap(signerDoc)
	emptyKeyID["key_id"] = ""
	mustWriteSeed(dir, "09_invalid_empty_key_id.json", mustJSON(emptyKeyID))

	// 10. Unknown JSON field (must be rejected by DisallowUnknownFields).
	unknownField := cloneMap(pubDoc)
	unknownField["unexpected_extra_field"] = true
	mustWriteSeed(dir, "10_invalid_unknown_field.json", mustJSON(unknownField))

	// 11. Trailing JSON value after valid public key object.
	mustWriteSeed(dir, "11_invalid_trailing_json.json", append(append([]byte(nil), validPubRaw...), []byte("{}\n")...))

	// 12. Valid PKCS#8 ECDSA key on wrong curve (NIST P-256 instead of P-384).
	p256Seed := sha256.Sum256([]byte("rcn-afl-fuzz-wrong-curve-p256-seed-v1"))
	p256Key, err := ecdsa.ParseRawPrivateKey(elliptic.P256(), p256Seed[:])
	if err != nil {
		panic(fmt.Sprintf("parse deterministic P-256 seed key: %v", err))
	}
	p256DER, err := x509.MarshalPKCS8PrivateKey(p256Key)
	if err != nil {
		panic(fmt.Sprintf("marshal P-256 PKCS#8 key: %v", err))
	}
	p256PEM := pem.EncodeToMemory(&pem.Block{Type: "PRIVATE KEY", Bytes: p256DER})
	wrongCurve := cloneMap(signerDoc)
	wrongCurve["ecdsa_private_pem"] = string(p256PEM)
	mustWriteSeed(dir, "12_invalid_wrong_curve_p256.json", mustJSON(wrongCurve))

	// 13. Empty JSON object.
	mustWriteSeed(dir, "13_invalid_empty_json.json", []byte("{}\n"))

	// 14. Binary/malformed garbage.
	mustWriteSeed(dir, "14_invalid_garbage.bin", []byte{0x00, 0xff, 0xfe, '{', '"', 'k', 0x01, 0x7f, '\n'})
}

func main() {
	baseDir := "corpus"
	if len(os.Args) > 1 && os.Args[1] != "" {
		baseDir = os.Args[1]
	}

	signer, verifier := newFuzzAuthority()

	validateDir := filepath.Join(baseDir, "validate")
	verifyDir := filepath.Join(baseDir, "verify")
	keyfileDir := filepath.Join(baseDir, "keyfile")
	generateValidateSeeds(validateDir)
	generateVerifySeeds(verifyDir, signer)
	generateKeyFileSeeds(keyfileDir, signer)

	// Sanity check: ensure the primary valid verify seed actually verifies.
	raw, err := os.ReadFile(filepath.Join(verifyDir, "01_valid_signed_multi.pb"))
	if err != nil {
		panic(err)
	}
	skt := &rcnpb.SignedKeyTable{}
	if err := proto.Unmarshal(raw, skt); err != nil {
		panic(err)
	}
	if _, err := verifier.VerifySignedKeyTable(skt, time.Unix(fuzzFixedNowUnix, 0), fuzzLastSeenEpoch); err != nil {
		panic(fmt.Sprintf("sanity check failed on valid signed seed: %v", err))
	}

	// Sanity check: ensure valid keyfile seeds load cleanly.
	if _, err := keytable.LoadSignerV1(filepath.Join(keyfileDir, "01_valid_signer.json")); err != nil {
		panic(fmt.Sprintf("sanity check failed on valid signer keyfile seed: %v", err))
	}
	if _, err := keytable.LoadPublicKeyV1(filepath.Join(keyfileDir, "02_valid_public.json")); err != nil {
		panic(fmt.Sprintf("sanity check failed on valid public keyfile seed: %v", err))
	}

	fmt.Printf("Generated AFL++ seed corpora in %s, %s, and %s\n", validateDir, verifyDir, keyfileDir)
}
