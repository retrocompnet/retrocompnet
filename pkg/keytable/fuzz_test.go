package keytable_test

import (
	"crypto/elliptic"
	"crypto/mldsa"
	"math"
	"os"
	"path/filepath"
	"testing"
	"time"

	"google.golang.org/protobuf/proto"

	rcnpb "retrocomp.network/librcn-api"
	"retrocomp.network/pkg/keytable"
)

func FuzzValidateKeyTable(f *testing.F) {
	seeds := []*rcnpb.KeyTable{
		makeValidKeyTable(1, 100, 200),
		{
			Epoch:         0,
			IssuedAtUnix:  100,
			ExpiresAtUnix: 100,
			SuiteVersion:  rcnpb.CryptoSuiteVersion_CRYPTO_SUITE_VERSION_V1,
		},
		{
			Epoch:         2,
			IssuedAtUnix:  200,
			ExpiresAtUnix: 100,
		},
		{
			Epoch:         3,
			IssuedAtUnix:  100,
			ExpiresAtUnix: 200,
			Peers: []*rcnpb.PeerRecord{
				{
					NodeId:      1,
					WgPublicKey: makeWGKey(1),
					MgmtIp:      &rcnpb.Ipv4Address{Address: keytable.IPv4(10, 253, 0, 1)},
				},
				{
					NodeId:      1,
					WgPublicKey: makeWGKey(2),
					MgmtIp:      &rcnpb.Ipv4Address{Address: keytable.IPv4(10, 253, 0, 2)},
				},
			},
		},
		{
			Epoch:         4,
			IssuedAtUnix:  100,
			ExpiresAtUnix: 200,
			Peers: []*rcnpb.PeerRecord{
				{
					NodeId:      1,
					WgPublicKey: []byte{1, 2, 3},
					MgmtIp:      &rcnpb.Ipv4Address{Address: keytable.RPCServerIP},
				},
			},
		},
	}

	for _, kt := range seeds {
		raw, err := proto.Marshal(kt)
		if err != nil {
			f.Fatalf("marshal seed KeyTable: %v", err)
		}
		f.Add(raw)
	}
	f.Add([]byte{})

	f.Fuzz(func(t *testing.T, data []byte) {
		kt := &rcnpb.KeyTable{}
		if err := proto.Unmarshal(data, kt); err != nil {
			return
		}
		if err := keytable.ValidateKeyTable(kt); err != nil {
			return
		}

		idx, err := keytable.BuildIndex(kt)
		if err != nil {
			t.Fatalf("BuildIndex() failed after ValidateKeyTable() succeeded: %v", err)
		}
		for _, p := range kt.Peers {
			byNode, ok := idx.ByNode(p.NodeId)
			if !ok || byNode != p {
				t.Fatalf("ByNode(%d) = (%v, %v), want exact peer", p.NodeId, byNode, ok)
			}

			var pk [keytable.WGKeySize]byte
			copy(pk[:], p.WgPublicKey)
			byKey, ok := idx.ByKey(pk)
			if !ok || byKey != p {
				t.Fatalf("ByKey(node %d) = (%v, %v), want exact peer", p.NodeId, byKey, ok)
			}

			byMgmt, ok := idx.ByIP(p.MgmtIp.Address)
			if !ok || byMgmt != p {
				t.Fatalf("ByIP(mgmt %s) = (%v, %v), want node %d", keytable.FormatIPv4(p.MgmtIp.Address), byMgmt, ok, p.NodeId)
			}
			for _, cip := range p.ClientIps {
				byClient, ok := idx.ByIP(cip.Address)
				if !ok || byClient != p {
					t.Fatalf("ByIP(client %s) = (%v, %v), want node %d", keytable.FormatIPv4(cip.Address), byClient, ok, p.NodeId)
				}
			}
		}
	})
}

func FuzzVerifySignedKeyTable(f *testing.F) {
	signer, err := keytable.GenerateSignerV1("coord-fuzz-v1")
	if err != nil {
		f.Fatalf("GenerateSignerV1() error: %v", err)
	}
	verifier, err := keytable.NewVerifier(rcnpb.CryptoSuiteVersion_CRYPTO_SUITE_VERSION_V1, signer.PublicKeyV1())
	if err != nil {
		f.Fatalf("NewVerifier() error: %v", err)
	}

	now := time.Unix(1_700_000_000, 0).UTC()
	validKT := makeValidKeyTable(1, now.Unix(), now.Add(time.Hour).Unix())
	validSigned, err := signer.SignKeyTable(validKT)
	if err != nil {
		f.Fatalf("SignKeyTable() error: %v", err)
	}

	tamperedPayload := proto.Clone(validSigned).(*rcnpb.SignedKeyTable)
	tamperedPayload.CanonicalPayload[0] ^= 0x01

	tamperedECDSA := proto.Clone(validSigned).(*rcnpb.SignedKeyTable)
	tamperedECDSA.Signatures[0].Signature[0] ^= 0xff

	tamperedMLDSA := proto.Clone(validSigned).(*rcnpb.SignedKeyTable)
	tamperedMLDSA.Signatures[1].Signature[0] ^= 0xff

	strippedSig := proto.Clone(validSigned).(*rcnpb.SignedKeyTable)
	strippedSig.Signatures = strippedSig.Signatures[:1]

	downgraded := proto.Clone(validSigned).(*rcnpb.SignedKeyTable)
	downgraded.SuiteVersion = rcnpb.CryptoSuiteVersion_CRYPTO_SUITE_VERSION_UNSPECIFIED

	for _, skt := range []*rcnpb.SignedKeyTable{
		validSigned,
		tamperedPayload,
		tamperedECDSA,
		tamperedMLDSA,
		strippedSig,
		downgraded,
	} {
		raw, marshalErr := proto.Marshal(skt)
		if marshalErr != nil {
			f.Fatalf("marshal seed SignedKeyTable: %v", marshalErr)
		}
		f.Add(raw)
	}
	f.Add([]byte{})

	f.Fuzz(func(t *testing.T, data []byte) {
		skt := &rcnpb.SignedKeyTable{}
		if err := proto.Unmarshal(data, skt); err != nil {
			return
		}
		kt, err := verifier.VerifySignedKeyTable(skt, now, 0)
		if err != nil {
			return
		}
		if err := keytable.ValidateKeyTable(kt); err != nil {
			t.Fatalf("VerifySignedKeyTable accepted invalid KeyTable: %v", err)
		}
		if kt.Epoch == 0 {
			t.Fatalf("VerifySignedKeyTable accepted epoch 0 with lastSeenEpoch=0")
		}
		if kt.SuiteVersion != rcnpb.CryptoSuiteVersion_CRYPTO_SUITE_VERSION_V1 {
			t.Fatalf("VerifySignedKeyTable accepted suite_version=%v, want V1", kt.SuiteVersion)
		}
		if kt.ExpiresAtUnix < now.Unix() {
			t.Fatalf("VerifySignedKeyTable accepted expired lease: expires=%d < now=%d", kt.ExpiresAtUnix, now.Unix())
		}
	})
}

func FuzzTTLStep(f *testing.F) {
	f.Add(0, uint64(0), uint64(0), uint64(0))
	f.Add(0, uint64(1), uint64(1), uint64(1))
	f.Add(5, uint64(1), uint64(1), uint64(1))
	f.Add(-1, uint64(1), uint64(2), uint64(4))
	f.Add(100, uint64(math.MaxUint64), uint64(math.MaxUint64/2), uint64(math.MaxUint64))
	f.Add(3, uint64(1), uint64(math.MaxUint64/2+1), uint64(math.MaxUint64))
	f.Add(math.MinInt, uint64(1), uint64(1), uint64(2))
	f.Add(math.MaxInt, uint64(1), uint64(0), uint64(1))

	f.Fuzz(func(t *testing.T, bucketIdx int, pktCount, pingsOK, pingsTotal uint64) {
		healthy := keytable.PeriodHealthy(pktCount, pingsOK, pingsTotal)
		if want := bigPeriodHealthy(pktCount, pingsOK, pingsTotal); healthy != want {
			t.Fatalf("PeriodHealthy(%d, %d, %d) = %v, want %v", pktCount, pingsOK, pingsTotal, healthy, want)
		}

		nextIdx, keep := keytable.StepTTL(bucketIdx, healthy)
		if keep {
			if nextIdx < 0 || nextIdx > keytable.MaxTTLBucketIdx {
				t.Fatalf("StepTTL(%d, %v) = (%d, true), bucket out of [0, %d]", bucketIdx, healthy, nextIdx, keytable.MaxTTLBucketIdx)
			}
			days := keytable.TTLBuckets[nextIdx]
			if days < 2 || days > 365 {
				t.Fatalf("TTLBuckets[%d] = %d, want in [2, 365]", nextIdx, days)
			}
			return
		}
		if nextIdx != 0 || healthy || bucketIdx > 0 {
			t.Fatalf("StepTTL(%d, %v) = (%d, false), invalid deallocation transition", bucketIdx, healthy, nextIdx)
		}
	})
}

func FuzzLoadSignerV1(f *testing.F) {
	signer, err := keytable.GenerateSignerV1("coord-fuzz-signer")
	if err != nil {
		f.Fatalf("GenerateSignerV1() error: %v", err)
	}
	seedPath := filepath.Join(f.TempDir(), "seed.key.json")
	if err := keytable.SaveSignerV1(seedPath, signer); err != nil {
		f.Fatalf("SaveSignerV1() error: %v", err)
	}
	validRaw, err := os.ReadFile(seedPath)
	if err != nil {
		f.Fatalf("os.ReadFile() error: %v", err)
	}

	f.Add(validRaw)
	f.Add([]byte{})
	f.Add([]byte("{}"))
	f.Add([]byte(`{"suite_version":"CRYPTO_SUITE_VERSION_V1","key_id":"k","ecdsa_private_pem":"","mldsa65_seed":""}`))

	f.Fuzz(func(t *testing.T, data []byte) {
		p := filepath.Join(t.TempDir(), "fuzz.key.json")
		if err := os.WriteFile(p, data, 0o600); err != nil {
			t.Fatalf("os.WriteFile() error: %v", err)
		}
		loaded, err := keytable.LoadSignerV1(p)
		if err != nil {
			return
		}
		if loaded.KeyID() == "" {
			t.Fatal("LoadSignerV1() returned empty KeyID")
		}
		pk := loaded.PublicKeyV1()
		if pk == nil || pk.ECDSA == nil || pk.ECDSA.Curve != elliptic.P384() {
			t.Fatalf("LoadSignerV1() returned invalid ECDSA key: %+v", pk)
		}
		if pk.MLDSA == nil || pk.MLDSA.Parameters() != mldsa.MLDSA65() {
			t.Fatalf("LoadSignerV1() returned invalid ML-DSA key: %+v", pk)
		}
	})
}

func FuzzLoadPublicKeyV1(f *testing.F) {
	signer, err := keytable.GenerateSignerV1("coord-fuzz-pub")
	if err != nil {
		f.Fatalf("GenerateSignerV1() error: %v", err)
	}
	seedPath := filepath.Join(f.TempDir(), "seed.pub.json")
	if err := keytable.SavePublicKeyV1(seedPath, signer.PublicKeyV1()); err != nil {
		f.Fatalf("SavePublicKeyV1() error: %v", err)
	}
	validRaw, err := os.ReadFile(seedPath)
	if err != nil {
		f.Fatalf("os.ReadFile() error: %v", err)
	}

	f.Add(validRaw)
	f.Add([]byte{})
	f.Add([]byte("{}"))
	f.Add([]byte(`{"suite_version":"CRYPTO_SUITE_VERSION_V1","key_id":"k","ecdsa_public_pem":"","mldsa65_public":""}`))

	f.Fuzz(func(t *testing.T, data []byte) {
		p := filepath.Join(t.TempDir(), "fuzz.pub.json")
		if err := os.WriteFile(p, data, 0o644); err != nil {
			t.Fatalf("os.WriteFile() error: %v", err)
		}
		pk, err := keytable.LoadPublicKeyV1(p)
		if err != nil {
			return
		}
		if pk.KeyID == "" {
			t.Fatal("LoadPublicKeyV1() returned empty KeyID")
		}
		if pk.ECDSA == nil || pk.ECDSA.Curve != elliptic.P384() {
			t.Fatalf("LoadPublicKeyV1() returned non-P384 ECDSA key: %+v", pk)
		}
		if pk.MLDSA == nil || pk.MLDSA.Parameters() != mldsa.MLDSA65() {
			t.Fatalf("LoadPublicKeyV1() returned non-ML-DSA-65 key: %+v", pk)
		}
		if _, err := keytable.NewVerifier(rcnpb.CryptoSuiteVersion_CRYPTO_SUITE_VERSION_V1, pk); err != nil {
			t.Fatalf("NewVerifier() rejected key loaded by LoadPublicKeyV1(): %v", err)
		}
	})
}

func FuzzVerifySignedDelta(f *testing.F) {
	signer, err := keytable.GenerateSignerV1("coord-fuzz-delta-v1")
	if err != nil {
		f.Fatalf("GenerateSignerV1() error: %v", err)
	}
	verifier, err := keytable.NewVerifier(rcnpb.CryptoSuiteVersion_CRYPTO_SUITE_VERSION_V1, signer.PublicKeyV1())
	if err != nil {
		f.Fatalf("NewVerifier() error: %v", err)
	}

	now := time.Unix(1_700_000_000, 0).UTC()
	base := makeValidKeyTable(1, now.Unix(), now.Add(time.Hour).Unix())
	next := proto.Clone(base).(*rcnpb.KeyTable)
	next.Epoch = 2
	next.Peers[0].RelayRegion = "eu-central"

	validDelta, err := keytable.ComputeDelta(base, next)
	if err != nil {
		f.Fatalf("ComputeDelta() error: %v", err)
	}
	validSigned, err := signer.SignKeyTableDelta(validDelta)
	if err != nil {
		f.Fatalf("SignKeyTableDelta() error: %v", err)
	}

	tamperedPayload := proto.Clone(validSigned).(*rcnpb.SignedKeyTableDelta)
	tamperedPayload.CanonicalPayload[0] ^= 0x01

	tamperedECDSA := proto.Clone(validSigned).(*rcnpb.SignedKeyTableDelta)
	tamperedECDSA.Signatures[0].Signature[0] ^= 0xff

	tamperedMLDSA := proto.Clone(validSigned).(*rcnpb.SignedKeyTableDelta)
	tamperedMLDSA.Signatures[1].Signature[0] ^= 0xff

	strippedSig := proto.Clone(validSigned).(*rcnpb.SignedKeyTableDelta)
	strippedSig.Signatures = strippedSig.Signatures[:1]

	downgraded := proto.Clone(validSigned).(*rcnpb.SignedKeyTableDelta)
	downgraded.SuiteVersion = rcnpb.CryptoSuiteVersion_CRYPTO_SUITE_VERSION_UNSPECIFIED

	for _, sd := range []*rcnpb.SignedKeyTableDelta{
		validSigned,
		tamperedPayload,
		tamperedECDSA,
		tamperedMLDSA,
		strippedSig,
		downgraded,
	} {
		raw, marshalErr := proto.Marshal(sd)
		if marshalErr != nil {
			f.Fatalf("marshal seed SignedKeyTableDelta: %v", marshalErr)
		}
		f.Add(raw)
	}
	f.Add([]byte{})

	f.Fuzz(func(t *testing.T, data []byte) {
		sd := &rcnpb.SignedKeyTableDelta{}
		if err := proto.Unmarshal(data, sd); err != nil {
			return
		}
		got, err := verifier.VerifyAndApplyDelta(base, sd, now)
		if err != nil {
			return
		}
		if err := keytable.ValidateKeyTable(got); err != nil {
			t.Fatalf("VerifyAndApplyDelta accepted invalid KeyTable: %v", err)
		}
		if got.Epoch <= base.Epoch {
			t.Fatalf("VerifyAndApplyDelta accepted non-monotonic epoch %d <= %d", got.Epoch, base.Epoch)
		}
		if got.SuiteVersion != rcnpb.CryptoSuiteVersion_CRYPTO_SUITE_VERSION_V1 {
			t.Fatalf("VerifyAndApplyDelta accepted suite_version=%v, want V1", got.SuiteVersion)
		}
		if got.ExpiresAtUnix < now.Unix() {
			t.Fatalf("VerifyAndApplyDelta accepted expired lease: expires=%d < now=%d", got.ExpiresAtUnix, now.Unix())
		}
	})
}
