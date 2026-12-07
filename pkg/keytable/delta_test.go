package keytable_test

import (
	"bytes"
	"crypto/mlkem"
	"crypto/sha256"
	"errors"
	"testing"
	"time"

	"google.golang.org/protobuf/proto"

	rcnpb "retrocomp.network/librcn-api"
	"retrocomp.network/pkg/keytable"
)

func makeMLKEMKeyAndCommit(t *testing.T) (pubKey []byte, commit []byte) {
	t.Helper()
	dk, err := mlkem.GenerateKey1024()
	if err != nil {
		t.Fatalf("mlkem.GenerateKey1024() error: %v", err)
	}
	ek := dk.EncapsulationKey().Bytes()
	sum := sha256.Sum256(ek)
	return ek, sum[:]
}

func TestCompactKeyTable(t *testing.T) {
	t.Parallel()

	if got := keytable.CompactKeyTable(nil); got != nil {
		t.Fatalf("CompactKeyTable(nil) = %v, want nil", got)
	}

	ek1, commit1 := makeMLKEMKeyAndCommit(t)
	_, commit2 := makeMLKEMKeyAndCommit(t)

	kt := makeValidKeyTable(5, 1000, 2000)
	kt.Peers[0].MlkemPubkeySha256 = commit1
	kt.Peers[0].MlkemPublicKey = ek1
	kt.Peers[1].MlkemPubkeySha256 = commit2 // commitment only, not yet registered

	compact := keytable.CompactKeyTable(kt)
	if compact == kt {
		t.Fatal("CompactKeyTable returned same pointer, want deep clone")
	}
	if err := keytable.ValidateKeyTable(compact); err != nil {
		t.Fatalf("ValidateKeyTable(compact) error: %v", err)
	}

	// Original must remain untouched.
	if !bytes.Equal(kt.Peers[0].MlkemPublicKey, ek1) {
		t.Error("CompactKeyTable mutated original MlkemPublicKey")
	}

	// Peer 0 had full key -> stripped, MlkemKeyRegistered=true, commitment preserved.
	p0 := compact.Peers[0]
	if len(p0.MlkemPublicKey) != 0 {
		t.Errorf("compact peer 0 len(MlkemPublicKey) = %d, want 0", len(p0.MlkemPublicKey))
	}
	if !p0.MlkemKeyRegistered {
		t.Error("compact peer 0 MlkemKeyRegistered = false, want true")
	}
	if !bytes.Equal(p0.MlkemPubkeySha256, commit1) {
		t.Error("compact peer 0 MlkemPubkeySha256 was not preserved")
	}

	// Peer 1 had commitment only -> remains unregistered with commitment preserved.
	p1 := compact.Peers[1]
	if len(p1.MlkemPublicKey) != 0 {
		t.Errorf("compact peer 1 len(MlkemPublicKey) = %d, want 0", len(p1.MlkemPublicKey))
	}
	if p1.MlkemKeyRegistered {
		t.Error("compact peer 1 MlkemKeyRegistered = true, want false")
	}
	if !bytes.Equal(p1.MlkemPubkeySha256, commit2) {
		t.Error("compact peer 1 MlkemPubkeySha256 was not preserved")
	}

	// Idempotence: compacting an already-compact table preserves state.
	compact2 := keytable.CompactKeyTable(compact)
	if !proto.Equal(compact, compact2) {
		t.Error("CompactKeyTable is not idempotent")
	}

	// Validation rejects MlkemKeyRegistered=true without 32-byte commitment.
	bad := proto.Clone(compact).(*rcnpb.KeyTable)
	bad.Peers[0].MlkemPubkeySha256 = nil
	if err := keytable.ValidateKeyTable(bad); !errors.Is(err, keytable.ErrMLKEMCommitmentMissing) {
		t.Errorf("ValidateKeyTable(registered without commitment) error = %v, want %v", err, keytable.ErrMLKEMCommitmentMissing)
	}
}

func TestDeltaComputeSignVerifyApplyTransitions(t *testing.T) {
	t.Parallel()

	signer, err := keytable.GenerateSignerV1("coord-delta-v1")
	if err != nil {
		t.Fatalf("GenerateSignerV1() error: %v", err)
	}
	verifier, err := keytable.NewVerifier(rcnpb.CryptoSuiteVersion_CRYPTO_SUITE_VERSION_V1, signer.PublicKeyV1())
	if err != nil {
		t.Fatalf("NewVerifier() error: %v", err)
	}

	now := time.Unix(1_700_000_000, 0).UTC()
	base := makeValidKeyTable(1, now.Unix(), now.Add(time.Hour).Unix())

	tests := []struct {
		name        string
		buildNext   func(prev *rcnpb.KeyTable) *rcnpb.KeyTable
		wantUpserts []uint64
		wantRemoved []uint64
	}{
		{
			name: "add_and_modify_peer",
			buildNext: func(prev *rcnpb.KeyTable) *rcnpb.KeyTable {
				next := proto.Clone(prev).(*rcnpb.KeyTable)
				next.Epoch = prev.Epoch + 1
				next.IssuedAtUnix = now.Add(time.Minute).Unix()
				next.ExpiresAtUnix = now.Add(2 * time.Hour).Unix()
				next.Peers[0].RelayRegion = "eu-central"
				next.Peers = append(next.Peers, &rcnpb.PeerRecord{
					NodeId:      3,
					WgPublicKey: makeWGKey(3),
					MgmtIp:      &rcnpb.Ipv4Address{Address: keytable.IPv4(10, 253, 0, 3)},
				})
				return next
			},
			wantUpserts: []uint64{1, 3},
		},
		{
			name: "remove_peer",
			buildNext: func(prev *rcnpb.KeyTable) *rcnpb.KeyTable {
				next := proto.Clone(prev).(*rcnpb.KeyTable)
				next.Epoch = prev.Epoch + 1
				next.Peers = next.Peers[:1]
				return next
			},
			wantRemoved: []uint64{2},
		},
		{
			name: "lease_refresh_only",
			buildNext: func(prev *rcnpb.KeyTable) *rcnpb.KeyTable {
				next := proto.Clone(prev).(*rcnpb.KeyTable)
				next.Epoch = prev.Epoch + 1
				next.IssuedAtUnix = now.Add(30 * time.Minute).Unix()
				next.ExpiresAtUnix = now.Add(3 * time.Hour).Unix()
				return next
			},
		},
		{
			name: "compact_peer_registration",
			buildNext: func(prev *rcnpb.KeyTable) *rcnpb.KeyTable {
				_, commit := makeMLKEMKeyAndCommit(t)
				next := proto.Clone(prev).(*rcnpb.KeyTable)
				next.Epoch = prev.Epoch + 1
				next.Peers[1].MlkemPubkeySha256 = commit
				next.Peers[1].MlkemKeyRegistered = true
				return next
			},
			wantUpserts: []uint64{2},
		},
	}

	for _, tc := range tests {
		t.Run(tc.name, func(t *testing.T) {
			t.Parallel()

			next := tc.buildNext(base)
			delta, err := keytable.ComputeDelta(base, next)
			if err != nil {
				t.Fatalf("ComputeDelta() error: %v", err)
			}

			if len(delta.UpsertedPeers) != len(tc.wantUpserts) {
				t.Fatalf("len(UpsertedPeers) = %d, want %d", len(delta.UpsertedPeers), len(tc.wantUpserts))
			}
			for i, id := range tc.wantUpserts {
				if delta.UpsertedPeers[i].NodeId != id {
					t.Errorf("UpsertedPeers[%d].NodeId = %d, want %d", i, delta.UpsertedPeers[i].NodeId, id)
				}
			}
			if len(delta.RemovedNodeIds) != len(tc.wantRemoved) {
				t.Fatalf("len(RemovedNodeIds) = %d, want %d", len(delta.RemovedNodeIds), len(tc.wantRemoved))
			}
			for i, id := range tc.wantRemoved {
				if delta.RemovedNodeIds[i] != id {
					t.Errorf("RemovedNodeIds[%d] = %d, want %d", i, delta.RemovedNodeIds[i], id)
				}
			}

			signedDelta, err := signer.SignKeyTableDelta(delta)
			if err != nil {
				t.Fatalf("SignKeyTableDelta() error: %v", err)
			}

			applied, err := verifier.VerifyAndApplyDelta(base, signedDelta, now)
			if err != nil {
				t.Fatalf("VerifyAndApplyDelta() error: %v", err)
			}
			if !proto.Equal(applied, next) {
				t.Fatalf("applied KeyTable does not equal expected next table")
			}

			wantDigest, err := keytable.CanonicalKeyTableSHA384(next)
			if err != nil {
				t.Fatalf("CanonicalKeyTableSHA384(next) error: %v", err)
			}
			gotDigest, err := keytable.CanonicalKeyTableSHA384(applied)
			if err != nil {
				t.Fatalf("CanonicalKeyTableSHA384(applied) error: %v", err)
			}
			if gotDigest != wantDigest {
				t.Fatalf("CanonicalKeyTableSHA384 mismatch")
			}
		})
	}
}

func TestVerifyAndApplyDeltaRejections(t *testing.T) {
	t.Parallel()

	signer, err := keytable.GenerateSignerV1("coord-delta-v1")
	if err != nil {
		t.Fatalf("GenerateSignerV1() error: %v", err)
	}
	otherSigner, err := keytable.GenerateSignerV1("other-key")
	if err != nil {
		t.Fatalf("GenerateSignerV1(other) error: %v", err)
	}
	verifier, err := keytable.NewVerifier(rcnpb.CryptoSuiteVersion_CRYPTO_SUITE_VERSION_V1, signer.PublicKeyV1())
	if err != nil {
		t.Fatalf("NewVerifier() error: %v", err)
	}

	now := time.Unix(1_700_000_000, 0).UTC()
	base := makeValidKeyTable(5, now.Unix(), now.Add(time.Hour).Unix())
	next := proto.Clone(base).(*rcnpb.KeyTable)
	next.Epoch = 6
	next.Peers[0].RelayRegion = "ap-south"

	validDelta, err := keytable.ComputeDelta(base, next)
	if err != nil {
		t.Fatalf("ComputeDelta() error: %v", err)
	}
	validSigned, err := signer.SignKeyTableDelta(validDelta)
	if err != nil {
		t.Fatalf("SignKeyTableDelta() error: %v", err)
	}

	t.Run("nil_inputs", func(t *testing.T) {
		t.Parallel()
		if _, err := verifier.VerifyAndApplyDelta(nil, validSigned, now); !errors.Is(err, keytable.ErrNilKeyTable) {
			t.Errorf("VerifyAndApplyDelta(nil base) error = %v, want %v", err, keytable.ErrNilKeyTable)
		}
		if _, err := verifier.VerifyAndApplyDelta(base, nil, now); !errors.Is(err, keytable.ErrNilSignedDelta) {
			t.Errorf("VerifyAndApplyDelta(nil sdelta) error = %v, want %v", err, keytable.ErrNilSignedDelta)
		}
	})

	t.Run("tampered_full_table_sha384", func(t *testing.T) {
		t.Parallel()
		badDelta := proto.Clone(validDelta).(*rcnpb.KeyTableDelta)
		badDelta.FullTableSha384[0] ^= 0xff
		signedBad, err := signer.SignKeyTableDelta(badDelta)
		if err != nil {
			t.Fatalf("SignKeyTableDelta() error: %v", err)
		}
		if _, err := verifier.VerifyAndApplyDelta(base, signedBad, now); !errors.Is(err, keytable.ErrDeltaDigestMismatch) {
			t.Errorf("VerifyAndApplyDelta(tampered sha384) error = %v, want %v", err, keytable.ErrDeltaDigestMismatch)
		}
	})

	t.Run("cross_domain_keytable_sig_rejected", func(t *testing.T) {
		t.Parallel()
		// Sign the delta payload under V1DomainContext (full KeyTable domain)
		// instead of V1DeltaDomainContext; verifier MUST reject.
		ecdsaSig, mldsaSig, err := signer.SignPayloadV1(keytable.V1DomainContext, validSigned.CanonicalPayload)
		if err != nil {
			t.Fatalf("SignPayloadV1() error: %v", err)
		}
		crossDomain := &rcnpb.SignedKeyTableDelta{
			CanonicalPayload: validSigned.CanonicalPayload,
			SuiteVersion:     rcnpb.CryptoSuiteVersion_CRYPTO_SUITE_VERSION_V1,
			Signatures: []*rcnpb.Signature{
				{
					Algorithm: rcnpb.SignatureAlgorithm_SIGNATURE_ALGORITHM_ECDSA_P384_SHA384,
					KeyId:     signer.KeyID(),
					Signature: ecdsaSig,
				},
				{
					Algorithm: rcnpb.SignatureAlgorithm_SIGNATURE_ALGORITHM_ML_DSA_65,
					KeyId:     signer.KeyID(),
					Signature: mldsaSig,
				},
			},
		}
		if _, err := verifier.VerifyAndApplyDelta(base, crossDomain, now); !errors.Is(err, keytable.ErrInvalidSignature) {
			t.Errorf("VerifyAndApplyDelta(cross-domain sig) error = %v, want %v", err, keytable.ErrInvalidSignature)
		}

		// Reverse check: a delta signature must not verify as a full SignedKeyTable.
		fakeFull := &rcnpb.SignedKeyTable{
			CanonicalPayload: validSigned.CanonicalPayload,
			SuiteVersion:     validSigned.SuiteVersion,
			Signatures:       validSigned.Signatures,
		}
		if _, err := verifier.VerifySignedKeyTable(fakeFull, now, 0); !errors.Is(err, keytable.ErrInvalidSignature) {
			t.Errorf("VerifySignedKeyTable(delta sig) error = %v, want %v", err, keytable.ErrInvalidSignature)
		}
	})

	t.Run("expired_lease_rejected", func(t *testing.T) {
		t.Parallel()
		expiredNow := time.Unix(validDelta.ExpiresAtUnix+1, 0).UTC()
		if _, err := verifier.VerifyAndApplyDelta(base, validSigned, expiredNow); !errors.Is(err, keytable.ErrLeaseExpired) {
			t.Errorf("VerifyAndApplyDelta(expired) error = %v, want %v", err, keytable.ErrLeaseExpired)
		}
	})

	t.Run("base_epoch_mismatch_rejected", func(t *testing.T) {
		t.Parallel()
		wrongBase := proto.Clone(base).(*rcnpb.KeyTable)
		wrongBase.Epoch = 4
		if _, err := verifier.VerifyAndApplyDelta(wrongBase, validSigned, now); !errors.Is(err, keytable.ErrDeltaBaseEpochMismatch) {
			t.Errorf("VerifyAndApplyDelta(base mismatch) error = %v, want %v", err, keytable.ErrDeltaBaseEpochMismatch)
		}
	})

	t.Run("epoch_rollback_rejected", func(t *testing.T) {
		t.Parallel()
		newerBase := proto.Clone(base).(*rcnpb.KeyTable)
		newerBase.Epoch = 6
		if _, err := verifier.VerifyAndApplyDelta(newerBase, validSigned, now); !errors.Is(err, keytable.ErrEpochRollback) {
			t.Errorf("VerifyAndApplyDelta(rollback) error = %v, want %v", err, keytable.ErrEpochRollback)
		}
	})

	t.Run("suite_downgrade_rejected", func(t *testing.T) {
		t.Parallel()
		downgraded := proto.Clone(validSigned).(*rcnpb.SignedKeyTableDelta)
		downgraded.SuiteVersion = rcnpb.CryptoSuiteVersion_CRYPTO_SUITE_VERSION_UNSPECIFIED
		if _, err := verifier.VerifyAndApplyDelta(base, downgraded, now); !errors.Is(err, keytable.ErrSuiteDowngrade) {
			t.Errorf("VerifyAndApplyDelta(downgrade) error = %v, want %v", err, keytable.ErrSuiteDowngrade)
		}
	})

	t.Run("unknown_key_id_rejected", func(t *testing.T) {
		t.Parallel()
		signedOther, err := otherSigner.SignKeyTableDelta(validDelta)
		if err != nil {
			t.Fatalf("otherSigner.SignKeyTableDelta() error: %v", err)
		}
		if _, err := verifier.VerifyAndApplyDelta(base, signedOther, now); !errors.Is(err, keytable.ErrUnknownKeyID) {
			t.Errorf("VerifyAndApplyDelta(unknown key) error = %v, want %v", err, keytable.ErrUnknownKeyID)
		}
	})

	t.Run("tampered_signatures_rejected", func(t *testing.T) {
		t.Parallel()
		badECDSA := proto.Clone(validSigned).(*rcnpb.SignedKeyTableDelta)
		badECDSA.Signatures[0].Signature[0] ^= 0xff
		if _, err := verifier.VerifyAndApplyDelta(base, badECDSA, now); !errors.Is(err, keytable.ErrInvalidSignature) {
			t.Errorf("VerifyAndApplyDelta(tampered ECDSA) error = %v, want %v", err, keytable.ErrInvalidSignature)
		}

		badMLDSA := proto.Clone(validSigned).(*rcnpb.SignedKeyTableDelta)
		badMLDSA.Signatures[1].Signature[0] ^= 0xff
		if _, err := verifier.VerifyAndApplyDelta(base, badMLDSA, now); !errors.Is(err, keytable.ErrInvalidSignature) {
			t.Errorf("VerifyAndApplyDelta(tampered ML-DSA) error = %v, want %v", err, keytable.ErrInvalidSignature)
		}
	})
}

func TestComputeAndApplyDeltaValidationErrors(t *testing.T) {
	t.Parallel()

	base := makeValidKeyTable(5, 100, 200)
	sameEpoch := proto.Clone(base).(*rcnpb.KeyTable)
	if _, err := keytable.ComputeDelta(base, sameEpoch); !errors.Is(err, keytable.ErrDeltaEpochOrder) {
		t.Errorf("ComputeDelta(same epoch) error = %v, want %v", err, keytable.ErrDeltaEpochOrder)
	}

	if _, err := keytable.ApplyDelta(base, nil); !errors.Is(err, keytable.ErrNilDelta) {
		t.Errorf("ApplyDelta(nil) error = %v, want %v", err, keytable.ErrNilDelta)
	}

	// Delta with duplicate removed node IDs or overlap with upserted peers.
	badOverlap := &rcnpb.KeyTableDelta{
		BaseEpoch:       5,
		NewEpoch:        6,
		IssuedAtUnix:    100,
		ExpiresAtUnix:   200,
		SuiteVersion:    rcnpb.CryptoSuiteVersion_CRYPTO_SUITE_VERSION_V1,
		UpsertedPeers:   []*rcnpb.PeerRecord{proto.Clone(base.Peers[0]).(*rcnpb.PeerRecord)},
		RemovedNodeIds:  []uint64{1},
		FullTableSha384: make([]byte, 48),
	}
	if _, err := keytable.ApplyDelta(base, badOverlap); !errors.Is(err, keytable.ErrInvalidDelta) {
		t.Errorf("ApplyDelta(overlap upsert+remove) error = %v, want %v", err, keytable.ErrInvalidDelta)
	}

	// Zero-duration and inverted leases must fail validation, apply, and signing.
	signer, err := keytable.GenerateSignerV1("coord-delta-lease-v1")
	if err != nil {
		t.Fatalf("GenerateSignerV1() error: %v", err)
	}
	for _, tc := range []struct {
		name      string
		issuedAt  int64
		expiresAt int64
	}{
		{name: "zero_duration_lease", issuedAt: 100, expiresAt: 100},
		{name: "inverted_lease", issuedAt: 200, expiresAt: 100},
	} {
		t.Run(tc.name, func(t *testing.T) {
			t.Parallel()
			badLease := &rcnpb.KeyTableDelta{
				BaseEpoch:       5,
				NewEpoch:        6,
				IssuedAtUnix:    tc.issuedAt,
				ExpiresAtUnix:   tc.expiresAt,
				SuiteVersion:    rcnpb.CryptoSuiteVersion_CRYPTO_SUITE_VERSION_V1,
				FullTableSha384: make([]byte, 48),
			}
			if err := keytable.ValidateKeyTableDelta(badLease); !errors.Is(err, keytable.ErrInvalidLease) {
				t.Errorf("ValidateKeyTableDelta(%s) error = %v, want %v", tc.name, err, keytable.ErrInvalidLease)
			}
			if _, err := keytable.ApplyDelta(base, badLease); !errors.Is(err, keytable.ErrInvalidLease) {
				t.Errorf("ApplyDelta(%s) error = %v, want %v", tc.name, err, keytable.ErrInvalidLease)
			}
			if _, err := signer.SignKeyTableDelta(badLease); !errors.Is(err, keytable.ErrInvalidLease) {
				t.Errorf("SignKeyTableDelta(%s) error = %v, want %v", tc.name, err, keytable.ErrInvalidLease)
			}
		})
	}
}
