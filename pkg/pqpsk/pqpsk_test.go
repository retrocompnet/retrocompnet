package pqpsk_test

import (
	"bytes"
	"crypto/sha256"
	"encoding/base64"
	"errors"
	"math/rand/v2"
	"os"
	"strconv"
	"testing"
	"time"

	"retrocomp.network/pkg/pqpsk"
)

func genSeed(t *testing.T) uint64 {
	t.Helper()
	var seed uint64
	if raw := os.Getenv("RCN_GEN_SEED"); raw != "" {
		parsed, err := strconv.ParseUint(raw, 0, 64)
		if err != nil {
			t.Fatalf("parse RCN_GEN_SEED=%q: %v", raw, err)
		}
		seed = parsed
	} else {
		seed = uint64(time.Now().UnixNano())
	}
	t.Logf("generative seed=%d (reproduce with RCN_GEN_SEED=%d)", seed, seed)
	return seed
}

func testWGKey(seed byte) [32]byte {
	var k [32]byte
	for i := range k {
		k[i] = seed + byte(i*5+1)
	}
	return k
}

func TestKeyPairSeedRoundTripAndCommitments(t *testing.T) {
	t.Parallel()

	kp, err := pqpsk.GenerateKeyPair()
	if err != nil {
		t.Fatalf("GenerateKeyPair() error: %v", err)
	}

	ekBytes := kp.EncapsulationKeyBytes()
	if got, want := len(ekBytes), pqpsk.MLKEM1024PublicKeySize; got != want {
		t.Fatalf("len(EncapsulationKeyBytes()) = %d, want %d", got, want)
	}

	seed := kp.Seed()
	restored, err := pqpsk.NewKeyPairFromSeed(seed[:])
	if err != nil {
		t.Fatalf("NewKeyPairFromSeed() error: %v", err)
	}

	if !bytes.Equal(kp.EncapsulationKeyBytes(), restored.EncapsulationKeyBytes()) {
		t.Fatal("restored KeyPair EncapsulationKeyBytes mismatch")
	}
	if kp.CommitmentSHA256() != restored.CommitmentSHA256() {
		t.Fatal("restored KeyPair CommitmentSHA256 mismatch")
	}
	if kp.FingerprintBase64() != restored.FingerprintBase64() {
		t.Fatal("restored KeyPair FingerprintBase64 mismatch")
	}
	if got, want := len(kp.FingerprintBase64()), 44; got != want {
		t.Errorf("len(FingerprintBase64()) = %d, want %d", got, want)
	}
	decodedFP, err := base64.StdEncoding.DecodeString(kp.FingerprintBase64())
	if err != nil {
		t.Fatalf("decode FingerprintBase64: %v", err)
	}
	commit := kp.CommitmentSHA256()
	if !bytes.Equal(decodedFP, commit[:]) {
		t.Fatal("decoded FingerprintBase64 does not equal CommitmentSHA256")
	}

	wgPub := testWGKey(1)
	if kp.IdentityCommitment(wgPub) != restored.IdentityCommitment(wgPub) {
		t.Fatal("restored KeyPair IdentityCommitment mismatch")
	}
	if kp.IdentityCommitment(wgPub) == kp.IdentityCommitment(testWGKey(2)) {
		t.Fatal("IdentityCommitment failed to differentiate distinct WG public keys")
	}

	// Invalid seed lengths must be rejected.
	for _, badLen := range []int{0, 32, 63, 65} {
		if _, err := pqpsk.NewKeyPairFromSeed(make([]byte, badLen)); !errors.Is(err, pqpsk.ErrInvalidSeedLength) {
			t.Errorf("NewKeyPairFromSeed(len=%d) error = %v, want %v", badLen, err, pqpsk.ErrInvalidSeedLength)
		}
	}
}

func TestVerifyCommitment(t *testing.T) {
	t.Parallel()

	kp, err := pqpsk.GenerateKeyPair()
	if err != nil {
		t.Fatalf("GenerateKeyPair() error: %v", err)
	}
	ekBytes := kp.EncapsulationKeyBytes()
	commit := kp.CommitmentSHA256()

	ek, err := pqpsk.VerifyCommitment(ekBytes, commit)
	if err != nil {
		t.Fatalf("VerifyCommitment(valid) error: %v", err)
	}
	if !bytes.Equal(ek.Bytes(), ekBytes) {
		t.Fatal("VerifyCommitment(valid) returned mismatched encapsulation key")
	}

	badCommit := commit
	badCommit[0] ^= 0x01
	if _, err := pqpsk.VerifyCommitment(ekBytes, badCommit); !errors.Is(err, pqpsk.ErrCommitmentMismatch) {
		t.Errorf("VerifyCommitment(wrong commitment) error = %v, want %v", err, pqpsk.ErrCommitmentMismatch)
	}

	if _, err := pqpsk.VerifyCommitment(ekBytes[:100], commit); !errors.Is(err, pqpsk.ErrInvalidPublicKey) {
		t.Errorf("VerifyCommitment(short key) error = %v, want %v", err, pqpsk.ErrInvalidPublicKey)
	}

	// 1,568 bytes of 0xFF exceeds ML-KEM modulus q=3329 and must be rejected as an invalid key.
	invalidModulus := bytes.Repeat([]byte{0xff}, pqpsk.MLKEM1024PublicKeySize)
	invalidModulusHash := sha256.Sum256(invalidModulus)
	if _, err := pqpsk.VerifyCommitment(invalidModulus, invalidModulusHash); !errors.Is(err, pqpsk.ErrInvalidPublicKey) {
		t.Errorf("VerifyCommitment(invalid modulus) error = %v, want %v", err, pqpsk.ErrInvalidPublicKey)
	}
}

func TestMutualPSKAgreementSymmetryAndIsolation(t *testing.T) {
	t.Parallel()

	kpA, err := pqpsk.GenerateKeyPair()
	if err != nil {
		t.Fatalf("GenerateKeyPair(A) error: %v", err)
	}
	kpB, err := pqpsk.GenerateKeyPair()
	if err != nil {
		t.Fatalf("GenerateKeyPair(B) error: %v", err)
	}

	idA := pqpsk.PeerIdentity{
		WGPublicKey:     testWGKey(1),
		MLKEMCommitment: kpA.CommitmentSHA256(),
	}
	idB := pqpsk.PeerIdentity{
		WGPublicKey:     testWGKey(2),
		MLKEMCommitment: kpB.CommitmentSHA256(),
	}
	const epoch = uint64(42)

	// Direction 1: A initiates to B (wgA < wgB).
	ssAB, ctAB, err := pqpsk.Initiate(kpB.EncapsulationKey())
	if err != nil {
		t.Fatalf("Initiate(A->B) error: %v", err)
	}
	ctBA, pskB, err := pqpsk.Respond(kpB, kpA.EncapsulationKey(), ctAB, idB, idA, epoch)
	if err != nil {
		t.Fatalf("Respond(B) error: %v", err)
	}
	pskA, err := pqpsk.Finalize(kpA, ssAB, ctBA, idA, idB, epoch)
	if err != nil {
		t.Fatalf("Finalize(A) error: %v", err)
	}
	if pskA != pskB {
		t.Fatalf("A->B handshake PSK mismatch: pskA=%x pskB=%x", pskA, pskB)
	}
	if pskA == ([pqpsk.PSKSize]byte{}) {
		t.Fatal("derived PSK is all-zero")
	}

	// Direction 2: B initiates to A (wgB > wgA).
	ssBA2, ctBA2, err := pqpsk.Initiate(kpA.EncapsulationKey())
	if err != nil {
		t.Fatalf("Initiate(B->A) error: %v", err)
	}
	ctAB2, pskA2, err := pqpsk.Respond(kpA, kpB.EncapsulationKey(), ctBA2, idA, idB, epoch)
	if err != nil {
		t.Fatalf("Respond(A) error: %v", err)
	}
	pskB2, err := pqpsk.Finalize(kpB, ssBA2, ctAB2, idB, idA, epoch)
	if err != nil {
		t.Fatalf("Finalize(B) error: %v", err)
	}
	if pskA2 != pskB2 {
		t.Fatalf("B->A handshake PSK mismatch: pskA2=%x pskB2=%x", pskA2, pskB2)
	}
	if pskA2 == pskA {
		t.Fatal("fresh ML-KEM encapsulations produced identical PSKs")
	}

	// Epoch separation: same shared secrets under epoch+1 must produce a different PSK.
	pskNextEpoch, err := pqpsk.Finalize(kpA, ssAB, ctBA, idA, idB, epoch+1)
	if err != nil {
		t.Fatalf("Finalize(epoch+1) error: %v", err)
	}
	if pskNextEpoch == pskA {
		t.Fatal("epoch separation failed: epoch and epoch+1 produced identical PSK")
	}

	// Identity-binding separation: altering either WGPublicKey or MLKEMCommitment must change PSK.
	idBTamperedWG := idB
	idBTamperedWG.WGPublicKey[0] ^= 0x80
	pskBadWG, err := pqpsk.Finalize(kpA, ssAB, ctBA, idA, idBTamperedWG, epoch)
	if err != nil {
		t.Fatalf("Finalize(tampered WG key) error: %v", err)
	}
	if pskBadWG == pskA {
		t.Fatal("identity binding failed: tampered WG public key produced identical PSK")
	}

	idBTamperedCommit := idB
	idBTamperedCommit.MLKEMCommitment[0] ^= 0x80
	pskBadCommit, err := pqpsk.Finalize(kpA, ssAB, ctBA, idA, idBTamperedCommit, epoch)
	if err != nil {
		t.Fatalf("Finalize(tampered commitment) error: %v", err)
	}
	if pskBadCommit == pskA {
		t.Fatal("identity binding failed: tampered ML-KEM commitment produced identical PSK")
	}

	// Ciphertext corruption: bit flip triggers FIPS 203 implicit rejection -> different PSK.
	corruptedCT := append([]byte(nil), ctBA...)
	corruptedCT[0] ^= 0x01
	pskCorrupted, err := pqpsk.Finalize(kpA, ssAB, corruptedCT, idA, idB, epoch)
	if err != nil {
		t.Fatalf("Finalize(bit-flipped ct) unexpected error: %v", err)
	}
	if pskCorrupted == pskA {
		t.Fatal("bit-flipped responder ciphertext produced identical PSK")
	}

	// Truncated ciphertext must return ErrInvalidCiphertext.
	if _, _, err := pqpsk.Respond(kpB, kpA.EncapsulationKey(), ctAB[:10], idB, idA, epoch); !errors.Is(err, pqpsk.ErrInvalidCiphertext) {
		t.Errorf("Respond(short ct) error = %v, want %v", err, pqpsk.ErrInvalidCiphertext)
	}
	if _, err := pqpsk.Finalize(kpA, ssAB, ctBA[:10], idA, idB, epoch); !errors.Is(err, pqpsk.ErrInvalidCiphertext) {
		t.Errorf("Finalize(short ct) error = %v, want %v", err, pqpsk.ErrInvalidCiphertext)
	}
}

func TestPQPSKErrorHandling(t *testing.T) {
	t.Parallel()

	kpA, err := pqpsk.GenerateKeyPair()
	if err != nil {
		t.Fatalf("GenerateKeyPair(A) error: %v", err)
	}
	kpB, err := pqpsk.GenerateKeyPair()
	if err != nil {
		t.Fatalf("GenerateKeyPair(B) error: %v", err)
	}
	idA := pqpsk.PeerIdentity{WGPublicKey: testWGKey(1), MLKEMCommitment: kpA.CommitmentSHA256()}
	idB := pqpsk.PeerIdentity{WGPublicKey: testWGKey(2), MLKEMCommitment: kpB.CommitmentSHA256()}
	ss, ct, err := pqpsk.Initiate(kpB.EncapsulationKey())
	if err != nil {
		t.Fatalf("Initiate() error: %v", err)
	}

	if _, _, err := pqpsk.Initiate(nil); !errors.Is(err, pqpsk.ErrNilEncapsulationKey) {
		t.Errorf("Initiate(nil) error = %v, want %v", err, pqpsk.ErrNilEncapsulationKey)
	}
	if _, _, err := pqpsk.Respond(nil, kpA.EncapsulationKey(), ct, idB, idA, 1); !errors.Is(err, pqpsk.ErrNilKeyPair) {
		t.Errorf("Respond(nil self) error = %v, want %v", err, pqpsk.ErrNilKeyPair)
	}
	if _, _, err := pqpsk.Respond(kpB, nil, ct, idB, idA, 1); !errors.Is(err, pqpsk.ErrNilEncapsulationKey) {
		t.Errorf("Respond(nil peerEK) error = %v, want %v", err, pqpsk.ErrNilEncapsulationKey)
	}
	if _, err := pqpsk.Finalize(nil, ss, ct, idA, idB, 1); !errors.Is(err, pqpsk.ErrNilKeyPair) {
		t.Errorf("Finalize(nil self) error = %v, want %v", err, pqpsk.ErrNilKeyPair)
	}
	if _, err := pqpsk.Finalize(kpA, ss[:10], ct, idA, idB, 1); !errors.Is(err, pqpsk.ErrInvalidSharedSecret) {
		t.Errorf("Finalize(short ss) error = %v, want %v", err, pqpsk.ErrInvalidSharedSecret)
	}
	if _, err := pqpsk.DerivePairwisePSK(idA, idB, ss[:10], ss, 1); !errors.Is(err, pqpsk.ErrInvalidSharedSecret) {
		t.Errorf("DerivePairwisePSK(short ssFromSelf) error = %v, want %v", err, pqpsk.ErrInvalidSharedSecret)
	}
	if _, err := pqpsk.DerivePairwisePSK(idA, idB, ss, ss[:10], 1); !errors.Is(err, pqpsk.ErrInvalidSharedSecret) {
		t.Errorf("DerivePairwisePSK(short ssFromPeer) error = %v, want %v", err, pqpsk.ErrInvalidSharedSecret)
	}
	if _, err := pqpsk.DerivePairwisePSK(idA, idA, ss, ss, 1); !errors.Is(err, pqpsk.ErrIdenticalPeers) {
		t.Errorf("DerivePairwisePSK(identical peers) error = %v, want %v", err, pqpsk.ErrIdenticalPeers)
	}
}

func TestGenerativePQPSKSymmetryAndIsolation(t *testing.T) {
	t.Parallel()

	seed := genSeed(t)
	rng := rand.New(rand.NewPCG(seed, seed^0x9e3779b97f4a7c15))

	fillRandom := func(dst []byte) {
		for i := range dst {
			dst[i] = byte(rng.Uint32())
		}
	}

	const numExchanges = 50
	seenPSKs := make(map[[pqpsk.PSKSize]byte]struct{}, numExchanges)

	for i := range numExchanges {
		var seedA, seedB [pqpsk.MLKEM1024SeedSize]byte
		fillRandom(seedA[:])
		fillRandom(seedB[:])

		kpA, err := pqpsk.NewKeyPairFromSeed(seedA[:])
		if err != nil {
			t.Fatalf("seed=%d iter=%d NewKeyPairFromSeed(A) error: %v", seed, i, err)
		}
		kpB, err := pqpsk.NewKeyPairFromSeed(seedB[:])
		if err != nil {
			t.Fatalf("seed=%d iter=%d NewKeyPairFromSeed(B) error: %v", seed, i, err)
		}

		var wgA, wgB [32]byte
		fillRandom(wgA[:])
		for {
			fillRandom(wgB[:])
			if wgA != wgB {
				break
			}
		}

		idA := pqpsk.PeerIdentity{WGPublicKey: wgA, MLKEMCommitment: kpA.CommitmentSHA256()}
		idB := pqpsk.PeerIdentity{WGPublicKey: wgB, MLKEMCommitment: kpB.CommitmentSHA256()}
		epoch := rng.Uint64()

		ekA, err := pqpsk.VerifyCommitment(kpA.EncapsulationKeyBytes(), idA.MLKEMCommitment)
		if err != nil {
			t.Fatalf("seed=%d iter=%d VerifyCommitment(A) error: %v", seed, i, err)
		}
		ekB, err := pqpsk.VerifyCommitment(kpB.EncapsulationKeyBytes(), idB.MLKEMCommitment)
		if err != nil {
			t.Fatalf("seed=%d iter=%d VerifyCommitment(B) error: %v", seed, i, err)
		}

		// Randomly pick which peer initiates to exercise both canonical orderings.
		var pskInit, pskResp [pqpsk.PSKSize]byte
		if rng.IntN(2) == 0 {
			ss, ct1, err := pqpsk.Initiate(ekB)
			if err != nil {
				t.Fatalf("seed=%d iter=%d Initiate(A->B) error: %v", seed, i, err)
			}
			ct2, pResp, err := pqpsk.Respond(kpB, ekA, ct1, idB, idA, epoch)
			if err != nil {
				t.Fatalf("seed=%d iter=%d Respond(B) error: %v", seed, i, err)
			}
			pInit, err := pqpsk.Finalize(kpA, ss, ct2, idA, idB, epoch)
			if err != nil {
				t.Fatalf("seed=%d iter=%d Finalize(A) error: %v", seed, i, err)
			}
			pskInit, pskResp = pInit, pResp

			// Verify epoch isolation and ciphertext corruption isolation.
			pOtherEpoch, err := pqpsk.Finalize(kpA, ss, ct2, idA, idB, epoch^1)
			if err != nil {
				t.Fatalf("seed=%d iter=%d Finalize(epoch^1) error: %v", seed, i, err)
			}
			if pOtherEpoch == pskInit {
				t.Fatalf("seed=%d iter=%d epoch isolation failed", seed, i)
			}
			ct2Bad := append([]byte(nil), ct2...)
			ct2Bad[rng.IntN(len(ct2Bad))] ^= byte(1 << uint(rng.IntN(8)))
			pCorrupt, err := pqpsk.Finalize(kpA, ss, ct2Bad, idA, idB, epoch)
			if err != nil {
				t.Fatalf("seed=%d iter=%d Finalize(corrupted ct) error: %v", seed, i, err)
			}
			if pCorrupt == pskInit {
				t.Fatalf("seed=%d iter=%d corrupted ciphertext produced identical PSK", seed, i)
			}
		} else {
			ss, ct1, err := pqpsk.Initiate(ekA)
			if err != nil {
				t.Fatalf("seed=%d iter=%d Initiate(B->A) error: %v", seed, i, err)
			}
			ct2, pResp, err := pqpsk.Respond(kpA, ekB, ct1, idA, idB, epoch)
			if err != nil {
				t.Fatalf("seed=%d iter=%d Respond(A) error: %v", seed, i, err)
			}
			pInit, err := pqpsk.Finalize(kpB, ss, ct2, idB, idA, epoch)
			if err != nil {
				t.Fatalf("seed=%d iter=%d Finalize(B) error: %v", seed, i, err)
			}
			pskInit, pskResp = pInit, pResp
		}

		if pskInit != pskResp {
			t.Fatalf("seed=%d iter=%d PSK mismatch: init=%x resp=%x", seed, i, pskInit, pskResp)
		}
		if pskInit == ([pqpsk.PSKSize]byte{}) {
			t.Fatalf("seed=%d iter=%d derived all-zero PSK", seed, i)
		}
		if _, dup := seenPSKs[pskInit]; dup {
			t.Fatalf("seed=%d iter=%d duplicate PSK across independent exchanges", seed, i)
		}
		seenPSKs[pskInit] = struct{}{}
	}
}

func FuzzPQPSKExchange(f *testing.F) {
	kpA, err := pqpsk.GenerateKeyPair()
	if err != nil {
		f.Fatalf("GenerateKeyPair(A) error: %v", err)
	}
	kpB, err := pqpsk.GenerateKeyPair()
	if err != nil {
		f.Fatalf("GenerateKeyPair(B) error: %v", err)
	}
	ss, ct, err := pqpsk.Initiate(kpB.EncapsulationKey())
	if err != nil {
		f.Fatalf("Initiate() error: %v", err)
	}
	commitA := kpA.CommitmentSHA256()
	f.Add(kpA.EncapsulationKeyBytes(), commitA[:], ct, ss, uint64(1))
	f.Add([]byte{}, []byte{}, []byte{}, []byte{}, uint64(0))
	f.Add(bytes.Repeat([]byte{0xff}, pqpsk.MLKEM1024PublicKeySize), make([]byte, 32), make([]byte, 100), make([]byte, 16), uint64(99))

	idA := pqpsk.PeerIdentity{WGPublicKey: testWGKey(1), MLKEMCommitment: kpA.CommitmentSHA256()}
	idB := pqpsk.PeerIdentity{WGPublicKey: testWGKey(2), MLKEMCommitment: kpB.CommitmentSHA256()}

	f.Fuzz(func(t *testing.T, ekBytes, commitBytes, ctBytes, ssBytes []byte, epoch uint64) {
		var expectedCommit [pqpsk.CommitmentSize]byte
		copy(expectedCommit[:], commitBytes)
		if ek, verifyErr := pqpsk.VerifyCommitment(ekBytes, expectedCommit); verifyErr == nil {
			sum := sha256.Sum256(ek.Bytes())
			if sum != expectedCommit {
				t.Fatalf("VerifyCommitment succeeded with mismatched SHA-256")
			}
		}

		// Exercise seed parsing, Respond, Finalize, and DerivePairwisePSK without panics.
		_, _ = pqpsk.NewKeyPairFromSeed(ssBytes) // Fuzzing arbitrary lengths; errors expected.
		_, _, _ = pqpsk.Respond(kpB, kpA.EncapsulationKey(), ctBytes, idB, idA, epoch)
		_, _ = pqpsk.Finalize(kpA, ssBytes, ctBytes, idA, idB, epoch)
		_, _ = pqpsk.DerivePairwisePSK(idA, idB, ssBytes, ssBytes, epoch)
	})
}
