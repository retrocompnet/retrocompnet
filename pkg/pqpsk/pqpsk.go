// Package pqpsk implements pure-stdlib pairwise post-quantum WireGuard
// PresharedKey (PSK) agreement using ML-KEM-1024 (FIPS 203) and HKDF-SHA-384
// (RFC 5869), bound to in-person SHA-256 ML-KEM encapsulation key commitments.
package pqpsk

import (
	"bytes"
	"crypto/hkdf"
	"crypto/mlkem"
	"crypto/sha256"
	"crypto/sha512"
	"crypto/subtle"
	"encoding/base64"
	"encoding/binary"
	"errors"
	"fmt"
)

const (
	// MLKEM1024PublicKeySize is the byte length of an ML-KEM-1024 encapsulation key.
	MLKEM1024PublicKeySize = mlkem.EncapsulationKeySize1024

	// MLKEM1024SeedSize is the byte length of an ML-KEM-1024 decapsulation seed.
	MLKEM1024SeedSize = mlkem.SeedSize

	// MLKEM1024CiphertextSize is the byte length of an ML-KEM-1024 ciphertext.
	MLKEM1024CiphertextSize = mlkem.CiphertextSize1024

	// PSKSize is the byte length of a WireGuard PresharedKey.
	PSKSize = 32

	// CommitmentSize is the byte length of a SHA-256 ML-KEM public key commitment.
	CommitmentSize = sha256.Size

	// DomainInfoPrefix is the HKDF info prefix domain-separating derived
	// pairwise WireGuard PresharedKeys.
	DomainInfoPrefix = "rcn-wg-psk-v1"

	identityDomainPrefix = "rcn-id-v1"
)

// Sentinel errors returned by package pqpsk.
var (
	ErrNilKeyPair          = errors.New("pqpsk: key pair is nil")
	ErrNilEncapsulationKey = errors.New("pqpsk: encapsulation key is nil")
	ErrInvalidSeedLength   = errors.New("pqpsk: seed must be 64 bytes")
	ErrInvalidPublicKey    = errors.New("pqpsk: invalid ML-KEM-1024 encapsulation key")
	ErrCommitmentMismatch  = errors.New("pqpsk: ML-KEM-1024 public key does not match SHA-256 commitment")
	ErrInvalidSharedSecret = errors.New("pqpsk: shared secret must be 32 bytes")
	ErrInvalidCiphertext   = errors.New("pqpsk: invalid ML-KEM-1024 ciphertext")
	ErrIdenticalPeers      = errors.New("pqpsk: self and peer WireGuard public keys must be distinct")
)

// KeyPair wraps an ML-KEM-1024 decapsulation key and exposes its seed,
// encapsulation key, and in-person SHA-256 commitment helpers.
// A KeyPair is immutable after construction and safe for concurrent use.
type KeyPair struct {
	dk *mlkem.DecapsulationKey1024
}

// PeerIdentity binds an Endpoint's WireGuard Curve25519 static public key and
// its in-person enrolled SHA-256 ML-KEM-1024 public key commitment.
type PeerIdentity struct {
	WGPublicKey     [32]byte
	MLKEMCommitment [CommitmentSize]byte
}

// GenerateKeyPair generates a fresh ML-KEM-1024 KeyPair from crypto/rand.
func GenerateKeyPair() (*KeyPair, error) {
	dk, err := mlkem.GenerateKey1024()
	if err != nil {
		return nil, fmt.Errorf("generate ML-KEM-1024 key pair: %w", err)
	}
	return &KeyPair{dk: dk}, nil
}

// NewKeyPairFromSeed reconstructs an ML-KEM-1024 KeyPair from its 64-byte seed.
func NewKeyPairFromSeed(seed []byte) (*KeyPair, error) {
	if len(seed) != MLKEM1024SeedSize {
		return nil, fmt.Errorf("%w: got %d bytes", ErrInvalidSeedLength, len(seed))
	}
	dk, err := mlkem.NewDecapsulationKey1024(seed)
	if err != nil {
		return nil, fmt.Errorf("expand ML-KEM-1024 seed: %w", err)
	}
	return &KeyPair{dk: dk}, nil
}

// Seed returns the 64-byte secret decapsulation seed in FIPS 203 "d || z" form.
func (k *KeyPair) Seed() [MLKEM1024SeedSize]byte {
	var out [MLKEM1024SeedSize]byte
	dkBytes := k.dk.Bytes()
	defer clear(dkBytes)
	copy(out[:], dkBytes)
	return out
}

// EncapsulationKey returns the ML-KEM-1024 public encapsulation key.
func (k *KeyPair) EncapsulationKey() *mlkem.EncapsulationKey1024 {
	return k.dk.EncapsulationKey()
}

// EncapsulationKeyBytes returns a fresh 1,568-byte slice encoding the
// ML-KEM-1024 encapsulation key.
func (k *KeyPair) EncapsulationKeyBytes() []byte {
	return k.dk.EncapsulationKey().Bytes()
}

// CommitmentSHA256 returns SHA-256(EncapsulationKeyBytes()), the 32-byte
// commitment enrolled in person at the NOC.
func (k *KeyPair) CommitmentSHA256() [CommitmentSize]byte {
	return sha256.Sum256(k.dk.EncapsulationKey().Bytes())
}

// FingerprintBase64 returns the 44-character standard base64 encoding of
// CommitmentSHA256 for human verification and NOC carbon-paper/QR enrollment.
func (k *KeyPair) FingerprintBase64() string {
	sum := k.CommitmentSHA256()
	return base64.StdEncoding.EncodeToString(sum[:])
}

// IdentityCommitment returns SHA-256("rcn-id-v1\x00" || wgPub || ek.Bytes()),
// cryptographically binding the Endpoint's WireGuard public key to its
// ML-KEM-1024 encapsulation key.
func (k *KeyPair) IdentityCommitment(wgPub [32]byte) [CommitmentSize]byte {
	h := sha256.New()
	_, _ = h.Write([]byte(identityDomainPrefix)) // hash.Hash.Write never fails.
	_, _ = h.Write([]byte{0x00})                 // hash.Hash.Write never fails.
	_, _ = h.Write(wgPub[:])                     // hash.Hash.Write never fails.
	_, _ = h.Write(k.EncapsulationKeyBytes())    // hash.Hash.Write never fails.
	var out [CommitmentSize]byte
	copy(out[:], h.Sum(nil))
	return out
}

// VerifyCommitment parses ekBytes as an ML-KEM-1024 encapsulation key and
// verifies in constant time that SHA-256(ekBytes) equals expectedSHA256.
func VerifyCommitment(ekBytes []byte, expectedSHA256 [CommitmentSize]byte) (*mlkem.EncapsulationKey1024, error) {
	if len(ekBytes) != MLKEM1024PublicKeySize {
		return nil, fmt.Errorf("%w: got %d bytes", ErrInvalidPublicKey, len(ekBytes))
	}
	ek, err := mlkem.NewEncapsulationKey1024(ekBytes)
	if err != nil {
		return nil, fmt.Errorf("%w: %v", ErrInvalidPublicKey, err)
	}
	sum := sha256.Sum256(ekBytes)
	if subtle.ConstantTimeCompare(sum[:], expectedSHA256[:]) != 1 {
		return nil, ErrCommitmentMismatch
	}
	return ek, nil
}

// Initiate starts a 2-message mutual ML-KEM-1024 pairwise PSK exchange by
// encapsulating a fresh shared secret to peerEK.
func Initiate(peerEK *mlkem.EncapsulationKey1024) (sharedSecret []byte, ciphertext []byte, err error) {
	if peerEK == nil {
		return nil, nil, ErrNilEncapsulationKey
	}
	ss, ct := peerEK.Encapsulate()
	return ss, ct, nil
}

// Respond handles an initiator's ML-KEM-1024 ciphertext by decapsulating it
// with self, encapsulating a fresh secret back to peerEK, and deriving the
// 32-byte pairwise WireGuard PresharedKey bound to (selfID, peerID, epoch).
func Respond(
	self *KeyPair,
	peerEK *mlkem.EncapsulationKey1024,
	initiatorCT []byte,
	selfID, peerID PeerIdentity,
	epoch uint64,
) (responderCT []byte, psk [PSKSize]byte, err error) {
	if self == nil || self.dk == nil {
		return nil, [PSKSize]byte{}, ErrNilKeyPair
	}
	if peerEK == nil {
		return nil, [PSKSize]byte{}, ErrNilEncapsulationKey
	}
	if len(initiatorCT) != MLKEM1024CiphertextSize {
		return nil, [PSKSize]byte{}, fmt.Errorf("%w: got %d bytes", ErrInvalidCiphertext, len(initiatorCT))
	}
	ssFromPeer, err := self.dk.Decapsulate(initiatorCT)
	if err != nil {
		return nil, [PSKSize]byte{}, fmt.Errorf("%w: %v", ErrInvalidCiphertext, err)
	}
	defer clear(ssFromPeer)
	ssToPeer, ct := peerEK.Encapsulate()
	defer clear(ssToPeer)
	psk, err = DerivePairwisePSK(selfID, peerID, ssToPeer, ssFromPeer, epoch)
	if err != nil {
		return nil, [PSKSize]byte{}, err
	}
	return ct, psk, nil
}

// Finalize completes a 2-message mutual ML-KEM-1024 pairwise PSK exchange on
// the initiator by decapsulating responderCT with self and deriving the
// 32-byte pairwise WireGuard PresharedKey bound to (selfID, peerID, epoch).
func Finalize(
	self *KeyPair,
	initiatorSS []byte,
	responderCT []byte,
	selfID, peerID PeerIdentity,
	epoch uint64,
) (psk [PSKSize]byte, err error) {
	if self == nil || self.dk == nil {
		return [PSKSize]byte{}, ErrNilKeyPair
	}
	if len(initiatorSS) != mlkem.SharedKeySize {
		return [PSKSize]byte{}, fmt.Errorf("%w: got %d bytes", ErrInvalidSharedSecret, len(initiatorSS))
	}
	if len(responderCT) != MLKEM1024CiphertextSize {
		return [PSKSize]byte{}, fmt.Errorf("%w: got %d bytes", ErrInvalidCiphertext, len(responderCT))
	}
	ssFromPeer, err := self.dk.Decapsulate(responderCT)
	if err != nil {
		return [PSKSize]byte{}, fmt.Errorf("%w: %v", ErrInvalidCiphertext, err)
	}
	defer clear(ssFromPeer)
	return DerivePairwisePSK(selfID, peerID, initiatorSS, ssFromPeer, epoch)
}

// DerivePairwisePSK derives a symmetric 32-byte WireGuard PresharedKey from
// both directions' ML-KEM-1024 shared secrets using HKDF-SHA-384.
//
// Peers are canonically ordered by bytes.Compare(WGPublicKey) so both peers
// supply the identical IKM (ss_low_to_high || ss_high_to_low) and domain-bound
// info ("rcn-wg-psk-v1\x00" || wgLow || wgHigh || commitLow || commitHigh ||
// bigEndian(epoch)), regardless of which peer initiated the exchange.
func DerivePairwisePSK(
	selfID, peerID PeerIdentity,
	ssFromSelfToPeer, ssFromPeerToSelf []byte,
	epoch uint64,
) ([PSKSize]byte, error) {
	if len(ssFromSelfToPeer) != mlkem.SharedKeySize {
		return [PSKSize]byte{}, fmt.Errorf("%w: self-to-peer got %d bytes", ErrInvalidSharedSecret, len(ssFromSelfToPeer))
	}
	if len(ssFromPeerToSelf) != mlkem.SharedKeySize {
		return [PSKSize]byte{}, fmt.Errorf("%w: peer-to-self got %d bytes", ErrInvalidSharedSecret, len(ssFromPeerToSelf))
	}

	var lowID, highID PeerIdentity
	var ssLowToHigh, ssHighToLow []byte
	switch bytes.Compare(selfID.WGPublicKey[:], peerID.WGPublicKey[:]) {
	case 0:
		return [PSKSize]byte{}, ErrIdenticalPeers
	case -1:
		lowID, highID = selfID, peerID
		ssLowToHigh, ssHighToLow = ssFromSelfToPeer, ssFromPeerToSelf
	default:
		lowID, highID = peerID, selfID
		ssLowToHigh, ssHighToLow = ssFromPeerToSelf, ssFromSelfToPeer
	}

	var ikm [2 * mlkem.SharedKeySize]byte
	defer clear(ikm[:])
	copy(ikm[:mlkem.SharedKeySize], ssLowToHigh)
	copy(ikm[mlkem.SharedKeySize:], ssHighToLow)

	info := make([]byte, 0, len(DomainInfoPrefix)+1+len(lowID.WGPublicKey)+len(highID.WGPublicKey)+len(lowID.MLKEMCommitment)+len(highID.MLKEMCommitment)+8)
	info = append(info, DomainInfoPrefix...)
	info = append(info, 0x00)
	info = append(info, lowID.WGPublicKey[:]...)
	info = append(info, highID.WGPublicKey[:]...)
	info = append(info, lowID.MLKEMCommitment[:]...)
	info = append(info, highID.MLKEMCommitment[:]...)
	info = binary.BigEndian.AppendUint64(info, epoch)

	derived, err := hkdf.Key(sha512.New384, ikm[:], nil, string(info), PSKSize)
	if err != nil {
		return [PSKSize]byte{}, fmt.Errorf("derive pairwise PSK: %w", err)
	}
	defer clear(derived)
	var psk [PSKSize]byte
	copy(psk[:], derived)
	return psk, nil
}
