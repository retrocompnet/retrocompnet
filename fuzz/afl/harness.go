//go:build !seedgen

package main

/*
#cgo linux CFLAGS: -D_GNU_SOURCE
#include <stddef.h>
#include <stdint.h>
#include <stdlib.h>
#include <sys/mman.h>
#include <unistd.h>

static inline int rcn_create_memfd(void) {
#if defined(__linux__) && defined(MFD_CLOEXEC)
	return memfd_create("rcn_fuzz_keyfile", MFD_CLOEXEC);
#else
	return -1;
#endif
}
*/
import "C"

import (
	"bytes"
	"crypto/elliptic"
	"crypto/mldsa"
	"encoding/binary"
	"errors"
	"fmt"
	"math"
	"math/big"
	"net/netip"
	"os"
	"path/filepath"
	"runtime/debug"
	"syscall"
	"time"
	"unsafe"

	"google.golang.org/protobuf/proto"

	rcnpb "retrocomp.network/librcn-api"
	"retrocomp.network/pkg/keytable"
)

var (
	fuzzSigner        *keytable.SignerV1
	fuzzVerifier      *keytable.Verifier
	fuzzSampleKT      *rcnpb.KeyTable
	fuzzKeyFileFD     int = -1
	keyFileScratchDir string
	fuzzKeyFilePath   string
	fuzzKeyRTPath     string
)

func initKeyFileScratch() {
	var scratchDir string
	if info, err := os.Stat("/dev/shm"); err == nil && info.IsDir() {
		// Prefer a private 0700 directory in tmpfs /dev/shm for zero-disk-I/O
		// round-trip tests without predictable filenames.
		if dir, err := os.MkdirTemp("/dev/shm", "rcn-afl-*"); err == nil {
			scratchDir = dir
		}
	}
	if scratchDir == "" {
		dir, err := os.MkdirTemp(os.TempDir(), "rcn-afl-*")
		if err != nil {
			panic(fmt.Sprintf("create private AFL scratch directory: %v", err))
		}
		scratchDir = dir
	}
	if err := os.Chmod(scratchDir, 0o700); err != nil {
		_ = os.RemoveAll(scratchDir)
		panic(fmt.Sprintf("chmod private AFL scratch directory %q: %v", scratchDir, err))
	}

	keyFileScratchDir = scratchDir
	fuzzKeyRTPath = filepath.Join(scratchDir, "keyrt.json")

	if fd := int(C.rcn_create_memfd()); fd >= 0 {
		fuzzKeyFileFD = fd
		fuzzKeyFilePath = fmt.Sprintf("/proc/self/fd/%d", fd)
		return
	}
	fuzzKeyFilePath = filepath.Join(scratchDir, "keyin.json")
}

func writeFuzzKeyFileInput(raw []byte) error {
	if fuzzKeyFileFD >= 0 {
		if err := syscall.Ftruncate(fuzzKeyFileFD, 0); err != nil {
			return err
		}
		off := 0
		for off < len(raw) {
			n, err := syscall.Pwrite(fuzzKeyFileFD, raw[off:], int64(off))
			if err != nil {
				if errors.Is(err, syscall.EINTR) {
					continue
				}
				return err
			}
			off += n
		}
		return nil
	}
	return os.WriteFile(fuzzKeyFilePath, raw, 0o600)
}

func init() {
	fuzzSigner, fuzzVerifier = newFuzzAuthority()

	// Warm up one-time protobuf descriptor/reflection and crypto sync.Once
	// initialization before AFL++ calibration begins, so AFL++ does not mark
	// lazy-init blocks as unstable coverage bytes.
	sampleWGKey := make([]byte, keytable.WGKeySize)
	sampleWGKey[0] = 9 // canonical X25519 basepoint (non-low-order)
	fuzzSampleKT = &rcnpb.KeyTable{
		Epoch:         fuzzLastSeenEpoch + 1,
		IssuedAtUnix:  fuzzFixedNowUnix,
		ExpiresAtUnix: fuzzFixedNowUnix + 60,
		SuiteVersion:  rcnpb.CryptoSuiteVersion_CRYPTO_SUITE_VERSION_V1,
		Peers: []*rcnpb.PeerRecord{
			{
				NodeId:      1,
				WgPublicKey: sampleWGKey,
				MgmtIp:      &rcnpb.Ipv4Address{Address: keytable.IPv4(10, 253, 0, 1)},
				ClientIps:   []*rcnpb.Ipv4Address{{Address: keytable.IPv4(10, 128, 0, 1)}},
				UnderlayEndpoints: []*rcnpb.UnderlayEndpoint{
					{Host: "127.0.0.1", Port: 51820},
				},
				RelayRegion: "warmup",
			},
		},
	}
	marshalOpts := proto.MarshalOptions{Deterministic: true}
	if b, err := marshalOpts.Marshal(fuzzSampleKT); err == nil {
		var dst rcnpb.KeyTable
		_ = proto.Unmarshal(b, &dst)
		_ = keytable.ValidateKeyTable(&dst)
		_, _ = keytable.BuildIndex(&dst)
	}
	if skt, err := fuzzSigner.SignKeyTable(fuzzSampleKT); err == nil {
		if b, err := marshalOpts.Marshal(skt); err == nil {
			var dst rcnpb.SignedKeyTable
			_ = proto.Unmarshal(b, &dst)
			_, _ = fuzzVerifier.VerifySignedKeyTable(&dst, time.Unix(fuzzFixedNowUnix, 0), fuzzLastSeenEpoch)
		}
	}
}

func main() {}

//export RCNFuzzInit
func RCNFuzzInit() {}

//export RCNFuzzInitKeyFile
func RCNFuzzInitKeyFile() {
	if fuzzKeyFilePath != "" {
		return
	}
	initKeyFileScratch()

	// Warm up keyfile JSON/PEM/x509/ML-DSA paths before AFL++ calibration.
	if err := keytable.SaveSignerV1(fuzzKeyRTPath, fuzzSigner); err == nil {
		_, _ = keytable.LoadSignerV1(fuzzKeyRTPath)
		_ = os.Remove(fuzzKeyRTPath)
	}
	if err := keytable.SavePublicKeyV1(fuzzKeyRTPath, fuzzSigner.PublicKeyV1()); err == nil {
		_, _ = keytable.LoadPublicKeyV1(fuzzKeyRTPath)
		_ = os.Remove(fuzzKeyRTPath)
	}
}

//export RCNFuzzCleanupKeyFile
func RCNFuzzCleanupKeyFile() {
	if fuzzKeyFileFD >= 0 {
		_ = syscall.Close(fuzzKeyFileFD)
		fuzzKeyFileFD = -1
	}
	if keyFileScratchDir != "" {
		_ = os.RemoveAll(keyFileScratchDir)
		keyFileScratchDir = ""
	}
	fuzzKeyFilePath = ""
	fuzzKeyRTPath = ""
}

func abortOnPanic() {
	if r := recover(); r != nil {
		fmt.Fprintf(os.Stderr, "RCN AFL++ FUZZ INVARIANT VIOLATION: %v\n%s\n", r, debug.Stack())
		C.abort()
	}
}

func copyInput(data *C.uint8_t, size C.size_t) []byte {
	if data == nil || size == 0 {
		return nil
	}
	src := unsafe.Slice((*byte)(unsafe.Pointer(data)), int(size))
	out := make([]byte, len(src))
	copy(out, src)
	return out
}

func u32ToAddr(ip uint32) netip.Addr {
	return netip.AddrFrom4([4]byte{
		byte(ip >> 24),
		byte(ip >> 16),
		byte(ip >> 8),
		byte(ip),
	})
}

func checkSubnetDisjointness(ip uint32) {
	isSvc := keytable.IsServiceIP(ip)
	isMgmt := keytable.IsMgmtIP(ip)
	isClient := keytable.IsClientIP(ip)

	addr := u32ToAddr(ip)
	if isSvc != keytable.ServiceSubnet.Contains(addr) {
		panic(fmt.Sprintf("IsServiceIP(%s) = %v, ServiceSubnet.Contains = %v", keytable.FormatIPv4(ip), isSvc, !isSvc))
	}
	if isMgmt != keytable.MgmtSubnet.Contains(addr) {
		panic(fmt.Sprintf("IsMgmtIP(%s) = %v, MgmtSubnet.Contains = %v", keytable.FormatIPv4(ip), isMgmt, !isMgmt))
	}
	if isClient != keytable.ClientSubnet.Contains(addr) {
		panic(fmt.Sprintf("IsClientIP(%s) = %v, ClientSubnet.Contains = %v", keytable.FormatIPv4(ip), isClient, !isClient))
	}

	count := 0
	if isSvc {
		count++
	}
	if isMgmt {
		count++
	}
	if isClient {
		count++
	}
	if count > 1 {
		panic(fmt.Sprintf("overlay subnets overlap at %s (svc=%v mgmt=%v client=%v)", keytable.FormatIPv4(ip), isSvc, isMgmt, isClient))
	}
}

func checkTTLAndSubnetInvariants(raw []byte) {
	if len(raw) == 0 {
		return
	}

	// Derive fuzzed IP, TTL health counters, and bucket index directly from raw bytes.
	var buf [32]byte
	copy(buf[:], raw)

	ip := binary.BigEndian.Uint32(buf[0:4])
	checkSubnetDisjointness(ip)

	pktCount := binary.LittleEndian.Uint64(buf[4:12])
	pingsOK := binary.LittleEndian.Uint64(buf[12:20])
	pingsTotal := binary.LittleEndian.Uint64(buf[20:28])
	bucketIdx := int(int32(binary.LittleEndian.Uint32(buf[28:32])))

	healthy := keytable.PeriodHealthy(pktCount, pingsOK, pingsTotal)
	if pktCount == 0 || pingsTotal == 0 {
		if healthy {
			panic(fmt.Sprintf("PeriodHealthy(%d, %d, %d) = true, want false", pktCount, pingsOK, pingsTotal))
		}
	} else {
		lhs := new(big.Int).Mul(big.NewInt(2), new(big.Int).SetUint64(pingsOK))
		rhs := new(big.Int).SetUint64(pingsTotal)
		wantHealthy := lhs.Cmp(rhs) >= 0
		if healthy != wantHealthy {
			panic(fmt.Sprintf("PeriodHealthy(%d, %d, %d) = %v, want %v", pktCount, pingsOK, pingsTotal, healthy, wantHealthy))
		}
	}

	nextH, keepH := keytable.StepTTL(bucketIdx, true)
	nextU, keepU := keytable.StepTTL(bucketIdx, false)

	if nextH < 0 || nextH > keytable.MaxTTLBucketIdx {
		panic(fmt.Sprintf("StepTTL(%d, true) nextIdx=%d out of [0,%d]", bucketIdx, nextH, keytable.MaxTTLBucketIdx))
	}
	if !keepH {
		panic(fmt.Sprintf("StepTTL(%d, true) returned keep=false", bucketIdx))
	}
	if nextU < 0 || nextU > keytable.MaxTTLBucketIdx {
		panic(fmt.Sprintf("StepTTL(%d, false) nextIdx=%d out of [0,%d]", bucketIdx, nextU, keytable.MaxTTLBucketIdx))
	}
	if bucketIdx <= 0 && (nextU != 0 || keepU) {
		panic(fmt.Sprintf("StepTTL(%d, false) = (%d, %v), want (0, false)", bucketIdx, nextU, keepU))
	}
	if bucketIdx > 0 && !keepU {
		panic(fmt.Sprintf("StepTTL(%d, false) returned keep=false for positive bucket", bucketIdx))
	}
	if nextH < nextU {
		panic(fmt.Sprintf("StepTTL monotonicity violated for bucket %d: healthy=%d < unhealthy=%d", bucketIdx, nextH, nextU))
	}
}

// checkKeyTableInvariants asserts all WF_KeyTable, Index bijection, subnet
// disjointness, and deterministic serialization invariants on a KeyTable that
// passed ValidateKeyTable.
func checkKeyTableInvariants(kt *rcnpb.KeyTable) {
	if kt == nil {
		panic("validated KeyTable is nil")
	}
	if kt.ExpiresAtUnix < kt.IssuedAtUnix {
		panic(fmt.Sprintf("validated KeyTable has invalid lease: issued=%d expires=%d", kt.IssuedAtUnix, kt.ExpiresAtUnix))
	}

	idx, err := keytable.BuildIndex(kt)
	if err != nil {
		panic(fmt.Sprintf("BuildIndex failed after ValidateKeyTable succeeded: %v", err))
	}
	if idx == nil {
		panic("BuildIndex returned nil Index with nil error")
	}

	seenNodes := make(map[uint64]struct{}, len(kt.Peers))
	seenKeys := make(map[[keytable.WGKeySize]byte]struct{}, len(kt.Peers))
	seenIPs := make(map[uint32]uint64, len(kt.Peers))

	for i, p := range kt.Peers {
		if p == nil {
			panic(fmt.Sprintf("validated KeyTable has nil peer at index %d", i))
		}
		if err := keytable.ValidatePeerRecord(p); err != nil {
			panic(fmt.Sprintf("ValidatePeerRecord failed on peer %d inside valid KeyTable: %v", p.NodeId, err))
		}
		if p.NodeId == 0 {
			panic("validated peer has zero node_id")
		}
		if _, dup := seenNodes[p.NodeId]; dup {
			panic(fmt.Sprintf("duplicate node_id %d passed ValidateKeyTable", p.NodeId))
		}
		seenNodes[p.NodeId] = struct{}{}

		if len(p.WgPublicKey) != keytable.WGKeySize {
			panic(fmt.Sprintf("invalid wg_public_key length %d passed ValidateKeyTable", len(p.WgPublicKey)))
		}
		var pk [keytable.WGKeySize]byte
		copy(pk[:], p.WgPublicKey)
		if _, dup := seenKeys[pk]; dup {
			panic(fmt.Sprintf("duplicate wg_public_key for node %d passed ValidateKeyTable", p.NodeId))
		}
		seenKeys[pk] = struct{}{}

		if got, ok := idx.ByNode(p.NodeId); !ok || got != p {
			panic(fmt.Sprintf("Index.ByNode(%d) mismatch: ok=%v", p.NodeId, ok))
		}
		if got, ok := idx.ByKey(pk); !ok || got != p {
			panic(fmt.Sprintf("Index.ByKey(node=%d) mismatch: ok=%v", p.NodeId, ok))
		}

		if p.MgmtIp == nil || !keytable.IsMgmtIP(p.MgmtIp.Address) {
			panic(fmt.Sprintf("peer %d mgmt_ip invalid after ValidateKeyTable", p.NodeId))
		}
		checkSubnetDisjointness(p.MgmtIp.Address)
		if owner, dup := seenIPs[p.MgmtIp.Address]; dup {
			panic(fmt.Sprintf("mgmt_ip %s shared by nodes %d and %d", keytable.FormatIPv4(p.MgmtIp.Address), owner, p.NodeId))
		}
		seenIPs[p.MgmtIp.Address] = p.NodeId
		if got, ok := idx.ByIP(p.MgmtIp.Address); !ok || got != p {
			panic(fmt.Sprintf("Index.ByIP(mgmt %s) mismatch for node %d", keytable.FormatIPv4(p.MgmtIp.Address), p.NodeId))
		}

		for _, cip := range p.ClientIps {
			if cip == nil || !keytable.IsClientIP(cip.Address) {
				panic(fmt.Sprintf("peer %d client_ip invalid after ValidateKeyTable", p.NodeId))
			}
			checkSubnetDisjointness(cip.Address)
			if owner, dup := seenIPs[cip.Address]; dup {
				panic(fmt.Sprintf("client_ip %s shared by nodes %d and %d", keytable.FormatIPv4(cip.Address), owner, p.NodeId))
			}
			seenIPs[cip.Address] = p.NodeId
			if got, ok := idx.ByIP(cip.Address); !ok || got != p {
				panic(fmt.Sprintf("Index.ByIP(client %s) mismatch for node %d", keytable.FormatIPv4(cip.Address), p.NodeId))
			}
		}
	}

	// Non-member lookups must never hit.
	if _, ok := idx.ByNode(0); ok {
		panic("Index.ByNode(0) returned true on valid KeyTable")
	}
	if _, ok := idx.ByIP(keytable.RPCServerIP); ok {
		panic("Index.ByIP(RPCServerIP) returned true on valid KeyTable")
	}
	if _, ok := idx.ByIP(keytable.DNSServerIP); ok {
		panic("Index.ByIP(DNSServerIP) returned true on valid KeyTable")
	}

	// Deterministic re-marshal round-trip must preserve validity.
	wire, err := proto.MarshalOptions{Deterministic: true}.Marshal(kt)
	if err != nil {
		panic(fmt.Sprintf("deterministic marshal failed on valid KeyTable: %v", err))
	}
	roundTrip := &rcnpb.KeyTable{}
	if err := proto.Unmarshal(wire, roundTrip); err != nil {
		panic(fmt.Sprintf("unmarshal of deterministically marshaled KeyTable failed: %v", err))
	}
	if err := keytable.ValidateKeyTable(roundTrip); err != nil {
		panic(fmt.Sprintf("ValidateKeyTable failed after deterministic round-trip: %v", err))
	}
}

//export RCNFuzzValidateKeyTable
func RCNFuzzValidateKeyTable(data *C.uint8_t, size C.size_t) {
	defer abortOnPanic()

	raw := copyInput(data, size)
	checkTTLAndSubnetInvariants(raw)

	kt := &rcnpb.KeyTable{}
	if err := proto.Unmarshal(raw, kt); err != nil {
		return
	}

	err := keytable.ValidateKeyTable(kt)
	if err == nil {
		checkKeyTableInvariants(kt)
		return
	}

	// BuildIndex MUST fail whenever ValidateKeyTable rejects kt.
	if idx, idxErr := keytable.BuildIndex(kt); idxErr == nil || idx != nil {
		panic(fmt.Sprintf("BuildIndex succeeded after ValidateKeyTable failed with %v", err))
	}
	// Exercise per-peer validation paths even on invalid tables.
	for _, p := range kt.Peers {
		_ = keytable.ValidatePeerRecord(p)
	}
}

//export RCNFuzzVerifySignedKeyTable
func RCNFuzzVerifySignedKeyTable(data *C.uint8_t, size C.size_t) {
	defer abortOnPanic()

	raw := copyInput(data, size)
	checkTTLAndSubnetInvariants(raw)

	skt := &rcnpb.SignedKeyTable{}
	if err := proto.Unmarshal(raw, skt); err != nil {
		return
	}

	now := time.Unix(fuzzFixedNowUnix, 0)
	kt, err := fuzzVerifier.VerifySignedKeyTable(skt, now, fuzzLastSeenEpoch)
	if err == nil {
		// Fail-closed postconditions of VerifySignedKeyTable.
		if kt == nil {
			panic("VerifySignedKeyTable returned nil KeyTable with nil error")
		}
		if skt.SuiteVersion != rcnpb.CryptoSuiteVersion_CRYPTO_SUITE_VERSION_V1 {
			panic(fmt.Sprintf("VerifySignedKeyTable accepted non-V1 suite %v", skt.SuiteVersion))
		}
		if kt.SuiteVersion != skt.SuiteVersion {
			panic(fmt.Sprintf("VerifySignedKeyTable accepted suite mismatch: env=%v inner=%v", skt.SuiteVersion, kt.SuiteVersion))
		}
		if len(skt.Signatures) != 2 {
			panic(fmt.Sprintf("VerifySignedKeyTable accepted %d signatures for V1", len(skt.Signatures)))
		}
		if kt.Epoch <= fuzzLastSeenEpoch {
			panic(fmt.Sprintf("VerifySignedKeyTable accepted epoch rollback: %d <= %d", kt.Epoch, fuzzLastSeenEpoch))
		}
		if fuzzFixedNowUnix > kt.ExpiresAtUnix {
			panic(fmt.Sprintf("VerifySignedKeyTable accepted expired lease: now=%d expires=%d", fuzzFixedNowUnix, kt.ExpiresAtUnix))
		}

		checkKeyTableInvariants(kt)

		// Rollback protection: re-verifying with lastSeenEpoch == kt.Epoch MUST fail.
		if _, rbErr := fuzzVerifier.VerifySignedKeyTable(skt, now, kt.Epoch); !errors.Is(rbErr, keytable.ErrEpochRollback) {
			panic(fmt.Sprintf("VerifySignedKeyTable failed to reject epoch replay %d: err=%v", kt.Epoch, rbErr))
		}

		// Lease expiry fail-closed check: 1 second past ExpiresAtUnix MUST fail.
		if kt.ExpiresAtUnix < math.MaxInt64 {
			if _, expErr := fuzzVerifier.VerifySignedKeyTable(skt, time.Unix(kt.ExpiresAtUnix+1, 0), fuzzLastSeenEpoch); !errors.Is(expErr, keytable.ErrLeaseExpired) {
				panic(fmt.Sprintf("VerifySignedKeyTable failed to reject expired lease at %d: err=%v", kt.ExpiresAtUnix+1, expErr))
			}
		}
		return
	}

	// Even when envelope verification fails, exercise inner payload consistency
	// checks so AFL++ gets coverage across KeyTable validation branches as well.
	if len(skt.CanonicalPayload) > 0 {
		inner := &rcnpb.KeyTable{}
		if proto.Unmarshal(skt.CanonicalPayload, inner) == nil {
			if valErr := keytable.ValidateKeyTable(inner); valErr == nil {
				checkKeyTableInvariants(inner)
			} else if idx, idxErr := keytable.BuildIndex(inner); idxErr == nil || idx != nil {
				panic(fmt.Sprintf("BuildIndex succeeded on invalid inner payload after ValidateKeyTable failed: %v", valErr))
			}
		}
	}
}

//export RCNFuzzKeyFile
func RCNFuzzKeyFile(data *C.uint8_t, size C.size_t) {
	defer abortOnPanic()

	if fuzzKeyFilePath == "" {
		RCNFuzzInitKeyFile()
	}

	raw := copyInput(data, size)
	if err := writeFuzzKeyFileInput(raw); err != nil {
		panic(fmt.Sprintf("write fuzz keyfile input: %v", err))
	}
	if fuzzKeyFileFD < 0 {
		defer os.Remove(fuzzKeyFilePath)
	}

	if signer, err := keytable.LoadSignerV1(fuzzKeyFilePath); err == nil {
		if signer == nil {
			panic("LoadSignerV1 returned nil signer with nil error")
		}
		if signer.KeyID() == "" {
			panic("LoadSignerV1 returned empty KeyID")
		}
		pk := signer.PublicKeyV1()
		if pk == nil || pk.KeyID != signer.KeyID() {
			panic(fmt.Sprintf("SignerV1.PublicKeyV1 returned invalid KeyID: got %+v, want %q", pk, signer.KeyID()))
		}
		if pk.ECDSA == nil || pk.ECDSA.Curve != elliptic.P384() {
			panic(fmt.Sprintf("LoadSignerV1 returned non-P384 ECDSA key: %+v", pk.ECDSA))
		}
		if pk.MLDSA == nil || pk.MLDSA.Parameters() != mldsa.MLDSA65() {
			panic(fmt.Sprintf("LoadSignerV1 returned non-ML-DSA-65 key: %+v", pk.MLDSA))
		}

		v, err := keytable.NewVerifier(rcnpb.CryptoSuiteVersion_CRYPTO_SUITE_VERSION_V1, pk)
		if err != nil {
			panic(fmt.Sprintf("NewVerifier rejected PublicKeyV1 from LoadSignerV1: %v", err))
		}
		skt, err := signer.SignKeyTable(fuzzSampleKT)
		if err != nil {
			panic(fmt.Sprintf("SignKeyTable failed on signer loaded by LoadSignerV1: %v", err))
		}
		kt, err := v.VerifySignedKeyTable(skt, time.Unix(fuzzFixedNowUnix, 0), fuzzLastSeenEpoch)
		if err != nil {
			panic(fmt.Sprintf("VerifySignedKeyTable failed on signature from LoadSignerV1 signer: %v", err))
		}
		if kt == nil || kt.Epoch != fuzzSampleKT.Epoch {
			panic(fmt.Sprintf("VerifySignedKeyTable returned unexpected KeyTable: %+v", kt))
		}
	}

	if pk, err := keytable.LoadPublicKeyV1(fuzzKeyFilePath); err == nil {
		if pk == nil {
			panic("LoadPublicKeyV1 returned nil PublicKeyV1 with nil error")
		}
		if pk.KeyID == "" {
			panic("LoadPublicKeyV1 returned empty KeyID")
		}
		if pk.ECDSA == nil || pk.ECDSA.Curve != elliptic.P384() {
			panic(fmt.Sprintf("LoadPublicKeyV1 returned non-P384 ECDSA key: %+v", pk.ECDSA))
		}
		if pk.MLDSA == nil || pk.MLDSA.Parameters() != mldsa.MLDSA65() {
			panic(fmt.Sprintf("LoadPublicKeyV1 returned non-ML-DSA-65 key: %+v", pk.MLDSA))
		}

		if _, err := keytable.NewVerifier(rcnpb.CryptoSuiteVersion_CRYPTO_SUITE_VERSION_V1, pk); err != nil {
			panic(fmt.Sprintf("NewVerifier rejected PublicKeyV1 from LoadPublicKeyV1: %v", err))
		}

		defer os.Remove(fuzzKeyRTPath)
		if err := keytable.SavePublicKeyV1(fuzzKeyRTPath, pk); err != nil {
			panic(fmt.Sprintf("SavePublicKeyV1 failed on key loaded by LoadPublicKeyV1: %v", err))
		}
		pk2, err := keytable.LoadPublicKeyV1(fuzzKeyRTPath)
		if err != nil {
			panic(fmt.Sprintf("LoadPublicKeyV1 failed after SavePublicKeyV1 round-trip: %v", err))
		}
		if pk2.KeyID != pk.KeyID {
			panic(fmt.Sprintf("SavePublicKeyV1/LoadPublicKeyV1 round-trip KeyID mismatch: got %q, want %q", pk2.KeyID, pk.KeyID))
		}
		if !pk2.ECDSA.Equal(pk.ECDSA) {
			panic("SavePublicKeyV1/LoadPublicKeyV1 round-trip ECDSA public key mismatch")
		}
		if !bytes.Equal(pk2.MLDSA.Bytes(), pk.MLDSA.Bytes()) {
			panic("SavePublicKeyV1/LoadPublicKeyV1 round-trip ML-DSA-65 public key mismatch")
		}
	}
}
