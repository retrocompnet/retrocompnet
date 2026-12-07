package keytable_test

import (
	"bytes"
	"crypto/ecdsa"
	"crypto/elliptic"
	"crypto/mldsa"
	"crypto/mlkem"
	"crypto/rand"
	"crypto/sha256"
	"crypto/sha512"
	"crypto/x509"
	"encoding/asn1"
	"encoding/json"
	"encoding/pem"
	"errors"
	"math"
	"math/big"
	"net/netip"
	"os"
	"path/filepath"
	"strings"
	"testing"
	"time"

	"google.golang.org/protobuf/proto"

	rcnpb "retrocomp.network/librcn-api"
	"retrocomp.network/pkg/keytable"
)

func makeWGKey(seed byte) []byte {
	k := make([]byte, keytable.WGKeySize)
	for i := range k {
		k[i] = seed + byte(i)
	}
	return k
}

func makeWGKeyArray(seed byte) [keytable.WGKeySize]byte {
	var k [keytable.WGKeySize]byte
	copy(k[:], makeWGKey(seed))
	return k
}

func makeValidKeyTable(epoch uint64, issued, expires int64) *rcnpb.KeyTable {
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
			},
		},
	}
}

func TestSubnets(t *testing.T) {
	t.Parallel()

	if got, want := keytable.FormatIPv4(keytable.RPCServerIP), "10.254.254.254"; got != want {
		t.Errorf("FormatIPv4(RPCServerIP) = %q, want %q", got, want)
	}
	if got, want := keytable.FormatIPv4(keytable.DNSServerIP), "10.254.254.253"; got != want {
		t.Errorf("FormatIPv4(DNSServerIP) = %q, want %q", got, want)
	}

	tests := []struct {
		name        string
		ip          uint32
		wantService bool
		wantMgmt    bool
		wantClient  bool
		wantStr     string
	}{
		{
			name:        "service_start",
			ip:          keytable.IPv4(10, 254, 0, 0),
			wantService: true,
			wantStr:     "10.254.0.0",
		},
		{
			name:        "service_rpc",
			ip:          keytable.RPCServerIP,
			wantService: true,
			wantStr:     "10.254.254.254",
		},
		{
			name:        "service_dns",
			ip:          keytable.DNSServerIP,
			wantService: true,
			wantStr:     "10.254.254.253",
		},
		{
			name:        "service_end",
			ip:          keytable.IPv4(10, 254, 255, 255),
			wantService: true,
			wantStr:     "10.254.255.255",
		},
		{
			name:    "above_service",
			ip:      keytable.IPv4(10, 255, 0, 0),
			wantStr: "10.255.0.0",
		},
		{
			name:     "mgmt_start",
			ip:       keytable.IPv4(10, 253, 0, 0),
			wantMgmt: true,
			wantStr:  "10.253.0.0",
		},
		{
			name:     "mgmt_end",
			ip:       keytable.IPv4(10, 253, 255, 255),
			wantMgmt: true,
			wantStr:  "10.253.255.255",
		},
		{
			name:    "below_mgmt",
			ip:      keytable.IPv4(10, 252, 255, 255),
			wantStr: "10.252.255.255",
		},
		{
			name:       "client_start",
			ip:         keytable.IPv4(10, 128, 0, 0),
			wantClient: true,
			wantStr:    "10.128.0.0",
		},
		{
			name:       "client_end",
			ip:         keytable.IPv4(10, 191, 255, 255),
			wantClient: true,
			wantStr:    "10.191.255.255",
		},
		{
			name:    "below_client",
			ip:      keytable.IPv4(10, 127, 255, 255),
			wantStr: "10.127.255.255",
		},
		{
			name:    "above_client",
			ip:      keytable.IPv4(10, 192, 0, 0),
			wantStr: "10.192.0.0",
		},
	}

	for _, tt := range tests {
		t.Run(tt.name, func(t *testing.T) {
			t.Parallel()
			addr := netip.AddrFrom4([4]byte{byte(tt.ip >> 24), byte(tt.ip >> 16), byte(tt.ip >> 8), byte(tt.ip)})
			if got := keytable.IsServiceIP(tt.ip); got != tt.wantService {
				t.Errorf("IsServiceIP(%s) = %v, want %v", tt.wantStr, got, tt.wantService)
			}
			if got := keytable.ServiceSubnet.Contains(addr); got != tt.wantService {
				t.Errorf("ServiceSubnet.Contains(%s) = %v, want %v", tt.wantStr, got, tt.wantService)
			}
			if got := keytable.IsMgmtIP(tt.ip); got != tt.wantMgmt {
				t.Errorf("IsMgmtIP(%s) = %v, want %v", tt.wantStr, got, tt.wantMgmt)
			}
			if got := keytable.MgmtSubnet.Contains(addr); got != tt.wantMgmt {
				t.Errorf("MgmtSubnet.Contains(%s) = %v, want %v", tt.wantStr, got, tt.wantMgmt)
			}
			if got := keytable.IsClientIP(tt.ip); got != tt.wantClient {
				t.Errorf("IsClientIP(%s) = %v, want %v", tt.wantStr, got, tt.wantClient)
			}
			if got := keytable.ClientSubnet.Contains(addr); got != tt.wantClient {
				t.Errorf("ClientSubnet.Contains(%s) = %v, want %v", tt.wantStr, got, tt.wantClient)
			}
			if got := keytable.FormatIPv4(tt.ip); got != tt.wantStr {
				t.Errorf("FormatIPv4(%#x) = %q, want %q", tt.ip, got, tt.wantStr)
			}
		})
	}
}

func TestValidateKeyTable(t *testing.T) {
	t.Parallel()

	tests := []struct {
		name    string
		build   func() *rcnpb.KeyTable
		wantErr error
	}{
		{
			name:  "valid_multi_peer",
			build: func() *rcnpb.KeyTable { return makeValidKeyTable(1, 100, 200) },
		},
		{
			name: "valid_empty_table",
			build: func() *rcnpb.KeyTable {
				return &rcnpb.KeyTable{Epoch: 0, IssuedAtUnix: 100, ExpiresAtUnix: 200}
			},
		},
		{
			name:    "nil_table",
			build:   func() *rcnpb.KeyTable { return nil },
			wantErr: keytable.ErrNilKeyTable,
		},
		{
			name: "expires_before_issued",
			build: func() *rcnpb.KeyTable {
				return &rcnpb.KeyTable{Epoch: 1, IssuedAtUnix: 200, ExpiresAtUnix: 199}
			},
			wantErr: keytable.ErrInvalidLease,
		},
		{
			name: "nil_peer_record",
			build: func() *rcnpb.KeyTable {
				kt := makeValidKeyTable(1, 100, 200)
				kt.Peers = append(kt.Peers, nil)
				return kt
			},
			wantErr: keytable.ErrNilPeerRecord,
		},
		{
			name: "zero_node_id",
			build: func() *rcnpb.KeyTable {
				kt := makeValidKeyTable(1, 100, 200)
				kt.Peers[0].NodeId = 0
				return kt
			},
			wantErr: keytable.ErrInvalidNodeID,
		},
		{
			name: "bad_wg_key_length",
			build: func() *rcnpb.KeyTable {
				kt := makeValidKeyTable(1, 100, 200)
				kt.Peers[0].WgPublicKey = []byte{1, 2, 3}
				return kt
			},
			wantErr: keytable.ErrInvalidWGKey,
		},
		{
			name: "nil_mgmt_ip",
			build: func() *rcnpb.KeyTable {
				kt := makeValidKeyTable(1, 100, 200)
				kt.Peers[0].MgmtIp = nil
				return kt
			},
			wantErr: keytable.ErrInvalidMgmtIP,
		},
		{
			name: "mgmt_ip_outside_subnet",
			build: func() *rcnpb.KeyTable {
				kt := makeValidKeyTable(1, 100, 200)
				kt.Peers[0].MgmtIp = &rcnpb.Ipv4Address{Address: keytable.IPv4(10, 128, 0, 1)}
				return kt
			},
			wantErr: keytable.ErrInvalidMgmtIP,
		},
		{
			name: "nil_client_ip",
			build: func() *rcnpb.KeyTable {
				kt := makeValidKeyTable(1, 100, 200)
				kt.Peers[0].ClientIps = append(kt.Peers[0].ClientIps, nil)
				return kt
			},
			wantErr: keytable.ErrInvalidClientIP,
		},
		{
			name: "client_ip_outside_subnet",
			build: func() *rcnpb.KeyTable {
				kt := makeValidKeyTable(1, 100, 200)
				kt.Peers[0].ClientIps = []*rcnpb.Ipv4Address{{Address: keytable.RPCServerIP}}
				return kt
			},
			wantErr: keytable.ErrInvalidClientIP,
		},
		{
			name: "duplicate_client_ip_within_peer",
			build: func() *rcnpb.KeyTable {
				kt := makeValidKeyTable(1, 100, 200)
				kt.Peers[0].ClientIps = []*rcnpb.Ipv4Address{
					{Address: keytable.IPv4(10, 128, 0, 1)},
					{Address: keytable.IPv4(10, 128, 0, 1)},
				}
				return kt
			},
			wantErr: keytable.ErrDuplicateClientIP,
		},
		{
			name: "duplicate_node_id",
			build: func() *rcnpb.KeyTable {
				kt := makeValidKeyTable(1, 100, 200)
				kt.Peers[1].NodeId = kt.Peers[0].NodeId
				return kt
			},
			wantErr: keytable.ErrDuplicateNodeID,
		},
		{
			name: "duplicate_wg_key",
			build: func() *rcnpb.KeyTable {
				kt := makeValidKeyTable(1, 100, 200)
				kt.Peers[1].WgPublicKey = append([]byte(nil), kt.Peers[0].WgPublicKey...)
				return kt
			},
			wantErr: keytable.ErrDuplicateWGKey,
		},
		{
			name: "overlapping_mgmt_ip",
			build: func() *rcnpb.KeyTable {
				kt := makeValidKeyTable(1, 100, 200)
				kt.Peers[1].MgmtIp = &rcnpb.Ipv4Address{Address: kt.Peers[0].MgmtIp.Address}
				return kt
			},
			wantErr: keytable.ErrOverlappingIP,
		},
		{
			name: "overlapping_client_ip_across_peers",
			build: func() *rcnpb.KeyTable {
				kt := makeValidKeyTable(1, 100, 200)
				kt.Peers[1].ClientIps = []*rcnpb.Ipv4Address{{Address: kt.Peers[0].ClientIps[0].Address}}
				return kt
			},
			wantErr: keytable.ErrOverlappingIP,
		},
		{
			name: "valid_unique_usernames",
			build: func() *rcnpb.KeyTable {
				kt := makeValidKeyTable(1, 100, 200)
				kt.Peers[0].Username = "alice"
				kt.Peers[1].Username = "bob-1985"
				return kt
			},
		},
		{
			name: "invalid_username_in_peer",
			build: func() *rcnpb.KeyTable {
				kt := makeValidKeyTable(1, 100, 200)
				kt.Peers[0].Username = "Bob"
				return kt
			},
			wantErr: keytable.ErrInvalidUsername,
		},
		{
			name: "duplicate_username_across_peers",
			build: func() *rcnpb.KeyTable {
				kt := makeValidKeyTable(1, 100, 200)
				kt.Peers[0].Username = "bob"
				kt.Peers[1].Username = "bob"
				return kt
			},
			wantErr: keytable.ErrDuplicateUsername,
		},
	}

	for _, tt := range tests {
		t.Run(tt.name, func(t *testing.T) {
			t.Parallel()
			err := keytable.ValidateKeyTable(tt.build())
			if tt.wantErr == nil {
				if err != nil {
					t.Fatalf("ValidateKeyTable() unexpected error: %v", err)
				}
				return
			}
			if !errors.Is(err, tt.wantErr) {
				t.Errorf("ValidateKeyTable() error = %v, want %v", err, tt.wantErr)
			}
		})
	}
}

func TestValidateUsername(t *testing.T) {
	t.Parallel()

	tests := []struct {
		name    string
		in      string
		wantErr bool
	}{
		{name: "single_letter", in: "a"},
		{name: "single_digit", in: "0"},
		{name: "simple_name", in: "bob"},
		{name: "alphanumeric_hyphen", in: "retro-bbs-1985"},
		{name: "max_63_chars", in: strings.Repeat("a", keytable.MaxUsernameLen)},
		{name: "empty", in: "", wantErr: true},
		{name: "uppercase_initial", in: "Bob", wantErr: true},
		{name: "all_uppercase", in: "ALICE", wantErr: true},
		{name: "underscore", in: "bob_1", wantErr: true},
		{name: "dot", in: "bob.user", wantErr: true},
		{name: "leading_hyphen", in: "-bob", wantErr: true},
		{name: "trailing_hyphen", in: "bob-", wantErr: true},
		{name: "only_hyphen", in: "-", wantErr: true},
		{name: "space", in: "bob 1", wantErr: true},
		{name: "non_ascii", in: "b\u00f6b", wantErr: true},
		{name: "too_long_64_chars", in: strings.Repeat("a", keytable.MaxUsernameLen+1), wantErr: true},
	}

	for _, tt := range tests {
		t.Run(tt.name, func(t *testing.T) {
			t.Parallel()
			err := keytable.ValidateUsername(tt.in)
			if !tt.wantErr {
				if err != nil {
					t.Errorf("ValidateUsername(%q) unexpected error: %v", tt.in, err)
				}
				return
			}
			if !errors.Is(err, keytable.ErrInvalidUsername) {
				t.Errorf("ValidateUsername(%q) error = %v, want %v", tt.in, err, keytable.ErrInvalidUsername)
			}
		})
	}
}

func TestValidateKeyTable_MLKEMCommitments(t *testing.T) {
	t.Parallel()

	dk1, err := mlkem.GenerateKey1024()
	if err != nil {
		t.Fatalf("mlkem.GenerateKey1024(1) error: %v", err)
	}
	dk2, err := mlkem.GenerateKey1024()
	if err != nil {
		t.Fatalf("mlkem.GenerateKey1024(2) error: %v", err)
	}
	ek1 := dk1.EncapsulationKey().Bytes()
	ek2 := dk2.EncapsulationKey().Bytes()
	sum1 := sha256.Sum256(ek1)
	sum2 := sha256.Sum256(ek2)

	tests := []struct {
		name    string
		build   func() *rcnpb.KeyTable
		wantErr error
	}{
		{
			name: "valid_commitment_before_registration",
			build: func() *rcnpb.KeyTable {
				kt := makeValidKeyTable(1, 100, 200)
				kt.Peers[0].MlkemPubkeySha256 = append([]byte(nil), sum1[:]...)
				return kt
			},
		},
		{
			name: "valid_commitment_and_registered_keys",
			build: func() *rcnpb.KeyTable {
				kt := makeValidKeyTable(1, 100, 200)
				kt.Peers[0].MlkemPubkeySha256 = append([]byte(nil), sum1[:]...)
				kt.Peers[0].MlkemPublicKey = append([]byte(nil), ek1...)
				kt.Peers[1].MlkemPubkeySha256 = append([]byte(nil), sum2[:]...)
				kt.Peers[1].MlkemPublicKey = append([]byte(nil), ek2...)
				return kt
			},
		},
		{
			name: "invalid_commitment_length",
			build: func() *rcnpb.KeyTable {
				kt := makeValidKeyTable(1, 100, 200)
				kt.Peers[0].MlkemPubkeySha256 = []byte{1, 2, 3}
				return kt
			},
			wantErr: keytable.ErrInvalidMLKEMCommitment,
		},
		{
			name: "uncommitted_mlkem_key_rejected",
			build: func() *rcnpb.KeyTable {
				kt := makeValidKeyTable(1, 100, 200)
				kt.Peers[0].MlkemPublicKey = append([]byte(nil), ek1...)
				return kt
			},
			wantErr: keytable.ErrMLKEMCommitmentMissing,
		},
		{
			name: "invalid_mlkem_key_length",
			build: func() *rcnpb.KeyTable {
				kt := makeValidKeyTable(1, 100, 200)
				kt.Peers[0].MlkemPubkeySha256 = append([]byte(nil), sum1[:]...)
				kt.Peers[0].MlkemPublicKey = []byte{1, 2, 3}
				return kt
			},
			wantErr: keytable.ErrInvalidMLKEMKey,
		},
		{
			name: "invalid_mlkem_key_encoding",
			build: func() *rcnpb.KeyTable {
				kt := makeValidKeyTable(1, 100, 200)
				badEK := bytes.Repeat([]byte{0xff}, keytable.MLKEMPublicKeySize)
				badSum := sha256.Sum256(badEK)
				kt.Peers[0].MlkemPubkeySha256 = append([]byte(nil), badSum[:]...)
				kt.Peers[0].MlkemPublicKey = badEK
				return kt
			},
			wantErr: keytable.ErrInvalidMLKEMKey,
		},
		{
			name: "mismatched_commitment_rejected",
			build: func() *rcnpb.KeyTable {
				kt := makeValidKeyTable(1, 100, 200)
				kt.Peers[0].MlkemPubkeySha256 = append([]byte(nil), sum2[:]...)
				kt.Peers[0].MlkemPublicKey = append([]byte(nil), ek1...)
				return kt
			},
			wantErr: keytable.ErrMLKEMCommitmentMismatch,
		},
		{
			name: "duplicate_mlkem_key_rejected",
			build: func() *rcnpb.KeyTable {
				kt := makeValidKeyTable(1, 100, 200)
				kt.Peers[0].MlkemPubkeySha256 = append([]byte(nil), sum1[:]...)
				kt.Peers[0].MlkemPublicKey = append([]byte(nil), ek1...)
				kt.Peers[1].MlkemPubkeySha256 = append([]byte(nil), sum1[:]...)
				kt.Peers[1].MlkemPublicKey = append([]byte(nil), ek1...)
				return kt
			},
			wantErr: keytable.ErrDuplicateMLKEMKey,
		},
		{
			name: "duplicate_mlkem_commitment_rejected",
			build: func() *rcnpb.KeyTable {
				kt := makeValidKeyTable(1, 100, 200)
				kt.Peers[0].MlkemPubkeySha256 = append([]byte(nil), sum1[:]...)
				kt.Peers[1].MlkemPubkeySha256 = append([]byte(nil), sum1[:]...)
				return kt
			},
			wantErr: keytable.ErrDuplicateMLKEMCommitment,
		},
	}

	for _, tt := range tests {
		t.Run(tt.name, func(t *testing.T) {
			t.Parallel()
			err := keytable.ValidateKeyTable(tt.build())
			if tt.wantErr == nil {
				if err != nil {
					t.Fatalf("ValidateKeyTable() unexpected error: %v", err)
				}
				return
			}
			if !errors.Is(err, tt.wantErr) {
				t.Errorf("ValidateKeyTable() error = %v, want %v", err, tt.wantErr)
			}
		})
	}
}

func TestIndex(t *testing.T) {
	t.Parallel()

	kt := makeValidKeyTable(1, 100, 200)
	idx, err := keytable.BuildIndex(kt)
	if err != nil {
		t.Fatalf("BuildIndex() unexpected error: %v", err)
	}

	if p, ok := idx.ByNode(1); !ok || p.NodeId != 1 {
		t.Errorf("ByNode(1) = (%v, %v), want node 1", p, ok)
	}
	if _, ok := idx.ByNode(999); ok {
		t.Errorf("ByNode(999) = true, want false")
	}

	if p, ok := idx.ByKey(makeWGKeyArray(2)); !ok || p.NodeId != 2 {
		t.Errorf("ByKey(2) = (%v, %v), want node 2", p, ok)
	}
	if _, ok := idx.ByKey(makeWGKeyArray(99)); ok {
		t.Errorf("ByKey(99) = true, want false")
	}

	if p, ok := idx.ByIP(keytable.IPv4(10, 253, 0, 1)); !ok || p.NodeId != 1 {
		t.Errorf("ByIP(10.253.0.1) = (%v, %v), want node 1", p, ok)
	}
	if p, ok := idx.ByIP(keytable.IPv4(10, 129, 10, 5)); !ok || p.NodeId != 2 {
		t.Errorf("ByIP(10.129.10.5) = (%v, %v), want node 2", p, ok)
	}
	if _, ok := idx.ByIP(keytable.RPCServerIP); ok {
		t.Errorf("ByIP(RPCServerIP) = true, want false")
	}

	// Nil index safety.
	var nilIdx *keytable.Index
	if _, ok := nilIdx.ByNode(1); ok {
		t.Error("nil Index.ByNode returned true, want false")
	}
	if _, ok := nilIdx.ByKey(makeWGKeyArray(1)); ok {
		t.Error("nil Index.ByKey returned true, want false")
	}
	if _, ok := nilIdx.ByIP(keytable.IPv4(10, 253, 0, 1)); ok {
		t.Error("nil Index.ByIP returned true, want false")
	}

	// Invalid table fails BuildIndex.
	if _, err := keytable.BuildIndex(nil); !errors.Is(err, keytable.ErrNilKeyTable) {
		t.Errorf("BuildIndex(nil) error = %v, want %v", err, keytable.ErrNilKeyTable)
	}
}

func TestSignerAndVerifierConstructors(t *testing.T) {
	t.Parallel()

	p256Key, err := ecdsa.GenerateKey(elliptic.P256(), rand.Reader)
	if err != nil {
		t.Fatalf("generate P-256 key: %v", err)
	}
	p384Key, err := ecdsa.GenerateKey(elliptic.P384(), rand.Reader)
	if err != nil {
		t.Fatalf("generate P-384 key: %v", err)
	}
	mldsa44Key, err := mldsa.GenerateKey(mldsa.MLDSA44())
	if err != nil {
		t.Fatalf("generate ML-DSA-44 key: %v", err)
	}
	mldsa65Key, err := mldsa.GenerateKey(mldsa.MLDSA65())
	if err != nil {
		t.Fatalf("generate ML-DSA-65 key: %v", err)
	}

	if _, err := keytable.GenerateSignerV1(""); !errors.Is(err, keytable.ErrEmptyKeyID) {
		t.Errorf("GenerateSignerV1('') error = %v, want %v", err, keytable.ErrEmptyKeyID)
	}
	if _, err := keytable.NewSignerV1("k", p256Key, mldsa65Key); !errors.Is(err, keytable.ErrInvalidKey) {
		t.Errorf("NewSignerV1(P-256) error = %v, want %v", err, keytable.ErrInvalidKey)
	}
	if _, err := keytable.NewSignerV1("k", p384Key, mldsa44Key); !errors.Is(err, keytable.ErrInvalidKey) {
		t.Errorf("NewSignerV1(ML-DSA-44) error = %v, want %v", err, keytable.ErrInvalidKey)
	}
	if _, err := keytable.NewSignerV1("", p384Key, mldsa65Key); !errors.Is(err, keytable.ErrEmptyKeyID) {
		t.Errorf("NewSignerV1('') error = %v, want %v", err, keytable.ErrEmptyKeyID)
	}

	signer, err := keytable.NewSignerV1("authority-1", p384Key, mldsa65Key)
	if err != nil {
		t.Fatalf("NewSignerV1() unexpected error: %v", err)
	}
	if got := signer.KeyID(); got != "authority-1" {
		t.Errorf("signer.KeyID() = %q, want %q", got, "authority-1")
	}

	pk := signer.PublicKeyV1()
	if _, err := keytable.NewVerifier(rcnpb.CryptoSuiteVersion_CRYPTO_SUITE_VERSION_UNSPECIFIED); !errors.Is(err, keytable.ErrInvalidKey) {
		t.Errorf("NewVerifier(no keys) error = %v, want %v", err, keytable.ErrInvalidKey)
	}
	if _, err := keytable.NewVerifier(rcnpb.CryptoSuiteVersion(99), pk); !errors.Is(err, keytable.ErrInvalidSuiteVersion) {
		t.Errorf("NewVerifier(suite 99) error = %v, want %v", err, keytable.ErrInvalidSuiteVersion)
	}
	if _, err := keytable.NewVerifier(rcnpb.CryptoSuiteVersion_CRYPTO_SUITE_VERSION_V1, pk, pk); !errors.Is(err, keytable.ErrInvalidKey) {
		t.Errorf("NewVerifier(duplicate key) error = %v, want %v", err, keytable.ErrInvalidKey)
	}
	if _, err := keytable.NewVerifier(rcnpb.CryptoSuiteVersion_CRYPTO_SUITE_VERSION_V1, nil); !errors.Is(err, keytable.ErrInvalidKey) {
		t.Errorf("NewVerifier(nil key) error = %v, want %v", err, keytable.ErrInvalidKey)
	}
	if _, err := keytable.NewVerifier(rcnpb.CryptoSuiteVersion_CRYPTO_SUITE_VERSION_V1, &keytable.PublicKeyV1{
		KeyID: "bad-ecdsa",
		ECDSA: &p256Key.PublicKey,
		MLDSA: mldsa65Key.PublicKey(),
	}); !errors.Is(err, keytable.ErrInvalidKey) {
		t.Errorf("NewVerifier(P-256 pub) error = %v, want %v", err, keytable.ErrInvalidKey)
	}
	if _, err := keytable.NewVerifier(rcnpb.CryptoSuiteVersion_CRYPTO_SUITE_VERSION_V1, &keytable.PublicKeyV1{
		KeyID: "bad-mldsa",
		ECDSA: &p384Key.PublicKey,
		MLDSA: mldsa44Key.PublicKey(),
	}); !errors.Is(err, keytable.ErrInvalidKey) {
		t.Errorf("NewVerifier(ML-DSA-44 pub) error = %v, want %v", err, keytable.ErrInvalidKey)
	}
}

func TestSignAndVerifyRoundTripAndAttacks(t *testing.T) {
	t.Parallel()

	signer, err := keytable.GenerateSignerV1("coord-v1-primary")
	if err != nil {
		t.Fatalf("GenerateSignerV1() error: %v", err)
	}
	otherSigner, err := keytable.GenerateSignerV1("coord-v1-rogue")
	if err != nil {
		t.Fatalf("GenerateSignerV1(rogue) error: %v", err)
	}

	// Default UNSPECIFIED minSuite must default to V1.
	verifier, err := keytable.NewVerifier(rcnpb.CryptoSuiteVersion_CRYPTO_SUITE_VERSION_UNSPECIFIED, signer.PublicKeyV1())
	if err != nil {
		t.Fatalf("NewVerifier() error: %v", err)
	}

	baseTime := time.Unix(1_700_000_000, 0).UTC()
	kt := makeValidKeyTable(5, baseTime.Unix(), baseTime.Add(24*time.Hour).Unix())

	// Reject signing a table with wrong SuiteVersion.
	badSuiteKT := proto.Clone(kt).(*rcnpb.KeyTable)
	badSuiteKT.SuiteVersion = rcnpb.CryptoSuiteVersion_CRYPTO_SUITE_VERSION_UNSPECIFIED
	if _, err := signer.SignKeyTable(badSuiteKT); !errors.Is(err, keytable.ErrInvalidSuiteVersion) {
		t.Fatalf("SignKeyTable(UNSPECIFIED) error = %v, want %v", err, keytable.ErrInvalidSuiteVersion)
	}

	signed, err := signer.SignKeyTable(kt)
	if err != nil {
		t.Fatalf("SignKeyTable() error: %v", err)
	}

	// Happy path at baseTime and at exact expiry boundary.
	got, err := verifier.VerifySignedKeyTable(signed, baseTime, 4)
	if err != nil {
		t.Fatalf("VerifySignedKeyTable(valid) error: %v", err)
	}
	if !proto.Equal(got, kt) {
		t.Errorf("verified KeyTable mismatch: got %+v, want %+v", got, kt)
	}
	if _, err := verifier.VerifySignedKeyTable(signed, baseTime.Add(24*time.Hour), 4); err != nil {
		t.Fatalf("VerifySignedKeyTable(at exact expiry) error: %v", err)
	}

	// Build a signed envelope whose inner payload has UNSPECIFIED suite_version
	// (validly signed with raw keys to test cryptographic version binding check).
	ecdsaPriv, err := ecdsa.GenerateKey(elliptic.P384(), rand.Reader)
	if err != nil {
		t.Fatalf("generate P-384 key: %v", err)
	}
	mldsaPriv, err := mldsa.GenerateKey(mldsa.MLDSA65())
	if err != nil {
		t.Fatalf("generate ML-DSA-65 key: %v", err)
	}
	rawSigner, err := keytable.NewSignerV1("raw-key", ecdsaPriv, mldsaPriv)
	if err != nil {
		t.Fatalf("NewSignerV1(raw) error: %v", err)
	}
	rawVerifier, err := keytable.NewVerifier(rcnpb.CryptoSuiteVersion_CRYPTO_SUITE_VERSION_V1, rawSigner.PublicKeyV1())
	if err != nil {
		t.Fatalf("NewVerifier(raw) error: %v", err)
	}
	innerMismatchPayload, err := proto.MarshalOptions{Deterministic: true}.Marshal(badSuiteKT)
	if err != nil {
		t.Fatalf("marshal badSuiteKT: %v", err)
	}
	ecdsaRawSig, mldsaRawSig, err := rawSigner.SignPayloadV1(keytable.V1DomainContext, innerMismatchPayload)
	if err != nil {
		t.Fatalf("sign raw payload: %v", err)
	}
	innerMismatchEnv := &rcnpb.SignedKeyTable{
		CanonicalPayload: innerMismatchPayload,
		SuiteVersion:     rcnpb.CryptoSuiteVersion_CRYPTO_SUITE_VERSION_V1,
		Signatures: []*rcnpb.Signature{
			{Algorithm: rcnpb.SignatureAlgorithm_SIGNATURE_ALGORITHM_ECDSA_P384_SHA384, KeyId: "raw-key", Signature: ecdsaRawSig},
			{Algorithm: rcnpb.SignatureAlgorithm_SIGNATURE_ALGORITHM_ML_DSA_65, KeyId: "raw-key", Signature: mldsaRawSig},
		},
	}
	if _, err := rawVerifier.VerifySignedKeyTable(innerMismatchEnv, baseTime, 0); !errors.Is(err, keytable.ErrSuiteMismatch) {
		t.Errorf("VerifySignedKeyTable(inner suite mismatch) error = %v, want %v", err, keytable.ErrSuiteMismatch)
	}

	rogueSigned, err := otherSigner.SignKeyTable(kt)
	if err != nil {
		t.Fatalf("rogue SignKeyTable() error: %v", err)
	}

	attackTests := []struct {
		name          string
		mutate        func(in *rcnpb.SignedKeyTable) *rcnpb.SignedKeyTable
		now           time.Time
		lastSeenEpoch uint64
		wantErr       error
	}{
		{
			name:          "nil_envelope",
			mutate:        func(*rcnpb.SignedKeyTable) *rcnpb.SignedKeyTable { return nil },
			now:           baseTime,
			lastSeenEpoch: 0,
			wantErr:       keytable.ErrNilSignedKeyTable,
		},
		{
			name: "tampered_payload",
			mutate: func(in *rcnpb.SignedKeyTable) *rcnpb.SignedKeyTable {
				cp := proto.Clone(in).(*rcnpb.SignedKeyTable)
				cp.CanonicalPayload[0] ^= 0x01
				return cp
			},
			now:           baseTime,
			lastSeenEpoch: 0,
			wantErr:       keytable.ErrInvalidSignature,
		},
		{
			name: "tampered_ecdsa_sig",
			mutate: func(in *rcnpb.SignedKeyTable) *rcnpb.SignedKeyTable {
				cp := proto.Clone(in).(*rcnpb.SignedKeyTable)
				cp.Signatures[0].Signature[0] ^= 0xff
				return cp
			},
			now:           baseTime,
			lastSeenEpoch: 0,
			wantErr:       keytable.ErrInvalidSignature,
		},
		{
			name: "tampered_mldsa_sig",
			mutate: func(in *rcnpb.SignedKeyTable) *rcnpb.SignedKeyTable {
				cp := proto.Clone(in).(*rcnpb.SignedKeyTable)
				cp.Signatures[1].Signature[0] ^= 0xff
				return cp
			},
			now:           baseTime,
			lastSeenEpoch: 0,
			wantErr:       keytable.ErrInvalidSignature,
		},
		{
			name: "stripped_mldsa_sig",
			mutate: func(in *rcnpb.SignedKeyTable) *rcnpb.SignedKeyTable {
				cp := proto.Clone(in).(*rcnpb.SignedKeyTable)
				cp.Signatures = cp.Signatures[:1]
				return cp
			},
			now:           baseTime,
			lastSeenEpoch: 0,
			wantErr:       keytable.ErrInvalidSignatureSet,
		},
		{
			name: "stripped_ecdsa_sig",
			mutate: func(in *rcnpb.SignedKeyTable) *rcnpb.SignedKeyTable {
				cp := proto.Clone(in).(*rcnpb.SignedKeyTable)
				cp.Signatures = cp.Signatures[1:]
				return cp
			},
			now:           baseTime,
			lastSeenEpoch: 0,
			wantErr:       keytable.ErrInvalidSignatureSet,
		},
		{
			name: "extra_signature",
			mutate: func(in *rcnpb.SignedKeyTable) *rcnpb.SignedKeyTable {
				cp := proto.Clone(in).(*rcnpb.SignedKeyTable)
				cp.Signatures = append(cp.Signatures, cp.Signatures[0])
				return cp
			},
			now:           baseTime,
			lastSeenEpoch: 0,
			wantErr:       keytable.ErrInvalidSignatureSet,
		},
		{
			name: "duplicate_ecdsa_sig_instead_of_hybrid",
			mutate: func(in *rcnpb.SignedKeyTable) *rcnpb.SignedKeyTable {
				cp := proto.Clone(in).(*rcnpb.SignedKeyTable)
				cp.Signatures[1] = proto.Clone(cp.Signatures[0]).(*rcnpb.Signature)
				return cp
			},
			now:           baseTime,
			lastSeenEpoch: 0,
			wantErr:       keytable.ErrInvalidSignatureSet,
		},
		{
			name: "unexpected_algorithm",
			mutate: func(in *rcnpb.SignedKeyTable) *rcnpb.SignedKeyTable {
				cp := proto.Clone(in).(*rcnpb.SignedKeyTable)
				cp.Signatures[1].Algorithm = rcnpb.SignatureAlgorithm_SIGNATURE_ALGORITHM_SLH_DSA_SHA2_128S
				return cp
			},
			now:           baseTime,
			lastSeenEpoch: 0,
			wantErr:       keytable.ErrInvalidSignatureSet,
		},
		{
			name: "mismatched_key_ids",
			mutate: func(in *rcnpb.SignedKeyTable) *rcnpb.SignedKeyTable {
				cp := proto.Clone(in).(*rcnpb.SignedKeyTable)
				cp.Signatures[1].KeyId = "coord-v1-other"
				return cp
			},
			now:           baseTime,
			lastSeenEpoch: 0,
			wantErr:       keytable.ErrInvalidSignatureSet,
		},
		{
			name: "unknown_key_id",
			mutate: func(*rcnpb.SignedKeyTable) *rcnpb.SignedKeyTable {
				return rogueSigned
			},
			now:           baseTime,
			lastSeenEpoch: 0,
			wantErr:       keytable.ErrUnknownKeyID,
		},
		{
			name: "suite_downgrade_unspecified",
			mutate: func(in *rcnpb.SignedKeyTable) *rcnpb.SignedKeyTable {
				cp := proto.Clone(in).(*rcnpb.SignedKeyTable)
				cp.SuiteVersion = rcnpb.CryptoSuiteVersion_CRYPTO_SUITE_VERSION_UNSPECIFIED
				return cp
			},
			now:           baseTime,
			lastSeenEpoch: 0,
			wantErr:       keytable.ErrSuiteDowngrade,
		},
		{
			name: "unsupported_future_suite",
			mutate: func(in *rcnpb.SignedKeyTable) *rcnpb.SignedKeyTable {
				cp := proto.Clone(in).(*rcnpb.SignedKeyTable)
				cp.SuiteVersion = rcnpb.CryptoSuiteVersion(2)
				return cp
			},
			now:           baseTime,
			lastSeenEpoch: 0,
			wantErr:       keytable.ErrInvalidSuiteVersion,
		},
		{
			name:          "epoch_rollback_equal",
			mutate:        func(in *rcnpb.SignedKeyTable) *rcnpb.SignedKeyTable { return in },
			now:           baseTime,
			lastSeenEpoch: 5,
			wantErr:       keytable.ErrEpochRollback,
		},
		{
			name:          "epoch_rollback_greater",
			mutate:        func(in *rcnpb.SignedKeyTable) *rcnpb.SignedKeyTable { return in },
			now:           baseTime,
			lastSeenEpoch: 10,
			wantErr:       keytable.ErrEpochRollback,
		},
		{
			name:          "expired_lease",
			mutate:        func(in *rcnpb.SignedKeyTable) *rcnpb.SignedKeyTable { return in },
			now:           baseTime.Add(24*time.Hour + time.Second),
			lastSeenEpoch: 0,
			wantErr:       keytable.ErrLeaseExpired,
		},
	}

	for _, tt := range attackTests {
		t.Run(tt.name, func(t *testing.T) {
			t.Parallel()
			_, err := verifier.VerifySignedKeyTable(tt.mutate(signed), tt.now, tt.lastSeenEpoch)
			if !errors.Is(err, tt.wantErr) {
				t.Errorf("VerifySignedKeyTable() error = %v, want %v", err, tt.wantErr)
			}
		})
	}
}

func TestAllocationTTL(t *testing.T) {
	t.Parallel()

	healthTests := []struct {
		name       string
		pktCount   uint64
		pingsOK    uint64
		pingsTotal uint64
		want       bool
	}{
		{name: "zero_packets", pktCount: 0, pingsOK: 5, pingsTotal: 5, want: false},
		{name: "zero_pings", pktCount: 5, pingsOK: 0, pingsTotal: 0, want: false},
		{name: "exact_half_even", pktCount: 1, pingsOK: 2, pingsTotal: 4, want: true},
		{name: "below_half_even", pktCount: 1, pingsOK: 1, pingsTotal: 4, want: false},
		{name: "exact_half_odd_fail", pktCount: 1, pingsOK: 2, pingsTotal: 5, want: false},
		{name: "above_half_odd_pass", pktCount: 1, pingsOK: 3, pingsTotal: 5, want: true},
		{name: "single_ping_ok", pktCount: 1, pingsOK: 1, pingsTotal: 1, want: true},
		{name: "single_ping_fail", pktCount: 1, pingsOK: 0, pingsTotal: 1, want: false},
		{name: "max_uint64_below_half", pktCount: 1, pingsOK: (math.MaxUint64 / 2), pingsTotal: math.MaxUint64, want: false},
		{name: "max_uint64_above_half", pktCount: 1, pingsOK: (math.MaxUint64 / 2) + 1, pingsTotal: math.MaxUint64, want: true},
		{name: "max_uint64_all_ok", pktCount: math.MaxUint64, pingsOK: math.MaxUint64, pingsTotal: math.MaxUint64, want: true},
	}

	for _, tt := range healthTests {
		t.Run(tt.name, func(t *testing.T) {
			t.Parallel()
			if got := keytable.PeriodHealthy(tt.pktCount, tt.pingsOK, tt.pingsTotal); got != tt.want {
				t.Errorf("PeriodHealthy(%d, %d, %d) = %v, want %v", tt.pktCount, tt.pingsOK, tt.pingsTotal, got, tt.want)
			}
		})
	}

	// Healthy progression from bucket 0 through saturation at bucket 5 (365 days).
	idx := 0
	for want := 1; want <= keytable.MaxTTLBucketIdx; want++ {
		next, keep := keytable.StepTTL(idx, true)
		if !keep || next != want {
			t.Fatalf("StepTTL(%d, true) = (%d, %v), want (%d, true)", idx, next, keep, want)
		}
		idx = next
	}
	// Saturates at 365 days.
	if next, keep := keytable.StepTTL(keytable.MaxTTLBucketIdx, true); !keep || next != keytable.MaxTTLBucketIdx || keytable.TTLBuckets[next] != 365 {
		t.Errorf("StepTTL(max, true) = (%d, %v), want (%d, true) with 365 days", next, keep, keytable.MaxTTLBucketIdx)
	}

	// Unhealthy decay from max bucket to deallocation sums to exactly 596 days
	// (matching ttl_max_reclamation_days = 596 in formal/AllocationTTL.v).
	var totalDays uint32
	steps := 0
	cur := keytable.MaxTTLBucketIdx
	for {
		totalDays += keytable.TTLBuckets[cur]
		steps++
		next, keep := keytable.StepTTL(cur, false)
		if !keep {
			break
		}
		cur = next
	}
	if steps != 6 {
		t.Errorf("unhealthy decay steps from max bucket = %d, want 6", steps)
	}
	if totalDays != 596 {
		t.Errorf("total reclamation days from max bucket = %d, want 596", totalDays)
	}
}

func TestSignAndVerifyPayloadV1_DomainSeparation(t *testing.T) {
	t.Parallel()

	const otaDomain = "rcn-ota-v1"

	signer, err := keytable.GenerateSignerV1("authority-domain-v1")
	if err != nil {
		t.Fatalf("GenerateSignerV1() error: %v", err)
	}
	otherSigner, err := keytable.GenerateSignerV1("authority-domain-other")
	if err != nil {
		t.Fatalf("GenerateSignerV1(other) error: %v", err)
	}
	verifier, err := keytable.NewVerifier(rcnpb.CryptoSuiteVersion_CRYPTO_SUITE_VERSION_V1, signer.PublicKeyV1())
	if err != nil {
		t.Fatalf("NewVerifier() error: %v", err)
	}

	payload := []byte("version=1.2.3\nartifact=rcn-endpoint\n")

	// Empty domain is strictly rejected on both sign and verify.
	if _, _, err := signer.SignPayloadV1("", payload); !errors.Is(err, keytable.ErrEmptyDomain) {
		t.Errorf("SignPayloadV1(empty domain) error = %v, want %v", err, keytable.ErrEmptyDomain)
	}

	otaECDSA, otaMLDSA, err := signer.SignPayloadV1(otaDomain, payload)
	if err != nil {
		t.Fatalf("SignPayloadV1(%q) error: %v", otaDomain, err)
	}
	if err := verifier.VerifyPayloadV1(otaDomain, signer.KeyID(), payload, otaECDSA, otaMLDSA); err != nil {
		t.Fatalf("VerifyPayloadV1(valid %q) unexpected error: %v", otaDomain, err)
	}

	ktECDSA, ktMLDSA, err := signer.SignPayloadV1(keytable.V1DomainContext, payload)
	if err != nil {
		t.Fatalf("SignPayloadV1(%q) error: %v", keytable.V1DomainContext, err)
	}
	if err := verifier.VerifyPayloadV1(keytable.V1DomainContext, signer.KeyID(), payload, ktECDSA, ktMLDSA); err != nil {
		t.Fatalf("VerifyPayloadV1(valid %q) unexpected error: %v", keytable.V1DomainContext, err)
	}

	otherECDSA, otherMLDSA, err := otherSigner.SignPayloadV1(otaDomain, payload)
	if err != nil {
		t.Fatalf("otherSigner.SignPayloadV1() error: %v", err)
	}

	tests := []struct {
		name     string
		domain   string
		keyID    string
		payload  []byte
		ecdsaSig []byte
		mldsaSig []byte
		wantErr  error
	}{
		{
			name:     "empty_domain",
			domain:   "",
			keyID:    signer.KeyID(),
			payload:  payload,
			ecdsaSig: otaECDSA,
			mldsaSig: otaMLDSA,
			wantErr:  keytable.ErrEmptyDomain,
		},
		{
			name:     "empty_key_id",
			domain:   otaDomain,
			keyID:    "",
			payload:  payload,
			ecdsaSig: otaECDSA,
			mldsaSig: otaMLDSA,
			wantErr:  keytable.ErrEmptyKeyID,
		},
		{
			name:     "unknown_key_id",
			domain:   otaDomain,
			keyID:    otherSigner.KeyID(),
			payload:  payload,
			ecdsaSig: otherECDSA,
			mldsaSig: otherMLDSA,
			wantErr:  keytable.ErrUnknownKeyID,
		},
		{
			name:     "cross_domain_ota_verified_as_keytable",
			domain:   keytable.V1DomainContext,
			keyID:    signer.KeyID(),
			payload:  payload,
			ecdsaSig: otaECDSA,
			mldsaSig: otaMLDSA,
			wantErr:  keytable.ErrInvalidSignature,
		},
		{
			name:     "cross_domain_keytable_verified_as_ota",
			domain:   otaDomain,
			keyID:    signer.KeyID(),
			payload:  payload,
			ecdsaSig: ktECDSA,
			mldsaSig: ktMLDSA,
			wantErr:  keytable.ErrInvalidSignature,
		},
		{
			name:     "mixed_domain_ecdsa_ota_mldsa_keytable",
			domain:   otaDomain,
			keyID:    signer.KeyID(),
			payload:  payload,
			ecdsaSig: otaECDSA,
			mldsaSig: ktMLDSA,
			wantErr:  keytable.ErrInvalidSignature,
		},
		{
			name:     "mixed_domain_ecdsa_keytable_mldsa_ota",
			domain:   otaDomain,
			keyID:    signer.KeyID(),
			payload:  payload,
			ecdsaSig: ktECDSA,
			mldsaSig: otaMLDSA,
			wantErr:  keytable.ErrInvalidSignature,
		},
		{
			name:     "missing_ecdsa_sig",
			domain:   otaDomain,
			keyID:    signer.KeyID(),
			payload:  payload,
			ecdsaSig: nil,
			mldsaSig: otaMLDSA,
			wantErr:  keytable.ErrInvalidSignature,
		},
		{
			name:     "missing_mldsa_sig",
			domain:   otaDomain,
			keyID:    signer.KeyID(),
			payload:  payload,
			ecdsaSig: otaECDSA,
			mldsaSig: nil,
			wantErr:  keytable.ErrInvalidSignature,
		},
		{
			name:     "tampered_payload",
			domain:   otaDomain,
			keyID:    signer.KeyID(),
			payload:  append(append([]byte(nil), payload...), 'x'),
			ecdsaSig: otaECDSA,
			mldsaSig: otaMLDSA,
			wantErr:  keytable.ErrInvalidSignature,
		},
	}

	for _, tt := range tests {
		t.Run(tt.name, func(t *testing.T) {
			t.Parallel()
			err := verifier.VerifyPayloadV1(tt.domain, tt.keyID, tt.payload, tt.ecdsaSig, tt.mldsaSig)
			if !errors.Is(err, tt.wantErr) {
				t.Errorf("VerifyPayloadV1(%q, %q) error = %v, want %v", tt.domain, tt.keyID, err, tt.wantErr)
			}
		})
	}

	// Cross-check directly against VerifySignedKeyTable: an OTA-domain signature
	// over canonical KeyTable bytes must NEVER verify as a SignedKeyTable, and a
	// SignedKeyTable's signatures must NEVER verify under rcn-ota-v1.
	baseTime := time.Unix(1_700_000_000, 0).UTC()
	kt := makeValidKeyTable(1, baseTime.Unix(), baseTime.Add(time.Hour).Unix())
	skt, err := signer.SignKeyTable(kt)
	if err != nil {
		t.Fatalf("SignKeyTable() error: %v", err)
	}
	if err := verifier.VerifyPayloadV1(otaDomain, signer.KeyID(), skt.CanonicalPayload, skt.Signatures[0].Signature, skt.Signatures[1].Signature); !errors.Is(err, keytable.ErrInvalidSignature) {
		t.Errorf("VerifyPayloadV1(otaDomain on KeyTable sigs) error = %v, want %v", err, keytable.ErrInvalidSignature)
	}

	otaKTecdsa, otaKTmldsa, err := signer.SignPayloadV1(otaDomain, skt.CanonicalPayload)
	if err != nil {
		t.Fatalf("SignPayloadV1(otaDomain on kt bytes) error: %v", err)
	}
	forgedSKT := &rcnpb.SignedKeyTable{
		CanonicalPayload: skt.CanonicalPayload,
		SuiteVersion:     rcnpb.CryptoSuiteVersion_CRYPTO_SUITE_VERSION_V1,
		Signatures: []*rcnpb.Signature{
			{Algorithm: rcnpb.SignatureAlgorithm_SIGNATURE_ALGORITHM_ECDSA_P384_SHA384, KeyId: signer.KeyID(), Signature: otaKTecdsa},
			{Algorithm: rcnpb.SignatureAlgorithm_SIGNATURE_ALGORITHM_ML_DSA_65, KeyId: signer.KeyID(), Signature: otaKTmldsa},
		},
	}
	if _, err := verifier.VerifySignedKeyTable(forgedSKT, baseTime, 0); !errors.Is(err, keytable.ErrInvalidSignature) {
		t.Errorf("VerifySignedKeyTable(ota-domain sigs) error = %v, want %v", err, keytable.ErrInvalidSignature)
	}
}

func TestSignAndVerifyPayloadV1_CanonicalLowSAndDER(t *testing.T) {
	t.Parallel()

	signer, err := keytable.GenerateSignerV1("authority-lows-v1")
	if err != nil {
		t.Fatalf("GenerateSignerV1() error: %v", err)
	}
	verifier, err := keytable.NewVerifier(rcnpb.CryptoSuiteVersion_CRYPTO_SUITE_VERSION_V1, signer.PublicKeyV1())
	if err != nil {
		t.Fatalf("NewVerifier() error: %v", err)
	}

	const domain = "rcn-lows-test-v1"
	payload := []byte("canonical-low-s-payload")
	p384N := elliptic.P384().Params().N
	p384HalfN := new(big.Int).Rsh(p384N, 1)

	type asn1Sig struct {
		R, S *big.Int
	}

	// Sign repeatedly to verify SignPayloadV1 always emits canonical low-S DER.
	var validECDSA, validMLDSA []byte
	for i := range 20 {
		ecdsaSig, mldsaSig, err := signer.SignPayloadV1(domain, payload)
		if err != nil {
			t.Fatalf("SignPayloadV1(iter=%d) error: %v", i, err)
		}
		var parsed asn1Sig
		rest, err := asn1.Unmarshal(ecdsaSig, &parsed)
		if err != nil || len(rest) != 0 {
			t.Fatalf("iter=%d asn1.Unmarshal() failed: err=%v rest=%d", i, err, len(rest))
		}
		if parsed.S.Sign() <= 0 || parsed.S.Cmp(p384HalfN) > 0 {
			t.Fatalf("iter=%d SignPayloadV1 emitted high-S signature: s=%x > halfN=%x", i, parsed.S, p384HalfN)
		}
		if err := verifier.VerifyPayloadV1(domain, signer.KeyID(), payload, ecdsaSig, mldsaSig); err != nil {
			t.Fatalf("iter=%d VerifyPayloadV1(valid) error: %v", i, err)
		}
		validECDSA, validMLDSA = ecdsaSig, mldsaSig
	}

	var parsed asn1Sig
	if _, err := asn1.Unmarshal(validECDSA, &parsed); err != nil {
		t.Fatalf("asn1.Unmarshal(validECDSA) error: %v", err)
	}

	// Malleate (r, s) -> (r, n - s): cryptographically valid to raw ecdsa.VerifyASN1,
	// but MUST be rejected by VerifyPayloadV1.
	highS := new(big.Int).Sub(p384N, parsed.S)
	malleatedSig, err := asn1.Marshal(asn1Sig{R: parsed.R, S: highS})
	if err != nil {
		t.Fatalf("asn1.Marshal(high-S) error: %v", err)
	}

	h := sha512.New384()
	_, _ = h.Write([]byte(domain))
	_, _ = h.Write([]byte{0x00})
	_, _ = h.Write(payload)
	if !ecdsa.VerifyASN1(signer.PublicKeyV1().ECDSA, h.Sum(nil), malleatedSig) {
		t.Fatal("sanity check failed: raw ecdsa.VerifyASN1 did not accept malleated (r, n-s) signature")
	}
	if err := verifier.VerifyPayloadV1(domain, signer.KeyID(), payload, malleatedSig, validMLDSA); !errors.Is(err, keytable.ErrInvalidSignature) {
		t.Errorf("VerifyPayloadV1(malleated high-S) error = %v, want %v", err, keytable.ErrInvalidSignature)
	}

	// Zero and out-of-range r/s values must be rejected.
	zeroR, _ := asn1.Marshal(asn1Sig{R: big.NewInt(0), S: parsed.S})
	zeroS, _ := asn1.Marshal(asn1Sig{R: parsed.R, S: big.NewInt(0)})
	outOfRangeR, _ := asn1.Marshal(asn1Sig{R: new(big.Int).Set(p384N), S: parsed.S})
	outOfRangeS, _ := asn1.Marshal(asn1Sig{R: parsed.R, S: new(big.Int).Set(p384N)})

	// Non-canonical DER: trailing byte after valid SEQUENCE.
	trailingByte := append(append([]byte(nil), validECDSA...), 0x00)

	// Non-canonical DER: long-form length encoding (0x81 <len>) for outer SEQUENCE.
	nonMinimalSeqLen := make([]byte, 0, len(validECDSA)+1)
	nonMinimalSeqLen = append(nonMinimalSeqLen, validECDSA[0], 0x81, validECDSA[1])
	nonMinimalSeqLen = append(nonMinimalSeqLen, validECDSA[2:]...)

	// Non-canonical DER: redundant leading 0x00 padding byte on integer R.
	rLen := int(validECDSA[3])
	paddedR := make([]byte, 0, len(validECDSA)+1)
	paddedR = append(paddedR, 0x30, byte(int(validECDSA[1])+1), 0x02, byte(rLen+1), 0x00)
	paddedR = append(paddedR, validECDSA[4:]...)

	for _, tc := range []struct {
		name string
		sig  []byte
	}{
		{"zero_r", zeroR},
		{"zero_s", zeroS},
		{"r_eq_n", outOfRangeR},
		{"s_eq_n", outOfRangeS},
		{"trailing_byte", trailingByte},
		{"non_minimal_seq_len", nonMinimalSeqLen},
		{"redundant_leading_zero_r", paddedR},
	} {
		t.Run(tc.name, func(t *testing.T) {
			t.Parallel()
			if err := verifier.VerifyPayloadV1(domain, signer.KeyID(), payload, tc.sig, validMLDSA); !errors.Is(err, keytable.ErrInvalidSignature) {
				t.Errorf("VerifyPayloadV1(%s) error = %v, want %v", tc.name, err, keytable.ErrInvalidSignature)
			}
		})
	}
}

func TestSignAndVerifyPayloadV1_RejectsNULInDomain(t *testing.T) {
	t.Parallel()

	signer, err := keytable.GenerateSignerV1("authority-nul-v1")
	if err != nil {
		t.Fatalf("GenerateSignerV1() error: %v", err)
	}
	verifier, err := keytable.NewVerifier(rcnpb.CryptoSuiteVersion_CRYPTO_SUITE_VERSION_V1, signer.PublicKeyV1())
	if err != nil {
		t.Fatalf("NewVerifier() error: %v", err)
	}

	payload := []byte("payload")
	validECDSA, validMLDSA, err := signer.SignPayloadV1("rcn-valid-v1", payload)
	if err != nil {
		t.Fatalf("SignPayloadV1(valid) error: %v", err)
	}

	for _, badDomain := range []string{"\x00", "rcn\x00v1", "rcn-v1\x00", "\x00rcn-v1"} {
		if _, _, err := signer.SignPayloadV1(badDomain, payload); !errors.Is(err, keytable.ErrInvalidDomain) {
			t.Errorf("SignPayloadV1(%q) error = %v, want %v", badDomain, err, keytable.ErrInvalidDomain)
		}
		if err := verifier.VerifyPayloadV1(badDomain, signer.KeyID(), payload, validECDSA, validMLDSA); !errors.Is(err, keytable.ErrInvalidDomain) {
			t.Errorf("VerifyPayloadV1(%q) error = %v, want %v", badDomain, err, keytable.ErrInvalidDomain)
		}
	}
}

func TestLoadKeyFilesRejectOversized(t *testing.T) {
	t.Parallel()

	dir := t.TempDir()
	oversized := bytes.Repeat([]byte("A"), keytable.MaxKeyFileBytes+1)

	signerPath := filepath.Join(dir, "oversized.key.json")
	if err := os.WriteFile(signerPath, oversized, 0o600); err != nil {
		t.Fatalf("os.WriteFile(signer) error: %v", err)
	}
	if _, err := keytable.LoadSignerV1(signerPath); !errors.Is(err, keytable.ErrKeyFileTooLarge) || !errors.Is(err, keytable.ErrInvalidKey) {
		t.Errorf("LoadSignerV1(oversized) error = %v, want ErrKeyFileTooLarge & ErrInvalidKey", err)
	}

	pubPath := filepath.Join(dir, "oversized.pub.json")
	if err := os.WriteFile(pubPath, oversized, 0o644); err != nil {
		t.Fatalf("os.WriteFile(pub) error: %v", err)
	}
	if _, err := keytable.LoadPublicKeyV1(pubPath); !errors.Is(err, keytable.ErrKeyFileTooLarge) || !errors.Is(err, keytable.ErrInvalidKey) {
		t.Errorf("LoadPublicKeyV1(oversized) error = %v, want ErrKeyFileTooLarge & ErrInvalidKey", err)
	}
}

func TestSignerV1FileStrictJSONAndPEMStringFormat(t *testing.T) {
	t.Parallel()

	dir := t.TempDir()
	signer, err := keytable.GenerateSignerV1("strict-json-v1")
	if err != nil {
		t.Fatalf("GenerateSignerV1() error: %v", err)
	}
	keyPath := filepath.Join(dir, "signer.key.json")
	if err := keytable.SaveSignerV1(keyPath, signer); err != nil {
		t.Fatalf("SaveSignerV1() error: %v", err)
	}

	raw, err := os.ReadFile(keyPath)
	if err != nil {
		t.Fatalf("os.ReadFile() error: %v", err)
	}
	var parsed map[string]any
	if err := json.Unmarshal(raw, &parsed); err != nil {
		t.Fatalf("json.Unmarshal(saved signer) error: %v", err)
	}
	pemVal, ok := parsed["ecdsa_private_pem"].(string)
	if !ok || !strings.HasPrefix(pemVal, "-----BEGIN PRIVATE KEY-----\n") {
		t.Fatalf("on-disk ecdsa_private_pem = %T (%q), want JSON PEM string", parsed["ecdsa_private_pem"], pemVal)
	}

	// Reload succeeds, including when PEM newlines are encoded via \u000a escapes.
	escapedRaw := bytes.ReplaceAll(raw, []byte(`\n`), []byte(`\u000a`))
	escapedPath := filepath.Join(dir, "escaped.key.json")
	if err := os.WriteFile(escapedPath, escapedRaw, 0o600); err != nil {
		t.Fatalf("os.WriteFile(escaped) error: %v", err)
	}
	reloaded, err := keytable.LoadSignerV1(escapedPath)
	if err != nil {
		t.Fatalf("LoadSignerV1(unicode-escaped PEM) error: %v", err)
	}
	if reloaded.KeyID() != signer.KeyID() {
		t.Errorf("reloaded.KeyID() = %q, want %q", reloaded.KeyID(), signer.KeyID())
	}

	// Non-object top-level JSON and non-string ecdsa_private_pem must be rejected.
	badInputs := map[string][]byte{
		"null_top_level":  []byte("null"),
		"array_top_level": []byte("[]"),
		"non_string_pem":  []byte(`{"key_id":"k","suite_version":"CRYPTO_SUITE_VERSION_V1","ecdsa_private_pem":123,"mldsa65_seed":"AAAA"}`),
		"null_pem":        []byte(`{"key_id":"k","suite_version":"CRYPTO_SUITE_VERSION_V1","ecdsa_private_pem":null,"mldsa65_seed":"AAAA"}`),
		"unknown_field":   bytes.Replace(raw, []byte("{"), []byte(`{"extra_field":1,`), 1),
		"trailing_data":   append(append([]byte(nil), raw...), []byte("{}")...),
	}
	for name, content := range badInputs {
		t.Run(name, func(t *testing.T) {
			t.Parallel()
			p := filepath.Join(t.TempDir(), name+".key.json")
			if err := os.WriteFile(p, content, 0o600); err != nil {
				t.Fatalf("os.WriteFile(%s) error: %v", name, err)
			}
			if _, err := keytable.LoadSignerV1(p); !errors.Is(err, keytable.ErrInvalidKey) {
				t.Errorf("LoadSignerV1(%s) error = %v, want %v", name, err, keytable.ErrInvalidKey)
			}
		})
	}
}

func TestSaveSignerV1ManualJSONFormatAndRoundTrip(t *testing.T) {
	t.Parallel()

	specialKeyID := "coord-\"v1\"\\line1\nline2\r\t\x01\u2028"
	signer, err := keytable.GenerateSignerV1(specialKeyID)
	if err != nil {
		t.Fatalf("GenerateSignerV1() error: %v", err)
	}

	dir := t.TempDir()
	keyPath := filepath.Join(dir, "special.key.json")
	if err := keytable.SaveSignerV1(keyPath, signer); err != nil {
		t.Fatalf("SaveSignerV1() error: %v", err)
	}

	raw, err := os.ReadFile(keyPath)
	if err != nil {
		t.Fatalf("os.ReadFile() error: %v", err)
	}
	if !bytes.HasSuffix(raw, []byte("\n}\n")) {
		t.Errorf("saved signer JSON does not end with trailing newline closing brace: %q", raw[max(0, len(raw)-16):])
	}

	// Verify exact 4-field schema and 2-space indentation.
	var parsed map[string]string
	if err := json.Unmarshal(raw, &parsed); err != nil {
		t.Fatalf("json.Unmarshal(saved signer) error: %v", err)
	}
	if len(parsed) != 4 {
		t.Fatalf("saved signer JSON field count = %d, want 4 (%v)", len(parsed), parsed)
	}
	for _, field := range []string{"key_id", "suite_version", "ecdsa_private_pem", "mldsa65_seed"} {
		if _, ok := parsed[field]; !ok {
			t.Errorf("saved signer JSON missing field %q", field)
		}
		if !bytes.Contains(raw, []byte("\n  \""+field+"\": \"")) {
			t.Errorf("saved signer JSON missing 2-space indented field %q", field)
		}
	}
	if parsed["key_id"] != specialKeyID {
		t.Errorf("parsed key_id = %q, want %q", parsed["key_id"], specialKeyID)
	}
	if parsed["suite_version"] != "CRYPTO_SUITE_VERSION_V1" {
		t.Errorf("parsed suite_version = %q, want %q", parsed["suite_version"], "CRYPTO_SUITE_VERSION_V1")
	}

	reloaded, err := keytable.LoadSignerV1(keyPath)
	if err != nil {
		t.Fatalf("LoadSignerV1() error: %v", err)
	}
	if reloaded.KeyID() != specialKeyID {
		t.Errorf("reloaded.KeyID() = %q, want %q", reloaded.KeyID(), specialKeyID)
	}

	// Verify reloaded private keys produce valid signatures verified by original public key.
	verifier, err := keytable.NewVerifier(rcnpb.CryptoSuiteVersion_CRYPTO_SUITE_VERSION_V1, signer.PublicKeyV1())
	if err != nil {
		t.Fatalf("NewVerifier() error: %v", err)
	}
	payload := []byte("round-trip-check")
	ecdsaSig, mldsaSig, err := reloaded.SignPayloadV1("rcn-test-v1", payload)
	if err != nil {
		t.Fatalf("reloaded.SignPayloadV1() error: %v", err)
	}
	if err := verifier.VerifyPayloadV1("rcn-test-v1", specialKeyID, payload, ecdsaSig, mldsaSig); err != nil {
		t.Errorf("VerifyPayloadV1(reloaded sig) error: %v", err)
	}

	// Verify exact MaxKeyFileBytes boundary is accepted by readKeyFileCapped.
	padLen := keytable.MaxKeyFileBytes - len(raw)
	if padLen > 0 {
		exactMax := append(append([]byte(nil), raw...), bytes.Repeat([]byte(" "), padLen)...)
		exactPath := filepath.Join(dir, "exact-max.key.json")
		if err := os.WriteFile(exactPath, exactMax, 0o600); err != nil {
			t.Fatalf("os.WriteFile(exact-max) error: %v", err)
		}
		if _, err := keytable.LoadSignerV1(exactPath); err != nil {
			t.Errorf("LoadSignerV1(exact MaxKeyFileBytes) unexpected error: %v", err)
		}
	}

	// Verify read-loop cap enforcement on a non-regular stream (/dev/zero).
	if _, statErr := os.Stat("/dev/zero"); statErr == nil {
		if _, err := keytable.LoadSignerV1("/dev/zero"); !errors.Is(err, keytable.ErrKeyFileTooLarge) || !errors.Is(err, keytable.ErrInvalidKey) {
			t.Errorf("LoadSignerV1(/dev/zero) error = %v, want ErrKeyFileTooLarge & ErrInvalidKey", err)
		}
	}
}

func TestSaveSignerV1_PEMParityAndRoundTrip(t *testing.T) {
	t.Parallel()

	dir := t.TempDir()
	for i := range 3 {
		ecdsaKey, err := ecdsa.GenerateKey(elliptic.P384(), rand.Reader)
		if err != nil {
			t.Fatalf("iter=%d ecdsa.GenerateKey() error: %v", i, err)
		}
		mldsaKey, err := mldsa.GenerateKey(mldsa.MLDSA65())
		if err != nil {
			t.Fatalf("iter=%d mldsa.GenerateKey() error: %v", i, err)
		}
		signer, err := keytable.NewSignerV1("pem-parity-v1", ecdsaKey, mldsaKey)
		if err != nil {
			t.Fatalf("iter=%d NewSignerV1() error: %v", i, err)
		}

		wantDER, err := x509.MarshalPKCS8PrivateKey(ecdsaKey)
		if err != nil {
			t.Fatalf("iter=%d MarshalPKCS8PrivateKey() error: %v", i, err)
		}
		wantPEM := pem.EncodeToMemory(&pem.Block{
			Type:  "PRIVATE KEY",
			Bytes: wantDER,
		})

		keyPath := filepath.Join(dir, "signer-parity.key.json")
		if err := keytable.SaveSignerV1(keyPath, signer); err != nil {
			t.Fatalf("iter=%d SaveSignerV1() error: %v", i, err)
		}
		raw, err := os.ReadFile(keyPath)
		if err != nil {
			t.Fatalf("iter=%d os.ReadFile() error: %v", i, err)
		}
		var parsed map[string]string
		if err := json.Unmarshal(raw, &parsed); err != nil {
			t.Fatalf("iter=%d json.Unmarshal() error: %v", i, err)
		}
		if gotPEM := []byte(parsed["ecdsa_private_pem"]); !bytes.Equal(gotPEM, wantPEM) {
			t.Fatalf("iter=%d saved ecdsa_private_pem does not match standard PKCS#8 PEM byte-for-byte:\ngot:\n%q\nwant:\n%q", i, gotPEM, wantPEM)
		}

		reloaded, err := keytable.LoadSignerV1(keyPath)
		if err != nil {
			t.Fatalf("iter=%d LoadSignerV1() error: %v", i, err)
		}
		if reloaded.KeyID() != signer.KeyID() {
			t.Errorf("iter=%d reloaded.KeyID() = %q, want %q", i, reloaded.KeyID(), signer.KeyID())
		}

		verifier, err := keytable.NewVerifier(rcnpb.CryptoSuiteVersion_CRYPTO_SUITE_VERSION_V1, signer.PublicKeyV1())
		if err != nil {
			t.Fatalf("iter=%d NewVerifier() error: %v", i, err)
		}
		payload := []byte("pkcs8-pem-parity-check")
		ecdsaSig, mldsaSig, err := reloaded.SignPayloadV1("rcn-pem-parity-v1", payload)
		if err != nil {
			t.Fatalf("iter=%d reloaded.SignPayloadV1() error: %v", i, err)
		}
		if err := verifier.VerifyPayloadV1("rcn-pem-parity-v1", signer.KeyID(), payload, ecdsaSig, mldsaSig); err != nil {
			t.Errorf("iter=%d VerifyPayloadV1() error: %v", i, err)
		}
	}
}
