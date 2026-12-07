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
	"errors"
	"math"
	"net/netip"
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
	h := sha512.New384()
	_, _ = h.Write([]byte(keytable.V1DomainContext)) // hash.Hash.Write never fails
	_, _ = h.Write([]byte{0x00})                     // hash.Hash.Write never fails
	_, _ = h.Write(innerMismatchPayload)             // hash.Hash.Write never fails
	ecdsaRawSig, err := ecdsa.SignASN1(rand.Reader, ecdsaPriv, h.Sum(nil))
	if err != nil {
		t.Fatalf("sign raw ECDSA: %v", err)
	}
	mldsaRawSig, err := mldsaPriv.Sign(rand.Reader, innerMismatchPayload, &mldsa.Options{Context: keytable.V1DomainContext})
	if err != nil {
		t.Fatalf("sign raw ML-DSA: %v", err)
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
