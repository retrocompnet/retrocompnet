package keytable_test

import (
	"crypto/ecdh"
	"crypto/rand"
	"errors"
	"fmt"
	"strings"
	"testing"
	"time"

	"google.golang.org/protobuf/proto"

	rcnpb "retrocomp.network/librcn-api"
	"retrocomp.network/pkg/keytable"
)

func TestValidateUnderlayHost(t *testing.T) {
	t.Parallel()

	valid := []struct {
		name string
		host string
	}{
		{"ipv4", "198.51.100.1"},
		{"ipv4_loopback", "127.0.0.1"},
		{"ipv6", "2001:db8::1"},
		{"ipv6_loopback", "::1"},
		{"ipv6_mapped_v4", "::ffff:192.0.2.1"},
		{"single_label_hostname", "localhost"},
		{"multi_label_hostname", "wg0.us-east.retrocomp.network"},
		{"mixed_case_hostname", "Node-01.Example.COM"},
		{"leading_digit_label", "3com.example.com"},
		{"max_63_char_label", strings.Repeat("a", 63) + ".example.com"},
		{"max_253_char_hostname", strings.Repeat("a", 63) + "." + strings.Repeat("b", 63) + "." + strings.Repeat("c", 63) + "." + strings.Repeat("d", 61)},
	}
	for _, tc := range valid {
		t.Run("valid_"+tc.name, func(t *testing.T) {
			t.Parallel()
			if err := keytable.ValidateUnderlayHost(tc.host); err != nil {
				t.Errorf("ValidateUnderlayHost(%q) unexpected error: %v", tc.host, err)
			}
		})
	}

	invalid := []struct {
		name string
		host string
	}{
		{"empty", ""},
		{"newline_ini_injection", "198.51.100.1\nAllowedIPs = 0.0.0.0/0"},
		{"crlf_ini_injection", "wg.example.com\r\n[Peer]\r\nPublicKey = evil"},
		{"tab_char", "wg.example.com\t"},
		{"leading_space", " 198.51.100.1"},
		{"trailing_space", "198.51.100.1 "},
		{"interior_space", "wg example.com"},
		{"nul_byte", "wg.example.com\x00"},
		{"control_char", "wg.example.com\x1b"},
		{"bracketed_ipv6", "[2001:db8::1]"},
		{"ipv6_with_zone", "fe80::1%eth0"},
		{"host_with_port", "wg.example.com:51820"},
		{"ipv4_out_of_range_octet", "198.51.100.256"},
		{"all_numeric_dotted", "1.2.3"},
		{"all_numeric_single", "12345"},
		{"leading_dot", ".example.com"},
		{"trailing_dot", "example.com."},
		{"consecutive_dots", "a..example.com"},
		{"leading_hyphen", "-bad.example.com"},
		{"trailing_hyphen", "bad-.example.com"},
		{"underscore", "bad_host.example.com"},
		{"label_too_long_64", strings.Repeat("a", 64) + ".example.com"},
		{"hostname_too_long_254", strings.Repeat("a", 63) + "." + strings.Repeat("b", 63) + "." + strings.Repeat("c", 63) + "." + strings.Repeat("d", 62)},
		{"non_ascii", "exämple.com"},
	}
	for _, tc := range invalid {
		t.Run("invalid_"+tc.name, func(t *testing.T) {
			t.Parallel()
			if err := keytable.ValidateUnderlayHost(tc.host); !errors.Is(err, keytable.ErrInvalidUnderlay) {
				t.Errorf("ValidateUnderlayHost(%q) error = %v, want %v", tc.host, err, keytable.ErrInvalidUnderlay)
			}
		})
	}
}

func TestValidatePeerRecordUnderlayEndpoints(t *testing.T) {
	t.Parallel()

	basePeer := func(underlays []*rcnpb.UnderlayEndpoint) *rcnpb.PeerRecord {
		return &rcnpb.PeerRecord{
			NodeId:            1,
			WgPublicKey:       makeWGKey(1),
			MgmtIp:            &rcnpb.Ipv4Address{Address: keytable.IPv4(10, 253, 0, 1)},
			UnderlayEndpoints: underlays,
		}
	}

	tests := []struct {
		name      string
		underlays []*rcnpb.UnderlayEndpoint
		wantErr   error
	}{
		{
			name:      "no_underlays",
			underlays: nil,
		},
		{
			name: "valid_ipv4_ipv6_and_hostname",
			underlays: []*rcnpb.UnderlayEndpoint{
				{Host: "198.51.100.1", Port: 51820},
				{Host: "2001:db8::1", Port: 1},
				{Host: "wg0.example.com", Port: 65535},
			},
		},
		{
			name:      "nil_entry",
			underlays: []*rcnpb.UnderlayEndpoint{nil},
			wantErr:   keytable.ErrInvalidUnderlay,
		},
		{
			name:      "empty_host_and_zero_port",
			underlays: []*rcnpb.UnderlayEndpoint{{Host: "", Port: 0}},
			wantErr:   keytable.ErrInvalidUnderlay,
		},
		{
			name:      "empty_host_valid_port",
			underlays: []*rcnpb.UnderlayEndpoint{{Host: "", Port: 51820}},
			wantErr:   keytable.ErrInvalidUnderlay,
		},
		{
			name:      "port_zero",
			underlays: []*rcnpb.UnderlayEndpoint{{Host: "198.51.100.1", Port: 0}},
			wantErr:   keytable.ErrInvalidUnderlay,
		},
		{
			name:      "port_above_65535",
			underlays: []*rcnpb.UnderlayEndpoint{{Host: "198.51.100.1", Port: 65536}},
			wantErr:   keytable.ErrInvalidUnderlay,
		},
		{
			name:      "ini_injection_in_host",
			underlays: []*rcnpb.UnderlayEndpoint{{Host: "198.51.100.1\nAllowedIPs = 0.0.0.0/0", Port: 51820}},
			wantErr:   keytable.ErrInvalidUnderlay,
		},
		{
			name:      "zone_id_in_ipv6",
			underlays: []*rcnpb.UnderlayEndpoint{{Host: "fe80::1%eth0", Port: 51820}},
			wantErr:   keytable.ErrInvalidUnderlay,
		},
		{
			name: "max_underlay_endpoints_allowed",
			underlays: func() []*rcnpb.UnderlayEndpoint {
				eps := make([]*rcnpb.UnderlayEndpoint, keytable.MaxUnderlayEndpointsPerPeer)
				for i := range eps {
					eps[i] = &rcnpb.UnderlayEndpoint{Host: fmt.Sprintf("198.51.100.%d", i+1), Port: 51820}
				}
				return eps
			}(),
		},
		{
			name: "exceeds_max_underlay_endpoints",
			underlays: func() []*rcnpb.UnderlayEndpoint {
				eps := make([]*rcnpb.UnderlayEndpoint, keytable.MaxUnderlayEndpointsPerPeer+1)
				for i := range eps {
					eps[i] = &rcnpb.UnderlayEndpoint{Host: fmt.Sprintf("198.51.100.%d", i+1), Port: 51820}
				}
				return eps
			}(),
			wantErr: keytable.ErrInvalidUnderlay,
		},
	}

	for _, tc := range tests {
		t.Run(tc.name, func(t *testing.T) {
			t.Parallel()
			err := keytable.ValidatePeerRecord(basePeer(tc.underlays))
			if tc.wantErr == nil {
				if err != nil {
					t.Errorf("ValidatePeerRecord() unexpected error: %v", err)
				}
				return
			}
			if !errors.Is(err, tc.wantErr) {
				t.Errorf("ValidatePeerRecord() error = %v, want %v", err, tc.wantErr)
			}
		})
	}
}

func TestValidateKeyTableRejectsZeroDurationLease(t *testing.T) {
	t.Parallel()

	for _, tc := range []struct {
		name    string
		issued  int64
		expires int64
		wantErr error
	}{
		{name: "zero_zero", issued: 0, expires: 0, wantErr: keytable.ErrInvalidLease},
		{name: "equal_nonzero", issued: 100, expires: 100, wantErr: keytable.ErrInvalidLease},
		{name: "expires_before_issued", issued: 200, expires: 199, wantErr: keytable.ErrInvalidLease},
		{name: "strictly_positive_duration", issued: 100, expires: 101},
	} {
		t.Run(tc.name, func(t *testing.T) {
			t.Parallel()
			kt := &rcnpb.KeyTable{
				Epoch:         1,
				IssuedAtUnix:  tc.issued,
				ExpiresAtUnix: tc.expires,
			}
			err := keytable.ValidateKeyTable(kt)
			if tc.wantErr == nil {
				if err != nil {
					t.Errorf("ValidateKeyTable() unexpected error: %v", err)
				}
				return
			}
			if !errors.Is(err, tc.wantErr) {
				t.Errorf("ValidateKeyTable() error = %v, want %v", err, tc.wantErr)
			}
		})
	}
}

func TestValidateWGPublicKey(t *testing.T) {
	t.Parallel()

	// All 7 canonical low-order u-coordinates in [0, 2^255), tested with both
	// bit 255 = 0 and bit 255 = 1 (covering all 12 standard RFC 7748 low-order
	// points plus the two bit-255-set order-8 variants = 14 total).
	canonicalLowOrder := []struct {
		name string
		key  [keytable.WGKeySize]byte
	}{
		{
			name: "all_zero",
			key:  [keytable.WGKeySize]byte{},
		},
		{
			name: "order_4_one",
			key:  [keytable.WGKeySize]byte{0x01},
		},
		{
			name: "order_8_a",
			key: [keytable.WGKeySize]byte{
				0xe0, 0xeb, 0x7a, 0x7c, 0x3b, 0x41, 0xb8, 0xae,
				0x16, 0x56, 0xe3, 0xfa, 0xf1, 0x9f, 0xc4, 0x6a,
				0xda, 0x09, 0x8d, 0xeb, 0x9c, 0x32, 0xb1, 0xfd,
				0x86, 0x62, 0x05, 0x16, 0x5f, 0x49, 0xb8, 0x00,
			},
		},
		{
			name: "order_8_b",
			key: [keytable.WGKeySize]byte{
				0x5f, 0x9c, 0x95, 0xbc, 0xa3, 0x50, 0x8c, 0x24,
				0xb1, 0xd0, 0xb1, 0x55, 0x9c, 0x83, 0xef, 0x5b,
				0x04, 0x44, 0x5c, 0xc4, 0x58, 0x1c, 0x8e, 0x86,
				0xd8, 0x22, 0x4e, 0xdd, 0xd0, 0x9f, 0x11, 0x57,
			},
		},
		{
			name: "p_minus_1",
			key: [keytable.WGKeySize]byte{
				0xec, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
				0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
				0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
				0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0x7f,
			},
		},
		{
			name: "p_zero_mod_p",
			key: [keytable.WGKeySize]byte{
				0xed, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
				0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
				0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
				0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0x7f,
			},
		},
		{
			name: "p_plus_1_one_mod_p",
			key: [keytable.WGKeySize]byte{
				0xee, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
				0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
				0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
				0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0x7f,
			},
		},
	}

	for _, tc := range canonicalLowOrder {
		t.Run("low_order_"+tc.name, func(t *testing.T) {
			t.Parallel()
			if err := keytable.ValidateWGPublicKey(tc.key[:]); !errors.Is(err, keytable.ErrInvalidWGKey) {
				t.Errorf("ValidateWGPublicKey(%s) error = %v, want %v", tc.name, err, keytable.ErrInvalidWGKey)
			}
			peer := &rcnpb.PeerRecord{
				NodeId:      1,
				WgPublicKey: tc.key[:],
				MgmtIp:      &rcnpb.Ipv4Address{Address: keytable.IPv4(10, 253, 0, 1)},
			}
			if err := keytable.ValidatePeerRecord(peer); !errors.Is(err, keytable.ErrInvalidWGKey) {
				t.Errorf("ValidatePeerRecord(%s) error = %v, want %v", tc.name, err, keytable.ErrInvalidWGKey)
			}

			msbSet := tc.key
			msbSet[keytable.WGKeySize-1] |= 0x80
			if err := keytable.ValidateWGPublicKey(msbSet[:]); !errors.Is(err, keytable.ErrInvalidWGKey) {
				t.Errorf("ValidateWGPublicKey(%s|msb) error = %v, want %v", tc.name, err, keytable.ErrInvalidWGKey)
			}
		})
	}

	// Wrong lengths rejected.
	for _, badLen := range []int{0, 1, 31, 33} {
		if err := keytable.ValidateWGPublicKey(make([]byte, badLen)); !errors.Is(err, keytable.ErrInvalidWGKey) {
			t.Errorf("ValidateWGPublicKey(len=%d) error = %v, want %v", badLen, err, keytable.ErrInvalidWGKey)
		}
	}

	// Synthetic non-low-order keys and real X25519 keys must pass.
	for _, seed := range []byte{1, 2, 42, 255} {
		if err := keytable.ValidateWGPublicKey(makeWGKey(seed)); err != nil {
			t.Errorf("ValidateWGPublicKey(makeWGKey(%d)) unexpected error: %v", seed, err)
		}
	}
	priv, err := ecdh.X25519().GenerateKey(rand.Reader)
	if err != nil {
		t.Fatalf("ecdh.X25519().GenerateKey() error: %v", err)
	}
	if err := keytable.ValidateWGPublicKey(priv.PublicKey().Bytes()); err != nil {
		t.Errorf("ValidateWGPublicKey(real X25519 pubkey) unexpected error: %v", err)
	}

	// Non-canonical bit-255 set alias of a valid X25519 key must be rejected.
	bit255Alias := append([]byte(nil), priv.PublicKey().Bytes()...)
	bit255Alias[keytable.WGKeySize-1] |= 0x80
	if err := keytable.ValidateWGPublicKey(bit255Alias); !errors.Is(err, keytable.ErrInvalidWGKey) {
		t.Errorf("ValidateWGPublicKey(real X25519 pubkey | bit255) error = %v, want %v", err, keytable.ErrInvalidWGKey)
	}
	if err := keytable.ValidatePeerRecord(&rcnpb.PeerRecord{
		NodeId:      1,
		WgPublicKey: bit255Alias,
		MgmtIp:      &rcnpb.Ipv4Address{Address: keytable.IPv4(10, 253, 0, 1)},
	}); !errors.Is(err, keytable.ErrInvalidWGKey) {
		t.Errorf("ValidatePeerRecord(bit255 alias) error = %v, want %v", err, keytable.ErrInvalidWGKey)
	}

	// Non-canonical u >= 2^255 - 19 encodings (u = p, p+1, p+2, p+18) must be rejected,
	// while the highest valid canonical non-low-order point u = p - 2 is accepted.
	makeHighU := func(lsb byte) []byte {
		k := make([]byte, keytable.WGKeySize)
		k[0] = lsb
		for i := 1; i < keytable.WGKeySize-1; i++ {
			k[i] = 0xff
		}
		k[keytable.WGKeySize-1] = 0x7f
		return k
	}
	if err := keytable.ValidateWGPublicKey(makeHighU(0xeb)); err != nil {
		t.Errorf("ValidateWGPublicKey(u=p-2) unexpected error: %v", err)
	}
	for _, tc := range []struct {
		name string
		lsb  byte
	}{
		{name: "u_eq_p", lsb: 0xed},
		{name: "u_eq_p_plus_1", lsb: 0xee},
		{name: "u_eq_p_plus_2", lsb: 0xef},
		{name: "u_eq_p_plus_18", lsb: 0xff},
	} {
		t.Run("non_canonical_"+tc.name, func(t *testing.T) {
			t.Parallel()
			if err := keytable.ValidateWGPublicKey(makeHighU(tc.lsb)); !errors.Is(err, keytable.ErrInvalidWGKey) {
				t.Errorf("ValidateWGPublicKey(%s) error = %v, want %v", tc.name, err, keytable.ErrInvalidWGKey)
			}
		})
	}
}

func TestValidateRelayRegion(t *testing.T) {
	t.Parallel()

	makePeer := func(region string) *rcnpb.PeerRecord {
		return &rcnpb.PeerRecord{
			NodeId:      1,
			WgPublicKey: makeWGKey(1),
			MgmtIp:      &rcnpb.Ipv4Address{Address: keytable.IPv4(10, 253, 0, 1)},
			RelayRegion: region,
		}
	}

	valid := []struct {
		name   string
		region string
	}{
		{name: "empty", region: ""},
		{name: "single_letter", region: "a"},
		{name: "single_digit", region: "0"},
		{name: "us_west", region: "us-west"},
		{name: "eu_central_1", region: "eu-central-1"},
		{name: "max_64_chars", region: strings.Repeat("a", keytable.MaxRelayRegionLen)},
	}
	for _, tc := range valid {
		t.Run("valid_"+tc.name, func(t *testing.T) {
			t.Parallel()
			if err := keytable.ValidateRelayRegion(tc.region); err != nil {
				t.Errorf("ValidateRelayRegion(%q) unexpected error: %v", tc.region, err)
			}
			if err := keytable.ValidatePeerRecord(makePeer(tc.region)); err != nil {
				t.Errorf("ValidatePeerRecord(region=%q) unexpected error: %v", tc.region, err)
			}
		})
	}

	invalid := []struct {
		name   string
		region string
	}{
		{name: "oversized_65_chars", region: strings.Repeat("a", keytable.MaxRelayRegionLen+1)},
		{name: "uppercase", region: "US-West"},
		{name: "single_uppercase", region: "A"},
		{name: "single_hyphen", region: "-"},
		{name: "leading_hyphen", region: "-us-west"},
		{name: "trailing_hyphen", region: "us-west-"},
		{name: "underscore", region: "us_west"},
		{name: "dot", region: "us.west"},
		{name: "slash", region: "us/west"},
		{name: "interior_space", region: "us west"},
		{name: "leading_space", region: " us-west"},
		{name: "trailing_space", region: "us-west "},
		{name: "newline", region: "us-west\n"},
		{name: "crlf", region: "us-west\r\n"},
		{name: "tab", region: "us-west\t"},
		{name: "nul_byte", region: "us-west\x00"},
		{name: "control_char", region: "us-west\x1b"},
		{name: "non_ascii", region: "us-wést"},
	}
	for _, tc := range invalid {
		t.Run("invalid_"+tc.name, func(t *testing.T) {
			t.Parallel()
			if err := keytable.ValidateRelayRegion(tc.region); !errors.Is(err, keytable.ErrInvalidRelayRegion) {
				t.Errorf("ValidateRelayRegion(%q) error = %v, want %v", tc.region, err, keytable.ErrInvalidRelayRegion)
			}
			if err := keytable.ValidatePeerRecord(makePeer(tc.region)); !errors.Is(err, keytable.ErrInvalidRelayRegion) {
				t.Errorf("ValidatePeerRecord(region=%q) error = %v, want %v", tc.region, err, keytable.ErrInvalidRelayRegion)
			}
		})
	}
}

func TestValidateKeyTableAndDeltaNodeIDOrdering(t *testing.T) {
	t.Parallel()

	peer := func(id uint64, seed byte, lastOctet byte) *rcnpb.PeerRecord {
		return &rcnpb.PeerRecord{
			NodeId:      id,
			WgPublicKey: makeWGKey(seed),
			MgmtIp:      &rcnpb.Ipv4Address{Address: keytable.IPv4(10, 253, 0, lastOctet)},
		}
	}

	signer, err := keytable.GenerateSignerV1("ordering-test-v1")
	if err != nil {
		t.Fatalf("GenerateSignerV1() error: %v", err)
	}

	t.Run("unsorted_key_table_peers_rejected", func(t *testing.T) {
		t.Parallel()
		unsorted := &rcnpb.KeyTable{
			Epoch:         1,
			IssuedAtUnix:  100,
			ExpiresAtUnix: 200,
			SuiteVersion:  rcnpb.CryptoSuiteVersion_CRYPTO_SUITE_VERSION_V1,
			Peers: []*rcnpb.PeerRecord{
				peer(2, 2, 2),
				peer(1, 1, 1),
			},
		}
		if err := keytable.ValidateKeyTable(unsorted); !errors.Is(err, keytable.ErrUnsortedPeers) {
			t.Errorf("ValidateKeyTable(unsorted [2,1]) error = %v, want %v", err, keytable.ErrUnsortedPeers)
		}
		if _, err := signer.SignKeyTable(unsorted); !errors.Is(err, keytable.ErrUnsortedPeers) {
			t.Errorf("SignKeyTable(unsorted [2,1]) error = %v, want %v", err, keytable.ErrUnsortedPeers)
		}

		unsortedLater := &rcnpb.KeyTable{
			Epoch:         1,
			IssuedAtUnix:  100,
			ExpiresAtUnix: 200,
			SuiteVersion:  rcnpb.CryptoSuiteVersion_CRYPTO_SUITE_VERSION_V1,
			Peers: []*rcnpb.PeerRecord{
				peer(1, 1, 1),
				peer(3, 3, 3),
				peer(2, 2, 2),
			},
		}
		if err := keytable.ValidateKeyTable(unsortedLater); !errors.Is(err, keytable.ErrUnsortedPeers) {
			t.Errorf("ValidateKeyTable(unsorted [1,3,2]) error = %v, want %v", err, keytable.ErrUnsortedPeers)
		}

		// Duplicate node_id must still return ErrDuplicateNodeID (not ErrUnsortedPeers).
		dup := &rcnpb.KeyTable{
			Epoch:         1,
			IssuedAtUnix:  100,
			ExpiresAtUnix: 200,
			SuiteVersion:  rcnpb.CryptoSuiteVersion_CRYPTO_SUITE_VERSION_V1,
			Peers: []*rcnpb.PeerRecord{
				peer(2, 1, 1),
				peer(2, 2, 2),
			},
		}
		if err := keytable.ValidateKeyTable(dup); !errors.Is(err, keytable.ErrDuplicateNodeID) {
			t.Errorf("ValidateKeyTable(duplicate [2,2]) error = %v, want %v", err, keytable.ErrDuplicateNodeID)
		}
	})

	t.Run("unsorted_delta_upserted_peers_rejected", func(t *testing.T) {
		t.Parallel()
		delta := &rcnpb.KeyTableDelta{
			BaseEpoch:       1,
			NewEpoch:        2,
			IssuedAtUnix:    100,
			ExpiresAtUnix:   200,
			SuiteVersion:    rcnpb.CryptoSuiteVersion_CRYPTO_SUITE_VERSION_V1,
			UpsertedPeers:   []*rcnpb.PeerRecord{peer(5, 5, 5), peer(3, 3, 3)},
			FullTableSha384: make([]byte, 48),
		}
		if err := keytable.ValidateKeyTableDelta(delta); !errors.Is(err, keytable.ErrUnsortedPeers) {
			t.Errorf("ValidateKeyTableDelta(unsorted upserts) error = %v, want %v", err, keytable.ErrUnsortedPeers)
		}
		if _, err := signer.SignKeyTableDelta(delta); !errors.Is(err, keytable.ErrUnsortedPeers) {
			t.Errorf("SignKeyTableDelta(unsorted upserts) error = %v, want %v", err, keytable.ErrUnsortedPeers)
		}

		// Duplicate upserted node_id must still return ErrInvalidDelta.
		dupDelta := proto.Clone(delta).(*rcnpb.KeyTableDelta)
		dupDelta.UpsertedPeers = []*rcnpb.PeerRecord{peer(3, 3, 3), peer(3, 4, 4)}
		if err := keytable.ValidateKeyTableDelta(dupDelta); !errors.Is(err, keytable.ErrInvalidDelta) {
			t.Errorf("ValidateKeyTableDelta(duplicate upserts) error = %v, want %v", err, keytable.ErrInvalidDelta)
		}
	})

	t.Run("unsorted_delta_removed_node_ids_rejected", func(t *testing.T) {
		t.Parallel()
		delta := &rcnpb.KeyTableDelta{
			BaseEpoch:       1,
			NewEpoch:        2,
			IssuedAtUnix:    100,
			ExpiresAtUnix:   200,
			SuiteVersion:    rcnpb.CryptoSuiteVersion_CRYPTO_SUITE_VERSION_V1,
			RemovedNodeIds:  []uint64{10, 4},
			FullTableSha384: make([]byte, 48),
		}
		if err := keytable.ValidateKeyTableDelta(delta); !errors.Is(err, keytable.ErrUnsortedPeers) {
			t.Errorf("ValidateKeyTableDelta(unsorted removed) error = %v, want %v", err, keytable.ErrUnsortedPeers)
		}
		if _, err := signer.SignKeyTableDelta(delta); !errors.Is(err, keytable.ErrUnsortedPeers) {
			t.Errorf("SignKeyTableDelta(unsorted removed) error = %v, want %v", err, keytable.ErrUnsortedPeers)
		}

		// Duplicate removed node_id must still return ErrInvalidDelta.
		dupDelta := proto.Clone(delta).(*rcnpb.KeyTableDelta)
		dupDelta.RemovedNodeIds = []uint64{4, 4}
		if err := keytable.ValidateKeyTableDelta(dupDelta); !errors.Is(err, keytable.ErrInvalidDelta) {
			t.Errorf("ValidateKeyTableDelta(duplicate removed) error = %v, want %v", err, keytable.ErrInvalidDelta)
		}
	})
}

func TestApplyDelta_DivergedBaseCollisionsReturnDigestMismatch(t *testing.T) {
	t.Parallel()

	peer1 := &rcnpb.PeerRecord{
		NodeId:      1,
		WgPublicKey: makeWGKey(1),
		MgmtIp:      &rcnpb.Ipv4Address{Address: keytable.IPv4(10, 253, 0, 1)},
		Username:    "alice",
	}
	peer2 := &rcnpb.PeerRecord{
		NodeId:      2,
		WgPublicKey: makeWGKey(2),
		MgmtIp:      &rcnpb.Ipv4Address{Address: keytable.IPv4(10, 253, 0, 2)},
		ClientIps:   []*rcnpb.Ipv4Address{{Address: keytable.IPv4(10, 128, 0, 2)}},
		Username:    "bob",
	}

	authBase := &rcnpb.KeyTable{
		Epoch:         5,
		IssuedAtUnix:  1000,
		ExpiresAtUnix: 2000,
		SuiteVersion:  rcnpb.CryptoSuiteVersion_CRYPTO_SUITE_VERSION_V1,
		Peers:         []*rcnpb.PeerRecord{proto.Clone(peer1).(*rcnpb.PeerRecord)},
	}
	authNext := &rcnpb.KeyTable{
		Epoch:         6,
		IssuedAtUnix:  1000,
		ExpiresAtUnix: 2000,
		SuiteVersion:  rcnpb.CryptoSuiteVersion_CRYPTO_SUITE_VERSION_V1,
		Peers: []*rcnpb.PeerRecord{
			proto.Clone(peer1).(*rcnpb.PeerRecord),
			proto.Clone(peer2).(*rcnpb.PeerRecord),
		},
	}

	delta, err := keytable.ComputeDelta(authBase, authNext)
	if err != nil {
		t.Fatalf("ComputeDelta() error: %v", err)
	}

	cases := []struct {
		name      string
		stalePeer *rcnpb.PeerRecord
		wantVal   error
	}{
		{
			name: "overlapping_mgmt_ip",
			stalePeer: &rcnpb.PeerRecord{
				NodeId:      3,
				WgPublicKey: makeWGKey(3),
				MgmtIp:      &rcnpb.Ipv4Address{Address: keytable.IPv4(10, 253, 0, 2)},
				Username:    "stale-ip",
			},
			wantVal: keytable.ErrOverlappingIP,
		},
		{
			name: "overlapping_client_ip",
			stalePeer: &rcnpb.PeerRecord{
				NodeId:      3,
				WgPublicKey: makeWGKey(3),
				MgmtIp:      &rcnpb.Ipv4Address{Address: keytable.IPv4(10, 253, 0, 3)},
				ClientIps:   []*rcnpb.Ipv4Address{{Address: keytable.IPv4(10, 128, 0, 2)}},
				Username:    "stale-client-ip",
			},
			wantVal: keytable.ErrOverlappingIP,
		},
		{
			name: "duplicate_wg_key",
			stalePeer: &rcnpb.PeerRecord{
				NodeId:      3,
				WgPublicKey: makeWGKey(2),
				MgmtIp:      &rcnpb.Ipv4Address{Address: keytable.IPv4(10, 253, 0, 3)},
				Username:    "stale-wg",
			},
			wantVal: keytable.ErrDuplicateWGKey,
		},
		{
			name: "duplicate_username",
			stalePeer: &rcnpb.PeerRecord{
				NodeId:      3,
				WgPublicKey: makeWGKey(3),
				MgmtIp:      &rcnpb.Ipv4Address{Address: keytable.IPv4(10, 253, 0, 3)},
				Username:    "bob",
			},
			wantVal: keytable.ErrDuplicateUsername,
		},
	}

	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			t.Parallel()

			divergedBase := &rcnpb.KeyTable{
				Epoch:         5,
				IssuedAtUnix:  1000,
				ExpiresAtUnix: 2000,
				SuiteVersion:  rcnpb.CryptoSuiteVersion_CRYPTO_SUITE_VERSION_V1,
				Peers: []*rcnpb.PeerRecord{
					proto.Clone(peer1).(*rcnpb.PeerRecord),
					proto.Clone(tc.stalePeer).(*rcnpb.PeerRecord),
				},
			}
			if err := keytable.ValidateKeyTable(divergedBase); err != nil {
				t.Fatalf("ValidateKeyTable(divergedBase) unexpected error: %v", err)
			}

			// Because divergedBase does not match authBase, the post-delta table
			// digest mismatches delta.FullTableSha384; ApplyDelta MUST return
			// ErrDeltaDigestMismatch so Syncer and relay.KeyTableFilter trigger
			// an immediate full resync rather than stalling on a collision error.
			if _, err := keytable.ApplyDelta(divergedBase, delta); !errors.Is(err, keytable.ErrDeltaDigestMismatch) {
				t.Errorf("ApplyDelta(divergedBase, %s) error = %v, want %v", tc.name, err, keytable.ErrDeltaDigestMismatch)
			}

			// Fail-closed invariant check: if a delta's FullTableSha384 actually
			// commits to the invalid colliding table, ApplyDelta MUST still reject
			// it with the underlying ValidateKeyTable error.
			collidingNext := &rcnpb.KeyTable{
				Epoch:         6,
				IssuedAtUnix:  1000,
				ExpiresAtUnix: 2000,
				SuiteVersion:  rcnpb.CryptoSuiteVersion_CRYPTO_SUITE_VERSION_V1,
				Peers: []*rcnpb.PeerRecord{
					proto.Clone(peer1).(*rcnpb.PeerRecord),
					proto.Clone(peer2).(*rcnpb.PeerRecord),
					proto.Clone(tc.stalePeer).(*rcnpb.PeerRecord),
				},
			}
			matchingDigest, err := keytable.CanonicalKeyTableSHA384(collidingNext)
			if err != nil {
				t.Fatalf("CanonicalKeyTableSHA384(collidingNext) error: %v", err)
			}
			matchingDelta := proto.Clone(delta).(*rcnpb.KeyTableDelta)
			matchingDelta.FullTableSha384 = matchingDigest[:]
			if _, err := keytable.ApplyDelta(divergedBase, matchingDelta); !errors.Is(err, tc.wantVal) {
				t.Errorf("ApplyDelta(matching digest invalid table, %s) error = %v, want %v", tc.name, err, tc.wantVal)
			}
		})
	}
}

func TestVerifyAndApplyDelta_NilBaseVerifiesBeforeErrNilKeyTable(t *testing.T) {
	t.Parallel()

	signer, err := keytable.GenerateSignerV1("verify-delta-nil-base-v1")
	if err != nil {
		t.Fatalf("GenerateSignerV1() error: %v", err)
	}
	verifier, err := keytable.NewVerifier(rcnpb.CryptoSuiteVersion_CRYPTO_SUITE_VERSION_V1, signer.PublicKeyV1())
	if err != nil {
		t.Fatalf("NewVerifier() error: %v", err)
	}

	now := time.Unix(1500, 0).UTC()
	baseKT := &rcnpb.KeyTable{
		Epoch:         1,
		IssuedAtUnix:  1000,
		ExpiresAtUnix: 2000,
		SuiteVersion:  rcnpb.CryptoSuiteVersion_CRYPTO_SUITE_VERSION_V1,
		Peers: []*rcnpb.PeerRecord{
			{
				NodeId:      1,
				WgPublicKey: makeWGKey(1),
				MgmtIp:      &rcnpb.Ipv4Address{Address: keytable.IPv4(10, 253, 0, 1)},
				Username:    "alice",
			},
		},
	}
	nextKT := &rcnpb.KeyTable{
		Epoch:         2,
		IssuedAtUnix:  1000,
		ExpiresAtUnix: 2000,
		SuiteVersion:  rcnpb.CryptoSuiteVersion_CRYPTO_SUITE_VERSION_V1,
		Peers: []*rcnpb.PeerRecord{
			{
				NodeId:      1,
				WgPublicKey: makeWGKey(1),
				MgmtIp:      &rcnpb.Ipv4Address{Address: keytable.IPv4(10, 253, 0, 1)},
				Username:    "alice",
			},
			{
				NodeId:      2,
				WgPublicKey: makeWGKey(2),
				MgmtIp:      &rcnpb.Ipv4Address{Address: keytable.IPv4(10, 253, 0, 2)},
				Username:    "bob",
			},
		},
	}

	delta, err := keytable.ComputeDelta(baseKT, nextKT)
	if err != nil {
		t.Fatalf("ComputeDelta() error: %v", err)
	}
	validSigned, err := signer.SignKeyTableDelta(delta)
	if err != nil {
		t.Fatalf("SignKeyTableDelta() error: %v", err)
	}

	// Tampered signature over valid payload.
	tampered := proto.Clone(validSigned).(*rcnpb.SignedKeyTableDelta)
	tampered.Signatures[0].Signature[0] ^= 0xff

	// Signed delta with structurally invalid FullTableSha384 (bypassing SignKeyTableDelta pre-check).
	badStructDelta := proto.Clone(delta).(*rcnpb.KeyTableDelta)
	badStructDelta.FullTableSha384 = []byte{0x01, 0x02}
	badPayload, err := proto.MarshalOptions{Deterministic: true}.Marshal(badStructDelta)
	if err != nil {
		t.Fatalf("Marshal(badStructDelta) error: %v", err)
	}
	ecdsaSig, mldsaSig, err := signer.SignPayloadV1(keytable.V1DeltaDomainContext, badPayload)
	if err != nil {
		t.Fatalf("SignPayloadV1(badStructDelta) error: %v", err)
	}
	signedBadStruct := &rcnpb.SignedKeyTableDelta{
		CanonicalPayload: badPayload,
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

	cases := []struct {
		name    string
		sdelta  *rcnpb.SignedKeyTableDelta
		now     time.Time
		wantErr error
	}{
		{
			name:    "nil_signed_delta",
			sdelta:  nil,
			now:     now,
			wantErr: keytable.ErrNilSignedDelta,
		},
		{
			name:    "empty_unsigned_suite_downgrade",
			sdelta:  &rcnpb.SignedKeyTableDelta{},
			now:     now,
			wantErr: keytable.ErrSuiteDowngrade,
		},
		{
			name: "v1_unsigned_delta",
			sdelta: &rcnpb.SignedKeyTableDelta{
				CanonicalPayload: validSigned.CanonicalPayload,
				SuiteVersion:     rcnpb.CryptoSuiteVersion_CRYPTO_SUITE_VERSION_V1,
			},
			now:     now,
			wantErr: keytable.ErrInvalidSignatureSet,
		},
		{
			name:    "tampered_signature",
			sdelta:  tampered,
			now:     now,
			wantErr: keytable.ErrInvalidSignature,
		},
		{
			name:    "expired_signed_delta",
			sdelta:  validSigned,
			now:     time.Unix(2001, 0).UTC(),
			wantErr: keytable.ErrLeaseExpired,
		},
		{
			name:    "structurally_invalid_signed_delta",
			sdelta:  signedBadStruct,
			now:     now,
			wantErr: keytable.ErrInvalidDelta,
		},
	}

	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			t.Parallel()
			_, err := verifier.VerifyAndApplyDelta(nil, tc.sdelta, tc.now)
			if errors.Is(err, keytable.ErrNilKeyTable) {
				t.Fatalf("VerifyAndApplyDelta(nil, %s) returned ErrNilKeyTable; must verify delta before checking base == nil", tc.name)
			}
			if !errors.Is(err, tc.wantErr) {
				t.Fatalf("VerifyAndApplyDelta(nil, %s) error = %v, want %v", tc.name, err, tc.wantErr)
			}
		})
	}

	// Once signature, suite, lease, and structural checks all succeed, nil base
	// MUST return ErrNilKeyTable so callers can trigger a full-table resync.
	if _, err := verifier.VerifyAndApplyDelta(nil, validSigned, now); !errors.Is(err, keytable.ErrNilKeyTable) {
		t.Fatalf("VerifyAndApplyDelta(nil, validSigned) error = %v, want %v", err, keytable.ErrNilKeyTable)
	}
}
