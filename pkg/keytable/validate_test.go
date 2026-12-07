package keytable_test

import (
	"errors"
	"strings"
	"testing"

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
