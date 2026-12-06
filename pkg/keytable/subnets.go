// Package keytable implements Retrocomp Network (RCN) overlay subnet rules,
// WireGuard cryptokey-routing table validation and indexing, versioned hybrid
// post-quantum (ECDSA P-384 + ML-DSA-65) signing and verification, and client
// IP allocation TTL state transitions matching the verified Rocq model in formal/.
package keytable

import (
	"fmt"
	"net/netip"
)

const (
	serviceSubnetStart uint32 = 10<<24 | 254<<16
	serviceSubnetEnd   uint32 = 10<<24 | 255<<16

	mgmtSubnetStart uint32 = 10<<24 | 253<<16
	mgmtSubnetEnd   uint32 = 10<<24 | 254<<16

	clientSubnetStart uint32 = 10<<24 | 128<<16
	clientSubnetEnd   uint32 = 10<<24 | 192<<16

	// RPCServerIP is the fixed overlay address of the RCN RPC server (10.254.254.254).
	RPCServerIP uint32 = 10<<24 | 254<<16 | 254<<8 | 254

	// DNSServerIP is the fixed overlay address of the RCN DNS server (10.254.254.253).
	DNSServerIP uint32 = 10<<24 | 254<<16 | 254<<8 | 253
)

// Overlay subnets matching formal/Types.v. All three ranges are pairwise disjoint
// subsets of RFC 1918 10.0.0.0/8.
var (
	ServiceSubnet = netip.MustParsePrefix("10.254.0.0/16")
	MgmtSubnet    = netip.MustParsePrefix("10.253.0.0/16")
	ClientSubnet  = netip.MustParsePrefix("10.128.0.0/10")
)

// IPv4 packs four octets into a big-endian uint32 overlay IPv4 address.
func IPv4(a, b, c, d byte) uint32 {
	return uint32(a)<<24 | uint32(b)<<16 | uint32(c)<<8 | uint32(d)
}

// IsServiceIP reports whether ip falls within ServiceSubnet (10.254.0.0/16).
func IsServiceIP(ip uint32) bool {
	return ip >= serviceSubnetStart && ip < serviceSubnetEnd
}

// IsMgmtIP reports whether ip falls within MgmtSubnet (10.253.0.0/16).
func IsMgmtIP(ip uint32) bool {
	return ip >= mgmtSubnetStart && ip < mgmtSubnetEnd
}

// IsClientIP reports whether ip falls within ClientSubnet (10.128.0.0/10).
func IsClientIP(ip uint32) bool {
	return ip >= clientSubnetStart && ip < clientSubnetEnd
}

// FormatIPv4 formats a big-endian uint32 IPv4 address in dotted-quad notation.
func FormatIPv4(ip uint32) string {
	return fmt.Sprintf("%d.%d.%d.%d", byte(ip>>24), byte(ip>>16), byte(ip>>8), byte(ip))
}
