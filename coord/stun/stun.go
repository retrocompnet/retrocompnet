// Package stun implements an RFC 5389 STUN Binding server and client using
// pure Go standard library packages for NAT underlay endpoint discovery.
package stun

import (
	"context"
	"crypto/rand"
	"encoding/binary"
	"errors"
	"fmt"
	"net"
	"net/netip"
	"sync/atomic"
	"time"
)

// RFC 5389 STUN protocol constants.
const (
	MagicCookie          uint32 = 0x2112A442
	HeaderSize                  = 20
	MethodBindingRequest uint16 = 0x0001
	MethodBindingSuccess uint16 = 0x0101
	AttrMappedAddress    uint16 = 0x0001
	AttrXORMappedAddress uint16 = 0x0020
)

const (
	familyIPv4 byte = 0x01
	familyIPv6 byte = 0x02

	ipv4AttrValueLen = 8
	ipv6AttrValueLen = 20

	maxUDPPacketSize     = 2048
	defaultClientTimeout = 5 * time.Second

	// DefaultPerIPRateLimit is the default sustained STUN Binding Request rate
	// allowed per source IP address (requests/second).
	DefaultPerIPRateLimit = 20.0
	// DefaultPerIPBurst is the default token-bucket burst per source IP.
	DefaultPerIPBurst = 20
	// DefaultGlobalRateLimit is the default sustained STUN Binding Request rate
	// allowed across all source IPs combined (requests/second).
	DefaultGlobalRateLimit = 1000.0
	// DefaultGlobalBurst is the default global token-bucket burst.
	DefaultGlobalBurst = 1000
	// DefaultMaxTrackedIPs is the fixed bucket count of the keyed hashed
	// per-source-IP token-bucket table (power of two).
	DefaultMaxTrackedIPs = 4096
)

// Sentinel errors returned by STUN message parsers.
var (
	ErrShortPacket        = errors.New("stun: packet shorter than 20-byte header")
	ErrInvalidHeader      = errors.New("stun: invalid STUN header")
	ErrInvalidMagicCookie = errors.New("stun: invalid magic cookie")
	ErrUnexpectedType     = errors.New("stun: unexpected message type")
	ErrLengthMismatch     = errors.New("stun: declared message length does not match packet")
	ErrTransactionID      = errors.New("stun: transaction ID mismatch")
	ErrInvalidAttribute   = errors.New("stun: invalid or truncated attribute")
	ErrNoMappedAddress    = errors.New("stun: response missing mapped address attribute")
)

// BuildBindingRequest encodes a 20-byte RFC 5389 STUN Binding Request with the
// provided 96-bit transaction ID.
func BuildBindingRequest(txID [12]byte) []byte {
	pkt := make([]byte, HeaderSize)
	binary.BigEndian.PutUint16(pkt[0:2], MethodBindingRequest)
	binary.BigEndian.PutUint16(pkt[2:4], 0)
	binary.BigEndian.PutUint32(pkt[4:8], MagicCookie)
	copy(pkt[8:20], txID[:])
	return pkt
}

// ParseBindingRequest validates an RFC 5389 STUN Binding Request packet and
// returns its 96-bit transaction ID.
func ParseBindingRequest(pkt []byte) ([12]byte, error) {
	var zero [12]byte
	txID, body, err := parseHeader(pkt, MethodBindingRequest)
	if err != nil {
		return zero, err
	}
	if err := validateAttributeFraming(body); err != nil {
		return zero, err
	}
	return txID, nil
}

// BuildBindingResponse encodes an RFC 5389 STUN Binding Success Response
// containing an XOR-MAPPED-ADDRESS attribute for addr. IPv4-mapped IPv6
// addresses are unmapped to IPv4 before encoding.
func BuildBindingResponse(txID [12]byte, addr netip.AddrPort) ([]byte, error) {
	if !addr.IsValid() || !addr.Addr().IsValid() {
		return nil, errors.New("stun: valid address and port are required")
	}
	ip := addr.Addr().Unmap()
	port := addr.Port()
	xPort := port ^ uint16(MagicCookie>>16)

	var magicBytes [4]byte
	binary.BigEndian.PutUint32(magicBytes[:], MagicCookie)

	var attrValLen int
	if ip.Is4() {
		attrValLen = ipv4AttrValueLen
	} else if ip.Is6() {
		attrValLen = ipv6AttrValueLen
	} else {
		return nil, fmt.Errorf("stun: unsupported address family for %s", ip)
	}

	msgLen := 4 + attrValLen
	pkt := make([]byte, HeaderSize+msgLen)
	binary.BigEndian.PutUint16(pkt[0:2], MethodBindingSuccess)
	binary.BigEndian.PutUint16(pkt[2:4], uint16(msgLen))
	binary.BigEndian.PutUint32(pkt[4:8], MagicCookie)
	copy(pkt[8:20], txID[:])

	attr := pkt[HeaderSize:]
	binary.BigEndian.PutUint16(attr[0:2], AttrXORMappedAddress)
	binary.BigEndian.PutUint16(attr[2:4], uint16(attrValLen))
	attr[4] = 0x00 // Reserved byte per RFC 5389 Section 15.2.
	binary.BigEndian.PutUint16(attr[6:8], xPort)

	if ip.Is4() {
		attr[5] = familyIPv4
		raw4 := ip.As4()
		for i := range 4 {
			attr[8+i] = raw4[i] ^ magicBytes[i]
		}
		return pkt, nil
	}

	attr[5] = familyIPv6
	raw16 := ip.As16()
	for i := range 4 {
		attr[8+i] = raw16[i] ^ magicBytes[i]
	}
	for i := range 12 {
		attr[12+i] = raw16[4+i] ^ txID[i]
	}
	return pkt, nil
}

// ParseBindingResponse validates an RFC 5389 STUN Binding Success Response
// against expectedTxID and extracts the observed address from
// XOR-MAPPED-ADDRESS (preferring it over MAPPED-ADDRESS when both are present).
func ParseBindingResponse(pkt []byte, expectedTxID [12]byte) (netip.AddrPort, error) {
	txID, body, err := parseHeader(pkt, MethodBindingSuccess)
	if err != nil {
		return netip.AddrPort{}, err
	}
	if txID != expectedTxID {
		return netip.AddrPort{}, ErrTransactionID
	}

	var xorAddr netip.AddrPort
	var hasXOR bool
	var mappedAddr netip.AddrPort
	var hasMapped bool

	for offset := 0; offset < len(body); {
		if len(body)-offset < 4 {
			return netip.AddrPort{}, fmt.Errorf("%w: truncated attribute header at offset %d", ErrInvalidAttribute, offset)
		}
		attrType := binary.BigEndian.Uint16(body[offset : offset+2])
		attrLen := int(binary.BigEndian.Uint16(body[offset+2 : offset+4]))
		valStart := offset + 4
		paddedLen := (attrLen + 3) &^ 3
		if attrLen > len(body)-valStart || paddedLen > len(body)-valStart {
			return netip.AddrPort{}, fmt.Errorf("%w: attribute 0x%04x length %d exceeds body", ErrInvalidAttribute, attrType, attrLen)
		}
		val := body[valStart : valStart+attrLen]

		switch attrType {
		case AttrXORMappedAddress:
			addr, decErr := decodeAddressAttr(val, txID, true)
			if decErr != nil {
				return netip.AddrPort{}, decErr
			}
			xorAddr = addr
			hasXOR = true
		case AttrMappedAddress:
			addr, decErr := decodeAddressAttr(val, txID, false)
			if decErr != nil {
				return netip.AddrPort{}, decErr
			}
			mappedAddr = addr
			hasMapped = true
		}

		offset = valStart + paddedLen
	}

	if hasXOR {
		return xorAddr, nil
	}
	if hasMapped {
		return mappedAddr, nil
	}
	return netip.AddrPort{}, ErrNoMappedAddress
}

// Server serves RFC 5389 STUN Binding Requests over UDP, responding with the
// caller's observed XOR-MAPPED-ADDRESS and dropping malformed packets safely.
// The zero value is ready to use with default per-IP and global rate limits.
type Server struct {
	Requests       atomic.Uint64
	Responses      atomic.Uint64
	InvalidPackets atomic.Uint64
	RateLimited    atomic.Uint64

	// Optional token-bucket rate-limiting configuration. Zero values use
	// package defaults (DefaultPerIPRateLimit, DefaultPerIPBurst,
	// DefaultGlobalRateLimit, DefaultGlobalBurst, DefaultMaxTrackedIPs).
	PerIPRateLimit   float64
	PerIPBurst       int
	GlobalRateLimit  float64
	GlobalBurst      int
	MaxTrackedIPs    int
	DisableRateLimit bool
	// Now optionally overrides time.Now for rate-limiting (primarily for tests).
	Now func() time.Time
}

type tokenBucket struct {
	tokens   float64
	lastTime time.Time
}

func (b *tokenBucket) refill(now time.Time, rate, burst float64) {
	if b.lastTime.IsZero() {
		b.tokens = burst
		b.lastTime = now
		return
	}
	if elapsed := now.Sub(b.lastTime).Seconds(); elapsed > 0 {
		b.tokens = min(burst, b.tokens+elapsed*rate)
		b.lastTime = now
	}
}

type stunRateLimiter struct {
	perIPRate   float64
	perIPBurst  float64
	globalRate  float64
	globalBurst float64
	seed        uint64

	global  tokenBucket
	buckets [DefaultMaxTrackedIPs]tokenBucket
}

func newSTUNRateLimiter(s *Server) *stunRateLimiter {
	if s.DisableRateLimit {
		return nil
	}
	perIPRate := s.PerIPRateLimit
	if perIPRate <= 0 {
		perIPRate = DefaultPerIPRateLimit
	}
	perIPBurst := float64(s.PerIPBurst)
	if perIPBurst <= 0 {
		perIPBurst = DefaultPerIPBurst
	}
	globalRate := s.GlobalRateLimit
	if globalRate <= 0 {
		globalRate = DefaultGlobalRateLimit
	}
	globalBurst := float64(s.GlobalBurst)
	if globalBurst <= 0 {
		globalBurst = DefaultGlobalBurst
	}
	var seedBuf [8]byte
	if _, err := rand.Read(seedBuf[:]); err != nil {
		binary.LittleEndian.PutUint64(seedBuf[:], uint64(time.Now().UnixNano()))
	}
	return &stunRateLimiter{
		perIPRate:   perIPRate,
		perIPBurst:  perIPBurst,
		globalRate:  globalRate,
		globalBurst: globalBurst,
		seed:        binary.LittleEndian.Uint64(seedBuf[:]),
	}
}

func (l *stunRateLimiter) bucketIndex(ip netip.Addr) uint64 {
	ip = ip.Unmap()
	const (
		fnvOffset64 uint64 = 14695981039346656037
		fnvPrime64  uint64 = 1099511628211
	)
	h := fnvOffset64 ^ l.seed
	h *= fnvPrime64
	if ip.Is4() {
		raw := ip.As4()
		h ^= 4
		h *= fnvPrime64
		for _, b := range raw {
			h ^= uint64(b)
			h *= fnvPrime64
		}
	} else {
		raw := ip.As16()
		h ^= 16
		h *= fnvPrime64
		for _, b := range raw {
			h ^= uint64(b)
			h *= fnvPrime64
		}
	}
	h ^= h >> 30
	h *= 0xbf58476d1ce4e5b9
	h ^= h >> 27
	h *= 0x94d049bb133111eb
	h ^= h >> 31
	return h & (DefaultMaxTrackedIPs - 1)
}

func (l *stunRateLimiter) allow(now time.Time, ip netip.Addr) bool {
	if l == nil {
		return true
	}
	// Check the global token bucket FIRST so a global flood cannot drain per-IP
	// buckets.
	l.global.refill(now, l.globalRate, l.globalBurst)
	if l.global.tokens < 1.0 {
		return false
	}

	b := &l.buckets[l.bucketIndex(ip)]
	b.refill(now, l.perIPRate, l.perIPBurst)
	if b.tokens < 1.0 {
		return false
	}

	b.tokens -= 1.0
	l.global.tokens -= 1.0
	return true
}

// NewServer constructs a ready-to-use STUN Server.
func NewServer() *Server {
	return &Server{}
}

// ListenAndServe binds a UDP socket on addr and serves STUN Binding Requests
// until ctx is canceled or a fatal socket error occurs.
func (s *Server) ListenAndServe(ctx context.Context, addr string) error {
	lc := net.ListenConfig{}
	pc, err := lc.ListenPacket(ctx, "udp", addr)
	if err != nil {
		return fmt.Errorf("stun: listen UDP %q: %w", addr, err)
	}
	udpConn, ok := pc.(*net.UDPConn)
	if !ok {
		_ = pc.Close() // Non-UDP listener cannot serve STUN.
		return fmt.Errorf("stun: listener %q is not a UDP socket", addr)
	}
	defer func() {
		// Best-effort cleanup when exiting ListenAndServe.
		_ = udpConn.Close()
	}()
	return s.Serve(ctx, udpConn)
}

// Serve handles STUN Binding Requests on conn until ctx is canceled, conn is
// closed, or a non-timeout read error occurs.
func (s *Server) Serve(ctx context.Context, conn *net.UDPConn) error {
	if conn == nil {
		return errors.New("stun: UDP connection is required")
	}
	if err := ctx.Err(); err != nil {
		return err
	}

	done := make(chan struct{})
	watchDone := make(chan struct{})
	go func() {
		defer close(watchDone)
		select {
		case <-ctx.Done():
			// Wake blocked ReadFromUDPAddrPort immediately on context cancel.
			_ = conn.SetReadDeadline(time.Now())
		case <-done:
		}
	}()
	defer func() {
		close(done)
		<-watchDone
	}()

	limiter := newSTUNRateLimiter(s)
	nowFn := s.Now
	if nowFn == nil {
		nowFn = time.Now
	}
	buf := make([]byte, maxUDPPacketSize)
	for {
		n, remoteAddr, err := conn.ReadFromUDPAddrPort(buf)
		if err != nil {
			if ctxErr := ctx.Err(); ctxErr != nil {
				return ctxErr
			}
			if errors.Is(err, net.ErrClosed) {
				return nil
			}
			var netErr net.Error
			if errors.As(err, &netErr) && netErr.Timeout() {
				continue
			}
			return fmt.Errorf("stun: read UDP packet: %w", err)
		}

		txID, parseErr := ParseBindingRequest(buf[:n])
		if parseErr != nil {
			s.InvalidPackets.Add(1)
			continue
		}
		if !limiter.allow(nowFn(), remoteAddr.Addr().Unmap()) {
			s.RateLimited.Add(1)
			continue
		}
		s.Requests.Add(1)

		resp, buildErr := BuildBindingResponse(txID, remoteAddr)
		if buildErr != nil {
			s.InvalidPackets.Add(1)
			continue
		}
		if _, writeErr := conn.WriteToUDPAddrPort(resp, remoteAddr); writeErr != nil {
			if ctxErr := ctx.Err(); ctxErr != nil {
				return ctxErr
			}
			if errors.Is(writeErr, net.ErrClosed) {
				return nil
			}
			continue
		}
		s.Responses.Add(1)
	}
}

// DiscoverUnderlay sends a STUN Binding Request to serverAddr over UDP and
// returns the server-observed public IP address and UDP port.
func DiscoverUnderlay(ctx context.Context, serverAddr string) (netip.AddrPort, error) {
	dialer := &net.Dialer{}
	conn, err := dialer.DialContext(ctx, "udp", serverAddr)
	if err != nil {
		return netip.AddrPort{}, fmt.Errorf("stun: dial %q: %w", serverAddr, err)
	}
	defer func() {
		// Best-effort cleanup of ephemeral client UDP socket.
		_ = conn.Close()
	}()
	return DiscoverUnderlayConn(ctx, conn)
}

// DiscoverUnderlayConn sends a STUN Binding Request over an existing connected
// UDP net.Conn and returns the server-observed public IP address and UDP port.
func DiscoverUnderlayConn(ctx context.Context, conn net.Conn) (netip.AddrPort, error) {
	if conn == nil {
		return netip.AddrPort{}, errors.New("stun: connection is required")
	}
	if err := ctx.Err(); err != nil {
		return netip.AddrPort{}, err
	}

	deadline, hasDeadline := ctx.Deadline()
	if !hasDeadline {
		deadline = time.Now().Add(defaultClientTimeout)
	}
	if err := conn.SetDeadline(deadline); err != nil {
		return netip.AddrPort{}, fmt.Errorf("stun: set socket deadline: %w", err)
	}

	done := make(chan struct{})
	watchDone := make(chan struct{})
	go func() {
		defer close(watchDone)
		select {
		case <-ctx.Done():
			// Unblock pending I/O immediately when ctx is canceled.
			_ = conn.SetDeadline(time.Now())
		case <-done:
		}
	}()
	defer func() {
		close(done)
		<-watchDone
	}()

	var txID [12]byte
	if _, err := rand.Read(txID[:]); err != nil {
		return netip.AddrPort{}, fmt.Errorf("stun: generate transaction ID: %w", err)
	}

	req := BuildBindingRequest(txID)
	if _, err := conn.Write(req); err != nil {
		if ctxErr := ctx.Err(); ctxErr != nil {
			return netip.AddrPort{}, ctxErr
		}
		return netip.AddrPort{}, fmt.Errorf("stun: send binding request: %w", err)
	}

	buf := make([]byte, maxUDPPacketSize)
	n, err := conn.Read(buf)
	if err != nil {
		if ctxErr := ctx.Err(); ctxErr != nil {
			return netip.AddrPort{}, ctxErr
		}
		return netip.AddrPort{}, fmt.Errorf("stun: read binding response: %w", err)
	}

	addr, err := ParseBindingResponse(buf[:n], txID)
	if err != nil {
		return netip.AddrPort{}, err
	}
	return addr, nil
}

func parseHeader(pkt []byte, wantType uint16) (txID [12]byte, body []byte, err error) {
	if len(pkt) < HeaderSize {
		return txID, nil, fmt.Errorf("%w: got %d bytes", ErrShortPacket, len(pkt))
	}
	if pkt[0]&0xC0 != 0 {
		return txID, nil, fmt.Errorf("%w: top two bits must be zero", ErrInvalidHeader)
	}
	msgType := binary.BigEndian.Uint16(pkt[0:2])
	if msgType != wantType {
		return txID, nil, fmt.Errorf("%w: got 0x%04x, want 0x%04x", ErrUnexpectedType, msgType, wantType)
	}
	msgLen := int(binary.BigEndian.Uint16(pkt[2:4]))
	if msgLen%4 != 0 {
		return txID, nil, fmt.Errorf("%w: message length %d is not a multiple of 4", ErrLengthMismatch, msgLen)
	}
	if HeaderSize+msgLen != len(pkt) {
		return txID, nil, fmt.Errorf("%w: header declares %d body bytes, packet has %d", ErrLengthMismatch, msgLen, len(pkt)-HeaderSize)
	}
	cookie := binary.BigEndian.Uint32(pkt[4:8])
	if cookie != MagicCookie {
		return txID, nil, fmt.Errorf("%w: got 0x%08x", ErrInvalidMagicCookie, cookie)
	}
	copy(txID[:], pkt[8:20])
	return txID, pkt[HeaderSize:], nil
}

func validateAttributeFraming(body []byte) error {
	for offset := 0; offset < len(body); {
		if len(body)-offset < 4 {
			return fmt.Errorf("%w: truncated attribute header at offset %d", ErrInvalidAttribute, offset)
		}
		attrLen := int(binary.BigEndian.Uint16(body[offset+2 : offset+4]))
		valStart := offset + 4
		paddedLen := (attrLen + 3) &^ 3
		if attrLen > len(body)-valStart || paddedLen > len(body)-valStart {
			return fmt.Errorf("%w: attribute length %d exceeds body", ErrInvalidAttribute, attrLen)
		}
		offset = valStart + paddedLen
	}
	return nil
}

func decodeAddressAttr(val []byte, txID [12]byte, xor bool) (netip.AddrPort, error) {
	if len(val) < 4 {
		return netip.AddrPort{}, fmt.Errorf("%w: address attribute too short (%d bytes)", ErrInvalidAttribute, len(val))
	}
	family := val[1]
	port := binary.BigEndian.Uint16(val[2:4])
	if xor {
		port ^= uint16(MagicCookie >> 16)
	}

	var magicBytes [4]byte
	binary.BigEndian.PutUint32(magicBytes[:], MagicCookie)

	switch family {
	case familyIPv4:
		if len(val) != ipv4AttrValueLen {
			return netip.AddrPort{}, fmt.Errorf("%w: IPv4 address attribute must be %d bytes, got %d", ErrInvalidAttribute, ipv4AttrValueLen, len(val))
		}
		var raw4 [4]byte
		copy(raw4[:], val[4:8])
		if xor {
			for i := range 4 {
				raw4[i] ^= magicBytes[i]
			}
		}
		return netip.AddrPortFrom(netip.AddrFrom4(raw4), port), nil

	case familyIPv6:
		if len(val) != ipv6AttrValueLen {
			return netip.AddrPort{}, fmt.Errorf("%w: IPv6 address attribute must be %d bytes, got %d", ErrInvalidAttribute, ipv6AttrValueLen, len(val))
		}
		var raw16 [16]byte
		copy(raw16[:], val[4:20])
		if xor {
			for i := range 4 {
				raw16[i] ^= magicBytes[i]
			}
			for i := range 12 {
				raw16[4+i] ^= txID[i]
			}
		}
		return netip.AddrPortFrom(netip.AddrFrom16(raw16), port), nil

	default:
		return netip.AddrPort{}, fmt.Errorf("%w: unknown address family 0x%02x", ErrInvalidAttribute, family)
	}
}
