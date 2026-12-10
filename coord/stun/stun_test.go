package stun_test

import (
	"bytes"
	"context"
	"encoding/binary"
	"encoding/hex"
	"errors"
	"math/rand/v2"
	"net"
	"net/netip"
	"os"
	"strconv"
	"sync"
	"testing"
	"time"

	"retrocomp.network/coord/stun"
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

func mustHex(t *testing.T, s string) []byte {
	t.Helper()
	b, err := hex.DecodeString(s)
	if err != nil {
		t.Fatalf("hex.DecodeString(%q) error: %v", s, err)
	}
	return b
}

func TestRFC5389TestVectors(t *testing.T) {
	t.Parallel()

	// Transaction ID from RFC 5769 Sections 2.2 and 2.3.
	var txID [12]byte
	copy(txID[:], mustHex(t, "b7e7a701bc34d686fa87dfae"))

	t.Run("binding_request_round_trip", func(t *testing.T) {
		t.Parallel()
		req := stun.BuildBindingRequest(txID)
		wantReq := mustHex(t, "000100002112a442b7e7a701bc34d686fa87dfae")
		if !bytes.Equal(req, wantReq) {
			t.Fatalf("BuildBindingRequest() = %x, want %x", req, wantReq)
		}
		gotTx, err := stun.ParseBindingRequest(req)
		if err != nil {
			t.Fatalf("ParseBindingRequest() error: %v", err)
		}
		if gotTx != txID {
			t.Fatalf("ParseBindingRequest() txID = %x, want %x", gotTx, txID)
		}
	})

	t.Run("ipv4_xor_mapped_address_vector", func(t *testing.T) {
		t.Parallel()
		wantAddr := netip.MustParseAddrPort("192.0.2.1:32853")
		// Header: 0101 000c 2112a442 + txID
		// Attr:   0020 0008 0001 a147 e112a643
		//   port 32853 (0x8055) ^ 0x2112 = 0xa147
		//   addr c0000201 ^ 2112a442 = e112a643
		wantWire := mustHex(t,
			"0101000c"+
				"2112a442"+
				"b7e7a701bc34d686fa87dfae"+
				"002000080001a147e112a643",
		)

		gotWire, err := stun.BuildBindingResponse(txID, wantAddr)
		if err != nil {
			t.Fatalf("BuildBindingResponse(%s) error: %v", wantAddr, err)
		}
		if !bytes.Equal(gotWire, wantWire) {
			t.Fatalf("BuildBindingResponse(%s) = %x, want %x", wantAddr, gotWire, wantWire)
		}

		gotAddr, err := stun.ParseBindingResponse(wantWire, txID)
		if err != nil {
			t.Fatalf("ParseBindingResponse(ipv4 vector) error: %v", err)
		}
		if gotAddr != wantAddr {
			t.Fatalf("ParseBindingResponse(ipv4 vector) = %s, want %s", gotAddr, wantAddr)
		}
	})

	t.Run("ipv6_xor_mapped_address_vector", func(t *testing.T) {
		t.Parallel()
		wantAddr := netip.MustParseAddrPort("[2001:db8:1234:5678:11:2233:4455:6677]:32853")
		// Header: 0101 0018 2112a442 + txID
		// Attr:   0020 0014 0002 a147 + (addr ^ (magic || txID))
		//   20010db8 ^ 2112a442 = 0113a9fa
		//   12345678 ^ b7e7a701 = a5d3f179
		//   00112233 ^ bc34d686 = bc25f4b5
		//   44556677 ^ fa87dfae = bed2b9d9
		wantWire := mustHex(t,
			"01010018"+
				"2112a442"+
				"b7e7a701bc34d686fa87dfae"+
				"002000140002a147"+
				"0113a9faa5d3f179bc25f4b5bed2b9d9",
		)

		gotWire, err := stun.BuildBindingResponse(txID, wantAddr)
		if err != nil {
			t.Fatalf("BuildBindingResponse(%s) error: %v", wantAddr, err)
		}
		if !bytes.Equal(gotWire, wantWire) {
			t.Fatalf("BuildBindingResponse(%s) = %x, want %x", wantAddr, gotWire, wantWire)
		}

		gotAddr, err := stun.ParseBindingResponse(wantWire, txID)
		if err != nil {
			t.Fatalf("ParseBindingResponse(ipv6 vector) error: %v", err)
		}
		if gotAddr != wantAddr {
			t.Fatalf("ParseBindingResponse(ipv6 vector) = %s, want %s", gotAddr, wantAddr)
		}
	})

	t.Run("mapped_address_fallback_and_padded_software_attr", func(t *testing.T) {
		t.Parallel()
		// Unknown SOFTWARE attribute (0x8022) of length 5 ("rcn01") padded with 3 bytes to 8,
		// followed by legacy MAPPED-ADDRESS (0x0001) for 203.0.113.5:51820 (0xca6c).
		wire := mustHex(t,
			"01010018"+
				"2112a442"+
				"b7e7a701bc34d686fa87dfae"+
				"8022000572636e3031000000"+
				"000100080001ca6ccb007105",
		)
		want := netip.MustParseAddrPort("203.0.113.5:51820")
		got, err := stun.ParseBindingResponse(wire, txID)
		if err != nil {
			t.Fatalf("ParseBindingResponse(mapped fallback) error: %v", err)
		}
		if got != want {
			t.Fatalf("ParseBindingResponse(mapped fallback) = %s, want %s", got, want)
		}
	})

	t.Run("ipv4_mapped_ipv6_unmaps_to_ipv4", func(t *testing.T) {
		t.Parallel()
		mapped := netip.MustParseAddrPort("[::ffff:198.51.100.42]:44444")
		pkt, err := stun.BuildBindingResponse(txID, mapped)
		if err != nil {
			t.Fatalf("BuildBindingResponse(%s) error: %v", mapped, err)
		}
		got, err := stun.ParseBindingResponse(pkt, txID)
		if err != nil {
			t.Fatalf("ParseBindingResponse() error: %v", err)
		}
		want := netip.MustParseAddrPort("198.51.100.42:44444")
		if got != want {
			t.Fatalf("round-trip(%s) = %s, want %s", mapped, got, want)
		}
	})
}

func TestParseRejections(t *testing.T) {
	t.Parallel()

	var txID [12]byte
	for i := range txID {
		txID[i] = byte(i + 1)
	}
	validReq := stun.BuildBindingRequest(txID)
	validResp, err := stun.BuildBindingResponse(txID, netip.MustParseAddrPort("198.51.100.10:51820"))
	if err != nil {
		t.Fatalf("BuildBindingResponse() error: %v", err)
	}

	reqTests := []struct {
		name    string
		pkt     []byte
		wantErr error
	}{
		{
			name:    "empty",
			pkt:     nil,
			wantErr: stun.ErrShortPacket,
		},
		{
			name:    "short_header",
			pkt:     validReq[:19],
			wantErr: stun.ErrShortPacket,
		},
		{
			name: "top_bits_nonzero",
			pkt: func() []byte {
				p := bytes.Clone(validReq)
				p[0] |= 0x40
				return p
			}(),
			wantErr: stun.ErrInvalidHeader,
		},
		{
			name:    "wrong_type_response_as_request",
			pkt:     validResp,
			wantErr: stun.ErrUnexpectedType,
		},
		{
			name: "bad_magic_cookie",
			pkt: func() []byte {
				p := bytes.Clone(validReq)
				p[4] ^= 0xff
				return p
			}(),
			wantErr: stun.ErrInvalidMagicCookie,
		},
		{
			name: "length_not_multiple_of_4",
			pkt: func() []byte {
				p := append(bytes.Clone(validReq), 0x00, 0x00)
				binary.BigEndian.PutUint16(p[2:4], 2)
				return p
			}(),
			wantErr: stun.ErrLengthMismatch,
		},
		{
			name:    "trailing_bytes",
			pkt:     append(bytes.Clone(validReq), 0, 0, 0, 0),
			wantErr: stun.ErrLengthMismatch,
		},
		{
			name: "truncated_attribute_in_request",
			pkt: func() []byte {
				p := append(bytes.Clone(validReq), 0x80, 0x22, 0x00, 0x08) // declares 8 bytes, has 0
				binary.BigEndian.PutUint16(p[2:4], 4)
				return p
			}(),
			wantErr: stun.ErrInvalidAttribute,
		},
	}

	for _, tt := range reqTests {
		t.Run("req_"+tt.name, func(t *testing.T) {
			t.Parallel()
			_, err := stun.ParseBindingRequest(tt.pkt)
			if !errors.Is(err, tt.wantErr) {
				t.Fatalf("ParseBindingRequest(%s) err = %v, want %v", tt.name, err, tt.wantErr)
			}
		})
	}

	var wrongTx [12]byte
	wrongTx[0] = 0xff

	respTests := []struct {
		name    string
		pkt     []byte
		txID    [12]byte
		wantErr error
	}{
		{
			name:    "wrong_txid",
			pkt:     validResp,
			txID:    wrongTx,
			wantErr: stun.ErrTransactionID,
		},
		{
			name: "bad_magic_cookie",
			pkt: func() []byte {
				p := bytes.Clone(validResp)
				p[7] ^= 0x01
				return p
			}(),
			txID:    txID,
			wantErr: stun.ErrInvalidMagicCookie,
		},
		{
			name:    "truncated_body",
			pkt:     validResp[:len(validResp)-4],
			txID:    txID,
			wantErr: stun.ErrLengthMismatch,
		},
		{
			name: "missing_mapped_address",
			pkt: func() []byte {
				p := make([]byte, stun.HeaderSize)
				binary.BigEndian.PutUint16(p[0:2], stun.MethodBindingSuccess)
				binary.BigEndian.PutUint16(p[2:4], 0)
				binary.BigEndian.PutUint32(p[4:8], stun.MagicCookie)
				copy(p[8:20], txID[:])
				return p
			}(),
			txID:    txID,
			wantErr: stun.ErrNoMappedAddress,
		},
		{
			name: "truncated_xor_attr_length",
			pkt: func() []byte {
				p := bytes.Clone(validResp)
				// Claim XOR-MAPPED-ADDRESS value is 12 bytes inside an 8-byte remaining body.
				binary.BigEndian.PutUint16(p[stun.HeaderSize+2:stun.HeaderSize+4], 12)
				return p
			}(),
			txID:    txID,
			wantErr: stun.ErrInvalidAttribute,
		},
		{
			name: "unknown_address_family",
			pkt: func() []byte {
				p := bytes.Clone(validResp)
				p[stun.HeaderSize+5] = 0x09
				return p
			}(),
			txID:    txID,
			wantErr: stun.ErrInvalidAttribute,
		},
		{
			name: "wrong_ipv4_attr_length",
			pkt: func() []byte {
				// Family=IPv4 (0x01) with 4-byte value instead of 8.
				p := make([]byte, stun.HeaderSize+8)
				binary.BigEndian.PutUint16(p[0:2], stun.MethodBindingSuccess)
				binary.BigEndian.PutUint16(p[2:4], 8)
				binary.BigEndian.PutUint32(p[4:8], stun.MagicCookie)
				copy(p[8:20], txID[:])
				binary.BigEndian.PutUint16(p[20:22], stun.AttrXORMappedAddress)
				binary.BigEndian.PutUint16(p[22:24], 4)
				p[25] = 0x01
				return p
			}(),
			txID:    txID,
			wantErr: stun.ErrInvalidAttribute,
		},
	}

	for _, tt := range respTests {
		t.Run("resp_"+tt.name, func(t *testing.T) {
			t.Parallel()
			_, err := stun.ParseBindingResponse(tt.pkt, tt.txID)
			if !errors.Is(err, tt.wantErr) {
				t.Fatalf("ParseBindingResponse(%s) err = %v, want %v", tt.name, err, tt.wantErr)
			}
		})
	}
}

func TestLoopbackServerAndDiscoverUnderlay(t *testing.T) {
	t.Parallel()

	srvConn, err := net.ListenUDP("udp4", &net.UDPAddr{IP: net.IPv4(127, 0, 0, 1), Port: 0})
	if err != nil {
		t.Fatalf("net.ListenUDP() error: %v", err)
	}
	t.Cleanup(func() {
		if closeErr := srvConn.Close(); closeErr != nil && !errors.Is(closeErr, net.ErrClosed) {
			t.Errorf("srvConn.Close() error: %v", closeErr)
		}
	})

	srv := stun.NewServer()
	srvCtx, cancelSrv := context.WithCancel(t.Context())
	defer cancelSrv()

	serveErrCh := make(chan error, 1)
	go func() {
		serveErrCh <- srv.Serve(srvCtx, srvConn)
	}()

	srvAddr := srvConn.LocalAddr().String()
	callCtx, cancelCall := context.WithTimeout(t.Context(), 5*time.Second)
	defer cancelCall()

	// 1. DiscoverUnderlay against loopback STUN server returns 127.0.0.1:<port>.
	discovered, err := stun.DiscoverUnderlay(callCtx, srvAddr)
	if err != nil {
		t.Fatalf("DiscoverUnderlay(%q) error: %v", srvAddr, err)
	}
	if discovered.Addr() != netip.MustParseAddr("127.0.0.1") || discovered.Port() == 0 {
		t.Fatalf("DiscoverUnderlay(%q) = %s, want 127.0.0.1:<non-zero port>", srvAddr, discovered)
	}

	// 2. DiscoverUnderlayConn matches the client's exact bound local UDP socket IP:port.
	clientConn, err := net.DialUDP("udp4", &net.UDPAddr{IP: net.IPv4(127, 0, 0, 1), Port: 0}, srvConn.LocalAddr().(*net.UDPAddr))
	if err != nil {
		t.Fatalf("net.DialUDP() error: %v", err)
	}
	t.Cleanup(func() {
		if closeErr := clientConn.Close(); closeErr != nil && !errors.Is(closeErr, net.ErrClosed) {
			t.Errorf("clientConn.Close() error: %v", closeErr)
		}
	})
	wantLocal := clientConn.LocalAddr().(*net.UDPAddr).AddrPort().Addr().Unmap()
	wantPort := clientConn.LocalAddr().(*net.UDPAddr).AddrPort().Port()
	wantLocalAddrPort := netip.AddrPortFrom(wantLocal, wantPort)

	exact, err := stun.DiscoverUnderlayConn(callCtx, clientConn)
	if err != nil {
		t.Fatalf("DiscoverUnderlayConn() error: %v", err)
	}
	if exact != wantLocalAddrPort {
		t.Fatalf("DiscoverUnderlayConn() = %s, want exact local socket %s", exact, wantLocalAddrPort)
	}

	// 3. Send malformed UDP packets and confirm server drops them safely and stays healthy.
	if _, err := clientConn.Write([]byte("not-a-stun-packet")); err != nil {
		t.Fatalf("clientConn.Write(garbage) error: %v", err)
	}
	if _, err := clientConn.Write([]byte{0x00, 0x01, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00}); err != nil {
		t.Fatalf("clientConn.Write(short) error: %v", err)
	}

	// Follow up with another valid discovery so we know the server processed the malformed packets.
	afterBad, err := stun.DiscoverUnderlayConn(callCtx, clientConn)
	if err != nil {
		t.Fatalf("DiscoverUnderlayConn(after malformed) error: %v", err)
	}
	if afterBad != wantLocalAddrPort {
		t.Fatalf("DiscoverUnderlayConn(after malformed) = %s, want %s", afterBad, wantLocalAddrPort)
	}

	cancelSrv()
	serveErr := <-serveErrCh
	if !errors.Is(serveErr, context.Canceled) {
		t.Fatalf("Serve() error = %v, want context.Canceled", serveErr)
	}

	if got := srv.Requests.Load(); got != 3 {
		t.Errorf("Server.Requests = %d, want 3", got)
	}
	if got := srv.Responses.Load(); got != 3 {
		t.Errorf("Server.Responses = %d, want 3", got)
	}
	if got := srv.InvalidPackets.Load(); got < 2 {
		t.Errorf("Server.InvalidPackets = %d, want >= 2", got)
	}
}

func TestServerRateLimiting(t *testing.T) {
	t.Parallel()

	runCase := func(t *testing.T, srv *stun.Server, sendCount, wantResponses int) {
		t.Helper()
		srvConn, err := net.ListenUDP("udp4", &net.UDPAddr{IP: net.IPv4(127, 0, 0, 1), Port: 0})
		if err != nil {
			t.Fatalf("net.ListenUDP() error: %v", err)
		}
		t.Cleanup(func() { _ = srvConn.Close() })

		srvCtx, cancelSrv := context.WithCancel(t.Context())
		defer cancelSrv()
		done := make(chan error, 1)
		go func() { done <- srv.Serve(srvCtx, srvConn) }()

		clientConn, err := net.DialUDP("udp4", &net.UDPAddr{IP: net.IPv4(127, 0, 0, 1), Port: 0}, srvConn.LocalAddr().(*net.UDPAddr))
		if err != nil {
			t.Fatalf("net.DialUDP() error: %v", err)
		}
		t.Cleanup(func() { _ = clientConn.Close() })

		for i := range sendCount {
			var txID [12]byte
			txID[0] = byte(i + 1)
			if _, err := clientConn.Write(stun.BuildBindingRequest(txID)); err != nil {
				t.Fatalf("Write(%d) error: %v", i, err)
			}
		}

		// Read responses until the burst is drained and the next read times out.
		var gotResponses int
		buf := make([]byte, 512)
		for {
			if err := clientConn.SetReadDeadline(time.Now().Add(500 * time.Millisecond)); err != nil {
				t.Fatalf("SetReadDeadline() error: %v", err)
			}
			_, err := clientConn.Read(buf)
			if err != nil {
				break
			}
			gotResponses++
		}

		cancelSrv()
		<-done

		if gotResponses != wantResponses {
			t.Errorf("received %d responses, want %d", gotResponses, wantResponses)
		}
		if got := srv.RateLimited.Load(); got < uint64(sendCount-wantResponses) {
			t.Errorf("Server.RateLimited = %d, want >= %d", got, sendCount-wantResponses)
		}
	}

	t.Run("per_ip_bucket", func(t *testing.T) {
		t.Parallel()
		srv := stun.NewServer()
		srv.PerIPRateLimit = 0.1
		srv.PerIPBurst = 3
		srv.GlobalRateLimit = 1000
		srv.GlobalBurst = 1000
		srv.MaxTrackedIPs = 2
		runCase(t, srv, 7, 3)
	})

	t.Run("global_bucket", func(t *testing.T) {
		t.Parallel()
		srv := stun.NewServer()
		srv.PerIPRateLimit = 1000
		srv.PerIPBurst = 1000
		srv.GlobalRateLimit = 0.1
		srv.GlobalBurst = 2
		runCase(t, srv, 6, 2)
	})

	t.Run("spoofed_ips_do_not_lock_out_legitimate_clients_and_global_checked_first", func(t *testing.T) {
		t.Parallel()

		type fakeClock struct {
			mu  sync.Mutex
			now time.Time
		}
		clk := &fakeClock{now: time.Unix(1_700_000_000, 0).UTC()}
		nowFn := func() time.Time {
			clk.mu.Lock()
			defer clk.mu.Unlock()
			return clk.now
		}
		advance := func(d time.Duration) {
			clk.mu.Lock()
			clk.now = clk.now.Add(d)
			clk.mu.Unlock()
		}

		sendOne := func(t *testing.T, conn *net.UDPConn, tag byte) bool {
			t.Helper()
			var txID [12]byte
			txID[0] = tag
			if _, err := conn.Write(stun.BuildBindingRequest(txID)); err != nil {
				t.Fatalf("Write(%d) error: %v", tag, err)
			}
			if err := conn.SetReadDeadline(time.Now().Add(500 * time.Millisecond)); err != nil {
				t.Fatalf("SetReadDeadline() error: %v", err)
			}
			buf := make([]byte, 512)
			_, err := conn.Read(buf)
			return err == nil
		}

		// Sub-case A: 5,000 distinct spoofed source IPs at low rate (~67 pps, <7% of
		// global 1,000 pps limit) must NEVER lock out legitimate new clients, while
		// a single noisy IP is still capped at PerIPBurst/PerIPRateLimit.
		srvConn, err := net.ListenUDP("udp4", &net.UDPAddr{IP: net.IPv4(127, 0, 0, 1), Port: 0})
		if err != nil {
			t.Fatalf("net.ListenUDP() error: %v", err)
		}
		t.Cleanup(func() { _ = srvConn.Close() })

		srv := stun.NewServer()
		srv.PerIPRateLimit = stun.DefaultPerIPRateLimit
		srv.PerIPBurst = stun.DefaultPerIPBurst
		srv.GlobalRateLimit = stun.DefaultGlobalRateLimit
		srv.GlobalBurst = stun.DefaultGlobalBurst
		srv.Now = nowFn

		srvCtx, cancelSrv := context.WithCancel(t.Context())
		defer cancelSrv()
		done := make(chan error, 1)
		go func() { done <- srv.Serve(srvCtx, srvConn) }()
		t.Cleanup(func() {
			cancelSrv()
			<-done
		})

		srvAddr := srvConn.LocalAddr().(*net.UDPAddr)
		for i := range 5000 {
			advance(15 * time.Millisecond) // ~66.7 pps (<7% of 1000 pps global limit)
			srcIP := net.IPv4(127, 0, byte(1+i/250), byte(1+i%250))
			c, dialErr := net.DialUDP("udp4", &net.UDPAddr{IP: srcIP, Port: 0}, srvAddr)
			if dialErr != nil {
				t.Fatalf("net.DialUDP(%s) error: %v", srcIP, dialErr)
			}
			ok := sendOne(t, c, byte(i))
			_ = c.Close()
			if !ok {
				t.Fatalf("spoofed packet %d (%s) unexpectedly dropped at low rate", i, srcIP)
			}
		}

		// Legitimate new IPs arriving immediately after 5,000 distinct spoofed IPs
		// must all succeed without being locked out.
		for j := range 20 {
			legitIP := net.IPv4(127, 1, 0, byte(1+j))
			c, dialErr := net.DialUDP("udp4", &net.UDPAddr{IP: legitIP, Port: 0}, srvAddr)
			if dialErr != nil {
				t.Fatalf("net.DialUDP(%s) error: %v", legitIP, dialErr)
			}
			ok := sendOne(t, c, byte(j))
			_ = c.Close()
			if !ok {
				t.Fatalf("legitimate new IP %s was locked out after 5,000 spoofed IPs", legitIP)
			}
		}

		// A single noisy IP is still strictly capped at PerIPBurst at the same timestamp.
		noisy, err := net.DialUDP("udp4", &net.UDPAddr{IP: net.IPv4(127, 2, 0, 1), Port: 0}, srvAddr)
		if err != nil {
			t.Fatalf("net.DialUDP(noisy) error: %v", err)
		}
		t.Cleanup(func() { _ = noisy.Close() })
		var noisyOK int
		for k := range stun.DefaultPerIPBurst + 5 {
			if sendOne(t, noisy, byte(k)) {
				noisyOK++
			}
		}
		if noisyOK == 0 || noisyOK > stun.DefaultPerIPBurst {
			t.Fatalf("single noisy IP allowed %d requests at constant clock, want in [1, %d]", noisyOK, stun.DefaultPerIPBurst)
		}

		// Sub-case B: Exhausted global bucket rejects BEFORE consuming per-IP tokens.
		srvConn2, err := net.ListenUDP("udp4", &net.UDPAddr{IP: net.IPv4(127, 0, 0, 1), Port: 0})
		if err != nil {
			t.Fatalf("net.ListenUDP(2) error: %v", err)
		}
		t.Cleanup(func() { _ = srvConn2.Close() })

		srv2 := stun.NewServer()
		srv2.PerIPRateLimit = 0.01
		srv2.PerIPBurst = 2
		srv2.GlobalRateLimit = 1
		srv2.GlobalBurst = 1
		srv2.Now = nowFn

		srvCtx2, cancelSrv2 := context.WithCancel(t.Context())
		defer cancelSrv2()
		done2 := make(chan error, 1)
		go func() { done2 <- srv2.Serve(srvCtx2, srvConn2) }()
		t.Cleanup(func() {
			cancelSrv2()
			<-done2
		})

		srvAddr2 := srvConn2.LocalAddr().(*net.UDPAddr)
		dialFrom2 := func(ip net.IP) *net.UDPConn {
			c, dialErr := net.DialUDP("udp4", &net.UDPAddr{IP: ip, Port: 0}, srvAddr2)
			if dialErr != nil {
				t.Fatalf("net.DialUDP(2, %s) error: %v", ip, dialErr)
			}
			t.Cleanup(func() { _ = c.Close() })
			return c
		}
		g1 := dialFrom2(net.IPv4(127, 3, 0, 1))
		g2 := dialFrom2(net.IPv4(127, 3, 0, 2))

		// g1 consumes the 1 global token.
		if !sendOne(t, g1, 10) {
			t.Fatal("g1 initial request should succeed")
		}
		// g2 sends 2 requests while global is exhausted; both are rejected BEFORE
		// touching g2's per-IP bucket (even if g1 and g2 share a hash bucket,
		// PerIPBurst=2 still leaves >= 1 token for g2).
		if sendOne(t, g2, 11) || sendOne(t, g2, 12) {
			t.Fatal("g2 should be rejected while global bucket is exhausted")
		}
		// Advance 1s so global refills to 1 (while g2's per-IP rate 0.01/s would NOT
		// have refilled if those 2 rejected requests had drained g2's bucket).
		advance(time.Second)
		if !sendOne(t, g2, 13) {
			t.Fatal("g2 should succeed once global refills because global rejection did not drain its per-IP bucket")
		}
	})
}

func TestGenerativeSTUNRoundTrip(t *testing.T) {
	t.Parallel()

	seed := genSeed(t)
	rng := rand.New(rand.NewPCG(seed, seed^0x9e3779b97f4a7c15))

	const iterations = 1000
	for i := range iterations {
		var txID [12]byte
		for j := range txID {
			txID[j] = byte(rng.Uint32())
		}

		// Verify Binding Request round-trip.
		req := stun.BuildBindingRequest(txID)
		gotTx, err := stun.ParseBindingRequest(req)
		if err != nil {
			t.Fatalf("seed=%d iter=%d ParseBindingRequest() error: %v", seed, i, err)
		}
		if gotTx != txID {
			t.Fatalf("seed=%d iter=%d txID = %x, want %x", seed, i, gotTx, txID)
		}

		// Generate random IPv4 or IPv6 AddrPort.
		var addr netip.Addr
		if rng.IntN(2) == 0 {
			var b4 [4]byte
			for j := range b4 {
				b4[j] = byte(rng.Uint32())
			}
			addr = netip.AddrFrom4(b4)
		} else {
			var b16 [16]byte
			for j := range b16 {
				b16[j] = byte(rng.Uint32())
			}
			addr = netip.AddrFrom16(b16).Unmap()
		}
		port := uint16(rng.Uint32())
		want := netip.AddrPortFrom(addr, port)

		resp, err := stun.BuildBindingResponse(txID, want)
		if err != nil {
			t.Fatalf("seed=%d iter=%d BuildBindingResponse(%s) error: %v", seed, i, want, err)
		}
		got, err := stun.ParseBindingResponse(resp, txID)
		if err != nil {
			t.Fatalf("seed=%d iter=%d ParseBindingResponse(%s) error: %v", seed, i, want, err)
		}
		if got != want {
			t.Fatalf("seed=%d iter=%d round-trip = %s, want %s", seed, i, got, want)
		}

		// Random packet corruption must be rejected cleanly without panicking.
		switch rng.IntN(5) {
		case 0: // Corrupt magic cookie byte.
			corrupted := bytes.Clone(resp)
			corrupted[4+rng.IntN(4)] ^= byte(1 + rng.IntN(255))
			if _, err := stun.ParseBindingResponse(corrupted, txID); err == nil {
				t.Fatalf("seed=%d iter=%d corrupted magic cookie accepted", seed, i)
			}
		case 1: // Corrupt transaction ID byte.
			corrupted := bytes.Clone(resp)
			corrupted[8+rng.IntN(12)] ^= byte(1 + rng.IntN(255))
			if _, err := stun.ParseBindingResponse(corrupted, txID); err == nil {
				t.Fatalf("seed=%d iter=%d corrupted txID accepted", seed, i)
			}
		case 2: // Truncate packet to random shorter length.
			cut := rng.IntN(len(resp))
			if _, err := stun.ParseBindingResponse(resp[:cut], txID); err == nil {
				t.Fatalf("seed=%d iter=%d truncated response (len=%d/%d) accepted", seed, i, cut, len(resp))
			}
		case 3: // Append random trailing bytes.
			extra := make([]byte, 1+rng.IntN(16))
			corrupted := append(bytes.Clone(resp), extra...)
			if _, err := stun.ParseBindingResponse(corrupted, txID); err == nil {
				t.Fatalf("seed=%d iter=%d response with %d trailing bytes accepted", seed, i, len(extra))
			}
		case 4: // Corrupt message type byte in request.
			corrupted := bytes.Clone(req)
			corrupted[rng.IntN(2)] ^= byte(1 + rng.IntN(255))
			if _, err := stun.ParseBindingRequest(corrupted); err == nil {
				t.Fatalf("seed=%d iter=%d corrupted request type accepted", seed, i)
			}
		}
	}
}

func FuzzSTUNParse(f *testing.F) {
	var txID [12]byte
	for i := range txID {
		txID[i] = byte(0xa0 + i)
	}
	req := stun.BuildBindingRequest(txID)
	resp4, err := stun.BuildBindingResponse(txID, netip.MustParseAddrPort("192.0.2.1:3478"))
	if err != nil {
		f.Fatalf("BuildBindingResponse(ipv4) error: %v", err)
	}
	resp6, err := stun.BuildBindingResponse(txID, netip.MustParseAddrPort("[2001:db8::1]:51820"))
	if err != nil {
		f.Fatalf("BuildBindingResponse(ipv6) error: %v", err)
	}

	f.Add(req, txID[:])
	f.Add(resp4, txID[:])
	f.Add(resp6, txID[:])
	f.Add([]byte{}, txID[:])
	f.Add(make([]byte, 20), make([]byte, 12))

	f.Fuzz(func(t *testing.T, data []byte, expectedTx []byte) {
		if parsedTx, reqErr := stun.ParseBindingRequest(data); reqErr == nil {
			if len(data) < stun.HeaderSize {
				t.Fatalf("ParseBindingRequest accepted short packet (%d bytes)", len(data))
			}
			// Re-encoding a minimal request with the parsed txID must parse identically.
			rebuilt := stun.BuildBindingRequest(parsedTx)
			rtTx, rtErr := stun.ParseBindingRequest(rebuilt)
			if rtErr != nil || rtTx != parsedTx {
				t.Fatalf("rebuilt request failed round-trip: (%x, %v)", rtTx, rtErr)
			}
		}

		var wantTx [12]byte
		copy(wantTx[:], expectedTx)
		if addr, respErr := stun.ParseBindingResponse(data, wantTx); respErr == nil {
			if !addr.IsValid() || !addr.Addr().IsValid() {
				t.Fatalf("ParseBindingResponse returned invalid AddrPort: %v", addr)
			}
			// Re-encoding the parsed AddrPort must round-trip cleanly.
			rebuilt, buildErr := stun.BuildBindingResponse(wantTx, addr)
			if buildErr != nil {
				t.Fatalf("BuildBindingResponse(%s) error: %v", addr, buildErr)
			}
			rtAddr, rtErr := stun.ParseBindingResponse(rebuilt, wantTx)
			if rtErr != nil || rtAddr != netip.AddrPortFrom(addr.Addr().Unmap(), addr.Port()) {
				t.Fatalf("rebuilt response = (%s, %v), want %s", rtAddr, rtErr, addr)
			}
		}
	})
}
