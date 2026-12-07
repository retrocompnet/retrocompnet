package relay_test

import (
	"bytes"
	"context"
	"encoding/binary"
	"errors"
	"math"
	"math/rand/v2"
	"net"
	"os"
	"strconv"
	"sync"
	"testing"
	"time"

	"google.golang.org/grpc"
	"google.golang.org/grpc/credentials/insecure"
	"google.golang.org/grpc/test/bufconn"

	"retrocomp.network/coord/server"
	"retrocomp.network/coord/store"
	rcnpb "retrocomp.network/librcn-api"
	"retrocomp.network/pkg/keytable"
	"retrocomp.network/relay"
)

type fakeClock struct {
	mu  sync.RWMutex
	now time.Time
}

func newFakeClock() *fakeClock {
	return &fakeClock{now: time.Unix(1_700_000_000, 0).UTC()}
}

func (c *fakeClock) Now() time.Time {
	c.mu.RLock()
	defer c.mu.RUnlock()
	return c.now
}

func (c *fakeClock) Advance(d time.Duration) {
	c.mu.Lock()
	defer c.mu.Unlock()
	c.now = c.now.Add(d)
}

func testWGKey(seed byte) [keytable.WGKeySize]byte {
	var k [keytable.WGKeySize]byte
	for i := range k {
		k[i] = seed + byte(i*5+1)
	}
	k[keytable.WGKeySize-1] &= 0x7f
	return k
}

func testUDPAddr(port int) *net.UDPAddr {
	return &net.UDPAddr{IP: net.IPv4(198, 51, 100, byte(1+(port%250))), Port: port}
}

func TestEncodeParseFrame(t *testing.T) {
	t.Parallel()

	keyA := testWGKey(1)
	keyB := testWGKey(2)
	maxPayload := bytes.Repeat([]byte{0xAB}, relay.MaxPayloadSize)
	pqPayload := bytes.Repeat([]byte{0x5A}, 1624)

	validCases := []struct {
		name  string
		frame *relay.Frame
		wantN int
	}{
		{
			name: "register",
			frame: &relay.Frame{
				Version:     relay.ProtocolVersion,
				Type:        relay.MsgTypeRegister,
				SenderWGPub: keyA,
			},
			wantN: relay.RegisterFrameSize,
		},
		{
			name: "keepalive",
			frame: &relay.Frame{
				Version:     relay.ProtocolVersion,
				Type:        relay.MsgTypeKeepalive,
				SenderWGPub: keyA,
			},
			wantN: relay.RegisterFrameSize,
		},
		{
			name: "forward_empty_payload",
			frame: &relay.Frame{
				Version:       relay.ProtocolVersion,
				Type:          relay.MsgTypeForward,
				SenderWGPub:   keyA,
				ReceiverWGPub: keyB,
			},
			wantN: relay.ForwardHeaderSize,
		},
		{
			name: "forward_pq_sized_payload",
			frame: &relay.Frame{
				Version:       relay.ProtocolVersion,
				Type:          relay.MsgTypeForward,
				SenderWGPub:   keyA,
				ReceiverWGPub: keyB,
				Payload:       pqPayload,
			},
			wantN: relay.ForwardHeaderSize + len(pqPayload),
		},
		{
			name: "forward_max_payload",
			frame: &relay.Frame{
				Version:       relay.ProtocolVersion,
				Type:          relay.MsgTypeForward,
				SenderWGPub:   keyA,
				ReceiverWGPub: keyB,
				Payload:       maxPayload,
			},
			wantN: relay.MaxFrameSize,
		},
	}

	for _, tc := range validCases {
		t.Run("valid_"+tc.name, func(t *testing.T) {
			t.Parallel()

			wire, err := relay.EncodeFrame(tc.frame)
			if err != nil {
				t.Fatalf("EncodeFrame(%s) error: %v", tc.name, err)
			}
			if len(wire) != tc.wantN {
				t.Fatalf("len(EncodeFrame(%s)) = %d, want %d", tc.name, len(wire), tc.wantN)
			}

			got, err := relay.ParseFrame(wire)
			if err != nil {
				t.Fatalf("ParseFrame(%s) error: %v", tc.name, err)
			}
			if got.Version != tc.frame.Version || got.Type != tc.frame.Type || got.Flags != 0 {
				t.Errorf("ParseFrame(%s) header = (%d,%d,%d), want (%d,%d,0)",
					tc.name, got.Version, got.Type, got.Flags, tc.frame.Version, tc.frame.Type)
			}
			if got.SenderWGPub != tc.frame.SenderWGPub {
				t.Errorf("ParseFrame(%s) SenderWGPub mismatch", tc.name)
			}
			if tc.frame.Type == relay.MsgTypeForward && got.ReceiverWGPub != tc.frame.ReceiverWGPub {
				t.Errorf("ParseFrame(%s) ReceiverWGPub mismatch", tc.name)
			}
			if !bytes.Equal(got.Payload, tc.frame.Payload) {
				t.Errorf("ParseFrame(%s) Payload mismatch", tc.name)
			}

			// Mutating wire buffer must not alias parsed Payload.
			if len(got.Payload) > 0 {
				orig := got.Payload[0]
				wire[len(wire)-1] ^= 0xff
				wire[relay.ForwardHeaderSize] ^= 0xff
				if got.Payload[0] != orig {
					t.Error("ParseFrame() aliased caller packet buffer")
				}
			}
		})
	}

	encodeErrCases := []struct {
		name    string
		frame   *relay.Frame
		wantErr error
	}{
		{name: "nil_frame", frame: nil, wantErr: relay.ErrNilFrame},
		{
			name:    "bad_version",
			frame:   &relay.Frame{Version: 2, Type: relay.MsgTypeRegister, SenderWGPub: keyA},
			wantErr: relay.ErrUnsupportedVersion,
		},
		{
			name:    "nonzero_flags",
			frame:   &relay.Frame{Version: 1, Type: relay.MsgTypeRegister, Flags: 1, SenderWGPub: keyA},
			wantErr: relay.ErrNonZeroFlags,
		},
		{
			name:    "invalid_type",
			frame:   &relay.Frame{Version: 1, Type: 99, SenderWGPub: keyA},
			wantErr: relay.ErrInvalidMessageType,
		},
		{
			name:    "register_with_payload",
			frame:   &relay.Frame{Version: 1, Type: relay.MsgTypeRegister, SenderWGPub: keyA, Payload: []byte{1}},
			wantErr: relay.ErrUnexpectedPayload,
		},
		{
			name:    "keepalive_with_payload",
			frame:   &relay.Frame{Version: 1, Type: relay.MsgTypeKeepalive, SenderWGPub: keyA, Payload: []byte{1}},
			wantErr: relay.ErrUnexpectedPayload,
		},
		{
			name: "forward_payload_too_large",
			frame: &relay.Frame{
				Version:       1,
				Type:          relay.MsgTypeForward,
				SenderWGPub:   keyA,
				ReceiverWGPub: keyB,
				Payload:       make([]byte, relay.MaxPayloadSize+1),
			},
			wantErr: relay.ErrPayloadTooLarge,
		},
	}

	for _, tc := range encodeErrCases {
		t.Run("encode_err_"+tc.name, func(t *testing.T) {
			t.Parallel()
			if _, err := relay.EncodeFrame(tc.frame); !errors.Is(err, tc.wantErr) {
				t.Errorf("EncodeFrame(%s) error = %v, want %v", tc.name, err, tc.wantErr)
			}
		})
	}

	baseReg, err := relay.EncodeFrame(&relay.Frame{
		Version:     relay.ProtocolVersion,
		Type:        relay.MsgTypeRegister,
		SenderWGPub: keyA,
	})
	if err != nil {
		t.Fatalf("EncodeFrame(baseReg) error: %v", err)
	}
	baseFwd, err := relay.EncodeFrame(&relay.Frame{
		Version:       relay.ProtocolVersion,
		Type:          relay.MsgTypeForward,
		SenderWGPub:   keyA,
		ReceiverWGPub: keyB,
		Payload:       []byte("hello"),
	})
	if err != nil {
		t.Fatalf("EncodeFrame(baseFwd) error: %v", err)
	}

	parseErrCases := []struct {
		name    string
		pkt     []byte
		wantErr error
	}{
		{name: "empty", pkt: nil, wantErr: relay.ErrInvalidFrameSize},
		{name: "too_short", pkt: baseReg[:39], wantErr: relay.ErrInvalidFrameSize},
		{
			name: "bad_magic",
			pkt: func() []byte {
				b := append([]byte(nil), baseReg...)
				b[3] = 'X'
				return b
			}(),
			wantErr: relay.ErrInvalidMagic,
		},
		{
			name: "bad_version",
			pkt: func() []byte {
				b := append([]byte(nil), baseReg...)
				b[4] = 2
				return b
			}(),
			wantErr: relay.ErrUnsupportedVersion,
		},
		{
			name: "nonzero_flags",
			pkt: func() []byte {
				b := append([]byte(nil), baseReg...)
				b[7] = 1
				return b
			}(),
			wantErr: relay.ErrNonZeroFlags,
		},
		{
			name: "invalid_msg_type",
			pkt: func() []byte {
				b := append([]byte(nil), baseReg...)
				b[5] = 42
				return b
			}(),
			wantErr: relay.ErrInvalidMessageType,
		},
		{
			name:    "register_trailing_garbage",
			pkt:     append(append([]byte(nil), baseReg...), 0x00),
			wantErr: relay.ErrInvalidFrameSize,
		},
		{
			name:    "forward_truncated_header",
			pkt:     baseFwd[:relay.ForwardHeaderSize-1],
			wantErr: relay.ErrInvalidFrameSize,
		},
		{
			name:    "forward_trailing_garbage",
			pkt:     append(append([]byte(nil), baseFwd...), 0xff),
			wantErr: relay.ErrInvalidFrameSize,
		},
		{
			name:    "forward_truncated_payload",
			pkt:     baseFwd[:len(baseFwd)-1],
			wantErr: relay.ErrInvalidFrameSize,
		},
		{
			name: "forward_declared_payload_too_large",
			pkt: func() []byte {
				b := make([]byte, relay.ForwardHeaderSize+relay.MaxPayloadSize+1)
				copy(b, baseFwd[:relay.ForwardHeaderSize])
				binary.BigEndian.PutUint16(b[72:74], relay.MaxPayloadSize+1)
				return b
			}(),
			wantErr: relay.ErrPayloadTooLarge,
		},
	}

	for _, tc := range parseErrCases {
		t.Run("parse_err_"+tc.name, func(t *testing.T) {
			t.Parallel()
			if _, err := relay.ParseFrame(tc.pkt); !errors.Is(err, tc.wantErr) {
				t.Errorf("ParseFrame(%s) error = %v, want %v", tc.name, err, tc.wantErr)
			}
		})
	}
}

func TestServerHandlePacketLifecycle(t *testing.T) {
	t.Parallel()

	clk := newFakeClock()
	srv, err := relay.NewServer(relay.Config{
		PeerTTL:  2 * time.Minute,
		MaxPeers: 2,
		Now:      clk.Now,
	})
	if err != nil {
		t.Fatalf("NewServer() error: %v", err)
	}

	keyA := testWGKey(10)
	keyB := testWGKey(20)
	keyC := testWGKey(30)
	addrA := testUDPAddr(40001)
	addrB := testUDPAddr(40002)
	addrB2 := testUDPAddr(40022)
	addrC := testUDPAddr(40003)

	// Malformed packet drops cleanly without output.
	if dst, out, err := srv.HandlePacket([]byte("garbage"), addrA); err == nil || dst != nil || out != nil {
		t.Fatalf("HandlePacket(garbage) = (%v, %v, %v), want error and nil output", dst, out, err)
	}

	// Register A -> zero reflection/amplification.
	regA, err := relay.EncodeFrame(&relay.Frame{Version: 1, Type: relay.MsgTypeRegister, SenderWGPub: keyA})
	if err != nil {
		t.Fatalf("EncodeFrame(regA) error: %v", err)
	}
	if dst, out, err := srv.HandlePacket(regA, addrA); err != nil || dst != nil || out != nil {
		t.Fatalf("HandlePacket(regA) = (%v, %v, %v), want (nil, nil, nil)", dst, out, err)
	}
	if got := srv.ActivePeers(); got != 1 {
		t.Fatalf("ActivePeers() = %d, want 1", got)
	}

	// Forward A -> unregistered B drops as DroppedUnknownDest with (nil, nil, nil).
	opaque := []byte{0x04, 0x00, 0xde, 0xad, 0xbe, 0xef}
	fwdAB, err := relay.EncodeFrame(&relay.Frame{
		Version:       1,
		Type:          relay.MsgTypeForward,
		SenderWGPub:   keyA,
		ReceiverWGPub: keyB,
		Payload:       opaque,
	})
	if err != nil {
		t.Fatalf("EncodeFrame(fwdAB) error: %v", err)
	}
	if dst, out, err := srv.HandlePacket(fwdAB, addrA); err != nil || dst != nil || out != nil {
		t.Fatalf("HandlePacket(fwdAB before B register) = (%v, %v, %v), want (nil, nil, nil)", dst, out, err)
	}
	if got := srv.Stats().DroppedUnknownDest; got != 1 {
		t.Fatalf("DroppedUnknownDest = %d, want 1", got)
	}

	// Register B, then Forward A -> B must deliver verbatim to addrB.
	regB, err := relay.EncodeFrame(&relay.Frame{Version: 1, Type: relay.MsgTypeRegister, SenderWGPub: keyB})
	if err != nil {
		t.Fatalf("EncodeFrame(regB) error: %v", err)
	}
	if dst, out, err := srv.HandlePacket(regB, addrB); err != nil || dst != nil || out != nil {
		t.Fatalf("HandlePacket(regB) = (%v, %v, %v), want (nil, nil, nil)", dst, out, err)
	}

	dst, out, err := srv.HandlePacket(fwdAB, addrA)
	if err != nil {
		t.Fatalf("HandlePacket(fwdAB) error: %v", err)
	}
	if dst.String() != addrB.String() {
		t.Errorf("HandlePacket(fwdAB) dst = %v, want %v", dst, addrB)
	}
	if !bytes.Equal(out, fwdAB) {
		t.Errorf("HandlePacket(fwdAB) out mismatch: got %x, want %x", out, fwdAB)
	}

	// MaxPeers == 2: registering C while A and B are active must fail with ErrMaxPeersReached.
	regC, err := relay.EncodeFrame(&relay.Frame{Version: 1, Type: relay.MsgTypeRegister, SenderWGPub: keyC})
	if err != nil {
		t.Fatalf("EncodeFrame(regC) error: %v", err)
	}
	if _, _, err := srv.HandlePacket(regC, addrC); !errors.Is(err, relay.ErrMaxPeersReached) {
		t.Errorf("HandlePacket(regC at capacity) error = %v, want %v", err, relay.ErrMaxPeersReached)
	}

	// Keepalive from B on a new roamed address refreshes B's TTL and updates its endpoint.
	clk.Advance(time.Minute)
	kaB, err := relay.EncodeFrame(&relay.Frame{Version: 1, Type: relay.MsgTypeKeepalive, SenderWGPub: keyB})
	if err != nil {
		t.Fatalf("EncodeFrame(kaB) error: %v", err)
	}
	if dst, out, err := srv.HandlePacket(kaB, addrB2); err != nil || dst != nil || out != nil {
		t.Fatalf("HandlePacket(kaB) = (%v, %v, %v), want (nil, nil, nil)", dst, out, err)
	}

	// Advance another 61s: A is now expired (> 2m idle), B is still alive (61s idle).
	clk.Advance(61 * time.Second)
	if got := srv.ActivePeers(); got != 1 {
		t.Fatalf("ActivePeers() after A expired = %d, want 1", got)
	}

	// Registering C now evicts expired A and succeeds within MaxPeers=2.
	if dst, out, err := srv.HandlePacket(regC, addrC); err != nil || dst != nil || out != nil {
		t.Fatalf("HandlePacket(regC after A expiry) = (%v, %v, %v), want (nil, nil, nil)", dst, out, err)
	}
	if got := srv.ActivePeers(); got != 2 {
		t.Fatalf("ActivePeers() after C register = %d, want 2", got)
	}

	// Forward C -> B reaches B's roamed addrB2.
	fwdCB, err := relay.EncodeFrame(&relay.Frame{
		Version:       1,
		Type:          relay.MsgTypeForward,
		SenderWGPub:   keyC,
		ReceiverWGPub: keyB,
		Payload:       opaque,
	})
	if err != nil {
		t.Fatalf("EncodeFrame(fwdCB) error: %v", err)
	}
	dst, out, err = srv.HandlePacket(fwdCB, addrC)
	if err != nil || dst == nil || dst.String() != addrB2.String() || !bytes.Equal(out, fwdCB) {
		t.Fatalf("HandlePacket(fwdCB) = (%v, len=%d, %v), want (%v, verbatim, nil)", dst, len(out), err, addrB2)
	}

	// Advance past TTL for everyone and verify PruneExpired removes both entries.
	clk.Advance(3 * time.Minute)
	if removed := srv.PruneExpired(); removed != 2 {
		t.Errorf("PruneExpired() = %d, want 2", removed)
	}
	if got := srv.ActivePeers(); got != 0 {
		t.Errorf("ActivePeers() after PruneExpired = %d, want 0", got)
	}

	st := srv.Stats()
	if st.ForwardedPackets != 2 || st.ForwardedBytes != uint64(2*len(opaque)) {
		t.Errorf("Stats() forwarded = (%d pkts, %d bytes), want (2, %d)", st.ForwardedPackets, st.ForwardedBytes, 2*len(opaque))
	}
	if st.DroppedMalformed != 1 || st.DroppedPeerLimit != 1 || st.DroppedUnknownDest != 1 {
		t.Errorf("Stats() drops = %+v, want malformed=1 peerLimit=1 unknownDest=1", st)
	}
}

func TestLiveLoopbackUDPForwardAndClient(t *testing.T) {
	t.Parallel()

	ctx, cancel := context.WithTimeout(t.Context(), 10*time.Second)
	defer cancel()

	srv, err := relay.NewServer(relay.Config{})
	if err != nil {
		t.Fatalf("NewServer() error: %v", err)
	}
	conn, err := net.ListenPacket("udp4", "127.0.0.1:0")
	if err != nil {
		t.Fatalf("ListenPacket() error: %v", err)
	}
	t.Cleanup(func() {
		if closeErr := conn.Close(); closeErr != nil && !errors.Is(closeErr, net.ErrClosed) {
			t.Errorf("conn.Close() error: %v", closeErr)
		}
	})

	serveCtx, stopServe := context.WithCancel(ctx)
	serveDone := make(chan error, 1)
	go func() {
		serveDone <- srv.Serve(serveCtx, conn)
	}()
	t.Cleanup(func() {
		stopServe()
		if serveErr := <-serveDone; serveErr != nil && !errors.Is(serveErr, context.Canceled) {
			t.Errorf("Serve() error: %v", serveErr)
		}
	})

	relayAddr := conn.LocalAddr().String()
	keyA := testWGKey(101)
	keyB := testWGKey(102)

	if _, err := relay.Dial(relayAddr, [keytable.WGKeySize]byte{}); !errors.Is(err, relay.ErrZeroPublicKey) {
		t.Errorf("Dial(zero key) error = %v, want %v", err, relay.ErrZeroPublicKey)
	}

	clientA, err := relay.Dial(relayAddr, keyA)
	if err != nil {
		t.Fatalf("Dial(A) error: %v", err)
	}
	t.Cleanup(func() {
		if closeErr := clientA.Close(); closeErr != nil {
			t.Errorf("clientA.Close() error: %v", closeErr)
		}
	})
	clientB, err := relay.Dial(relayAddr, keyB)
	if err != nil {
		t.Fatalf("Dial(B) error: %v", err)
	}
	t.Cleanup(func() {
		if closeErr := clientB.Close(); closeErr != nil {
			t.Errorf("clientB.Close() error: %v", closeErr)
		}
	})

	if err := clientA.Register(); err != nil {
		t.Fatalf("clientA.Register() error: %v", err)
	}
	if err := clientB.Register(); err != nil {
		t.Fatalf("clientB.Register() error: %v", err)
	}
	if err := clientB.Keepalive(); err != nil {
		t.Fatalf("clientB.Keepalive() error: %v", err)
	}

	// Wait until both registrations are recorded by the relay.
	deadline := time.Now().Add(3 * time.Second)
	for srv.ActivePeers() < 2 && time.Now().Before(deadline) {
		time.Sleep(5 * time.Millisecond)
	}
	if got := srv.ActivePeers(); got != 2 {
		t.Fatalf("ActivePeers() = %d, want 2", got)
	}

	// Exchange opaque payloads in both directions (including 1,624-byte PQ frame size).
	payloadAB := bytes.Repeat([]byte("PQ-HANDSHAKE-OPAQUE-"), 82)[:1624]
	if err := clientA.Forward(keyB, payloadAB); err != nil {
		t.Fatalf("clientA.Forward() error: %v", err)
	}
	gotSender, gotPayload, err := clientB.ReadPacket(ctx)
	if err != nil {
		t.Fatalf("clientB.ReadPacket() error: %v", err)
	}
	if gotSender != keyA || !bytes.Equal(gotPayload, payloadAB) {
		t.Fatalf("clientB received sender match=%v len=%d, want sender=A len=%d verbatim",
			gotSender == keyA, len(gotPayload), len(payloadAB))
	}

	payloadBA := []byte("encrypted-wireguard-datagram-b-to-a")
	if err := clientB.Forward(keyA, payloadBA); err != nil {
		t.Fatalf("clientB.Forward() error: %v", err)
	}
	gotSender, gotPayload, err = clientA.ReadPacket(ctx)
	if err != nil {
		t.Fatalf("clientA.ReadPacket() error: %v", err)
	}
	if gotSender != keyB || !bytes.Equal(gotPayload, payloadBA) {
		t.Fatalf("clientA received sender match=%v payload=%q, want sender=B payload=%q",
			gotSender == keyB, gotPayload, payloadBA)
	}

	// ReadPacket honors context timeout cleanly.
	shortCtx, shortCancel := context.WithTimeout(ctx, 80*time.Millisecond)
	defer shortCancel()
	if _, _, err := clientA.ReadPacket(shortCtx); !errors.Is(err, context.DeadlineExceeded) {
		t.Errorf("ReadPacket(timeout) error = %v, want %v", err, context.DeadlineExceeded)
	}

	st := srv.Stats()
	if st.ForwardedPackets != 2 {
		t.Errorf("Stats().ForwardedPackets = %d, want 2", st.ForwardedPackets)
	}
	if st.ForwardedBytes != uint64(len(payloadAB)+len(payloadBA)) {
		t.Errorf("Stats().ForwardedBytes = %d, want %d", st.ForwardedBytes, len(payloadAB)+len(payloadBA))
	}

	if clientA.LocalAddr() == nil || clientA.RelayAddr() == nil {
		t.Error("Client.LocalAddr() and RelayAddr() must be non-nil")
	}
	if err := clientA.Forward(keyB, make([]byte, relay.MaxPayloadSize+1)); !errors.Is(err, relay.ErrPayloadTooLarge) {
		t.Errorf("Forward(oversize) error = %v, want %v", err, relay.ErrPayloadTooLarge)
	}
	canceledCtx, cancelNow := context.WithCancel(ctx)
	cancelNow()
	if _, _, err := clientA.ReadPacket(canceledCtx); !errors.Is(err, context.Canceled) {
		t.Errorf("ReadPacket(canceled ctx) error = %v, want %v", err, context.Canceled)
	}
	if _, err := relay.Dial("not-a-valid-addr", keyA); err == nil {
		t.Error("Dial(invalid addr) = nil error, want error")
	}
}

func TestClientReadPacketDropsSpoofedSource(t *testing.T) {
	t.Parallel()

	ctx, cancel := context.WithTimeout(t.Context(), 10*time.Second)
	defer cancel()

	srv, err := relay.NewServer(relay.Config{})
	if err != nil {
		t.Fatalf("NewServer() error: %v", err)
	}
	conn, err := net.ListenPacket("udp4", "127.0.0.1:0")
	if err != nil {
		t.Fatalf("ListenPacket() error: %v", err)
	}
	t.Cleanup(func() {
		if closeErr := conn.Close(); closeErr != nil && !errors.Is(closeErr, net.ErrClosed) {
			t.Errorf("conn.Close() error: %v", closeErr)
		}
	})

	serveCtx, stopServe := context.WithCancel(ctx)
	serveDone := make(chan error, 1)
	go func() {
		serveDone <- srv.Serve(serveCtx, conn)
	}()
	t.Cleanup(func() {
		stopServe()
		if serveErr := <-serveDone; serveErr != nil && !errors.Is(serveErr, context.Canceled) {
			t.Errorf("Serve() error: %v", serveErr)
		}
	})

	relayAddr := conn.LocalAddr().String()
	keyA := testWGKey(111)
	keyB := testWGKey(112)

	clientA, err := relay.Dial(relayAddr, keyA)
	if err != nil {
		t.Fatalf("Dial(A) error: %v", err)
	}
	t.Cleanup(func() {
		if closeErr := clientA.Close(); closeErr != nil {
			t.Errorf("clientA.Close() error: %v", closeErr)
		}
	})
	clientB, err := relay.Dial(relayAddr, keyB)
	if err != nil {
		t.Fatalf("Dial(B) error: %v", err)
	}
	t.Cleanup(func() {
		if closeErr := clientB.Close(); closeErr != nil {
			t.Errorf("clientB.Close() error: %v", closeErr)
		}
	})

	if err := clientA.Register(); err != nil {
		t.Fatalf("clientA.Register() error: %v", err)
	}
	if err := clientB.Register(); err != nil {
		t.Fatalf("clientB.Register() error: %v", err)
	}

	deadline := time.Now().Add(3 * time.Second)
	for srv.ActivePeers() < 2 && time.Now().Before(deadline) {
		time.Sleep(5 * time.Millisecond)
	}
	if got := srv.ActivePeers(); got != 2 {
		t.Fatalf("ActivePeers() = %d, want 2", got)
	}

	// Open a separate local UDP socket acting as an off-path spoofer.
	spoofConn, err := net.ListenPacket("udp4", "127.0.0.1:0")
	if err != nil {
		t.Fatalf("ListenPacket(spoof) error: %v", err)
	}
	t.Cleanup(func() {
		if closeErr := spoofConn.Close(); closeErr != nil && !errors.Is(closeErr, net.ErrClosed) {
			t.Errorf("spoofConn.Close() error: %v", closeErr)
		}
	})

	spoofFrame, err := relay.EncodeFrame(&relay.Frame{
		Version:       relay.ProtocolVersion,
		Type:          relay.MsgTypeForward,
		SenderWGPub:   keyA,
		ReceiverWGPub: keyB,
		Payload:       []byte("spoofed-off-path-payload"),
	})
	if err != nil {
		t.Fatalf("EncodeFrame(spoof) error: %v", err)
	}

	// Verify a spoofed packet sent alone is dropped and ReadPacket times out.
	if _, err := spoofConn.WriteTo(spoofFrame, clientB.LocalAddr()); err != nil {
		t.Fatalf("spoofConn.WriteTo() error: %v", err)
	}
	shortCtx, shortCancel := context.WithTimeout(ctx, 120*time.Millisecond)
	defer shortCancel()
	if gotSender, gotPayload, err := clientB.ReadPacket(shortCtx); !errors.Is(err, context.DeadlineExceeded) {
		t.Fatalf("ReadPacket(spoofed only) = (%x, %q, %v), want DeadlineExceeded", gotSender, gotPayload, err)
	}

	// Send a spoofed packet immediately before the real relay packet and verify
	// ReadPacket drops the spoofed packet and returns the real relay packet.
	if _, err := spoofConn.WriteTo(spoofFrame, clientB.LocalAddr()); err != nil {
		t.Fatalf("spoofConn.WriteTo(before real) error: %v", err)
	}
	realPayload := []byte("real-relay-forwarded-payload")
	if err := clientA.Forward(keyB, realPayload); err != nil {
		t.Fatalf("clientA.Forward() error: %v", err)
	}
	gotSender, gotPayload, err := clientB.ReadPacket(ctx)
	if err != nil {
		t.Fatalf("clientB.ReadPacket() error: %v", err)
	}
	if gotSender != keyA || !bytes.Equal(gotPayload, realPayload) {
		t.Fatalf("clientB.ReadPacket() = (senderMatch=%v, payload=%q), want (true, %q)",
			gotSender == keyA, gotPayload, realPayload)
	}
}

func TestValidationAndListenAndServe(t *testing.T) {
	t.Parallel()

	if _, err := relay.NewServer(relay.Config{PeerTTL: -time.Second}); err == nil {
		t.Error("NewServer(negative PeerTTL) = nil error, want error")
	}
	if _, err := relay.NewServer(relay.Config{MaxPeers: -1}); err == nil {
		t.Error("NewServer(negative MaxPeers) = nil error, want error")
	}
	if _, err := relay.NewServer(relay.Config{RegisterRatePerSec: math.NaN()}); err == nil {
		t.Error("NewServer(NaN RegisterRatePerSec) = nil error, want error")
	}
	if _, err := relay.NewServer(relay.Config{RegisterRatePerSec: math.Inf(1)}); err == nil {
		t.Error("NewServer(+Inf RegisterRatePerSec) = nil error, want error")
	}
	if _, err := relay.NewKeyTableFilter(nil, nil); !errors.Is(err, relay.ErrNilVerifier) {
		t.Errorf("NewKeyTableFilter(nil) error = %v, want %v", err, relay.ErrNilVerifier)
	}

	srv, err := relay.NewServer(relay.Config{})
	if err != nil {
		t.Fatalf("NewServer() error: %v", err)
	}
	if err := srv.Serve(t.Context(), nil); !errors.Is(err, relay.ErrNilConn) {
		t.Errorf("Serve(nil conn) error = %v, want %v", err, relay.ErrNilConn)
	}

	regA, err := relay.EncodeFrame(&relay.Frame{
		Version:     relay.ProtocolVersion,
		Type:        relay.MsgTypeRegister,
		SenderWGPub: testWGKey(1),
	})
	if err != nil {
		t.Fatalf("EncodeFrame(regA) error: %v", err)
	}
	if _, _, err := srv.HandlePacket(regA, nil); !errors.Is(err, relay.ErrNilSourceAddr) {
		t.Errorf("HandlePacket(nil addr) error = %v, want %v", err, relay.ErrNilSourceAddr)
	}

	signer, err := keytable.GenerateSignerV1("relay-val-test-v1")
	if err != nil {
		t.Fatalf("GenerateSignerV1() error: %v", err)
	}
	verifier, err := keytable.NewVerifier(rcnpb.CryptoSuiteVersion_CRYPTO_SUITE_VERSION_V1, signer.PublicKeyV1())
	if err != nil {
		t.Fatalf("NewVerifier() error: %v", err)
	}
	filter, err := relay.NewKeyTableFilter(verifier, nil)
	if err != nil {
		t.Fatalf("NewKeyTableFilter() error: %v", err)
	}
	if err := filter.Watch(t.Context(), nil); !errors.Is(err, relay.ErrNilClient) {
		t.Errorf("Watch(nil client) error = %v, want %v", err, relay.ErrNilClient)
	}

	// ListenAndServe cleanly binds and exits on context cancel.
	listenCtx, cancelListen := context.WithCancel(t.Context())
	done := make(chan error, 1)
	go func() {
		done <- srv.ListenAndServe(listenCtx, "127.0.0.1:0")
	}()
	time.Sleep(80 * time.Millisecond)
	cancelListen()
	if err := <-done; !errors.Is(err, context.Canceled) {
		t.Errorf("ListenAndServe(cancel) error = %v, want %v", err, context.Canceled)
	}
}

func TestKeyTableFilterRevocationAndFailClosedLeaseExpiry(t *testing.T) {
	t.Parallel()

	clk := newFakeClock()
	signer, err := keytable.GenerateSignerV1("relay-filter-test-v1")
	if err != nil {
		t.Fatalf("GenerateSignerV1() error: %v", err)
	}
	verifier, err := keytable.NewVerifier(rcnpb.CryptoSuiteVersion_CRYPTO_SUITE_VERSION_V1, signer.PublicKeyV1())
	if err != nil {
		t.Fatalf("NewVerifier() error: %v", err)
	}

	const leaseTTL = 30 * time.Minute
	st, err := store.NewMemoryStore(signer, leaseTTL, clk.Now)
	if err != nil {
		t.Fatalf("NewMemoryStore() error: %v", err)
	}
	t.Cleanup(func() {
		if closeErr := st.Close(); closeErr != nil {
			t.Errorf("store.Close() error: %v", closeErr)
		}
	})

	filter, err := relay.NewKeyTableFilter(verifier, clk.Now)
	if err != nil {
		t.Fatalf("NewKeyTableFilter() error: %v", err)
	}
	srv, err := relay.NewServer(relay.Config{
		PeerTTL:   5 * time.Minute,
		AllowPeer: filter.AllowPeer,
		Now:       clk.Now,
	})
	if err != nil {
		t.Fatalf("NewServer() error: %v", err)
	}

	keyA := testWGKey(11)
	keyB := testWGKey(12)
	addrA := testUDPAddr(50001)
	addrB := testUDPAddr(50002)

	// Fail-closed before any signed table is applied.
	if !filter.LeaseExpired() || filter.ActiveCount() != 0 || filter.AllowPeer(keyA) {
		t.Fatal("filter must fail closed before first signed KeyTable")
	}

	regA, err := relay.EncodeFrame(&relay.Frame{Version: 1, Type: relay.MsgTypeRegister, SenderWGPub: keyA})
	if err != nil {
		t.Fatalf("EncodeFrame(regA) error: %v", err)
	}
	regB, err := relay.EncodeFrame(&relay.Frame{Version: 1, Type: relay.MsgTypeRegister, SenderWGPub: keyB})
	if err != nil {
		t.Fatalf("EncodeFrame(regB) error: %v", err)
	}
	fwdAB, err := relay.EncodeFrame(&relay.Frame{
		Version:       1,
		Type:          relay.MsgTypeForward,
		SenderWGPub:   keyA,
		ReceiverWGPub: keyB,
		Payload:       []byte("secret-ciphertext"),
	})
	if err != nil {
		t.Fatalf("EncodeFrame(fwdAB) error: %v", err)
	}

	if _, _, err := srv.HandlePacket(regA, addrA); !errors.Is(err, relay.ErrUnauthorizedPeer) {
		t.Fatalf("HandlePacket(regA before KeyTable) error = %v, want %v", err, relay.ErrUnauthorizedPeer)
	}

	// Enroll A and B and apply epoch 2.
	skt1, err := st.EnrollNode(1, keyA, keytable.IPv4(10, 253, 0, 1), nil, "us-east")
	if err != nil {
		t.Fatalf("EnrollNode(A) error: %v", err)
	}
	skt2, err := st.EnrollNode(2, keyB, keytable.IPv4(10, 253, 0, 2), nil, "us-east")
	if err != nil {
		t.Fatalf("EnrollNode(B) error: %v", err)
	}
	if err := filter.ApplySignedTable(skt2); err != nil {
		t.Fatalf("ApplySignedTable(epoch 2) error: %v", err)
	}
	if filter.Epoch() != 2 || filter.ActiveCount() != 2 || filter.LeaseExpired() {
		t.Fatalf("filter state = (epoch=%d active=%d expired=%v), want (2, 2, false)",
			filter.Epoch(), filter.ActiveCount(), filter.LeaseExpired())
	}

	// Rollback to epoch 1 must be rejected.
	if err := filter.ApplySignedTable(skt1); !errors.Is(err, keytable.ErrEpochRollback) {
		t.Errorf("ApplySignedTable(epoch 1 rollback) error = %v, want %v", err, keytable.ErrEpochRollback)
	}

	// Both peers register and forward successfully.
	if _, _, err := srv.HandlePacket(regA, addrA); err != nil {
		t.Fatalf("HandlePacket(regA) error: %v", err)
	}
	if _, _, err := srv.HandlePacket(regB, addrB); err != nil {
		t.Fatalf("HandlePacket(regB) error: %v", err)
	}
	if dst, out, err := srv.HandlePacket(fwdAB, addrA); err != nil || dst == nil || !bytes.Equal(out, fwdAB) {
		t.Fatalf("HandlePacket(fwdAB authorized) = (%v, len=%d, %v), want verbatim forward", dst, len(out), err)
	}

	// Revoke A -> relay edge immediately drops A's frames as unauthorized.
	skt3, err := st.RevokeNode(1)
	if err != nil {
		t.Fatalf("RevokeNode(1) error: %v", err)
	}
	if err := filter.ApplySignedTable(skt3); err != nil {
		t.Fatalf("ApplySignedTable(epoch 3 revocation) error: %v", err)
	}
	if filter.AllowPeer(keyA) || !filter.AllowPeer(keyB) || filter.ActiveCount() != 1 {
		t.Fatalf("filter after revoking A: allowA=%v allowB=%v active=%d",
			filter.AllowPeer(keyA), filter.AllowPeer(keyB), filter.ActiveCount())
	}
	if _, _, err := srv.HandlePacket(fwdAB, addrA); !errors.Is(err, relay.ErrUnauthorizedPeer) {
		t.Errorf("HandlePacket(revoked A forward) error = %v, want %v", err, relay.ErrUnauthorizedPeer)
	}

	// Forwarding from still-active B to revoked A must also be dropped at relay edge.
	fwdBA, err := relay.EncodeFrame(&relay.Frame{
		Version:       1,
		Type:          relay.MsgTypeForward,
		SenderWGPub:   keyB,
		ReceiverWGPub: keyA,
		Payload:       []byte("to-revoked-a"),
	})
	if err != nil {
		t.Fatalf("EncodeFrame(fwdBA) error: %v", err)
	}
	if _, _, err := srv.HandlePacket(fwdBA, addrB); !errors.Is(err, relay.ErrUnauthorizedPeer) {
		t.Errorf("HandlePacket(B -> revoked A) error = %v, want %v", err, relay.ErrUnauthorizedPeer)
	}

	// Advance clock past LEASE_TTL -> fail-closed even for still-enrolled B!
	clk.Advance(leaseTTL + time.Second)
	if !filter.LeaseExpired() || filter.AllowPeer(keyB) || filter.ActiveCount() != 0 {
		t.Fatalf("filter after lease expiry: expired=%v allowB=%v active=%d, want (true, false, 0)",
			filter.LeaseExpired(), filter.AllowPeer(keyB), filter.ActiveCount())
	}
	if _, _, err := srv.HandlePacket(regB, addrB); !errors.Is(err, relay.ErrUnauthorizedPeer) {
		t.Errorf("HandlePacket(regB after lease expiry) error = %v, want %v", err, relay.ErrUnauthorizedPeer)
	}

	// RefreshLease restores B cleanly.
	skt4, err := st.RefreshLease()
	if err != nil {
		t.Fatalf("RefreshLease() error: %v", err)
	}
	if err := filter.ApplySignedTable(skt4); err != nil {
		t.Fatalf("ApplySignedTable(epoch 4 refresh) error: %v", err)
	}
	if filter.LeaseExpired() || !filter.AllowPeer(keyB) || filter.AllowPeer(keyA) {
		t.Fatalf("filter after refresh: expired=%v allowB=%v allowA=%v",
			filter.LeaseExpired(), filter.AllowPeer(keyB), filter.AllowPeer(keyA))
	}
	if _, _, err := srv.HandlePacket(regB, addrB); err != nil {
		t.Errorf("HandlePacket(regB after refresh) error: %v", err)
	}
}

type noopAuth struct{}

func (noopAuth) AuthenticateNode(context.Context) (uint64, error) {
	return 0, errors.New("unauthenticated")
}

func TestKeyTableFilterWatchLiveCoord(t *testing.T) {
	t.Parallel()

	ctx, cancel := context.WithTimeout(t.Context(), 10*time.Second)
	defer cancel()

	clk := newFakeClock()
	signer, err := keytable.GenerateSignerV1("relay-watch-test-v1")
	if err != nil {
		t.Fatalf("GenerateSignerV1() error: %v", err)
	}
	verifier, err := keytable.NewVerifier(rcnpb.CryptoSuiteVersion_CRYPTO_SUITE_VERSION_V1, signer.PublicKeyV1())
	if err != nil {
		t.Fatalf("NewVerifier() error: %v", err)
	}
	st, err := store.NewMemoryStore(signer, time.Hour, clk.Now)
	if err != nil {
		t.Fatalf("NewMemoryStore() error: %v", err)
	}
	t.Cleanup(func() {
		if closeErr := st.Close(); closeErr != nil {
			t.Errorf("store.Close() error: %v", closeErr)
		}
	})
	coordSrv, err := server.New(st, noopAuth{}, server.WithClock(clk.Now))
	if err != nil {
		t.Fatalf("server.New() error: %v", err)
	}

	lis := bufconn.Listen(1024 * 1024)
	grpcSrv := grpc.NewServer()
	coordSrv.Register(grpcSrv)
	serveDone := make(chan struct{})
	go func() {
		defer close(serveDone)
		if serveErr := grpcSrv.Serve(lis); serveErr != nil && !errors.Is(serveErr, grpc.ErrServerStopped) {
			return
		}
	}()
	t.Cleanup(func() {
		grpcSrv.Stop()
		if closeErr := lis.Close(); closeErr != nil && !errors.Is(closeErr, net.ErrClosed) {
			t.Errorf("lis.Close() error: %v", closeErr)
		}
		<-serveDone
	})

	grpcConn, err := grpc.NewClient(
		"passthrough:///bufnet",
		grpc.WithContextDialer(func(dCtx context.Context, _ string) (net.Conn, error) {
			return lis.DialContext(dCtx)
		}),
		grpc.WithTransportCredentials(insecure.NewCredentials()),
	)
	if err != nil {
		t.Fatalf("grpc.NewClient() error: %v", err)
	}
	t.Cleanup(func() {
		if closeErr := grpcConn.Close(); closeErr != nil {
			t.Errorf("grpcConn.Close() error: %v", closeErr)
		}
	})
	coordClient := rcnpb.NewCoordinationClient(grpcConn)

	filter, err := relay.NewKeyTableFilter(verifier, clk.Now)
	if err != nil {
		t.Fatalf("NewKeyTableFilter() error: %v", err)
	}

	watchCtx, cancelWatch := context.WithCancel(ctx)
	watchDone := make(chan error, 1)
	go func() {
		watchDone <- filter.Watch(watchCtx, coordClient)
	}()
	t.Cleanup(func() {
		cancelWatch()
		if watchErr := <-watchDone; watchErr != nil && !errors.Is(watchErr, context.Canceled) {
			t.Errorf("filter.Watch() error: %v", watchErr)
		}
	})

	keyA := testWGKey(71)
	keyB := testWGKey(72)
	if _, err := st.EnrollNode(1, keyA, keytable.IPv4(10, 253, 1, 1), nil, "us-east"); err != nil {
		t.Fatalf("EnrollNode(A) error: %v", err)
	}
	if _, err := st.EnrollNode(2, keyB, keytable.IPv4(10, 253, 1, 2), nil, "us-east"); err != nil {
		t.Fatalf("EnrollNode(B) error: %v", err)
	}
	if err := filter.WaitForEpoch(ctx, 2); err != nil {
		t.Fatalf("filter.WaitForEpoch(2) error: %v", err)
	}
	if !filter.AllowPeer(keyA) || !filter.AllowPeer(keyB) {
		t.Fatal("filter did not allow enrolled peers A and B")
	}

	// Revoke Node A and verify live Watch stream immediately cuts off A via delta sync.
	if _, err := st.RevokeNode(1); err != nil {
		t.Fatalf("RevokeNode(A) error: %v", err)
	}
	if err := filter.WaitForEpoch(ctx, 3); err != nil {
		t.Fatalf("filter.WaitForEpoch(3) error: %v", err)
	}
	if filter.AllowPeer(keyA) {
		t.Fatal("filter still allows revoked peer A after live Watch update")
	}
	if !filter.AllowPeer(keyB) {
		t.Fatal("filter unexpectedly revoked active peer B")
	}
	if filter.DeltasApplied() == 0 {
		t.Errorf("filter.DeltasApplied() = 0, want >= 1 via WatchKeyTableUpdates")
	}

	// Tampered delta must be rejected fail-closed without mutating epoch or allowlist.
	if _, err := st.RefreshLease(); err != nil {
		t.Fatalf("RefreshLease(epoch 4) error: %v", err)
	}
	if err := filter.WaitForEpoch(ctx, 4); err != nil {
		t.Fatalf("filter.WaitForEpoch(4) error: %v", err)
	}
	delta, ok := st.DeltaSince(3)
	if !ok {
		t.Fatalf("expected DeltaSince(3) to exist")
	}
	badPayload := append([]byte(nil), delta.CanonicalPayload...)
	badPayload[0] ^= 0xff
	badDelta := &rcnpb.SignedKeyTableDelta{
		CanonicalPayload: badPayload,
		Signatures:       delta.Signatures,
		SuiteVersion:     delta.SuiteVersion,
	}
	if err := filter.ApplySignedDelta(badDelta); err == nil {
		t.Error("ApplySignedDelta(tampered) = nil error, want error")
	}
}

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

func TestGenerativeBlindRelayByzantine(t *testing.T) {
	t.Parallel()

	seed := genSeed(t)
	rng := rand.New(rand.NewPCG(seed, seed^0x9e3779b97f4a7c15))

	const (
		numPeers = 12
		maxPeers = 6
		peerTTL  = 90 * time.Second
		numSteps = 600
	)

	clk := newFakeClock()
	peers := make([][keytable.WGKeySize]byte, numPeers)
	addrs := make([]*net.UDPAddr, numPeers)
	for i := range numPeers {
		for j := range peers[i] {
			peers[i][j] = byte(rng.Uint32())
		}
		peers[i][0] |= 1 // Ensure non-zero.
		addrs[i] = testUDPAddr(30000 + i)
	}

	var allowMu sync.RWMutex
	allowed := make(map[[keytable.WGKeySize]byte]bool, numPeers)
	for i := range numPeers {
		allowed[peers[i]] = i < numPeers-2 // Last 2 start unauthorized.
	}
	allowFn := func(pub [keytable.WGKeySize]byte) bool {
		allowMu.RLock()
		defer allowMu.RUnlock()
		return allowed[pub]
	}

	srv, err := relay.NewServer(relay.Config{
		PeerTTL:   peerTTL,
		MaxPeers:  maxPeers,
		AllowPeer: allowFn,
		Now:       clk.Now,
	})
	if err != nil {
		t.Fatalf("seed=%d NewServer() error: %v", seed, err)
	}

	// Reference model tracking lastSeen for active peers so we can verify zero
	// unauthorized forwards and verbatim payload preservation on every forward.
	type modelEntry struct {
		addr     *net.UDPAddr
		lastSeen time.Time
	}
	modelPeers := make(map[[keytable.WGKeySize]byte]modelEntry)
	pruneModel := func(now time.Time) {
		for k, e := range modelPeers {
			if now.After(e.lastSeen.Add(peerTTL)) {
				delete(modelPeers, k)
			}
		}
	}

	var totalForwards uint64
	var totalBytes uint64

	for step := range numSteps {
		op := rng.IntN(7)
		switch op {
		case 0: // Register or Keepalive
			idx := rng.IntN(numPeers)
			pub := peers[idx]
			msgType := relay.MsgTypeRegister
			if rng.IntN(2) == 0 {
				msgType = relay.MsgTypeKeepalive
			}
			// Occasionally roam the peer's UDP port.
			if rng.IntN(4) == 0 {
				addrs[idx] = testUDPAddr(30000 + rng.IntN(5000))
			}
			wire, encErr := relay.EncodeFrame(&relay.Frame{
				Version:     relay.ProtocolVersion,
				Type:        msgType,
				SenderWGPub: pub,
			})
			if encErr != nil {
				t.Fatalf("seed=%d step=%d EncodeFrame(control) error: %v", seed, step, encErr)
			}
			dst, out, hErr := srv.HandlePacket(wire, addrs[idx])
			if dst != nil || out != nil {
				t.Fatalf("seed=%d step=%d control frame produced reflection output (%v, len=%d)", seed, step, dst, len(out))
			}
			now := clk.Now()
			if !allowFn(pub) {
				if !errors.Is(hErr, relay.ErrUnauthorizedPeer) {
					t.Fatalf("seed=%d step=%d unauthorized control error = %v, want %v", seed, step, hErr, relay.ErrUnauthorizedPeer)
				}
				delete(modelPeers, pub)
			} else {
				pruneModel(now)
				if _, exists := modelPeers[pub]; !exists && len(modelPeers) >= maxPeers {
					if !errors.Is(hErr, relay.ErrMaxPeersReached) {
						t.Fatalf("seed=%d step=%d full table control error = %v, want %v", seed, step, hErr, relay.ErrMaxPeersReached)
					}
				} else {
					if hErr != nil {
						t.Fatalf("seed=%d step=%d authorized control error: %v", seed, step, hErr)
					}
					modelPeers[pub] = modelEntry{addr: addrs[idx], lastSeen: now}
				}
			}

		case 1, 2: // Forward random opaque payload (including 0-byte, 1624-byte PQ, and up to MaxPayloadSize)
			srcIdx := rng.IntN(numPeers)
			dstIdx := rng.IntN(numPeers)
			srcPub := peers[srcIdx]
			dstPub := peers[dstIdx]

			var payloadLen int
			switch rng.IntN(4) {
			case 0:
				payloadLen = 0
			case 1:
				payloadLen = 1 + rng.IntN(256)
			case 2:
				payloadLen = 1624
			default:
				payloadLen = rng.IntN(relay.MaxPayloadSize + 1)
			}
			payload := make([]byte, payloadLen)
			for i := range payload {
				payload[i] = byte(rng.Uint32())
			}

			wire, encErr := relay.EncodeFrame(&relay.Frame{
				Version:       relay.ProtocolVersion,
				Type:          relay.MsgTypeForward,
				SenderWGPub:   srcPub,
				ReceiverWGPub: dstPub,
				Payload:       payload,
			})
			if encErr != nil {
				t.Fatalf("seed=%d step=%d EncodeFrame(forward) error: %v", seed, step, encErr)
			}
			dst, out, hErr := srv.HandlePacket(wire, addrs[srcIdx])
			now := clk.Now()

			if srcPub == dstPub {
				if !errors.Is(hErr, relay.ErrSelfForward) || dst != nil || out != nil {
					t.Fatalf("seed=%d step=%d self-forward = (%v, len=%d, %v), want ErrSelfForward",
						seed, step, dst, len(out), hErr)
				}
				break
			}

			if !allowFn(srcPub) {
				if !errors.Is(hErr, relay.ErrUnauthorizedPeer) || dst != nil || out != nil {
					t.Fatalf("seed=%d step=%d unauthorized sender forward = (%v, len=%d, %v), want ErrUnauthorizedPeer",
						seed, step, dst, len(out), hErr)
				}
				delete(modelPeers, srcPub)
				break
			}
			if !allowFn(dstPub) {
				if !errors.Is(hErr, relay.ErrUnauthorizedPeer) || dst != nil || out != nil {
					t.Fatalf("seed=%d step=%d unauthorized receiver forward = (%v, len=%d, %v), want ErrUnauthorizedPeer",
						seed, step, dst, len(out), hErr)
				}
				delete(modelPeers, dstPub)
				break
			}

			// Update sender in model matching server rules.
			if _, exists := modelPeers[srcPub]; exists {
				modelPeers[srcPub] = modelEntry{addr: addrs[srcIdx], lastSeen: now}
			} else {
				if len(modelPeers) >= maxPeers {
					pruneModel(now)
				}
				if len(modelPeers) < maxPeers {
					modelPeers[srcPub] = modelEntry{addr: addrs[srcIdx], lastSeen: now}
				}
			}

			dstEntry, hasDst := modelPeers[dstPub]
			if !hasDst || now.After(dstEntry.lastSeen.Add(peerTTL)) {
				delete(modelPeers, dstPub)
				if hErr != nil || dst != nil || out != nil {
					t.Fatalf("seed=%d step=%d unknown/expired dst forward = (%v, len=%d, %v), want (nil, nil, nil)",
						seed, step, dst, len(out), hErr)
				}
				break
			}

			if hErr != nil || dst == nil {
				t.Fatalf("seed=%d step=%d authorized forward failed: dst=%v err=%v", seed, step, dst, hErr)
			}
			if dst.String() != dstEntry.addr.String() {
				t.Fatalf("seed=%d step=%d forward dst = %v, want %v", seed, step, dst, dstEntry.addr)
			}
			if !bytes.Equal(out, wire) {
				t.Fatalf("seed=%d step=%d forwarded wire frame was mutated!", seed, step)
			}
			parsed, parseErr := relay.ParseFrame(out)
			if parseErr != nil {
				t.Fatalf("seed=%d step=%d ParseFrame(forwarded) error: %v", seed, step, parseErr)
			}
			if !bytes.Equal(parsed.Payload, payload) {
				t.Fatalf("seed=%d step=%d forwarded payload was not byte-for-byte verbatim!", seed, step)
			}
			totalForwards++
			totalBytes += uint64(len(payload))

		case 3: // Malformed random bytes (zero panics, zero forwards)
			n := rng.IntN(200)
			junk := make([]byte, n)
			for i := range junk {
				junk[i] = byte(rng.Uint32())
			}
			if n >= 4 && rng.IntN(2) == 0 {
				copy(junk[:4], relay.Magic[:])
				if n >= 6 {
					junk[4] = relay.ProtocolVersion
					junk[5] = byte(rng.IntN(5))
				}
			}
			dst, out, hErr := srv.HandlePacket(junk, addrs[rng.IntN(numPeers)])
			if _, valid := relay.ParseFrame(junk); valid != nil {
				if hErr == nil || dst != nil || out != nil {
					t.Fatalf("seed=%d step=%d malformed junk accepted: (%v, len=%d, %v)", seed, step, dst, len(out), hErr)
				}
			}

		case 4: // Oversize frame (> MaxPayloadSize)
			oversizeLen := relay.MaxPayloadSize + 1 + rng.IntN(512)
			raw := make([]byte, relay.ForwardHeaderSize+oversizeLen)
			copy(raw[0:4], relay.Magic[:])
			raw[4] = relay.ProtocolVersion
			raw[5] = relay.MsgTypeForward
			binary.BigEndian.PutUint16(raw[6:8], 0)
			copy(raw[8:40], peers[0][:])
			copy(raw[40:72], peers[1][:])
			binary.BigEndian.PutUint16(raw[72:74], uint16(oversizeLen))
			if dst, out, hErr := srv.HandlePacket(raw, addrs[0]); !errors.Is(hErr, relay.ErrPayloadTooLarge) || dst != nil || out != nil {
				t.Fatalf("seed=%d step=%d oversize frame = (%v, len=%d, %v), want ErrPayloadTooLarge",
					seed, step, dst, len(out), hErr)
			}

		case 5: // Clock tick / TTL expiry + occasional PruneExpired
			delta := time.Duration(1+rng.IntN(120)) * time.Second
			clk.Advance(delta)
			if rng.IntN(3) == 0 {
				srv.PruneExpired()
				pruneModel(clk.Now())
			}

		case 6: // Allowlist revocation or re-authorization
			idx := rng.IntN(numPeers)
			allowMu.Lock()
			allowed[peers[idx]] = !allowed[peers[idx]]
			allowMu.Unlock()
		}

		if active := srv.ActivePeers(); active > maxPeers {
			t.Fatalf("seed=%d step=%d ActivePeers() = %d, exceeds MaxPeers=%d", seed, step, active, maxPeers)
		}
	}

	st := srv.Stats()
	if st.ForwardedPackets != totalForwards || st.ForwardedBytes != totalBytes {
		t.Fatalf("seed=%d Stats() = (%d pkts, %d bytes), want (%d, %d)",
			seed, st.ForwardedPackets, st.ForwardedBytes, totalForwards, totalBytes)
	}
}

func FuzzParseRelayFrame(f *testing.F) {
	keyA := testWGKey(1)
	keyB := testWGKey(2)

	reg, err := relay.EncodeFrame(&relay.Frame{
		Version:     relay.ProtocolVersion,
		Type:        relay.MsgTypeRegister,
		SenderWGPub: keyA,
	})
	if err != nil {
		f.Fatalf("EncodeFrame(reg) error: %v", err)
	}
	ka, err := relay.EncodeFrame(&relay.Frame{
		Version:     relay.ProtocolVersion,
		Type:        relay.MsgTypeKeepalive,
		SenderWGPub: keyA,
	})
	if err != nil {
		f.Fatalf("EncodeFrame(ka) error: %v", err)
	}
	fwdEmpty, err := relay.EncodeFrame(&relay.Frame{
		Version:       relay.ProtocolVersion,
		Type:          relay.MsgTypeForward,
		SenderWGPub:   keyA,
		ReceiverWGPub: keyB,
	})
	if err != nil {
		f.Fatalf("EncodeFrame(fwdEmpty) error: %v", err)
	}
	fwdData, err := relay.EncodeFrame(&relay.Frame{
		Version:       relay.ProtocolVersion,
		Type:          relay.MsgTypeForward,
		SenderWGPub:   keyA,
		ReceiverWGPub: keyB,
		Payload:       []byte("fuzz-wireguard-payload"),
	})
	if err != nil {
		f.Fatalf("EncodeFrame(fwdData) error: %v", err)
	}

	f.Add([]byte{})
	f.Add([]byte("RCNR"))
	f.Add(reg)
	f.Add(ka)
	f.Add(fwdEmpty)
	f.Add(fwdData)
	f.Add(append(append([]byte(nil), reg...), 0x01))
	f.Add(fwdData[:len(fwdData)-1])

	f.Fuzz(func(t *testing.T, data []byte) {
		frame, err := relay.ParseFrame(data)
		if err != nil {
			return
		}
		reencoded, encErr := relay.EncodeFrame(frame)
		if encErr != nil {
			t.Fatalf("EncodeFrame(ParseFrame(data)) error: %v", encErr)
		}
		if !bytes.Equal(reencoded, data) {
			t.Fatalf("round-trip mismatch: got %d bytes, want %d bytes", len(reencoded), len(data))
		}
	})
}

func TestServerRejectsSelfForward(t *testing.T) {
	t.Parallel()

	clk := newFakeClock()
	srv, err := relay.NewServer(relay.Config{
		PeerTTL: 2 * time.Minute,
		Now:     clk.Now,
	})
	if err != nil {
		t.Fatalf("NewServer() error: %v", err)
	}

	keyA := testWGKey(55)
	addrA := testUDPAddr(45001)

	selfFwd, err := relay.EncodeFrame(&relay.Frame{
		Version:       relay.ProtocolVersion,
		Type:          relay.MsgTypeForward,
		SenderWGPub:   keyA,
		ReceiverWGPub: keyA,
		Payload:       []byte("reflect-me"),
	})
	if err != nil {
		t.Fatalf("EncodeFrame(selfFwd) error: %v", err)
	}

	// Self-forward from an unregistered peer must be rejected before touching
	// s.peers and must return a nil packet.
	dst, out, err := srv.HandlePacket(selfFwd, addrA)
	if !errors.Is(err, relay.ErrSelfForward) || dst != nil || out != nil {
		t.Fatalf("HandlePacket(selfFwd unregistered) = (%v, %v, %v), want (nil, nil, %v)", dst, out, err, relay.ErrSelfForward)
	}
	if got := srv.ActivePeers(); got != 0 {
		t.Fatalf("ActivePeers() after rejected self-forward = %d, want 0", got)
	}

	// Even after registering keyA, self-forward must still be rejected with nil output.
	regA, err := relay.EncodeFrame(&relay.Frame{
		Version:     relay.ProtocolVersion,
		Type:        relay.MsgTypeRegister,
		SenderWGPub: keyA,
	})
	if err != nil {
		t.Fatalf("EncodeFrame(regA) error: %v", err)
	}
	if _, _, err := srv.HandlePacket(regA, addrA); err != nil {
		t.Fatalf("HandlePacket(regA) error: %v", err)
	}

	dst, out, err = srv.HandlePacket(selfFwd, addrA)
	if !errors.Is(err, relay.ErrSelfForward) || dst != nil || out != nil {
		t.Fatalf("HandlePacket(selfFwd registered) = (%v, %v, %v), want (nil, nil, %v)", dst, out, err, relay.ErrSelfForward)
	}

	st := srv.Stats()
	if st.DroppedMalformed != 2 {
		t.Errorf("Stats().DroppedMalformed = %d, want 2", st.DroppedMalformed)
	}
	if st.ForwardedPackets != 0 {
		t.Errorf("Stats().ForwardedPackets = %d, want 0", st.ForwardedPackets)
	}
}

func TestServerRegisterRateLimit(t *testing.T) {
	t.Parallel()

	t.Run("enforces_per_source_ip_token_bucket", func(t *testing.T) {
		t.Parallel()

		clk := newFakeClock()
		srv, err := relay.NewServer(relay.Config{
			PeerTTL:            2 * time.Minute,
			RegisterRatePerSec: 2,
			RegisterBurst:      3,
			Now:                clk.Now,
		})
		if err != nil {
			t.Fatalf("NewServer() error: %v", err)
		}

		keyA := testWGKey(61)
		keyB := testWGKey(62)
		ipA := &net.UDPAddr{IP: net.IPv4(198, 51, 100, 10), Port: 41001}
		ipADiffPort := &net.UDPAddr{IP: net.IPv4(198, 51, 100, 10), Port: 41002}
		ipAMappedV6 := &net.UDPAddr{IP: net.ParseIP("::ffff:198.51.100.10"), Port: 41003}
		ipB := &net.UDPAddr{IP: net.IPv4(198, 51, 100, 11), Port: 41001}

		regA, err := relay.EncodeFrame(&relay.Frame{
			Version:     relay.ProtocolVersion,
			Type:        relay.MsgTypeRegister,
			SenderWGPub: keyA,
		})
		if err != nil {
			t.Fatalf("EncodeFrame(regA) error: %v", err)
		}
		kaA, err := relay.EncodeFrame(&relay.Frame{
			Version:     relay.ProtocolVersion,
			Type:        relay.MsgTypeKeepalive,
			SenderWGPub: keyA,
		})
		if err != nil {
			t.Fatalf("EncodeFrame(kaA) error: %v", err)
		}
		regB, err := relay.EncodeFrame(&relay.Frame{
			Version:     relay.ProtocolVersion,
			Type:        relay.MsgTypeRegister,
			SenderWGPub: keyB,
		})
		if err != nil {
			t.Fatalf("EncodeFrame(regB) error: %v", err)
		}

		// Consume the full burst of 3 tokens from ipA (register + 2 keepalives).
		for i, pkt := range [][]byte{regA, kaA, kaA} {
			if dst, out, err := srv.HandlePacket(pkt, ipA); err != nil || dst != nil || out != nil {
				t.Fatalf("HandlePacket(burst %d) = (%v, %v, %v), want (nil, nil, nil)", i, dst, out, err)
			}
		}

		// 4th control packet from ipA must be rate limited.
		if dst, out, err := srv.HandlePacket(kaA, ipA); !errors.Is(err, relay.ErrRateLimited) || dst != nil || out != nil {
			t.Fatalf("HandlePacket(4th from ipA) = (%v, %v, %v), want (nil, nil, %v)", dst, out, err, relay.ErrRateLimited)
		}

		// Same source IP on a different port or IPv4-mapped IPv6 shares the bucket.
		if _, _, err := srv.HandlePacket(regA, ipADiffPort); !errors.Is(err, relay.ErrRateLimited) {
			t.Fatalf("HandlePacket(same IP diff port) error = %v, want %v", err, relay.ErrRateLimited)
		}
		if _, _, err := srv.HandlePacket(regA, ipAMappedV6); !errors.Is(err, relay.ErrRateLimited) {
			t.Fatalf("HandlePacket(IPv4-mapped IPv6) error = %v, want %v", err, relay.ErrRateLimited)
		}

		// A different source IP has its own bucket and succeeds immediately.
		if _, _, err := srv.HandlePacket(regB, ipB); err != nil {
			t.Fatalf("HandlePacket(regB from ipB) error: %v", err)
		}

		// Forward traffic from rate-limited ipA is NOT blocked by the register/keepalive limiter.
		fwdAB, err := relay.EncodeFrame(&relay.Frame{
			Version:       relay.ProtocolVersion,
			Type:          relay.MsgTypeForward,
			SenderWGPub:   keyA,
			ReceiverWGPub: keyB,
			Payload:       []byte("opaque-wg-datagram"),
		})
		if err != nil {
			t.Fatalf("EncodeFrame(fwdAB) error: %v", err)
		}
		if dst, out, err := srv.HandlePacket(fwdAB, ipA); err != nil || dst == nil || !bytes.Equal(out, fwdAB) {
			t.Fatalf("HandlePacket(fwdAB while register-limited) = (%v, len=%d, %v), want verbatim forward", dst, len(out), err)
		}

		// Advance 500ms at 2 req/s -> 1 token refilled.
		clk.Advance(500 * time.Millisecond)
		if _, _, err := srv.HandlePacket(kaA, ipA); err != nil {
			t.Fatalf("HandlePacket(after 500ms refill) error: %v", err)
		}
		if _, _, err := srv.HandlePacket(kaA, ipA); !errors.Is(err, relay.ErrRateLimited) {
			t.Fatalf("HandlePacket(immediately after refill consumed) error = %v, want %v", err, relay.ErrRateLimited)
		}

		if got := srv.Stats().DroppedRateLimited; got != 4 {
			t.Errorf("Stats().DroppedRateLimited = %d, want 4", got)
		}
	})

	t.Run("disabled_when_negative", func(t *testing.T) {
		t.Parallel()

		clk := newFakeClock()
		srv, err := relay.NewServer(relay.Config{
			RegisterRatePerSec: -1,
			Now:                clk.Now,
		})
		if err != nil {
			t.Fatalf("NewServer(disabled rate limit) error: %v", err)
		}

		regA, err := relay.EncodeFrame(&relay.Frame{
			Version:     relay.ProtocolVersion,
			Type:        relay.MsgTypeRegister,
			SenderWGPub: testWGKey(63),
		})
		if err != nil {
			t.Fatalf("EncodeFrame(regA) error: %v", err)
		}
		addr := testUDPAddr(42001)
		for i := range 200 {
			if _, _, err := srv.HandlePacket(regA, addr); err != nil {
				t.Fatalf("HandlePacket(iter %d with rate limit disabled) error: %v", i, err)
			}
		}
		if got := srv.Stats().DroppedRateLimited; got != 0 {
			t.Errorf("Stats().DroppedRateLimited = %d, want 0", got)
		}
	})

	t.Run("gates_unregistered_and_roamed_forward_frames", func(t *testing.T) {
		t.Parallel()

		clk := newFakeClock()
		srv, err := relay.NewServer(relay.Config{
			PeerTTL:            2 * time.Minute,
			RegisterRatePerSec: 1,
			RegisterBurst:      1,
			Now:                clk.Now,
		})
		if err != nil {
			t.Fatalf("NewServer() error: %v", err)
		}

		keyA := testWGKey(71)
		keyB := testWGKey(72)
		keyC := testWGKey(73)
		ipA := &net.UDPAddr{IP: net.IPv4(198, 51, 100, 20), Port: 41001}
		ipARoam := &net.UDPAddr{IP: net.IPv4(198, 51, 100, 20), Port: 41002}
		ipB := &net.UDPAddr{IP: net.IPv4(198, 51, 100, 21), Port: 41001}

		regA, err := relay.EncodeFrame(&relay.Frame{
			Version:     relay.ProtocolVersion,
			Type:        relay.MsgTypeRegister,
			SenderWGPub: keyA,
		})
		if err != nil {
			t.Fatalf("EncodeFrame(regA) error: %v", err)
		}
		regB, err := relay.EncodeFrame(&relay.Frame{
			Version:     relay.ProtocolVersion,
			Type:        relay.MsgTypeRegister,
			SenderWGPub: keyB,
		})
		if err != nil {
			t.Fatalf("EncodeFrame(regB) error: %v", err)
		}
		fwdAB, err := relay.EncodeFrame(&relay.Frame{
			Version:       relay.ProtocolVersion,
			Type:          relay.MsgTypeForward,
			SenderWGPub:   keyA,
			ReceiverWGPub: keyB,
			Payload:       []byte("hello-b"),
		})
		if err != nil {
			t.Fatalf("EncodeFrame(fwdAB) error: %v", err)
		}
		fwdCB, err := relay.EncodeFrame(&relay.Frame{
			Version:       relay.ProtocolVersion,
			Type:          relay.MsgTypeForward,
			SenderWGPub:   keyC,
			ReceiverWGPub: keyB,
			Payload:       []byte("unregistered-c"),
		})
		if err != nil {
			t.Fatalf("EncodeFrame(fwdCB) error: %v", err)
		}
		fwdBA, err := relay.EncodeFrame(&relay.Frame{
			Version:       relay.ProtocolVersion,
			Type:          relay.MsgTypeForward,
			SenderWGPub:   keyB,
			ReceiverWGPub: keyA,
			Payload:       []byte("reply-to-a"),
		})
		if err != nil {
			t.Fatalf("EncodeFrame(fwdBA) error: %v", err)
		}

		// Register keyA (consumes ipA's single burst token) and keyB.
		if _, _, err := srv.HandlePacket(regA, ipA); err != nil {
			t.Fatalf("HandlePacket(regA) error: %v", err)
		}
		if _, _, err := srv.HandlePacket(regB, ipB); err != nil {
			t.Fatalf("HandlePacket(regB) error: %v", err)
		}

		// Forward from registered keyA at its recorded addr ipA is NOT rate-limited.
		if dst, out, err := srv.HandlePacket(fwdAB, ipA); err != nil || dst == nil || !bytes.Equal(out, fwdAB) {
			t.Fatalf("HandlePacket(fwdAB same addr) = (%v, len=%d, %v), want forward", dst, len(out), err)
		}

		// Forward from unregistered keyC on exhausted ipA MUST be rate-limited before mutating s.peers.
		if dst, out, err := srv.HandlePacket(fwdCB, ipA); !errors.Is(err, relay.ErrRateLimited) || dst != nil || out != nil {
			t.Fatalf("HandlePacket(fwdCB unregistered) = (%v, %v, %v), want (nil, nil, %v)", dst, out, err, relay.ErrRateLimited)
		}
		if got := srv.ActivePeers(); got != 2 {
			t.Fatalf("ActivePeers() after rate-limited unregistered forward = %d, want 2", got)
		}

		// Forward from registered keyA at a DIFFERENT addr ipARoam MUST be rate-limited
		// and MUST NOT overwrite keyA's recorded addr.
		if dst, out, err := srv.HandlePacket(fwdAB, ipARoam); !errors.Is(err, relay.ErrRateLimited) || dst != nil || out != nil {
			t.Fatalf("HandlePacket(fwdAB roamed addr) = (%v, %v, %v), want (nil, nil, %v)", dst, out, err, relay.ErrRateLimited)
		}
		// Verify keyA's recorded addr is still ipA (unchanged).
		dst, _, err := srv.HandlePacket(fwdBA, ipB)
		if err != nil || dst == nil || dst.String() != ipA.String() {
			t.Fatalf("HandlePacket(fwdBA) dst = (%v, %v), want unchanged %s", dst, err, ipA)
		}

		if got := srv.Stats().DroppedRateLimited; got != 2 {
			t.Errorf("Stats().DroppedRateLimited = %d, want 2", got)
		}

		// After 1s token refill, roamed forward succeeds and updates keyA's addr to ipARoam.
		clk.Advance(time.Second)
		if dst, out, err := srv.HandlePacket(fwdAB, ipARoam); err != nil || dst == nil || !bytes.Equal(out, fwdAB) {
			t.Fatalf("HandlePacket(fwdAB roamed after refill) = (%v, len=%d, %v), want forward", dst, len(out), err)
		}
		dst, _, err = srv.HandlePacket(fwdBA, ipB)
		if err != nil || dst == nil || dst.String() != ipARoam.String() {
			t.Fatalf("HandlePacket(fwdBA after roam) dst = (%v, %v), want %s", dst, err, ipARoam)
		}
	})
}

type fakeRelayUpdatesStream struct {
	grpc.ClientStream
	ctx     context.Context
	updates []*rcnpb.KeyTableUpdate
	idx     int
}

func (f *fakeRelayUpdatesStream) Context() context.Context {
	return f.ctx
}

func (f *fakeRelayUpdatesStream) Recv() (*rcnpb.KeyTableUpdate, error) {
	if f.idx < len(f.updates) {
		upd := f.updates[f.idx]
		f.idx++
		return upd, nil
	}
	<-f.ctx.Done()
	return nil, f.ctx.Err()
}

type digestMismatchRelayClient struct {
	rcnpb.CoordinationClient
	mu              sync.Mutex
	attempts        int
	reqEpochs       chan uint64
	firstStreamDone chan (<-chan struct{})
	firstUpdates    []*rcnpb.KeyTableUpdate
	resyncSnap      *rcnpb.SignedKeyTable
}

func (c *digestMismatchRelayClient) WatchKeyTableUpdates(ctx context.Context, in *rcnpb.SyncRequest, _ ...grpc.CallOption) (grpc.ServerStreamingClient[rcnpb.KeyTableUpdate], error) {
	c.mu.Lock()
	c.attempts++
	attempt := c.attempts
	c.mu.Unlock()

	c.reqEpochs <- in.GetLastSeenEpoch()

	if attempt == 1 {
		c.firstStreamDone <- ctx.Done()
		return &fakeRelayUpdatesStream{
			ctx:     ctx,
			updates: c.firstUpdates,
		}, nil
	}
	return &fakeRelayUpdatesStream{
		ctx: ctx,
		updates: []*rcnpb.KeyTableUpdate{
			{Update: &rcnpb.KeyTableUpdate_FullTable{FullTable: c.resyncSnap}},
		},
	}, nil
}

func TestKeyTableFilter_DeltaDigestMismatchTriggersFullResync(t *testing.T) {
	t.Parallel()

	ctx, cancel := context.WithTimeout(t.Context(), 10*time.Second)
	defer cancel()

	signer, err := keytable.GenerateSignerV1("relay-digest-mismatch-v1")
	if err != nil {
		t.Fatalf("GenerateSignerV1() error: %v", err)
	}
	verifier, err := keytable.NewVerifier(rcnpb.CryptoSuiteVersion_CRYPTO_SUITE_VERSION_V1, signer.PublicKeyV1())
	if err != nil {
		t.Fatalf("NewVerifier() error: %v", err)
	}
	clk := newFakeClock()
	st, err := store.NewMemoryStore(signer, time.Hour, clk.Now)
	if err != nil {
		t.Fatalf("NewMemoryStore() error: %v", err)
	}
	t.Cleanup(func() {
		if closeErr := st.Close(); closeErr != nil {
			t.Errorf("st.Close() error: %v", closeErr)
		}
	})

	keyA := testWGKey(81)
	keyB := testWGKey(82)
	snapEpoch1, err := st.EnrollNode(1, keyA, keytable.IPv4(10, 253, 2, 1), nil, "us-east")
	if err != nil {
		t.Fatalf("EnrollNode(A) error: %v", err)
	}
	snapEpoch2, err := st.EnrollNode(2, keyB, keytable.IPv4(10, 253, 2, 2), nil, "us-west")
	if err != nil {
		t.Fatalf("EnrollNode(B) error: %v", err)
	}

	kt1, err := verifier.VerifySignedKeyTable(snapEpoch1, clk.Now(), 0)
	if err != nil {
		t.Fatalf("VerifySignedKeyTable(epoch 1) error: %v", err)
	}
	kt2, err := verifier.VerifySignedKeyTable(snapEpoch2, clk.Now(), 1)
	if err != nil {
		t.Fatalf("VerifySignedKeyTable(epoch 2) error: %v", err)
	}
	badDelta, err := keytable.ComputeDelta(kt1, kt2)
	if err != nil {
		t.Fatalf("ComputeDelta(1->2) error: %v", err)
	}
	badDelta.FullTableSha384[0] ^= 0xff
	badSignedDelta, err := signer.SignKeyTableDelta(badDelta)
	if err != nil {
		t.Fatalf("SignKeyTableDelta(bad digest) error: %v", err)
	}

	if _, err := verifier.VerifyAndApplyDelta(kt1, badSignedDelta, clk.Now()); !errors.Is(err, keytable.ErrDeltaDigestMismatch) {
		t.Fatalf("VerifyAndApplyDelta(bad digest) error = %v, want %v", err, keytable.ErrDeltaDigestMismatch)
	}

	filter, err := relay.NewKeyTableFilter(verifier, clk.Now)
	if err != nil {
		t.Fatalf("NewKeyTableFilter() error: %v", err)
	}

	client := &digestMismatchRelayClient{
		reqEpochs:       make(chan uint64, 8),
		firstStreamDone: make(chan (<-chan struct{}), 1),
		firstUpdates: []*rcnpb.KeyTableUpdate{
			{Update: &rcnpb.KeyTableUpdate_FullTable{FullTable: snapEpoch1}},
			{Update: &rcnpb.KeyTableUpdate_Delta{Delta: badSignedDelta}},
		},
		resyncSnap: snapEpoch2,
	}

	watchCtx, cancelWatch := context.WithCancel(ctx)
	watchDone := make(chan error, 1)
	go func() {
		watchDone <- filter.Watch(watchCtx, client)
	}()
	t.Cleanup(func() {
		cancelWatch()
		if watchErr := <-watchDone; watchErr != nil && !errors.Is(watchErr, context.Canceled) {
			t.Errorf("filter.Watch() error: %v", watchErr)
		}
	})

	if err := filter.WaitForEpoch(ctx, 2); err != nil {
		t.Fatalf("filter.WaitForEpoch(2) after ErrDeltaDigestMismatch error: %v", err)
	}

	firstDone := <-client.firstStreamDone
	select {
	case <-firstDone:
	case <-time.After(2 * time.Second):
		t.Fatal("first WatchKeyTableUpdates stream context was not canceled after ErrDeltaDigestMismatch")
	}

	firstEpoch := <-client.reqEpochs
	secondEpoch := <-client.reqEpochs
	if firstEpoch != 0 {
		t.Errorf("first WatchKeyTableUpdates LastSeenEpoch = %d, want 0", firstEpoch)
	}
	if secondEpoch != 0 {
		t.Errorf("reconnect WatchKeyTableUpdates LastSeenEpoch after ErrDeltaDigestMismatch = %d, want 0", secondEpoch)
	}
	if filter.FullTablesApplied() != 2 || filter.DeltasApplied() != 0 {
		t.Errorf("filter counts = (full=%d delta=%d), want (2, 0)", filter.FullTablesApplied(), filter.DeltasApplied())
	}
	if !filter.AllowPeer(keyA) || !filter.AllowPeer(keyB) {
		t.Errorf("AllowPeer(A, B) = (%v, %v), want (true, true)", filter.AllowPeer(keyA), filter.AllowPeer(keyB))
	}
}
