// Package relay implements the Retrocomp Network (RCN) blind encrypted
// WireGuard UDP relay protocol, server, public-key-only KeyTable allowlist
// filter, and UDP client.
//
// The relay holds zero private keys and never decrypts, inspects, or mutates
// forwarded payloads; it routes opaque UDP datagrams solely by WireGuard
// static public keys and optionally enforces peer membership and lease
// expiration from hybrid-signed KeyTables streamed from the coordination
// service.
package relay

import (
	"encoding/binary"
	"errors"
	"fmt"

	"retrocomp.network/pkg/keytable"
)

const (
	// ProtocolVersion is the fixed wire protocol version for RCN relay frames.
	ProtocolVersion uint8 = 1

	// MsgTypeRegister registers or refreshes the sender's UDP endpoint mapping.
	// Wire layout: Magic[4] | Version[1] | Type[1] | Flags[2] | SenderWGPub[32] = 40 bytes.
	MsgTypeRegister uint8 = 1

	// MsgTypeForward encapsulates an opaque payload from SenderWGPub to ReceiverWGPub.
	// Wire layout: Magic[4] | Version[1] | Type[1] | Flags[2] | SenderWGPub[32] |
	// ReceiverWGPub[32] | PayloadLen[2] | Payload[PayloadLen].
	MsgTypeForward uint8 = 2

	// MsgTypeKeepalive refreshes the sender's UDP endpoint TTL with the same
	// 40-byte wire layout as MsgTypeRegister.
	MsgTypeKeepalive uint8 = 3

	// RegisterFrameSize is the exact byte length of MsgTypeRegister and
	// MsgTypeKeepalive frames.
	RegisterFrameSize = 4 + 1 + 1 + 2 + keytable.WGKeySize

	// ForwardHeaderSize is the fixed header length of a MsgTypeForward frame
	// preceding Payload.
	ForwardHeaderSize = RegisterFrameSize + keytable.WGKeySize + 2

	// MaxPayloadSize is the maximum opaque payload size carried by a
	// MsgTypeForward frame. It comfortably fits both WireGuard MTU frames and
	// 1,624-byte pqdaemon ML-KEM-1024 datagrams.
	MaxPayloadSize = 4096

	// MaxFrameSize is the maximum valid wire size of any v1 relay frame.
	MaxFrameSize = ForwardHeaderSize + MaxPayloadSize
)

// Magic is the 4-byte ASCII wire prefix identifying RCN blind relay frames.
var Magic = [4]byte{'R', 'C', 'N', 'R'}

// Wire protocol sentinel errors returned by EncodeFrame and ParseFrame.
var (
	ErrNilFrame           = errors.New("relay: frame is nil")
	ErrInvalidMagic       = errors.New("relay: invalid protocol magic")
	ErrUnsupportedVersion = errors.New("relay: unsupported protocol version")
	ErrInvalidMessageType = errors.New("relay: invalid message type")
	ErrNonZeroFlags       = errors.New("relay: reserved flags must be zero")
	ErrInvalidFrameSize   = errors.New("relay: invalid frame size")
	ErrPayloadTooLarge    = errors.New("relay: payload exceeds maximum size")
	ErrUnexpectedPayload  = errors.New("relay: register and keepalive frames must not carry payload")
)

// Frame represents one versioned RCN blind relay UDP frame.
type Frame struct {
	Version       uint8
	Type          uint8
	Flags         uint16
	SenderWGPub   [keytable.WGKeySize]byte
	ReceiverWGPub [keytable.WGKeySize]byte
	Payload       []byte
}

// EncodeFrame validates f and serializes it into a wire-format UDP datagram.
func EncodeFrame(f *Frame) ([]byte, error) {
	if f == nil {
		return nil, ErrNilFrame
	}
	if f.Version != ProtocolVersion {
		return nil, fmt.Errorf("%w: got %d", ErrUnsupportedVersion, f.Version)
	}
	if f.Flags != 0 {
		return nil, fmt.Errorf("%w: got 0x%04x", ErrNonZeroFlags, f.Flags)
	}

	switch f.Type {
	case MsgTypeRegister, MsgTypeKeepalive:
		if len(f.Payload) != 0 {
			return nil, fmt.Errorf("%w: got %d bytes", ErrUnexpectedPayload, len(f.Payload))
		}
		buf := make([]byte, RegisterFrameSize)
		copy(buf[0:4], Magic[:])
		buf[4] = f.Version
		buf[5] = f.Type
		binary.BigEndian.PutUint16(buf[6:8], f.Flags)
		copy(buf[8:40], f.SenderWGPub[:])
		return buf, nil

	case MsgTypeForward:
		if len(f.Payload) > MaxPayloadSize {
			return nil, fmt.Errorf("%w: got %d bytes, max %d", ErrPayloadTooLarge, len(f.Payload), MaxPayloadSize)
		}
		buf := make([]byte, ForwardHeaderSize+len(f.Payload))
		copy(buf[0:4], Magic[:])
		buf[4] = f.Version
		buf[5] = f.Type
		binary.BigEndian.PutUint16(buf[6:8], f.Flags)
		copy(buf[8:40], f.SenderWGPub[:])
		copy(buf[40:72], f.ReceiverWGPub[:])
		binary.BigEndian.PutUint16(buf[72:74], uint16(len(f.Payload)))
		copy(buf[74:], f.Payload)
		return buf, nil

	default:
		return nil, fmt.Errorf("%w: got %d", ErrInvalidMessageType, f.Type)
	}
}

// ParseFrame strictly validates pkt as a v1 RCN blind relay frame with exact
// length checks (no truncation, no trailing bytes). It copies any payload out
// of pkt and never panics on arbitrary input.
func ParseFrame(pkt []byte) (*Frame, error) {
	if len(pkt) < RegisterFrameSize {
		return nil, fmt.Errorf("%w: got %d bytes, minimum %d", ErrInvalidFrameSize, len(pkt), RegisterFrameSize)
	}
	if pkt[0] != Magic[0] || pkt[1] != Magic[1] || pkt[2] != Magic[2] || pkt[3] != Magic[3] {
		return nil, ErrInvalidMagic
	}
	version := pkt[4]
	if version != ProtocolVersion {
		return nil, fmt.Errorf("%w: got %d", ErrUnsupportedVersion, version)
	}
	msgType := pkt[5]
	flags := binary.BigEndian.Uint16(pkt[6:8])
	if flags != 0 {
		return nil, fmt.Errorf("%w: got 0x%04x", ErrNonZeroFlags, flags)
	}

	switch msgType {
	case MsgTypeRegister, MsgTypeKeepalive:
		if len(pkt) != RegisterFrameSize {
			return nil, fmt.Errorf("%w: got %d bytes, want %d", ErrInvalidFrameSize, len(pkt), RegisterFrameSize)
		}
		f := &Frame{
			Version: version,
			Type:    msgType,
			Flags:   flags,
		}
		copy(f.SenderWGPub[:], pkt[8:40])
		return f, nil

	case MsgTypeForward:
		if len(pkt) < ForwardHeaderSize {
			return nil, fmt.Errorf("%w: forward frame has %d bytes, minimum %d", ErrInvalidFrameSize, len(pkt), ForwardHeaderSize)
		}
		payloadLen := int(binary.BigEndian.Uint16(pkt[72:74]))
		if payloadLen > MaxPayloadSize {
			return nil, fmt.Errorf("%w: declared %d bytes, max %d", ErrPayloadTooLarge, payloadLen, MaxPayloadSize)
		}
		wantLen := ForwardHeaderSize + payloadLen
		if len(pkt) != wantLen {
			return nil, fmt.Errorf("%w: got %d bytes, want %d", ErrInvalidFrameSize, len(pkt), wantLen)
		}
		f := &Frame{
			Version: version,
			Type:    msgType,
			Flags:   flags,
		}
		copy(f.SenderWGPub[:], pkt[8:40])
		copy(f.ReceiverWGPub[:], pkt[40:72])
		if payloadLen > 0 {
			f.Payload = make([]byte, payloadLen)
			copy(f.Payload, pkt[74:wantLen])
		}
		return f, nil

	default:
		return nil, fmt.Errorf("%w: got %d", ErrInvalidMessageType, msgType)
	}
}
