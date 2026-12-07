package relay

import (
	"context"
	"errors"
	"fmt"
	"net"
	"time"

	"retrocomp.network/pkg/keytable"
)

const clientReadPollInterval = 50 * time.Millisecond

// ErrZeroPublicKey is returned when a caller supplies an all-zero WireGuard
// static public key.
var ErrZeroPublicKey = errors.New("relay: WireGuard public key must be non-zero")

// Client is a UDP client for the RCN blind encrypted WireGuard relay.
// Register, Keepalive, Forward, and ReadPacket may be called concurrently once
// created via Dial; callers must call Close when finished.
type Client struct {
	conn      net.PacketConn
	relayAddr *net.UDPAddr
	selfWGPub [keytable.WGKeySize]byte
}

// Dial binds an ephemeral local UDP socket and prepares a Client targeting
// relayAddr for the local node identified by selfWGPub.
func Dial(relayAddr string, selfWGPub [keytable.WGKeySize]byte) (*Client, error) {
	if selfWGPub == ([keytable.WGKeySize]byte{}) {
		return nil, ErrZeroPublicKey
	}
	resolved, err := net.ResolveUDPAddr("udp", relayAddr)
	if err != nil {
		return nil, fmt.Errorf("relay: resolve relay address %q: %w", relayAddr, err)
	}

	network := "udp"
	if resolved.IP != nil && resolved.IP.To4() != nil {
		network = "udp4"
	}
	conn, err := net.ListenPacket(network, ":0")
	if err != nil {
		return nil, fmt.Errorf("relay: bind client UDP socket: %w", err)
	}
	return &Client{
		conn:      conn,
		relayAddr: resolved,
		selfWGPub: selfWGPub,
	}, nil
}

// LocalAddr returns the client's local bound UDP address.
func (c *Client) LocalAddr() net.Addr {
	return c.conn.LocalAddr()
}

// RelayAddr returns the resolved UDP address of the blind relay server.
func (c *Client) RelayAddr() net.Addr {
	return c.relayAddr
}

// Register sends a MsgTypeRegister frame to associate this client's UDP
// endpoint with its WireGuard public key on the relay.
func (c *Client) Register() error {
	return c.sendControl(MsgTypeRegister)
}

// Keepalive sends a MsgTypeKeepalive frame to refresh this client's endpoint
// TTL on the relay.
func (c *Client) Keepalive() error {
	return c.sendControl(MsgTypeKeepalive)
}

func (c *Client) sendControl(msgType uint8) error {
	pkt, err := EncodeFrame(&Frame{
		Version:     ProtocolVersion,
		Type:        msgType,
		Flags:       0,
		SenderWGPub: c.selfWGPub,
	})
	if err != nil {
		return err
	}
	if _, err := c.conn.WriteTo(pkt, c.relayAddr); err != nil {
		return fmt.Errorf("relay: send control frame (type %d): %w", msgType, err)
	}
	return nil
}

// Forward encapsulates opaquePayload in a MsgTypeForward frame addressed to
// dstWGPub and sends it to the blind relay server.
func (c *Client) Forward(dstWGPub [keytable.WGKeySize]byte, opaquePayload []byte) error {
	pkt, err := EncodeFrame(&Frame{
		Version:       ProtocolVersion,
		Type:          MsgTypeForward,
		Flags:         0,
		SenderWGPub:   c.selfWGPub,
		ReceiverWGPub: dstWGPub,
		Payload:       opaquePayload,
	})
	if err != nil {
		return err
	}
	if _, err := c.conn.WriteTo(pkt, c.relayAddr); err != nil {
		return fmt.Errorf("relay: send forward frame: %w", err)
	}
	return nil
}

// ReadPacket waits for the next valid MsgTypeForward frame addressed to this
// client from the configured relay server and returns the sender's WireGuard
// public key and opaque payload. Datagrams from unexpected source addresses,
// malformed datagrams, or frames not addressed to this client are ignored.
func (c *Client) ReadPacket(ctx context.Context) (senderWGPub [keytable.WGKeySize]byte, opaquePayload []byte, err error) {
	if err := ctx.Err(); err != nil {
		return senderWGPub, nil, err
	}

	buf := make([]byte, udpReadBufferSize)
	for {
		if err := ctx.Err(); err != nil {
			return senderWGPub, nil, err
		}

		readDeadline := time.Now().Add(clientReadPollInterval)
		if ctxDeadline, ok := ctx.Deadline(); ok && ctxDeadline.Before(readDeadline) {
			readDeadline = ctxDeadline
		}
		if err := c.conn.SetReadDeadline(readDeadline); err != nil {
			if ctxErr := ctx.Err(); ctxErr != nil {
				return senderWGPub, nil, ctxErr
			}
			return senderWGPub, nil, fmt.Errorf("relay: set client read deadline: %w", err)
		}

		n, from, readErr := c.conn.ReadFrom(buf)
		if readErr != nil {
			if ctxErr := ctx.Err(); ctxErr != nil {
				return senderWGPub, nil, ctxErr
			}
			var netErr net.Error
			if errors.As(readErr, &netErr) && netErr.Timeout() {
				continue
			}
			return senderWGPub, nil, fmt.Errorf("relay: read forwarded frame: %w", readErr)
		}

		if !udpAddrEqual(from, c.relayAddr) {
			continue
		}

		frame, parseErr := ParseFrame(buf[:n])
		if parseErr != nil {
			continue
		}
		if frame.Type != MsgTypeForward || frame.ReceiverWGPub != c.selfWGPub {
			continue
		}
		return frame.SenderWGPub, frame.Payload, nil
	}
}

func udpAddrEqual(src net.Addr, expected *net.UDPAddr) bool {
	if expected == nil {
		return false
	}
	srcUDP, ok := src.(*net.UDPAddr)
	if !ok || srcUDP == nil {
		return false
	}
	if srcUDP.Port != expected.Port {
		return false
	}
	srcAP := srcUDP.AddrPort()
	expAP := expected.AddrPort()
	if !srcAP.IsValid() || !expAP.IsValid() {
		return false
	}
	return srcAP.Addr().Unmap() == expAP.Addr().Unmap() && srcAP.Port() == expAP.Port()
}

// Close closes the underlying UDP socket.
func (c *Client) Close() error {
	return c.conn.Close()
}
