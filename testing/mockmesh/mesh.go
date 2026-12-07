// Package mockmesh provides an in-process two-node (or multi-node) mock
// Retrocomp Network mesh backed by a real coord/store.MemoryStore, real
// coord/server.Server over bufconn gRPC, an injectable clock, real hybrid
// signature verification, and an AEAD-encrypted WireGuard-style data plane
// supporting both DirectP2P and BlindRelay transit modes.
package mockmesh

import (
	"bytes"
	"context"
	"crypto/aes"
	"crypto/cipher"
	"crypto/rand"
	"crypto/sha256"
	"encoding/binary"
	"errors"
	"fmt"
	"io"
	"net"
	"strconv"
	"sync"
	"sync/atomic"
	"time"

	"google.golang.org/grpc"
	"google.golang.org/grpc/credentials/insecure"
	"google.golang.org/grpc/metadata"
	"google.golang.org/grpc/test/bufconn"

	"retrocomp.network/coord/server"
	"retrocomp.network/coord/store"
	rcnpb "retrocomp.network/librcn-api"
	"retrocomp.network/pkg/keytable"
)

const (
	// NodeIDHeader is the gRPC metadata key carrying the calling node's ID.
	NodeIDHeader = "x-rcn-node-id"

	bufconnSize       = 1024 * 1024
	pairwiseKeyDomain = "rcn-mockmesh-aead-v1"
)

// Data-plane and mesh sentinel errors.
var (
	ErrLeaseExpired            = errors.New("mockmesh: local key table missing or lease expired")
	ErrUnknownSelf             = errors.New("mockmesh: local node key not present in verified key table")
	ErrUnknownPeer             = errors.New("mockmesh: peer not present in verified key table")
	ErrSourceNotAllowed        = errors.New("mockmesh: source IP not in sender AllowedIPs")
	ErrDestinationNotAllowed   = errors.New("mockmesh: destination IP not in receiver AllowedIPs")
	ErrRecipientMismatch       = errors.New("mockmesh: packet receiver key does not match local node")
	ErrAEADOpenFailed          = errors.New("mockmesh: AEAD authentication failed")
	ErrNodeNotRegistered       = errors.New("mockmesh: destination node not registered on transport")
	ErrCentralTransitForbidden = errors.New("mockmesh: data-plane transit via coordination server is forbidden")
)

// TransitMode identifies whether a data-plane packet travels direct P2P,
// through the untrusted blind relay, or attempts forbidden central-server
// transit.
type TransitMode int

const (
	// DirectP2P delivers packets directly between peers.
	DirectP2P TransitMode = iota
	// BlindRelay routes encrypted packets through an untrusted blind relay.
	BlindRelay
	// CentralCoord represents a forbidden attempt to route data-plane packets
	// through the central coordination server.
	CentralCoord
)

// DataPacket represents an AEAD-encrypted overlay data packet in transit.
type DataPacket struct {
	SenderPubKey   [keytable.WGKeySize]byte
	ReceiverPubKey [keytable.WGKeySize]byte
	SrcIP          uint32
	DstIP          uint32
	Mode           TransitMode
	Nonce          []byte
	Ciphertext     []byte
}

// TransportStats records data-plane packet delivery counters. CoordDataPackets
// tracks attempted data-plane transits via the coordination server (both
// CentralCoord transport attempts and any non-control-plane RPCs observed on
// the coordination server) and must remain zero during normal mesh operation.
type TransportStats struct {
	DirectPackets    uint64
	RelayPackets     uint64
	CoordDataPackets uint64
}

// CoordRPCStats summarizes RPCs observed by a coordination server's gRPC
// interceptors.
type CoordRPCStats struct {
	ControlPlaneRPCs    uint64
	NonControlPlaneRPCs uint64
}

var allowedControlPlaneMethods = map[string]struct{}{
	"/network.retrocomp.coord.Coordination/GetKeyTable":          {},
	"/network.retrocomp.coord.Coordination/WatchKeyTable":        {},
	"/network.retrocomp.coord.Coordination/WatchKeyTableUpdates": {},
	"/network.retrocomp.coord.Coordination/GetPeerMLKEMKey":      {},
	"/network.retrocomp.coord.Coordination/UpdateUnderlay":       {},
	"/network.retrocomp.coord.Coordination/RotateKey":            {},
	"/network.retrocomp.coord.Coordination/RegisterMLKEMKey":     {},
	"/network.retrocomp.services.IPAllocation/Request":           {},
	"/network.retrocomp.services.IPAllocation/Release":           {},
	"/network.retrocomp.services.IPAllocation/GetAll":            {},
}

// IsControlPlaneMethod reports whether fullMethod is an allowlisted
// coordination control-plane gRPC method.
func IsControlPlaneMethod(fullMethod string) bool {
	_, ok := allowedControlPlaneMethods[fullMethod]
	return ok
}

// CoordTrafficMonitor intercepts unary, streaming, and unknown-service gRPC
// traffic on a coordination server to enforce and measure control-plane /
// data-plane separation.
type CoordTrafficMonitor struct {
	controlPlaneRPCs    atomic.Uint64
	nonControlPlaneRPCs atomic.Uint64
	transport           *MockTransport
}

// NewCoordTrafficMonitor returns a CoordTrafficMonitor. When transport is
// non-nil, any non-control-plane RPC reaching the coordination server also
// increments transport's CoordDataPackets counter.
func NewCoordTrafficMonitor(transport *MockTransport) *CoordTrafficMonitor {
	return &CoordTrafficMonitor{transport: transport}
}

func (m *CoordTrafficMonitor) recordMethod(fullMethod string) {
	if IsControlPlaneMethod(fullMethod) {
		m.controlPlaneRPCs.Add(1)
		return
	}
	m.nonControlPlaneRPCs.Add(1)
	if m.transport != nil {
		m.transport.RecordCoordDataPacket()
	}
}

// ServerOptions returns gRPC server options wiring unary, streaming, and
// unknown-service interception into a coordination gRPC server.
func (m *CoordTrafficMonitor) ServerOptions() []grpc.ServerOption {
	return []grpc.ServerOption{
		grpc.ChainUnaryInterceptor(func(
			ctx context.Context,
			req any,
			info *grpc.UnaryServerInfo,
			handler grpc.UnaryHandler,
		) (any, error) {
			m.recordMethod(info.FullMethod)
			return handler(ctx, req)
		}),
		grpc.ChainStreamInterceptor(func(
			srv any,
			ss grpc.ServerStream,
			info *grpc.StreamServerInfo,
			handler grpc.StreamHandler,
		) error {
			m.recordMethod(info.FullMethod)
			return handler(srv, ss)
		}),
		grpc.UnknownServiceHandler(func(_ any, stream grpc.ServerStream) error {
			method, _ := grpc.MethodFromServerStream(stream)
			return fmt.Errorf("%w: unexpected coord RPC %q", ErrCentralTransitForbidden, method)
		}),
	}
}

// Stats returns the current coordination server RPC counters.
func (m *CoordTrafficMonitor) Stats() CoordRPCStats {
	return CoordRPCStats{
		ControlPlaneRPCs:    m.controlPlaneRPCs.Load(),
		NonControlPlaneRPCs: m.nonControlPlaneRPCs.Load(),
	}
}

// MetadataAuthenticator implements server.NodeAuthenticator by extracting the
// calling node's numeric ID from incoming gRPC metadata.
type MetadataAuthenticator struct{}

// AuthenticateNode extracts and validates the calling node ID from ctx.
func (MetadataAuthenticator) AuthenticateNode(ctx context.Context) (uint64, error) {
	md, ok := metadata.FromIncomingContext(ctx)
	if !ok {
		return 0, errors.New("missing gRPC metadata")
	}
	vals := md.Get(NodeIDHeader)
	if len(vals) != 1 {
		return 0, errors.New("missing node ID header")
	}
	id, err := strconv.ParseUint(vals[0], 10, 64)
	if err != nil || id == 0 {
		return 0, errors.New("invalid node ID header")
	}
	return id, nil
}

// WithNodeAuth attaches nodeID to outgoing gRPC metadata on ctx.
func WithNodeAuth(ctx context.Context, nodeID uint64) context.Context {
	return metadata.NewOutgoingContext(ctx, metadata.Pairs(NodeIDHeader, strconv.FormatUint(nodeID, 10)))
}

type mockClock struct {
	mu  sync.RWMutex
	now time.Time
}

func (c *mockClock) Now() time.Time {
	c.mu.RLock()
	defer c.mu.RUnlock()
	return c.now
}

func (c *mockClock) Advance(d time.Duration) {
	c.mu.Lock()
	defer c.mu.Unlock()
	c.now = c.now.Add(d)
}

// MockTransport delivers encrypted DataPackets between MockNodes via DirectP2P
// or BlindRelay, rejecting and counting any attempted data-plane transit
// through the coordination server.
type MockTransport struct {
	directPackets    atomic.Uint64
	relayPackets     atomic.Uint64
	coordDataPackets atomic.Uint64

	mu          sync.RWMutex
	nodes       map[uint64]*MockNode
	relayTamper func(*DataPacket)
}

// NewMockTransport creates an empty MockTransport.
func NewMockTransport() *MockTransport {
	return &MockTransport{
		nodes: make(map[uint64]*MockNode),
	}
}

// Register attaches node to the transport for packet delivery.
func (tr *MockTransport) Register(node *MockNode) {
	tr.mu.Lock()
	defer tr.mu.Unlock()
	tr.nodes[node.nodeID] = node
}

// SetRelayTamperHook configures an optional hook invoked on packets traversing
// BlindRelay mode before delivery. Pass nil to disable tampering.
func (tr *MockTransport) SetRelayTamperHook(fn func(*DataPacket)) {
	tr.mu.Lock()
	defer tr.mu.Unlock()
	tr.relayTamper = fn
}

// RecordCoordDataPacket records an attempted data-plane transit via the
// coordination server.
func (tr *MockTransport) RecordCoordDataPacket() {
	tr.coordDataPackets.Add(1)
}

// Stats returns the current transport packet counters.
func (tr *MockTransport) Stats() TransportStats {
	return TransportStats{
		DirectPackets:    tr.directPackets.Load(),
		RelayPackets:     tr.relayPackets.Load(),
		CoordDataPackets: tr.coordDataPackets.Load(),
	}
}

// Transmit routes pkt to the registered node holding pkt.ReceiverPubKey.
func (tr *MockTransport) Transmit(pkt *DataPacket) ([]byte, error) {
	tr.mu.RLock()
	var dst *MockNode
	for _, n := range tr.nodes {
		if n.PubKey() == pkt.ReceiverPubKey {
			dst = n
			break
		}
	}
	tr.mu.RUnlock()

	if dst == nil {
		return nil, ErrNodeNotRegistered
	}
	return tr.TransmitTo(dst, pkt)
}

// TransmitTo routes pkt to dst using pkt.Mode (DirectP2P or BlindRelay),
// applying any configured relay tamper hook in BlindRelay mode.
func (tr *MockTransport) TransmitTo(dst *MockNode, pkt *DataPacket) ([]byte, error) {
	wire := clonePacket(pkt)
	switch wire.Mode {
	case DirectP2P:
		tr.directPackets.Add(1)
	case BlindRelay:
		tr.relayPackets.Add(1)
		tr.mu.RLock()
		hook := tr.relayTamper
		tr.mu.RUnlock()
		if hook != nil {
			hook(wire)
		}
	case CentralCoord:
		tr.coordDataPackets.Add(1)
		return nil, ErrCentralTransitForbidden
	default:
		return nil, fmt.Errorf("unknown transit mode %d", wire.Mode)
	}
	return dst.ReceivePacket(wire)
}

// MockMesh hosts a real coordination server over bufconn, an injectable clock,
// a verifier, and a data-plane MockTransport shared by attached MockNodes.
type MockMesh struct {
	clock      *mockClock
	signer     *keytable.SignerV1
	verifier   *keytable.Verifier
	store      *store.MemoryStore
	transport  *MockTransport
	rpcMonitor *CoordTrafficMonitor

	lis        *bufconn.Listener
	grpcServer *grpc.Server
	serveDone  chan struct{}
	conn       *grpc.ClientConn
	client     rcnpb.CoordinationClient

	mu    sync.Mutex
	nodes []*MockNode
}

// NewMockMesh starts a Coordination gRPC server backed by MemoryStore with the
// given leaseTTL and returns a ready MockMesh. Callers must call Close.
func NewMockMesh(leaseTTL time.Duration) (*MockMesh, error) {
	signer, err := keytable.GenerateSignerV1("coord-mockmesh-v1")
	if err != nil {
		return nil, fmt.Errorf("generate signer: %w", err)
	}
	verifier, err := keytable.NewVerifier(rcnpb.CryptoSuiteVersion_CRYPTO_SUITE_VERSION_V1, signer.PublicKeyV1())
	if err != nil {
		return nil, fmt.Errorf("new verifier: %w", err)
	}
	clk := &mockClock{now: time.Unix(1_700_000_000, 0).UTC()}
	st, err := store.NewMemoryStore(signer, leaseTTL, clk.Now)
	if err != nil {
		return nil, fmt.Errorf("new memory store: %w", err)
	}
	srv, err := server.New(st, MetadataAuthenticator{}, server.WithClock(clk.Now))
	if err != nil {
		return nil, fmt.Errorf("new coord server: %w", err)
	}

	transport := NewMockTransport()
	rpcMonitor := NewCoordTrafficMonitor(transport)

	lis := bufconn.Listen(bufconnSize)
	grpcServer := grpc.NewServer(rpcMonitor.ServerOptions()...)
	rcnpb.RegisterCoordinationServer(grpcServer, srv)

	serveDone := make(chan struct{})
	go func() {
		defer close(serveDone)
		if serveErr := grpcServer.Serve(lis); serveErr != nil && !errors.Is(serveErr, grpc.ErrServerStopped) {
			// Server terminated unexpectedly during shutdown; nothing further to do.
			return
		}
	}()

	conn, err := grpc.NewClient(
		"passthrough:///bufnet",
		grpc.WithContextDialer(func(ctx context.Context, _ string) (net.Conn, error) {
			return lis.DialContext(ctx)
		}),
		grpc.WithTransportCredentials(insecure.NewCredentials()),
	)
	if err != nil {
		grpcServer.Stop()
		_ = lis.Close() // Best-effort cleanup on dial failure.
		<-serveDone
		return nil, fmt.Errorf("dial bufconn: %w", err)
	}

	return &MockMesh{
		clock:      clk,
		signer:     signer,
		verifier:   verifier,
		store:      st,
		transport:  transport,
		rpcMonitor: rpcMonitor,
		lis:        lis,
		grpcServer: grpcServer,
		serveDone:  serveDone,
		conn:       conn,
		client:     rcnpb.NewCoordinationClient(conn),
	}, nil
}

// Store returns the coordination MemoryStore.
func (m *MockMesh) Store() *store.MemoryStore {
	return m.store
}

// Client returns a real gRPC CoordinationClient connected over bufconn.
func (m *MockMesh) Client() rcnpb.CoordinationClient {
	return m.client
}

// Conn returns the underlying gRPC client connection to the coordination server.
func (m *MockMesh) Conn() *grpc.ClientConn {
	return m.conn
}

// CoordRPCStats returns the gRPC RPC counters observed on the coordination server.
func (m *MockMesh) CoordRPCStats() CoordRPCStats {
	return m.rpcMonitor.Stats()
}

// Verifier returns the pinned V1 hybrid key table verifier.
func (m *MockMesh) Verifier() *keytable.Verifier {
	return m.verifier
}

// Transport returns the mesh's data-plane MockTransport.
func (m *MockMesh) Transport() *MockTransport {
	return m.transport
}

// Now returns the mesh's current mock clock timestamp.
func (m *MockMesh) Now() time.Time {
	return m.clock.Now()
}

// AdvanceClock moves the shared mock clock forward by d.
func (m *MockMesh) AdvanceClock(d time.Duration) {
	m.clock.Advance(d)
}

// EnrollNode enrolls a new node into coord, creates a corresponding MockNode,
// and registers it on the data-plane transport.
func (m *MockMesh) EnrollNode(
	nodeID uint64,
	pubKey [keytable.WGKeySize]byte,
	mgmtIP uint32,
	underlays []*rcnpb.UnderlayEndpoint,
	relayRegion string,
) (*MockNode, error) {
	if _, err := m.store.EnrollNode(nodeID, pubKey, mgmtIP, underlays, relayRegion); err != nil {
		return nil, err
	}
	node := &MockNode{
		nodeID:      nodeID,
		mesh:        m,
		verifier:    m.verifier,
		pubKey:      pubKey,
		epochNotify: make(chan struct{}),
	}
	m.transport.Register(node)
	m.mu.Lock()
	m.nodes = append(m.nodes, node)
	m.mu.Unlock()
	return node, nil
}

// Close disconnects all nodes, closes the gRPC client connection, and stops the
// in-process gRPC server cleanly.
func (m *MockMesh) Close() error {
	m.mu.Lock()
	nodes := append([]*MockNode(nil), m.nodes...)
	m.mu.Unlock()

	for _, n := range nodes {
		n.Disconnect()
	}

	var errs []error
	if err := m.conn.Close(); err != nil {
		errs = append(errs, fmt.Errorf("close client conn: %w", err))
	}
	m.grpcServer.GracefulStop()
	if err := m.lis.Close(); err != nil && !errors.Is(err, net.ErrClosed) {
		errs = append(errs, fmt.Errorf("close bufconn listener: %w", err))
	}
	<-m.serveDone
	return errors.Join(errs...)
}

// MockNode represents an Endpoint participating in a MockMesh. It watches
// signed KeyTable updates over gRPC, verifies them fail-closed, and sends and
// receives AEAD-encrypted WireGuard-style overlay packets.
type MockNode struct {
	nodeID   uint64
	mesh     *MockMesh
	verifier *keytable.Verifier

	mu          sync.RWMutex
	pubKey      [keytable.WGKeySize]byte
	lastEpoch   uint64
	expiresAt   int64
	index       *keytable.Index
	latestKT    *rcnpb.KeyTable
	received    [][]byte
	epochNotify chan struct{}

	streamMu     sync.Mutex
	streamCancel context.CancelFunc
	streamDone   chan struct{}
}

// NodeID returns the node's enrolled identifier.
func (n *MockNode) NodeID() uint64 {
	return n.nodeID
}

// PubKey returns the node's active 32-byte WireGuard static public key.
func (n *MockNode) PubKey() [keytable.WGKeySize]byte {
	n.mu.RLock()
	defer n.mu.RUnlock()
	return n.pubKey
}

// LastEpoch returns the highest verified KeyTable epoch accepted by this node.
func (n *MockNode) LastEpoch() uint64 {
	n.mu.RLock()
	defer n.mu.RUnlock()
	return n.lastEpoch
}

// Index returns the node's latest verified keytable Index, or nil before sync.
func (n *MockNode) Index() *keytable.Index {
	n.mu.RLock()
	defer n.mu.RUnlock()
	return n.index
}

// Received returns a defensive copy of all decrypted payloads received so far.
func (n *MockNode) Received() [][]byte {
	n.mu.RLock()
	defer n.mu.RUnlock()
	out := make([][]byte, len(n.received))
	for i, p := range n.received {
		out[i] = append([]byte(nil), p...)
	}
	return out
}

// StartWatch opens a live WatchKeyTable gRPC stream and begins verifying and
// applying updates in a background goroutine until Disconnect or ctx cancel.
func (n *MockNode) StartWatch(ctx context.Context) error {
	return n.Reconnect(ctx)
}

// Reconnect starts (or restarts) the node's live WatchKeyTable gRPC stream
// starting from its highest accepted epoch.
func (n *MockNode) Reconnect(ctx context.Context) error {
	n.Disconnect()

	streamCtx, cancel := context.WithCancel(ctx)
	stream, err := n.mesh.client.WatchKeyTable(streamCtx, &rcnpb.SyncRequest{
		LastSeenEpoch: n.LastEpoch(),
	})
	if err != nil {
		cancel()
		return fmt.Errorf("watch key table: %w", err)
	}

	done := make(chan struct{})
	n.streamMu.Lock()
	n.streamCancel = cancel
	n.streamDone = done
	n.streamMu.Unlock()

	go func() {
		defer close(done)
		for {
			skt, recvErr := stream.Recv()
			if recvErr != nil {
				if errors.Is(recvErr, io.EOF) || streamCtx.Err() != nil {
					return
				}
				return
			}
			// Fail-closed: reject invalid/expired/rolled-back updates while
			// continuing to listen for a subsequent valid epoch (e.g. after RefreshLease).
			_, _ = n.applySignedTable(skt) // Errors intentionally keep prior verified state.
		}
	}()
	return nil
}

// Disconnect terminates the node's WatchKeyTable stream, simulating a network
// partition from the coordination server. It waits for the watcher goroutine
// to exit before returning.
func (n *MockNode) Disconnect() {
	n.streamMu.Lock()
	cancel := n.streamCancel
	done := n.streamDone
	n.streamCancel = nil
	n.streamDone = nil
	n.streamMu.Unlock()

	if cancel != nil {
		cancel()
	}
	if done != nil {
		<-done
	}
}

// WaitForEpoch blocks until the node has verified and applied a KeyTable with
// epoch >= minEpoch, or until ctx is canceled.
func (n *MockNode) WaitForEpoch(ctx context.Context, minEpoch uint64) error {
	for {
		n.mu.RLock()
		if n.lastEpoch >= minEpoch {
			n.mu.RUnlock()
			return nil
		}
		ch := n.epochNotify
		n.mu.RUnlock()

		select {
		case <-ctx.Done():
			return ctx.Err()
		case <-ch:
		}
	}
}

// UpdateUnderlay calls the real gRPC UpdateUnderlay RPC authenticated as this node.
func (n *MockNode) UpdateUnderlay(ctx context.Context, endpoints []*rcnpb.UnderlayEndpoint) error {
	_, err := n.mesh.client.UpdateUnderlay(WithNodeAuth(ctx, n.nodeID), &rcnpb.UpdateUnderlayRequest{
		UnderlayEndpoints: endpoints,
	})
	return err
}

// RotateKey calls the real gRPC RotateKey RPC authenticated as this node,
// updates the node's local active public key, and applies the returned signed
// KeyTable.
func (n *MockNode) RotateKey(ctx context.Context, newPubKey [keytable.WGKeySize]byte) (*rcnpb.SignedKeyTable, error) {
	resp, err := n.mesh.client.RotateKey(WithNodeAuth(ctx, n.nodeID), &rcnpb.RotateKeyRequest{
		NewWgPublicKey: newPubKey[:],
	})
	if err != nil {
		return nil, err
	}

	n.mu.Lock()
	n.pubKey = newPubKey
	n.mu.Unlock()

	if _, err := n.applySignedTable(resp.LatestTable); err != nil && !errors.Is(err, keytable.ErrEpochRollback) {
		return nil, err
	}
	return resp.LatestTable, nil
}

func (n *MockNode) applySignedTable(skt *rcnpb.SignedKeyTable) (*rcnpb.KeyTable, error) {
	lastSeen := n.LastEpoch()
	kt, err := n.verifier.VerifySignedKeyTable(skt, n.mesh.Now(), lastSeen)
	if err != nil {
		return nil, err
	}
	idx, err := keytable.BuildIndex(kt)
	if err != nil {
		return nil, err
	}

	n.mu.Lock()
	if kt.Epoch > n.lastEpoch {
		n.lastEpoch = kt.Epoch
		n.expiresAt = kt.ExpiresAtUnix
		n.index = idx
		n.latestKT = kt
		close(n.epochNotify)
		n.epochNotify = make(chan struct{})
	}
	n.mu.Unlock()
	return kt, nil
}

// SendPacket enforces fail-closed lease validity and WireGuard AllowedIPs
// ownership, encrypts payload with pairwise AES-256-GCM AEAD, and transmits
// the packet via the mesh's MockTransport using mode.
func (n *MockNode) SendPacket(srcIP, dstIP uint32, payload []byte, mode TransitMode) ([]byte, error) {
	now := n.mesh.Now()

	n.mu.RLock()
	idx := n.index
	expiresAt := n.expiresAt
	selfKey := n.pubKey
	n.mu.RUnlock()

	if idx == nil || now.Unix() > expiresAt {
		return nil, ErrLeaseExpired
	}
	selfRec, ok := idx.ByKey(selfKey)
	if !ok {
		return nil, ErrUnknownSelf
	}
	if !peerOwnsIP(selfRec, srcIP) {
		return nil, ErrSourceNotAllowed
	}
	dstRec, ok := idx.ByIP(dstIP)
	if !ok {
		return nil, ErrUnknownPeer
	}

	var dstKey [keytable.WGKeySize]byte
	copy(dstKey[:], dstRec.WgPublicKey)

	pkt, err := CraftPacket(selfKey, dstKey, srcIP, dstIP, payload, mode)
	if err != nil {
		return nil, err
	}
	return n.mesh.transport.Transmit(pkt)
}

// ReceivePacket enforces fail-closed lease validity, recipient key matching,
// WireGuard cryptokey-routing AllowedIPs checks for both sender and receiver,
// and pairwise AES-256-GCM AEAD verification before accepting pkt.
func (n *MockNode) ReceivePacket(pkt *DataPacket) ([]byte, error) {
	if pkt == nil {
		return nil, ErrAEADOpenFailed
	}
	now := n.mesh.Now()

	n.mu.RLock()
	idx := n.index
	expiresAt := n.expiresAt
	selfKey := n.pubKey
	n.mu.RUnlock()

	if idx == nil || now.Unix() > expiresAt {
		return nil, ErrLeaseExpired
	}
	if pkt.ReceiverPubKey != selfKey {
		return nil, ErrRecipientMismatch
	}
	senderRec, ok := idx.ByKey(pkt.SenderPubKey)
	if !ok {
		return nil, ErrUnknownPeer
	}
	if !peerOwnsIP(senderRec, pkt.SrcIP) {
		return nil, ErrSourceNotAllowed
	}
	selfRec, ok := idx.ByKey(selfKey)
	if !ok {
		return nil, ErrUnknownSelf
	}
	if !peerOwnsIP(selfRec, pkt.DstIP) {
		return nil, ErrDestinationNotAllowed
	}

	aead, err := derivePairwiseAEAD(pkt.SenderPubKey, selfKey)
	if err != nil {
		return nil, err
	}
	if len(pkt.Nonce) != aead.NonceSize() {
		return nil, ErrAEADOpenFailed
	}
	aad := buildPacketAAD(pkt.SenderPubKey, pkt.ReceiverPubKey, pkt.SrcIP, pkt.DstIP)
	plaintext, err := aead.Open(nil, pkt.Nonce, pkt.Ciphertext, aad)
	if err != nil {
		return nil, fmt.Errorf("%w: %v", ErrAEADOpenFailed, err)
	}

	n.mu.Lock()
	n.received = append(n.received, append([]byte(nil), plaintext...))
	n.mu.Unlock()
	return plaintext, nil
}

// CraftPacket constructs an AEAD-encrypted DataPacket between senderKey and
// receiverKey. Tests use this directly to simulate compromised, stale-key, or
// revoked senders bypassing honest sender-side checks.
func CraftPacket(
	senderKey, receiverKey [keytable.WGKeySize]byte,
	srcIP, dstIP uint32,
	payload []byte,
	mode TransitMode,
) (*DataPacket, error) {
	aead, err := derivePairwiseAEAD(senderKey, receiverKey)
	if err != nil {
		return nil, err
	}
	nonce := make([]byte, aead.NonceSize())
	if _, err := rand.Read(nonce); err != nil {
		return nil, fmt.Errorf("generate AEAD nonce: %w", err)
	}
	aad := buildPacketAAD(senderKey, receiverKey, srcIP, dstIP)
	ciphertext := aead.Seal(nil, nonce, payload, aad)
	return &DataPacket{
		SenderPubKey:   senderKey,
		ReceiverPubKey: receiverKey,
		SrcIP:          srcIP,
		DstIP:          dstIP,
		Mode:           mode,
		Nonce:          nonce,
		Ciphertext:     ciphertext,
	}, nil
}

func derivePairwiseAEAD(keyA, keyB [keytable.WGKeySize]byte) (cipher.AEAD, error) {
	first, second := keyA, keyB
	if bytes.Compare(keyA[:], keyB[:]) > 0 {
		first, second = keyB, keyA
	}
	h := sha256.New()
	_, _ = h.Write([]byte(pairwiseKeyDomain)) // hash.Hash.Write never fails.
	_, _ = h.Write(first[:])                  // hash.Hash.Write never fails.
	_, _ = h.Write(second[:])                 // hash.Hash.Write never fails.
	var symKey [sha256.Size]byte
	h.Sum(symKey[:0])

	block, err := aes.NewCipher(symKey[:])
	if err != nil {
		return nil, fmt.Errorf("aes.NewCipher: %w", err)
	}
	aead, err := cipher.NewGCM(block)
	if err != nil {
		return nil, fmt.Errorf("cipher.NewGCM: %w", err)
	}
	return aead, nil
}

func buildPacketAAD(senderKey, receiverKey [keytable.WGKeySize]byte, srcIP, dstIP uint32) []byte {
	aad := make([]byte, 2*keytable.WGKeySize+8)
	copy(aad[0:keytable.WGKeySize], senderKey[:])
	copy(aad[keytable.WGKeySize:2*keytable.WGKeySize], receiverKey[:])
	binary.BigEndian.PutUint32(aad[2*keytable.WGKeySize:2*keytable.WGKeySize+4], srcIP)
	binary.BigEndian.PutUint32(aad[2*keytable.WGKeySize+4:2*keytable.WGKeySize+8], dstIP)
	return aad
}

func peerOwnsIP(peer *rcnpb.PeerRecord, ip uint32) bool {
	if peer == nil || peer.MgmtIp == nil {
		return false
	}
	if peer.MgmtIp.Address == ip {
		return true
	}
	for _, cip := range peer.ClientIps {
		if cip != nil && cip.Address == ip {
			return true
		}
	}
	return false
}

func clonePacket(pkt *DataPacket) *DataPacket {
	if pkt == nil {
		return nil
	}
	return &DataPacket{
		SenderPubKey:   pkt.SenderPubKey,
		ReceiverPubKey: pkt.ReceiverPubKey,
		SrcIP:          pkt.SrcIP,
		DstIP:          pkt.DstIP,
		Mode:           pkt.Mode,
		Nonce:          append([]byte(nil), pkt.Nonce...),
		Ciphertext:     append([]byte(nil), pkt.Ciphertext...),
	}
}
