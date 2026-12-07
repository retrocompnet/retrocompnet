// Package server implements the gRPC Coordination and IPAllocation services
// defined in librcn-api/coord.proto and librcn-api/services.proto backed by a
// coord/store.Store.
package server

import (
	"context"
	"crypto/mlkem"
	"errors"
	"fmt"
	"sync"
	"sync/atomic"
	"time"

	"google.golang.org/grpc"
	"google.golang.org/grpc/codes"
	"google.golang.org/grpc/peer"
	"google.golang.org/grpc/status"
	"google.golang.org/protobuf/proto"

	"retrocomp.network/coord/store"
	rcnpb "retrocomp.network/librcn-api"
	"retrocomp.network/pkg/keytable"
)

const (
	// DefaultMaxAllocationsPerNode is the default maximum number of client overlay
	// IPs a single enrolled Endpoint may hold via IPAllocation.Request.
	DefaultMaxAllocationsPerNode = 16

	// DefaultMaxConcurrentFullSyncs bounds the number of simultaneous full
	// KeyTable snapshot sends to protect coord against thundering-herd OOM.
	DefaultMaxConcurrentFullSyncs = 64

	// DefaultFullSyncWaitTimeout is the default time a caller waits for a full
	// sync semaphore slot before failing with codes.ResourceExhausted.
	DefaultFullSyncWaitTimeout = 5 * time.Second

	// DefaultFullSyncHoldTimeout bounds how long a synchronous full-snapshot
	// stream.Send may stall before abortSlowClient forcibly closes the peer's
	// underlying transport connection, releasing fullSyncSem without concurrent
	// ServerStream access.
	DefaultFullSyncHoldTimeout = 5 * time.Second

	// DefaultRotateKeyMinInterval is the default minimum interval between
	// WireGuard key rotations by the same enrolled node.
	DefaultRotateKeyMinInterval = time.Minute
)

// NodeAuthenticator extracts and verifies the enrolled node ID of a calling
// Endpoint from an incoming RPC context (for example, from mTLS client
// credentials).
type NodeAuthenticator interface {
	AuthenticateNode(ctx context.Context) (uint64, error)
}

// Option configures optional Server settings.
type Option func(*Server)

// WithMaxAllocationsPerNode overrides the per-node client IP quota enforced by
// the IPAllocation service.
func WithMaxAllocationsPerNode(limit int) Option {
	return func(s *Server) {
		s.maxAllocationsPerNode = limit
	}
}

// WithClock overrides the clock used by the IPAllocation service when computing
// allocation age.
func WithClock(now func() time.Time) Option {
	return func(s *Server) {
		s.now = now
	}
}

// WithMaxConcurrentFullSyncs bounds the number of concurrent full KeyTable
// snapshot syncs served simultaneously across GetKeyTable, WatchKeyTable, and
// WatchKeyTableUpdates.
func WithMaxConcurrentFullSyncs(limit int) Option {
	return func(s *Server) {
		s.maxConcurrentFullSyncs = limit
	}
}

// WithFullSyncWaitTimeout sets how long a full snapshot sync waits for an open
// concurrency slot before returning codes.ResourceExhausted for client jitter
// backoff. Zero rejects immediately when all slots are busy.
func WithFullSyncWaitTimeout(timeout time.Duration) Option {
	return func(s *Server) {
		s.fullSyncWaitTimeout = timeout
	}
}

// WithFullSyncHoldTimeout sets how long a synchronous full-snapshot stream.Send
// may stall before abortSlowClient is invoked to close the slow peer's
// connection. Zero disables the slow-client abort timer.
func WithFullSyncHoldTimeout(timeout time.Duration) Option {
	return func(s *Server) {
		s.fullSyncHoldTimeout = timeout
	}
}

// WithAbortSlowClient registers a callback invoked with the client's peer
// address when a synchronous full-snapshot or delta stream.Send stalls longer
// than fullSyncHoldTimeout. Closing the peer's underlying net.Conn unblocks
// stream.Send on the handler goroutine cleanly without concurrent ServerStream
// calls.
func WithAbortSlowClient(fn func(peerAddr string)) Option {
	return func(s *Server) {
		s.abortSlowClient = fn
	}
}

// WithRotateKeyMinInterval sets the per-node minimum interval between
// RotateKey calls. Zero disables per-node RotateKey rate limiting.
func WithRotateKeyMinInterval(interval time.Duration) Option {
	return func(s *Server) {
		s.rotateKeyMinInterval = interval
	}
}

// WithShutdownCh configures an optional channel whose closure signals active
// watch streams (WatchKeyTable and WatchKeyTableUpdates) to terminate cleanly
// during graceful server shutdown.
func WithShutdownCh(ch <-chan struct{}) Option {
	return func(s *Server) {
		s.shutdownCh = ch
	}
}

// Stats holds cumulative atomic sync counters for a Coordination Server.
type Stats struct {
	FullSyncsServed           uint64
	DeltasServed              uint64
	FullSyncBackpressureDrops uint64
}

// Server implements rcnpb.CoordinationServer and owns the paired
// IPAllocationServer registered together via Register.
type Server struct {
	rcnpb.UnimplementedCoordinationServer

	store                  store.Store
	auth                   NodeAuthenticator
	maxAllocationsPerNode  int
	maxConcurrentFullSyncs int
	fullSyncWaitTimeout    time.Duration
	fullSyncHoldTimeout    time.Duration
	abortSlowClient        func(peerAddr string)
	rotateKeyMinInterval   time.Duration
	fullSyncSem            chan struct{}
	shutdownCh             <-chan struct{}
	now                    func() time.Time
	ipAlloc                *IPAllocationServer

	rotateMu         sync.Mutex
	lastRotateByNode map[uint64]time.Time

	fullSyncsServed           atomic.Uint64
	deltasServed              atomic.Uint64
	fullSyncBackpressureDrops atomic.Uint64
}

// New constructs a Coordination gRPC Server (and its paired IPAllocation
// service) backed by st and authenticating mutating Endpoint RPCs via auth.
func New(st store.Store, auth NodeAuthenticator, opts ...Option) (*Server, error) {
	if st == nil {
		return nil, errors.New("server: store is required")
	}
	if auth == nil {
		return nil, errors.New("server: node authenticator is required")
	}
	s := &Server{
		store:                  st,
		auth:                   auth,
		maxAllocationsPerNode:  DefaultMaxAllocationsPerNode,
		maxConcurrentFullSyncs: DefaultMaxConcurrentFullSyncs,
		fullSyncWaitTimeout:    DefaultFullSyncWaitTimeout,
		fullSyncHoldTimeout:    DefaultFullSyncHoldTimeout,
		rotateKeyMinInterval:   DefaultRotateKeyMinInterval,
		now:                    time.Now,
		lastRotateByNode:       make(map[uint64]time.Time),
	}
	for _, opt := range opts {
		if opt != nil {
			opt(s)
		}
	}
	if s.maxAllocationsPerNode <= 0 {
		return nil, fmt.Errorf("server: max allocations per node must be positive, got %d", s.maxAllocationsPerNode)
	}
	if s.maxConcurrentFullSyncs <= 0 {
		return nil, fmt.Errorf("server: max concurrent full syncs must be positive, got %d", s.maxConcurrentFullSyncs)
	}
	if s.fullSyncWaitTimeout < 0 {
		return nil, fmt.Errorf("server: full sync wait timeout must be non-negative, got %v", s.fullSyncWaitTimeout)
	}
	if s.fullSyncHoldTimeout < 0 {
		return nil, fmt.Errorf("server: full sync hold timeout must be non-negative, got %v", s.fullSyncHoldTimeout)
	}
	if s.rotateKeyMinInterval < 0 {
		return nil, fmt.Errorf("server: rotate key min interval must be non-negative, got %v", s.rotateKeyMinInterval)
	}
	if s.now == nil {
		s.now = time.Now
	}
	s.fullSyncSem = make(chan struct{}, s.maxConcurrentFullSyncs)

	ipAlloc, err := NewIPAllocationServer(st, auth, s.maxAllocationsPerNode, s.now)
	if err != nil {
		return nil, err
	}
	s.ipAlloc = ipAlloc
	return s, nil
}

// Register registers both the Coordination and IPAllocation gRPC services on
// grpcServer.
func (s *Server) Register(grpcServer *grpc.Server) {
	rcnpb.RegisterCoordinationServer(grpcServer, s)
	rcnpb.RegisterIPAllocationServer(grpcServer, s.ipAlloc)
}

// IPAllocation returns the paired IPAllocationServer instance.
func (s *Server) IPAllocation() *IPAllocationServer {
	return s.ipAlloc
}

// Stats returns a snapshot of the Server's cumulative sync counters.
func (s *Server) Stats() Stats {
	return Stats{
		FullSyncsServed:           s.fullSyncsServed.Load(),
		DeltasServed:              s.deltasServed.Load(),
		FullSyncBackpressureDrops: s.fullSyncBackpressureDrops.Load(),
	}
}

func (s *Server) makeFullSyncRelease() func() {
	var once sync.Once
	return func() {
		once.Do(func() {
			<-s.fullSyncSem
		})
	}
}

func (s *Server) acquireFullSyncSlot(ctx context.Context) (func(), error) {
	if err := ctx.Err(); err != nil {
		return nil, status.FromContextError(err).Err()
	}
	select {
	case <-s.shutdownCh:
		return nil, status.Error(codes.Unavailable, "server shutting down")
	default:
	}
	select {
	case s.fullSyncSem <- struct{}{}:
		return s.makeFullSyncRelease(), nil
	default:
	}
	if s.fullSyncWaitTimeout == 0 {
		s.fullSyncBackpressureDrops.Add(1)
		return nil, status.Error(codes.ResourceExhausted, "concurrent full sync limit reached")
	}

	timer := time.NewTimer(s.fullSyncWaitTimeout)
	defer timer.Stop()

	select {
	case s.fullSyncSem <- struct{}{}:
		return s.makeFullSyncRelease(), nil
	case <-s.shutdownCh:
		return nil, status.Error(codes.Unavailable, "server shutting down")
	case <-ctx.Done():
		return nil, status.FromContextError(ctx.Err()).Err()
	case <-timer.C:
		s.fullSyncBackpressureDrops.Add(1)
		return nil, status.Error(codes.ResourceExhausted, "timed out waiting for full sync slot")
	}
}

type trySubscriber interface {
	TrySubscribe() (<-chan *rcnpb.SignedKeyTable, func(), error)
}

type epochReader interface {
	LatestEpoch() uint64
}

func (s *Server) latestEpoch() (uint64, bool) {
	if er, ok := s.store.(epochReader); ok {
		return er.LatestEpoch(), true
	}
	return 0, false
}

func (s *Server) subscribeStore() (<-chan *rcnpb.SignedKeyTable, func(), error) {
	if ts, ok := s.store.(trySubscriber); ok {
		ch, unsub, err := ts.TrySubscribe()
		if err != nil {
			return nil, nil, mapStoreError(err)
		}
		return ch, unsub, nil
	}
	ch, unsub := s.store.Subscribe()
	return ch, unsub, nil
}

// GetKeyTable returns the latest signed KeyTable snapshot from the store,
// bounded by the server's concurrent full-sync semaphore.
func (s *Server) GetKeyTable(ctx context.Context, _ *rcnpb.SyncRequest) (*rcnpb.SignedKeyTable, error) {
	release, err := s.acquireFullSyncSlot(ctx)
	if err != nil {
		return nil, err
	}
	defer release()

	latest := s.store.Latest()
	s.fullSyncsServed.Add(1)
	return latest, nil
}

// GetPeerMLKEMKey returns an active peer's registered 1,568-byte ML-KEM-1024
// encapsulation key and 32-byte SHA-256 commitment for on-demand lookup in
// compact broadcast mode.
func (s *Server) GetPeerMLKEMKey(_ context.Context, req *rcnpb.GetPeerMLKEMKeyRequest) (*rcnpb.GetPeerMLKEMKeyResponse, error) {
	if req == nil {
		return nil, status.Error(codes.InvalidArgument, "request is required")
	}
	nodeID, pubKey, commit, err := s.store.GetPeerMLKEMKey(req.NodeId, req.WgPublicKey)
	if err != nil {
		return nil, mapStoreError(err)
	}
	return &rcnpb.GetPeerMLKEMKeyResponse{
		NodeId:            nodeID,
		MlkemPublicKey:    pubKey,
		MlkemPubkeySha256: commit,
	}, nil
}

// WatchKeyTable streams signed KeyTable updates as epochs strictly advance
// beyond req.LastSeenEpoch. It subscribes before reading Latest so no update
// can be missed between initial sync and streaming, deduplicates epochs so
// peers never receive stale or duplicate tables, and bounds initial full
// snapshots with the server's concurrent full-sync semaphore.
func (s *Server) WatchKeyTable(req *rcnpb.SyncRequest, stream grpc.ServerStreamingServer[rcnpb.SignedKeyTable]) error {
	ch, unsubscribe, err := s.subscribeStore()
	if err != nil {
		return err
	}
	defer unsubscribe()

	ctx := stream.Context()
	sentEpoch := req.GetLastSeenEpoch()

	select {
	case <-s.shutdownCh:
		return nil
	default:
	}

	needInitial := true
	if latestEpoch, ok := s.latestEpoch(); ok {
		needInitial = latestEpoch > sentEpoch
	}
	if needInitial {
		sentEpoch, err = s.sendFullSnapshotOnWatch(ctx, stream, sentEpoch)
		if err != nil {
			return err
		}
	}

	for {
		select {
		case <-ctx.Done():
			return ctx.Err()
		case <-s.shutdownCh:
			return nil
		case skt, ok := <-ch:
			if !ok {
				return nil
			}
			ep, err := extractEpoch(skt)
			if err != nil {
				return status.Errorf(codes.Internal, "decode key table epoch: %v", err)
			}
			if ep <= sentEpoch {
				continue
			}
			sentEpoch, err = s.sendFullSnapshotFrameOnWatch(ctx, stream, skt, ep, sentEpoch)
			if err != nil {
				return err
			}
		}
	}
}

func (s *Server) armFullSyncSendAbort(ctx context.Context) func() {
	if s.fullSyncHoldTimeout <= 0 || s.abortSlowClient == nil {
		return func() {}
	}
	p, ok := peer.FromContext(ctx)
	if !ok || p == nil || p.Addr == nil {
		return func() {}
	}
	addr := p.Addr.String()
	if addr == "" {
		return func() {}
	}
	abortFn := s.abortSlowClient
	var (
		mu       sync.Mutex
		disarmed bool
	)
	timer := time.AfterFunc(s.fullSyncHoldTimeout, func() {
		mu.Lock()
		defer mu.Unlock()
		if disarmed {
			return
		}
		abortFn(addr)
	})
	return func() {
		mu.Lock()
		disarmed = true
		mu.Unlock()
		timer.Stop()
	}
}

func (s *Server) sendFullSnapshotFrameOnWatch(
	ctx context.Context,
	stream grpc.ServerStreamingServer[rcnpb.SignedKeyTable],
	skt *rcnpb.SignedKeyTable,
	ep, sentEpoch uint64,
) (uint64, error) {
	release, err := s.acquireFullSyncSlot(ctx)
	if err != nil {
		return sentEpoch, err
	}
	defer release()

	disarm := s.armFullSyncSendAbort(ctx)
	defer disarm()
	if err := stream.Send(skt); err != nil {
		return sentEpoch, err
	}
	s.fullSyncsServed.Add(1)
	return ep, nil
}

func (s *Server) sendFullSnapshotOnWatch(ctx context.Context, stream grpc.ServerStreamingServer[rcnpb.SignedKeyTable], sentEpoch uint64) (uint64, error) {
	release, err := s.acquireFullSyncSlot(ctx)
	if err != nil {
		return sentEpoch, err
	}
	defer release()

	snap := s.store.Latest()
	snapEpoch, err := extractEpoch(snap)
	if err != nil {
		return sentEpoch, status.Errorf(codes.Internal, "decode latest key table epoch: %v", err)
	}
	if snapEpoch <= sentEpoch {
		return sentEpoch, nil
	}
	disarm := s.armFullSyncSendAbort(ctx)
	defer disarm()
	if err := stream.Send(snap); err != nil {
		return sentEpoch, err
	}
	s.fullSyncsServed.Add(1)
	return snapEpoch, nil
}

// WatchKeyTableUpdates streams incremental SignedKeyTableDelta frames whenever
// a contiguous delta chain exists from the client's epoch to the latest epoch,
// and falls back to a semaphore-bounded full SignedKeyTable snapshot on initial
// sync (last_seen_epoch == 0) or when the client has lagged past the delta ring
// buffer.
func (s *Server) WatchKeyTableUpdates(req *rcnpb.SyncRequest, stream grpc.ServerStreamingServer[rcnpb.KeyTableUpdate]) error {
	ch, unsubscribe, err := s.subscribeStore()
	if err != nil {
		return err
	}
	defer unsubscribe()

	ctx := stream.Context()
	clientEpoch := req.GetLastSeenEpoch()

	select {
	case <-s.shutdownCh:
		return nil
	default:
	}

	clientEpoch, err = s.deliverInitialKeyTableUpdate(ctx, stream, clientEpoch)
	if err != nil {
		return err
	}

	for {
		select {
		case <-ctx.Done():
			return ctx.Err()
		case <-s.shutdownCh:
			return nil
		case skt, ok := <-ch:
			if !ok {
				return nil
			}
			targetEpoch, err := extractEpoch(skt)
			if err != nil {
				return status.Errorf(codes.Internal, "decode key table epoch: %v", err)
			}
			clientEpoch, err = s.deliverKeyTableUpdateToEpoch(ctx, stream, clientEpoch, targetEpoch)
			if err != nil {
				return err
			}
		}
	}
}

func (s *Server) deliverInitialKeyTableUpdate(
	ctx context.Context,
	stream grpc.ServerStreamingServer[rcnpb.KeyTableUpdate],
	clientEpoch uint64,
) (uint64, error) {
	if latestEpoch, ok := s.latestEpoch(); ok {
		return s.deliverKeyTableUpdateToEpoch(ctx, stream, clientEpoch, latestEpoch)
	}

	release, err := s.acquireFullSyncSlot(ctx)
	if err != nil {
		return clientEpoch, err
	}
	defer release()

	snap := s.store.Latest()
	snapEpoch, err := extractEpoch(snap)
	if err != nil {
		return clientEpoch, status.Errorf(codes.Internal, "decode latest key table epoch: %v", err)
	}
	if snapEpoch <= clientEpoch {
		return clientEpoch, nil
	}
	if clientEpoch > 0 {
		if chain, ok := s.collectDeltaChain(clientEpoch, snapEpoch); ok {
			release()
			return s.sendDeltaChain(ctx, stream, clientEpoch, chain)
		}
	}
	disarm := s.armFullSyncSendAbort(ctx)
	defer disarm()
	if err := stream.Send(&rcnpb.KeyTableUpdate{
		Update: &rcnpb.KeyTableUpdate_FullTable{FullTable: snap},
	}); err != nil {
		return clientEpoch, err
	}
	s.fullSyncsServed.Add(1)
	return snapEpoch, nil
}

func (s *Server) deliverKeyTableUpdateToEpoch(
	ctx context.Context,
	stream grpc.ServerStreamingServer[rcnpb.KeyTableUpdate],
	clientEpoch uint64,
	targetEpoch uint64,
) (uint64, error) {
	if targetEpoch <= clientEpoch {
		return clientEpoch, nil
	}

	if clientEpoch > 0 {
		if chain, ok := s.collectDeltaChain(clientEpoch, targetEpoch); ok {
			return s.sendDeltaChain(ctx, stream, clientEpoch, chain)
		}
	}

	release, err := s.acquireFullSyncSlot(ctx)
	if err != nil {
		return clientEpoch, err
	}
	defer release()

	snap := s.store.Latest()
	snapEpoch, err := extractEpoch(snap)
	if err != nil {
		return clientEpoch, status.Errorf(codes.Internal, "decode latest key table epoch: %v", err)
	}
	if snapEpoch <= clientEpoch {
		return clientEpoch, nil
	}
	disarm := s.armFullSyncSendAbort(ctx)
	defer disarm()
	if err := stream.Send(&rcnpb.KeyTableUpdate{
		Update: &rcnpb.KeyTableUpdate_FullTable{FullTable: snap},
	}); err != nil {
		return clientEpoch, err
	}
	s.fullSyncsServed.Add(1)
	return snapEpoch, nil
}

func (s *Server) sendDeltaChain(
	ctx context.Context,
	stream grpc.ServerStreamingServer[rcnpb.KeyTableUpdate],
	clientEpoch uint64,
	chain []deltaStep,
) (uint64, error) {
	if len(chain) == 0 {
		return clientEpoch, nil
	}
	disarm := s.armFullSyncSendAbort(ctx)
	defer disarm()
	for _, step := range chain {
		if err := stream.Send(&rcnpb.KeyTableUpdate{
			Update: &rcnpb.KeyTableUpdate_Delta{Delta: step.delta},
		}); err != nil {
			return clientEpoch, err
		}
		s.deltasServed.Add(1)
		clientEpoch = step.newEpoch
	}
	return clientEpoch, nil
}

type deltaStep struct {
	delta    *rcnpb.SignedKeyTableDelta
	newEpoch uint64
}

func (s *Server) collectDeltaChain(fromEpoch, toEpoch uint64) ([]deltaStep, bool) {
	if fromEpoch == 0 || toEpoch <= fromEpoch {
		return nil, false
	}
	var chain []deltaStep
	e := fromEpoch
	for len(chain) < store.DefaultDeltaHistorySize && e < toEpoch {
		d, ok := s.store.DeltaSince(e)
		if !ok {
			return nil, false
		}
		baseEp, newEp, err := extractDeltaEpochs(d)
		if err != nil || baseEp != e || newEp <= e || newEp > toEpoch {
			return nil, false
		}
		chain = append(chain, deltaStep{delta: d, newEpoch: newEp})
		e = newEp
	}
	if e != toEpoch {
		return nil, false
	}
	return chain, true
}

func extractDeltaEpochs(sd *rcnpb.SignedKeyTableDelta) (baseEpoch, newEpoch uint64, err error) {
	if sd == nil {
		return 0, 0, errors.New("signed key table delta is nil")
	}
	kd := &rcnpb.KeyTableDelta{}
	if err := proto.Unmarshal(sd.CanonicalPayload, kd); err != nil {
		return 0, 0, fmt.Errorf("unmarshal canonical delta payload: %w", err)
	}
	return kd.BaseEpoch, kd.NewEpoch, nil
}

// UpdateUnderlay updates the authenticated calling node's advertised underlay
// UDP endpoints.
func (s *Server) UpdateUnderlay(ctx context.Context, req *rcnpb.UpdateUnderlayRequest) (*rcnpb.UpdateUnderlayResponse, error) {
	nodeID, err := s.auth.AuthenticateNode(ctx)
	if err != nil {
		return nil, status.Errorf(codes.Unauthenticated, "authenticate node: %v", err)
	}
	if req == nil {
		return nil, status.Error(codes.InvalidArgument, "request is required")
	}
	if len(req.UnderlayEndpoints) > keytable.MaxUnderlayEndpointsPerPeer {
		return nil, status.Errorf(
			codes.InvalidArgument,
			"too many underlay endpoints: %d exceeds maximum %d",
			len(req.UnderlayEndpoints),
			keytable.MaxUnderlayEndpointsPerPeer,
		)
	}
	for i, ep := range req.UnderlayEndpoints {
		if ep == nil {
			return nil, status.Errorf(codes.InvalidArgument, "underlay endpoint %d is nil", i)
		}
		if err := keytable.ValidateUnderlayHost(ep.Host); err != nil {
			return nil, status.Errorf(codes.InvalidArgument, "underlay endpoint %d: %v", i, err)
		}
		if ep.Port == 0 || ep.Port > 65535 {
			return nil, status.Errorf(codes.InvalidArgument, "underlay endpoint %d port %d out of range [1, 65535]", i, ep.Port)
		}
	}
	if _, err := s.store.UpdateUnderlay(nodeID, req.UnderlayEndpoints); err != nil {
		return nil, mapStoreError(err)
	}
	return &rcnpb.UpdateUnderlayResponse{}, nil
}

// RotateKey atomically rotates the authenticated calling node's WireGuard
// static public key and returns the newly signed KeyTable.
func (s *Server) RotateKey(ctx context.Context, req *rcnpb.RotateKeyRequest) (*rcnpb.RotateKeyResponse, error) {
	nodeID, err := s.auth.AuthenticateNode(ctx)
	if err != nil {
		return nil, status.Errorf(codes.Unauthenticated, "authenticate node: %v", err)
	}
	if req == nil {
		return nil, status.Error(codes.InvalidArgument, "request is required")
	}
	if err := keytable.ValidateWGPublicKey(req.NewWgPublicKey); err != nil {
		return nil, status.Errorf(codes.InvalidArgument, "invalid new_wg_public_key: %v", err)
	}

	rollbackRateLimit, err := s.reserveRotateKeySlot(nodeID)
	if err != nil {
		return nil, err
	}

	var newKey [keytable.WGKeySize]byte
	copy(newKey[:], req.NewWgPublicKey)

	signed, err := s.store.RotateKey(nodeID, newKey)
	if err != nil {
		if isTransientRotateError(err) {
			rollbackRateLimit()
		}
		return nil, mapStoreError(err)
	}
	return &rcnpb.RotateKeyResponse{LatestTable: signed}, nil
}

func isTransientRotateError(err error) bool {
	if err == nil {
		return false
	}
	if errors.Is(err, context.Canceled) || errors.Is(err, context.DeadlineExceeded) {
		return true
	}
	var notLeader interface{ IsNotLeader() bool }
	if errors.As(err, &notLeader) && notLeader.IsNotLeader() {
		return true
	}
	return hasUncommittedRaftCause(err)
}

func hasUncommittedRaftCause(err error) bool {
	if err == nil {
		return false
	}
	switch err.Error() {
	case "raft: node is not leader", "raft: node stopped":
		return true
	}
	if u, ok := err.(interface{ Unwrap() error }); ok {
		return hasUncommittedRaftCause(u.Unwrap())
	}
	if u, ok := err.(interface{ Unwrap() []error }); ok {
		for _, sub := range u.Unwrap() {
			if hasUncommittedRaftCause(sub) {
				return true
			}
		}
	}
	return false
}

func (s *Server) reserveRotateKeySlot(nodeID uint64) (func(), error) {
	if s.rotateKeyMinInterval <= 0 {
		return func() {}, nil
	}
	now := s.now()
	s.rotateMu.Lock()
	defer s.rotateMu.Unlock()

	if prev, ok := s.lastRotateByNode[nodeID]; ok {
		if elapsed := now.Sub(prev); elapsed < s.rotateKeyMinInterval {
			return nil, status.Errorf(
				codes.ResourceExhausted,
				"node %d rotated key too recently; retry after %s",
				nodeID,
				(s.rotateKeyMinInterval - elapsed).Round(time.Second),
			)
		}
	}
	prev, hadPrev := s.lastRotateByNode[nodeID]
	s.lastRotateByNode[nodeID] = now
	if len(s.lastRotateByNode) > 4096 {
		for id, ts := range s.lastRotateByNode {
			if id != nodeID && now.Sub(ts) >= s.rotateKeyMinInterval {
				delete(s.lastRotateByNode, id)
			}
		}
	}
	return func() {
		s.rotateMu.Lock()
		defer s.rotateMu.Unlock()
		if cur, ok := s.lastRotateByNode[nodeID]; ok && cur.Equal(now) {
			if hadPrev {
				s.lastRotateByNode[nodeID] = prev
			} else {
				delete(s.lastRotateByNode, nodeID)
			}
		}
	}, nil
}

// RegisterMLKEMKey registers the authenticated calling node's 1,568-byte
// ML-KEM-1024 encapsulation key against its in-person enrolled SHA-256
// commitment and returns the newly signed KeyTable.
func (s *Server) RegisterMLKEMKey(ctx context.Context, req *rcnpb.RegisterMLKEMKeyRequest) (*rcnpb.RegisterMLKEMKeyResponse, error) {
	nodeID, err := s.auth.AuthenticateNode(ctx)
	if err != nil {
		return nil, status.Errorf(codes.Unauthenticated, "authenticate node: %v", err)
	}
	if req == nil {
		return nil, status.Error(codes.InvalidArgument, "request is required")
	}
	if len(req.MlkemPublicKey) != keytable.MLKEMPublicKeySize {
		return nil, status.Errorf(
			codes.InvalidArgument,
			"mlkem_public_key must be %d bytes, got %d",
			keytable.MLKEMPublicKeySize,
			len(req.MlkemPublicKey),
		)
	}
	if _, err := mlkem.NewEncapsulationKey1024(req.MlkemPublicKey); err != nil {
		return nil, status.Errorf(codes.InvalidArgument, "invalid mlkem_public_key: %v", err)
	}

	signed, err := s.store.RegisterMLKEMKey(nodeID, req.MlkemPublicKey)
	if err != nil {
		return nil, mapStoreError(err)
	}
	return &rcnpb.RegisterMLKEMKeyResponse{LatestTable: signed}, nil
}

func extractEpoch(skt *rcnpb.SignedKeyTable) (uint64, error) {
	if skt == nil {
		return 0, errors.New("signed key table is nil")
	}
	kt := &rcnpb.KeyTable{}
	if err := proto.Unmarshal(skt.CanonicalPayload, kt); err != nil {
		return 0, fmt.Errorf("unmarshal canonical payload: %w", err)
	}
	return kt.Epoch, nil
}

func mapStoreError(err error) error {
	switch {
	case errors.Is(err, store.ErrNodeNotFound), errors.Is(err, store.ErrAllocationNotFound), errors.Is(err, store.ErrMLKEMKeyNotRegistered):
		return status.Error(codes.NotFound, err.Error())
	case errors.Is(err, store.ErrCommitmentMismatch):
		return status.Error(codes.PermissionDenied, err.Error())
	case errors.Is(err, store.ErrNoMLKEMCommitment):
		return status.Error(codes.FailedPrecondition, err.Error())
	case errors.Is(err, store.ErrQuotaExceeded), errors.Is(err, store.ErrSubnetExhausted), errors.Is(err, store.ErrTooManySubscribers):
		return status.Error(codes.ResourceExhausted, err.Error())
	case errors.Is(err, store.ErrKeyAlreadyUsed), errors.Is(err, store.ErrNodeExists), errors.Is(err, store.ErrIPInUse),
		errors.Is(err, store.ErrCommitmentInUse), errors.Is(err, store.ErrMLKEMKeyInUse):
		return status.Error(codes.AlreadyExists, err.Error())
	case errors.Is(err, store.ErrInvalidUnderlay), errors.Is(err, store.ErrInvalidIP), errors.Is(err, store.ErrInvalidNodeID),
		errors.Is(err, store.ErrIPNotOwned), errors.Is(err, store.ErrInvalidInput), errors.Is(err, keytable.ErrInvalidWGKey):
		return status.Error(codes.InvalidArgument, err.Error())
	default:
		return status.Errorf(codes.Internal, "internal store error: %v", err)
	}
}
