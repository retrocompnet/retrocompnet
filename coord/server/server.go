// Package server implements the gRPC Coordination and IPAllocation services
// defined in librcn-api/coord.proto and librcn-api/services.proto backed by a
// coord/store.Store.
package server

import (
	"context"
	"errors"
	"fmt"
	"time"

	"google.golang.org/grpc"
	"google.golang.org/grpc/codes"
	"google.golang.org/grpc/status"
	"google.golang.org/protobuf/proto"

	"retrocomp.network/coord/store"
	rcnpb "retrocomp.network/librcn-api"
	"retrocomp.network/pkg/keytable"
)

// DefaultMaxAllocationsPerNode is the default maximum number of client overlay
// IPs a single enrolled Endpoint may hold via IPAllocation.Request.
const DefaultMaxAllocationsPerNode = 16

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

// Server implements rcnpb.CoordinationServer and owns the paired
// IPAllocationServer registered together via Register.
type Server struct {
	rcnpb.UnimplementedCoordinationServer

	store                 store.Store
	auth                  NodeAuthenticator
	maxAllocationsPerNode int
	now                   func() time.Time
	ipAlloc               *IPAllocationServer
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
		store:                 st,
		auth:                  auth,
		maxAllocationsPerNode: DefaultMaxAllocationsPerNode,
		now:                   time.Now,
	}
	for _, opt := range opts {
		if opt != nil {
			opt(s)
		}
	}
	if s.maxAllocationsPerNode <= 0 {
		return nil, fmt.Errorf("server: max allocations per node must be positive, got %d", s.maxAllocationsPerNode)
	}
	if s.now == nil {
		s.now = time.Now
	}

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

// GetKeyTable returns the latest signed KeyTable snapshot from the store.
func (s *Server) GetKeyTable(_ context.Context, _ *rcnpb.SyncRequest) (*rcnpb.SignedKeyTable, error) {
	return s.store.Latest(), nil
}

// WatchKeyTable streams signed KeyTable updates as epochs strictly advance
// beyond req.LastSeenEpoch. It subscribes before reading Latest so no update
// can be missed between initial sync and streaming, and deduplicates epochs so
// peers never receive stale or duplicate tables.
func (s *Server) WatchKeyTable(req *rcnpb.SyncRequest, stream grpc.ServerStreamingServer[rcnpb.SignedKeyTable]) error {
	ch, unsubscribe := s.store.Subscribe()
	defer unsubscribe()

	sentEpoch := req.GetLastSeenEpoch()

	latest := s.store.Latest()
	latestEpoch, err := extractEpoch(latest)
	if err != nil {
		return status.Errorf(codes.Internal, "decode latest key table epoch: %v", err)
	}
	if latestEpoch > sentEpoch {
		if err := stream.Send(latest); err != nil {
			return err
		}
		sentEpoch = latestEpoch
	}

	ctx := stream.Context()
	for {
		select {
		case <-ctx.Done():
			return ctx.Err()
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
			if err := stream.Send(skt); err != nil {
				return err
			}
			sentEpoch = ep
		}
	}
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
	if len(req.NewWgPublicKey) != keytable.WGKeySize {
		return nil, status.Errorf(codes.InvalidArgument, "new_wg_public_key must be %d bytes, got %d", keytable.WGKeySize, len(req.NewWgPublicKey))
	}

	var newKey [keytable.WGKeySize]byte
	copy(newKey[:], req.NewWgPublicKey)

	signed, err := s.store.RotateKey(nodeID, newKey)
	if err != nil {
		return nil, mapStoreError(err)
	}
	return &rcnpb.RotateKeyResponse{LatestTable: signed}, nil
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
	case errors.Is(err, store.ErrNodeNotFound), errors.Is(err, store.ErrAllocationNotFound):
		return status.Error(codes.NotFound, err.Error())
	case errors.Is(err, store.ErrCommitmentMismatch):
		return status.Error(codes.PermissionDenied, err.Error())
	case errors.Is(err, store.ErrNoMLKEMCommitment):
		return status.Error(codes.FailedPrecondition, err.Error())
	case errors.Is(err, store.ErrQuotaExceeded), errors.Is(err, store.ErrSubnetExhausted):
		return status.Error(codes.ResourceExhausted, err.Error())
	case errors.Is(err, store.ErrKeyAlreadyUsed), errors.Is(err, store.ErrNodeExists), errors.Is(err, store.ErrIPInUse),
		errors.Is(err, store.ErrCommitmentInUse), errors.Is(err, store.ErrMLKEMKeyInUse):
		return status.Error(codes.AlreadyExists, err.Error())
	case errors.Is(err, store.ErrInvalidUnderlay), errors.Is(err, store.ErrInvalidIP), errors.Is(err, store.ErrInvalidNodeID),
		errors.Is(err, store.ErrIPNotOwned), errors.Is(err, store.ErrInvalidInput):
		return status.Error(codes.InvalidArgument, err.Error())
	default:
		return status.Errorf(codes.Internal, "internal store error: %v", err)
	}
}
