package server

import (
	"context"
	"errors"
	"fmt"
	"time"

	"google.golang.org/grpc"
	"google.golang.org/grpc/codes"
	"google.golang.org/grpc/status"

	"retrocomp.network/coord/store"
	rcnpb "retrocomp.network/librcn-api"
	"retrocomp.network/pkg/keytable"
)

// IPAllocationServer implements rcnpb.IPAllocationServer backed by a
// coord/store.Store.
type IPAllocationServer struct {
	rcnpb.UnimplementedIPAllocationServer

	store                 store.Store
	auth                  NodeAuthenticator
	maxAllocationsPerNode int
	now                   func() time.Time
}

// NewIPAllocationServer creates an IPAllocationServer using st, authenticating
// callers via auth, and enforcing maxPerNode (defaulting to
// DefaultMaxAllocationsPerNode when 0).
func NewIPAllocationServer(st store.Store, auth NodeAuthenticator, maxPerNode int, now func() time.Time) (*IPAllocationServer, error) {
	if st == nil {
		return nil, errors.New("server: store is required")
	}
	if auth == nil {
		return nil, errors.New("server: node authenticator is required")
	}
	if maxPerNode == 0 {
		maxPerNode = DefaultMaxAllocationsPerNode
	}
	if maxPerNode < 0 {
		return nil, fmt.Errorf("server: max allocations per node must be positive, got %d", maxPerNode)
	}
	if now == nil {
		now = time.Now
	}
	return &IPAllocationServer{
		store:                 st,
		auth:                  auth,
		maxAllocationsPerNode: maxPerNode,
		now:                   now,
	}, nil
}

// Request allocates the lowest available client overlay IP for the
// authenticated Endpoint, subject to MaxAllocationsPerNode.
func (s *IPAllocationServer) Request(ctx context.Context, _ *rcnpb.Nothing) (*rcnpb.AllocationResponse, error) {
	nodeID, err := s.auth.AuthenticateNode(ctx)
	if err != nil {
		return nil, status.Errorf(codes.Unauthenticated, "authenticate node: %v", err)
	}

	info, _, err := s.store.AllocateNextClientIP(nodeID, s.maxAllocationsPerNode)
	if err != nil {
		return nil, mapStoreError(err)
	}
	return allocationResponse(info, s.now().UTC()), nil
}

// Release releases a client overlay IP owned by the authenticated Endpoint.
// Attempting to release an IP owned by a different node is rejected with
// codes.PermissionDenied.
func (s *IPAllocationServer) Release(ctx context.Context, req *rcnpb.ReleaseRequest) (*rcnpb.Nothing, error) {
	nodeID, err := s.auth.AuthenticateNode(ctx)
	if err != nil {
		return nil, status.Errorf(codes.Unauthenticated, "authenticate node: %v", err)
	}
	if req == nil || req.Address == nil {
		return nil, status.Error(codes.InvalidArgument, "address is required")
	}
	addr := req.Address.Address
	if !keytable.IsClientIP(addr) {
		return nil, status.Errorf(codes.InvalidArgument, "address %s is not in client subnet", keytable.FormatIPv4(addr))
	}

	allocs, err := s.store.ListAllocations(nodeID)
	if err != nil {
		return nil, mapStoreError(err)
	}
	ownedByCaller := false
	for _, a := range allocs {
		if a.Address == addr {
			ownedByCaller = true
			break
		}
	}
	if !ownedByCaller {
		peers, peerErr := s.store.ListPeers()
		if peerErr != nil {
			return nil, mapStoreError(peerErr)
		}
		for _, p := range peers {
			if p.NodeId == nodeID {
				continue
			}
			for _, cip := range p.ClientIps {
				if cip.Address == addr {
					return nil, status.Errorf(codes.PermissionDenied, "client IP %s is owned by another node", keytable.FormatIPv4(addr))
				}
			}
		}
		return nil, status.Errorf(codes.NotFound, "client IP %s is not allocated", keytable.FormatIPv4(addr))
	}

	if _, err := s.store.ReleaseClientIP(nodeID, addr); err != nil {
		if errors.Is(err, store.ErrIPNotOwned) {
			return nil, status.Errorf(codes.NotFound, "client IP %s is not owned by node %d", keytable.FormatIPv4(addr), nodeID)
		}
		return nil, mapStoreError(err)
	}
	return &rcnpb.Nothing{}, nil
}

// GetAll streams all client overlay IPs currently allocated to the
// authenticated Endpoint along with their age and current TTL bucket duration.
func (s *IPAllocationServer) GetAll(_ *rcnpb.Nothing, stream grpc.ServerStreamingServer[rcnpb.AllocationResponse]) error {
	nodeID, err := s.auth.AuthenticateNode(stream.Context())
	if err != nil {
		return status.Errorf(codes.Unauthenticated, "authenticate node: %v", err)
	}

	allocs, err := s.store.ListAllocations(nodeID)
	if err != nil {
		return mapStoreError(err)
	}

	now := s.now().UTC()
	for _, info := range allocs {
		if err := stream.Send(allocationResponse(info, now)); err != nil {
			return err
		}
	}
	return nil
}

func allocationResponse(info store.AllocationInfo, now time.Time) *rcnpb.AllocationResponse {
	var daysSince uint32
	if now.After(info.AllocatedAt) {
		daysSince = uint32(now.Sub(info.AllocatedAt) / (24 * time.Hour))
	}
	bucketIdx := info.BucketIdx
	if bucketIdx < 0 {
		bucketIdx = 0
	}
	if bucketIdx > keytable.MaxTTLBucketIdx {
		bucketIdx = keytable.MaxTTLBucketIdx
	}
	return &rcnpb.AllocationResponse{
		Allocation:         &rcnpb.Ipv4Address{Address: info.Address},
		DaysSinceAllocated: daysSince,
		TimeToLiveDays:     keytable.TTLBuckets[bucketIdx],
	}
}
