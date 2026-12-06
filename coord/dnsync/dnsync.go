// Package dnsync keeps a central DNS ZoneStore's per-user delegations
// synchronized live with the coordination Store's active KeyTable.
package dnsync

import (
	"cmp"
	"context"
	"errors"
	"fmt"
	"slices"
	"sync"
	"sync/atomic"

	"retrocomp.network/coord/store"
	rcnpb "retrocomp.network/librcn-api"
	rcndns "retrocomp.network/pkg/dns"
	"retrocomp.network/pkg/keytable"
)

const (
	// DefaultUserZoneSuffix is the DNS zone suffix under which per-user
	// endpoint zones are delegated (e.g., bob.user.i.retrocomp.network.).
	DefaultUserZoneSuffix = "user.i.retrocomp.network."

	// DefaultEndpointDNSPort is the default UDP port on each Endpoint's
	// management overlay IP serving its delegated user DNS zone.
	DefaultEndpointDNSPort uint16 = 53
)

// ErrInvalidConfig is returned by New when required configuration fields are
// missing or invalid.
var ErrInvalidConfig = errors.New("dnsync: invalid configuration")

// Config configures a live DNS delegation Syncer.
type Config struct {
	// Store is the authoritative coordination Store to watch (required).
	Store store.Store

	// Zone is the central DNS ZoneStore whose delegations are updated
	// atomically on every KeyTable change (required).
	Zone *rcndns.ZoneStore

	// UserZoneSuffix is the parent DNS zone under which per-user zones are
	// delegated. Empty defaults to DefaultUserZoneSuffix.
	UserZoneSuffix string

	// EndpointDNSPort is the UDP port used by the default AddrResolver when
	// building NameserverAddr from each peer's management IP. Zero defaults to
	// DefaultEndpointDNSPort (53).
	EndpointDNSPort uint16

	// AddrResolver optionally overrides how a PeerRecord maps to the UDP
	// host:port forwarded to by central DNS. When nil, the default uses
	// "<mgmt_ip>:<EndpointDNSPort>".
	AddrResolver func(peer *rcnpb.PeerRecord) string
}

// Syncer watches a coordination Store and atomically replaces per-user
// delegations in a central DNS ZoneStore so enrolled, renamed, and revoked
// peers take effect live without stale delegations.
type Syncer struct {
	store           store.Store
	zone            *rcndns.ZoneStore
	userZoneSuffix  string
	endpointDNSPort uint16
	addrResolver    func(peer *rcnpb.PeerRecord) string

	// SyncCount records the total number of completed SyncOnce updates.
	SyncCount atomic.Uint64

	// DelegatedUsers records the number of active user delegations installed by
	// the most recent SyncOnce update.
	DelegatedUsers atomic.Uint64

	notifyMu sync.Mutex
	notifyCh chan struct{}
}

// New validates cfg and returns an initialized Syncer.
func New(cfg Config) (*Syncer, error) {
	if cfg.Store == nil {
		return nil, fmt.Errorf("%w: store is required", ErrInvalidConfig)
	}
	if cfg.Zone == nil {
		return nil, fmt.Errorf("%w: zone is required", ErrInvalidConfig)
	}

	suffix := cfg.UserZoneSuffix
	if suffix == "" {
		suffix = DefaultUserZoneSuffix
	}
	normSuffix := rcndns.NormalizeName(suffix)
	if normSuffix == "" || normSuffix == "." {
		return nil, fmt.Errorf("%w: invalid user zone suffix %q", ErrInvalidConfig, cfg.UserZoneSuffix)
	}

	port := cfg.EndpointDNSPort
	if port == 0 {
		port = DefaultEndpointDNSPort
	}

	resolver := cfg.AddrResolver
	if resolver == nil {
		resolver = func(peer *rcnpb.PeerRecord) string {
			if peer == nil || peer.MgmtIp == nil {
				return ""
			}
			return fmt.Sprintf("%s:%d", keytable.FormatIPv4(peer.MgmtIp.Address), port)
		}
	}

	return &Syncer{
		store:           cfg.Store,
		zone:            cfg.Zone,
		userZoneSuffix:  normSuffix,
		endpointDNSPort: port,
		addrResolver:    resolver,
		notifyCh:        make(chan struct{}),
	}, nil
}

// SyncOnce reads all currently active peers from the Store, builds a
// deterministic delegation set for every peer with a non-empty username, and
// atomically replaces the ZoneStore's delegations.
func (s *Syncer) SyncOnce() (int, error) {
	peers, err := s.store.ListPeers()
	if err != nil {
		return 0, fmt.Errorf("dnsync: list peers: %w", err)
	}

	delegations := make([]rcndns.Delegation, 0, len(peers))
	for _, peer := range peers {
		if peer == nil || peer.Username == "" || peer.MgmtIp == nil {
			continue
		}
		zone := peer.Username + "." + s.userZoneSuffix
		delegations = append(delegations, rcndns.Delegation{
			Zone:           zone,
			NameserverHost: "ns." + zone,
			GlueIP:         peer.MgmtIp.Address,
			NameserverAddr: s.addrResolver(peer),
		})
	}
	slices.SortFunc(delegations, func(a, b rcndns.Delegation) int {
		return cmp.Compare(a.Zone, b.Zone)
	})

	s.zone.ReplaceDelegations(delegations)
	s.DelegatedUsers.Store(uint64(len(delegations)))
	s.SyncCount.Add(1)
	s.broadcastUpdate()
	return len(delegations), nil
}

// Run subscribes to Store updates before performing an initial SyncOnce (to
// avoid missing mutations during startup) and re-runs SyncOnce on every
// published SignedKeyTable until ctx is canceled or the Store closes.
func (s *Syncer) Run(ctx context.Context) error {
	if err := ctx.Err(); err != nil {
		return err
	}

	// Subscribe BEFORE initial SyncOnce so concurrent mutations are never lost.
	updates, unsub := s.store.Subscribe()
	defer unsub()

	if _, err := s.SyncOnce(); err != nil {
		return err
	}

	for {
		select {
		case <-ctx.Done():
			return ctx.Err()
		case _, ok := <-updates:
			if !ok {
				return nil
			}
			if _, err := s.SyncOnce(); err != nil {
				return err
			}
		}
	}
}

// WaitForDelegationCount blocks until at least one sync has completed and the
// ZoneStore holds exactly want delegations, or ctx expires.
func (s *Syncer) WaitForDelegationCount(ctx context.Context, want int) error {
	for {
		ch := s.updateChan()
		if s.SyncCount.Load() > 0 && len(s.zone.ListDelegations()) == want {
			return nil
		}
		select {
		case <-ctx.Done():
			return ctx.Err()
		case <-ch:
		}
	}
}

// WaitForZone blocks until at least one sync has completed and the exact child
// delegation for zone is present (present == true) or absent (present == false),
// or ctx expires.
func (s *Syncer) WaitForZone(ctx context.Context, zone string, present bool) error {
	norm := rcndns.NormalizeName(zone)
	if norm == "" {
		return fmt.Errorf("%w: invalid zone %q", ErrInvalidConfig, zone)
	}
	for {
		ch := s.updateChan()
		if s.SyncCount.Load() > 0 {
			del, ok := s.zone.FindDelegation(norm)
			exactMatch := ok && del.Zone == norm
			if exactMatch == present {
				return nil
			}
		}
		select {
		case <-ctx.Done():
			return ctx.Err()
		case <-ch:
		}
	}
}

func (s *Syncer) updateChan() <-chan struct{} {
	s.notifyMu.Lock()
	ch := s.notifyCh
	s.notifyMu.Unlock()
	return ch
}

func (s *Syncer) broadcastUpdate() {
	s.notifyMu.Lock()
	close(s.notifyCh)
	s.notifyCh = make(chan struct{})
	s.notifyMu.Unlock()
}
