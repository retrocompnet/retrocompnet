package reaper_test

import (
	"context"
	"errors"
	"fmt"
	"math/rand/v2"
	"net"
	"net/http"
	"net/http/httptest"
	"os"
	"slices"
	"strconv"
	"strings"
	"sync"
	"sync/atomic"
	"testing"
	"time"

	"retrocomp.network/coord/reaper"
	"retrocomp.network/coord/store"
	rcnpb "retrocomp.network/librcn-api"
	"retrocomp.network/pkg/keytable"
)

type fakeClock struct {
	mu  sync.Mutex
	now time.Time
}

func newFakeClock(start time.Time) *fakeClock {
	return &fakeClock{now: start.UTC()}
}

func (c *fakeClock) Now() time.Time {
	c.mu.Lock()
	defer c.mu.Unlock()
	return c.now
}

func (c *fakeClock) Advance(d time.Duration) {
	c.mu.Lock()
	c.now = c.now.Add(d)
	c.mu.Unlock()
}

func makeWGKey(seed uint64) [keytable.WGKeySize]byte {
	var k [keytable.WGKeySize]byte
	for i := range 8 {
		k[i] = byte(seed >> (8 * i))
		k[8+i] = byte((seed * 31) >> (8 * i))
		k[16+i] = byte((seed ^ 0xa5a5a5a5) >> (8 * i))
		k[24+i] = byte((seed + 17) >> (8 * i))
	}
	return k
}

func newTestStore(t *testing.T, clock *fakeClock, leaseTTL time.Duration) (*store.MemoryStore, *keytable.Verifier) {
	t.Helper()
	signer, err := keytable.GenerateSignerV1("reaper-test-key")
	if err != nil {
		t.Fatalf("GenerateSignerV1() error: %v", err)
	}
	st, err := store.NewMemoryStore(signer, leaseTTL, clock.Now)
	if err != nil {
		t.Fatalf("NewMemoryStore() error: %v", err)
	}
	t.Cleanup(func() {
		if closeErr := st.Close(); closeErr != nil {
			t.Errorf("MemoryStore.Close() error: %v", closeErr)
		}
	})
	verifier, err := keytable.NewVerifier(rcnpb.CryptoSuiteVersion_CRYPTO_SUITE_VERSION_V1, signer.PublicKeyV1())
	if err != nil {
		t.Fatalf("NewVerifier() error: %v", err)
	}
	return st, verifier
}

func TestParseOpenMetrics(t *testing.T) {
	t.Parallel()

	ip1 := keytable.IPv4(10, 128, 0, 1)
	ip2 := keytable.IPv4(10, 191, 255, 254)

	tests := []struct {
		name    string
		body    string
		want    *reaper.EndpointMetrics
		wantErr bool
	}{
		{
			name: "full_valid_payload",
			body: strings.Join([]string{
				"# HELP rcn_up Whether the RCN endpoint daemon is up.",
				"# TYPE rcn_up gauge",
				"rcn_up 1",
				"",
				"# HELP rcn_sync_epoch Highest verified KeyTable epoch applied.",
				"# TYPE rcn_sync_epoch gauge",
				"rcn_sync_epoch 42",
				"rcn_peer_count 7",
				"rcn_lease_expired 0",
				"rcn_nat_mapping_count 3",
				`go_goroutines{env="prod"} 19`,
				`rcn_allocation_pings_ok{ip="10.128.0.1"} 9`,
				`rcn_allocation_pings_total{ip="10.128.0.1"} 10`,
				`rcn_allocation_rx_packets{ip="10.128.0.1"} 512`,
				`rcn_allocation_pings_ok{host="pi4", ip="10.191.255.254", desc="a\"b"} 5 1700000000`,
				`rcn_allocation_pings_total{ip="10.191.255.254"} 8`,
				`rcn_allocation_rx_packets{ip="10.191.255.254"} 128`,
				"# EOF",
			}, "\r\n"),
			want: &reaper.EndpointMetrics{
				Up:           true,
				SyncEpoch:    42,
				PeerCount:    7,
				LeaseExpired: false,
				Allocations: map[uint32]reaper.AllocationSample{
					ip1: {OverlayIP: ip1, PingsOK: 9, PingsTotal: 10, RxPackets: 512},
					ip2: {OverlayIP: ip2, PingsOK: 5, PingsTotal: 8, RxPackets: 128},
				},
			},
		},
		{
			name: "float_and_scientific_values",
			body: strings.Join([]string{
				"rcn_up 1.0",
				"rcn_sync_epoch 1.5e+02",
				"rcn_peer_count 4.0",
				"rcn_lease_expired 1e0",
				`rcn_allocation_pings_ok{ip="10.128.0.1"} 2.5e+01`,
				`rcn_allocation_pings_total{ip="10.128.0.1"} 30.0`,
				`rcn_allocation_rx_packets{ip="10.128.0.1"} 1e3`,
			}, "\n"),
			want: &reaper.EndpointMetrics{
				Up:           true,
				SyncEpoch:    150,
				PeerCount:    4,
				LeaseExpired: true,
				Allocations: map[uint32]reaper.AllocationSample{
					ip1: {OverlayIP: ip1, PingsOK: 25, PingsTotal: 30, RxPackets: 1000},
				},
			},
		},
		{
			name: "malformed_and_non_client_ips_ignored",
			body: strings.Join([]string{
				"rcn_up 1",
				`rcn_allocation_pings_ok{ip="not-an-ip"} 5`,
				`rcn_allocation_pings_ok{ip="10.253.0.1"} 5`,
				`rcn_allocation_pings_total{ip="10.254.254.254"} 5`,
				`rcn_allocation_rx_packets{ip="192.168.1.1"} 5`,
				`rcn_allocation_pings_ok{ip="::1"} 5`,
				`rcn_allocation_pings_ok{ip="::ffff:10.128.0.1"} 5`,
				`rcn_allocation_pings_ok{other="10.128.0.1"} 5`,
				"rcn_allocation_pings_ok 5",
				`rcn_allocation_pings_ok{ip="10.128.0.1"} 3`,
			}, "\n"),
			want: &reaper.EndpointMetrics{
				Up: true,
				Allocations: map[uint32]reaper.AllocationSample{
					ip1: {OverlayIP: ip1, PingsOK: 3},
				},
			},
		},
		{
			name: "empty_and_comments_only",
			body: "# HELP rcn_up test\n\n# EOF\n",
			want: &reaper.EndpointMetrics{
				Allocations: map[uint32]reaper.AllocationSample{},
			},
		},
		{
			name:    "invalid_gauge_value",
			body:    "rcn_up notanumber\n",
			wantErr: true,
		},
		{
			name:    "negative_counter_value",
			body:    "rcn_sync_epoch -5\n",
			wantErr: true,
		},
		{
			name:    "nan_value_rejected",
			body:    "rcn_peer_count NaN\n",
			wantErr: true,
		},
		{
			name:    "inf_value_rejected",
			body:    `rcn_allocation_rx_packets{ip="10.128.0.1"} +Inf`,
			wantErr: true,
		},
		{
			name:    "uint64_overflow_rejected",
			body:    "rcn_sync_epoch 1e30\n",
			wantErr: true,
		},
		{
			name:    "missing_value_on_known_metric",
			body:    "rcn_up\n",
			wantErr: true,
		},
	}

	for _, tt := range tests {
		t.Run(tt.name, func(t *testing.T) {
			t.Parallel()
			got, err := reaper.ParseOpenMetrics(tt.body)
			if (err != nil) != tt.wantErr {
				t.Fatalf("ParseOpenMetrics() error = %v, wantErr %v", err, tt.wantErr)
			}
			if tt.wantErr {
				return
			}
			if got.Up != tt.want.Up || got.SyncEpoch != tt.want.SyncEpoch || got.PeerCount != tt.want.PeerCount || got.LeaseExpired != tt.want.LeaseExpired {
				t.Errorf("ParseOpenMetrics() gauges = {Up:%v SyncEpoch:%d PeerCount:%d LeaseExpired:%v}, want {Up:%v SyncEpoch:%d PeerCount:%d LeaseExpired:%v}",
					got.Up, got.SyncEpoch, got.PeerCount, got.LeaseExpired,
					tt.want.Up, tt.want.SyncEpoch, tt.want.PeerCount, tt.want.LeaseExpired)
			}
			if len(got.Allocations) != len(tt.want.Allocations) {
				t.Fatalf("ParseOpenMetrics() allocations = %+v, want %+v", got.Allocations, tt.want.Allocations)
			}
			for ip, wantSample := range tt.want.Allocations {
				gotSample, ok := got.Allocations[ip]
				if !ok || gotSample != wantSample {
					t.Errorf("ParseOpenMetrics() allocation[%s] = (%+v, %v), want (%+v, true)",
						keytable.FormatIPv4(ip), gotSample, ok, wantSample)
				}
			}
		})
	}
}

func TestNewValidation(t *testing.T) {
	t.Parallel()

	clock := newFakeClock(time.Date(2026, 1, 1, 0, 0, 0, 0, time.UTC))
	st, _ := newTestStore(t, clock, 24*time.Hour)

	tests := []struct {
		name    string
		cfg     reaper.Config
		wantErr bool
	}{
		{
			name:    "missing_store",
			cfg:     reaper.Config{},
			wantErr: true,
		},
		{
			name: "negative_interval",
			cfg: reaper.Config{
				Store:    st,
				Interval: -time.Second,
			},
			wantErr: true,
		},
		{
			name: "negative_neglect_ttl",
			cfg: reaper.Config{
				Store:      st,
				NeglectTTL: -time.Hour,
			},
			wantErr: true,
		},
		{
			name: "valid_defaults",
			cfg: reaper.Config{
				Store: st,
			},
		},
	}

	for _, tt := range tests {
		t.Run(tt.name, func(t *testing.T) {
			t.Parallel()
			r, err := reaper.New(tt.cfg)
			if (err != nil) != tt.wantErr {
				t.Fatalf("New() error = %v, wantErr %v", err, tt.wantErr)
			}
			if tt.wantErr {
				if !errors.Is(err, reaper.ErrInvalidConfig) {
					t.Errorf("New() error = %v, want errors.Is(_, ErrInvalidConfig)", err)
				}
				return
			}
			if r == nil {
				t.Fatal("New() returned nil Reaper without error")
			}
		})
	}
}

func TestReaperAllocationPromotion(t *testing.T) {
	t.Parallel()

	clock := newFakeClock(time.Date(2026, 1, 1, 0, 0, 0, 0, time.UTC))
	st, _ := newTestStore(t, clock, 2000*24*time.Hour)

	clientIP := keytable.IPv4(10, 128, 0, 10)
	if _, err := st.EnrollNode(1, makeWGKey(1), keytable.IPv4(10, 253, 0, 1), nil, "us-east"); err != nil {
		t.Fatalf("EnrollNode(1) error: %v", err)
	}
	if _, err := st.AllocateClientIP(1, clientIP); err != nil {
		t.Fatalf("AllocateClientIP() error: %v", err)
	}

	r, err := reaper.New(reaper.Config{
		Store: st,
		Now:   clock.Now,
		Scrape: func(_ context.Context, _ *rcnpb.PeerRecord) (*reaper.EndpointMetrics, error) {
			return &reaper.EndpointMetrics{
				Up: true,
				Allocations: map[uint32]reaper.AllocationSample{
					clientIP: {OverlayIP: clientIP, RxPackets: 100, PingsOK: 8, PingsTotal: 10},
				},
			}, nil
		},
	})
	if err != nil {
		t.Fatalf("reaper.New() error: %v", err)
	}

	// Before bucket 0 (2 days) elapses, allocation is not evaluated.
	clock.Advance(24 * time.Hour)
	res, err := r.SweepOnce(t.Context())
	if err != nil {
		t.Fatalf("SweepOnce(day 1) error: %v", err)
	}
	if res.AllocationsEvaluated != 0 {
		t.Fatalf("SweepOnce(day 1) evaluated = %d, want 0", res.AllocationsEvaluated)
	}

	// Promote through buckets 0 -> 1 -> 2 -> 3 -> 4 -> 5.
	clock.Advance(24 * time.Hour) // total 2 days since allocation
	for wantBucket := 1; wantBucket <= keytable.MaxTTLBucketIdx; wantBucket++ {
		res, err = r.SweepOnce(t.Context())
		if err != nil {
			t.Fatalf("SweepOnce(promote to %d) error: %v", wantBucket, err)
		}
		if res.AllocationsEvaluated != 1 || res.AllocationsPromoted != 1 || res.AllocationsDemoted != 0 || len(res.AllocationsDeallocated) != 0 {
			t.Fatalf("SweepOnce(promote to %d) = %+v, want 1 evaluated & 1 promoted", wantBucket, res)
		}

		allocs, listErr := st.ListAllocations(1)
		if listErr != nil || len(allocs) != 1 || allocs[0].BucketIdx != wantBucket {
			t.Fatalf("ListAllocations(1) = (%+v, %v), want single allocation at bucket %d", allocs, listErr, wantBucket)
		}

		if wantBucket < keytable.MaxTTLBucketIdx {
			clock.Advance(time.Duration(keytable.TTLBuckets[wantBucket]) * 24 * time.Hour)
		}
	}

	// At bucket 5 (365 days), another healthy evaluation remains capped at bucket 5.
	clock.Advance(365 * 24 * time.Hour)
	res, err = r.SweepOnce(t.Context())
	if err != nil {
		t.Fatalf("SweepOnce(bucket 5 cap) error: %v", err)
	}
	if res.AllocationsEvaluated != 1 || res.AllocationsPromoted != 0 || res.AllocationsDemoted != 0 || len(res.AllocationsDeallocated) != 0 {
		t.Fatalf("SweepOnce(bucket 5 cap) = %+v, want evaluated=1 promoted=0 demoted=0 deallocated=0", res)
	}
	allocs, err := st.ListAllocations(1)
	if err != nil || len(allocs) != 1 || allocs[0].BucketIdx != keytable.MaxTTLBucketIdx {
		t.Fatalf("ListAllocations(1) after cap = (%+v, %v), want bucket %d", allocs, err, keytable.MaxTTLBucketIdx)
	}
}

func TestReaperAllocationDemotionAnd596DayReclamation(t *testing.T) {
	t.Parallel()

	clock := newFakeClock(time.Date(2026, 1, 1, 0, 0, 0, 0, time.UTC))
	st, verifier := newTestStore(t, clock, 5000*24*time.Hour)

	clientIP := keytable.IPv4(10, 128, 1, 5)
	if _, err := st.EnrollNode(1, makeWGKey(2), keytable.IPv4(10, 253, 0, 2), nil, "us-west"); err != nil {
		t.Fatalf("EnrollNode(1) error: %v", err)
	}
	if _, err := st.AllocateClientIP(1, clientIP); err != nil {
		t.Fatalf("AllocateClientIP() error: %v", err)
	}

	var healthy atomic.Bool
	healthy.Store(true)

	r, err := reaper.New(reaper.Config{
		Store: st,
		Now:   clock.Now,
		Scrape: func(_ context.Context, _ *rcnpb.PeerRecord) (*reaper.EndpointMetrics, error) {
			sample := reaper.AllocationSample{OverlayIP: clientIP, RxPackets: 0, PingsOK: 0, PingsTotal: 10}
			if healthy.Load() {
				sample = reaper.AllocationSample{OverlayIP: clientIP, RxPackets: 42, PingsOK: 10, PingsTotal: 10}
			}
			return &reaper.EndpointMetrics{
				Up:          true,
				Allocations: map[uint32]reaper.AllocationSample{clientIP: sample},
			}, nil
		},
	})
	if err != nil {
		t.Fatalf("reaper.New() error: %v", err)
	}

	// Promote all the way to bucket 5.
	for b := 0; b < keytable.MaxTTLBucketIdx; b++ {
		clock.Advance(time.Duration(keytable.TTLBuckets[b]) * 24 * time.Hour)
		if _, err := r.SweepOnce(t.Context()); err != nil {
			t.Fatalf("SweepOnce(promote from %d) error: %v", b, err)
		}
	}

	allocs, err := st.ListAllocations(1)
	if err != nil || len(allocs) != 1 || allocs[0].BucketIdx != 5 {
		t.Fatalf("ListAllocations(1) before demotion = (%+v, %v), want bucket 5", allocs, err)
	}

	// Switch to idle/unhealthy and step day-by-day to verify exact 596-day reclamation.
	healthy.Store(false)
	idleStart := clock.Now()
	var reclaimedAfter time.Duration

	for day := 1; day <= 600; day++ {
		clock.Advance(24 * time.Hour)
		res, sweepErr := r.SweepOnce(t.Context())
		if sweepErr != nil {
			t.Fatalf("SweepOnce(idle day %d) error: %v", day, sweepErr)
		}
		if len(res.AllocationsDeallocated) > 0 {
			if !slices.Equal(res.AllocationsDeallocated, []uint32{clientIP}) {
				t.Fatalf("AllocationsDeallocated = %v, want [%s]", res.AllocationsDeallocated, keytable.FormatIPv4(clientIP))
			}
			reclaimedAfter = clock.Now().Sub(idleStart)
			break
		}
	}

	wantDuration := 596 * 24 * time.Hour
	if reclaimedAfter != wantDuration {
		t.Fatalf("reclaimed after %v, want exact 596 days (%v)", reclaimedAfter, wantDuration)
	}

	allocs, err = st.ListAllocations(1)
	if err != nil {
		t.Fatalf("ListAllocations(1) after reclamation error: %v", err)
	}
	if len(allocs) != 0 {
		t.Fatalf("ListAllocations(1) after reclamation = %+v, want empty", allocs)
	}

	kt, err := verifier.VerifySignedKeyTable(st.Latest(), clock.Now(), 0)
	if err != nil {
		t.Fatalf("VerifySignedKeyTable() error: %v", err)
	}
	if len(kt.Peers) != 1 || len(kt.Peers[0].ClientIps) != 0 {
		t.Fatalf("Latest KeyTable peers = %+v, want node 1 with 0 client IPs", kt.Peers)
	}

	stats := r.Stats()
	// 5 promotions + 5 demotions + 1 deallocation = 11 evaluations total.
	if stats.AllocationsEvaluated != 11 || stats.AllocationsDeallocated != 1 {
		t.Errorf("Stats() = %+v, want AllocationsEvaluated=11 AllocationsDeallocated=1", stats)
	}
}

func TestReaperNeglectRevocation(t *testing.T) {
	t.Parallel()

	clock := newFakeClock(time.Date(2026, 2, 1, 0, 0, 0, 0, time.UTC))
	st, verifier := newTestStore(t, clock, 500*24*time.Hour)

	key1 := makeWGKey(101)
	key2 := makeWGKey(102)
	if _, err := st.EnrollNode(1, key1, keytable.IPv4(10, 253, 0, 11), nil, "us-east"); err != nil {
		t.Fatalf("EnrollNode(1) error: %v", err)
	}
	if _, err := st.EnrollNode(2, key2, keytable.IPv4(10, 253, 0, 12), nil, "eu-west"); err != nil {
		t.Fatalf("EnrollNode(2) error: %v", err)
	}

	var mu sync.Mutex
	node1Alive := false
	node2Down := true // Returns Up: false (daemon down)

	r, err := reaper.New(reaper.Config{
		Store:      st,
		NeglectTTL: reaper.DefaultNeglectTTL,
		Now:        clock.Now,
		Scrape: func(_ context.Context, peer *rcnpb.PeerRecord) (*reaper.EndpointMetrics, error) {
			mu.Lock()
			defer mu.Unlock()
			if peer.NodeId == 1 {
				if node1Alive {
					return &reaper.EndpointMetrics{Up: true}, nil
				}
				return nil, errors.New("connection refused")
			}
			return &reaper.EndpointMetrics{Up: !node2Down}, nil
		},
	})
	if err != nil {
		t.Fatalf("reaper.New() error: %v", err)
	}

	// Day 0: first observation initializes lastSeen = T0; neither peer is revoked.
	res, err := r.SweepOnce(t.Context())
	if err != nil {
		t.Fatalf("SweepOnce(day 0) error: %v", err)
	}
	if len(res.NeglectRevoked) != 0 || res.PeersScraped != 2 || res.PeersAlive != 0 {
		t.Fatalf("SweepOnce(day 0) = %+v, want 2 scraped, 0 alive, 0 revoked", res)
	}

	// Day 29: node 1 briefly recovers, resetting its 30-day neglect timer; node 2 stays down.
	clock.Advance(29 * 24 * time.Hour)
	mu.Lock()
	node1Alive = true
	mu.Unlock()
	res, err = r.SweepOnce(t.Context())
	if err != nil {
		t.Fatalf("SweepOnce(day 29) error: %v", err)
	}
	if len(res.NeglectRevoked) != 0 || res.PeersAlive != 1 {
		t.Fatalf("SweepOnce(day 29) = %+v, want 1 alive, 0 revoked", res)
	}

	// Day 30 exactly (at NeglectTTL boundary): node 2 survives (strictly past required).
	clock.Advance(24 * time.Hour)
	mu.Lock()
	node1Alive = false
	mu.Unlock()
	res, err = r.SweepOnce(t.Context())
	if err != nil {
		t.Fatalf("SweepOnce(day 30) error: %v", err)
	}
	if len(res.NeglectRevoked) != 0 {
		t.Fatalf("SweepOnce(day 30 exact) revoked = %v, want empty", res.NeglectRevoked)
	}

	// Day 30 + 1 second: node 2 is strictly past 30d and revoked; node 1 has only been down 1d+1s.
	clock.Advance(time.Second)
	res, err = r.SweepOnce(t.Context())
	if err != nil {
		t.Fatalf("SweepOnce(day 30+1s) error: %v", err)
	}
	if !slices.Equal(res.NeglectRevoked, []uint64{2}) {
		t.Fatalf("SweepOnce(day 30+1s) revoked = %v, want [2]", res.NeglectRevoked)
	}
	if _, _, ok := st.IsRevoked(key2); !ok {
		t.Fatal("IsRevoked(key2) = false, want true")
	}
	if _, _, ok := st.IsRevoked(key1); ok {
		t.Fatal("IsRevoked(key1) = true, want false")
	}

	kt, err := verifier.VerifySignedKeyTable(st.Latest(), clock.Now(), 0)
	if err != nil {
		t.Fatalf("VerifySignedKeyTable() after node 2 revocation error: %v", err)
	}
	if len(kt.Peers) != 1 || kt.Peers[0].NodeId != 1 {
		t.Fatalf("Latest KeyTable peers = %+v, want only node 1", kt.Peers)
	}

	// Advance 29 more days (now 30d + 1s since node 1 was last seen on day 29): node 1 is revoked.
	clock.Advance(29 * 24 * time.Hour)
	res, err = r.SweepOnce(t.Context())
	if err != nil {
		t.Fatalf("SweepOnce(day 59+1s) error: %v", err)
	}
	if !slices.Equal(res.NeglectRevoked, []uint64{1}) {
		t.Fatalf("SweepOnce(day 59+1s) revoked = %v, want [1]", res.NeglectRevoked)
	}
	if _, _, ok := st.IsRevoked(key1); !ok {
		t.Fatal("IsRevoked(key1) = false, want true")
	}

	kt, err = verifier.VerifySignedKeyTable(st.Latest(), clock.Now(), kt.Epoch)
	if err != nil {
		t.Fatalf("VerifySignedKeyTable() after node 1 revocation error: %v", err)
	}
	if len(kt.Peers) != 0 {
		t.Fatalf("Latest KeyTable peers = %+v, want empty", kt.Peers)
	}
	if stats := r.Stats(); stats.NeglectRevocations != 2 {
		t.Errorf("Stats().NeglectRevocations = %d, want 2", stats.NeglectRevocations)
	}
}

func TestReaperSweepCanceledDoesNotRevoke(t *testing.T) {
	t.Parallel()

	clock := newFakeClock(time.Date(2026, 3, 1, 0, 0, 0, 0, time.UTC))
	st, _ := newTestStore(t, clock, 500*24*time.Hour)
	key1 := makeWGKey(201)
	if _, err := st.EnrollNode(1, key1, keytable.IPv4(10, 253, 0, 21), nil, "us-east"); err != nil {
		t.Fatalf("EnrollNode(1) error: %v", err)
	}

	ctx, cancel := context.WithCancel(t.Context())
	r, err := reaper.New(reaper.Config{
		Store:      st,
		NeglectTTL: 24 * time.Hour,
		Now:        clock.Now,
		Scrape: func(scrapeCtx context.Context, _ *rcnpb.PeerRecord) (*reaper.EndpointMetrics, error) {
			if clock.Now().After(time.Date(2026, 3, 2, 0, 0, 0, 0, time.UTC)) {
				cancel()
				return nil, scrapeCtx.Err()
			}
			return &reaper.EndpointMetrics{Up: true}, nil
		},
	})
	if err != nil {
		t.Fatalf("reaper.New() error: %v", err)
	}
	if _, err := r.SweepOnce(t.Context()); err != nil {
		t.Fatalf("initial SweepOnce() error: %v", err)
	}

	clock.Advance(48 * time.Hour)
	_, err = r.SweepOnce(ctx)
	if !errors.Is(err, context.Canceled) {
		t.Fatalf("SweepOnce(canceled) error = %v, want context.Canceled", err)
	}
	if _, _, revoked := st.IsRevoked(key1); revoked {
		t.Fatal("peer was mistakenly revoked on context cancellation")
	}
}

func TestHTTPScraperLiveServer(t *testing.T) {
	t.Parallel()

	var statusCode atomic.Int32
	statusCode.Store(http.StatusOK)

	srv := httptest.NewServer(http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
		if r.URL.Path != "/metrics" {
			http.NotFound(w, r)
			return
		}
		code := int(statusCode.Load())
		if code != http.StatusOK {
			http.Error(w, "unavailable", code)
			return
		}
		w.Header().Set("Content-Type", "text/plain; version=0.0.4; charset=utf-8")
		_, _ = fmt.Fprint(w, strings.Join([]string{
			"# HELP rcn_up Endpoint up.",
			"# TYPE rcn_up gauge",
			"rcn_up 1",
			"rcn_sync_epoch 99",
			"rcn_peer_count 12",
			"rcn_lease_expired 0",
			`rcn_allocation_pings_ok{ip="10.128.4.2"} 18`,
			`rcn_allocation_pings_total{ip="10.128.4.2"} 20`,
			`rcn_allocation_rx_packets{ip="10.128.4.2"} 4096`,
		}, "\n"))
	}))
	t.Cleanup(srv.Close)

	_, portStr, err := net.SplitHostPort(srv.Listener.Addr().String())
	if err != nil {
		t.Fatalf("SplitHostPort(%q) error: %v", srv.Listener.Addr().String(), err)
	}
	port, err := strconv.Atoi(portStr)
	if err != nil {
		t.Fatalf("Atoi(%q) error: %v", portStr, err)
	}

	scraper := reaper.HTTPScraper(srv.Client(), port)
	peer := &rcnpb.PeerRecord{
		NodeId: 7,
		MgmtIp: &rcnpb.Ipv4Address{Address: keytable.IPv4(127, 0, 0, 1)},
	}

	m, err := scraper(t.Context(), peer)
	if err != nil {
		t.Fatalf("HTTPScraper() error: %v", err)
	}
	wantIP := keytable.IPv4(10, 128, 4, 2)
	wantSample := reaper.AllocationSample{
		OverlayIP:  wantIP,
		PingsOK:    18,
		PingsTotal: 20,
		RxPackets:  4096,
	}
	if !m.Up || m.SyncEpoch != 99 || m.PeerCount != 12 || m.LeaseExpired {
		t.Errorf("HTTPScraper() gauges = %+v, want Up=true SyncEpoch=99 PeerCount=12 LeaseExpired=false", m)
	}
	if got := m.Allocations[wantIP]; got != wantSample {
		t.Errorf("HTTPScraper() allocation = %+v, want %+v", got, wantSample)
	}

	// Non-200 HTTP response returns error.
	statusCode.Store(http.StatusServiceUnavailable)
	if _, err := scraper(t.Context(), peer); err == nil {
		t.Error("HTTPScraper(503) = nil error, want error")
	}

	// Nil peer returns error.
	if _, err := scraper(t.Context(), nil); err == nil {
		t.Error("HTTPScraper(nil) = nil error, want error")
	}

	// Invalid port returns error.
	badScraper := reaper.HTTPScraper(srv.Client(), 70000)
	if _, err := badScraper(t.Context(), peer); err == nil {
		t.Error("HTTPScraper(port=70000) = nil error, want error")
	}
}

func TestReaperRunPeriodicAndGracefulShutdown(t *testing.T) {
	t.Parallel()

	clock := newFakeClock(time.Date(2026, 4, 1, 0, 0, 0, 0, time.UTC))
	st, _ := newTestStore(t, clock, 24*time.Hour)

	r, err := reaper.New(reaper.Config{
		Store:    st,
		Interval: 10 * time.Millisecond,
		Now:      clock.Now,
		Scrape: func(_ context.Context, _ *rcnpb.PeerRecord) (*reaper.EndpointMetrics, error) {
			return &reaper.EndpointMetrics{Up: true}, nil
		},
	})
	if err != nil {
		t.Fatalf("reaper.New() error: %v", err)
	}

	ctx, cancel := context.WithCancel(t.Context())
	errCh := make(chan error, 1)
	go func() {
		errCh <- r.Run(ctx)
	}()

	deadline := time.Now().Add(2 * time.Second)
	for r.Stats().Sweeps < 2 {
		if time.Now().After(deadline) {
			cancel()
			t.Fatalf("timed out waiting for >= 2 sweeps, got %d", r.Stats().Sweeps)
		}
		time.Sleep(5 * time.Millisecond)
	}

	cancel()
	select {
	case runErr := <-errCh:
		if !errors.Is(runErr, context.Canceled) {
			t.Fatalf("Run() returned %v, want context.Canceled", runErr)
		}
	case <-time.After(2 * time.Second):
		t.Fatal("Run() did not exit after cancel")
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

func TestGenerativeReaperTTLAndNeglect(t *testing.T) {
	t.Parallel()

	seed := genSeed(t)
	rng := rand.New(rand.NewPCG(seed, seed^0x9e3779b97f4a7c15))

	clock := newFakeClock(time.Date(2026, 1, 1, 0, 0, 0, 0, time.UTC))
	// Long lease so multi-year simulated clock jumps stay verifiable without expiring.
	st, verifier := newTestStore(t, clock, 50*365*24*time.Hour)

	type peerOutcome struct {
		scrapeErr bool
		up        bool
		samples   map[uint32]reaper.AllocationSample
	}

	var outcomeMu sync.Mutex
	outcomes := make(map[uint64]peerOutcome)

	neglectTTL := reaper.DefaultNeglectTTL
	r, err := reaper.New(reaper.Config{
		Store:      st,
		NeglectTTL: neglectTTL,
		Now:        clock.Now,
		Scrape: func(_ context.Context, peer *rcnpb.PeerRecord) (*reaper.EndpointMetrics, error) {
			outcomeMu.Lock()
			out := outcomes[peer.NodeId]
			outcomeMu.Unlock()
			if out.scrapeErr {
				return nil, errors.New("simulated scrape failure")
			}
			allocs := make(map[uint32]reaper.AllocationSample, len(out.samples))
			for ip, s := range out.samples {
				allocs[ip] = s
			}
			return &reaper.EndpointMetrics{
				Up:          out.up,
				Allocations: allocs,
			}, nil
		},
	})
	if err != nil {
		t.Fatalf("reaper.New() error: %v", err)
	}

	// Reference model tracking expected lastSeen and keys for neglect accuracy.
	activeKeys := make(map[uint64][keytable.WGKeySize]byte)
	modelLastSeen := make(map[uint64]time.Time)
	var nextNodeID uint64 = 1
	var nextMgmtHost uint32 = 1

	enrollFresh := func() {
		nodeID := nextNodeID
		nextNodeID++
		host := nextMgmtHost
		nextMgmtHost++
		key := makeWGKey(seed ^ (nodeID * 1009))
		mgmtIP := keytable.IPv4(10, 253, byte((host>>8)&0xff), byte(host&0xff))
		if _, err := st.EnrollNode(nodeID, key, mgmtIP, nil, "gen-region"); err != nil {
			t.Fatalf("EnrollNode(%d) error: %v", nodeID, err)
		}
		activeKeys[nodeID] = key
	}

	// Seed initial peers and allocations.
	for range 4 {
		enrollFresh()
		if _, _, err := st.AllocateNextClientIP(nextNodeID-1, 8); err != nil {
			t.Fatalf("initial AllocateNextClientIP() error: %v", err)
		}
	}

	const totalSteps = 150
	for step := range totalSteps {
		// Randomly enroll a new peer or allocate additional client IPs.
		switch rng.IntN(4) {
		case 0:
			if len(activeKeys) < 12 {
				enrollFresh()
			}
		case 1, 2:
			if len(activeKeys) > 0 {
				peers, listErr := st.ListPeers()
				if listErr != nil {
					t.Fatalf("step %d: ListPeers() error: %v", step, listErr)
				}
				if len(peers) > 0 {
					target := peers[rng.IntN(len(peers))]
					if _, _, allocErr := st.AllocateNextClientIP(target.NodeId, 6); allocErr != nil && !errors.Is(allocErr, store.ErrQuotaExceeded) {
						t.Fatalf("step %d: AllocateNextClientIP(%d) error: %v", step, target.NodeId, allocErr)
					}
				}
			}
		}

		// Random multi-day clock jump (1..25 days normally, occasional 160-day jump to hit high buckets).
		jumpDays := 1 + rng.IntN(25)
		if rng.IntN(10) == 0 {
			jumpDays = 40 + rng.IntN(160)
		}
		clock.Advance(time.Duration(jumpDays) * 24 * time.Hour)

		// Assign randomized scrape & allocation health outcomes for each active peer.
		peers, listErr := st.ListPeers()
		if listErr != nil {
			t.Fatalf("step %d: ListPeers() error: %v", step, listErr)
		}
		now := clock.Now()
		wantRevoked := make(map[uint64]bool)

		outcomeMu.Lock()
		for _, p := range peers {
			if _, seen := modelLastSeen[p.NodeId]; !seen {
				modelLastSeen[p.NodeId] = now
			}
			roll := rng.IntN(10)
			var out peerOutcome
			switch {
			case roll < 2:
				out.scrapeErr = true
			case roll < 3:
				out.up = false
			default:
				out.up = true
				out.samples = make(map[uint32]reaper.AllocationSample, len(p.ClientIps))
				for _, cip := range p.ClientIps {
					switch rng.IntN(3) {
					case 0: // healthy
						out.samples[cip.Address] = reaper.AllocationSample{
							OverlayIP:  cip.Address,
							RxPackets:  1 + uint64(rng.IntN(500)),
							PingsOK:    8,
							PingsTotal: 10,
						}
					case 1: // unhealthy (low ping ratio or zero rx)
						out.samples[cip.Address] = reaper.AllocationSample{
							OverlayIP:  cip.Address,
							RxPackets:  0,
							PingsOK:    1,
							PingsTotal: 10,
						}
					case 2: // omitted from /metrics (treated as unhealthy)
					}
				}
			}
			outcomes[p.NodeId] = out

			if !out.scrapeErr && out.up {
				modelLastSeen[p.NodeId] = now
			} else if now.Sub(modelLastSeen[p.NodeId]) > neglectTTL {
				wantRevoked[p.NodeId] = true
			}
		}
		outcomeMu.Unlock()

		res, sweepErr := r.SweepOnce(t.Context())
		if sweepErr != nil {
			t.Fatalf("step %d: SweepOnce() error: %v", step, sweepErr)
		}

		// Verify exact neglect revocation set against reference model.
		if len(res.NeglectRevoked) != len(wantRevoked) {
			t.Fatalf("step %d: NeglectRevoked = %v, want keys of %v", step, res.NeglectRevoked, wantRevoked)
		}
		for _, revID := range res.NeglectRevoked {
			if !wantRevoked[revID] {
				t.Fatalf("step %d: unexpected neglect revocation of node %d", step, revID)
			}
			key := activeKeys[revID]
			if _, _, ok := st.IsRevoked(key); !ok {
				t.Fatalf("step %d: revoked node %d key not present in IsRevoked", step, revID)
			}
			delete(activeKeys, revID)
			delete(modelLastSeen, revID)
		}

		// Verify KeyTable signature and full ValidateKeyTable invariant preservation.
		kt, verifyErr := verifier.VerifySignedKeyTable(st.Latest(), clock.Now(), 0)
		if verifyErr != nil {
			t.Fatalf("step %d: VerifySignedKeyTable() error: %v", step, verifyErr)
		}
		if err := keytable.ValidateKeyTable(kt); err != nil {
			t.Fatalf("step %d: ValidateKeyTable() error: %v", step, err)
		}
		if len(kt.Peers) != len(activeKeys) {
			t.Fatalf("step %d: KeyTable has %d peers, model has %d", step, len(kt.Peers), len(activeKeys))
		}
	}
}

func FuzzParseOpenMetrics(f *testing.F) {
	f.Add("# HELP rcn_up up\nrcn_up 1\nrcn_sync_epoch 7\nrcn_peer_count 3\nrcn_lease_expired 0\n")
	f.Add(`rcn_allocation_pings_ok{ip="10.128.0.1"} 10` + "\n" + `rcn_allocation_pings_total{ip="10.128.0.1"} 10` + "\n" + `rcn_allocation_rx_packets{ip="10.128.0.1"} 1.5e+02`)
	f.Add(`rcn_allocation_pings_ok{ip="10.253.0.1"} 5` + "\n" + `rcn_allocation_pings_ok{ip="bad"} 5`)
	f.Add(`rcn_allocation_pings_ok{a="b\"c}",ip="10.128.1.2"} 42 1700000000`)
	f.Add("rcn_up NaN\n")
	f.Add("rcn_up{unclosed\n")
	f.Add("")

	f.Fuzz(func(t *testing.T, body string) {
		m, err := reaper.ParseOpenMetrics(body)
		if err != nil {
			return
		}
		if m == nil {
			t.Fatal("ParseOpenMetrics() returned nil metrics with nil error")
		}
		if m.PeerCount < 0 {
			t.Fatalf("PeerCount = %d, want >= 0", m.PeerCount)
		}
		for ip, sample := range m.Allocations {
			if !keytable.IsClientIP(ip) {
				t.Fatalf("allocation key %s is not a client IP", keytable.FormatIPv4(ip))
			}
			if sample.OverlayIP != ip {
				t.Fatalf("sample.OverlayIP = %s, want %s", keytable.FormatIPv4(sample.OverlayIP), keytable.FormatIPv4(ip))
			}
		}
	})
}

func TestReaperBoundedConcurrencyAndJitter(t *testing.T) {
	t.Parallel()

	clock := newFakeClock(time.Date(2026, 5, 1, 0, 0, 0, 0, time.UTC))
	st, _ := newTestStore(t, clock, 24*time.Hour)

	if _, err := reaper.New(reaper.Config{Store: st, MaxConcurrency: -1}); !errors.Is(err, reaper.ErrInvalidConfig) {
		t.Errorf("New(MaxConcurrency=-1) error = %v, want %v", err, reaper.ErrInvalidConfig)
	}
	if _, err := reaper.New(reaper.Config{Store: st, ScrapeJitter: -time.Millisecond}); !errors.Is(err, reaper.ErrInvalidConfig) {
		t.Errorf("New(ScrapeJitter=-1ms) error = %v, want %v", err, reaper.ErrInvalidConfig)
	}

	const (
		peerCount      = 24
		maxConcurrency = 4
	)
	for i := uint64(1); i <= peerCount; i++ {
		if _, err := st.EnrollNode(i, makeWGKey(500+i), keytable.IPv4(10, 253, 9, byte(i)), nil, "us-west"); err != nil {
			t.Fatalf("EnrollNode(%d) error: %v", i, err)
		}
	}

	var inFlight, peak atomic.Int32
	r, err := reaper.New(reaper.Config{
		Store:          st,
		MaxConcurrency: maxConcurrency,
		ScrapeJitter:   2 * time.Millisecond,
		Now:            clock.Now,
		Scrape: func(_ context.Context, _ *rcnpb.PeerRecord) (*reaper.EndpointMetrics, error) {
			cur := inFlight.Add(1)
			for {
				prev := peak.Load()
				if cur <= prev || peak.CompareAndSwap(prev, cur) {
					break
				}
			}
			time.Sleep(5 * time.Millisecond)
			inFlight.Add(-1)
			return &reaper.EndpointMetrics{Up: true}, nil
		},
	})
	if err != nil {
		t.Fatalf("reaper.New() error: %v", err)
	}

	res, err := r.SweepOnce(t.Context())
	if err != nil {
		t.Fatalf("SweepOnce() error: %v", err)
	}
	if res.PeersScraped != peerCount || res.PeersAlive != peerCount {
		t.Fatalf("SweepOnce() = scraped:%d alive:%d, want %d/%d", res.PeersScraped, res.PeersAlive, peerCount, peerCount)
	}
	gotPeak := peak.Load()
	if gotPeak < 2 || gotPeak > maxConcurrency {
		t.Errorf("peak concurrent scrapes = %d, want in [2, %d]", gotPeak, maxConcurrency)
	}

	// Verify ScrapeJitter > 0 introduces real non-zero scrape delay and
	// start-time variation across peers compared to a zero-jitter baseline.
	measureSweep := func(jitter time.Duration) (elapsed, spread time.Duration) {
		t.Helper()
		var tsMu sync.Mutex
		starts := make([]time.Duration, 0, peerCount)
		sweepStart := time.Now()

		mr, mrErr := reaper.New(reaper.Config{
			Store:          st,
			MaxConcurrency: maxConcurrency,
			ScrapeJitter:   jitter,
			Now:            clock.Now,
			Scrape: func(_ context.Context, _ *rcnpb.PeerRecord) (*reaper.EndpointMetrics, error) {
				offset := time.Since(sweepStart)
				tsMu.Lock()
				starts = append(starts, offset)
				tsMu.Unlock()
				return &reaper.EndpointMetrics{Up: true}, nil
			},
		})
		if mrErr != nil {
			t.Fatalf("reaper.New(jitter=%v) error: %v", jitter, mrErr)
		}
		mRes, sweepErr := mr.SweepOnce(t.Context())
		if sweepErr != nil {
			t.Fatalf("SweepOnce(jitter=%v) error: %v", jitter, sweepErr)
		}
		elapsed = time.Since(sweepStart)
		if mRes.PeersScraped != peerCount || len(starts) != peerCount {
			t.Fatalf("SweepOnce(jitter=%v) scraped %d (timestamps %d), want %d", jitter, mRes.PeersScraped, len(starts), peerCount)
		}
		slices.Sort(starts)
		spread = starts[len(starts)-1] - starts[0]
		return elapsed, spread
	}

	// Take the faster of two zero-jitter sweeps to filter out one-off scheduler jitter.
	base1, _ := measureSweep(0)
	base2, _ := measureSweep(0)
	baselineElapsed := min(base1, base2)

	const testJitter = 15 * time.Millisecond
	jitterElapsed, jitterSpread := measureSweep(testJitter)
	if jitterElapsed < testJitter {
		t.Errorf("jittered sweep elapsed = %v, want >= %v (ScrapeJitter=%v)", jitterElapsed, testJitter, testJitter)
	}
	if jitterSpread < 10*time.Millisecond {
		t.Errorf("jittered per-peer start spread = %v, want >= 10ms (ScrapeJitter=%v)", jitterSpread, testJitter)
	}
	if jitterElapsed <= baselineElapsed+10*time.Millisecond {
		t.Errorf("jittered sweep (%v) did not exceed zero-jitter baseline (%v) by > 10ms", jitterElapsed, baselineElapsed)
	}
}

func TestReaperMergeLivenessNoFalseNeglect(t *testing.T) {
	t.Parallel()

	clock := newFakeClock(time.Date(2026, 6, 1, 0, 0, 0, 0, time.UTC))
	st, _ := newTestStore(t, clock, 60*24*time.Hour)

	key1 := makeWGKey(901)
	if _, err := st.EnrollNode(1, key1, keytable.IPv4(10, 253, 12, 1), nil, "us-east"); err != nil {
		t.Fatalf("EnrollNode(1) error: %v", err)
	}

	var observerACanReach atomic.Bool
	observerACanReach.Store(true)

	// Observer A sees node 1 at day 0, then becomes partitioned from node 1.
	reaperA, err := reaper.New(reaper.Config{
		Store:      st,
		NeglectTTL: 30 * 24 * time.Hour,
		Now:        clock.Now,
		Scrape: func(_ context.Context, _ *rcnpb.PeerRecord) (*reaper.EndpointMetrics, error) {
			if !observerACanReach.Load() {
				return nil, errors.New("observer A partitioned from peer")
			}
			return &reaper.EndpointMetrics{Up: true}, nil
		},
	})
	if err != nil {
		t.Fatalf("reaper.New(A) error: %v", err)
	}

	// Observer B remains connected to node 1 throughout.
	reaperB, err := reaper.New(reaper.Config{
		Store:      st,
		NeglectTTL: 30 * 24 * time.Hour,
		Now:        clock.Now,
		Scrape: func(_ context.Context, _ *rcnpb.PeerRecord) (*reaper.EndpointMetrics, error) {
			return &reaper.EndpointMetrics{Up: true}, nil
		},
	})
	if err != nil {
		t.Fatalf("reaper.New(B) error: %v", err)
	}

	// Day 0: both observers see node 1 alive.
	if _, err := reaperA.SweepOnce(t.Context()); err != nil {
		t.Fatalf("reaperA initial SweepOnce() error: %v", err)
	}
	if _, err := reaperB.SweepOnce(t.Context()); err != nil {
		t.Fatalf("reaperB initial SweepOnce() error: %v", err)
	}

	// Partition observer A from node 1; advance 29 days and let observer B scrape.
	observerACanReach.Store(false)
	clock.Advance(29 * 24 * time.Hour)
	if res, err := reaperB.SweepOnce(t.Context()); err != nil || res.PeersAlive != 1 {
		t.Fatalf("reaperB day-29 SweepOnce() = (%+v, %v), want 1 alive", res, err)
	}

	// Merge observer B's LivenessMaxReg into partitioned observer A.
	reaperA.MergeLiveness(reaperB.Liveness())

	// Advance past observer A's original 30-day window (day 31 total, only 2 days
	// since observer B's merged liveness observation).
	clock.Advance(2 * 24 * time.Hour)
	res, err := reaperA.SweepOnce(t.Context())
	if err != nil {
		t.Fatalf("reaperA day-31 SweepOnce() error: %v", err)
	}
	if len(res.NeglectRevoked) != 0 {
		t.Fatalf("reaperA falsely revoked peers %v after merging HA liveness", res.NeglectRevoked)
	}
	if _, _, revoked := st.IsRevoked(key1); revoked {
		t.Fatal("node 1 was falsely revoked despite merged HA liveness")
	}

	// If BOTH observers stop seeing node 1 for > 30 days past day 29 (day 60),
	// neglect revocation still proceeds as expected.
	clock.Advance(29*24*time.Hour + time.Second)
	res, err = reaperA.SweepOnce(t.Context())
	if err != nil {
		t.Fatalf("reaperA day-60 SweepOnce() error: %v", err)
	}
	if !slices.Equal(res.NeglectRevoked, []uint64{1}) {
		t.Fatalf("reaperA day-60 NeglectRevoked = %v, want [1]", res.NeglectRevoked)
	}
}

func TestHTTPScraperDisablesRedirects(t *testing.T) {
	t.Parallel()

	var targetHits atomic.Int32
	targetSrv := httptest.NewServer(http.HandlerFunc(func(w http.ResponseWriter, _ *http.Request) {
		targetHits.Add(1)
		_, _ = fmt.Fprint(w, "rcn_up 1\n")
	}))
	t.Cleanup(targetSrv.Close)

	redirectSrv := httptest.NewServer(http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
		http.Redirect(w, r, targetSrv.URL+"/metrics", http.StatusFound)
	}))
	t.Cleanup(redirectSrv.Close)

	_, portStr, err := net.SplitHostPort(redirectSrv.Listener.Addr().String())
	if err != nil {
		t.Fatalf("SplitHostPort() error: %v", err)
	}
	port, err := strconv.Atoi(portStr)
	if err != nil {
		t.Fatalf("Atoi(%q) error: %v", portStr, err)
	}

	scraper := reaper.HTTPScraper(redirectSrv.Client(), port)
	peer := &rcnpb.PeerRecord{
		NodeId: 42,
		MgmtIp: &rcnpb.Ipv4Address{Address: keytable.IPv4(127, 0, 0, 1)},
	}
	if _, err := scraper(t.Context(), peer); err == nil {
		t.Fatal("HTTPScraper(302 redirect) = nil error, want error")
	}
	if hits := targetHits.Load(); hits != 0 {
		t.Fatalf("redirect target received %d hits, want 0 (SSRF redirect followed)", hits)
	}
}
