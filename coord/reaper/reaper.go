// Package reaper automates client IP allocation TTL evaluation and 30-day
// unresponsive-peer neglect revocation for the RCN Central Coordination Server.
package reaper

import (
	"context"
	"errors"
	"fmt"
	"io"
	"log/slog"
	"math/rand/v2"
	"net/http"
	"sync"
	"sync/atomic"
	"time"

	"retrocomp.network/coord/store"
	rcnpb "retrocomp.network/librcn-api"
	"retrocomp.network/pkg/crdt"
	"retrocomp.network/pkg/keytable"
)

const (
	// DefaultNeglectTTL is the 30-day continuous unreachability threshold after
	// which an enrolled peer is automatically revoked for neglect.
	DefaultNeglectTTL = 30 * 24 * time.Hour

	// DefaultInterval is the default delay between periodic reaper sweeps.
	DefaultInterval = time.Hour

	// DefaultEndpointMetricsPort is the default TCP port where enrolled
	// endpoints serve OpenMetrics telemetry at /metrics.
	DefaultEndpointMetricsPort = 80

	// DefaultMaxConcurrency is the default maximum number of peers scraped
	// concurrently during a single Reaper sweep.
	DefaultMaxConcurrency = 16

	defaultHTTPTimeout  = 10 * time.Second
	maxMetricsBodyBytes = 1 << 20
)

// ErrInvalidConfig is returned by New when required configuration fields are
// missing or invalid.
var ErrInvalidConfig = errors.New("reaper: invalid configuration")

// ScrapeFunc fetches and parses OpenMetrics telemetry from an enrolled peer.
type ScrapeFunc func(ctx context.Context, peer *rcnpb.PeerRecord) (*EndpointMetrics, error)

// HTTPScraper returns a ScrapeFunc that performs HTTP GET requests to
// http://<mgmt_ip>:<port>/metrics with a bounded 1 MiB response reader and
// parses the payload with ParseOpenMetrics. If client is nil, an http.Client
// with a 10-second timeout is used. If port is 0, DefaultEndpointMetricsPort
// (80) is used.
func HTTPScraper(client *http.Client, port int) ScrapeFunc {
	var httpClient http.Client
	if client != nil {
		httpClient = *client
	} else {
		httpClient.Timeout = defaultHTTPTimeout
	}
	httpClient.CheckRedirect = func(*http.Request, []*http.Request) error {
		return http.ErrUseLastResponse
	}
	if port == 0 {
		port = DefaultEndpointMetricsPort
	}
	return func(ctx context.Context, peer *rcnpb.PeerRecord) (*EndpointMetrics, error) {
		if port < 0 || port > 65535 {
			return nil, fmt.Errorf("reaper: invalid metrics port %d", port)
		}
		if peer == nil || peer.MgmtIp == nil {
			return nil, errors.New("reaper: peer has no management IP")
		}
		target := fmt.Sprintf("http://%s:%d/metrics", keytable.FormatIPv4(peer.MgmtIp.Address), port)
		req, err := http.NewRequestWithContext(ctx, http.MethodGet, target, nil)
		if err != nil {
			return nil, fmt.Errorf("reaper: build metrics request for node %d: %w", peer.NodeId, err)
		}

		resp, err := httpClient.Do(req)
		if err != nil {
			return nil, fmt.Errorf("reaper: scrape node %d (%s): %w", peer.NodeId, target, err)
		}
		defer func() {
			// Best-effort close on read-only HTTP response body.
			_ = resp.Body.Close()
		}()

		if resp.StatusCode != http.StatusOK {
			return nil, fmt.Errorf("reaper: scrape node %d (%s): unexpected status %d", peer.NodeId, target, resp.StatusCode)
		}

		body, err := io.ReadAll(io.LimitReader(resp.Body, maxMetricsBodyBytes))
		if err != nil {
			return nil, fmt.Errorf("reaper: read metrics body for node %d: %w", peer.NodeId, err)
		}
		return ParseOpenMetrics(string(body))
	}
}

// Config configures a Reaper.
type Config struct {
	// Store is the authoritative coordination Store (required).
	Store store.Store

	// Scrape fetches OpenMetrics telemetry for an enrolled peer.
	// When nil, defaults to HTTPScraper(nil, DefaultEndpointMetricsPort).
	Scrape ScrapeFunc

	// Interval is the delay between periodic sweeps in Run.
	// Zero defaults to DefaultInterval (1h).
	Interval time.Duration

	// NeglectTTL is the maximum duration an unreachable peer may remain active
	// before automatic revocation. Zero defaults to DefaultNeglectTTL (30d).
	NeglectTTL time.Duration

	// MaxConcurrency bounds the number of concurrent peer scrapes during a
	// sweep. Zero defaults to DefaultMaxConcurrency (16).
	MaxConcurrency int

	// ScrapeJitter optionally adds a uniform random delay in [0, ScrapeJitter)
	// before each peer scrape to smooth request bursts. Zero disables jitter.
	ScrapeJitter time.Duration

	// Now returns the current clock time. When nil, defaults to time.Now.
	Now func() time.Time

	// Logger optionally receives structured logs. When nil, logs are discarded.
	Logger *slog.Logger
}

// SweepResult summarizes the outcome of a single Reaper.SweepOnce execution.
type SweepResult struct {
	PeersScraped           int
	PeersAlive             int
	NeglectRevoked         []uint64
	AllocationsEvaluated   int
	AllocationsPromoted    int
	AllocationsDemoted     int
	AllocationsDeallocated []uint32
}

// Stats holds cumulative atomic activity counters for a Reaper.
type Stats struct {
	Sweeps                 uint64
	NeglectRevocations     uint64
	AllocationsEvaluated   uint64
	AllocationsDeallocated uint64
}

// Reaper periodically scrapes active endpoints to drive client IP allocation
// TTL transitions and revoke peers that remain unreachable strictly past
// NeglectTTL. A Reaper is safe for concurrent use.
type Reaper struct {
	store          store.Store
	scrape         ScrapeFunc
	interval       time.Duration
	neglectTTL     time.Duration
	maxConcurrency int
	scrapeJitter   time.Duration
	now            func() time.Time
	logger         *slog.Logger

	sweepMu  sync.Mutex
	liveness *crdt.LivenessMaxReg

	sweeps                 atomic.Uint64
	neglectRevocations     atomic.Uint64
	allocationsEvaluated   atomic.Uint64
	allocationsDeallocated atomic.Uint64
}

// New validates cfg and returns an initialized Reaper.
func New(cfg Config) (*Reaper, error) {
	if cfg.Store == nil {
		return nil, fmt.Errorf("%w: store is required", ErrInvalidConfig)
	}
	if cfg.Interval < 0 {
		return nil, fmt.Errorf("%w: interval must be non-negative", ErrInvalidConfig)
	}
	if cfg.NeglectTTL < 0 {
		return nil, fmt.Errorf("%w: neglect TTL must be non-negative", ErrInvalidConfig)
	}
	if cfg.MaxConcurrency < 0 {
		return nil, fmt.Errorf("%w: max concurrency must be non-negative", ErrInvalidConfig)
	}
	if cfg.ScrapeJitter < 0 {
		return nil, fmt.Errorf("%w: scrape jitter must be non-negative", ErrInvalidConfig)
	}

	interval := cfg.Interval
	if interval == 0 {
		interval = DefaultInterval
	}
	neglectTTL := cfg.NeglectTTL
	if neglectTTL == 0 {
		neglectTTL = DefaultNeglectTTL
	}
	maxConcurrency := cfg.MaxConcurrency
	if maxConcurrency == 0 {
		maxConcurrency = DefaultMaxConcurrency
	}
	scrape := cfg.Scrape
	if scrape == nil {
		scrape = HTTPScraper(nil, DefaultEndpointMetricsPort)
	}
	nowFn := cfg.Now
	if nowFn == nil {
		nowFn = time.Now
	}
	logger := cfg.Logger
	if logger == nil {
		logger = slog.New(slog.NewTextHandler(io.Discard, nil))
	}

	return &Reaper{
		store:          cfg.Store,
		scrape:         scrape,
		interval:       interval,
		neglectTTL:     neglectTTL,
		maxConcurrency: maxConcurrency,
		scrapeJitter:   cfg.ScrapeJitter,
		now:            nowFn,
		logger:         logger,
		liveness:       crdt.NewLivenessMaxReg(),
	}, nil
}

// SweepOnce performs a single evaluation pass over all currently enrolled peers:
//   - Prunes last-seen tracking for already-removed peers and initializes
//     first-observed peers to now so freshly enrolled peers receive a full
//     NeglectTTL grace window.
//   - Scrapes each peer: alive peers update last-seen and have any due client
//     IP allocations evaluated via Store.EvaluateAllocationTTL; unreachable or
//     down peers strictly past NeglectTTL are revoked via Store.RevokeNode.
func (r *Reaper) SweepOnce(ctx context.Context) (SweepResult, error) {
	if err := ctx.Err(); err != nil {
		return SweepResult{}, err
	}

	r.sweepMu.Lock()
	defer r.sweepMu.Unlock()

	if err := ctx.Err(); err != nil {
		return SweepResult{}, err
	}

	now := r.now().UTC()
	peers, err := r.store.ListPeers()
	if err != nil {
		return SweepResult{}, fmt.Errorf("reaper: list peers: %w", err)
	}

	activeIDs := make(map[uint64]bool, len(peers))
	validPeers := make([]*rcnpb.PeerRecord, 0, len(peers))
	for _, peer := range peers {
		if peer == nil {
			continue
		}
		validPeers = append(validPeers, peer)
		activeIDs[peer.NodeId] = true
		if _, seen := r.liveness.LastSeen(peer.NodeId); !seen {
			r.liveness.Observe(peer.NodeId, now)
		}
	}
	r.liveness.PruneExcept(activeIDs)

	type scrapeOutcome struct {
		peer    *rcnpb.PeerRecord
		scraped bool
		metrics *EndpointMetrics
		err     error
	}
	outcomes := make([]scrapeOutcome, len(validPeers))

	workers := min(r.maxConcurrency, len(validPeers))
	if workers > 0 {
		jobs := make(chan int, len(validPeers))
		for i := range validPeers {
			jobs <- i
		}
		close(jobs)

		var wg sync.WaitGroup
		wg.Add(workers)
		for range workers {
			go func() {
				defer wg.Done()
				for idx := range jobs {
					if ctx.Err() != nil {
						return
					}
					if r.scrapeJitter > 0 {
						delay := time.Duration(rand.Int64N(int64(r.scrapeJitter)))
						if delay > 0 && !sleepContext(ctx, delay) {
							return
						}
					}
					peer := validPeers[idx]
					metrics, scrapeErr := r.scrape(ctx, peer)
					outcomes[idx] = scrapeOutcome{
						peer:    peer,
						scraped: true,
						metrics: metrics,
						err:     scrapeErr,
					}
				}
			}()
		}
		wg.Wait()
	}

	var (
		res  SweepResult
		errs []error
	)
	if err := ctx.Err(); err != nil {
		// Context cancellation is a local shutdown signal, not peer neglect.
		return res, err
	}

	for _, out := range outcomes {
		if !out.scraped {
			continue
		}
		if err := ctx.Err(); err != nil {
			return res, err
		}

		peer := out.peer
		res.PeersScraped++
		if out.err == nil && out.metrics != nil && out.metrics.Up {
			r.liveness.Observe(peer.NodeId, now)
			res.PeersAlive++

			if evalErr := r.evaluatePeerAllocations(peer.NodeId, now, out.metrics, activeIDs, &res); evalErr != nil {
				errs = append(errs, evalErr)
			}
			continue
		}

		last, ok := r.liveness.LastSeen(peer.NodeId)
		if !ok {
			r.liveness.Observe(peer.NodeId, now)
			continue
		}
		elapsed := now.Sub(last)
		if elapsed > r.neglectTTL {
			if _, revErr := r.store.RevokeNode(peer.NodeId); revErr != nil {
				if errors.Is(revErr, store.ErrNodeNotFound) {
					delete(activeIDs, peer.NodeId)
					r.liveness.PruneExcept(activeIDs)
					continue
				}
				errs = append(errs, fmt.Errorf("reaper: revoke neglected node %d: %w", peer.NodeId, revErr))
				continue
			}
			delete(activeIDs, peer.NodeId)
			r.liveness.PruneExcept(activeIDs)
			res.NeglectRevoked = append(res.NeglectRevoked, peer.NodeId)
			r.neglectRevocations.Add(1)
			r.logger.Info("revoked neglected peer",
				"node_id", peer.NodeId,
				"unreachable_for", elapsed,
				"neglect_ttl", r.neglectTTL,
			)
		}
	}

	r.sweeps.Add(1)
	return res, errors.Join(errs...)
}

func sleepContext(ctx context.Context, d time.Duration) bool {
	timer := time.NewTimer(d)
	defer timer.Stop()
	select {
	case <-ctx.Done():
		return false
	case <-timer.C:
		return true
	}
}

func (r *Reaper) evaluatePeerAllocations(nodeID uint64, now time.Time, metrics *EndpointMetrics, activeIDs map[uint64]bool, res *SweepResult) error {
	allocs, err := r.store.ListAllocations(nodeID)
	if err != nil {
		if errors.Is(err, store.ErrNodeNotFound) {
			delete(activeIDs, nodeID)
			r.liveness.PruneExcept(activeIDs)
			return nil
		}
		return fmt.Errorf("reaper: list allocations for node %d: %w", nodeID, err)
	}

	var errs []error
	for _, alloc := range allocs {
		bucketIdx := alloc.BucketIdx
		if bucketIdx < 0 {
			bucketIdx = 0
		} else if bucketIdx > keytable.MaxTTLBucketIdx {
			bucketIdx = keytable.MaxTTLBucketIdx
		}
		dueAfter := time.Duration(keytable.TTLBuckets[bucketIdx]) * 24 * time.Hour
		if now.Sub(alloc.LastEvaluatedAt) < dueAfter {
			continue
		}

		sample := metrics.Allocations[alloc.Address]
		deallocated, nextIdx, _, evalErr := r.store.EvaluateAllocationTTL(
			alloc.Address,
			sample.RxPackets,
			sample.PingsOK,
			sample.PingsTotal,
		)
		if evalErr != nil {
			if errors.Is(evalErr, store.ErrAllocationNotFound) {
				continue
			}
			errs = append(errs, fmt.Errorf("reaper: evaluate allocation %s: %w", keytable.FormatIPv4(alloc.Address), evalErr))
			continue
		}

		res.AllocationsEvaluated++
		r.allocationsEvaluated.Add(1)
		if deallocated {
			res.AllocationsDeallocated = append(res.AllocationsDeallocated, alloc.Address)
			r.allocationsDeallocated.Add(1)
		} else if nextIdx > alloc.BucketIdx {
			res.AllocationsPromoted++
		} else if nextIdx < alloc.BucketIdx {
			res.AllocationsDemoted++
		}
	}
	return errors.Join(errs...)
}

// Run executes an initial SweepOnce and then runs periodic sweeps at the
// configured Interval until ctx is canceled, returning ctx.Err().
func (r *Reaper) Run(ctx context.Context) error {
	if err := ctx.Err(); err != nil {
		return err
	}

	r.runLoggedSweep(ctx)

	ticker := time.NewTicker(r.interval)
	defer ticker.Stop()

	for {
		select {
		case <-ctx.Done():
			return ctx.Err()
		case <-ticker.C:
			r.runLoggedSweep(ctx)
		}
	}
}

func (r *Reaper) runLoggedSweep(ctx context.Context) {
	res, err := r.SweepOnce(ctx)
	if err != nil {
		if ctx.Err() != nil {
			return
		}
		r.logger.Error("reaper sweep completed with errors", "err", err)
		return
	}
	r.logger.Info("reaper sweep completed",
		"peers_scraped", res.PeersScraped,
		"peers_alive", res.PeersAlive,
		"neglect_revoked", len(res.NeglectRevoked),
		"allocations_evaluated", res.AllocationsEvaluated,
		"allocations_promoted", res.AllocationsPromoted,
		"allocations_demoted", res.AllocationsDemoted,
		"allocations_deallocated", len(res.AllocationsDeallocated),
	)
}

// Liveness returns the Reaper's concurrency-safe LivenessMaxReg CRDT.
func (r *Reaper) Liveness() *crdt.LivenessMaxReg {
	return r.liveness
}

// MergeLiveness merges liveness observations from another HA Reaper observer
// using pointwise max-register semantics so a partitioned observer never
// falsely revokes a peer seen alive by another observer.
func (r *Reaper) MergeLiveness(other *crdt.LivenessMaxReg) {
	r.liveness.Merge(other)
}

// Stats returns a snapshot of the Reaper's cumulative activity counters.
func (r *Reaper) Stats() Stats {
	return Stats{
		Sweeps:                 r.sweeps.Load(),
		NeglectRevocations:     r.neglectRevocations.Load(),
		AllocationsEvaluated:   r.allocationsEvaluated.Load(),
		AllocationsDeallocated: r.allocationsDeallocated.Load(),
	}
}
