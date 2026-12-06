package crdt

import (
	"sync"
	"time"
)

// LivenessMaxReg is a concurrency-safe per-node Max-Register CRDT tracking the
// latest observed liveness timestamp for each peer. Merging two observers takes
// the pointwise maximum timestamp so HA observers never trigger false neglect
// revocations due to one-sided network partitions.
type LivenessMaxReg struct {
	mu      sync.RWMutex
	entries map[uint64]time.Time
}

// NewLivenessMaxReg returns an empty LivenessMaxReg.
func NewLivenessMaxReg() *LivenessMaxReg {
	return &LivenessMaxReg{
		entries: make(map[uint64]time.Time),
	}
}

func normalizeTime(ts time.Time) time.Time {
	// Strip monotonic clock readings so timestamps compare identically across
	// processes and after serialization.
	return ts.UTC().Round(0)
}

// Observe records that nodeID was observed alive at ts, retaining the maximum
// timestamp ever observed for nodeID.
func (r *LivenessMaxReg) Observe(nodeID uint64, ts time.Time) {
	norm := normalizeTime(ts)

	r.mu.Lock()
	defer r.mu.Unlock()

	if r.entries == nil {
		r.entries = make(map[uint64]time.Time)
	}
	cur, exists := r.entries[nodeID]
	if !exists || norm.After(cur) {
		r.entries[nodeID] = norm
	}
}

// Merge takes the pointwise maximum of r and other for every observed node.
func (r *LivenessMaxReg) Merge(other *LivenessMaxReg) {
	if other == nil {
		return
	}

	// Snapshot other before locking r to avoid lock-ordering deadlocks.
	incoming := other.Snapshot()

	r.mu.Lock()
	defer r.mu.Unlock()

	if r.entries == nil {
		r.entries = make(map[uint64]time.Time, len(incoming))
	}
	for nodeID, ts := range incoming {
		cur, exists := r.entries[nodeID]
		if !exists || ts.After(cur) {
			r.entries[nodeID] = ts
		}
	}
}

// LastSeen returns the highest observed liveness timestamp for nodeID.
func (r *LivenessMaxReg) LastSeen(nodeID uint64) (time.Time, bool) {
	if r == nil {
		return time.Time{}, false
	}
	r.mu.RLock()
	defer r.mu.RUnlock()

	ts, ok := r.entries[nodeID]
	return ts, ok
}

// PruneExcept removes all nodes not marked true in active.
func (r *LivenessMaxReg) PruneExcept(active map[uint64]bool) {
	r.mu.Lock()
	defer r.mu.Unlock()

	for nodeID := range r.entries {
		if !active[nodeID] {
			delete(r.entries, nodeID)
		}
	}
}

// Snapshot returns a defensive copy of all tracked liveness timestamps.
func (r *LivenessMaxReg) Snapshot() map[uint64]time.Time {
	if r == nil {
		return nil
	}
	r.mu.RLock()
	defer r.mu.RUnlock()

	out := make(map[uint64]time.Time, len(r.entries))
	for nodeID, ts := range r.entries {
		out[nodeID] = ts
	}
	return out
}
