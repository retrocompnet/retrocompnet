package crdt

import (
	"cmp"
	"slices"
	"strconv"
	"strings"
	"sync"
)

// UnderlayAddr represents a single UDP underlay address (host + port) for
// direct peer-to-peer WireGuard transport.
type UnderlayAddr struct {
	Host string
	Port uint32
}

// Locator holds a node's mutable underlay location metadata replicated via
// Last-Write-Wins (LWW) CRDT semantics without advancing the global KeyTable
// epoch.
type Locator struct {
	NodeID        uint64
	SeqNum        uint64
	Underlays     []UnderlayAddr
	RelayRegion   string
	UpdatedAtUnix int64
}

func cloneLocator(loc Locator) Locator {
	out := loc
	if len(loc.Underlays) == 0 {
		out.Underlays = nil
	} else {
		out.Underlays = append([]UnderlayAddr(nil), loc.Underlays...)
	}
	return out
}

func canonicalUnderlaysString(underlays []UnderlayAddr) string {
	var b strings.Builder
	for i, u := range underlays {
		if i > 0 {
			b.WriteByte(',')
		}
		b.WriteString(u.Host)
		b.WriteByte(':')
		b.WriteString(strconv.FormatUint(uint64(u.Port), 10))
	}
	return b.String()
}

func compareUnderlaysSlice(a, b []UnderlayAddr) int {
	n := min(len(a), len(b))
	for i := range n {
		if c := cmp.Compare(a[i].Host, b[i].Host); c != 0 {
			return c
		}
		if c := cmp.Compare(a[i].Port, b[i].Port); c != 0 {
			return c
		}
	}
	return cmp.Compare(len(a), len(b))
}

// compareLocators establishes a strict total order on Locator values:
// higher SeqNum wins; on equal SeqNum, lexicographically higher canonical
// Underlays string wins; on equal canonical Underlays string, higher
// RelayRegion wins; then higher UpdatedAtUnix; with NodeID and elementwise
// Underlays comparison as final deterministic tiebreakers.
func compareLocators(a, b Locator) int {
	if c := cmp.Compare(a.SeqNum, b.SeqNum); c != 0 {
		return c
	}
	if c := cmp.Compare(canonicalUnderlaysString(a.Underlays), canonicalUnderlaysString(b.Underlays)); c != 0 {
		return c
	}
	if c := cmp.Compare(a.RelayRegion, b.RelayRegion); c != 0 {
		return c
	}
	if c := cmp.Compare(a.UpdatedAtUnix, b.UpdatedAtUnix); c != 0 {
		return c
	}
	if c := cmp.Compare(a.NodeID, b.NodeID); c != 0 {
		return c
	}
	return compareUnderlaysSlice(a.Underlays, b.Underlays)
}

// JoinLocators computes the deterministic least upper bound of a and b.
// Higher SeqNum wins; ties break on lexicographically higher canonical
// Underlays string, then RelayRegion, then UpdatedAtUnix. JoinLocators is
// strictly commutative, associative, and idempotent.
func JoinLocators(a, b Locator) Locator {
	if compareLocators(a, b) >= 0 {
		return cloneLocator(a)
	}
	return cloneLocator(b)
}

// LocatorLWWMap is a concurrency-safe Last-Write-Wins Map CRDT keyed by
// NodeID.
type LocatorLWWMap struct {
	mu      sync.RWMutex
	entries map[uint64]Locator
}

// NewLocatorLWWMap returns an empty LocatorLWWMap.
func NewLocatorLWWMap() *LocatorLWWMap {
	return &LocatorLWWMap{
		entries: make(map[uint64]Locator),
	}
}

// Upsert joins loc into the map for loc.NodeID. It returns true iff loc was
// newly inserted or strictly superseded the previous entry.
func (m *LocatorLWWMap) Upsert(loc Locator) bool {
	m.mu.Lock()
	defer m.mu.Unlock()

	if m.entries == nil {
		m.entries = make(map[uint64]Locator)
	}
	cur, exists := m.entries[loc.NodeID]
	if !exists {
		m.entries[loc.NodeID] = cloneLocator(loc)
		return true
	}
	if compareLocators(loc, cur) > 0 {
		m.entries[loc.NodeID] = cloneLocator(loc)
		return true
	}
	return false
}

// Merge joins all locators from other into m and returns the number of entries
// newly inserted or updated.
func (m *LocatorLWWMap) Merge(other *LocatorLWWMap) int {
	if other == nil {
		return 0
	}

	// Snapshot other before locking m to avoid lock-ordering deadlocks.
	incoming := other.Snapshot()

	m.mu.Lock()
	defer m.mu.Unlock()

	if m.entries == nil {
		m.entries = make(map[uint64]Locator, len(incoming))
	}
	updated := 0
	for _, loc := range incoming {
		cur, exists := m.entries[loc.NodeID]
		if !exists || compareLocators(loc, cur) > 0 {
			m.entries[loc.NodeID] = cloneLocator(loc)
			updated++
		}
	}
	return updated
}

// Get returns a defensive copy of the Locator stored for nodeID, if present.
func (m *LocatorLWWMap) Get(nodeID uint64) (Locator, bool) {
	if m == nil {
		return Locator{}, false
	}
	m.mu.RLock()
	defer m.mu.RUnlock()

	loc, ok := m.entries[nodeID]
	if !ok {
		return Locator{}, false
	}
	return cloneLocator(loc), true
}

// Snapshot returns defensive copies of all stored locators sorted by NodeID
// ascending.
func (m *LocatorLWWMap) Snapshot() []Locator {
	if m == nil {
		return nil
	}
	m.mu.RLock()
	out := make([]Locator, 0, len(m.entries))
	for _, loc := range m.entries {
		out = append(out, cloneLocator(loc))
	}
	m.mu.RUnlock()

	slices.SortFunc(out, func(a, b Locator) int {
		return cmp.Compare(a.NodeID, b.NodeID)
	})
	return out
}

// Len returns the number of nodes tracked in m.
func (m *LocatorLWWMap) Len() int {
	if m == nil {
		return 0
	}
	m.mu.RLock()
	defer m.mu.RUnlock()
	return len(m.entries)
}
