package dns

import (
	"cmp"
	"context"
	"crypto/rand"
	"encoding/binary"
	"errors"
	"fmt"
	"net"
	"net/netip"
	"slices"
	"strconv"
	"strings"
	"sync"
	"sync/atomic"
	"time"

	"retrocomp.network/pkg/keytable"
)

const (
	// DefaultForwardTimeout is the default UDP forwarding timeout for delegated
	// and upstream queries so offline endpoints fail fast with SERVFAIL.
	DefaultForwardTimeout = 2 * time.Second

	// DefaultMaxUDPPayload is the RFC 1035 Section 4.2.1 standard UDP payload limit.
	DefaultMaxUDPPayload = 512

	// DefaultServiceTTL is the default TTL (in seconds) for built-in RCN records.
	DefaultServiceTTL uint32 = 60

	// CentralRCNZone is the internal authoritative zone for RCN services.
	CentralRCNZone = "i.retrocomp.network."

	serveReadDeadline              = 50 * time.Millisecond
	maxConcurrentQueries           = 128
	maxConcurrentDelegatedForwards = 24
	maxConcurrentForwardsPerTarget = 8
	maxConcurrentUpstreamForwards  = 16
	udpReadBufferSize              = 4096
)

// Sentinel errors returned by the DNS server and client.
var (
	ErrNilConn           = errors.New("dns: packet connection is required")
	ErrNotAQuery         = errors.New("dns: packet is a response, not a query")
	ErrResponseMismatch  = errors.New("dns: response ID or QR flag mismatch")
	ErrTruncatedResponse = errors.New("dns: truncated UDP response")
	ErrUnexpectedForward = errors.New("dns: invalid forwarded response")
	ErrForwardBusy       = errors.New("dns: forwarding concurrency limit reached")
	ErrDelegationChanged = errors.New("dns: delegation changed while query was in flight")
)

// Delegation describes a delegated child DNS zone (for example,
// bob.user.i.retrocomp.network. delegated to Bob's Endpoint DNS server).
type Delegation struct {
	Zone           string
	NameserverAddr string
	NameserverHost string
	GlueIP         uint32

	generation uint64
}

// ZoneStore is a concurrency-safe in-memory authoritative DNS zone store with
// longest-suffix child zone delegation lookup.
type ZoneStore struct {
	mu          sync.RWMutex
	records     map[string]map[uint16][]Record
	delegations map[string]Delegation
	authZones   map[string]struct{}
	nextDelGen  uint64
}

// NewZoneStore returns an initialized ZoneStore optionally marked authoritative
// for authoritativeZones.
func NewZoneStore(authoritativeZones ...string) *ZoneStore {
	z := &ZoneStore{
		records:     make(map[string]map[uint16][]Record),
		delegations: make(map[string]Delegation),
		authZones:   make(map[string]struct{}, len(authoritativeZones)),
	}
	for _, zone := range authoritativeZones {
		if norm := NormalizeName(zone); norm != "" {
			z.authZones[norm] = struct{}{}
		}
	}
	return z
}

// SetAuthoritativeZone sets zone as the locally authoritative zone suffix,
// replacing any previously configured authoritative zones so renaming a zone
// does not leave stale suffixes blackholing upstream queries.
func (z *ZoneStore) SetAuthoritativeZone(zone string) {
	z.ReplaceAuthoritativeZone(zone)
}

// ReplaceAuthoritativeZone atomically replaces all configured authoritative
// zone suffixes with zone so missing names beneath it return authoritative
// NXDOMAIN instead of forwarding upstream.
func (z *ZoneStore) ReplaceAuthoritativeZone(zone string) {
	norm := NormalizeName(zone)
	if norm == "" {
		return
	}
	z.mu.Lock()
	z.ensureMapsLocked()
	z.authZones = map[string]struct{}{norm: {}}
	z.mu.Unlock()
}

// FindAuthZone finds the longest-suffix locally authoritative zone matching
// name on label boundaries.
func (z *ZoneStore) FindAuthZone(name string) (string, bool) {
	if z == nil {
		return "", false
	}
	norm := NormalizeName(name)
	if norm == "" {
		return "", false
	}
	z.mu.RLock()
	defer z.mu.RUnlock()
	return z.findAuthZoneLocked(norm)
}

// IsAuthoritative reports whether qname falls within any configured
// authoritative zone suffix.
func (z *ZoneStore) IsAuthoritative(qname string) bool {
	_, ok := z.FindAuthZone(qname)
	return ok
}

// HasLocalRecord reports whether z holds any local resource record for name.
func (z *ZoneStore) HasLocalRecord(name string) bool {
	if z == nil {
		return false
	}
	norm := NormalizeName(name)
	if norm == "" {
		return false
	}
	z.mu.RLock()
	defer z.mu.RUnlock()
	return z.hasLocalRecordLocked(norm)
}

// IsLocalOrDelegated reports whether qname has a local resource record or falls
// within any configured locally authoritative zone suffix or child zone
// delegation.
func (z *ZoneStore) IsLocalOrDelegated(qname string) bool {
	if z == nil {
		return false
	}
	norm := NormalizeName(qname)
	if norm == "" {
		return false
	}
	z.mu.RLock()
	defer z.mu.RUnlock()
	return z.isLocalOrDelegatedLocked(norm)
}

func (z *ZoneStore) isLocalOrDelegatedLocked(norm string) bool {
	if norm == "" {
		return false
	}
	if z.hasLocalRecordLocked(norm) {
		return true
	}
	if len(z.authZones) == 0 && len(z.delegations) == 0 {
		return false
	}
	for candidate := norm; candidate != ""; candidate = parentDomain(candidate) {
		if _, ok := z.authZones[candidate]; ok {
			return true
		}
		if _, ok := z.delegations[candidate]; ok {
			return true
		}
		if candidate == "." {
			break
		}
	}
	return false
}

// SetRecords sets the authoritative records for (name, rtype). Passing an empty
// slice removes records for that (name, rtype) pair.
func (z *ZoneStore) SetRecords(name string, rtype uint16, records []Record) {
	norm := NormalizeName(name)
	if norm == "" {
		return
	}

	z.mu.Lock()
	defer z.mu.Unlock()
	z.ensureMapsLocked()

	if len(records) == 0 {
		if byType, ok := z.records[norm]; ok {
			delete(byType, rtype)
			if len(byType) == 0 {
				delete(z.records, norm)
			}
		}
		return
	}

	cloned := make([]Record, 0, len(records))
	for _, rec := range records {
		c := cloneRecord(rec)
		c.Name = norm
		c.Type = rtype
		if c.Class == 0 {
			c.Class = ClassIN
		}
		cloned = append(cloned, c)
	}
	if z.records[norm] == nil {
		z.records[norm] = make(map[uint16][]Record)
	}
	z.records[norm][rtype] = cloned
}

// ReplaceAllRecords atomically replaces all stored resource records with
// records while preserving delegations and authoritative zone suffixes.
func (z *ZoneStore) ReplaceAllRecords(records []Record) {
	next := make(map[string]map[uint16][]Record)
	for _, rec := range records {
		norm := NormalizeName(rec.Name)
		if norm == "" {
			continue
		}
		c := cloneRecord(rec)
		c.Name = norm
		if c.Class == 0 {
			c.Class = ClassIN
		}
		if next[norm] == nil {
			next[norm] = make(map[uint16][]Record)
		}
		next[norm][c.Type] = append(next[norm][c.Type], c)
	}

	z.mu.Lock()
	z.records = next
	z.mu.Unlock()
}

// SetDelegation adds or updates a child zone delegation.
func (z *ZoneStore) SetDelegation(d Delegation) {
	normZone := NormalizeName(d.Zone)
	if normZone == "" {
		return
	}
	d.Zone = normZone
	d.NameserverHost = NormalizeName(d.NameserverHost)

	z.mu.Lock()
	z.ensureMapsLocked()
	z.nextDelGen++
	d.generation = z.nextDelGen
	z.delegations[normZone] = d
	z.mu.Unlock()
}

// RemoveDelegation removes any delegation for zone.
func (z *ZoneStore) RemoveDelegation(zone string) {
	normZone := NormalizeName(zone)
	if normZone == "" {
		return
	}
	z.mu.Lock()
	delete(z.delegations, normZone)
	z.mu.Unlock()
}

// ReplaceDelegations atomically replaces all child zone delegations under a
// single write lock while preserving authoritative records and zone suffixes.
func (z *ZoneStore) ReplaceDelegations(delegations []Delegation) {
	normalized := make([]Delegation, 0, len(delegations))
	for _, d := range delegations {
		normZone := NormalizeName(d.Zone)
		if normZone == "" {
			continue
		}
		d.Zone = normZone
		d.NameserverHost = NormalizeName(d.NameserverHost)
		normalized = append(normalized, d)
	}

	next := make(map[string]Delegation, len(normalized))
	z.mu.Lock()
	for _, d := range normalized {
		z.nextDelGen++
		d.generation = z.nextDelGen
		next[d.Zone] = d
	}
	z.delegations = next
	z.mu.Unlock()
}

// ListDelegations returns all configured child zone delegations sorted
// deterministically by Zone ascending.
func (z *ZoneStore) ListDelegations() []Delegation {
	z.mu.RLock()
	defer z.mu.RUnlock()

	if len(z.delegations) == 0 {
		return nil
	}
	out := make([]Delegation, 0, len(z.delegations))
	for _, d := range z.delegations {
		d.generation = 0
		out = append(out, d)
	}
	slices.SortFunc(out, func(a, b Delegation) int {
		return cmp.Compare(a.Zone, b.Zone)
	})
	return out
}

// Lookup returns cloned records matching (name, rtype) and whether name exists
// in the store for any record type (allowing callers to distinguish NODATA from
// NXDOMAIN).
func (z *ZoneStore) Lookup(name string, rtype uint16) ([]Record, bool) {
	norm := NormalizeName(name)
	if norm == "" {
		return nil, false
	}

	z.mu.RLock()
	defer z.mu.RUnlock()

	return z.lookupLocked(norm, rtype, ClassANY)
}

// FindDelegation finds the longest-suffix child zone delegation matching qname
// on label boundaries.
func (z *ZoneStore) FindDelegation(qname string) (Delegation, bool) {
	if z == nil {
		return Delegation{}, false
	}
	norm := NormalizeName(qname)
	if norm == "" {
		return Delegation{}, false
	}

	z.mu.RLock()
	defer z.mu.RUnlock()

	del, ok := z.findDelegationLocked(norm)
	if !ok {
		return Delegation{}, false
	}
	del.generation = 0
	return del, true
}

type routeDecision struct {
	records       []Record
	foundLocal    bool
	delegation    Delegation
	delegated     bool
	isAuth        bool
	hasDescendant bool
}

// routeQuery atomically evaluates local records, longest matching authoritative
// zone, and longest matching child zone delegation under a single read lock.
func (z *ZoneStore) routeQuery(qname string, qtype, qclass uint16) routeDecision {
	if z == nil {
		return routeDecision{}
	}
	norm := NormalizeName(qname)
	if norm == "" {
		return routeDecision{}
	}

	z.mu.RLock()
	defer z.mu.RUnlock()

	if z.hasLocalRecordLocked(norm) {
		recs, _ := z.lookupLocked(norm, qtype, qclass)
		return routeDecision{
			records:    recs,
			foundLocal: true,
			isAuth:     true,
		}
	}

	authZone, isAuth := z.findAuthZoneLocked(norm)
	if del, ok := z.findDelegationLocked(norm); ok && (!isAuth || len(authZone) <= len(del.Zone)) {
		return routeDecision{
			delegation: del,
			delegated:  true,
			isAuth:     isAuth,
		}
	}

	hasDescendant := z.hasDescendantLocked(norm)
	if isAuth && hasDescendant {
		return routeDecision{
			foundLocal:    true,
			isAuth:        true,
			hasDescendant: true,
		}
	}

	return routeDecision{
		isAuth:        isAuth,
		hasDescendant: hasDescendant,
	}
}

// filterDelegatedResponse atomically re-verifies delegation ownership for qname,
// rejects RFC 8020 ancestor NXDOMAIN poisoning, and bailiwick-filters all three
// RR sections under a single read lock.
func (z *ZoneStore) filterDelegatedResponse(resp *Message, qname string, rcode uint8, bailiwickZone, queriedAddr string, queriedGen uint64) error {
	if z == nil || resp == nil {
		return ErrDelegationChanged
	}
	normQName := NormalizeName(qname)
	normZone := NormalizeName(bailiwickZone)
	if normQName == "" || normZone == "" || queriedAddr == "" || queriedGen == 0 {
		return ErrDelegationChanged
	}

	z.mu.RLock()
	defer z.mu.RUnlock()

	if !z.delegationOwnsNameLocked(normQName, normZone, queriedAddr, queriedGen) {
		return ErrDelegationChanged
	}
	if rcode == RcodeNXDomain && z.hasDescendantLocked(normQName) {
		return ErrUnexpectedForward
	}

	resp.Answers = z.filterBailiwickLocked(resp.Answers, normZone, queriedAddr, queriedGen)
	resp.Authorities = z.filterBailiwickLocked(resp.Authorities, normZone, queriedAddr, queriedGen)
	resp.Additionals = z.filterBailiwickLocked(resp.Additionals, normZone, queriedAddr, queriedGen)
	return nil
}

// filterUpstreamResponse atomically verifies that qname is still neither
// locally owned nor delegated, rejects RFC 8020 ancestor NXDOMAIN poisoning,
// and filters all three RR sections under a single read lock.
func (z *ZoneStore) filterUpstreamResponse(qname string, rcode uint8, answers, authorities, additionals []Record) ([]Record, []Record, []Record, error) {
	normQName := NormalizeName(qname)
	if normQName == "" {
		return nil, nil, nil, ErrDelegationChanged
	}
	if z == nil {
		return z.filterUpstreamRecordsLocked(answers),
			z.filterUpstreamRecordsLocked(authorities),
			z.filterUpstreamRecordsLocked(additionals),
			nil
	}

	z.mu.RLock()
	defer z.mu.RUnlock()

	if z.isLocalOrDelegatedLocked(normQName) {
		return nil, nil, nil, ErrDelegationChanged
	}
	if rcode == RcodeNXDomain && z.hasDescendantLocked(normQName) {
		return nil, nil, nil, ErrUnexpectedForward
	}

	return z.filterUpstreamRecordsLocked(answers),
		z.filterUpstreamRecordsLocked(authorities),
		z.filterUpstreamRecordsLocked(additionals),
		nil
}

func (z *ZoneStore) filterUpstreamRecordsLocked(records []Record) []Record {
	if len(records) == 0 {
		return nil
	}
	var out []Record
	for _, rec := range records {
		rrName := NormalizeName(rec.Name)
		if rrName == "" || (z != nil && (z.isLocalOrDelegatedLocked(rrName) || (rec.Type == TypeDNAME && z.hasDescendantLocked(rrName)))) {
			continue
		}
		out = append(out, rec)
	}
	return out
}

func (z *ZoneStore) filterBailiwickLocked(records []Record, normZone, queriedAddr string, queriedGen uint64) []Record {
	if len(records) == 0 {
		return nil
	}
	var out []Record
	for _, rec := range records {
		rrName := NormalizeName(rec.Name)
		if !z.delegationOwnsNameLocked(rrName, normZone, queriedAddr, queriedGen) {
			continue
		}
		if rec.Type == TypeDNAME && z != nil && z.hasDescendantLocked(rrName) {
			continue
		}
		out = append(out, rec)
	}
	return out
}

func (z *ZoneStore) delegationOwnsNameLocked(normName, normZone, queriedAddr string, queriedGen uint64) bool {
	if normName == "" || !isInBailiwick(normName, normZone) {
		return false
	}
	if z.hasLocalRecordLocked(normName) {
		return false
	}
	if authZone, hasAuth := z.findAuthZoneLocked(normName); hasAuth && len(authZone) > len(normZone) {
		return false
	}
	del, ok := z.findDelegationLocked(normName)
	return ok && del.Zone == normZone && del.NameserverAddr == queriedAddr && del.generation == queriedGen
}

func (z *ZoneStore) hasLocalRecordLocked(norm string) bool {
	byType, ok := z.records[norm]
	return ok && len(byType) > 0
}

func (z *ZoneStore) hasDescendantLocked(norm string) bool {
	if norm == "" {
		return false
	}
	suffix := "." + norm
	for k, byType := range z.records {
		if k == "" || len(byType) == 0 {
			continue
		}
		if norm == "." {
			if k != "." {
				return true
			}
		} else if strings.HasSuffix(k, suffix) {
			return true
		}
	}
	for k := range z.delegations {
		if k == "" {
			continue
		}
		if norm == "." {
			if k != "." {
				return true
			}
		} else if strings.HasSuffix(k, suffix) {
			return true
		}
	}
	for k := range z.authZones {
		if k == "" {
			continue
		}
		if norm == "." {
			if k != "." {
				return true
			}
		} else if strings.HasSuffix(k, suffix) {
			return true
		}
	}
	return false
}

func recordMatchesClass(rec Record, qclass uint16) bool {
	if qclass == ClassANY {
		return true
	}
	recClass := rec.Class
	if recClass == 0 {
		recClass = ClassIN
	}
	return recClass == qclass
}

func (z *ZoneStore) lookupLocked(norm string, rtype, qclass uint16) ([]Record, bool) {
	byType, ok := z.records[norm]
	if !ok || len(byType) == 0 {
		return nil, false
	}

	if rtype == TypeANY {
		var out []Record
		for _, recs := range byType {
			for _, rec := range recs {
				if recordMatchesClass(rec, qclass) {
					out = append(out, cloneRecord(rec))
				}
			}
		}
		return out, true
	}

	recs := byType[rtype]
	if len(recs) == 0 {
		return nil, true
	}
	var out []Record
	for _, rec := range recs {
		if recordMatchesClass(rec, qclass) {
			out = append(out, cloneRecord(rec))
		}
	}
	return out, true
}

func (z *ZoneStore) findAuthZoneLocked(norm string) (string, bool) {
	if len(z.authZones) == 0 {
		return "", false
	}
	for candidate := norm; candidate != ""; candidate = parentDomain(candidate) {
		if _, ok := z.authZones[candidate]; ok {
			return candidate, true
		}
		if candidate == "." {
			break
		}
	}
	return "", false
}

func (z *ZoneStore) findDelegationLocked(norm string) (Delegation, bool) {
	if len(z.delegations) == 0 {
		return Delegation{}, false
	}
	for candidate := norm; candidate != ""; candidate = parentDomain(candidate) {
		if del, ok := z.delegations[candidate]; ok {
			return del, true
		}
		if candidate == "." {
			break
		}
	}
	return Delegation{}, false
}

func (z *ZoneStore) ensureMapsLocked() {
	if z.records == nil {
		z.records = make(map[string]map[uint16][]Record)
	}
	if z.delegations == nil {
		z.delegations = make(map[string]Delegation)
	}
	if z.authZones == nil {
		z.authZones = make(map[string]struct{})
	}
}

func cloneRecord(r Record) Record {
	out := r
	if len(r.RData) > 0 {
		out.RData = make([]byte, len(r.RData))
		copy(out.RData, r.RData)
	} else {
		out.RData = nil
	}
	return out
}

func parentDomain(norm string) string {
	if norm == "" || norm == "." {
		return ""
	}
	idx := strings.IndexByte(norm, '.')
	if idx < 0 || idx == len(norm)-1 {
		return "."
	}
	return norm[idx+1:]
}

// NewCentralRCNZone constructs a ZoneStore pre-populated with fixed RCN
// internal service records under i.retrocomp.network. from pkg/keytable.
func NewCentralRCNZone() *ZoneStore {
	z := NewZoneStore(CentralRCNZone)
	z.SetRecords(CentralRCNZone, TypeNS, []Record{
		NSRecord(CentralRCNZone, DefaultServiceTTL, "ns.svc.i.retrocomp.network."),
	})
	z.SetRecords("ns.svc.i.retrocomp.network.", TypeA, []Record{
		ARecord("ns.svc.i.retrocomp.network.", DefaultServiceTTL, keytable.DNSServerIP),
	})
	z.SetRecords("mgmt.svc.i.retrocomp.network.", TypeA, []Record{
		ARecord("mgmt.svc.i.retrocomp.network.", DefaultServiceTTL, keytable.RPCServerIP),
	})
	z.SetRecords("coord.svc.i.retrocomp.network.", TypeA, []Record{
		ARecord("coord.svc.i.retrocomp.network.", DefaultServiceTTL, keytable.RPCServerIP),
	})
	return z
}

// Config configures a DNS Server.
type Config struct {
	// Zone holds local authoritative records and child delegations. If nil, an
	// empty ZoneStore is created.
	Zone *ZoneStore

	// UpstreamAddr optionally specifies a UDP upstream DNS server (host:port)
	// for forwarding non-local, non-authoritative queries.
	UpstreamAddr string

	// ForwardTimeout bounds UDP waits when forwarding to delegated endpoints or
	// UpstreamAddr. Non-positive values default to DefaultForwardTimeout (2s).
	ForwardTimeout time.Duration

	// MaxUDPPayload caps encoded UDP response size. Non-positive values default
	// to DefaultMaxUDPPayload (512 bytes).
	MaxUDPPayload int
}

// Stats is a point-in-time snapshot of DNS server query counters.
type Stats struct {
	Queries              uint64
	AuthoritativeAnswers uint64
	DelegatedForwards    uint64
	DelegationFailures   uint64
	UpstreamForwards     uint64
	NXDomains            uint64
	FormErrors           uint64
	DroppedBusy          uint64
}

// Server serves authoritative, delegated, and forwarded DNS queries over UDP.
type Server struct {
	zone             *ZoneStore
	upstreamAddr     string
	forwardTimeout   time.Duration
	maxUDPPayload    int
	delegatedSem     chan struct{}
	upstreamSem      chan struct{}
	forwardMu        sync.Mutex
	inFlightByTarget map[string]int

	queries              atomic.Uint64
	authoritativeAnswers atomic.Uint64
	delegatedForwards    atomic.Uint64
	delegationFailures   atomic.Uint64
	upstreamForwards     atomic.Uint64
	nxDomains            atomic.Uint64
	formErrors           atomic.Uint64
	droppedBusy          atomic.Uint64
}

// NewServer constructs a DNS Server with defaults applied from cfg.
func NewServer(cfg Config) *Server {
	zone := cfg.Zone
	if zone == nil {
		zone = NewZoneStore()
	}
	timeout := cfg.ForwardTimeout
	if timeout <= 0 {
		timeout = DefaultForwardTimeout
	}
	maxPayload := cfg.MaxUDPPayload
	if maxPayload <= 0 {
		maxPayload = DefaultMaxUDPPayload
	}
	return &Server{
		zone:             zone,
		upstreamAddr:     cfg.UpstreamAddr,
		forwardTimeout:   timeout,
		maxUDPPayload:    maxPayload,
		delegatedSem:     make(chan struct{}, maxConcurrentDelegatedForwards),
		upstreamSem:      make(chan struct{}, maxConcurrentUpstreamForwards),
		inFlightByTarget: make(map[string]int),
	}
}

// Stats returns an atomic snapshot of server query counters.
func (s *Server) Stats() Stats {
	return Stats{
		Queries:              s.queries.Load(),
		AuthoritativeAnswers: s.authoritativeAnswers.Load(),
		DelegatedForwards:    s.delegatedForwards.Load(),
		DelegationFailures:   s.delegationFailures.Load(),
		UpstreamForwards:     s.upstreamForwards.Load(),
		NXDomains:            s.nxDomains.Load(),
		FormErrors:           s.formErrors.Load(),
		DroppedBusy:          s.droppedBusy.Load(),
	}
}

// HandleQuery processes a single wire-format DNS query packet and returns the
// encoded DNS response packet. Packets shorter than the 12-byte header return
// ErrShortPacket; response packets (QR=1) are dropped silently with (nil, nil).
func (s *Server) HandleQuery(pkt []byte) ([]byte, error) {
	return s.handleQuery(context.Background(), pkt)
}

func (s *Server) handleQuery(ctx context.Context, pkt []byte) ([]byte, error) {
	if len(pkt) < HeaderSize {
		s.formErrors.Add(1)
		return nil, fmt.Errorf("%w: got %d bytes", ErrShortPacket, len(pkt))
	}
	// Drop response packets (QR=1) before parsing to prevent FORMERR UDP
	// reflection or packet loops on malformed response packets.
	if (pkt[2] & 0x80) != 0 {
		return nil, nil
	}

	req, err := ParseMessage(pkt)
	if err != nil {
		s.formErrors.Add(1)
		flags := binary.BigEndian.Uint16(pkt[2:4])
		resp := &Message{
			Header: Header{
				ID:               binary.BigEndian.Uint16(pkt[0:2]),
				Response:         true,
				Opcode:           uint8((flags >> 11) & 0x0F),
				RecursionDesired: flags&(1<<8) != 0,
				Rcode:            RcodeFormErr,
			},
		}
		return s.encodeResponse(resp)
	}

	s.queries.Add(1)

	ra := s.upstreamAddr != ""

	if req.Header.Opcode != 0 {
		return s.encodeResponse(&Message{
			Header: Header{
				ID:                 req.Header.ID,
				Response:           true,
				Opcode:             req.Header.Opcode,
				RecursionDesired:   req.Header.RecursionDesired,
				RecursionAvailable: ra,
				Rcode:              RcodeNotImp,
			},
		})
	}

	if len(req.Questions) != 1 {
		s.formErrors.Add(1)
		return s.encodeResponse(&Message{
			Header: Header{
				ID:                 req.Header.ID,
				Response:           true,
				RecursionDesired:   req.Header.RecursionDesired,
				RecursionAvailable: ra,
				Rcode:              RcodeFormErr,
			},
		})
	}

	q := req.Questions[0]
	qname := NormalizeName(q.Name)
	if qname == "" {
		s.formErrors.Add(1)
		return s.encodeResponse(&Message{
			Header: Header{
				ID:                 req.Header.ID,
				Response:           true,
				RecursionDesired:   req.Header.RecursionDesired,
				RecursionAvailable: ra,
				Rcode:              RcodeFormErr,
			},
		})
	}

	// Refuse wire TypeANY queries with NOTIMP to prevent amplification while
	// keeping ZoneStore.Lookup(..., TypeANY) available for internal callers.
	if q.Type == TypeANY {
		return s.encodeResponse(&Message{
			Header: Header{
				ID:                 req.Header.ID,
				Response:           true,
				RecursionDesired:   req.Header.RecursionDesired,
				RecursionAvailable: ra,
				Rcode:              RcodeNotImp,
			},
			Questions: []Question{q},
		})
	}

	// 1-2. Atomically evaluate local records, authoritative zones, and child
	// zone delegations under a single ZoneStore read lock.
	route := s.zone.routeQuery(qname, q.Type, q.Class)
	if route.foundLocal {
		s.authoritativeAnswers.Add(1)
		return s.encodeResponse(&Message{
			Header: Header{
				ID:                 req.Header.ID,
				Response:           true,
				Authoritative:      true,
				RecursionDesired:   req.Header.RecursionDesired,
				RecursionAvailable: ra,
				Rcode:              RcodeNoError,
			},
			Questions: []Question{q},
			Answers:   route.records,
		})
	}

	if route.delegated {
		del := route.delegation
		if del.NameserverAddr != "" && req.Header.RecursionDesired {
			s.delegatedForwards.Add(1)
			fwdResp, fwdErr := s.forwardUDP(ctx, del.NameserverAddr, req.Header.ID, false, req.Header.RecursionDesired, q, qname, del.Zone, del.generation)
			if fwdErr != nil {
				s.delegationFailures.Add(1)
				return s.encodeResponse(&Message{
					Header: Header{
						ID:                 req.Header.ID,
						Response:           true,
						RecursionDesired:   req.Header.RecursionDesired,
						RecursionAvailable: ra,
						Rcode:              RcodeServFail,
					},
					Questions: []Question{q},
				})
			}
			return fwdResp, nil
		}

		if q.Class != ClassIN && q.Class != ClassANY {
			return s.encodeResponse(&Message{
				Header: Header{
					ID:                 req.Header.ID,
					Response:           true,
					Authoritative:      route.isAuth,
					RecursionDesired:   req.Header.RecursionDesired,
					RecursionAvailable: ra,
					Rcode:              RcodeNoError,
				},
				Questions: []Question{q},
			})
		}

		// Referral response with NS authority and optional glue A record.
		nsHost := referralNameserverHost(del)
		var additionals []Record
		if del.GlueIP != 0 {
			additionals = []Record{ARecord(nsHost, DefaultServiceTTL, del.GlueIP)}
		}
		return s.encodeResponse(&Message{
			Header: Header{
				ID:                 req.Header.ID,
				Response:           true,
				Authoritative:      false,
				RecursionDesired:   req.Header.RecursionDesired,
				RecursionAvailable: ra,
				Rcode:              RcodeNoError,
			},
			Questions:   []Question{q},
			Authorities: []Record{NSRecord(del.Zone, DefaultServiceTTL, nsHost)},
			Additionals: additionals,
		})
	}

	// 3. Forward non-authoritative queries to upstream when configured and
	// recursion is requested by the client.
	// Never forward queries inside a local authoritative zone to avoid
	// split-horizon delegation loops back to ourselves.
	if s.upstreamAddr != "" && !route.isAuth {
		if !req.Header.RecursionDesired {
			return s.encodeResponse(&Message{
				Header: Header{
					ID:                 req.Header.ID,
					Response:           true,
					Authoritative:      false,
					RecursionDesired:   false,
					RecursionAvailable: true,
					Rcode:              RcodeRefused,
				},
				Questions: []Question{q},
			})
		}
		s.upstreamForwards.Add(1)
		fwdResp, fwdErr := s.forwardUDP(ctx, s.upstreamAddr, req.Header.ID, true, req.Header.RecursionDesired, q, qname, "", 0)
		if fwdErr != nil {
			return s.encodeResponse(&Message{
				Header: Header{
					ID:                 req.Header.ID,
					Response:           true,
					RecursionDesired:   req.Header.RecursionDesired,
					RecursionAvailable: true,
					Rcode:              RcodeServFail,
				},
				Questions: []Question{q},
			})
		}
		return fwdResp, nil
	}

	// 4. Refuse non-authoritative ancestor queries when no upstream is
	// configured so downstream RFC 8020 caching resolvers never negative-cache
	// an ancestor NXDOMAIN and blackhole local or delegated subtrees.
	if s.upstreamAddr == "" && !route.isAuth && route.hasDescendant {
		return s.encodeResponse(&Message{
			Header: Header{
				ID:                 req.Header.ID,
				Response:           true,
				Authoritative:      false,
				RecursionDesired:   req.Header.RecursionDesired,
				RecursionAvailable: ra,
				Rcode:              RcodeRefused,
			},
			Questions: []Question{q},
		})
	}

	// 5. Otherwise return NXDOMAIN.
	s.nxDomains.Add(1)
	return s.encodeResponse(&Message{
		Header: Header{
			ID:                 req.Header.ID,
			Response:           true,
			Authoritative:      route.isAuth,
			RecursionDesired:   req.Header.RecursionDesired,
			RecursionAvailable: ra,
			Rcode:              RcodeNXDomain,
		},
		Questions: []Question{q},
	})
}

func referralNameserverHost(del Delegation) string {
	if nsHost := NormalizeName(del.NameserverHost); nsHost != "" {
		return nsHost
	}
	if del.Zone == "." {
		return "ns."
	}
	if nsHost := NormalizeName("ns." + del.Zone); nsHost != "" {
		return nsHost
	}
	return del.Zone
}

func (s *Server) encodeResponse(m *Message) ([]byte, error) {
	raw, err := EncodeMessage(m)
	if err != nil {
		return nil, err
	}
	if len(raw) <= s.maxUDPPayload {
		return raw, nil
	}

	// Truncate per RFC 1035 Section 4.2.1 when response exceeds MaxUDPPayload.
	trimmed := *m
	trimmed.Header.Truncated = true
	trimmed.Additionals = nil
	if raw, err = EncodeMessage(&trimmed); err == nil && len(raw) <= s.maxUDPPayload {
		return raw, nil
	}
	trimmed.Authorities = nil
	if raw, err = EncodeMessage(&trimmed); err == nil && len(raw) <= s.maxUDPPayload {
		return raw, nil
	}
	trimmed.Answers = nil
	return EncodeMessage(&trimmed)
}

func isInBailiwick(name, zone string) bool {
	normName := NormalizeName(name)
	normZone := NormalizeName(zone)
	if normName == "" || normZone == "" {
		return false
	}
	if normZone == "." {
		return true
	}
	return normName == normZone || strings.HasSuffix(normName, "."+normZone)
}

// CanonicalForwardTarget returns the canonical host:port key used to enforce
// per-target forwarding concurrency limits.
func CanonicalForwardTarget(addr string) string {
	trimmed := strings.TrimSpace(addr)
	host, port, err := net.SplitHostPort(trimmed)
	if err != nil {
		return strings.ToLower(trimmed)
	}

	var canonHost string
	if host == "" {
		canonHost = "127.0.0.1"
	} else if ip, parseErr := netip.ParseAddr(host); parseErr == nil {
		ip = ip.WithZone("").Unmap()
		if ip.IsUnspecified() {
			if ip.Is4() {
				canonHost = "127.0.0.1"
			} else {
				canonHost = "::1"
			}
		} else {
			canonHost = ip.String()
		}
	} else {
		canonHost = strings.TrimSuffix(strings.ToLower(host), ".")
	}

	canonPort := strings.ToLower(port)
	if p, atoiErr := strconv.Atoi(port); atoiErr == nil && p >= 0 {
		canonPort = strconv.Itoa(p)
	} else if p, lookupErr := net.LookupPort("udp", canonPort); lookupErr == nil && p >= 0 {
		canonPort = strconv.Itoa(p)
	}

	return net.JoinHostPort(canonHost, canonPort)
}

func (s *Server) acquireDelegatedForwardSlot(addr string) (string, bool) {
	targetKey := CanonicalForwardTarget(addr)
	s.forwardMu.Lock()
	if s.inFlightByTarget == nil {
		s.inFlightByTarget = make(map[string]int)
	}
	if s.inFlightByTarget[targetKey] >= maxConcurrentForwardsPerTarget {
		s.forwardMu.Unlock()
		return "", false
	}
	if s.delegatedSem != nil {
		select {
		case s.delegatedSem <- struct{}{}:
		default:
			s.forwardMu.Unlock()
			return "", false
		}
	}
	s.inFlightByTarget[targetKey]++
	s.forwardMu.Unlock()
	return targetKey, true
}

func (s *Server) trackResolvedDelegatedTarget(preKey, resolvedKey string) (string, bool) {
	if resolvedKey == "" || resolvedKey == preKey {
		return "", true
	}
	s.forwardMu.Lock()
	defer s.forwardMu.Unlock()
	if s.inFlightByTarget == nil {
		s.inFlightByTarget = make(map[string]int)
	}
	if s.inFlightByTarget[resolvedKey] >= maxConcurrentForwardsPerTarget {
		return "", false
	}
	s.inFlightByTarget[resolvedKey]++
	return resolvedKey, true
}

func (s *Server) releaseDelegatedForwardSlot(preKey, resolvedKey string) {
	s.forwardMu.Lock()
	if cur := s.inFlightByTarget[preKey]; cur <= 1 {
		delete(s.inFlightByTarget, preKey)
	} else {
		s.inFlightByTarget[preKey] = cur - 1
	}
	if resolvedKey != "" && resolvedKey != preKey {
		if cur := s.inFlightByTarget[resolvedKey]; cur <= 1 {
			delete(s.inFlightByTarget, resolvedKey)
		} else {
			s.inFlightByTarget[resolvedKey] = cur - 1
		}
	}
	if s.delegatedSem != nil {
		<-s.delegatedSem
	}
	s.forwardMu.Unlock()
}

func (s *Server) acquireUpstreamForwardSlot() bool {
	if s.upstreamSem == nil {
		return true
	}
	select {
	case s.upstreamSem <- struct{}{}:
		return true
	default:
		return false
	}
}

func (s *Server) releaseUpstreamForwardSlot() {
	if s.upstreamSem != nil {
		<-s.upstreamSem
	}
}

func (s *Server) forwardUDP(ctx context.Context, addr string, clientID uint16, sendRD, clientRD bool, q Question, qname string, bailiwickZone string, queriedGen uint64) ([]byte, error) {
	var preKey string
	var resolvedKey string
	if bailiwickZone != "" {
		var ok bool
		preKey, ok = s.acquireDelegatedForwardSlot(addr)
		if !ok {
			return nil, ErrForwardBusy
		}
		defer func() {
			s.releaseDelegatedForwardSlot(preKey, resolvedKey)
		}()
	} else {
		if !s.acquireUpstreamForwardSlot() {
			return nil, ErrForwardBusy
		}
		defer s.releaseUpstreamForwardSlot()
	}

	var idBytes [2]byte
	if _, err := rand.Read(idBytes[:]); err != nil {
		return nil, fmt.Errorf("dns: generate forward ID: %w", err)
	}
	outboundID := binary.BigEndian.Uint16(idBytes[:])

	cleanQuery, err := EncodeMessage(&Message{
		Header: Header{
			ID:               outboundID,
			RecursionDesired: sendRD,
		},
		Questions: []Question{
			{
				Name:  qname,
				Type:  q.Type,
				Class: q.Class,
			},
		},
	})
	if err != nil {
		return nil, fmt.Errorf("encode forwarded query: %w", err)
	}

	fwdCtx, cancel := context.WithTimeout(ctx, s.forwardTimeout)
	defer cancel()

	var dialer net.Dialer
	conn, err := dialer.DialContext(fwdCtx, "udp", addr)
	if err != nil {
		return nil, fmt.Errorf("dial upstream %q: %w", addr, err)
	}
	defer func() {
		// Best-effort cleanup of ephemeral forwarding UDP socket.
		_ = conn.Close()
	}()

	if bailiwickZone != "" && conn.RemoteAddr() != nil {
		rk, ok := s.trackResolvedDelegatedTarget(preKey, CanonicalForwardTarget(conn.RemoteAddr().String()))
		if !ok {
			return nil, ErrForwardBusy
		}
		resolvedKey = rk
	}

	deadline, ok := fwdCtx.Deadline()
	if !ok {
		deadline = time.Now().Add(s.forwardTimeout)
	}
	if err := conn.SetDeadline(deadline); err != nil {
		return nil, fmt.Errorf("set forwarding deadline: %w", err)
	}

	done := make(chan struct{})
	watchDone := make(chan struct{})
	go func() {
		defer close(watchDone)
		select {
		case <-fwdCtx.Done():
			// Wake blocked socket read promptly on parent context cancellation.
			_ = conn.SetDeadline(time.Now())
		case <-done:
		}
	}()
	defer func() {
		close(done)
		<-watchDone
	}()

	if _, err := conn.Write(cleanQuery); err != nil {
		return nil, fmt.Errorf("write forwarded query to %q: %w", addr, err)
	}

	readBufSize := s.maxUDPPayload
	if readBufSize < udpReadBufferSize {
		readBufSize = udpReadBufferSize
	}
	buf := make([]byte, readBufSize)
	n, err := conn.Read(buf)
	if err != nil {
		return nil, fmt.Errorf("read forwarded response from %q: %w", addr, err)
	}

	resp, err := ParseMessage(buf[:n])
	if err != nil {
		return nil, fmt.Errorf("%w: %v", ErrUnexpectedForward, err)
	}
	if !resp.Header.Response || resp.Header.ID != outboundID || resp.Header.Opcode != 0 {
		return nil, ErrResponseMismatch
	}
	if len(resp.Questions) != 1 ||
		NormalizeName(resp.Questions[0].Name) != qname ||
		resp.Questions[0].Type != q.Type ||
		resp.Questions[0].Class != q.Class {
		return nil, ErrResponseMismatch
	}

	if bailiwickZone != "" {
		if err := s.zone.filterDelegatedResponse(resp, qname, resp.Header.Rcode, bailiwickZone, addr, queriedGen); err != nil {
			return nil, err
		}
	} else {
		answers, authorities, additionals, err := s.zone.filterUpstreamResponse(qname, resp.Header.Rcode, resp.Answers, resp.Authorities, resp.Additionals)
		if err != nil {
			return nil, err
		}
		resp.Header.Authoritative = false
		resp.Answers = answers
		resp.Authorities = authorities
		resp.Additionals = additionals
	}

	resp.Header.ID = clientID
	resp.Header.RecursionDesired = clientRD
	resp.Header.RecursionAvailable = s.upstreamAddr != ""
	resp.Questions = []Question{q}
	return s.encodeResponse(resp)
}

// Serve serves UDP DNS queries on conn until ctx is canceled, conn is closed,
// or a fatal socket error occurs.
func (s *Server) Serve(ctx context.Context, conn net.PacketConn) error {
	if conn == nil {
		return ErrNilConn
	}
	if err := ctx.Err(); err != nil {
		return err
	}

	buf := make([]byte, udpReadBufferSize)
	sem := make(chan struct{}, maxConcurrentQueries)
	var wg sync.WaitGroup
	defer wg.Wait()

	for {
		if err := ctx.Err(); err != nil {
			return err
		}
		if err := conn.SetReadDeadline(time.Now().Add(serveReadDeadline)); err != nil {
			if ctxErr := ctx.Err(); ctxErr != nil {
				return ctxErr
			}
			if errors.Is(err, net.ErrClosed) {
				return nil
			}
			return fmt.Errorf("dns: set read deadline: %w", err)
		}

		n, remoteAddr, err := conn.ReadFrom(buf)
		if err != nil {
			if ctxErr := ctx.Err(); ctxErr != nil {
				return ctxErr
			}
			if errors.Is(err, net.ErrClosed) {
				return nil
			}
			var netErr net.Error
			if errors.As(err, &netErr) && netErr.Timeout() {
				continue
			}
			return fmt.Errorf("dns: read UDP packet: %w", err)
		}

		// Drop response packets (QR=1) early before consuming a worker slot.
		if n >= HeaderSize && (buf[2]&0x80) != 0 {
			continue
		}

		select {
		case sem <- struct{}{}:
		default:
			s.droppedBusy.Add(1)
			continue
		}

		pkt := make([]byte, n)
		copy(pkt, buf[:n])

		wg.Add(1)
		go func(query []byte, dst net.Addr) {
			defer wg.Done()
			defer func() { <-sem }()

			resp, handleErr := s.handleQuery(ctx, query)
			if handleErr != nil || len(resp) == 0 {
				return
			}
			if _, writeErr := conn.WriteTo(resp, dst); writeErr != nil {
				return
			}
		}(pkt, remoteAddr)
	}
}

// ListenAndServe binds a UDP listener on addr and serves DNS queries until ctx
// is canceled or a fatal socket error occurs.
func (s *Server) ListenAndServe(ctx context.Context, addr string) error {
	var lc net.ListenConfig
	pc, err := lc.ListenPacket(ctx, "udp", addr)
	if err != nil {
		return fmt.Errorf("dns: listen UDP %q: %w", addr, err)
	}
	defer func() {
		// Best-effort cleanup when ListenAndServe exits.
		_ = pc.Close()
	}()
	return s.Serve(ctx, pc)
}

// QueryA sends an IN A DNS query for qname to serverAddr over UDP and returns
// any returned IPv4 addresses (as big-endian uint32 values matching
// keytable.IPv4) along with the DNS response RCODE.
func QueryA(ctx context.Context, serverAddr, qname string) ([]uint32, uint8, error) {
	norm := NormalizeName(qname)
	if norm == "" {
		return nil, 0, fmt.Errorf("%w: %q", ErrInvalidName, qname)
	}
	if err := ctx.Err(); err != nil {
		return nil, 0, err
	}

	var idBytes [2]byte
	if _, err := rand.Read(idBytes[:]); err != nil {
		return nil, 0, fmt.Errorf("dns: generate query ID: %w", err)
	}
	queryID := binary.BigEndian.Uint16(idBytes[:])

	queryPkt, err := EncodeMessage(&Message{
		Header: Header{
			ID:               queryID,
			RecursionDesired: true,
		},
		Questions: []Question{
			{
				Name:  norm,
				Type:  TypeA,
				Class: ClassIN,
			},
		},
	})
	if err != nil {
		return nil, 0, err
	}

	qCtx := ctx
	var cancel context.CancelFunc
	if _, hasDeadline := ctx.Deadline(); !hasDeadline {
		qCtx, cancel = context.WithTimeout(ctx, DefaultForwardTimeout)
		defer cancel()
	}

	var dialer net.Dialer
	conn, err := dialer.DialContext(qCtx, "udp", serverAddr)
	if err != nil {
		return nil, 0, fmt.Errorf("dns: dial %q: %w", serverAddr, err)
	}
	defer func() {
		// Best-effort cleanup of ephemeral client UDP socket.
		_ = conn.Close()
	}()

	if deadline, ok := qCtx.Deadline(); ok {
		if err := conn.SetDeadline(deadline); err != nil {
			return nil, 0, fmt.Errorf("dns: set socket deadline: %w", err)
		}
	}

	done := make(chan struct{})
	watchDone := make(chan struct{})
	go func() {
		defer close(watchDone)
		select {
		case <-qCtx.Done():
			// Wake blocked socket I/O immediately on context cancellation.
			_ = conn.SetDeadline(time.Now())
		case <-done:
		}
	}()
	defer func() {
		close(done)
		<-watchDone
	}()

	if _, err := conn.Write(queryPkt); err != nil {
		if ctxErr := ctx.Err(); ctxErr != nil {
			return nil, 0, ctxErr
		}
		return nil, 0, fmt.Errorf("dns: send query to %q: %w", serverAddr, err)
	}

	buf := make([]byte, udpReadBufferSize)
	n, err := conn.Read(buf)
	if err != nil {
		if ctxErr := ctx.Err(); ctxErr != nil {
			return nil, 0, ctxErr
		}
		return nil, 0, fmt.Errorf("dns: read response from %q: %w", serverAddr, err)
	}

	resp, err := ParseMessage(buf[:n])
	if err != nil {
		return nil, 0, fmt.Errorf("dns: parse response from %q: %w", serverAddr, err)
	}
	if !resp.Header.Response || resp.Header.ID != queryID || resp.Header.Opcode != 0 {
		return nil, 0, ErrResponseMismatch
	}
	if len(resp.Questions) != 1 ||
		NormalizeName(resp.Questions[0].Name) != norm ||
		resp.Questions[0].Type != TypeA ||
		resp.Questions[0].Class != ClassIN {
		return nil, 0, ErrResponseMismatch
	}
	if resp.Header.Truncated {
		return nil, resp.Header.Rcode, ErrTruncatedResponse
	}
	if resp.Header.Rcode != RcodeNoError {
		return nil, resp.Header.Rcode, nil
	}

	var ips []uint32
	for _, ans := range resp.Answers {
		if ans.Type == TypeA && ans.Class == ClassIN && len(ans.RData) == 4 && NormalizeName(ans.Name) == norm {
			ips = append(ips, binary.BigEndian.Uint32(ans.RData))
		}
	}
	return ips, resp.Header.Rcode, nil
}
