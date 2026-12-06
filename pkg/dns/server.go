package dns

import (
	"cmp"
	"context"
	"crypto/rand"
	"encoding/binary"
	"errors"
	"fmt"
	"net"
	"slices"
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

	serveReadDeadline    = 50 * time.Millisecond
	maxConcurrentQueries = 64
	udpReadBufferSize    = 4096
)

// Sentinel errors returned by the DNS server and client.
var (
	ErrNilConn           = errors.New("dns: packet connection is required")
	ErrNotAQuery         = errors.New("dns: packet is a response, not a query")
	ErrResponseMismatch  = errors.New("dns: response ID or QR flag mismatch")
	ErrUnexpectedForward = errors.New("dns: invalid forwarded response")
)

// Delegation describes a delegated child DNS zone (for example,
// bob.user.i.retrocomp.network. delegated to Bob's Endpoint DNS server).
type Delegation struct {
	Zone           string
	NameserverAddr string
	NameserverHost string
	GlueIP         uint32
}

// ZoneStore is a concurrency-safe in-memory authoritative DNS zone store with
// longest-suffix child zone delegation lookup.
type ZoneStore struct {
	mu          sync.RWMutex
	records     map[string]map[uint16][]Record
	delegations map[string]Delegation
	authZones   map[string]struct{}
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
		z.SetAuthoritativeZone(zone)
	}
	return z
}

// SetAuthoritativeZone marks zone as locally authoritative so missing names
// beneath it return authoritative NXDOMAIN instead of forwarding upstream.
func (z *ZoneStore) SetAuthoritativeZone(zone string) {
	norm := NormalizeName(zone)
	if norm == "" {
		return
	}
	z.mu.Lock()
	z.ensureMapsLocked()
	z.authZones[norm] = struct{}{}
	z.mu.Unlock()
}

// IsAuthoritative reports whether qname falls within any configured
// authoritative zone suffix.
func (z *ZoneStore) IsAuthoritative(qname string) bool {
	norm := NormalizeName(qname)
	if norm == "" {
		return false
	}
	z.mu.RLock()
	defer z.mu.RUnlock()
	if len(z.authZones) == 0 {
		return false
	}
	for candidate := norm; candidate != ""; candidate = parentDomain(candidate) {
		if _, ok := z.authZones[candidate]; ok {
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
	if d.NameserverHost != "" {
		if normNS := NormalizeName(d.NameserverHost); normNS != "" {
			d.NameserverHost = normNS
		}
	}

	z.mu.Lock()
	z.ensureMapsLocked()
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
	next := make(map[string]Delegation, len(delegations))
	for _, d := range delegations {
		normZone := NormalizeName(d.Zone)
		if normZone == "" {
			continue
		}
		d.Zone = normZone
		if d.NameserverHost != "" {
			if normNS := NormalizeName(d.NameserverHost); normNS != "" {
				d.NameserverHost = normNS
			}
		}
		next[normZone] = d
	}

	z.mu.Lock()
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

	byType, ok := z.records[norm]
	if !ok || len(byType) == 0 {
		return nil, false
	}

	if rtype == TypeANY {
		var out []Record
		for _, recs := range byType {
			for _, rec := range recs {
				out = append(out, cloneRecord(rec))
			}
		}
		return out, true
	}

	recs := byType[rtype]
	if len(recs) == 0 {
		return nil, true
	}
	out := make([]Record, len(recs))
	for i, rec := range recs {
		out[i] = cloneRecord(rec)
	}
	return out, true
}

// FindDelegation finds the longest-suffix child zone delegation matching qname
// on label boundaries.
func (z *ZoneStore) FindDelegation(qname string) (Delegation, bool) {
	norm := NormalizeName(qname)
	if norm == "" {
		return Delegation{}, false
	}

	z.mu.RLock()
	defer z.mu.RUnlock()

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
}

// Server serves authoritative, delegated, and forwarded DNS queries over UDP.
type Server struct {
	zone           *ZoneStore
	upstreamAddr   string
	forwardTimeout time.Duration
	maxUDPPayload  int

	queries              atomic.Uint64
	authoritativeAnswers atomic.Uint64
	delegatedForwards    atomic.Uint64
	delegationFailures   atomic.Uint64
	upstreamForwards     atomic.Uint64
	nxDomains            atomic.Uint64
	formErrors           atomic.Uint64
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
		zone:           zone,
		upstreamAddr:   cfg.UpstreamAddr,
		forwardTimeout: timeout,
		maxUDPPayload:  maxPayload,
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
	}
}

// HandleQuery processes a single wire-format DNS query packet and returns the
// encoded DNS response packet. Packets shorter than the 12-byte header or
// response packets (QR=1) are dropped with a non-nil error.
func (s *Server) HandleQuery(pkt []byte) ([]byte, error) {
	return s.handleQuery(context.Background(), pkt)
}

func (s *Server) handleQuery(ctx context.Context, pkt []byte) ([]byte, error) {
	if len(pkt) < HeaderSize {
		s.formErrors.Add(1)
		return nil, fmt.Errorf("%w: got %d bytes", ErrShortPacket, len(pkt))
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

	if req.Header.Response {
		return nil, ErrNotAQuery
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

	// 1. Check local authoritative ZoneStore first.
	if q.Class == ClassIN || q.Class == ClassANY {
		if recs, foundName := s.zone.Lookup(qname, q.Type); foundName {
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
				Answers:   recs,
			})
		}
	}

	// 2. Check child zone delegations.
	if del, ok := s.zone.FindDelegation(qname); ok {
		if del.NameserverAddr != "" {
			s.delegatedForwards.Add(1)
			fwdResp, fwdErr := s.forwardUDP(ctx, del.NameserverAddr, pkt, req.Header.ID)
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

		// Referral response with NS authority and optional glue A record.
		nsHost := del.NameserverHost
		if nsHost == "" {
			nsHost = "ns." + del.Zone
		}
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

	isAuth := s.zone.IsAuthoritative(qname)

	// 3. Forward non-authoritative queries to upstream when configured.
	// Never forward queries inside a local authoritative zone to avoid
	// split-horizon delegation loops back to ourselves.
	if s.upstreamAddr != "" && !isAuth {
		s.upstreamForwards.Add(1)
		fwdResp, fwdErr := s.forwardUDP(ctx, s.upstreamAddr, pkt, req.Header.ID)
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

	// 4. Otherwise return NXDOMAIN.
	s.nxDomains.Add(1)
	return s.encodeResponse(&Message{
		Header: Header{
			ID:                 req.Header.ID,
			Response:           true,
			Authoritative:      isAuth,
			RecursionDesired:   req.Header.RecursionDesired,
			RecursionAvailable: ra,
			Rcode:              RcodeNXDomain,
		},
		Questions: []Question{q},
	})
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

func (s *Server) forwardUDP(ctx context.Context, addr string, queryPkt []byte, expectedID uint16) ([]byte, error) {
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

	if _, err := conn.Write(queryPkt); err != nil {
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
	if !resp.Header.Response || resp.Header.ID != expectedID {
		return nil, ErrResponseMismatch
	}
	if n <= s.maxUDPPayload {
		out := make([]byte, n)
		copy(out, buf[:n])
		return out, nil
	}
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

		pkt := make([]byte, n)
		copy(pkt, buf[:n])

		select {
		case sem <- struct{}{}:
		case <-ctx.Done():
			return ctx.Err()
		}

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
	if !resp.Header.Response || resp.Header.ID != queryID {
		return nil, 0, ErrResponseMismatch
	}

	var ips []uint32
	for _, ans := range resp.Answers {
		if ans.Type == TypeA && ans.Class == ClassIN && len(ans.RData) == 4 {
			ips = append(ips, binary.BigEndian.Uint32(ans.RData))
		}
	}
	return ips, resp.Header.Rcode, nil
}
