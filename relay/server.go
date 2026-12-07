package relay

import (
	"context"
	"errors"
	"fmt"
	"io"
	"math"
	"math/rand/v2"
	"net"
	"net/netip"
	"sync"
	"sync/atomic"
	"time"

	"google.golang.org/grpc/codes"
	"google.golang.org/grpc/status"
	"google.golang.org/protobuf/proto"

	rcnpb "retrocomp.network/librcn-api"
	"retrocomp.network/pkg/keytable"
)

const (
	// DefaultPeerTTL is the default idle expiration duration for registered
	// peer UDP endpoint mappings.
	DefaultPeerTTL = 2 * time.Minute

	// DefaultMaxPeers is the default maximum number of simultaneously tracked
	// peer endpoint mappings on a relay Server.
	DefaultMaxPeers = 10000

	// DefaultRegisterRatePerSec is the default per-source-IP steady-state rate
	// limit (packets per second) for MsgTypeRegister and MsgTypeKeepalive frames.
	DefaultRegisterRatePerSec = 32.0

	// DefaultRegisterBurst is the default per-source-IP token bucket burst size
	// for MsgTypeRegister and MsgTypeKeepalive frames.
	DefaultRegisterBurst = 64

	serveReadDeadline          = 50 * time.Millisecond
	udpReadBufferSize          = 65535
	initialReconnectBackoff    = 200 * time.Millisecond
	maxReconnectBackoff        = 30 * time.Second
	maxPruneInterval           = 30 * time.Second
	registerPruneInterval      = 10 * time.Second
	defaultMaxRateLimitBuckets = 4096
	rateLimitIdleExpiry        = 2 * time.Minute
	rateLimitMaxIdleExpiry     = time.Hour
	rateLimitPruneInterval     = 30 * time.Second
)

// Server and KeyTableFilter sentinel errors.
var (
	ErrNilSourceAddr    = errors.New("relay: source address is nil")
	ErrSelfForward      = errors.New("relay: sender and receiver public keys must differ")
	ErrRateLimited      = errors.New("relay: source IP rate limit exceeded")
	ErrUnauthorizedPeer = errors.New("relay: peer public key is not authorized")
	ErrMaxPeersReached  = errors.New("relay: maximum peer capacity reached")
	ErrNilVerifier      = errors.New("relay: keytable verifier is required")
	ErrNilClient        = errors.New("relay: coordination client is required")
	ErrNilConn          = errors.New("relay: packet connection is required")
)

// Config configures a blind UDP relay Server.
type Config struct {
	// PeerTTL is the idle duration after which an unrefreshed peer mapping
	// expires. Zero defaults to DefaultPeerTTL.
	PeerTTL time.Duration

	// MaxPeers caps the number of concurrent peer endpoint mappings. Zero
	// defaults to DefaultMaxPeers.
	MaxPeers int

	// RegisterRatePerSec limits how many MsgTypeRegister and MsgTypeKeepalive
	// packets per second are accepted from a single source IP address. Zero
	// defaults to DefaultRegisterRatePerSec; a negative value (such as -1)
	// disables per-source-IP register/keepalive rate limiting.
	RegisterRatePerSec float64

	// RegisterBurst sets the per-source-IP token bucket burst size for
	// MsgTypeRegister and MsgTypeKeepalive packets. Zero defaults to
	// DefaultRegisterBurst; a negative value (such as -1) disables
	// per-source-IP register/keepalive rate limiting.
	RegisterBurst int

	// AllowPeer optionally filters which WireGuard public keys may register or
	// receive forwarded frames. When nil, any peer is permitted. Wire this to
	// (*KeyTableFilter).AllowPeer to enforce signed membership and lease TTLs.
	AllowPeer func(wgPub [keytable.WGKeySize]byte) bool

	// Now provides the current time for peer TTL checks. Nil defaults to time.Now.
	Now func() time.Time
}

// Stats is a point-in-time snapshot of blind relay packet and byte counters.
type Stats struct {
	RegisteredPackets   uint64
	ForwardedPackets    uint64
	ForwardedBytes      uint64 // Opaque payload bytes forwarded verbatim.
	DroppedMalformed    uint64
	DroppedUnauthorized uint64
	DroppedUnknownDest  uint64
	DroppedPeerLimit    uint64
	DroppedRateLimited  uint64
}

// KeyTableFilter maintains a thread-safe public-key-only peer allowlist
// verified fail-closed from hybrid-signed KeyTables. It holds zero private
// keys and rejects all peers whenever no valid table has been applied or the
// active KeyTable lease has expired.
type KeyTableFilter struct {
	verifier *keytable.Verifier
	now      func() time.Time

	applyMu      sync.Mutex
	currentTable *rcnpb.KeyTable

	mu                sync.RWMutex
	epoch             uint64
	expiresAt         time.Time
	activePeers       map[[keytable.WGKeySize]byte]struct{}
	epochNotify       chan struct{}
	deltasApplied     uint64
	fullTablesApplied uint64
}

// NewKeyTableFilter constructs a KeyTableFilter backed by verifier. If now is
// nil, time.Now is used.
func NewKeyTableFilter(verifier *keytable.Verifier, now func() time.Time) (*KeyTableFilter, error) {
	if verifier == nil {
		return nil, ErrNilVerifier
	}
	if now == nil {
		now = time.Now
	}
	return &KeyTableFilter{
		verifier:    verifier,
		now:         now,
		activePeers: make(map[[keytable.WGKeySize]byte]struct{}),
		epochNotify: make(chan struct{}),
	}, nil
}

// ApplySignedTable verifies skt fail-closed against CRYPTO_SUITE_VERSION_V1,
// strict epoch monotonicity, non-expired lease validity, and WF_KeyTable
// invariants, then replaces the active allowlist with only the active
// WireGuard public keys.
func (f *KeyTableFilter) ApplySignedTable(skt *rcnpb.SignedKeyTable) error {
	f.applyMu.Lock()
	defer f.applyMu.Unlock()

	lastSeen := f.Epoch()
	kt, err := f.verifier.VerifySignedKeyTable(skt, f.now(), lastSeen)
	if err != nil {
		return err
	}
	f.applyVerifiedTableLocked(kt, false)
	return nil
}

// ApplySignedDelta verifies sdelta fail-closed against the current verified
// KeyTable, CRYPTO_SUITE_VERSION_V1, non-expired lease validity, strict epoch
// monotonicity, and canonical full-table SHA-384 equivalence, then updates the
// active allowlist.
func (f *KeyTableFilter) ApplySignedDelta(sdelta *rcnpb.SignedKeyTableDelta) error {
	f.applyMu.Lock()
	defer f.applyMu.Unlock()

	kt, err := f.verifier.VerifyAndApplyDelta(f.currentTable, sdelta, f.now())
	if err != nil {
		return err
	}
	if kt.Epoch <= f.Epoch() {
		return fmt.Errorf("%w: got %d, last seen %d", keytable.ErrEpochRollback, kt.Epoch, f.Epoch())
	}
	f.applyVerifiedTableLocked(kt, true)
	return nil
}

// ApplyUpdate applies either a full SignedKeyTable snapshot or a
// SignedKeyTableDelta received from WatchKeyTableUpdates.
func (f *KeyTableFilter) ApplyUpdate(upd *rcnpb.KeyTableUpdate) error {
	if upd == nil {
		return errors.New("relay: key table update is nil")
	}
	switch u := upd.Update.(type) {
	case *rcnpb.KeyTableUpdate_FullTable:
		return f.ApplySignedTable(u.FullTable)
	case *rcnpb.KeyTableUpdate_Delta:
		return f.ApplySignedDelta(u.Delta)
	default:
		return errors.New("relay: empty key table update")
	}
}

func (f *KeyTableFilter) applyVerifiedTableLocked(kt *rcnpb.KeyTable, isDelta bool) {
	nextPeers := make(map[[keytable.WGKeySize]byte]struct{}, len(kt.Peers))
	for _, p := range kt.Peers {
		var wgPub [keytable.WGKeySize]byte
		copy(wgPub[:], p.WgPublicKey)
		nextPeers[wgPub] = struct{}{}
	}

	f.currentTable = proto.Clone(kt).(*rcnpb.KeyTable)

	f.mu.Lock()
	f.epoch = kt.Epoch
	f.expiresAt = time.Unix(kt.ExpiresAtUnix, 0).UTC()
	f.activePeers = nextPeers
	if isDelta {
		f.deltasApplied++
	} else {
		f.fullTablesApplied++
	}
	close(f.epochNotify)
	f.epochNotify = make(chan struct{})
	f.mu.Unlock()
}

// AllowPeer reports whether wgPub is present in the latest verified KeyTable
// and that table's lease has not expired. It fails closed before the first
// valid KeyTable is applied or once local time exceeds expires_at_unix.
func (f *KeyTableFilter) AllowPeer(wgPub [keytable.WGKeySize]byte) bool {
	nowUnix := f.now().Unix()

	f.mu.RLock()
	defer f.mu.RUnlock()

	if f.epoch == 0 || f.expiresAt.IsZero() || nowUnix > f.expiresAt.Unix() {
		return false
	}
	_, ok := f.activePeers[wgPub]
	return ok
}

// Watch streams signed KeyTable updates from client via WatchKeyTableUpdates
// (delta sync with seamless full-snapshot fallback, falling back to
// WatchKeyTable if unimplemented) using truncated exponential reconnect backoff
// (200ms..30s) with full jitter until ctx is canceled.
func (f *KeyTableFilter) Watch(ctx context.Context, client rcnpb.CoordinationClient) error {
	if client == nil {
		return ErrNilClient
	}

	attempt := 0
	forceFullSync := false
	useLegacyWatch := false
	for ctx.Err() == nil {
		var (
			progressed bool
			needFull   bool
			err        error
		)
		if useLegacyWatch {
			progressed, err = f.watchOnceLegacy(ctx, client)
		} else {
			progressed, needFull, err = f.watchOnceUpdates(ctx, client, forceFullSync)
			if status.Code(err) == codes.Unimplemented {
				useLegacyWatch = true
				continue
			}
		}
		if ctx.Err() != nil {
			break
		}
		if progressed {
			attempt = 0
			forceFullSync = false
		}
		if needFull {
			forceFullSync = true
		}

		delay := fullJitterBackoff(initialReconnectBackoff, maxReconnectBackoff, attempt)
		attempt++
		if delay > 0 {
			timer := time.NewTimer(delay)
			select {
			case <-ctx.Done():
				timer.Stop()
			case <-timer.C:
			}
		}
	}
	return ctx.Err()
}

func (f *KeyTableFilter) deltaBaseEpoch() uint64 {
	f.applyMu.Lock()
	defer f.applyMu.Unlock()
	if f.currentTable == nil {
		return 0
	}
	return f.currentTable.Epoch
}

func (f *KeyTableFilter) watchOnceUpdates(ctx context.Context, client rcnpb.CoordinationClient, forceFullSync bool) (bool, bool, error) {
	streamCtx, cancelStream := context.WithCancel(ctx)
	defer cancelStream()

	reqEpoch := uint64(0)
	if !forceFullSync {
		reqEpoch = f.deltaBaseEpoch()
	}
	stream, err := client.WatchKeyTableUpdates(streamCtx, &rcnpb.SyncRequest{
		LastSeenEpoch: reqEpoch,
	})
	if err != nil {
		return false, false, fmt.Errorf("watch key table updates: %w", err)
	}

	progressed := false
	for {
		upd, err := stream.Recv()
		if err != nil {
			if errors.Is(err, io.EOF) {
				return progressed, false, io.EOF
			}
			return progressed, false, err
		}
		if applyErr := f.ApplyUpdate(upd); applyErr != nil {
			needFullSync := errors.Is(applyErr, keytable.ErrNilKeyTable) ||
				errors.Is(applyErr, keytable.ErrDeltaBaseEpochMismatch) ||
				errors.Is(applyErr, keytable.ErrDeltaDigestMismatch)
			if needFullSync {
				return progressed, true, applyErr
			}
			// Ignore invalid, rolled-back, or expired updates while keeping
			// the stream open for a subsequent valid epoch (e.g. RefreshLease).
			continue
		}
		progressed = true
	}
}

func (f *KeyTableFilter) watchOnceLegacy(ctx context.Context, client rcnpb.CoordinationClient) (bool, error) {
	streamCtx, cancelStream := context.WithCancel(ctx)
	defer cancelStream()

	stream, err := client.WatchKeyTable(streamCtx, &rcnpb.SyncRequest{
		LastSeenEpoch: f.Epoch(),
	})
	if err != nil {
		return false, fmt.Errorf("watch key table: %w", err)
	}

	progressed := false
	for {
		skt, err := stream.Recv()
		if err != nil {
			if errors.Is(err, io.EOF) {
				return progressed, io.EOF
			}
			return progressed, err
		}
		if applyErr := f.ApplySignedTable(skt); applyErr != nil {
			// Ignore invalid, rolled-back, or expired snapshots while keeping
			// the stream open for a subsequent valid epoch (e.g. RefreshLease).
			continue
		}
		progressed = true
	}
}

func fullJitterBackoff(base, maxDelay time.Duration, attempt int) time.Duration {
	if base <= 0 || maxDelay <= 0 {
		return 0
	}
	if maxDelay < base {
		maxDelay = base
	}
	capDelay := base
	for range attempt {
		if capDelay >= maxDelay/2 {
			capDelay = maxDelay
			break
		}
		capDelay *= 2
	}
	return time.Duration(rand.Int64N(int64(capDelay)))
}

// DeltasApplied returns the total number of verified SignedKeyTableDelta
// updates applied by this filter.
func (f *KeyTableFilter) DeltasApplied() uint64 {
	f.mu.RLock()
	defer f.mu.RUnlock()
	return f.deltasApplied
}

// FullTablesApplied returns the total number of verified full SignedKeyTable
// snapshots applied by this filter.
func (f *KeyTableFilter) FullTablesApplied() uint64 {
	f.mu.RLock()
	defer f.mu.RUnlock()
	return f.fullTablesApplied
}

// Epoch returns the highest verified KeyTable epoch applied by this filter.
func (f *KeyTableFilter) Epoch() uint64 {
	f.mu.RLock()
	defer f.mu.RUnlock()
	return f.epoch
}

// ActiveCount returns the number of currently allowed active peers, or 0 if no
// valid unexpired KeyTable is active.
func (f *KeyTableFilter) ActiveCount() int {
	nowUnix := f.now().Unix()

	f.mu.RLock()
	defer f.mu.RUnlock()
	if f.epoch == 0 || f.expiresAt.IsZero() || nowUnix > f.expiresAt.Unix() {
		return 0
	}
	return len(f.activePeers)
}

// LeaseExpired reports whether no valid KeyTable lease is currently active
// (either none has been applied yet or local time exceeds expires_at_unix).
func (f *KeyTableFilter) LeaseExpired() bool {
	nowUnix := f.now().Unix()

	f.mu.RLock()
	defer f.mu.RUnlock()
	return f.epoch == 0 || f.expiresAt.IsZero() || nowUnix > f.expiresAt.Unix()
}

// WaitForEpoch blocks until the filter has verified and applied a KeyTable
// with epoch >= minEpoch, or until ctx is canceled.
func (f *KeyTableFilter) WaitForEpoch(ctx context.Context, minEpoch uint64) error {
	for {
		f.mu.RLock()
		if f.epoch >= minEpoch {
			f.mu.RUnlock()
			return nil
		}
		ch := f.epochNotify
		f.mu.RUnlock()

		select {
		case <-ctx.Done():
			return ctx.Err()
		case <-ch:
		}
	}
}

type peerEntry struct {
	addr     net.Addr
	lastSeen time.Time
}

type tokenBucket struct {
	tokens   float64
	lastSeen time.Time
}

type ipRateLimiter struct {
	mu         sync.Mutex
	rate       float64
	burst      float64
	maxBuckets int
	idleExpiry time.Duration
	lastPrune  time.Time
	buckets    map[netip.Addr]tokenBucket
}

func newIPRateLimiter(rate float64, burst, maxBuckets int, now time.Time) *ipRateLimiter {
	idleExpiry := rateLimitIdleExpiry
	if refillSec := float64(burst) / rate; refillSec > 0 {
		refillDur := time.Duration(math.Ceil(refillSec * float64(time.Second)))
		if refillDur > idleExpiry {
			idleExpiry = min(refillDur, rateLimitMaxIdleExpiry)
		}
	}
	return &ipRateLimiter{
		rate:       rate,
		burst:      float64(burst),
		maxBuckets: maxBuckets,
		idleExpiry: idleExpiry,
		lastPrune:  now,
		buckets:    make(map[netip.Addr]tokenBucket),
	}
}

func (l *ipRateLimiter) allow(ip netip.Addr, now time.Time) bool {
	l.mu.Lock()
	defer l.mu.Unlock()

	if now.Sub(l.lastPrune) >= rateLimitPruneInterval {
		l.pruneLocked(now)
	}

	b, ok := l.buckets[ip]
	if !ok {
		if len(l.buckets) >= l.maxBuckets {
			// Evict one entry in O(1) so memory stays strictly bounded even under
			// spoofed-IP floods within a single prune interval.
			for k := range l.buckets {
				delete(l.buckets, k)
				break
			}
		}
		b = tokenBucket{
			tokens:   l.burst,
			lastSeen: now,
		}
	} else {
		if elapsed := now.Sub(b.lastSeen).Seconds(); elapsed > 0 {
			b.tokens = min(l.burst, b.tokens+elapsed*l.rate)
			b.lastSeen = now
		}
	}

	if b.tokens < 1.0 {
		l.buckets[ip] = b
		return false
	}
	b.tokens -= 1.0
	l.buckets[ip] = b
	return true
}

func (l *ipRateLimiter) prune(now time.Time) {
	l.mu.Lock()
	defer l.mu.Unlock()
	l.pruneLocked(now)
}

func (l *ipRateLimiter) pruneLocked(now time.Time) {
	l.lastPrune = now
	for ip, b := range l.buckets {
		if now.Sub(b.lastSeen) >= l.idleExpiry {
			delete(l.buckets, ip)
		}
	}
}

func sourceIP(addr net.Addr) netip.Addr {
	switch a := addr.(type) {
	case *net.UDPAddr:
		if a == nil {
			return netip.Addr{}
		}
		return a.AddrPort().Addr().Unmap()
	case *net.TCPAddr:
		if a == nil {
			return netip.Addr{}
		}
		return a.AddrPort().Addr().Unmap()
	default:
		host, _, err := net.SplitHostPort(addr.String())
		if err != nil {
			host = addr.String()
		}
		parsed, err := netip.ParseAddr(host)
		if err != nil {
			return netip.Addr{}
		}
		return parsed.Unmap()
	}
}

func sameAddr(a, b net.Addr) bool {
	if a == nil || b == nil {
		return a == b
	}
	ua, okA := a.(*net.UDPAddr)
	ub, okB := b.(*net.UDPAddr)
	if okA && okB {
		if ua == nil || ub == nil {
			return ua == ub
		}
		apA := ua.AddrPort()
		apB := ub.AddrPort()
		return apA.Port() == apB.Port() && apA.Addr().Unmap() == apB.Addr().Unmap()
	}
	return a.Network() == b.Network() && a.String() == b.String()
}

// Server is a blind encrypted UDP relay that maps WireGuard public keys to
// their latest observed UDP source addresses and forwards encapsulated frames
// verbatim without inspecting or mutating payloads. All exported methods are
// safe for concurrent use.
type Server struct {
	peerTTL         time.Duration
	maxPeers        int
	allowPeer       func(wgPub [keytable.WGKeySize]byte) bool
	now             func() time.Time
	registerLimiter *ipRateLimiter

	mu               sync.RWMutex
	peers            map[[keytable.WGKeySize]byte]peerEntry
	lastPrune        time.Time
	earliestLastSeen time.Time

	registeredPackets   atomic.Uint64
	forwardedPackets    atomic.Uint64
	forwardedBytes      atomic.Uint64
	droppedMalformed    atomic.Uint64
	droppedUnauthorized atomic.Uint64
	droppedUnknownDest  atomic.Uint64
	droppedPeerLimit    atomic.Uint64
	droppedRateLimited  atomic.Uint64
}

// NewServer constructs a blind UDP relay Server from cfg, applying defaults
// for zero PeerTTL, MaxPeers, RegisterRatePerSec, RegisterBurst, and Now fields.
func NewServer(cfg Config) (*Server, error) {
	if cfg.PeerTTL < 0 {
		return nil, fmt.Errorf("relay: peer TTL must be non-negative, got %v", cfg.PeerTTL)
	}
	if cfg.MaxPeers < 0 {
		return nil, fmt.Errorf("relay: max peers must be non-negative, got %d", cfg.MaxPeers)
	}
	if math.IsNaN(cfg.RegisterRatePerSec) || math.IsInf(cfg.RegisterRatePerSec, 0) {
		return nil, fmt.Errorf("relay: register rate must be finite, got %v", cfg.RegisterRatePerSec)
	}

	peerTTL := cfg.PeerTTL
	if peerTTL == 0 {
		peerTTL = DefaultPeerTTL
	}
	maxPeers := cfg.MaxPeers
	if maxPeers == 0 {
		maxPeers = DefaultMaxPeers
	}
	nowFn := cfg.Now
	if nowFn == nil {
		nowFn = time.Now
	}

	initNow := nowFn()
	var limiter *ipRateLimiter
	if cfg.RegisterRatePerSec >= 0 && cfg.RegisterBurst >= 0 {
		rate := cfg.RegisterRatePerSec
		if rate == 0 {
			rate = DefaultRegisterRatePerSec
		}
		burst := cfg.RegisterBurst
		if burst == 0 {
			burst = DefaultRegisterBurst
		}
		limiter = newIPRateLimiter(rate, burst, defaultMaxRateLimitBuckets, initNow)
	}

	return &Server{
		peerTTL:         peerTTL,
		maxPeers:        maxPeers,
		allowPeer:       cfg.AllowPeer,
		now:             nowFn,
		registerLimiter: limiter,
		peers:           make(map[[keytable.WGKeySize]byte]peerEntry),
		lastPrune:       initNow,
	}, nil
}

// HandlePacket processes one incoming UDP datagram from from.
//
// Malformed frames (including self-forwarding where SenderWGPub equals
// ReceiverWGPub) increment DroppedMalformed and return an error. Register and
// keepalive frames exceeding the per-source-IP rate limit increment
// DroppedRateLimited and return ErrRateLimited. Unauthorized senders or
// receivers (when AllowPeer is configured) increment DroppedUnauthorized and
// return ErrUnauthorizedPeer. Register and keepalive frames update the sender's
// endpoint mapping and return (nil, nil, nil) to guarantee zero
// reflection/amplification. Forward frames targeting an unknown or expired
// receiver increment DroppedUnknownDest and return (nil, nil, nil); otherwise
// they return the receiver's address and a verbatim copy of pkt.
func (s *Server) HandlePacket(pkt []byte, from net.Addr) (net.Addr, []byte, error) {
	frame, err := ParseFrame(pkt)
	if err != nil {
		s.droppedMalformed.Add(1)
		return nil, nil, err
	}
	if from == nil {
		s.droppedMalformed.Add(1)
		return nil, nil, ErrNilSourceAddr
	}
	if frame.Type == MsgTypeForward && frame.SenderWGPub == frame.ReceiverWGPub {
		s.droppedMalformed.Add(1)
		return nil, nil, ErrSelfForward
	}

	now := s.now()

	if (frame.Type == MsgTypeRegister || frame.Type == MsgTypeKeepalive) && s.registerLimiter != nil {
		if !s.registerLimiter.allow(sourceIP(from), now) {
			s.droppedRateLimited.Add(1)
			return nil, nil, ErrRateLimited
		}
	}

	if s.allowPeer != nil && !s.allowPeer(frame.SenderWGPub) {
		s.mu.Lock()
		s.deletePeerLocked(frame.SenderWGPub)
		s.mu.Unlock()
		s.droppedUnauthorized.Add(1)
		return nil, nil, ErrUnauthorizedPeer
	}

	switch frame.Type {
	case MsgTypeRegister, MsgTypeKeepalive:
		s.mu.Lock()
		_, exists := s.peers[frame.SenderWGPub]
		if !exists && len(s.peers) >= s.maxPeers {
			if s.hasPotentiallyExpiredLocked(now) {
				s.pruneExpiredLocked(now)
			}
			if len(s.peers) >= s.maxPeers {
				s.mu.Unlock()
				s.droppedPeerLimit.Add(1)
				return nil, nil, ErrMaxPeersReached
			}
		} else if now.Sub(s.lastPrune) >= registerPruneInterval && s.hasPotentiallyExpiredLocked(now) {
			s.pruneExpiredLocked(now)
		}
		s.setPeerLocked(frame.SenderWGPub, from, now)
		s.mu.Unlock()
		s.registeredPackets.Add(1)
		return nil, nil, nil

	case MsgTypeForward:
		if s.allowPeer != nil && !s.allowPeer(frame.ReceiverWGPub) {
			s.mu.Lock()
			s.deletePeerLocked(frame.ReceiverWGPub)
			s.mu.Unlock()
			s.droppedUnauthorized.Add(1)
			return nil, nil, ErrUnauthorizedPeer
		}

		s.mu.Lock()
		senderEntry, exists := s.peers[frame.SenderWGPub]
		if (!exists || s.isExpired(senderEntry, now) || !sameAddr(senderEntry.addr, from)) && s.registerLimiter != nil {
			if !s.registerLimiter.allow(sourceIP(from), now) {
				s.mu.Unlock()
				s.droppedRateLimited.Add(1)
				return nil, nil, ErrRateLimited
			}
		}
		if exists {
			s.setPeerLocked(frame.SenderWGPub, from, now)
		} else {
			if len(s.peers) >= s.maxPeers && s.hasPotentiallyExpiredLocked(now) {
				s.pruneExpiredLocked(now)
			}
			if len(s.peers) < s.maxPeers {
				s.setPeerLocked(frame.SenderWGPub, from, now)
			}
		}

		dstEntry, ok := s.peers[frame.ReceiverWGPub]
		if !ok || s.isExpired(dstEntry, now) {
			if ok {
				s.deletePeerLocked(frame.ReceiverWGPub)
			}
			s.mu.Unlock()
			s.droppedUnknownDest.Add(1)
			return nil, nil, nil
		}
		dst := dstEntry.addr
		s.mu.Unlock()

		// Forward the validated frame verbatim without mutating or inspecting Payload.
		out := make([]byte, len(pkt))
		copy(out, pkt)
		s.forwardedPackets.Add(1)
		s.forwardedBytes.Add(uint64(len(frame.Payload)))
		return dst, out, nil

	default:
		s.droppedMalformed.Add(1)
		return nil, nil, ErrInvalidMessageType
	}
}

// Serve runs the UDP receive and verbatim forwarding loop on conn until ctx is
// canceled, conn is closed, or a non-timeout socket read error occurs.
func (s *Server) Serve(ctx context.Context, conn net.PacketConn) error {
	if conn == nil {
		return ErrNilConn
	}
	if err := ctx.Err(); err != nil {
		return err
	}

	pruneInterval := min(s.peerTTL, maxPruneInterval)
	lastPrune := s.now()
	buf := make([]byte, udpReadBufferSize)

	for ctx.Err() == nil {
		if err := conn.SetReadDeadline(time.Now().Add(serveReadDeadline)); err != nil {
			if ctx.Err() != nil {
				return ctx.Err()
			}
			if errors.Is(err, net.ErrClosed) {
				return nil
			}
			return fmt.Errorf("relay: set read deadline: %w", err)
		}

		n, from, err := conn.ReadFrom(buf)
		if err != nil {
			if ctx.Err() != nil {
				return ctx.Err()
			}
			if errors.Is(err, net.ErrClosed) {
				return nil
			}
			var netErr net.Error
			if errors.As(err, &netErr) && netErr.Timeout() {
				if now := s.now(); now.Sub(lastPrune) >= pruneInterval {
					s.PruneExpired()
					lastPrune = now
				}
				continue
			}
			return fmt.Errorf("relay: read UDP packet: %w", err)
		}

		dst, out, handleErr := s.HandlePacket(buf[:n], from)
		if handleErr != nil || dst == nil || len(out) == 0 {
			continue
		}
		if _, writeErr := conn.WriteTo(out, dst); writeErr != nil {
			if ctx.Err() != nil {
				return ctx.Err()
			}
			if errors.Is(writeErr, net.ErrClosed) {
				return nil
			}
		}
	}
	return ctx.Err()
}

// ListenAndServe binds a UDP socket at listenAddr and serves relay packets
// until ctx is canceled or a fatal socket error occurs.
func (s *Server) ListenAndServe(ctx context.Context, listenAddr string) error {
	lc := net.ListenConfig{}
	conn, err := lc.ListenPacket(ctx, "udp", listenAddr)
	if err != nil {
		return fmt.Errorf("relay: listen UDP %q: %w", listenAddr, err)
	}
	serveErr := s.Serve(ctx, conn)
	closeErr := conn.Close()
	if serveErr != nil {
		return serveErr
	}
	if closeErr != nil && !errors.Is(closeErr, net.ErrClosed) {
		return fmt.Errorf("relay: close UDP listener: %w", closeErr)
	}
	return nil
}

// ActivePeers returns the number of currently registered, unexpired peers.
func (s *Server) ActivePeers() int {
	now := s.now()

	s.mu.RLock()
	defer s.mu.RUnlock()

	count := 0
	for _, entry := range s.peers {
		if !s.isExpired(entry, now) {
			count++
		}
	}
	return count
}

// PruneExpired removes all idle-expired peer mappings and returns the count
// evicted.
func (s *Server) PruneExpired() int {
	now := s.now()

	if s.registerLimiter != nil {
		s.registerLimiter.prune(now)
	}

	s.mu.Lock()
	defer s.mu.Unlock()
	return s.pruneExpiredLocked(now)
}

// Stats returns a snapshot of the server's packet and byte counters.
func (s *Server) Stats() Stats {
	return Stats{
		RegisteredPackets:   s.registeredPackets.Load(),
		ForwardedPackets:    s.forwardedPackets.Load(),
		ForwardedBytes:      s.forwardedBytes.Load(),
		DroppedMalformed:    s.droppedMalformed.Load(),
		DroppedUnauthorized: s.droppedUnauthorized.Load(),
		DroppedUnknownDest:  s.droppedUnknownDest.Load(),
		DroppedPeerLimit:    s.droppedPeerLimit.Load(),
		DroppedRateLimited:  s.droppedRateLimited.Load(),
	}
}

func (s *Server) isExpired(entry peerEntry, now time.Time) bool {
	return now.After(entry.lastSeen.Add(s.peerTTL))
}

func (s *Server) setPeerLocked(pub [keytable.WGKeySize]byte, addr net.Addr, now time.Time) {
	s.peers[pub] = peerEntry{
		addr:     addr,
		lastSeen: now,
	}
	if s.earliestLastSeen.IsZero() || now.Before(s.earliestLastSeen) {
		s.earliestLastSeen = now
	}
}

func (s *Server) deletePeerLocked(pub [keytable.WGKeySize]byte) {
	delete(s.peers, pub)
	if len(s.peers) == 0 {
		s.earliestLastSeen = time.Time{}
	}
}

func (s *Server) hasPotentiallyExpiredLocked(now time.Time) bool {
	return !s.earliestLastSeen.IsZero() && now.After(s.earliestLastSeen.Add(s.peerTTL))
}

func (s *Server) pruneExpiredLocked(now time.Time) int {
	removed := 0
	var earliest time.Time
	for pub, entry := range s.peers {
		if s.isExpired(entry, now) {
			delete(s.peers, pub)
			removed++
			continue
		}
		if earliest.IsZero() || entry.lastSeen.Before(earliest) {
			earliest = entry.lastSeen
		}
	}
	s.earliestLastSeen = earliest
	s.lastPrune = now
	return removed
}
