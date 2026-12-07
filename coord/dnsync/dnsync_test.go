package dnsync_test

import (
	"context"
	"errors"
	"fmt"
	"math/rand/v2"
	"os"
	"strconv"
	"sync"
	"testing"
	"time"

	"retrocomp.network/coord/dnsync"
	"retrocomp.network/coord/store"
	rcnpb "retrocomp.network/librcn-api"
	rcndns "retrocomp.network/pkg/dns"
	"retrocomp.network/pkg/keytable"
)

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

func testWGKey(seed uint64) [keytable.WGKeySize]byte {
	var k [keytable.WGKeySize]byte
	for i := range k {
		k[i] = byte(seed + uint64(i*7+3))
	}
	k[0] = byte(seed)
	k[1] = byte(seed >> 8)
	k[keytable.WGKeySize-1] &= 0x7f
	return k
}

func newTestMemoryStore(t *testing.T) *store.MemoryStore {
	t.Helper()
	signer, err := keytable.GenerateSignerV1("dnsync-test-v1")
	if err != nil {
		t.Fatalf("GenerateSignerV1() error: %v", err)
	}
	st, err := store.NewMemoryStore(signer, time.Hour, time.Now)
	if err != nil {
		t.Fatalf("NewMemoryStore() error: %v", err)
	}
	t.Cleanup(func() {
		if closeErr := st.Close(); closeErr != nil {
			t.Errorf("MemoryStore.Close() error: %v", closeErr)
		}
	})
	return st
}

func TestNewValidation(t *testing.T) {
	t.Parallel()

	st := newTestMemoryStore(t)
	zone := rcndns.NewCentralRCNZone()

	tests := []struct {
		name string
		cfg  dnsync.Config
	}{
		{name: "nil_store", cfg: dnsync.Config{Zone: zone}},
		{name: "nil_zone", cfg: dnsync.Config{Store: st}},
		{name: "bad_suffix_dots", cfg: dnsync.Config{Store: st, Zone: zone, UserZoneSuffix: "..bad.."}},
		{name: "root_suffix", cfg: dnsync.Config{Store: st, Zone: zone, UserZoneSuffix: "."}},
	}
	for _, tt := range tests {
		t.Run(tt.name, func(t *testing.T) {
			t.Parallel()
			if _, err := dnsync.New(tt.cfg); !errors.Is(err, dnsync.ErrInvalidConfig) {
				t.Errorf("New(%s) error = %v, want %v", tt.name, err, dnsync.ErrInvalidConfig)
			}
		})
	}
}

func TestSyncLifecycleEnrollRenameClearRevoke(t *testing.T) {
	t.Parallel()

	ctx, cancel := context.WithTimeout(t.Context(), 5*time.Second)
	defer cancel()

	st := newTestMemoryStore(t)
	zone := rcndns.NewCentralRCNZone()

	// Pre-enroll node 1 (no username yet) and node 2 (with username "alice")
	// BEFORE Run starts to verify initial SyncOnce picks up existing peers.
	if _, err := st.EnrollNode(1, testWGKey(1), keytable.IPv4(10, 253, 0, 1), nil, "us-east"); err != nil {
		t.Fatalf("EnrollNode(1) error: %v", err)
	}
	if _, err := st.EnrollNode(2, testWGKey(2), keytable.IPv4(10, 253, 0, 2), nil, "us-west"); err != nil {
		t.Fatalf("EnrollNode(2) error: %v", err)
	}
	if _, err := st.SetUsername(2, "alice"); err != nil {
		t.Fatalf("SetUsername(2, alice) error: %v", err)
	}

	s, err := dnsync.New(dnsync.Config{
		Store:           st,
		Zone:            zone,
		EndpointDNSPort: 5353,
	})
	if err != nil {
		t.Fatalf("dnsync.New() error: %v", err)
	}

	runCtx, cancelRun := context.WithCancel(ctx)
	var wg sync.WaitGroup
	runErrCh := make(chan error, 1)
	wg.Add(1)
	go func() {
		defer wg.Done()
		runErrCh <- s.Run(runCtx)
	}()
	t.Cleanup(func() {
		cancelRun()
		wg.Wait()
	})

	// 1. Initial sync exposes only alice (node 1 has no username and is skipped).
	if err := s.WaitForZone(ctx, "alice.user.i.retrocomp.network.", true); err != nil {
		t.Fatalf("WaitForZone(alice, true) error: %v", err)
	}
	if err := s.WaitForDelegationCount(ctx, 1); err != nil {
		t.Fatalf("WaitForDelegationCount(1) error: %v", err)
	}
	del, ok := zone.FindDelegation("apple2.alice.user.i.retrocomp.network.")
	if !ok {
		t.Fatal("expected delegation for alice.user.i.retrocomp.network.")
	}
	wantDel := rcndns.Delegation{
		Zone:           "alice.user.i.retrocomp.network.",
		NameserverAddr: "10.253.0.2:5353",
		NameserverHost: "ns.alice.user.i.retrocomp.network.",
		GlueIP:         keytable.IPv4(10, 253, 0, 2),
	}
	if del != wantDel {
		t.Errorf("FindDelegation(alice) = %+v, want %+v", del, wantDel)
	}

	// 2. Assign username "bob" to node 1 -> bob delegation appears live.
	if _, err := st.SetUsername(1, "bob"); err != nil {
		t.Fatalf("SetUsername(1, bob) error: %v", err)
	}
	if err := s.WaitForZone(ctx, "bob.user.i.retrocomp.network.", true); err != nil {
		t.Fatalf("WaitForZone(bob, true) error: %v", err)
	}
	if err := s.WaitForDelegationCount(ctx, 2); err != nil {
		t.Fatalf("WaitForDelegationCount(2) error: %v", err)
	}

	// 3. Rename node 1 from "bob" -> "charlie" -> old zone gone, new zone present.
	if _, err := st.SetUsername(1, "charlie"); err != nil {
		t.Fatalf("SetUsername(1, charlie) error: %v", err)
	}
	if err := s.WaitForZone(ctx, "charlie.user.i.retrocomp.network.", true); err != nil {
		t.Fatalf("WaitForZone(charlie, true) error: %v", err)
	}
	if _, ok := zone.FindDelegation("host.bob.user.i.retrocomp.network."); ok {
		t.Error("stale bob.user.i.retrocomp.network. delegation still present after rename")
	}

	// 4. Clear node 2's username -> alice delegation removed immediately.
	if _, err := st.SetUsername(2, ""); err != nil {
		t.Fatalf("SetUsername(2, clear) error: %v", err)
	}
	if err := s.WaitForZone(ctx, "alice.user.i.retrocomp.network.", false); err != nil {
		t.Fatalf("WaitForZone(alice, false) error: %v", err)
	}
	if got := s.DelegatedUsers.Load(); got != 1 {
		t.Errorf("DelegatedUsers = %d, want 1", got)
	}

	// 5. Revoke node 1 -> charlie delegation immediately removed.
	if _, err := st.RevokeNode(1); err != nil {
		t.Fatalf("RevokeNode(1) error: %v", err)
	}
	if err := s.WaitForZone(ctx, "charlie.user.i.retrocomp.network.", false); err != nil {
		t.Fatalf("WaitForZone(charlie, false) error: %v", err)
	}
	if err := s.WaitForDelegationCount(ctx, 0); err != nil {
		t.Fatalf("WaitForDelegationCount(0) error: %v", err)
	}
	if s.SyncCount.Load() < 5 {
		t.Errorf("SyncCount = %d, want >= 5", s.SyncCount.Load())
	}

	// Graceful stop on context cancellation.
	cancelRun()
	if err := <-runErrCh; !errors.Is(err, context.Canceled) {
		t.Errorf("Run() exit error = %v, want context.Canceled", err)
	}
}

func TestGenerativeDynamicDNSDelegationSync(t *testing.T) {
	t.Parallel()

	seed := genSeed(t)
	rng := rand.New(rand.NewPCG(seed, seed^0xD15_5EED_0001))

	st := newTestMemoryStore(t)
	zone := rcndns.NewCentralRCNZone()
	s, err := dnsync.New(dnsync.Config{
		Store: st,
		Zone:  zone,
		AddrResolver: func(peer *rcnpb.PeerRecord) string {
			return fmt.Sprintf("127.0.0.1:%d", 10000+peer.NodeId)
		},
	})
	if err != nil {
		t.Fatalf("dnsync.New() error: %v", err)
	}

	namePool := []string{"alice", "bob", "charlie", "dana", "eve", "frank", "grace", "heidi", "ivan", "judy", "mallory", "oscar"}

	type modelPeer struct {
		mgmtIP   uint32
		username string
	}
	active := make(map[uint64]*modelPeer)
	var activeIDs []uint64
	var nextNodeID uint64 = 1

	for step := range 200 {
		op := rng.IntN(100)
		switch {
		case len(activeIDs) == 0 || op < 35:
			// EnrollNode with a fresh node ID and management IP.
			nid := nextNodeID
			nextNodeID++
			mgmtIP := keytable.IPv4(10, 253, byte(nid>>8), byte(nid&0xFF))
			if _, err := st.EnrollNode(nid, testWGKey(nid), mgmtIP, nil, "us-east"); err != nil {
				t.Fatalf("seed=%d step=%d EnrollNode(%d) error: %v", seed, step, nid, err)
			}
			active[nid] = &modelPeer{mgmtIP: mgmtIP}
			activeIDs = append(activeIDs, nid)

		case op < 80:
			// SetUsername (assign, rename, duplicate attempt, or clear).
			nid := activeIDs[rng.IntN(len(activeIDs))]
			var candidate string
			if rng.IntN(5) != 0 {
				candidate = namePool[rng.IntN(len(namePool))]
			}

			// Determine expected collision in reference model.
			collision := false
			if candidate != "" {
				for otherID, mp := range active {
					if otherID != nid && mp.username == candidate {
						collision = true
						break
					}
				}
			}

			_, err := st.SetUsername(nid, candidate)
			if collision {
				if !errors.Is(err, store.ErrUsernameInUse) {
					t.Fatalf("seed=%d step=%d SetUsername(%d, %q) error = %v, want ErrUsernameInUse", seed, step, nid, candidate, err)
				}
			} else {
				if err != nil {
					t.Fatalf("seed=%d step=%d SetUsername(%d, %q) unexpected error: %v", seed, step, nid, candidate, err)
				}
				active[nid].username = candidate
			}

		default:
			// RevokeNode.
			pick := rng.IntN(len(activeIDs))
			nid := activeIDs[pick]
			if _, err := st.RevokeNode(nid); err != nil {
				t.Fatalf("seed=%d step=%d RevokeNode(%d) error: %v", seed, step, nid, err)
			}
			delete(active, nid)
			activeIDs[pick] = activeIDs[len(activeIDs)-1]
			activeIDs = activeIDs[:len(activeIDs)-1]
		}

		// Sync and assert exact 1:1 correspondence with active named peers and
		// zero stale delegations for revoked/renamed/cleared peers.
		count, err := s.SyncOnce()
		if err != nil {
			t.Fatalf("seed=%d step=%d SyncOnce() error: %v", seed, step, err)
		}

		expectedByZone := make(map[string]rcndns.Delegation)
		for nid, mp := range active {
			if mp.username == "" {
				continue
			}
			z := mp.username + "." + dnsync.DefaultUserZoneSuffix
			expectedByZone[z] = rcndns.Delegation{
				Zone:           z,
				NameserverHost: "ns." + z,
				GlueIP:         mp.mgmtIP,
				NameserverAddr: fmt.Sprintf("127.0.0.1:%d", 10000+nid),
			}
		}

		if count != len(expectedByZone) {
			t.Fatalf("seed=%d step=%d SyncOnce() count = %d, want %d", seed, step, count, len(expectedByZone))
		}
		if got := int(s.DelegatedUsers.Load()); got != len(expectedByZone) {
			t.Fatalf("seed=%d step=%d DelegatedUsers = %d, want %d", seed, step, got, len(expectedByZone))
		}
		if listed := zone.ListDelegations(); len(listed) != len(expectedByZone) {
			t.Fatalf("seed=%d step=%d ListDelegations() len = %d, want %d", seed, step, len(listed), len(expectedByZone))
		}

		// Check every username in the pool via ZoneStore.FindDelegation.
		for _, uname := range namePool {
			z := uname + "." + dnsync.DefaultUserZoneSuffix
			qname := "host." + z
			gotDel, ok := zone.FindDelegation(qname)
			wantDel, shouldExist := expectedByZone[z]
			if ok != shouldExist {
				t.Fatalf("seed=%d step=%d FindDelegation(%q) ok = %v, want %v (got=%+v)", seed, step, qname, ok, shouldExist, gotDel)
			}
			if shouldExist && gotDel != wantDel {
				t.Fatalf("seed=%d step=%d FindDelegation(%q) = %+v, want %+v", seed, step, qname, gotDel, wantDel)
			}
		}
	}
}

type stubPeerStore struct {
	store.Store
	mu     sync.Mutex
	peers  []*rcnpb.PeerRecord
	err    error
	subCh  chan *rcnpb.SignedKeyTable
	closed bool
}

func (s *stubPeerStore) ListPeers() ([]*rcnpb.PeerRecord, error) {
	s.mu.Lock()
	defer s.mu.Unlock()
	if s.err != nil {
		return nil, s.err
	}
	return s.peers, nil
}

func (s *stubPeerStore) Subscribe() (<-chan *rcnpb.SignedKeyTable, func()) {
	return s.subCh, func() {}
}

func TestSyncOnceFiltersInvalidUsernameAndNonMgmtIP(t *testing.T) {
	t.Parallel()

	stub := &stubPeerStore{
		peers: []*rcnpb.PeerRecord{
			{NodeId: 1, Username: "alice", MgmtIp: &rcnpb.Ipv4Address{Address: keytable.IPv4(10, 253, 0, 1)}},
			{NodeId: 2, Username: "Bad_Upper", MgmtIp: &rcnpb.Ipv4Address{Address: keytable.IPv4(10, 253, 0, 2)}},
			{NodeId: 3, Username: "evil.sub", MgmtIp: &rcnpb.Ipv4Address{Address: keytable.IPv4(10, 253, 0, 3)}},
			{NodeId: 4, Username: "bob", MgmtIp: &rcnpb.Ipv4Address{Address: keytable.IPv4(10, 128, 0, 4)}},
			{NodeId: 5, Username: "charlie", MgmtIp: &rcnpb.Ipv4Address{Address: keytable.IPv4(192, 168, 1, 5)}},
		},
		subCh: make(chan *rcnpb.SignedKeyTable, 4),
	}
	zone := rcndns.NewCentralRCNZone()
	s, err := dnsync.New(dnsync.Config{Store: stub, Zone: zone})
	if err != nil {
		t.Fatalf("dnsync.New() error: %v", err)
	}

	count, err := s.SyncOnce()
	if err != nil {
		t.Fatalf("SyncOnce() error: %v", err)
	}
	if count != 1 {
		t.Fatalf("SyncOnce() count = %d, want 1 (only valid alice)", count)
	}
	if _, ok := zone.FindDelegation("host.alice.user.i.retrocomp.network."); !ok {
		t.Fatal("expected valid delegation for alice")
	}
	for _, bad := range []string{
		"host.bob.user.i.retrocomp.network.",
		"host.charlie.user.i.retrocomp.network.",
		"host.evil.sub.user.i.retrocomp.network.",
	} {
		if _, ok := zone.FindDelegation(bad); ok {
			t.Errorf("unexpected delegation installed for %q", bad)
		}
	}
}

func TestRunContinuesOnTransientSyncErrors(t *testing.T) {
	t.Parallel()

	stub := &stubPeerStore{
		err:   errors.New("transient sqlite busy"),
		subCh: make(chan *rcnpb.SignedKeyTable, 4),
	}
	zone := rcndns.NewCentralRCNZone()
	s, err := dnsync.New(dnsync.Config{Store: stub, Zone: zone})
	if err != nil {
		t.Fatalf("dnsync.New() error: %v", err)
	}

	runCtx, cancelRun := context.WithCancel(t.Context())
	defer cancelRun()
	runErrCh := make(chan error, 1)
	go func() { runErrCh <- s.Run(runCtx) }()

	// Trigger a second transient error on update and verify Run stays alive.
	stub.subCh <- &rcnpb.SignedKeyTable{}
	deadline := time.Now().Add(2 * time.Second)
	for s.SyncErrors.Load() < 2 && time.Now().Before(deadline) {
		time.Sleep(5 * time.Millisecond)
	}
	if got := s.SyncErrors.Load(); got < 2 {
		t.Fatalf("SyncErrors = %d, want >= 2", got)
	}
	select {
	case runErr := <-runErrCh:
		t.Fatalf("Run() exited prematurely on transient error: %v", runErr)
	default:
	}

	// Recover store and publish an update; Run must sync cleanly without restarting.
	stub.mu.Lock()
	stub.err = nil
	stub.peers = []*rcnpb.PeerRecord{
		{NodeId: 1, Username: "alice", MgmtIp: &rcnpb.Ipv4Address{Address: keytable.IPv4(10, 253, 0, 1)}},
	}
	stub.mu.Unlock()
	stub.subCh <- &rcnpb.SignedKeyTable{}

	waitCtx, waitCancel := context.WithTimeout(t.Context(), 2*time.Second)
	defer waitCancel()
	if err := s.WaitForZone(waitCtx, "alice.user.i.retrocomp.network.", true); err != nil {
		t.Fatalf("WaitForZone(alice) after recovery error: %v", err)
	}

	cancelRun()
	if err := <-runErrCh; !errors.Is(err, context.Canceled) {
		t.Fatalf("Run() exit error = %v, want context.Canceled", err)
	}
}

func TestRunAutoRetriesTransientErrorsWithoutNewUpdates(t *testing.T) {
	t.Parallel()

	stub := &stubPeerStore{
		err:   errors.New("transient sqlite busy"),
		subCh: make(chan *rcnpb.SignedKeyTable, 4),
	}
	zone := rcndns.NewCentralRCNZone()
	s, err := dnsync.New(dnsync.Config{
		Store:         stub,
		Zone:          zone,
		RetryInterval: 20 * time.Millisecond,
	})
	if err != nil {
		t.Fatalf("dnsync.New() error: %v", err)
	}

	runCtx, cancelRun := context.WithCancel(t.Context())
	defer cancelRun()
	runErrCh := make(chan error, 1)
	go func() { runErrCh <- s.Run(runCtx) }()

	// Wait for initial failure + at least one automatic timer retry (no store update sent).
	deadline := time.Now().Add(2 * time.Second)
	for s.SyncErrors.Load() < 2 && time.Now().Before(deadline) {
		time.Sleep(5 * time.Millisecond)
	}
	if got := s.SyncErrors.Load(); got < 2 {
		t.Fatalf("SyncErrors = %d, want >= 2 from automatic retry timer", got)
	}

	// Clear the transient error WITHOUT publishing any new store update.
	// The retry timer must automatically re-run SyncOnce and install alice.
	stub.mu.Lock()
	stub.err = nil
	stub.peers = []*rcnpb.PeerRecord{
		{NodeId: 1, Username: "alice", MgmtIp: &rcnpb.Ipv4Address{Address: keytable.IPv4(10, 253, 0, 1)}},
	}
	stub.mu.Unlock()

	waitCtx, waitCancel := context.WithTimeout(t.Context(), 2*time.Second)
	defer waitCancel()
	if err := s.WaitForZone(waitCtx, "alice.user.i.retrocomp.network.", true); err != nil {
		t.Fatalf("WaitForZone(alice) via automatic retry error: %v", err)
	}

	// Verify a subsequent transient error on an update also auto-retries without another update.
	stub.mu.Lock()
	stub.err = errors.New("transient busy on update")
	stub.mu.Unlock()
	errorsBefore := s.SyncErrors.Load()
	stub.subCh <- &rcnpb.SignedKeyTable{}

	deadline = time.Now().Add(2 * time.Second)
	for s.SyncErrors.Load() < errorsBefore+2 && time.Now().Before(deadline) {
		time.Sleep(5 * time.Millisecond)
	}
	if got := s.SyncErrors.Load(); got < errorsBefore+2 {
		t.Fatalf("SyncErrors after update error = %d, want >= %d", got, errorsBefore+2)
	}

	stub.mu.Lock()
	stub.err = nil
	stub.peers = []*rcnpb.PeerRecord{
		{NodeId: 1, Username: "bob", MgmtIp: &rcnpb.Ipv4Address{Address: keytable.IPv4(10, 253, 0, 1)}},
	}
	stub.mu.Unlock()

	waitCtx2, waitCancel2 := context.WithTimeout(t.Context(), 2*time.Second)
	defer waitCancel2()
	if err := s.WaitForZone(waitCtx2, "bob.user.i.retrocomp.network.", true); err != nil {
		t.Fatalf("WaitForZone(bob) via automatic retry error: %v", err)
	}

	cancelRun()
	if err := <-runErrCh; !errors.Is(err, context.Canceled) {
		t.Fatalf("Run() exit error = %v, want context.Canceled", err)
	}
}

func TestRunUsesInternalSubscriptionWhenPublicCapSaturated(t *testing.T) {
	t.Parallel()

	st := newTestMemoryStore(t)
	st.SetMaxSubscribers(1)

	// Saturate the public subscriber cap.
	_, unsubPublic, err := st.TrySubscribe()
	if err != nil {
		t.Fatalf("TrySubscribe(1) error: %v", err)
	}
	defer unsubPublic()
	if _, _, err := st.TrySubscribe(); !errors.Is(err, store.ErrTooManySubscribers) {
		t.Fatalf("TrySubscribe(2) error = %v, want %v", err, store.ErrTooManySubscribers)
	}

	zone := rcndns.NewCentralRCNZone()
	s, err := dnsync.New(dnsync.Config{Store: st, Zone: zone})
	if err != nil {
		t.Fatalf("dnsync.New() error: %v", err)
	}

	runCtx, cancelRun := context.WithCancel(t.Context())
	defer cancelRun()
	runErrCh := make(chan error, 1)
	go func() { runErrCh <- s.Run(runCtx) }()

	// Enroll a named peer while public watch cap is saturated; dnsync must still receive it.
	if _, err := st.EnrollNode(1, testWGKey(99), keytable.IPv4(10, 253, 9, 1), nil, "us-east"); err != nil {
		t.Fatalf("EnrollNode(1) error: %v", err)
	}
	if _, err := st.SetUsername(1, "alice"); err != nil {
		t.Fatalf("SetUsername(1, alice) error: %v", err)
	}

	waitCtx, waitCancel := context.WithTimeout(t.Context(), 2*time.Second)
	defer waitCancel()
	if err := s.WaitForZone(waitCtx, "alice.user.i.retrocomp.network.", true); err != nil {
		t.Fatalf("WaitForZone(alice) under saturated public subscriber cap error: %v", err)
	}

	cancelRun()
	if err := <-runErrCh; !errors.Is(err, context.Canceled) {
		t.Fatalf("Run() exit error = %v, want context.Canceled", err)
	}
}
