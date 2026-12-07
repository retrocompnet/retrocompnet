package store_test

import (
	"errors"
	"path/filepath"
	"strings"
	"sync"
	"testing"
	"time"

	"retrocomp.network/coord/store"
	"retrocomp.network/pkg/keytable"

	rcnpb "retrocomp.network/librcn-api"
)

type fakeClock struct {
	mu  sync.Mutex
	now time.Time
}

func (c *fakeClock) Now() time.Time {
	c.mu.Lock()
	defer c.mu.Unlock()
	return c.now
}

func (c *fakeClock) Advance(d time.Duration) {
	c.mu.Lock()
	defer c.mu.Unlock()
	c.now = c.now.Add(d)
}

func testWGKey(seed byte) [keytable.WGKeySize]byte {
	var k [keytable.WGKeySize]byte
	for i := range k {
		k[i] = seed + byte(i)
	}
	k[keytable.WGKeySize-1] &= 0x7f
	return k
}

func newTestStore(t *testing.T) (*store.MemoryStore, *keytable.Verifier, *fakeClock) {
	t.Helper()
	signer, err := keytable.GenerateSignerV1("coord-test-v1")
	if err != nil {
		t.Fatalf("GenerateSignerV1() error: %v", err)
	}
	verifier, err := keytable.NewVerifier(rcnpb.CryptoSuiteVersion_CRYPTO_SUITE_VERSION_V1, signer.PublicKeyV1())
	if err != nil {
		t.Fatalf("NewVerifier() error: %v", err)
	}
	clk := &fakeClock{now: time.Unix(1_700_000_000, 0).UTC()}
	st, err := store.NewMemoryStore(signer, 24*time.Hour, clk.Now)
	if err != nil {
		t.Fatalf("NewMemoryStore() error: %v", err)
	}
	return st, verifier, clk
}

func TestNewMemoryStoreValidation(t *testing.T) {
	t.Parallel()

	signer, err := keytable.GenerateSignerV1("coord-test-v1")
	if err != nil {
		t.Fatalf("GenerateSignerV1() error: %v", err)
	}

	if _, err := store.NewMemoryStore(nil, time.Hour, nil); !errors.Is(err, store.ErrInvalidConfig) {
		t.Errorf("NewMemoryStore(nil signer) error = %v, want %v", err, store.ErrInvalidConfig)
	}
	if _, err := store.NewMemoryStore(signer, 0, nil); !errors.Is(err, store.ErrInvalidConfig) {
		t.Errorf("NewMemoryStore(zero ttl) error = %v, want %v", err, store.ErrInvalidConfig)
	}
	st, err := store.NewMemoryStore(signer, time.Hour, nil)
	if err != nil {
		t.Fatalf("NewMemoryStore(default clock) error: %v", err)
	}
	if st.Latest() == nil {
		t.Fatal("Latest() returned nil on freshly initialized store")
	}
}

func TestMemoryStoreAllMutationsAndInvariants(t *testing.T) {
	t.Parallel()

	st, verifier, clk := newTestStore(t)

	var lastEpoch uint64
	verifyNext := func(t *testing.T, skt *rcnpb.SignedKeyTable) *rcnpb.KeyTable {
		t.Helper()
		kt, err := verifier.VerifySignedKeyTable(skt, clk.Now(), lastEpoch)
		if err != nil {
			t.Fatalf("VerifySignedKeyTable(lastEpoch=%d) error: %v", lastEpoch, err)
		}
		lastEpoch = kt.Epoch
		return kt
	}

	// 1. EnrollNode
	key1 := testWGKey(1)
	mgmt1 := keytable.IPv4(10, 253, 0, 1)
	skt, err := st.EnrollNode(1, key1, mgmt1, []*rcnpb.UnderlayEndpoint{{Host: "198.51.100.1", Port: 51820}}, "us-west")
	if err != nil {
		t.Fatalf("EnrollNode(1) error: %v", err)
	}
	kt := verifyNext(t, skt)
	if kt.Epoch != 1 || len(kt.Peers) != 1 || kt.Peers[0].NodeId != 1 {
		t.Fatalf("unexpected table after EnrollNode(1): epoch=%d peers=%d", kt.Epoch, len(kt.Peers))
	}

	// EnrollNode error invariants
	if _, err := st.EnrollNode(0, testWGKey(90), keytable.IPv4(10, 253, 0, 90), nil, ""); !errors.Is(err, store.ErrInvalidNodeID) {
		t.Errorf("EnrollNode(0) error = %v, want %v", err, store.ErrInvalidNodeID)
	}
	if _, err := st.EnrollNode(1, testWGKey(91), keytable.IPv4(10, 253, 0, 91), nil, ""); !errors.Is(err, store.ErrNodeExists) {
		t.Errorf("EnrollNode(dup node) error = %v, want %v", err, store.ErrNodeExists)
	}
	if _, err := st.EnrollNode(2, key1, keytable.IPv4(10, 253, 0, 2), nil, ""); !errors.Is(err, store.ErrKeyAlreadyUsed) {
		t.Errorf("EnrollNode(dup key) error = %v, want %v", err, store.ErrKeyAlreadyUsed)
	}
	if _, err := st.EnrollNode(2, testWGKey(2), keytable.IPv4(10, 128, 0, 1), nil, ""); !errors.Is(err, store.ErrInvalidIP) {
		t.Errorf("EnrollNode(wrong subnet) error = %v, want %v", err, store.ErrInvalidIP)
	}
	if _, err := st.EnrollNode(2, testWGKey(2), mgmt1, nil, ""); !errors.Is(err, store.ErrIPInUse) {
		t.Errorf("EnrollNode(dup mgmt IP) error = %v, want %v", err, store.ErrIPInUse)
	}
	if _, err := st.EnrollNode(2, testWGKey(2), keytable.IPv4(10, 253, 0, 2), []*rcnpb.UnderlayEndpoint{{Host: "", Port: 51820}}, ""); !errors.Is(err, store.ErrInvalidUnderlay) {
		t.Errorf("EnrollNode(bad underlay) error = %v, want %v", err, store.ErrInvalidUnderlay)
	}

	// Enroll node 2
	key2 := testWGKey(2)
	mgmt2 := keytable.IPv4(10, 253, 0, 2)
	skt, err = st.EnrollNode(2, key2, mgmt2, nil, "eu-central")
	if err != nil {
		t.Fatalf("EnrollNode(2) error: %v", err)
	}
	kt = verifyNext(t, skt)
	if kt.Epoch != 2 || len(kt.Peers) != 2 {
		t.Fatalf("after EnrollNode(2): epoch=%d peers=%d", kt.Epoch, len(kt.Peers))
	}

	// 2. AllocateClientIP
	clientIP1 := keytable.IPv4(10, 128, 1, 10)
	skt, err = st.AllocateClientIP(1, clientIP1)
	if err != nil {
		t.Fatalf("AllocateClientIP() error: %v", err)
	}
	kt = verifyNext(t, skt)
	idx, err := keytable.BuildIndex(kt)
	if err != nil {
		t.Fatalf("BuildIndex() error: %v", err)
	}
	if p, ok := idx.ByIP(clientIP1); !ok || p.NodeId != 1 {
		t.Fatalf("ByIP(clientIP1) = (%v, %v), want node 1", p, ok)
	}

	// AllocateClientIP error invariants
	if _, err := st.AllocateClientIP(99, keytable.IPv4(10, 128, 1, 11)); !errors.Is(err, store.ErrNodeNotFound) {
		t.Errorf("AllocateClientIP(unknown node) error = %v, want %v", err, store.ErrNodeNotFound)
	}
	if _, err := st.AllocateClientIP(1, keytable.IPv4(10, 253, 0, 99)); !errors.Is(err, store.ErrInvalidIP) {
		t.Errorf("AllocateClientIP(wrong subnet) error = %v, want %v", err, store.ErrInvalidIP)
	}
	if _, err := st.AllocateClientIP(2, clientIP1); !errors.Is(err, store.ErrIPInUse) {
		t.Errorf("AllocateClientIP(already used) error = %v, want %v", err, store.ErrIPInUse)
	}

	// 3. ReleaseClientIP
	if _, err := st.ReleaseClientIP(99, clientIP1); !errors.Is(err, store.ErrNodeNotFound) {
		t.Errorf("ReleaseClientIP(unknown node) error = %v, want %v", err, store.ErrNodeNotFound)
	}
	if _, err := st.ReleaseClientIP(2, clientIP1); !errors.Is(err, store.ErrIPNotOwned) {
		t.Errorf("ReleaseClientIP(not owned) error = %v, want %v", err, store.ErrIPNotOwned)
	}
	skt, err = st.ReleaseClientIP(1, clientIP1)
	if err != nil {
		t.Fatalf("ReleaseClientIP() error: %v", err)
	}
	kt = verifyNext(t, skt)
	idx, err = keytable.BuildIndex(kt)
	if err != nil {
		t.Fatalf("BuildIndex() error: %v", err)
	}
	if _, ok := idx.ByIP(clientIP1); ok {
		t.Fatalf("clientIP1 still present after ReleaseClientIP")
	}

	// Released IP can now be allocated to node 2.
	skt, err = st.AllocateClientIP(2, clientIP1)
	if err != nil {
		t.Fatalf("re-AllocateClientIP(node 2) error: %v", err)
	}
	verifyNext(t, skt)

	// 4. UpdateUnderlay
	if _, err := st.UpdateUnderlay(99, []*rcnpb.UnderlayEndpoint{{Host: "203.0.113.9", Port: 51820}}); !errors.Is(err, store.ErrNodeNotFound) {
		t.Errorf("UpdateUnderlay(unknown node) error = %v, want %v", err, store.ErrNodeNotFound)
	}
	if _, err := st.UpdateUnderlay(1, []*rcnpb.UnderlayEndpoint{{Host: "203.0.113.9", Port: 70000}}); !errors.Is(err, store.ErrInvalidUnderlay) {
		t.Errorf("UpdateUnderlay(invalid port) error = %v, want %v", err, store.ErrInvalidUnderlay)
	}
	skt, err = st.UpdateUnderlay(1, []*rcnpb.UnderlayEndpoint{{Host: "203.0.113.50", Port: 51821}})
	if err != nil {
		t.Fatalf("UpdateUnderlay(1) error: %v", err)
	}
	kt = verifyNext(t, skt)
	idx, err = keytable.BuildIndex(kt)
	if err != nil {
		t.Fatalf("BuildIndex() error: %v", err)
	}
	p1, ok := idx.ByNode(1)
	if !ok || len(p1.UnderlayEndpoints) != 1 || p1.UnderlayEndpoints[0].Host != "203.0.113.50" || p1.UnderlayEndpoints[0].Port != 51821 {
		t.Fatalf("unexpected underlay after UpdateUnderlay: %+v", p1)
	}

	// 5. RotateKey
	key1Rotated := testWGKey(11)
	if _, err := st.RotateKey(99, key1Rotated); !errors.Is(err, store.ErrNodeNotFound) {
		t.Errorf("RotateKey(unknown node) error = %v, want %v", err, store.ErrNodeNotFound)
	}
	if _, err := st.RotateKey(1, key2); !errors.Is(err, store.ErrKeyAlreadyUsed) {
		t.Errorf("RotateKey(in-use key) error = %v, want %v", err, store.ErrKeyAlreadyUsed)
	}
	clk.Advance(time.Hour)
	rotateTime := clk.Now()
	skt, err = st.RotateKey(1, key1Rotated)
	if err != nil {
		t.Fatalf("RotateKey(1) error: %v", err)
	}
	kt = verifyNext(t, skt)
	revEpoch, revAt, revoked := st.IsRevoked(key1)
	if !revoked || revEpoch != kt.Epoch || !revAt.Equal(rotateTime) {
		t.Fatalf("IsRevoked(old key1) = (%d, %v, %v), want (%d, %v, true)", revEpoch, revAt, revoked, kt.Epoch, rotateTime)
	}
	if _, _, revoked := st.IsRevoked(key1Rotated); revoked {
		t.Fatal("IsRevoked(new key1Rotated) = true, want false")
	}
	// Cannot rotate back to a revoked key or enroll a new node with a revoked key.
	if _, err := st.RotateKey(1, key1); !errors.Is(err, store.ErrKeyAlreadyUsed) {
		t.Errorf("RotateKey(revoked key) error = %v, want %v", err, store.ErrKeyAlreadyUsed)
	}
	if _, err := st.EnrollNode(3, key1, keytable.IPv4(10, 253, 0, 3), nil, ""); !errors.Is(err, store.ErrKeyAlreadyUsed) {
		t.Errorf("EnrollNode(revoked key) error = %v, want %v", err, store.ErrKeyAlreadyUsed)
	}

	// 6. RevokeNode
	if _, err := st.RevokeNode(99); !errors.Is(err, store.ErrNodeNotFound) {
		t.Errorf("RevokeNode(unknown node) error = %v, want %v", err, store.ErrNodeNotFound)
	}
	clk.Advance(time.Hour)
	revokeTime := clk.Now()
	skt, err = st.RevokeNode(2)
	if err != nil {
		t.Fatalf("RevokeNode(2) error: %v", err)
	}
	kt = verifyNext(t, skt)
	if len(kt.Peers) != 1 || kt.Peers[0].NodeId != 1 {
		t.Fatalf("after RevokeNode(2): peers=%+v, want only node 1", kt.Peers)
	}
	revEpoch, revAt, revoked = st.IsRevoked(key2)
	if !revoked || revEpoch != kt.Epoch || !revAt.Equal(revokeTime) {
		t.Fatalf("IsRevoked(key2) = (%d, %v, %v), want (%d, %v, true)", revEpoch, revAt, revoked, kt.Epoch, revokeTime)
	}
	if _, err := st.EnrollNode(4, key2, keytable.IPv4(10, 253, 0, 4), nil, ""); !errors.Is(err, store.ErrKeyAlreadyUsed) {
		t.Errorf("EnrollNode(revoked key2) error = %v, want %v", err, store.ErrKeyAlreadyUsed)
	}

	// 7. Lease expiry & RefreshLease
	stale := st.Latest()
	clk.Advance(25 * time.Hour)
	if _, err := verifier.VerifySignedKeyTable(stale, clk.Now(), lastEpoch-1); !errors.Is(err, keytable.ErrLeaseExpired) {
		t.Errorf("VerifySignedKeyTable(expired stale table) error = %v, want %v", err, keytable.ErrLeaseExpired)
	}
	refreshed, err := st.RefreshLease()
	if err != nil {
		t.Fatalf("RefreshLease() error: %v", err)
	}
	kt = verifyNext(t, refreshed)
	if kt.ExpiresAtUnix != clk.Now().Add(24*time.Hour).Unix() {
		t.Errorf("refreshed ExpiresAtUnix = %d, want %d", kt.ExpiresAtUnix, clk.Now().Add(24*time.Hour).Unix())
	}
}

func TestMemoryStoreSubscribeLatestWins(t *testing.T) {
	t.Parallel()

	st, verifier, clk := newTestStore(t)

	ch, unsub := st.Subscribe()
	defer unsub()

	// Perform three rapid mutations without reading from ch.
	// Latest-wins semantics must never block the store and must deliver epoch 3.
	if _, err := st.EnrollNode(1, testWGKey(1), keytable.IPv4(10, 253, 0, 1), nil, ""); err != nil {
		t.Fatalf("EnrollNode(1) error: %v", err)
	}
	if _, err := st.EnrollNode(2, testWGKey(2), keytable.IPv4(10, 253, 0, 2), nil, ""); err != nil {
		t.Fatalf("EnrollNode(2) error: %v", err)
	}
	if _, err := st.RefreshLease(); err != nil {
		t.Fatalf("RefreshLease() error: %v", err)
	}

	select {
	case skt, ok := <-ch:
		if !ok {
			t.Fatal("subscription channel closed unexpectedly")
		}
		kt, err := verifier.VerifySignedKeyTable(skt, clk.Now(), 0)
		if err != nil {
			t.Fatalf("VerifySignedKeyTable() error: %v", err)
		}
		if kt.Epoch != 3 {
			t.Errorf("received epoch = %d, want 3 (latest-wins)", kt.Epoch)
		}
	case <-time.After(time.Second):
		t.Fatal("timed out waiting for broadcast update")
	}

	// Unsubscribe closes the channel and is idempotent.
	unsub()
	unsub()
	if _, ok := <-ch; ok {
		t.Error("expected closed channel after unsubscribe")
	}
}

func TestMemoryStoreBumpEpoch(t *testing.T) {
	t.Parallel()

	st, verifier, clk := newTestStore(t)
	if _, err := st.EnrollNode(1, testWGKey(1), keytable.IPv4(10, 253, 0, 1), nil, "us-east"); err != nil {
		t.Fatalf("EnrollNode(1) error: %v", err)
	}
	if _, err := st.EnrollNode(2, testWGKey(2), keytable.IPv4(10, 253, 0, 2), nil, "us-west"); err != nil {
		t.Fatalf("EnrollNode(2) error: %v", err)
	}

	// Reject target epochs <= current epoch (2).
	for _, bad := range []uint64{0, 1, 2} {
		if _, err := st.BumpEpoch(bad); !errors.Is(err, store.ErrInvalidInput) {
			t.Errorf("BumpEpoch(%d) error = %v, want %v", bad, err, store.ErrInvalidInput)
		}
	}

	ch, unsub := st.Subscribe()
	defer unsub()

	clk.Advance(10 * time.Minute)
	bumped, err := st.BumpEpoch(100)
	if err != nil {
		t.Fatalf("BumpEpoch(100) error: %v", err)
	}
	kt, err := verifier.VerifySignedKeyTable(bumped, clk.Now(), 2)
	if err != nil {
		t.Fatalf("VerifySignedKeyTable(100) error: %v", err)
	}
	if kt.Epoch != 100 || len(kt.Peers) != 2 {
		t.Fatalf("BumpEpoch(100) = (epoch=%d, peers=%d), want (100, 2)", kt.Epoch, len(kt.Peers))
	}
	if kt.IssuedAtUnix != clk.Now().Unix() || kt.ExpiresAtUnix != clk.Now().Add(24*time.Hour).Unix() {
		t.Errorf("BumpEpoch(100) lease = [%d, %d], want [%d, %d]",
			kt.IssuedAtUnix, kt.ExpiresAtUnix, clk.Now().Unix(), clk.Now().Add(24*time.Hour).Unix())
	}

	// Subscriber receives the bumped snapshot.
	select {
	case subSKT := <-ch:
		subKT, vErr := verifier.VerifySignedKeyTable(subSKT, clk.Now(), 2)
		if vErr != nil || subKT.Epoch != 100 {
			t.Fatalf("subscriber received (%+v, %v), want epoch 100", subKT, vErr)
		}
	case <-time.After(time.Second):
		t.Fatal("timed out waiting for subscriber broadcast on BumpEpoch")
	}

	// DeltaSince(2) is recorded for incremental catchup from epoch 2 -> 100.
	if _, ok := st.DeltaSince(2); !ok {
		t.Error("DeltaSince(2) = false after BumpEpoch(100), want true")
	}

	// Subsequent mutations advance monotonically from 100 -> 101.
	nextSKT, err := st.RefreshLease()
	if err != nil {
		t.Fatalf("RefreshLease() after BumpEpoch error: %v", err)
	}
	nextKT, err := verifier.VerifySignedKeyTable(nextSKT, clk.Now(), 100)
	if err != nil {
		t.Fatalf("VerifySignedKeyTable(101) error: %v", err)
	}
	if nextKT.Epoch != 101 {
		t.Errorf("RefreshLease() epoch after BumpEpoch(100) = %d, want 101", nextKT.Epoch)
	}
}

func TestStoreEnrollNodeRelayRegionValidation(t *testing.T) {
	t.Parallel()

	validRegions := []struct {
		name   string
		region string
	}{
		{name: "empty", region: ""},
		{name: "us_west", region: "us-west"},
		{name: "eu_central_1", region: "eu-central-1"},
		{name: "single_char", region: "a"},
		{name: "max_64_chars", region: strings.Repeat("r", keytable.MaxRelayRegionLen)},
	}

	invalidRegions := []struct {
		name   string
		region string
	}{
		{name: "oversized_65_chars", region: strings.Repeat("r", keytable.MaxRelayRegionLen+1)},
		{name: "uppercase", region: "US-West"},
		{name: "leading_hyphen", region: "-us-west"},
		{name: "trailing_hyphen", region: "us-west-"},
		{name: "single_hyphen", region: "-"},
		{name: "interior_space", region: "us west"},
		{name: "newline", region: "us-west\n"},
		{name: "tab", region: "us-west\t"},
		{name: "nul_byte", region: "us-west\x00"},
		{name: "control_char", region: "us-west\x1b"},
		{name: "underscore", region: "us_west"},
	}

	backends := []struct {
		name      string
		makeStore func(t *testing.T) (store.Store, *keytable.Verifier, *fakeClock)
	}{
		{
			name: "memory",
			makeStore: func(t *testing.T) (store.Store, *keytable.Verifier, *fakeClock) {
				t.Helper()
				return newTestStore(t)
			},
		},
		{
			name: "sqlite",
			makeStore: func(t *testing.T) (store.Store, *keytable.Verifier, *fakeClock) {
				t.Helper()
				signer, err := keytable.GenerateSignerV1("coord-sqlite-region-v1")
				if err != nil {
					t.Fatalf("GenerateSignerV1() error: %v", err)
				}
				verifier, err := keytable.NewVerifier(rcnpb.CryptoSuiteVersion_CRYPTO_SUITE_VERSION_V1, signer.PublicKeyV1())
				if err != nil {
					t.Fatalf("NewVerifier() error: %v", err)
				}
				clk := &fakeClock{now: time.Unix(1_700_000_000, 0).UTC()}
				dbPath := filepath.Join(t.TempDir(), "coord.db")
				st, err := store.NewSQLiteStore(dbPath, signer, 24*time.Hour, clk.Now)
				if err != nil {
					t.Fatalf("NewSQLiteStore() error: %v", err)
				}
				t.Cleanup(func() {
					if closeErr := st.Close(); closeErr != nil {
						t.Errorf("SQLiteStore.Close() error: %v", closeErr)
					}
				})
				return st, verifier, clk
			},
		},
	}

	for _, b := range backends {
		t.Run(b.name, func(t *testing.T) {
			t.Parallel()
			st, verifier, clk := b.makeStore(t)

			// Reject every invalid region upfront without mutating store state.
			for _, tc := range invalidRegions {
				t.Run("invalid_"+tc.name, func(t *testing.T) {
					if _, err := st.EnrollNode(1, testWGKey(1), keytable.IPv4(10, 253, 0, 1), nil, tc.region); !errors.Is(err, store.ErrInvalidInput) || !errors.Is(err, keytable.ErrInvalidRelayRegion) {
						t.Errorf("EnrollNode(region=%q) error = %v, want ErrInvalidInput + ErrInvalidRelayRegion", tc.region, err)
					}
				})
			}

			peers, err := st.ListPeers()
			if err != nil {
				t.Fatalf("ListPeers() after invalid regions error: %v", err)
			}
			if len(peers) != 0 {
				t.Fatalf("ListPeers() after invalid regions = %d peers, want 0", len(peers))
			}

			// Every valid region enrolls cleanly (reusing nodeID 1/key 1 proves the
			// prior rejected calls left zero partial state).
			var lastEpoch uint64
			for i, tc := range validRegions {
				nodeID := uint64(i + 1)
				skt, err := st.EnrollNode(nodeID, testWGKey(byte(i+1)), keytable.IPv4(10, 253, 0, byte(i+1)), nil, tc.region)
				if err != nil {
					t.Fatalf("EnrollNode(node=%d, region=%q) unexpected error: %v", nodeID, tc.region, err)
				}
				kt, err := verifier.VerifySignedKeyTable(skt, clk.Now(), lastEpoch)
				if err != nil {
					t.Fatalf("VerifySignedKeyTable(node=%d, region=%q) error: %v", nodeID, tc.region, err)
				}
				lastEpoch = kt.Epoch
				idx, err := keytable.BuildIndex(kt)
				if err != nil {
					t.Fatalf("BuildIndex(node=%d) error: %v", nodeID, err)
				}
				rec, ok := idx.ByNode(nodeID)
				if !ok || rec.GetRelayRegion() != tc.region {
					t.Errorf("ByNode(%d).RelayRegion = (%q, %v), want (%q, true)", nodeID, rec.GetRelayRegion(), ok, tc.region)
				}
			}
		})
	}
}
