package crdt_test

import (
	"bytes"
	"encoding/binary"
	"errors"
	"fmt"
	"math/rand/v2"
	"os"
	"slices"
	"strconv"
	"sync"
	"testing"
	"time"

	rcnpb "retrocomp.network/librcn-api"
	"retrocomp.network/pkg/crdt"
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

func testSignerAndVerifier(t *testing.T, keyID string) (*keytable.SignerV1, *keytable.Verifier) {
	t.Helper()
	signer, err := keytable.GenerateSignerV1(keyID)
	if err != nil {
		t.Fatalf("GenerateSignerV1(%q) error: %v", keyID, err)
	}
	verifier, err := keytable.NewVerifier(rcnpb.CryptoSuiteVersion_CRYPTO_SUITE_VERSION_V1, signer.PublicKeyV1())
	if err != nil {
		t.Fatalf("NewVerifier() error: %v", err)
	}
	return signer, verifier
}

func makeKey(seed byte) [32]byte {
	var k [32]byte
	for i := range k {
		k[i] = seed + byte(i*7)
	}
	return k
}

func certEqual(a, b *crdt.RevocationCertificate) bool {
	if a == nil || b == nil {
		return a == b
	}
	return a.WGPublicKey == b.WGPublicKey &&
		a.RevokedEpoch == b.RevokedEpoch &&
		a.RevokedAtUnix == b.RevokedAtUnix &&
		a.KeyID == b.KeyID &&
		bytes.Equal(a.ECDSASig, b.ECDSASig) &&
		bytes.Equal(a.MLDSASig, b.MLDSASig)
}

func certSlicesEqual(a, b []*crdt.RevocationCertificate) bool {
	if len(a) != len(b) {
		return false
	}
	for i := range a {
		if !certEqual(a[i], b[i]) {
			return false
		}
	}
	return true
}

func locatorEqual(a, b crdt.Locator) bool {
	return a.NodeID == b.NodeID &&
		a.SeqNum == b.SeqNum &&
		a.RelayRegion == b.RelayRegion &&
		a.UpdatedAtUnix == b.UpdatedAtUnix &&
		slices.Equal(a.Underlays, b.Underlays)
}

func locatorSlicesEqual(a, b []crdt.Locator) bool {
	if len(a) != len(b) {
		return false
	}
	for i := range a {
		if !locatorEqual(a[i], b[i]) {
			return false
		}
	}
	return true
}

func livenessMapsEqual(a, b map[uint64]time.Time) bool {
	if len(a) != len(b) {
		return false
	}
	for k, va := range a {
		vb, ok := b[k]
		if !ok || !va.Equal(vb) {
			return false
		}
	}
	return true
}

func TestRevocationCertSignAndVerify(t *testing.T) {
	t.Parallel()

	signer, verifier := testSignerAndVerifier(t, "coord-revoke-v1")
	otherSigner, _ := testSignerAndVerifier(t, "coord-other-v1")

	pub := makeKey(1)
	ts := time.Unix(1_700_000_123, 0).UTC()

	cert, err := crdt.SignRevocationCert(signer, pub, 42, ts)
	if err != nil {
		t.Fatalf("SignRevocationCert() error: %v", err)
	}
	if err := crdt.VerifyRevocationCert(verifier, cert); err != nil {
		t.Fatalf("VerifyRevocationCert(valid) error: %v", err)
	}

	if _, err := crdt.SignRevocationCert(nil, pub, 42, ts); !errors.Is(err, crdt.ErrNilSigner) {
		t.Errorf("SignRevocationCert(nil) error = %v, want %v", err, crdt.ErrNilSigner)
	}
	if err := crdt.VerifyRevocationCert(nil, cert); !errors.Is(err, crdt.ErrNilVerifier) {
		t.Errorf("VerifyRevocationCert(nil verifier) error = %v, want %v", err, crdt.ErrNilVerifier)
	}
	if err := crdt.VerifyRevocationCert(verifier, nil); !errors.Is(err, crdt.ErrNilRevocationCert) {
		t.Errorf("VerifyRevocationCert(nil cert) error = %v, want %v", err, crdt.ErrNilRevocationCert)
	}

	clone := func(c *crdt.RevocationCertificate) *crdt.RevocationCertificate {
		return &crdt.RevocationCertificate{
			WGPublicKey:   c.WGPublicKey,
			RevokedEpoch:  c.RevokedEpoch,
			RevokedAtUnix: c.RevokedAtUnix,
			KeyID:         c.KeyID,
			ECDSASig:      bytes.Clone(c.ECDSASig),
			MLDSASig:      bytes.Clone(c.MLDSASig),
		}
	}

	// Build a cross-domain certificate signed under the KeyTable domain context
	// over the exact same payload bytes; it MUST be rejected under rcn-revoke-v1.
	rawPayload := make([]byte, 48)
	copy(rawPayload[:32], pub[:])
	binary.BigEndian.PutUint64(rawPayload[32:40], 42)
	binary.BigEndian.PutUint64(rawPayload[40:48], uint64(ts.Unix()))
	crossECDSA, crossMLDSA, err := signer.SignPayloadV1(keytable.V1DomainContext, rawPayload)
	if err != nil {
		t.Fatalf("SignPayloadV1(keytable domain) error: %v", err)
	}
	deltaECDSA, deltaMLDSA, err := signer.SignPayloadV1(keytable.V1DeltaDomainContext, rawPayload)
	if err != nil {
		t.Fatalf("SignPayloadV1(delta domain) error: %v", err)
	}
	otherCert, err := crdt.SignRevocationCert(otherSigner, pub, 42, ts)
	if err != nil {
		t.Fatalf("SignRevocationCert(other) error: %v", err)
	}

	cases := []struct {
		name    string
		cert    *crdt.RevocationCertificate
		wantErr error
	}{
		{
			name: "tampered_wg_key",
			cert: func() *crdt.RevocationCertificate {
				c := clone(cert)
				c.WGPublicKey[0] ^= 0x01
				return c
			}(),
			wantErr: keytable.ErrInvalidSignature,
		},
		{
			name: "tampered_epoch",
			cert: func() *crdt.RevocationCertificate {
				c := clone(cert)
				c.RevokedEpoch++
				return c
			}(),
			wantErr: keytable.ErrInvalidSignature,
		},
		{
			name: "tampered_timestamp",
			cert: func() *crdt.RevocationCertificate {
				c := clone(cert)
				c.RevokedAtUnix++
				return c
			}(),
			wantErr: keytable.ErrInvalidSignature,
		},
		{
			name: "tampered_ecdsa_sig",
			cert: func() *crdt.RevocationCertificate {
				c := clone(cert)
				c.ECDSASig[len(c.ECDSASig)-1] ^= 0xff
				return c
			}(),
			wantErr: keytable.ErrInvalidSignature,
		},
		{
			name: "tampered_mldsa_sig",
			cert: func() *crdt.RevocationCertificate {
				c := clone(cert)
				c.MLDSASig[0] ^= 0xff
				return c
			}(),
			wantErr: keytable.ErrInvalidSignature,
		},
		{
			name: "missing_ecdsa_sig",
			cert: func() *crdt.RevocationCertificate {
				c := clone(cert)
				c.ECDSASig = nil
				return c
			}(),
			wantErr: keytable.ErrInvalidSignature,
		},
		{
			name: "missing_mldsa_sig",
			cert: func() *crdt.RevocationCertificate {
				c := clone(cert)
				c.MLDSASig = nil
				return c
			}(),
			wantErr: keytable.ErrInvalidSignature,
		},
		{
			name: "cross_domain_keytable_sig",
			cert: &crdt.RevocationCertificate{
				WGPublicKey:   pub,
				RevokedEpoch:  42,
				RevokedAtUnix: ts.Unix(),
				KeyID:         signer.KeyID(),
				ECDSASig:      crossECDSA,
				MLDSASig:      crossMLDSA,
			},
			wantErr: keytable.ErrInvalidSignature,
		},
		{
			name: "cross_domain_delta_sig",
			cert: &crdt.RevocationCertificate{
				WGPublicKey:   pub,
				RevokedEpoch:  42,
				RevokedAtUnix: ts.Unix(),
				KeyID:         signer.KeyID(),
				ECDSASig:      deltaECDSA,
				MLDSASig:      deltaMLDSA,
			},
			wantErr: keytable.ErrInvalidSignature,
		},
		{
			name:    "unknown_key_id",
			cert:    otherCert,
			wantErr: keytable.ErrUnknownKeyID,
		},
		{
			name: "empty_key_id",
			cert: func() *crdt.RevocationCertificate {
				c := clone(cert)
				c.KeyID = ""
				return c
			}(),
			wantErr: keytable.ErrEmptyKeyID,
		},
	}

	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			t.Parallel()
			err := crdt.VerifyRevocationCert(verifier, tc.cert)
			if !errors.Is(err, tc.wantErr) {
				t.Errorf("VerifyRevocationCert(%s) error = %v, want %v", tc.name, err, tc.wantErr)
			}
		})
	}
}

func TestRevocationGSetOperations(t *testing.T) {
	t.Parallel()

	signer, verifier := testSignerAndVerifier(t, "coord-gset-v1")
	now := time.Unix(1_700_000_000, 0).UTC()

	k1, k2, k3 := makeKey(1), makeKey(2), makeKey(3)
	c1, err := crdt.SignRevocationCert(signer, k1, 5, now)
	if err != nil {
		t.Fatalf("SignRevocationCert(k1) error: %v", err)
	}
	c2, err := crdt.SignRevocationCert(signer, k2, 8, now.Add(time.Minute))
	if err != nil {
		t.Fatalf("SignRevocationCert(k2) error: %v", err)
	}
	c3, err := crdt.SignRevocationCert(signer, k3, 12, now.Add(2*time.Minute))
	if err != nil {
		t.Fatalf("SignRevocationCert(k3) error: %v", err)
	}

	g1 := crdt.NewRevocationGSet()
	added, err := g1.AddVerified(verifier, c1)
	if err != nil || !added {
		t.Fatalf("AddVerified(c1) = (%v, %v), want (true, nil)", added, err)
	}
	added, err = g1.AddVerified(verifier, c1)
	if err != nil || added {
		t.Fatalf("AddVerified(c1 dup) = (%v, %v), want (false, nil)", added, err)
	}
	if !g1.IsRevoked(k1) || g1.IsRevoked(k2) || g1.Len() != 1 {
		t.Fatalf("g1 state unexpected: k1=%v k2=%v len=%d", g1.IsRevoked(k1), g1.IsRevoked(k2), g1.Len())
	}

	g2 := crdt.NewRevocationGSet()
	if _, err := g2.AddVerified(verifier, c2); err != nil {
		t.Fatalf("g2.AddVerified(c2) error: %v", err)
	}
	if _, err := g2.AddVerified(verifier, c3); err != nil {
		t.Fatalf("g2.AddVerified(c3) error: %v", err)
	}

	n, err := g1.Merge(verifier, g2)
	if err != nil || n != 2 {
		t.Fatalf("g1.Merge(g2) = (%d, %v), want (2, nil)", n, err)
	}
	if g1.Len() != 3 {
		t.Fatalf("g1.Len() = %d, want 3", g1.Len())
	}

	diff := g1.Diff(map[[32]byte]bool{k1: true, k3: true})
	if len(diff) != 1 || diff[0].WGPublicKey != k2 {
		t.Fatalf("g1.Diff({k1,k3}) = %+v, want only k2", diff)
	}

	// Self-merge must be idempotent and never deadlock.
	n, err = g1.Merge(verifier, g1)
	if err != nil || n != 0 {
		t.Fatalf("g1.Merge(g1) = (%d, %v), want (0, nil)", n, err)
	}

	// Merging a set signed by an untrusted authority must fail closed without mutating g1.
	rogueSigner, rogueVerifier := testSignerAndVerifier(t, "rogue-coord")
	rogueCert, err := crdt.SignRevocationCert(rogueSigner, makeKey(99), 99, now)
	if err != nil {
		t.Fatalf("SignRevocationCert(rogue) error: %v", err)
	}
	rogueSet := crdt.NewRevocationGSet()
	if _, err := rogueSet.AddVerified(rogueVerifier, rogueCert); err != nil {
		t.Fatalf("rogueSet.AddVerified() error: %v", err)
	}
	if n, err := g1.Merge(verifier, rogueSet); !errors.Is(err, keytable.ErrUnknownKeyID) || n != 0 {
		t.Fatalf("g1.Merge(rogueSet) = (%d, %v), want (0, %v)", n, err, keytable.ErrUnknownKeyID)
	}
	if g1.Len() != 3 {
		t.Fatalf("g1.Len() after rejected merge = %d, want 3", g1.Len())
	}
}

func TestLocatorLWWTieBreaking(t *testing.T) {
	t.Parallel()

	base := crdt.Locator{
		NodeID:        7,
		SeqNum:        10,
		Underlays:     []crdt.UnderlayAddr{{Host: "198.51.100.1", Port: 51820}},
		RelayRegion:   "us-east",
		UpdatedAtUnix: 1000,
	}

	tests := []struct {
		name string
		a, b crdt.Locator
		want crdt.Locator
	}{
		{
			name: "higher_seqnum_wins",
			a:    base,
			b: crdt.Locator{
				NodeID:        7,
				SeqNum:        11,
				Underlays:     []crdt.UnderlayAddr{{Host: "10.0.0.1", Port: 1}},
				RelayRegion:   "ap-south",
				UpdatedAtUnix: 500,
			},
			want: crdt.Locator{
				NodeID:        7,
				SeqNum:        11,
				Underlays:     []crdt.UnderlayAddr{{Host: "10.0.0.1", Port: 1}},
				RelayRegion:   "ap-south",
				UpdatedAtUnix: 500,
			},
		},
		{
			name: "equal_seqnum_higher_underlays_wins",
			a:    base,
			b: crdt.Locator{
				NodeID:        7,
				SeqNum:        10,
				Underlays:     []crdt.UnderlayAddr{{Host: "203.0.113.9", Port: 51820}},
				RelayRegion:   "ap-south",
				UpdatedAtUnix: 500,
			},
			want: crdt.Locator{
				NodeID:        7,
				SeqNum:        10,
				Underlays:     []crdt.UnderlayAddr{{Host: "203.0.113.9", Port: 51820}},
				RelayRegion:   "ap-south",
				UpdatedAtUnix: 500,
			},
		},
		{
			name: "equal_seqnum_and_underlays_higher_region_wins",
			a:    base,
			b: crdt.Locator{
				NodeID:        7,
				SeqNum:        10,
				Underlays:     []crdt.UnderlayAddr{{Host: "198.51.100.1", Port: 51820}},
				RelayRegion:   "us-west",
				UpdatedAtUnix: 500,
			},
			want: crdt.Locator{
				NodeID:        7,
				SeqNum:        10,
				Underlays:     []crdt.UnderlayAddr{{Host: "198.51.100.1", Port: 51820}},
				RelayRegion:   "us-west",
				UpdatedAtUnix: 500,
			},
		},
		{
			name: "equal_seqnum_underlays_region_higher_updated_at_wins",
			a:    base,
			b: crdt.Locator{
				NodeID:        7,
				SeqNum:        10,
				Underlays:     []crdt.UnderlayAddr{{Host: "198.51.100.1", Port: 51820}},
				RelayRegion:   "us-east",
				UpdatedAtUnix: 2000,
			},
			want: crdt.Locator{
				NodeID:        7,
				SeqNum:        10,
				Underlays:     []crdt.UnderlayAddr{{Host: "198.51.100.1", Port: 51820}},
				RelayRegion:   "us-east",
				UpdatedAtUnix: 2000,
			},
		},
	}

	for _, tc := range tests {
		t.Run(tc.name, func(t *testing.T) {
			t.Parallel()
			ab := crdt.JoinLocators(tc.a, tc.b)
			ba := crdt.JoinLocators(tc.b, tc.a)
			if !locatorEqual(ab, tc.want) {
				t.Errorf("JoinLocators(a, b) = %+v, want %+v", ab, tc.want)
			}
			if !locatorEqual(ba, tc.want) {
				t.Errorf("JoinLocators(b, a) = %+v, want %+v", ba, tc.want)
			}
		})
	}

	// Verify defensive copying on LocatorLWWMap.Upsert / Get / Snapshot.
	m := crdt.NewLocatorLWWMap()
	if !m.Upsert(base) {
		t.Fatal("Upsert(base) = false, want true")
	}
	if m.Upsert(base) {
		t.Fatal("Upsert(base duplicate) = true, want false")
	}
	got, ok := m.Get(7)
	if !ok || !locatorEqual(got, base) {
		t.Fatalf("Get(7) = (%+v, %v), want (%+v, true)", got, ok, base)
	}
	got.Underlays[0].Host = "mutated"
	got2, _ := m.Get(7)
	if got2.Underlays[0].Host != "198.51.100.1" {
		t.Fatalf("Get() did not return defensive copy: got host %q", got2.Underlays[0].Host)
	}
}

func TestLivenessMaxRegNoFalseNeglect(t *testing.T) {
	t.Parallel()

	t0 := time.Unix(1_700_000_000, 0).UTC()
	obsA := crdt.NewLivenessMaxReg()
	obsB := crdt.NewLivenessMaxReg()

	obsA.Observe(1, t0)
	obsA.Observe(2, t0.Add(10*24*time.Hour))

	// Observer B saw node 1 alive at day 29 while observer A was partitioned.
	obsB.Observe(1, t0.Add(29*24*time.Hour))
	obsB.Observe(2, t0.Add(5*24*time.Hour))

	obsA.Merge(obsB)

	got1, ok := obsA.LastSeen(1)
	if !ok || !got1.Equal(t0.Add(29*24*time.Hour)) {
		t.Fatalf("LastSeen(1) = (%v, %v), want (%v, true)", got1, ok, t0.Add(29*24*time.Hour))
	}
	got2, ok := obsA.LastSeen(2)
	if !ok || !got2.Equal(t0.Add(10*24*time.Hour)) {
		t.Fatalf("LastSeen(2) = (%v, %v), want (%v, true)", got2, ok, t0.Add(10*24*time.Hour))
	}

	// Older observation must not regress MaxReg.
	obsA.Observe(1, t0.Add(1*time.Hour))
	got1, _ = obsA.LastSeen(1)
	if !got1.Equal(t0.Add(29 * 24 * time.Hour)) {
		t.Fatalf("LastSeen(1) regressed to %v", got1)
	}

	obsA.PruneExcept(map[uint64]bool{1: true})
	if _, ok := obsA.LastSeen(2); ok {
		t.Fatal("LastSeen(2) still present after PruneExcept")
	}
	if _, ok := obsA.LastSeen(1); !ok {
		t.Fatal("LastSeen(1) unexpectedly pruned")
	}
}

func TestCRDTConcurrentMergeSafety(t *testing.T) {
	t.Parallel()

	signer, verifier := testSignerAndVerifier(t, "coord-race-v1")
	now := time.Unix(1_700_000_000, 0).UTC()

	gA := crdt.NewRevocationGSet()
	gB := crdt.NewRevocationGSet()
	c1, err := crdt.SignRevocationCert(signer, makeKey(10), 1, now)
	if err != nil {
		t.Fatalf("SignRevocationCert() error: %v", err)
	}
	c2, err := crdt.SignRevocationCert(signer, makeKey(20), 2, now)
	if err != nil {
		t.Fatalf("SignRevocationCert() error: %v", err)
	}
	if _, err := gA.AddVerified(verifier, c1); err != nil {
		t.Fatalf("gA.AddVerified() error: %v", err)
	}
	if _, err := gB.AddVerified(verifier, c2); err != nil {
		t.Fatalf("gB.AddVerified() error: %v", err)
	}

	lA := crdt.NewLocatorLWWMap()
	lB := crdt.NewLocatorLWWMap()
	lA.Upsert(crdt.Locator{NodeID: 1, SeqNum: 1, RelayRegion: "us"})
	lB.Upsert(crdt.Locator{NodeID: 1, SeqNum: 2, RelayRegion: "eu"})

	rA := crdt.NewLivenessMaxReg()
	rB := crdt.NewLivenessMaxReg()
	rA.Observe(1, now)
	rB.Observe(1, now.Add(time.Hour))

	var wg sync.WaitGroup
	wg.Add(6)
	go func() {
		defer wg.Done()
		for range 20 {
			if _, mergeErr := gA.Merge(verifier, gB); mergeErr != nil {
				t.Errorf("gA.Merge(gB) error: %v", mergeErr)
			}
		}
	}()
	go func() {
		defer wg.Done()
		for range 20 {
			if _, mergeErr := gB.Merge(verifier, gA); mergeErr != nil {
				t.Errorf("gB.Merge(gA) error: %v", mergeErr)
			}
		}
	}()
	go func() {
		defer wg.Done()
		for range 50 {
			lA.Merge(lB)
		}
	}()
	go func() {
		defer wg.Done()
		for range 50 {
			lB.Merge(lA)
		}
	}()
	go func() {
		defer wg.Done()
		for range 50 {
			rA.Merge(rB)
		}
	}()
	go func() {
		defer wg.Done()
		for range 50 {
			rB.Merge(rA)
		}
	}()
	wg.Wait()
}

func TestGenerativeCRDTSemilatticeLaws(t *testing.T) {
	t.Parallel()

	seed := genSeed(t)
	rng := rand.New(rand.NewPCG(seed, seed^0xc4d7_0001))

	signer, verifier := testSignerAndVerifier(t, "coord-gen-crdt-v1")
	baseTime := time.Unix(1_700_000_000, 0).UTC()

	// Pre-sign a pool of valid RevocationCertificates, deliberately including
	// multiple certificates for overlapping WG keys at different epochs to
	// exercise deterministic conflict resolution under all merge orders.
	const certPoolSize = 18
	certPool := make([]*crdt.RevocationCertificate, 0, certPoolSize)
	for i := range certPoolSize {
		key := makeKey(byte(1 + (i % 10)))
		epoch := uint64(1 + rng.IntN(25))
		ts := baseTime.Add(time.Duration(rng.IntN(10_000)) * time.Second)
		cert, err := crdt.SignRevocationCert(signer, key, epoch, ts)
		if err != nil {
			t.Fatalf("SignRevocationCert(pool %d) error: %v", i, err)
		}
		certPool = append(certPool, cert)
	}

	makeRandomGSet := func() *crdt.RevocationGSet {
		g := crdt.NewRevocationGSet()
		n := rng.IntN(4)
		for range n {
			c := certPool[rng.IntN(len(certPool))]
			if _, err := g.AddVerified(verifier, c); err != nil {
				t.Fatalf("AddVerified() error: %v", err)
			}
		}
		return g
	}
	cloneGSet := func(src *crdt.RevocationGSet) *crdt.RevocationGSet {
		dst := crdt.NewRevocationGSet()
		if _, err := dst.Merge(verifier, src); err != nil {
			t.Fatalf("cloneGSet Merge() error: %v", err)
		}
		return dst
	}

	regions := []string{"", "us-east", "us-west", "eu-central", "ap-northeast"}
	makeRandomLocator := func(nodeID uint64) crdt.Locator {
		uCount := rng.IntN(3)
		var underlays []crdt.UnderlayAddr
		for range uCount {
			underlays = append(underlays, crdt.UnderlayAddr{
				Host: fmt.Sprintf("198.51.100.%d", 1+rng.IntN(8)),
				Port: uint32(51820 + rng.IntN(4)),
			})
		}
		return crdt.Locator{
			NodeID:        nodeID,
			SeqNum:        uint64(rng.IntN(4)), // Small range to trigger frequent ties.
			Underlays:     underlays,
			RelayRegion:   regions[rng.IntN(len(regions))],
			UpdatedAtUnix: baseTime.Unix() + int64(rng.IntN(5)),
		}
	}
	makeRandomLocatorMap := func() *crdt.LocatorLWWMap {
		m := crdt.NewLocatorLWWMap()
		n := rng.IntN(8)
		for range n {
			nodeID := uint64(1 + rng.IntN(6))
			m.Upsert(makeRandomLocator(nodeID))
		}
		return m
	}
	cloneLocatorMap := func(src *crdt.LocatorLWWMap) *crdt.LocatorLWWMap {
		dst := crdt.NewLocatorLWWMap()
		dst.Merge(src)
		return dst
	}

	makeRandomLiveness := func() *crdt.LivenessMaxReg {
		r := crdt.NewLivenessMaxReg()
		n := rng.IntN(8)
		for range n {
			nodeID := uint64(1 + rng.IntN(6))
			ts := baseTime.Add(time.Duration(rng.IntN(100_000)) * time.Second)
			r.Observe(nodeID, ts)
		}
		return r
	}
	cloneLiveness := func(src *crdt.LivenessMaxReg) *crdt.LivenessMaxReg {
		dst := crdt.NewLivenessMaxReg()
		dst.Merge(src)
		return dst
	}

	const trials = 300
	for i := range trials {
		// 1. RevocationGSet semilattice laws.
		gA, gB, gC := makeRandomGSet(), makeRandomGSet(), makeRandomGSet()

		// Idempotence: A ⊔ A == A
		gAA := cloneGSet(gA)
		if _, err := gAA.Merge(verifier, gA); err != nil {
			t.Fatalf("seed=%d iter=%d RevocationGSet idempotence merge error: %v", seed, i, err)
		}
		if !certSlicesEqual(gAA.Certificates(), gA.Certificates()) {
			t.Fatalf("seed=%d iter=%d RevocationGSet violated idempotence", seed, i)
		}

		// Commutativity: A ⊔ B == B ⊔ A
		gAB := cloneGSet(gA)
		if _, err := gAB.Merge(verifier, gB); err != nil {
			t.Fatalf("seed=%d iter=%d RevocationGSet A⊔B error: %v", seed, i, err)
		}
		gBA := cloneGSet(gB)
		if _, err := gBA.Merge(verifier, gA); err != nil {
			t.Fatalf("seed=%d iter=%d RevocationGSet B⊔A error: %v", seed, i, err)
		}
		if !certSlicesEqual(gAB.Certificates(), gBA.Certificates()) {
			t.Fatalf("seed=%d iter=%d RevocationGSet violated commutativity", seed, i)
		}

		// Associativity: (A ⊔ B) ⊔ C == A ⊔ (B ⊔ C)
		gAB_C := cloneGSet(gAB)
		if _, err := gAB_C.Merge(verifier, gC); err != nil {
			t.Fatalf("seed=%d iter=%d RevocationGSet (A⊔B)⊔C error: %v", seed, i, err)
		}
		gBC := cloneGSet(gB)
		if _, err := gBC.Merge(verifier, gC); err != nil {
			t.Fatalf("seed=%d iter=%d RevocationGSet B⊔C error: %v", seed, i, err)
		}
		gA_BC := cloneGSet(gA)
		if _, err := gA_BC.Merge(verifier, gBC); err != nil {
			t.Fatalf("seed=%d iter=%d RevocationGSet A⊔(B⊔C) error: %v", seed, i, err)
		}
		if !certSlicesEqual(gAB_C.Certificates(), gA_BC.Certificates()) {
			t.Fatalf("seed=%d iter=%d RevocationGSet violated associativity", seed, i)
		}

		// 2. LocatorLWWMap & JoinLocators semilattice laws.
		locA, locB, locC := makeRandomLocator(1), makeRandomLocator(1), makeRandomLocator(1)
		if got := crdt.JoinLocators(locA, locA); !locatorEqual(got, locA) {
			t.Fatalf("seed=%d iter=%d JoinLocators violated idempotence: got %+v, want %+v", seed, i, got, locA)
		}
		if ab, ba := crdt.JoinLocators(locA, locB), crdt.JoinLocators(locB, locA); !locatorEqual(ab, ba) {
			t.Fatalf("seed=%d iter=%d JoinLocators violated commutativity: %+v != %+v", seed, i, ab, ba)
		}
		if lhs, rhs := crdt.JoinLocators(crdt.JoinLocators(locA, locB), locC), crdt.JoinLocators(locA, crdt.JoinLocators(locB, locC)); !locatorEqual(lhs, rhs) {
			t.Fatalf("seed=%d iter=%d JoinLocators violated associativity: %+v != %+v", seed, i, lhs, rhs)
		}

		lA, lB, lC := makeRandomLocatorMap(), makeRandomLocatorMap(), makeRandomLocatorMap()

		lAA := cloneLocatorMap(lA)
		lAA.Merge(lA)
		if !locatorSlicesEqual(lAA.Snapshot(), lA.Snapshot()) {
			t.Fatalf("seed=%d iter=%d LocatorLWWMap violated idempotence", seed, i)
		}

		lAB := cloneLocatorMap(lA)
		lAB.Merge(lB)
		lBA := cloneLocatorMap(lB)
		lBA.Merge(lA)
		if !locatorSlicesEqual(lAB.Snapshot(), lBA.Snapshot()) {
			t.Fatalf("seed=%d iter=%d LocatorLWWMap violated commutativity", seed, i)
		}

		lAB_C := cloneLocatorMap(lAB)
		lAB_C.Merge(lC)
		lBC := cloneLocatorMap(lB)
		lBC.Merge(lC)
		lA_BC := cloneLocatorMap(lA)
		lA_BC.Merge(lBC)
		if !locatorSlicesEqual(lAB_C.Snapshot(), lA_BC.Snapshot()) {
			t.Fatalf("seed=%d iter=%d LocatorLWWMap violated associativity", seed, i)
		}

		// 3. LivenessMaxReg semilattice laws.
		rA, rB, rC := makeRandomLiveness(), makeRandomLiveness(), makeRandomLiveness()

		rAA := cloneLiveness(rA)
		rAA.Merge(rA)
		if !livenessMapsEqual(rAA.Snapshot(), rA.Snapshot()) {
			t.Fatalf("seed=%d iter=%d LivenessMaxReg violated idempotence", seed, i)
		}

		rAB := cloneLiveness(rA)
		rAB.Merge(rB)
		rBA := cloneLiveness(rB)
		rBA.Merge(rA)
		if !livenessMapsEqual(rAB.Snapshot(), rBA.Snapshot()) {
			t.Fatalf("seed=%d iter=%d LivenessMaxReg violated commutativity", seed, i)
		}

		rAB_C := cloneLiveness(rAB)
		rAB_C.Merge(rC)
		rBC := cloneLiveness(rB)
		rBC.Merge(rC)
		rA_BC := cloneLiveness(rA)
		rA_BC.Merge(rBC)
		if !livenessMapsEqual(rAB_C.Snapshot(), rA_BC.Snapshot()) {
			t.Fatalf("seed=%d iter=%d LivenessMaxReg violated associativity", seed, i)
		}
	}
}

func FuzzVerifyRevocationCert(f *testing.F) {
	signer, err := keytable.GenerateSignerV1("coord-fuzz-revoke-v1")
	if err != nil {
		f.Fatalf("GenerateSignerV1() error: %v", err)
	}
	verifier, err := keytable.NewVerifier(rcnpb.CryptoSuiteVersion_CRYPTO_SUITE_VERSION_V1, signer.PublicKeyV1())
	if err != nil {
		f.Fatalf("NewVerifier() error: %v", err)
	}

	pub := makeKey(7)
	validCert, err := crdt.SignRevocationCert(signer, pub, 55, time.Unix(1_700_000_000, 0).UTC())
	if err != nil {
		f.Fatalf("SignRevocationCert() error: %v", err)
	}

	f.Add(pub[:], validCert.RevokedEpoch, validCert.RevokedAtUnix, validCert.KeyID, validCert.ECDSASig, validCert.MLDSASig)
	f.Add([]byte{}, uint64(0), int64(0), "", []byte{}, []byte{})
	f.Add(pub[:], validCert.RevokedEpoch+1, validCert.RevokedAtUnix, validCert.KeyID, validCert.ECDSASig, validCert.MLDSASig)
	f.Add(pub[:], validCert.RevokedEpoch, validCert.RevokedAtUnix, "wrong-key", validCert.ECDSASig, validCert.MLDSASig)

	f.Fuzz(func(t *testing.T, rawKey []byte, epoch uint64, revokedAt int64, keyID string, ecdsaSig, mldsaSig []byte) {
		var wgPub [32]byte
		copy(wgPub[:], rawKey)

		cert := &crdt.RevocationCertificate{
			WGPublicKey:   wgPub,
			RevokedEpoch:  epoch,
			RevokedAtUnix: revokedAt,
			KeyID:         keyID,
			ECDSASig:      ecdsaSig,
			MLDSASig:      mldsaSig,
		}
		err := crdt.VerifyRevocationCert(verifier, cert)
		if err != nil {
			return
		}
		// Only the exact signed tuple (pub, 55, 1_700_000_000, keyID) can ever
		// verify under our pinned verifier.
		if wgPub != pub || epoch != validCert.RevokedEpoch || revokedAt != validCert.RevokedAtUnix || keyID != validCert.KeyID {
			t.Fatalf("VerifyRevocationCert accepted forged certificate: key=%x epoch=%d ts=%d keyID=%q",
				wgPub, epoch, revokedAt, keyID)
		}
	})
}
