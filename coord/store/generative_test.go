package store_test

import (
	"errors"
	"fmt"
	"math/rand/v2"
	"os"
	"slices"
	"strconv"
	"testing"
	"time"

	"google.golang.org/protobuf/proto"

	"retrocomp.network/coord/store"
	rcnpb "retrocomp.network/librcn-api"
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

type modelRevocation struct {
	epoch     uint64
	revokedAt time.Time
}

type modelNode struct {
	nodeID      uint64
	pubKey      [keytable.WGKeySize]byte
	mgmtIP      uint32
	clientIPs   map[uint32]struct{}
	underlays   []*rcnpb.UnderlayEndpoint
	relayRegion string
}

type virtualNode struct {
	epoch uint64
	skt   *rcnpb.SignedKeyTable
	kt    *rcnpb.KeyTable
}

type storeModel struct {
	epoch       uint64
	everNodes   map[uint64]struct{}
	everKeys    map[[keytable.WGKeySize]byte]struct{}
	revokedKeys map[[keytable.WGKeySize]byte]modelRevocation
	activeNodes map[uint64]*modelNode
	usedIPs     map[uint32]uint64

	nextNodeID   uint64
	nextKeySeq   uint64
	nextMgmtHost uint32
	nextClient   uint32

	synced      virtualNode
	partitioned virtualNode
}

func newStoreModel() *storeModel {
	return &storeModel{
		everNodes:    make(map[uint64]struct{}),
		everKeys:     make(map[[keytable.WGKeySize]byte]struct{}),
		revokedKeys:  make(map[[keytable.WGKeySize]byte]modelRevocation),
		activeNodes:  make(map[uint64]*modelNode),
		usedIPs:      make(map[uint32]uint64),
		nextNodeID:   1,
		nextKeySeq:   1,
		nextMgmtHost: 1,
		nextClient:   1,
	}
}

func (m *storeModel) freshKey(seed uint64) [keytable.WGKeySize]byte {
	seq := m.nextKeySeq
	m.nextKeySeq++
	var k [keytable.WGKeySize]byte
	for i := range 8 {
		k[i] = byte(seed >> (8 * i))
		k[8+i] = byte(seq >> (8 * i))
		k[16+i] = byte((seed ^ seq) >> (8 * i))
		k[24+i] = byte((seed + seq*31) >> (8 * i))
	}
	return k
}

func (m *storeModel) freshMgmtIP() uint32 {
	for {
		host := m.nextMgmtHost
		m.nextMgmtHost++
		ip := keytable.IPv4(10, 253, byte((host>>8)&0xff), byte(host&0xff))
		if _, used := m.usedIPs[ip]; !used {
			return ip
		}
	}
}

func (m *storeModel) freshClientIP() uint32 {
	for {
		host := m.nextClient
		m.nextClient++
		second := byte(128 + ((host >> 16) % 64))
		ip := keytable.IPv4(10, second, byte((host>>8)&0xff), byte(host&0xff))
		if _, used := m.usedIPs[ip]; !used {
			return ip
		}
	}
}

func (m *storeModel) sortedActiveIDs() []uint64 {
	ids := make([]uint64, 0, len(m.activeNodes))
	for id := range m.activeNodes {
		ids = append(ids, id)
	}
	slices.Sort(ids)
	return ids
}

func (m *storeModel) sortedRevokedKeys() [][keytable.WGKeySize]byte {
	keys := make([][keytable.WGKeySize]byte, 0, len(m.revokedKeys))
	for k := range m.revokedKeys {
		keys = append(keys, k)
	}
	slices.SortFunc(keys, func(a, b [keytable.WGKeySize]byte) int {
		for i := range a {
			if a[i] < b[i] {
				return -1
			}
			if a[i] > b[i] {
				return 1
			}
		}
		return 0
	})
	return keys
}

func TestStatefulGenerativeModelConformance(t *testing.T) {
	t.Parallel()

	runStatefulGenerativeModelConformance(t, func(
		t *testing.T,
		signer *keytable.SignerV1,
		leaseTTL time.Duration,
		now func() time.Time,
	) store.Store {
		t.Helper()
		st, err := store.NewMemoryStore(signer, leaseTTL, now)
		if err != nil {
			t.Fatalf("NewMemoryStore() error: %v", err)
		}
		t.Cleanup(func() {
			if err := st.Close(); err != nil {
				t.Errorf("MemoryStore.Close() error: %v", err)
			}
		})
		return st
	})
}

func runStatefulGenerativeModelConformance(
	t *testing.T,
	newStore func(t *testing.T, signer *keytable.SignerV1, leaseTTL time.Duration, now func() time.Time) store.Store,
) {
	t.Helper()

	const (
		numRuns  = 20
		numSteps = 60
		leaseTTL = 10 * time.Minute
	)

	baseSeed := genSeed(t)

	for run := uint64(0); run < numRuns; run++ {
		seed := baseSeed + run
		t.Run(fmt.Sprintf("run_%d", run), func(t *testing.T) {
			t.Parallel()

			rng := rand.New(rand.NewPCG(seed, seed*0x9e3779b97f4a7c15))
			signer, err := keytable.GenerateSignerV1(fmt.Sprintf("coord-gen-%d", run))
			if err != nil {
				t.Fatalf("seed=%d GenerateSignerV1() error: %v", seed, err)
			}
			verifier, err := keytable.NewVerifier(rcnpb.CryptoSuiteVersion_CRYPTO_SUITE_VERSION_V1, signer.PublicKeyV1())
			if err != nil {
				t.Fatalf("seed=%d NewVerifier() error: %v", seed, err)
			}
			clk := &fakeClock{now: time.Unix(1_700_000_000+rng.Int64N(1_000_000), 0).UTC()}
			st := newStore(t, signer, leaseTTL, clk.Now)

			model := newStoreModel()

			for step := range numSteps {
				op := rng.IntN(8)
				// Bias early steps toward enrolling at least a couple of nodes so
				// subsequent operations exercise rich multi-peer topologies.
				if len(model.activeNodes) == 0 && step < 4 && op != 0 && op != 7 {
					op = 0
				}

				switch op {
				case 0: // EnrollNode
					nodeID := model.nextNodeID
					model.nextNodeID++
					pk := model.freshKey(seed)
					mgmtIP := model.freshMgmtIP()
					underlays := []*rcnpb.UnderlayEndpoint{
						{Host: fmt.Sprintf("198.51.100.%d", 1+rng.IntN(254)), Port: uint32(50000 + rng.IntN(10000))},
					}
					region := fmt.Sprintf("region-%d", rng.IntN(3))

					if _, err := st.EnrollNode(nodeID, pk, mgmtIP, underlays, region); err != nil {
						t.Fatalf("seed=%d step=%d EnrollNode(%d) error: %v", seed, step, nodeID, err)
					}
					model.epoch++
					model.everNodes[nodeID] = struct{}{}
					model.everKeys[pk] = struct{}{}
					model.usedIPs[mgmtIP] = nodeID
					model.activeNodes[nodeID] = &modelNode{
						nodeID:      nodeID,
						pubKey:      pk,
						mgmtIP:      mgmtIP,
						clientIPs:   make(map[uint32]struct{}),
						underlays:   underlays,
						relayRegion: region,
					}

				case 1: // AllocateClientIP
					ids := model.sortedActiveIDs()
					if len(ids) == 0 {
						break
					}
					nid := ids[rng.IntN(len(ids))]
					cip := model.freshClientIP()
					if _, err := st.AllocateClientIP(nid, cip); err != nil {
						t.Fatalf("seed=%d step=%d AllocateClientIP(%d, %s) error: %v", seed, step, nid, keytable.FormatIPv4(cip), err)
					}
					model.epoch++
					model.usedIPs[cip] = nid
					model.activeNodes[nid].clientIPs[cip] = struct{}{}

				case 2: // ReleaseClientIP
					ids := model.sortedActiveIDs()
					var candidates []uint64
					for _, id := range ids {
						if len(model.activeNodes[id].clientIPs) > 0 {
							candidates = append(candidates, id)
						}
					}
					if len(candidates) == 0 {
						break
					}
					nid := candidates[rng.IntN(len(candidates))]
					cips := make([]uint32, 0, len(model.activeNodes[nid].clientIPs))
					for ip := range model.activeNodes[nid].clientIPs {
						cips = append(cips, ip)
					}
					slices.Sort(cips)
					cip := cips[rng.IntN(len(cips))]
					if _, err := st.ReleaseClientIP(nid, cip); err != nil {
						t.Fatalf("seed=%d step=%d ReleaseClientIP(%d, %s) error: %v", seed, step, nid, keytable.FormatIPv4(cip), err)
					}
					model.epoch++
					delete(model.activeNodes[nid].clientIPs, cip)
					delete(model.usedIPs, cip)

				case 3: // UpdateUnderlay
					ids := model.sortedActiveIDs()
					if len(ids) == 0 {
						break
					}
					nid := ids[rng.IntN(len(ids))]
					newUnderlays := []*rcnpb.UnderlayEndpoint{
						{Host: fmt.Sprintf("203.0.113.%d", 1+rng.IntN(254)), Port: uint32(40000 + rng.IntN(20000))},
					}
					if _, err := st.UpdateUnderlay(nid, newUnderlays); err != nil {
						t.Fatalf("seed=%d step=%d UpdateUnderlay(%d) error: %v", seed, step, nid, err)
					}
					model.epoch++
					model.activeNodes[nid].underlays = newUnderlays

				case 4: // RotateKey
					ids := model.sortedActiveIDs()
					if len(ids) == 0 {
						break
					}
					nid := ids[rng.IntN(len(ids))]
					oldKey := model.activeNodes[nid].pubKey
					newKey := model.freshKey(seed)
					rotateTime := clk.Now()
					if _, err := st.RotateKey(nid, newKey); err != nil {
						t.Fatalf("seed=%d step=%d RotateKey(%d) error: %v", seed, step, nid, err)
					}
					model.epoch++
					model.everKeys[newKey] = struct{}{}
					model.revokedKeys[oldKey] = modelRevocation{epoch: model.epoch, revokedAt: rotateTime}
					model.activeNodes[nid].pubKey = newKey

				case 5: // RevokeNode
					ids := model.sortedActiveIDs()
					if len(ids) == 0 {
						break
					}
					nid := ids[rng.IntN(len(ids))]
					node := model.activeNodes[nid]
					revokeTime := clk.Now()
					if _, err := st.RevokeNode(nid); err != nil {
						t.Fatalf("seed=%d step=%d RevokeNode(%d) error: %v", seed, step, nid, err)
					}
					model.epoch++
					model.revokedKeys[node.pubKey] = modelRevocation{epoch: model.epoch, revokedAt: revokeTime}
					delete(model.usedIPs, node.mgmtIP)
					for cip := range node.clientIPs {
						delete(model.usedIPs, cip)
					}
					delete(model.activeNodes, nid)

				case 6: // RefreshLease
					if _, err := st.RefreshLease(); err != nil {
						t.Fatalf("seed=%d step=%d RefreshLease() error: %v", seed, step, err)
					}
					model.epoch++

				case 7: // Tick
					var delta time.Duration
					if rng.IntN(4) == 0 {
						// Periodically jump past leaseTTL to trigger fail-closed expiry checks.
						delta = leaseTTL + time.Duration(1+rng.IntN(60))*time.Second
					} else {
						delta = time.Duration(1+rng.IntN(4)) * time.Minute
					}
					clk.Advance(delta)
				}

				assertStoreInvariants(t, seed, step, st, verifier, clk, leaseTTL, model, rng)
			}
		})
	}
}

func assertStoreInvariants(
	t *testing.T,
	seed uint64,
	step int,
	st store.Store,
	verifier *keytable.Verifier,
	clk *fakeClock,
	leaseTTL time.Duration,
	model *storeModel,
	rng *rand.Rand,
) {
	t.Helper()

	now := clk.Now()
	latest := st.Latest()
	if latest == nil {
		t.Fatalf("seed=%d step=%d Latest() returned nil", seed, step)
	}

	rawKT := &rcnpb.KeyTable{}
	if err := proto.Unmarshal(latest.CanonicalPayload, rawKT); err != nil {
		t.Fatalf("seed=%d step=%d unmarshal Latest().CanonicalPayload: %v", seed, step, err)
	}
	if err := keytable.ValidateKeyTable(rawKT); err != nil {
		t.Fatalf("seed=%d step=%d ValidateKeyTable(Latest()) failed: %v", seed, step, err)
	}
	if rawKT.Epoch != model.epoch {
		t.Fatalf("seed=%d step=%d Latest().Epoch = %d, want %d", seed, step, rawKT.Epoch, model.epoch)
	}

	// Invariant 1: Latest() passes VerifySignedKeyTable whenever epoch advances
	// (and whenever within its lease window), and matches the shadow model.
	if model.epoch > model.synced.epoch {
		verifiedKT, err := verifier.VerifySignedKeyTable(latest, now, model.synced.epoch)
		if err != nil {
			t.Fatalf("seed=%d step=%d VerifySignedKeyTable(advancing epoch %d -> %d) error: %v",
				seed, step, model.synced.epoch, model.epoch, err)
		}
		if err := keytable.ValidateKeyTable(verifiedKT); err != nil {
			t.Fatalf("seed=%d step=%d ValidateKeyTable(verified) error: %v", seed, step, err)
		}
		model.synced = virtualNode{epoch: verifiedKT.Epoch, skt: latest, kt: verifiedKT}
	} else if model.epoch > 0 {
		if now.Unix() <= rawKT.ExpiresAtUnix {
			if _, err := verifier.VerifySignedKeyTable(latest, now, model.epoch-1); err != nil {
				t.Fatalf("seed=%d step=%d VerifySignedKeyTable(unexpired latest) error: %v", seed, step, err)
			}
		} else {
			if _, err := verifier.VerifySignedKeyTable(latest, now, model.epoch-1); !errors.Is(err, keytable.ErrLeaseExpired) {
				t.Fatalf("seed=%d step=%d VerifySignedKeyTable(expired latest) error = %v, want %v",
					seed, step, err, keytable.ErrLeaseExpired)
			}
		}
	}

	// Verify exact peer-set conformance between Latest() and shadow model.
	idx, err := keytable.BuildIndex(rawKT)
	if err != nil {
		t.Fatalf("seed=%d step=%d BuildIndex(Latest()) error: %v", seed, step, err)
	}
	if len(rawKT.Peers) != len(model.activeNodes) {
		t.Fatalf("seed=%d step=%d peer count = %d, want %d", seed, step, len(rawKT.Peers), len(model.activeNodes))
	}
	for id, wantNode := range model.activeNodes {
		gotPeer, ok := idx.ByNode(id)
		if !ok {
			t.Fatalf("seed=%d step=%d active node %d missing from Latest()", seed, step, id)
		}
		gotByKey, ok := idx.ByKey(wantNode.pubKey)
		if !ok || gotByKey != gotPeer {
			t.Fatalf("seed=%d step=%d active node %d key mismatch in Latest()", seed, step, id)
		}
		if gotPeer.MgmtIp.Address != wantNode.mgmtIP {
			t.Fatalf("seed=%d step=%d node %d mgmtIP = %s, want %s",
				seed, step, id, keytable.FormatIPv4(gotPeer.MgmtIp.Address), keytable.FormatIPv4(wantNode.mgmtIP))
		}
		if len(gotPeer.ClientIps) != len(wantNode.clientIPs) {
			t.Fatalf("seed=%d step=%d node %d clientIP count = %d, want %d",
				seed, step, id, len(gotPeer.ClientIps), len(wantNode.clientIPs))
		}
		for _, cip := range gotPeer.ClientIps {
			if _, exists := wantNode.clientIPs[cip.Address]; !exists {
				t.Fatalf("seed=%d step=%d node %d unexpected clientIP %s", seed, step, id, keytable.FormatIPv4(cip.Address))
			}
		}
	}

	// Invariant 2: Rollback (lastSeenEpoch >= epoch) is always rejected.
	if _, err := verifier.VerifySignedKeyTable(latest, now, model.epoch); !errors.Is(err, keytable.ErrEpochRollback) {
		t.Fatalf("seed=%d step=%d VerifySignedKeyTable(lastSeen==epoch %d) error = %v, want %v",
			seed, step, model.epoch, err, keytable.ErrEpochRollback)
	}
	if _, err := verifier.VerifySignedKeyTable(latest, now, model.epoch+1); !errors.Is(err, keytable.ErrEpochRollback) {
		t.Fatalf("seed=%d step=%d VerifySignedKeyTable(lastSeen>epoch %d) error = %v, want %v",
			seed, step, model.epoch, err, keytable.ErrEpochRollback)
	}

	// Invariant 3: Every revoked key is absent from Latest(), matches IsRevoked,
	// and cannot be re-enrolled or rotated back into use.
	revokedKeys := model.sortedRevokedKeys()
	for _, revKey := range revokedKeys {
		wantRev := model.revokedKeys[revKey]
		gotEpoch, gotAt, gotOK := st.IsRevoked(revKey)
		if !gotOK || gotEpoch != wantRev.epoch || !gotAt.Equal(wantRev.revokedAt) {
			t.Fatalf("seed=%d step=%d IsRevoked() = (%d, %v, %v), want (%d, %v, true)",
				seed, step, gotEpoch, gotAt, gotOK, wantRev.epoch, wantRev.revokedAt)
		}
		if _, present := idx.ByKey(revKey); present {
			t.Fatalf("seed=%d step=%d revoked key still present in Latest() at epoch %d", seed, step, model.epoch)
		}
	}
	if len(revokedKeys) > 0 {
		sampleRev := revokedKeys[rng.IntN(len(revokedKeys))]
		probeNodeID := model.nextNodeID + 1_000_000
		probeIP := keytable.IPv4(10, 253, 255, 250)
		if _, err := st.EnrollNode(probeNodeID, sampleRev, probeIP, nil, ""); !errors.Is(err, store.ErrKeyAlreadyUsed) {
			t.Fatalf("seed=%d step=%d EnrollNode(revoked key) error = %v, want %v", seed, step, err, store.ErrKeyAlreadyUsed)
		}
		if ids := model.sortedActiveIDs(); len(ids) > 0 {
			targetID := ids[rng.IntN(len(ids))]
			if _, err := st.RotateKey(targetID, sampleRev); !errors.Is(err, store.ErrKeyAlreadyUsed) {
				t.Fatalf("seed=%d step=%d RotateKey(%d, revoked key) error = %v, want %v", seed, step, targetID, err, store.ErrKeyAlreadyUsed)
			}
		}
	}

	// Invariant 4: Partitioned virtual node fails closed once clock passes
	// revokedAt + leaseTTL (and whenever now > cached ExpiresAtUnix).
	if model.partitioned.skt == nil && model.synced.skt != nil {
		// Pin partitionedNode to an early valid snapshot so later revocations
		// and clock ticks exercise bounded_revocation_under_partition.
		model.partitioned = model.synced
	}
	if model.partitioned.skt != nil {
		for _, revKey := range revokedKeys {
			rev := model.revokedKeys[revKey]
			if rev.epoch > model.partitioned.epoch && now.After(rev.revokedAt.Add(leaseTTL)) {
				if now.Unix() <= model.partitioned.kt.ExpiresAtUnix {
					t.Fatalf("seed=%d step=%d partitioned node (epoch=%d expires=%d) did not expire after revokedAt+leaseTTL (revAt=%d now=%d)",
						seed, step, model.partitioned.epoch, model.partitioned.kt.ExpiresAtUnix, rev.revokedAt.Unix(), now.Unix())
				}
				if _, err := verifier.VerifySignedKeyTable(model.partitioned.skt, now, model.partitioned.epoch-1); !errors.Is(err, keytable.ErrLeaseExpired) {
					t.Fatalf("seed=%d step=%d partitioned node verification error = %v, want %v",
						seed, step, err, keytable.ErrLeaseExpired)
				}
			}
		}
		if now.Unix() > model.partitioned.kt.ExpiresAtUnix {
			if _, err := verifier.VerifySignedKeyTable(model.partitioned.skt, now, model.partitioned.epoch-1); !errors.Is(err, keytable.ErrLeaseExpired) {
				t.Fatalf("seed=%d step=%d expired partitioned table verification error = %v, want %v",
					seed, step, err, keytable.ErrLeaseExpired)
			}
			// Occasionally reconnect the partitioned node to a fresh synced snapshot
			// so a single trace tests multiple partition/expiry cycles.
			if model.synced.skt != nil && now.Unix() <= model.synced.kt.ExpiresAtUnix && rng.IntN(3) == 0 {
				model.partitioned = model.synced
			}
		}
	}
}
