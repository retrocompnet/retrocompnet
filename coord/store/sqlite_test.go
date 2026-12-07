package store_test

import (
	"bytes"
	"crypto/mlkem"
	"crypto/sha256"
	"database/sql"
	"errors"
	"path/filepath"
	"sync"
	"testing"
	"time"

	"google.golang.org/protobuf/proto"
	_ "modernc.org/sqlite"

	"retrocomp.network/coord/store"
	rcnpb "retrocomp.network/librcn-api"
	"retrocomp.network/pkg/crdt"
	"retrocomp.network/pkg/keytable"
)

func newTestSQLiteStore(t *testing.T) (*store.SQLiteStore, string, *keytable.SignerV1, *keytable.Verifier, *fakeClock) {
	t.Helper()
	signer, err := keytable.GenerateSignerV1("coord-sqlite-test-v1")
	if err != nil {
		t.Fatalf("GenerateSignerV1() error: %v", err)
	}
	verifier, err := keytable.NewVerifier(rcnpb.CryptoSuiteVersion_CRYPTO_SUITE_VERSION_V1, signer.PublicKeyV1())
	if err != nil {
		t.Fatalf("NewVerifier() error: %v", err)
	}
	clk := &fakeClock{now: time.Unix(1_700_000_000, 0).UTC()}
	dbPath := filepath.Join(t.TempDir(), "coord.sqlite")
	st, err := store.NewSQLiteStore(dbPath, signer, 24*time.Hour, clk.Now)
	if err != nil {
		t.Fatalf("NewSQLiteStore() error: %v", err)
	}
	t.Cleanup(func() {
		// Ignore close error if test already closed st explicitly to test reopen.
		_ = st.Close()
	})
	return st, dbPath, signer, verifier, clk
}

func TestNewSQLiteStoreValidation(t *testing.T) {
	t.Parallel()

	signer, err := keytable.GenerateSignerV1("coord-sqlite-val")
	if err != nil {
		t.Fatalf("GenerateSignerV1() error: %v", err)
	}
	dbPath := filepath.Join(t.TempDir(), "coord.sqlite")

	if _, err := store.NewSQLiteStore("", signer, time.Hour, nil); !errors.Is(err, store.ErrInvalidConfig) {
		t.Errorf("NewSQLiteStore(empty path) error = %v, want %v", err, store.ErrInvalidConfig)
	}
	if _, err := store.NewSQLiteStore(dbPath, nil, time.Hour, nil); !errors.Is(err, store.ErrInvalidConfig) {
		t.Errorf("NewSQLiteStore(nil signer) error = %v, want %v", err, store.ErrInvalidConfig)
	}
	if _, err := store.NewSQLiteStore(dbPath, signer, 0, nil); !errors.Is(err, store.ErrInvalidConfig) {
		t.Errorf("NewSQLiteStore(zero ttl) error = %v, want %v", err, store.ErrInvalidConfig)
	}
	st, err := store.NewSQLiteStore(dbPath, signer, time.Hour, nil)
	if err != nil {
		t.Fatalf("NewSQLiteStore(default clock) error: %v", err)
	}
	if st.Latest() == nil {
		t.Fatal("Latest() returned nil on freshly initialized SQLiteStore")
	}
	if err := st.Close(); err != nil {
		t.Errorf("Close() error: %v", err)
	}
}

func TestSQLiteStoreRestartDurabilityAndMonotonicEpoch(t *testing.T) {
	t.Parallel()

	st, dbPath, signer, verifier, clk := newTestSQLiteStore(t)

	key1 := testWGKey(1)
	key1Rot := testWGKey(11)
	key2 := testWGKey(2)

	// Epoch 1: enroll node 1.
	if _, err := st.EnrollNode(1, key1, keytable.IPv4(10, 253, 0, 1), []*rcnpb.UnderlayEndpoint{{Host: "198.51.100.1", Port: 51820}}, "us-west"); err != nil {
		t.Fatalf("EnrollNode(1) error: %v", err)
	}
	// Epoch 2: enroll node 2.
	if _, err := st.EnrollNode(2, key2, keytable.IPv4(10, 253, 0, 2), nil, "eu-central"); err != nil {
		t.Fatalf("EnrollNode(2) error: %v", err)
	}
	// Epoch 3: allocate client IP to node 1.
	alloc1, _, err := st.AllocateNextClientIP(1, 16)
	if err != nil {
		t.Fatalf("AllocateNextClientIP(1) error: %v", err)
	}
	if alloc1.Address != keytable.IPv4(10, 128, 0, 1) {
		t.Fatalf("first AllocateNextClientIP = %s, want 10.128.0.1", keytable.FormatIPv4(alloc1.Address))
	}
	// Promote bucket_idx 0 -> 1 -> 2 (must persist across reopen).
	for wantBucket := 1; wantBucket <= 2; wantBucket++ {
		dealloc, nextBucket, signed, evalErr := st.EvaluateAllocationTTL(alloc1.Address, 10, 4, 4)
		if evalErr != nil {
			t.Fatalf("EvaluateAllocationTTL() error: %v", evalErr)
		}
		if dealloc || nextBucket != wantBucket || signed != nil {
			t.Fatalf("EvaluateAllocationTTL() = (%v, %d, %v), want (false, %d, nil)", dealloc, nextBucket, signed, wantBucket)
		}
	}

	// Epoch 4: rotate key on node 1 (revokes key1).
	clk.Advance(time.Hour)
	rotTime := clk.Now()
	if _, err := st.RotateKey(1, key1Rot); err != nil {
		t.Fatalf("RotateKey(1) error: %v", err)
	}
	// Epoch 5: revoke node 2 (revokes key2).
	clk.Advance(time.Hour)
	revTime := clk.Now()
	if _, err := st.RevokeNode(2); err != nil {
		t.Fatalf("RevokeNode(2) error: %v", err)
	}

	ktBeforeRestart, err := verifier.VerifySignedKeyTable(st.Latest(), clk.Now(), 0)
	if err != nil {
		t.Fatalf("VerifySignedKeyTable(before restart) error: %v", err)
	}
	if ktBeforeRestart.Epoch != 5 {
		t.Fatalf("epoch before restart = %d, want 5", ktBeforeRestart.Epoch)
	}

	// Close and reopen SQLiteStore to simulate a full process restart.
	if err := st.Close(); err != nil {
		t.Fatalf("Close() before restart error: %v", err)
	}

	reopened, err := store.NewSQLiteStore(dbPath, signer, 24*time.Hour, clk.Now)
	if err != nil {
		t.Fatalf("NewSQLiteStore(reopen) error: %v", err)
	}
	defer func() {
		if closeErr := reopened.Close(); closeErr != nil {
			t.Errorf("reopened.Close() error: %v", closeErr)
		}
	}()

	// Persisted Latest() must stay at epoch 5 (no reset!).
	ktAfterRestart, err := verifier.VerifySignedKeyTable(reopened.Latest(), clk.Now(), 4)
	if err != nil {
		t.Fatalf("VerifySignedKeyTable(after restart) error: %v", err)
	}
	if ktAfterRestart.Epoch != 5 || len(ktAfterRestart.Peers) != 1 || ktAfterRestart.Peers[0].NodeId != 1 {
		t.Fatalf("after restart: epoch=%d peers=%d, want epoch=5 peers=1", ktAfterRestart.Epoch, len(ktAfterRestart.Peers))
	}

	// Allocation TTL bucket index must survive restart.
	allocs, err := reopened.ListAllocations(1)
	if err != nil {
		t.Fatalf("reopened.ListAllocations(1) error: %v", err)
	}
	if len(allocs) != 1 || allocs[0].Address != alloc1.Address || allocs[0].BucketIdx != 2 {
		t.Fatalf("reopened.ListAllocations(1) = %+v, want single allocation at bucket 2", allocs)
	}

	// Permanent revocations and ever_nodes / ever_keys must survive restart.
	if ep, revAt, ok := reopened.IsRevoked(key1); !ok || ep != 4 || !revAt.Equal(rotTime) {
		t.Errorf("reopened.IsRevoked(key1) = (%d, %v, %v), want (4, %v, true)", ep, revAt, ok, rotTime)
	}
	if ep, revAt, ok := reopened.IsRevoked(key2); !ok || ep != 5 || !revAt.Equal(revTime) {
		t.Errorf("reopened.IsRevoked(key2) = (%d, %v, %v), want (5, %v, true)", ep, revAt, ok, revTime)
	}
	revokedList, err := reopened.ListRevoked()
	if err != nil {
		t.Fatalf("reopened.ListRevoked() error: %v", err)
	}
	if len(revokedList) != 2 || revokedList[0].Epoch != 4 || revokedList[1].Epoch != 5 {
		t.Fatalf("reopened.ListRevoked() = %+v, want 2 entries at epochs 4 and 5", revokedList)
	}
	if _, err := reopened.EnrollNode(2, testWGKey(99), keytable.IPv4(10, 253, 0, 99), nil, ""); !errors.Is(err, store.ErrNodeExists) {
		t.Errorf("re-enroll revoked nodeID 2 error = %v, want %v", err, store.ErrNodeExists)
	}
	if _, err := reopened.EnrollNode(3, key1, keytable.IPv4(10, 253, 0, 3), nil, ""); !errors.Is(err, store.ErrKeyAlreadyUsed) {
		t.Errorf("re-enroll revoked key1 error = %v, want %v", err, store.ErrKeyAlreadyUsed)
	}
	if _, err := reopened.EnrollNode(3, key2, keytable.IPv4(10, 253, 0, 3), nil, ""); !errors.Is(err, store.ErrKeyAlreadyUsed) {
		t.Errorf("re-enroll revoked key2 error = %v, want %v", err, store.ErrKeyAlreadyUsed)
	}

	// Next mutation after reopen must advance strictly from epoch 5 -> 6.
	skt6, err := reopened.RefreshLease()
	if err != nil {
		t.Fatalf("reopened.RefreshLease() error: %v", err)
	}
	kt6, err := verifier.VerifySignedKeyTable(skt6, clk.Now(), 5)
	if err != nil {
		t.Fatalf("VerifySignedKeyTable(epoch 6) error: %v", err)
	}
	if kt6.Epoch != 6 {
		t.Errorf("epoch after reopen mutation = %d, want 6", kt6.Epoch)
	}
}

func TestStoreQuotaAllocationAndTTLBothBackends(t *testing.T) {
	t.Parallel()

	backends := []struct {
		name string
		make func(t *testing.T) (store.Store, *keytable.Verifier, *fakeClock)
	}{
		{
			name: "memory",
			make: func(t *testing.T) (store.Store, *keytable.Verifier, *fakeClock) {
				st, verifier, clk := newTestStore(t)
				t.Cleanup(func() {
					if err := st.Close(); err != nil {
						t.Errorf("MemoryStore.Close() error: %v", err)
					}
				})
				return st, verifier, clk
			},
		},
		{
			name: "sqlite",
			make: func(t *testing.T) (store.Store, *keytable.Verifier, *fakeClock) {
				st, _, _, verifier, clk := newTestSQLiteStore(t)
				return st, verifier, clk
			},
		},
	}

	for _, b := range backends {
		t.Run(b.name, func(t *testing.T) {
			t.Parallel()

			st, verifier, clk := b.make(t)
			if _, err := st.EnrollNode(1, testWGKey(1), keytable.IPv4(10, 253, 0, 1), nil, "us-east"); err != nil {
				t.Fatalf("EnrollNode(1) error: %v", err)
			}
			if _, err := st.EnrollNode(2, testWGKey(2), keytable.IPv4(10, 253, 0, 2), nil, "us-west"); err != nil {
				t.Fatalf("EnrollNode(2) error: %v", err)
			}

			// ListPeers returns both nodes in ascending NodeId order.
			peers, err := st.ListPeers()
			if err != nil {
				t.Fatalf("ListPeers() error: %v", err)
			}
			if len(peers) != 2 || peers[0].NodeId != 1 || peers[1].NodeId != 2 {
				t.Fatalf("ListPeers() = %+v, want nodes [1, 2]", peers)
			}

			// AllocateNextClientIP picks lowest unused starting at 10.128.0.1 and enforces quota.
			a1, _, err := st.AllocateNextClientIP(1, 2)
			if err != nil {
				t.Fatalf("AllocateNextClientIP(1 #1) error: %v", err)
			}
			a2, _, err := st.AllocateNextClientIP(1, 2)
			if err != nil {
				t.Fatalf("AllocateNextClientIP(1 #2) error: %v", err)
			}
			if a1.Address != keytable.IPv4(10, 128, 0, 1) || a2.Address != keytable.IPv4(10, 128, 0, 2) {
				t.Fatalf("allocated IPs = (%s, %s), want (10.128.0.1, 10.128.0.2)",
					keytable.FormatIPv4(a1.Address), keytable.FormatIPv4(a2.Address))
			}

			// 3rd allocation on node 1 hits quota.
			if _, _, err := st.AllocateNextClientIP(1, 2); !errors.Is(err, store.ErrQuotaExceeded) {
				t.Errorf("AllocateNextClientIP(over quota) error = %v, want %v", err, store.ErrQuotaExceeded)
			}
			// Unknown node rejected.
			if _, _, err := st.AllocateNextClientIP(99, 2); !errors.Is(err, store.ErrNodeNotFound) {
				t.Errorf("AllocateNextClientIP(unknown node) error = %v, want %v", err, store.ErrNodeNotFound)
			}
			if _, err := st.ListAllocations(99); !errors.Is(err, store.ErrNodeNotFound) {
				t.Errorf("ListAllocations(unknown node) error = %v, want %v", err, store.ErrNodeNotFound)
			}

			// Release 10.128.0.1 and verify node 2 reuses the lowest free gap 10.128.0.1.
			if _, err := st.ReleaseClientIP(1, a1.Address); err != nil {
				t.Fatalf("ReleaseClientIP(a1) error: %v", err)
			}
			a3, _, err := st.AllocateNextClientIP(2, 2)
			if err != nil {
				t.Fatalf("AllocateNextClientIP(node 2) error: %v", err)
			}
			if a3.Address != keytable.IPv4(10, 128, 0, 1) {
				t.Errorf("reused gap IP = %s, want 10.128.0.1", keytable.FormatIPv4(a3.Address))
			}

			// TTL evaluation: unknown IP fails.
			if _, _, _, err := st.EvaluateAllocationTTL(keytable.IPv4(10, 128, 9, 9), 1, 1, 1); !errors.Is(err, store.ErrAllocationNotFound) {
				t.Errorf("EvaluateAllocationTTL(unknown) error = %v, want %v", err, store.ErrAllocationNotFound)
			}

			// Promote a2 (node 1, 10.128.0.2): bucket 0 -> 1 -> 2, then demote 2 -> 1 -> 0 -> deallocate.
			clk.Advance(48 * time.Hour)
			dealloc, nextIdx, signed, err := st.EvaluateAllocationTTL(a2.Address, 10, 3, 5)
			if err != nil || dealloc || nextIdx != 1 || signed != nil {
				t.Fatalf("TTL promote 0->1 = (%v, %d, %v, %v), want (false, 1, nil, nil)", dealloc, nextIdx, signed, err)
			}
			dealloc, nextIdx, signed, err = st.EvaluateAllocationTTL(a2.Address, 1, 1, 1)
			if err != nil || dealloc || nextIdx != 2 || signed != nil {
				t.Fatalf("TTL promote 1->2 = (%v, %d, %v, %v), want (false, 2, nil, nil)", dealloc, nextIdx, signed, err)
			}

			// Demote 2 -> 1 -> 0.
			dealloc, nextIdx, signed, err = st.EvaluateAllocationTTL(a2.Address, 0, 5, 5)
			if err != nil || dealloc || nextIdx != 1 || signed != nil {
				t.Fatalf("TTL demote 2->1 = (%v, %d, %v, %v), want (false, 1, nil, nil)", dealloc, nextIdx, signed, err)
			}
			dealloc, nextIdx, signed, err = st.EvaluateAllocationTTL(a2.Address, 10, 1, 5)
			if err != nil || dealloc || nextIdx != 0 || signed != nil {
				t.Fatalf("TTL demote 1->0 = (%v, %d, %v, %v), want (false, 0, nil, nil)", dealloc, nextIdx, signed, err)
			}

			// Unhealthy at bucket 0 triggers deallocation and signs a fresh KeyTable!
			dealloc, nextIdx, signed, err = st.EvaluateAllocationTTL(a2.Address, 0, 0, 0)
			if err != nil || !dealloc || nextIdx != 0 || signed == nil {
				t.Fatalf("TTL deallocate 0->drop = (%v, %d, %v, %v), want (true, 0, non-nil, nil)", dealloc, nextIdx, signed, err)
			}
			kt, err := verifier.VerifySignedKeyTable(signed, clk.Now(), 0)
			if err != nil {
				t.Fatalf("VerifySignedKeyTable(after TTL dealloc) error: %v", err)
			}
			idx, err := keytable.BuildIndex(kt)
			if err != nil {
				t.Fatalf("BuildIndex() error: %v", err)
			}
			if _, exists := idx.ByIP(a2.Address); exists {
				t.Errorf("deallocated IP %s still present in KeyTable", keytable.FormatIPv4(a2.Address))
			}

			// Revoking node 2 cascades and frees 10.128.0.1 for reuse by node 1.
			if _, err := st.RevokeNode(2); err != nil {
				t.Fatalf("RevokeNode(2) error: %v", err)
			}
			reclaimed, _, err := st.AllocateNextClientIP(1, 2)
			if err != nil {
				t.Fatalf("AllocateNextClientIP(after revoke cascade) error: %v", err)
			}
			if reclaimed.Address != keytable.IPv4(10, 128, 0, 1) {
				t.Errorf("reclaimed IP after RevokeNode cascade = %s, want 10.128.0.1", keytable.FormatIPv4(reclaimed.Address))
			}
		})
	}
}

func TestSQLiteStoreSubscribeLatestWinsAndClose(t *testing.T) {
	t.Parallel()

	st, _, _, verifier, clk := newTestSQLiteStore(t)

	ch, unsub := st.Subscribe()
	defer unsub()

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
			t.Errorf("received epoch = %d, want 3", kt.Epoch)
		}
	case <-time.After(time.Second):
		t.Fatal("timed out waiting for SQLiteStore broadcast")
	}

	// Closing the store closes active subscriber channels safely and unsub remains idempotent.
	if err := st.Close(); err != nil {
		t.Fatalf("Close() error: %v", err)
	}
	if _, ok := <-ch; ok {
		t.Error("expected subscriber channel closed after Close()")
	}
	unsub()
}

func TestSQLiteStoreErrorInvariants(t *testing.T) {
	t.Parallel()

	st, _, _, _, _ := newTestSQLiteStore(t)

	key1 := testWGKey(1)
	mgmt1 := keytable.IPv4(10, 253, 0, 1)
	if _, err := st.EnrollNode(1, key1, mgmt1, []*rcnpb.UnderlayEndpoint{{Host: "198.51.100.1", Port: 51820}}, "us-west"); err != nil {
		t.Fatalf("EnrollNode(1) error: %v", err)
	}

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

	clientIP := keytable.IPv4(10, 128, 3, 4)
	if _, err := st.AllocateClientIP(1, clientIP); err != nil {
		t.Fatalf("AllocateClientIP() error: %v", err)
	}
	if _, err := st.AllocateClientIP(99, keytable.IPv4(10, 128, 3, 5)); !errors.Is(err, store.ErrNodeNotFound) {
		t.Errorf("AllocateClientIP(unknown node) error = %v, want %v", err, store.ErrNodeNotFound)
	}
	if _, err := st.AllocateClientIP(1, keytable.IPv4(10, 253, 0, 99)); !errors.Is(err, store.ErrInvalidIP) {
		t.Errorf("AllocateClientIP(wrong subnet) error = %v, want %v", err, store.ErrInvalidIP)
	}
	if _, err := st.AllocateClientIP(1, clientIP); !errors.Is(err, store.ErrIPInUse) {
		t.Errorf("AllocateClientIP(in use) error = %v, want %v", err, store.ErrIPInUse)
	}

	if _, err := st.ReleaseClientIP(99, clientIP); !errors.Is(err, store.ErrNodeNotFound) {
		t.Errorf("ReleaseClientIP(unknown node) error = %v, want %v", err, store.ErrNodeNotFound)
	}
	if _, err := st.ReleaseClientIP(1, keytable.IPv4(10, 128, 9, 9)); !errors.Is(err, store.ErrIPNotOwned) {
		t.Errorf("ReleaseClientIP(not owned) error = %v, want %v", err, store.ErrIPNotOwned)
	}

	if _, err := st.UpdateUnderlay(99, []*rcnpb.UnderlayEndpoint{{Host: "203.0.113.9", Port: 51820}}); !errors.Is(err, store.ErrNodeNotFound) {
		t.Errorf("UpdateUnderlay(unknown node) error = %v, want %v", err, store.ErrNodeNotFound)
	}
	if _, err := st.UpdateUnderlay(1, []*rcnpb.UnderlayEndpoint{{Host: "203.0.113.9", Port: 0}}); !errors.Is(err, store.ErrInvalidUnderlay) {
		t.Errorf("UpdateUnderlay(bad port) error = %v, want %v", err, store.ErrInvalidUnderlay)
	}

	if _, err := st.RotateKey(99, testWGKey(50)); !errors.Is(err, store.ErrNodeNotFound) {
		t.Errorf("RotateKey(unknown node) error = %v, want %v", err, store.ErrNodeNotFound)
	}
	if _, err := st.RotateKey(1, key1); !errors.Is(err, store.ErrKeyAlreadyUsed) {
		t.Errorf("RotateKey(already used) error = %v, want %v", err, store.ErrKeyAlreadyUsed)
	}

	if _, err := st.RevokeNode(99); !errors.Is(err, store.ErrNodeNotFound) {
		t.Errorf("RevokeNode(unknown node) error = %v, want %v", err, store.ErrNodeNotFound)
	}
}

func TestMLKEMCommitmentAndRegistrationBothBackendsAndSQLiteRestart(t *testing.T) {
	t.Parallel()

	dk1, err := mlkem.GenerateKey1024()
	if err != nil {
		t.Fatalf("mlkem.GenerateKey1024(1) error: %v", err)
	}
	dk2, err := mlkem.GenerateKey1024()
	if err != nil {
		t.Fatalf("mlkem.GenerateKey1024(2) error: %v", err)
	}
	ek1 := dk1.EncapsulationKey().Bytes()
	ek2 := dk2.EncapsulationKey().Bytes()
	commit1 := sha256.Sum256(ek1)
	commit2 := sha256.Sum256(ek2)

	backends := []struct {
		name string
		make func(t *testing.T) (store.Store, *keytable.Verifier, *fakeClock)
	}{
		{
			name: "memory",
			make: func(t *testing.T) (store.Store, *keytable.Verifier, *fakeClock) {
				st, verifier, clk := newTestStore(t)
				t.Cleanup(func() {
					if err := st.Close(); err != nil {
						t.Errorf("MemoryStore.Close() error: %v", err)
					}
				})
				return st, verifier, clk
			},
		},
		{
			name: "sqlite",
			make: func(t *testing.T) (store.Store, *keytable.Verifier, *fakeClock) {
				st, _, _, verifier, clk := newTestSQLiteStore(t)
				return st, verifier, clk
			},
		},
	}

	for _, b := range backends {
		t.Run(b.name, func(t *testing.T) {
			t.Parallel()

			st, verifier, clk := b.make(t)
			if _, err := st.EnrollNode(1, testWGKey(1), keytable.IPv4(10, 253, 0, 1), nil, "us-east"); err != nil {
				t.Fatalf("EnrollNode(1) error: %v", err)
			}
			if _, err := st.EnrollNode(2, testWGKey(2), keytable.IPv4(10, 253, 0, 2), nil, "us-west"); err != nil {
				t.Fatalf("EnrollNode(2) error: %v", err)
			}

			// Registration before commitment must fail with ErrNoMLKEMCommitment.
			if _, err := st.RegisterMLKEMKey(1, ek1); !errors.Is(err, store.ErrNoMLKEMCommitment) {
				t.Errorf("RegisterMLKEMKey(before commit) error = %v, want %v", err, store.ErrNoMLKEMCommitment)
			}

			// Invalid inputs and unknown node checks.
			if _, err := st.SetMLKEMCommitment(1, [32]byte{}); !errors.Is(err, store.ErrInvalidInput) {
				t.Errorf("SetMLKEMCommitment(zero) error = %v, want %v", err, store.ErrInvalidInput)
			}
			if _, err := st.SetMLKEMCommitment(99, commit1); !errors.Is(err, store.ErrNodeNotFound) {
				t.Errorf("SetMLKEMCommitment(unknown) error = %v, want %v", err, store.ErrNodeNotFound)
			}
			if _, err := st.RegisterMLKEMKey(1, []byte{1, 2, 3}); !errors.Is(err, store.ErrInvalidInput) {
				t.Errorf("RegisterMLKEMKey(short) error = %v, want %v", err, store.ErrInvalidInput)
			}
			if _, err := st.RegisterMLKEMKey(1, bytes.Repeat([]byte{0xff}, keytable.MLKEMPublicKeySize)); !errors.Is(err, store.ErrInvalidInput) {
				t.Errorf("RegisterMLKEMKey(invalid encoding) error = %v, want %v", err, store.ErrInvalidInput)
			}
			if _, err := st.RegisterMLKEMKey(99, ek1); !errors.Is(err, store.ErrNodeNotFound) {
				t.Errorf("RegisterMLKEMKey(unknown) error = %v, want %v", err, store.ErrNodeNotFound)
			}

			// Enroll commitment for node 1.
			skt, err := st.SetMLKEMCommitment(1, commit1)
			if err != nil {
				t.Fatalf("SetMLKEMCommitment(1) error: %v", err)
			}
			kt, err := verifier.VerifySignedKeyTable(skt, clk.Now(), 2)
			if err != nil {
				t.Fatalf("VerifySignedKeyTable(commit1) error: %v", err)
			}
			if !bytes.Equal(kt.Peers[0].MlkemPubkeySha256, commit1[:]) || len(kt.Peers[0].MlkemPublicKey) != 0 {
				t.Fatalf("peer 1 after SetMLKEMCommitment: commitLen=%d pubLen=%d",
					len(kt.Peers[0].MlkemPubkeySha256), len(kt.Peers[0].MlkemPublicKey))
			}

			// Duplicate commitment on node 2 must fail.
			if _, err := st.SetMLKEMCommitment(2, commit1); !errors.Is(err, store.ErrCommitmentInUse) {
				t.Errorf("SetMLKEMCommitment(2, dup commit1) error = %v, want %v", err, store.ErrCommitmentInUse)
			}

			// Registering a mismatched ML-KEM key on node 1 must fail with ErrCommitmentMismatch.
			if _, err := st.RegisterMLKEMKey(1, ek2); !errors.Is(err, store.ErrCommitmentMismatch) {
				t.Errorf("RegisterMLKEMKey(1, wrong key) error = %v, want %v", err, store.ErrCommitmentMismatch)
			}

			// Valid registration on node 1 succeeds and publishes verified mlkem_public_key.
			skt, err = st.RegisterMLKEMKey(1, ek1)
			if err != nil {
				t.Fatalf("RegisterMLKEMKey(1, valid) error: %v", err)
			}
			kt, err = verifier.VerifySignedKeyTable(skt, clk.Now(), 3)
			if err != nil {
				t.Fatalf("VerifySignedKeyTable(register1) error: %v", err)
			}
			if !bytes.Equal(kt.Peers[0].MlkemPublicKey, ek1) {
				t.Fatal("peer 1 mlkem_public_key mismatch after RegisterMLKEMKey")
			}

			// Enroll commitment and register key for node 2 as well.
			if _, err := st.SetMLKEMCommitment(2, commit2); err != nil {
				t.Fatalf("SetMLKEMCommitment(2) error: %v", err)
			}
			if _, err := st.RegisterMLKEMKey(2, ek2); err != nil {
				t.Fatalf("RegisterMLKEMKey(2) error: %v", err)
			}
		})
	}

	// Verify commitment and registered ML-KEM key persist across full SQLite restart.
	st, dbPath, signer, verifier, clk := newTestSQLiteStore(t)
	if _, err := st.EnrollNode(1, testWGKey(10), keytable.IPv4(10, 253, 1, 1), nil, "us-east"); err != nil {
		t.Fatalf("EnrollNode(1) error: %v", err)
	}
	if _, err := st.EnrollNode(2, testWGKey(11), keytable.IPv4(10, 253, 1, 2), nil, "us-west"); err != nil {
		t.Fatalf("EnrollNode(2) error: %v", err)
	}
	if _, err := st.SetMLKEMCommitment(1, commit1); err != nil {
		t.Fatalf("SetMLKEMCommitment(1) error: %v", err)
	}
	if _, err := st.SetMLKEMCommitment(2, commit2); err != nil {
		t.Fatalf("SetMLKEMCommitment(2) error: %v", err)
	}
	if _, err := st.RegisterMLKEMKey(1, ek1); err != nil {
		t.Fatalf("RegisterMLKEMKey(1) error: %v", err)
	}
	if err := st.Close(); err != nil {
		t.Fatalf("Close() before restart error: %v", err)
	}

	reopened, err := store.NewSQLiteStore(dbPath, signer, 24*time.Hour, clk.Now)
	if err != nil {
		t.Fatalf("NewSQLiteStore(reopen) error: %v", err)
	}
	defer func() {
		if closeErr := reopened.Close(); closeErr != nil {
			t.Errorf("reopened.Close() error: %v", closeErr)
		}
	}()

	peers, err := reopened.ListPeers()
	if err != nil {
		t.Fatalf("reopened.ListPeers() error: %v", err)
	}
	if len(peers) != 2 {
		t.Fatalf("reopened.ListPeers() len = %d, want 2", len(peers))
	}
	if !bytes.Equal(peers[0].MlkemPubkeySha256, commit1[:]) || !bytes.Equal(peers[0].MlkemPublicKey, ek1) {
		t.Fatal("node 1 ML-KEM commitment/key did not persist across SQLite restart")
	}
	if !bytes.Equal(peers[1].MlkemPubkeySha256, commit2[:]) || len(peers[1].MlkemPublicKey) != 0 {
		t.Fatal("node 2 ML-KEM commitment did not persist across SQLite restart")
	}

	// Node 2 can register against its persisted commitment after restart.
	sktAfterRestart, err := reopened.RegisterMLKEMKey(2, ek2)
	if err != nil {
		t.Fatalf("reopened.RegisterMLKEMKey(2) error: %v", err)
	}
	ktAfterRestart, err := verifier.VerifySignedKeyTable(sktAfterRestart, clk.Now(), 5)
	if err != nil {
		t.Fatalf("VerifySignedKeyTable(after restart) error: %v", err)
	}
	if !bytes.Equal(ktAfterRestart.Peers[1].MlkemPublicKey, ek2) {
		t.Fatal("node 2 mlkem_public_key mismatch after post-restart registration")
	}
}

func TestSetUsernameBothBackendsAndSQLiteRestart(t *testing.T) {
	t.Parallel()

	backends := []struct {
		name string
		make func(t *testing.T) (store.Store, *keytable.Verifier, *fakeClock)
	}{
		{
			name: "memory",
			make: func(t *testing.T) (store.Store, *keytable.Verifier, *fakeClock) {
				st, verifier, clk := newTestStore(t)
				t.Cleanup(func() {
					if err := st.Close(); err != nil {
						t.Errorf("MemoryStore.Close() error: %v", err)
					}
				})
				return st, verifier, clk
			},
		},
		{
			name: "sqlite",
			make: func(t *testing.T) (store.Store, *keytable.Verifier, *fakeClock) {
				st, _, _, verifier, clk := newTestSQLiteStore(t)
				return st, verifier, clk
			},
		},
	}

	for _, b := range backends {
		t.Run(b.name, func(t *testing.T) {
			t.Parallel()

			st, verifier, clk := b.make(t)
			if _, err := st.EnrollNode(1, testWGKey(1), keytable.IPv4(10, 253, 0, 1), nil, "us-east"); err != nil {
				t.Fatalf("EnrollNode(1) error: %v", err)
			}
			if _, err := st.EnrollNode(2, testWGKey(2), keytable.IPv4(10, 253, 0, 2), nil, "us-west"); err != nil {
				t.Fatalf("EnrollNode(2) error: %v", err)
			}

			// Invalid username and unknown node errors.
			if _, err := st.SetUsername(1, "Bad_Name"); !errors.Is(err, store.ErrInvalidInput) || !errors.Is(err, keytable.ErrInvalidUsername) {
				t.Errorf("SetUsername(invalid) error = %v, want ErrInvalidInput + ErrInvalidUsername", err)
			}
			if _, err := st.SetUsername(99, "bob"); !errors.Is(err, store.ErrNodeNotFound) {
				t.Errorf("SetUsername(unknown node) error = %v, want %v", err, store.ErrNodeNotFound)
			}

			// Subscribe to verify SetUsername broadcasts signed KeyTable updates.
			updates, unsub := st.Subscribe()
			defer unsub()

			skt, err := st.SetUsername(1, "bob")
			if err != nil {
				t.Fatalf("SetUsername(1, bob) error: %v", err)
			}
			kt, err := verifier.VerifySignedKeyTable(skt, clk.Now(), 2)
			if err != nil {
				t.Fatalf("VerifySignedKeyTable(set bob) error: %v", err)
			}
			if kt.Peers[0].Username != "bob" {
				t.Fatalf("node 1 username = %q, want %q", kt.Peers[0].Username, "bob")
			}

			select {
			case broadcastSKT := <-updates:
				bkt, vErr := verifier.VerifySignedKeyTable(broadcastSKT, clk.Now(), 2)
				if vErr != nil {
					t.Fatalf("VerifySignedKeyTable(broadcast) error: %v", vErr)
				}
				if bkt.Epoch != kt.Epoch || bkt.Peers[0].Username != "bob" {
					t.Errorf("broadcast table = (epoch=%d, user=%q), want (epoch=%d, user=%q)", bkt.Epoch, bkt.Peers[0].Username, kt.Epoch, "bob")
				}
			case <-time.After(time.Second):
				t.Fatal("timed out waiting for SetUsername broadcast")
			}

			// Duplicate username on another active peer must fail with ErrUsernameInUse.
			if _, err := st.SetUsername(2, "bob"); !errors.Is(err, store.ErrUsernameInUse) {
				t.Errorf("SetUsername(2, dup bob) error = %v, want %v", err, store.ErrUsernameInUse)
			}

			// Clearing username frees it for another peer.
			if _, err := st.SetUsername(1, ""); err != nil {
				t.Fatalf("SetUsername(1, clear) error: %v", err)
			}
			if _, err := st.SetUsername(2, "bob"); err != nil {
				t.Fatalf("SetUsername(2, bob after clear) error: %v", err)
			}

			// Revoking node 2 frees "bob" so node 1 can claim it.
			if _, err := st.RevokeNode(2); err != nil {
				t.Fatalf("RevokeNode(2) error: %v", err)
			}
			sktReclaimed, err := st.SetUsername(1, "bob")
			if err != nil {
				t.Fatalf("SetUsername(1, bob after revoke) error: %v", err)
			}
			ktReclaimed, err := verifier.VerifySignedKeyTable(sktReclaimed, clk.Now(), 0)
			if err != nil {
				t.Fatalf("VerifySignedKeyTable(reclaimed) error: %v", err)
			}
			if len(ktReclaimed.Peers) != 1 || ktReclaimed.Peers[0].Username != "bob" {
				t.Fatalf("reclaimed peers = %+v, want node 1 with username bob", ktReclaimed.Peers)
			}
		})
	}

	// Verify username persistence across SQLite restart.
	st, dbPath, signer, verifier, clk := newTestSQLiteStore(t)
	if _, err := st.EnrollNode(1, testWGKey(21), keytable.IPv4(10, 253, 2, 1), nil, "us-east"); err != nil {
		t.Fatalf("EnrollNode(1) error: %v", err)
	}
	if _, err := st.SetUsername(1, "alice-85"); err != nil {
		t.Fatalf("SetUsername(1, alice-85) error: %v", err)
	}
	if err := st.Close(); err != nil {
		t.Fatalf("Close() before restart error: %v", err)
	}

	reopened, err := store.NewSQLiteStore(dbPath, signer, 24*time.Hour, clk.Now)
	if err != nil {
		t.Fatalf("NewSQLiteStore(reopen) error: %v", err)
	}
	defer func() {
		if closeErr := reopened.Close(); closeErr != nil {
			t.Errorf("reopened.Close() error: %v", closeErr)
		}
	}()

	peers, err := reopened.ListPeers()
	if err != nil {
		t.Fatalf("reopened.ListPeers() error: %v", err)
	}
	if len(peers) != 1 || peers[0].Username != "alice-85" {
		t.Fatalf("reopened.ListPeers() = %+v, want username alice-85", peers)
	}
	kt, err := verifier.VerifySignedKeyTable(reopened.Latest(), clk.Now(), 1)
	if err != nil {
		t.Fatalf("VerifySignedKeyTable(reopened) error: %v", err)
	}
	if len(kt.Peers) != 1 || kt.Peers[0].Username != "alice-85" {
		t.Fatalf("reopened Latest() peers = %+v, want username alice-85", kt.Peers)
	}
}

func TestSQLiteUsernameColumnMigration(t *testing.T) {
	t.Parallel()

	dbPath := filepath.Join(t.TempDir(), "legacy.sqlite")
	rawDB, err := sql.Open("sqlite", dbPath)
	if err != nil {
		t.Fatalf("sql.Open() error: %v", err)
	}
	legacyDDL := `
		CREATE TABLE peers (
			node_id INTEGER PRIMARY KEY,
			wg_public_key BLOB NOT NULL UNIQUE,
			mgmt_ip INTEGER NOT NULL UNIQUE,
			underlays_json TEXT NOT NULL,
			relay_region TEXT NOT NULL
		);
	`
	if _, err := rawDB.Exec(legacyDDL); err != nil {
		_ = rawDB.Close()
		t.Fatalf("create legacy peers table: %v", err)
	}
	if err := rawDB.Close(); err != nil {
		t.Fatalf("rawDB.Close() error: %v", err)
	}

	signer, err := keytable.GenerateSignerV1("coord-migrate-v1")
	if err != nil {
		t.Fatalf("GenerateSignerV1() error: %v", err)
	}
	st, err := store.NewSQLiteStore(dbPath, signer, time.Hour, time.Now)
	if err != nil {
		t.Fatalf("NewSQLiteStore(legacy DB) error: %v", err)
	}
	defer func() {
		if closeErr := st.Close(); closeErr != nil {
			t.Errorf("st.Close() error: %v", closeErr)
		}
	}()

	if _, err := st.EnrollNode(1, testWGKey(33), keytable.IPv4(10, 253, 3, 1), nil, "us-east"); err != nil {
		t.Fatalf("EnrollNode(1) on migrated DB error: %v", err)
	}
	if _, err := st.SetUsername(1, "migrated"); err != nil {
		t.Fatalf("SetUsername(1, migrated) error: %v", err)
	}
	peers, err := st.ListPeers()
	if err != nil || len(peers) != 1 || peers[0].Username != "migrated" {
		t.Fatalf("ListPeers() after migration = (%+v, %v), want username migrated", peers, err)
	}
}

func TestSQLiteStatefulGenerativeModelConformance(t *testing.T) {
	t.Parallel()

	runStatefulGenerativeModelConformance(t, func(
		t *testing.T,
		signer *keytable.SignerV1,
		leaseTTL time.Duration,
		now func() time.Time,
	) store.Store {
		t.Helper()
		dbPath := filepath.Join(t.TempDir(), "gen.sqlite")
		st, err := store.NewSQLiteStore(dbPath, signer, leaseTTL, now)
		if err != nil {
			t.Fatalf("NewSQLiteStore() error: %v", err)
		}
		t.Cleanup(func() {
			if err := st.Close(); err != nil {
				t.Errorf("SQLiteStore.Close() error: %v", err)
			}
		})
		return st
	})
}

func TestStoreDeltaRingAndEviction(t *testing.T) {
	t.Parallel()

	backends := []struct {
		name string
		make func(t *testing.T) (store.Store, *keytable.Verifier, *fakeClock)
	}{
		{
			name: "memory",
			make: func(t *testing.T) (store.Store, *keytable.Verifier, *fakeClock) {
				t.Helper()
				st, verifier, clk := newTestStore(t)
				return st, verifier, clk
			},
		},
		{
			name: "sqlite",
			make: func(t *testing.T) (store.Store, *keytable.Verifier, *fakeClock) {
				t.Helper()
				st, _, _, verifier, clk := newTestSQLiteStore(t)
				return st, verifier, clk
			},
		},
	}

	for _, b := range backends {
		t.Run(b.name, func(t *testing.T) {
			t.Parallel()

			st, verifier, clk := b.make(t)

			// Epoch 1: enroll node 1.
			skt1, err := st.EnrollNode(1, testWGKey(1), keytable.IPv4(10, 253, 0, 1), nil, "us-west")
			if err != nil {
				t.Fatalf("EnrollNode(1) error: %v", err)
			}
			kt, err := verifier.VerifySignedKeyTable(skt1, clk.Now(), 0)
			if err != nil {
				t.Fatalf("VerifySignedKeyTable(epoch 1) error: %v", err)
			}

			// Epoch 2..70: exceed DefaultDeltaHistorySize (64) to trigger ring eviction.
			totalEpochs := uint64(store.DefaultDeltaHistorySize + 6)
			for ep := uint64(2); ep <= totalEpochs; ep++ {
				if ep == 2 {
					if _, err := st.EnrollNode(2, testWGKey(2), keytable.IPv4(10, 253, 0, 2), nil, "eu-central"); err != nil {
						t.Fatalf("EnrollNode(2) error: %v", err)
					}
				} else if ep == 3 {
					if _, err := st.RevokeNode(2); err != nil {
						t.Fatalf("RevokeNode(2) error: %v", err)
					}
				} else {
					if _, err := st.RefreshLease(); err != nil {
						t.Fatalf("RefreshLease(epoch %d) error: %v", ep, err)
					}
				}
			}

			// Oldest retained base epoch is totalEpochs - DefaultDeltaHistorySize.
			oldestRetained := totalEpochs - store.DefaultDeltaHistorySize
			for evicted := uint64(0); evicted < oldestRetained; evicted++ {
				if sd, ok := st.DeltaSince(evicted); ok || sd != nil {
					t.Errorf("DeltaSince(%d) = (%v, %v), want (nil, false) after eviction", evicted, sd, ok)
				}
			}
			for base := oldestRetained; base < totalEpochs; base++ {
				if sd, ok := st.DeltaSince(base); !ok || sd == nil {
					t.Errorf("DeltaSince(%d) = (%v, %v), want retained delta", base, sd, ok)
				}
			}
			// Future epoch has no delta.
			if sd, ok := st.DeltaSince(totalEpochs); ok || sd != nil {
				t.Errorf("DeltaSince(%d) = (%v, %v), want (nil, false)", totalEpochs, sd, ok)
			}

			// Verify incremental chain from a fresh snapshot applies identically to Latest().
			baseKT, err := verifier.VerifySignedKeyTable(st.Latest(), clk.Now(), kt.Epoch)
			if err != nil {
				t.Fatalf("VerifySignedKeyTable(latest) error: %v", err)
			}
			if _, err := st.EnrollNode(3, testWGKey(3), keytable.IPv4(10, 253, 0, 3), nil, "ap-east"); err != nil {
				t.Fatalf("EnrollNode(3) error: %v", err)
			}
			if _, err := st.AllocateClientIP(3, keytable.IPv4(10, 128, 0, 10)); err != nil {
				t.Fatalf("AllocateClientIP(3) error: %v", err)
			}
			if _, err := st.RevokeNode(3); err != nil {
				t.Fatalf("RevokeNode(3) error: %v", err)
			}

			cur := baseKT
			for e := baseKT.Epoch; e < baseKT.Epoch+3; e++ {
				sd, ok := st.DeltaSince(e)
				if !ok {
					t.Fatalf("DeltaSince(%d) missing", e)
				}
				cur, err = verifier.VerifyAndApplyDelta(cur, sd, clk.Now())
				if err != nil {
					t.Fatalf("VerifyAndApplyDelta(base=%d) error: %v", e, err)
				}
			}

			latestKT, err := verifier.VerifySignedKeyTable(st.Latest(), clk.Now(), baseKT.Epoch)
			if err != nil {
				t.Fatalf("VerifySignedKeyTable(final) error: %v", err)
			}
			wantDigest, err := keytable.CanonicalKeyTableSHA384(latestKT)
			if err != nil {
				t.Fatalf("CanonicalKeyTableSHA384(latest) error: %v", err)
			}
			gotDigest, err := keytable.CanonicalKeyTableSHA384(cur)
			if err != nil {
				t.Fatalf("CanonicalKeyTableSHA384(cur) error: %v", err)
			}
			if gotDigest != wantDigest {
				t.Fatal("delta-applied KeyTable digest does not match Latest() snapshot")
			}
		})
	}
}

func TestStoreGetPeerMLKEMKeyAndCompactBroadcast(t *testing.T) {
	t.Parallel()

	backends := []struct {
		name string
		make func(t *testing.T) (store.Store, func(bool), *keytable.Verifier, *fakeClock)
	}{
		{
			name: "memory",
			make: func(t *testing.T) (store.Store, func(bool), *keytable.Verifier, *fakeClock) {
				t.Helper()
				st, verifier, clk := newTestStore(t)
				return st, st.SetCompactBroadcast, verifier, clk
			},
		},
		{
			name: "sqlite",
			make: func(t *testing.T) (store.Store, func(bool), *keytable.Verifier, *fakeClock) {
				t.Helper()
				st, _, _, verifier, clk := newTestSQLiteStore(t)
				return st, st.SetCompactBroadcast, verifier, clk
			},
		},
	}

	for _, b := range backends {
		t.Run(b.name, func(t *testing.T) {
			t.Parallel()

			st, setCompact, verifier, clk := b.make(t)
			setCompact(true)

			key1 := testWGKey(10)
			key2 := testWGKey(20)
			if _, err := st.EnrollNode(1, key1, keytable.IPv4(10, 253, 0, 10), nil, "us-west"); err != nil {
				t.Fatalf("EnrollNode(1) error: %v", err)
			}
			if _, err := st.EnrollNode(2, key2, keytable.IPv4(10, 253, 0, 20), nil, "eu-west"); err != nil {
				t.Fatalf("EnrollNode(2) error: %v", err)
			}

			// Invalid lookup args.
			if _, _, _, err := st.GetPeerMLKEMKey(0, nil); !errors.Is(err, store.ErrInvalidInput) {
				t.Errorf("GetPeerMLKEMKey(0, nil) error = %v, want %v", err, store.ErrInvalidInput)
			}
			if _, _, _, err := st.GetPeerMLKEMKey(0, []byte{1, 2, 3}); !errors.Is(err, store.ErrInvalidInput) {
				t.Errorf("GetPeerMLKEMKey(0, short) error = %v, want %v", err, store.ErrInvalidInput)
			}
			if _, _, _, err := st.GetPeerMLKEMKey(99, nil); !errors.Is(err, store.ErrNodeNotFound) {
				t.Errorf("GetPeerMLKEMKey(unknown) error = %v, want %v", err, store.ErrNodeNotFound)
			}
			// Enrolled but unregistered ML-KEM key.
			if _, _, _, err := st.GetPeerMLKEMKey(1, nil); !errors.Is(err, store.ErrMLKEMKeyNotRegistered) {
				t.Errorf("GetPeerMLKEMKey(unregistered) error = %v, want %v", err, store.ErrMLKEMKeyNotRegistered)
			}

			dk1, err := mlkem.GenerateKey1024()
			if err != nil {
				t.Fatalf("mlkem.GenerateKey1024() error: %v", err)
			}
			ek1 := dk1.EncapsulationKey().Bytes()
			commit1 := sha256.Sum256(ek1)

			sktBeforeReg, err := st.SetMLKEMCommitment(1, commit1)
			if err != nil {
				t.Fatalf("SetMLKEMCommitment(1) error: %v", err)
			}
			ktBefore, err := verifier.VerifySignedKeyTable(sktBeforeReg, clk.Now(), 0)
			if err != nil {
				t.Fatalf("VerifySignedKeyTable(before reg) error: %v", err)
			}
			if ktBefore.Peers[0].MlkemKeyRegistered {
				t.Fatal("MlkemKeyRegistered = true before RegisterMLKEMKey")
			}

			sktAfterReg, err := st.RegisterMLKEMKey(1, ek1)
			if err != nil {
				t.Fatalf("RegisterMLKEMKey(1) error: %v", err)
			}
			ktAfter, err := verifier.VerifySignedKeyTable(sktAfterReg, clk.Now(), ktBefore.Epoch)
			if err != nil {
				t.Fatalf("VerifySignedKeyTable(after reg) error: %v", err)
			}

			// In compact broadcast mode, MlkemPublicKey is omitted while
			// MlkemKeyRegistered=true and the 32-byte commitment is preserved.
			p1 := ktAfter.Peers[0]
			if len(p1.MlkemPublicKey) != 0 {
				t.Errorf("compact broadcast peer 1 len(MlkemPublicKey) = %d, want 0", len(p1.MlkemPublicKey))
			}
			if !p1.MlkemKeyRegistered {
				t.Error("compact broadcast peer 1 MlkemKeyRegistered = false, want true")
			}
			if !bytes.Equal(p1.MlkemPubkeySha256, commit1[:]) {
				t.Error("compact broadcast peer 1 MlkemPubkeySha256 mismatch")
			}

			// Delta from ktBefore -> ktAfter also applies cleanly in compact mode!
			sdelta, ok := st.DeltaSince(ktBefore.Epoch)
			if !ok {
				t.Fatalf("DeltaSince(%d) missing", ktBefore.Epoch)
			}
			ktFromDelta, err := verifier.VerifyAndApplyDelta(ktBefore, sdelta, clk.Now())
			if err != nil {
				t.Fatalf("VerifyAndApplyDelta(compact) error: %v", err)
			}
			if !ktFromDelta.Peers[0].MlkemKeyRegistered || len(ktFromDelta.Peers[0].MlkemPublicKey) != 0 {
				t.Fatalf("delta-applied compact peer = %+v, want registered without raw key", ktFromDelta.Peers[0])
			}

			// GetPeerMLKEMKey returns full 1,568-byte key by nodeID and by wgPubKey.
			resolvedID, gotEK, gotCommit, err := st.GetPeerMLKEMKey(1, nil)
			if err != nil {
				t.Fatalf("GetPeerMLKEMKey(1, nil) error: %v", err)
			}
			if resolvedID != 1 || !bytes.Equal(gotEK, ek1) || !bytes.Equal(gotCommit, commit1[:]) {
				t.Fatalf("GetPeerMLKEMKey(1, nil) returned mismatched key/commit (node=%d, ekLen=%d)", resolvedID, len(gotEK))
			}

			resolvedID, gotEK, gotCommit, err = st.GetPeerMLKEMKey(0, key1[:])
			if err != nil {
				t.Fatalf("GetPeerMLKEMKey(0, key1) error: %v", err)
			}
			if resolvedID != 1 || !bytes.Equal(gotEK, ek1) || !bytes.Equal(gotCommit, commit1[:]) {
				t.Fatalf("GetPeerMLKEMKey(0, key1) returned mismatched key/commit")
			}

			// Mismatched nodeID + wgPubKey is rejected.
			if _, _, _, err := st.GetPeerMLKEMKey(1, key2[:]); !errors.Is(err, store.ErrNodeNotFound) {
				t.Errorf("GetPeerMLKEMKey(1, key2) error = %v, want %v", err, store.ErrNodeNotFound)
			}

			// Revoked peer must no longer be returned by GetPeerMLKEMKey.
			if _, err := st.RevokeNode(1); err != nil {
				t.Fatalf("RevokeNode(1) error: %v", err)
			}
			if _, _, _, err := st.GetPeerMLKEMKey(1, nil); !errors.Is(err, store.ErrNodeNotFound) {
				t.Errorf("GetPeerMLKEMKey(revoked by id) error = %v, want %v", err, store.ErrNodeNotFound)
			}
			if _, _, _, err := st.GetPeerMLKEMKey(0, key1[:]); !errors.Is(err, store.ErrNodeNotFound) {
				t.Errorf("GetPeerMLKEMKey(revoked by wgKey) error = %v, want %v", err, store.ErrNodeNotFound)
			}
		})
	}
}

func TestStoreCRDTRevocationsAndLocators(t *testing.T) {
	t.Parallel()

	backends := []struct {
		name string
		make func(t *testing.T) (store.Store, *keytable.Verifier, *fakeClock)
	}{
		{
			name: "memory",
			make: func(t *testing.T) (store.Store, *keytable.Verifier, *fakeClock) {
				t.Helper()
				st, verifier, clk := newTestStore(t)
				return st, verifier, clk
			},
		},
		{
			name: "sqlite",
			make: func(t *testing.T) (store.Store, *keytable.Verifier, *fakeClock) {
				t.Helper()
				st, _, _, verifier, clk := newTestSQLiteStore(t)
				return st, verifier, clk
			},
		},
	}

	for _, b := range backends {
		t.Run(b.name, func(t *testing.T) {
			t.Parallel()

			st, verifier, clk := b.make(t)
			k1 := testWGKey(101)
			k1Rot := testWGKey(102)
			k2 := testWGKey(103)

			if _, err := st.EnrollNode(1, k1, keytable.IPv4(10, 253, 1, 1), nil, "us-east"); err != nil {
				t.Fatalf("EnrollNode(1) error: %v", err)
			}
			if _, err := st.EnrollNode(2, k2, keytable.IPv4(10, 253, 1, 2), nil, "eu-west"); err != nil {
				t.Fatalf("EnrollNode(2) error: %v", err)
			}

			// LocatorLWWMap updates must NOT advance the global KeyTable epoch.
			beforeLatest := st.Latest()
			ktBefore, err := verifier.VerifySignedKeyTable(beforeLatest, clk.Now(), 0)
			if err != nil {
				t.Fatalf("VerifySignedKeyTable(before) error: %v", err)
			}

			loc1 := crdt.Locator{
				NodeID:        1,
				SeqNum:        1,
				Underlays:     []crdt.UnderlayAddr{{Host: "198.51.100.1", Port: 51820}},
				RelayRegion:   "us-east",
				UpdatedAtUnix: clk.Now().Unix(),
			}
			if !st.UpdateLocatorCRDT(loc1) {
				t.Fatal("UpdateLocatorCRDT(loc1) = false, want true")
			}
			if st.UpdateLocatorCRDT(loc1) {
				t.Fatal("UpdateLocatorCRDT(loc1 duplicate) = true, want false")
			}
			gotLoc, ok := st.Locators().Get(1)
			if !ok || gotLoc.SeqNum != 1 || len(gotLoc.Underlays) != 1 || gotLoc.Underlays[0].Host != "198.51.100.1" {
				t.Fatalf("Locators().Get(1) = (%+v, %v), want loc1", gotLoc, ok)
			}

			afterLatest := st.Latest()
			ktAfter, err := verifier.VerifySignedKeyTable(afterLatest, clk.Now(), 0)
			if err != nil {
				t.Fatalf("VerifySignedKeyTable(after locator) error: %v", err)
			}
			if ktAfter.Epoch != ktBefore.Epoch {
				t.Fatalf("UpdateLocatorCRDT bumped KeyTable epoch from %d to %d", ktBefore.Epoch, ktAfter.Epoch)
			}

			// RotateKey and RevokeNode must both sign and record RevocationCertificates.
			if _, err := st.RotateKey(1, k1Rot); err != nil {
				t.Fatalf("RotateKey(1) error: %v", err)
			}
			if _, err := st.RevokeNode(2); err != nil {
				t.Fatalf("RevokeNode(2) error: %v", err)
			}

			certs := st.RevocationCerts()
			if len(certs) != 2 {
				t.Fatalf("len(RevocationCerts()) = %d, want 2", len(certs))
			}
			seen := make(map[[32]byte]bool, 2)
			for _, cert := range certs {
				if err := crdt.VerifyRevocationCert(verifier, cert); err != nil {
					t.Fatalf("VerifyRevocationCert(%x) error: %v", cert.WGPublicKey[:4], err)
				}
				seen[cert.WGPublicKey] = true
			}
			if !seen[k1] || !seen[k2] {
				t.Fatalf("RevocationCerts missing expected keys: seen k1=%v k2=%v", seen[k1], seen[k2])
			}
		})
	}

	// Verify SQLiteStore reloads signed revocation certs across reopen.
	t.Run("sqlite_reopen_revocation_certs", func(t *testing.T) {
		t.Parallel()
		st, dbPath, signer, verifier, clk := newTestSQLiteStore(t)
		k1 := testWGKey(201)
		if _, err := st.EnrollNode(1, k1, keytable.IPv4(10, 253, 2, 1), nil, "us-east"); err != nil {
			t.Fatalf("EnrollNode(1) error: %v", err)
		}
		if _, err := st.RevokeNode(1); err != nil {
			t.Fatalf("RevokeNode(1) error: %v", err)
		}
		if err := st.Close(); err != nil {
			t.Fatalf("Close() error: %v", err)
		}

		reopened, err := store.NewSQLiteStore(dbPath, signer, time.Hour, clk.Now)
		if err != nil {
			t.Fatalf("NewSQLiteStore(reopen) error: %v", err)
		}
		t.Cleanup(func() {
			if closeErr := reopened.Close(); closeErr != nil {
				t.Errorf("reopened.Close() error: %v", closeErr)
			}
		})

		certs := reopened.RevocationCerts()
		if len(certs) != 1 || certs[0].WGPublicKey != k1 {
			t.Fatalf("reopened RevocationCerts() = %+v, want 1 cert for k1", certs)
		}
		if err := crdt.VerifyRevocationCert(verifier, certs[0]); err != nil {
			t.Fatalf("VerifyRevocationCert(reopened) error: %v", err)
		}
	})
}

func TestSQLiteStoreBumpEpochAndReopenPersistence(t *testing.T) {
	t.Parallel()

	st, dbPath, signer, verifier, clk := newTestSQLiteStore(t)
	if _, err := st.EnrollNode(1, testWGKey(11), keytable.IPv4(10, 253, 5, 1), nil, "us-east"); err != nil {
		t.Fatalf("EnrollNode(1) error: %v", err)
	}
	if _, err := st.EnrollNode(2, testWGKey(12), keytable.IPv4(10, 253, 5, 2), nil, "us-west"); err != nil {
		t.Fatalf("EnrollNode(2) error: %v", err)
	}

	// Non-increasing target epochs must be rejected without mutating state.
	for _, bad := range []uint64{0, 1, 2} {
		if _, err := st.BumpEpoch(bad); !errors.Is(err, store.ErrInvalidInput) {
			t.Errorf("BumpEpoch(%d) error = %v, want %v", bad, err, store.ErrInvalidInput)
		}
	}

	ch, unsub := st.Subscribe()
	defer unsub()

	clk.Advance(15 * time.Minute)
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

	select {
	case subSKT := <-ch:
		subKT, vErr := verifier.VerifySignedKeyTable(subSKT, clk.Now(), 2)
		if vErr != nil || subKT.Epoch != 100 {
			t.Fatalf("subscriber received (%+v, %v), want epoch 100", subKT, vErr)
		}
	case <-time.After(time.Second):
		t.Fatal("timed out waiting for subscriber broadcast on BumpEpoch")
	}

	if _, ok := st.DeltaSince(2); !ok {
		t.Error("DeltaSince(2) = false after BumpEpoch(100), want true")
	}

	// Close and reopen SQLiteStore to confirm epoch 100 persisted atomically.
	if err := st.Close(); err != nil {
		t.Fatalf("Close() error: %v", err)
	}
	reopened, err := store.NewSQLiteStore(dbPath, signer, time.Hour, clk.Now)
	if err != nil {
		t.Fatalf("NewSQLiteStore(reopen) error: %v", err)
	}
	t.Cleanup(func() {
		if closeErr := reopened.Close(); closeErr != nil {
			t.Errorf("reopened.Close() error: %v", closeErr)
		}
	})

	reopenedKT, err := verifier.VerifySignedKeyTable(reopened.Latest(), clk.Now(), 2)
	if err != nil {
		t.Fatalf("VerifySignedKeyTable(reopened) error: %v", err)
	}
	if reopenedKT.Epoch != 100 || len(reopenedKT.Peers) != 2 {
		t.Fatalf("reopened KeyTable = (epoch=%d, peers=%d), want (100, 2)", reopenedKT.Epoch, len(reopenedKT.Peers))
	}

	// Reject stale BumpEpoch after reopen; next RefreshLease advances to 101.
	if _, err := reopened.BumpEpoch(100); !errors.Is(err, store.ErrInvalidInput) {
		t.Errorf("reopened.BumpEpoch(100) error = %v, want %v", err, store.ErrInvalidInput)
	}
	refreshed, err := reopened.RefreshLease()
	if err != nil {
		t.Fatalf("reopened.RefreshLease() error: %v", err)
	}
	refKT, err := verifier.VerifySignedKeyTable(refreshed, clk.Now(), 100)
	if err != nil {
		t.Fatalf("VerifySignedKeyTable(101) error: %v", err)
	}
	if refKT.Epoch != 101 {
		t.Errorf("reopened.RefreshLease() epoch = %d, want 101", refKT.Epoch)
	}
}

func TestSQLiteStoreReloadIfStaleExternalWriter(t *testing.T) {
	t.Parallel()

	coordStore, dbPath, signer, verifier, clk := newTestSQLiteStore(t)

	// Open a second independent SQLiteStore handle to the same DB file,
	// simulating an external rcn-noc CLI invocation while coord is live.
	nocStore, err := store.NewSQLiteStore(dbPath, signer, 24*time.Hour, clk.Now)
	if err != nil {
		t.Fatalf("NewSQLiteStore(noc) error: %v", err)
	}
	t.Cleanup(func() {
		if closeErr := nocStore.Close(); closeErr != nil {
			t.Errorf("nocStore.Close() error: %v", closeErr)
		}
	})

	subCh, unsub := coordStore.Subscribe()
	defer unsub()

	// No external write yet -> ReloadIfStale must be a cheap no-op and broadcast nothing.
	reloaded, ep, err := coordStore.ReloadIfStale()
	if err != nil || reloaded || ep != 0 {
		t.Fatalf("ReloadIfStale(clean) = (%v, %d, %v), want (false, 0, nil)", reloaded, ep, err)
	}
	select {
	case unexpected := <-subCh:
		t.Fatalf("unexpected broadcast on no-op ReloadIfStale: %+v", unexpected)
	default:
	}

	kt0 := &rcnpb.KeyTable{}
	if err := proto.Unmarshal(coordStore.Latest().CanonicalPayload, kt0); err != nil {
		t.Fatalf("proto.Unmarshal(epoch 0) error: %v", err)
	}
	if kt0.Epoch != 0 {
		t.Fatalf("initial Latest() epoch = %d, want 0", kt0.Epoch)
	}

	// External writer enrolls peers 1 and 2 (disk moves epoch 0 -> 1 -> 2).
	key1 := testWGKey(141)
	key2 := testWGKey(142)
	if _, err := nocStore.EnrollNode(1, key1, keytable.IPv4(10, 253, 9, 1), nil, "us-east"); err != nil {
		t.Fatalf("nocStore.EnrollNode(1) error: %v", err)
	}
	if _, err := nocStore.EnrollNode(2, key2, keytable.IPv4(10, 253, 9, 2), nil, "us-west"); err != nil {
		t.Fatalf("nocStore.EnrollNode(2) error: %v", err)
	}

	// Before reload, coordStore still serves stale epoch 0.
	staleKT := &rcnpb.KeyTable{}
	if err := proto.Unmarshal(coordStore.Latest().CanonicalPayload, staleKT); err != nil || staleKT.Epoch != 0 {
		t.Fatalf("stale Latest() = (epoch=%d, err=%v), want (0, nil)", staleKT.Epoch, err)
	}

	// ReloadIfStale picks up epoch 2, stores signed delta 0->2, and broadcasts to subscribers.
	reloaded, ep, err = coordStore.ReloadIfStale()
	if err != nil || !reloaded || ep != 2 {
		t.Fatalf("ReloadIfStale(after enrolls) = (%v, %d, %v), want (true, 2, nil)", reloaded, ep, err)
	}
	kt2, err := verifier.VerifySignedKeyTable(coordStore.Latest(), clk.Now(), 1)
	if err != nil {
		t.Fatalf("VerifySignedKeyTable(epoch 2) error: %v", err)
	}
	if kt2.Epoch != 2 || len(kt2.Peers) != 2 {
		t.Fatalf("reloaded Latest() = (epoch=%d, peers=%d), want (2, 2)", kt2.Epoch, len(kt2.Peers))
	}
	select {
	case subSKT := <-subCh:
		subKT, vErr := verifier.VerifySignedKeyTable(subSKT, clk.Now(), 1)
		if vErr != nil || subKT.Epoch != 2 || len(subKT.Peers) != 2 {
			t.Fatalf("subscriber received (%+v, %v), want epoch 2 with 2 peers", subKT, vErr)
		}
	case <-time.After(time.Second):
		t.Fatal("timed out waiting for subscriber broadcast after enroll reload")
	}
	delta0to2, ok := coordStore.DeltaSince(0)
	if !ok {
		t.Fatal("DeltaSince(0) = false after reload to epoch 2, want true")
	}
	applied2, err := verifier.VerifyAndApplyDelta(kt0, delta0to2, clk.Now())
	if err != nil || applied2.Epoch != 2 || len(applied2.Peers) != 2 {
		t.Fatalf("VerifyAndApplyDelta(0->2) = (%+v, %v), want epoch 2 with 2 peers", applied2, err)
	}

	// Immediate second ReloadIfStale is a no-op with no duplicate broadcast.
	reloaded, ep, err = coordStore.ReloadIfStale()
	if err != nil || reloaded || ep != 2 {
		t.Fatalf("ReloadIfStale(second call) = (%v, %d, %v), want (false, 2, nil)", reloaded, ep, err)
	}
	select {
	case unexpected := <-subCh:
		t.Fatalf("unexpected duplicate broadcast on no-op ReloadIfStale: %+v", unexpected)
	default:
	}

	// External writer revokes peer 2 (disk moves epoch 2 -> 3).
	if _, err := nocStore.RevokeNode(2); err != nil {
		t.Fatalf("nocStore.RevokeNode(2) error: %v", err)
	}

	reloaded, ep, err = coordStore.ReloadIfStale()
	if err != nil || !reloaded || ep != 3 {
		t.Fatalf("ReloadIfStale(after revoke) = (%v, %d, %v), want (true, 3, nil)", reloaded, ep, err)
	}
	kt3, err := verifier.VerifySignedKeyTable(coordStore.Latest(), clk.Now(), 2)
	if err != nil {
		t.Fatalf("VerifySignedKeyTable(epoch 3) error: %v", err)
	}
	if kt3.Epoch != 3 || len(kt3.Peers) != 1 || kt3.Peers[0].NodeId != 1 {
		t.Fatalf("reloaded Latest() after revoke = (epoch=%d, peers=%+v), want epoch 3 with only node 1", kt3.Epoch, kt3.Peers)
	}
	select {
	case subSKT := <-subCh:
		subKT, vErr := verifier.VerifySignedKeyTable(subSKT, clk.Now(), 2)
		if vErr != nil || subKT.Epoch != 3 || len(subKT.Peers) != 1 {
			t.Fatalf("subscriber after revoke = (%+v, %v), want epoch 3 with 1 peer", subKT, vErr)
		}
	case <-time.After(time.Second):
		t.Fatal("timed out waiting for subscriber broadcast after revoke reload")
	}

	delta2to3, ok := coordStore.DeltaSince(2)
	if !ok {
		t.Fatal("DeltaSince(2) = false after revoke reload, want true")
	}
	applied3, err := verifier.VerifyAndApplyDelta(kt2, delta2to3, clk.Now())
	if err != nil || applied3.Epoch != 3 || len(applied3.Peers) != 1 || applied3.Peers[0].NodeId != 1 {
		t.Fatalf("VerifyAndApplyDelta(2->3) = (%+v, %v), want epoch 3 with only node 1", applied3, err)
	}

	// Revocation certificate written by nocStore must be loaded into coordStore's CRDT.
	certs := coordStore.RevocationCerts()
	if len(certs) != 1 || certs[0].WGPublicKey != key2 {
		t.Fatalf("coordStore.RevocationCerts() = %+v, want 1 cert for key2", certs)
	}
	if err := crdt.VerifyRevocationCert(verifier, certs[0]); err != nil {
		t.Fatalf("VerifyRevocationCert(reloaded) error: %v", err)
	}

	// In-process mutation on coordStore before ReloadIfStale must NOT collide with
	// or roll back an external writer's epoch.
	if _, err := nocStore.EnrollNode(3, testWGKey(143), keytable.IPv4(10, 253, 9, 3), nil, "eu-central"); err != nil {
		t.Fatalf("nocStore.EnrollNode(3) error: %v", err)
	}
	if _, err := coordStore.BumpEpoch(4); !errors.Is(err, store.ErrInvalidInput) {
		t.Errorf("coordStore.BumpEpoch(4) while disk is at 4 error = %v, want %v", err, store.ErrInvalidInput)
	}
	refreshed, err := coordStore.RefreshLease()
	if err != nil {
		t.Fatalf("coordStore.RefreshLease() after external write error: %v", err)
	}
	kt5, err := verifier.VerifySignedKeyTable(refreshed, clk.Now(), 4)
	if err != nil {
		t.Fatalf("VerifySignedKeyTable(epoch 5) error: %v", err)
	}
	if kt5.Epoch != 5 || len(kt5.Peers) != 2 {
		t.Fatalf("RefreshLease() after external enroll = (epoch=%d, peers=%d), want (5, 2)", kt5.Epoch, len(kt5.Peers))
	}
	delta3to5, ok := coordStore.DeltaSince(3)
	if !ok {
		t.Fatal("DeltaSince(3) = false after RefreshLease across external write, want true")
	}
	applied5, err := verifier.VerifyAndApplyDelta(kt3, delta3to5, clk.Now())
	if err != nil || applied5.Epoch != 5 || len(applied5.Peers) != 2 {
		t.Fatalf("VerifyAndApplyDelta(3->5) = (%+v, %v), want epoch 5 with 2 peers", applied5, err)
	}

	// Closing coordStore causes subsequent ReloadIfStale to return an error cleanly.
	if err := coordStore.Close(); err != nil {
		t.Fatalf("coordStore.Close() error: %v", err)
	}
	if reloaded, _, err := coordStore.ReloadIfStale(); err == nil || reloaded {
		t.Errorf("ReloadIfStale(after Close) = (%v, err=%v), want (false, non-nil err)", reloaded, err)
	}
}

func TestSQLiteStoreReloadIfStaleConcurrent(t *testing.T) {
	t.Parallel()

	coordStore, dbPath, signer, verifier, clk := newTestSQLiteStore(t)
	nocStore, err := store.NewSQLiteStore(dbPath, signer, 24*time.Hour, clk.Now)
	if err != nil {
		t.Fatalf("NewSQLiteStore(noc) error: %v", err)
	}
	t.Cleanup(func() {
		if closeErr := nocStore.Close(); closeErr != nil {
			t.Errorf("nocStore.Close() error: %v", closeErr)
		}
	})

	subCh, unsub := coordStore.Subscribe()
	defer unsub()

	stop := make(chan struct{})
	var wg sync.WaitGroup

	// Concurrent readers exercising Latest, DeltaSince, and ReloadIfStale under -race.
	for range 3 {
		wg.Add(1)
		go func() {
			defer wg.Done()
			for {
				select {
				case <-stop:
					return
				default:
					if _, _, reloadErr := coordStore.ReloadIfStale(); reloadErr != nil {
						t.Errorf("concurrent ReloadIfStale() error: %v", reloadErr)
						return
					}
					_ = coordStore.Latest()
					_, _ = coordStore.DeltaSince(0)
				}
			}
		}()
	}

	// Drain subscriber channel concurrently.
	wg.Add(1)
	go func() {
		defer wg.Done()
		for {
			select {
			case <-stop:
				return
			case <-subCh:
			}
		}
	}()

	for i := uint64(1); i <= 6; i++ {
		if _, err := nocStore.EnrollNode(i, testWGKey(byte(160+i)), keytable.IPv4(10, 253, 10, byte(i)), nil, "us-east"); err != nil {
			t.Fatalf("nocStore.EnrollNode(%d) error: %v", i, err)
		}
		if i%2 == 0 {
			if _, err := nocStore.RevokeNode(i); err != nil {
				t.Fatalf("nocStore.RevokeNode(%d) error: %v", i, err)
			}
		}
	}

	close(stop)
	wg.Wait()

	// Final reload converges coordStore to the latest disk epoch (6 enrolls + 3 revokes = 9).
	if _, _, err := coordStore.ReloadIfStale(); err != nil {
		t.Fatalf("final ReloadIfStale() error: %v", err)
	}
	kt, err := verifier.VerifySignedKeyTable(coordStore.Latest(), clk.Now(), 0)
	if err != nil {
		t.Fatalf("VerifySignedKeyTable(final) error: %v", err)
	}
	if kt.Epoch != 9 || len(kt.Peers) != 3 {
		t.Fatalf("final Latest() = (epoch=%d, peers=%d), want (9, 3)", kt.Epoch, len(kt.Peers))
	}
	if got := len(coordStore.RevocationCerts()); got != 3 {
		t.Errorf("len(RevocationCerts()) = %d, want 3", got)
	}
}

func TestUnderlayHostValidationBothBackends(t *testing.T) {
	t.Parallel()

	backends := []struct {
		name string
		make func(t *testing.T) store.Store
	}{
		{
			name: "memory",
			make: func(t *testing.T) store.Store {
				st, _, _ := newTestStore(t)
				t.Cleanup(func() { _ = st.Close() })
				return st
			},
		},
		{
			name: "sqlite",
			make: func(t *testing.T) store.Store {
				st, _, _, _, _ := newTestSQLiteStore(t)
				return st
			},
		},
	}

	validHosts := []string{
		"198.51.100.1",
		"2001:db8::1",
		"relay1.example.com",
		"a-1.b-2.retrocomp.network",
		"localhost",
	}

	invalidEndpoints := []*rcnpb.UnderlayEndpoint{
		nil,
		{Host: "", Port: 51820},
		{Host: "198.51.100.1", Port: 0},
		{Host: "198.51.100.1", Port: 65536},
		{Host: "198.51.100.1\n[Peer]\nPublicKey=evil", Port: 51820},
		{Host: "198.51.100.1\r\nPostUp=id", Port: 51820},
		{Host: "198.51.100.1\x00", Port: 51820},
		{Host: "[2001:db8::1]", Port: 51820},
		{Host: "fe80::1%eth0", Port: 51820},
		{Host: "relay 1.example.com", Port: 51820},
		{Host: "relay\t1.example.com", Port: 51820},
		{Host: "999.999.999.999", Port: 51820},
		{Host: "-bad.example.com", Port: 51820},
		{Host: "bad-.example.com", Port: 51820},
		{Host: "bad..example.com", Port: 51820},
		{Host: ".example.com", Port: 51820},
		{Host: "example.com.", Port: 51820},
		{Host: "198.51.100.1:51820", Port: 51820},
		{Host: "host=injected", Port: 51820},
		{Host: "host#comment", Port: 51820},
		{Host: "exämple.com", Port: 51820},
	}

	for _, b := range backends {
		t.Run(b.name, func(t *testing.T) {
			t.Parallel()
			st := b.make(t)
			if _, err := st.EnrollNode(1, testWGKey(77), keytable.IPv4(10, 253, 7, 1), nil, "us-east"); err != nil {
				t.Fatalf("EnrollNode(1) error: %v", err)
			}

			for _, host := range validHosts {
				if _, err := st.UpdateUnderlay(1, []*rcnpb.UnderlayEndpoint{{Host: host, Port: 51820}}); err != nil {
					t.Errorf("UpdateUnderlay(valid host %q) error = %v, want nil", host, err)
				}
			}
			for _, ep := range invalidEndpoints {
				if _, err := st.UpdateUnderlay(1, []*rcnpb.UnderlayEndpoint{ep}); !errors.Is(err, store.ErrInvalidUnderlay) {
					t.Errorf("UpdateUnderlay(invalid %+v) error = %v, want %v", ep, err, store.ErrInvalidUnderlay)
				}
			}

			// Exactly MaxUnderlayEndpointsPerPeer (16) succeeds; 17 fails with ErrInvalidUnderlay.
			maxUnderlays := make([]*rcnpb.UnderlayEndpoint, store.MaxUnderlayEndpointsPerPeer)
			for i := range maxUnderlays {
				maxUnderlays[i] = &rcnpb.UnderlayEndpoint{Host: "198.51.100.1", Port: uint32(51820 + i)}
			}
			if _, err := st.UpdateUnderlay(1, maxUnderlays); err != nil {
				t.Errorf("UpdateUnderlay(%d endpoints) error = %v, want nil", len(maxUnderlays), err)
			}
			tooManyUnderlays := append(maxUnderlays, &rcnpb.UnderlayEndpoint{Host: "198.51.100.1", Port: 52000})
			if _, err := st.UpdateUnderlay(1, tooManyUnderlays); !errors.Is(err, store.ErrInvalidUnderlay) {
				t.Errorf("UpdateUnderlay(%d endpoints) error = %v, want %v", len(tooManyUnderlays), err, store.ErrInvalidUnderlay)
			}
			if _, err := st.EnrollNode(2, testWGKey(78), keytable.IPv4(10, 253, 7, 2), tooManyUnderlays, "us-east"); !errors.Is(err, store.ErrInvalidUnderlay) {
				t.Errorf("EnrollNode(%d endpoints) error = %v, want %v", len(tooManyUnderlays), err, store.ErrInvalidUnderlay)
			}
		})
	}
}

func TestSubscriberCapAndConcurrentBroadcastBothBackends(t *testing.T) {
	t.Parallel()

	type subCapStore interface {
		store.Store
		SetMaxSubscribers(limit int)
		TrySubscribe() (<-chan *rcnpb.SignedKeyTable, func(), error)
	}

	backends := []struct {
		name string
		make func(t *testing.T) subCapStore
	}{
		{
			name: "memory",
			make: func(t *testing.T) subCapStore {
				st, _, _ := newTestStore(t)
				t.Cleanup(func() { _ = st.Close() })
				return st
			},
		},
		{
			name: "sqlite",
			make: func(t *testing.T) subCapStore {
				st, _, _, _, _ := newTestSQLiteStore(t)
				return st
			},
		},
	}

	for _, b := range backends {
		t.Run(b.name, func(t *testing.T) {
			t.Parallel()
			st := b.make(t)
			st.SetMaxSubscribers(2)

			ch1, unsub1, err := st.TrySubscribe()
			if err != nil {
				t.Fatalf("TrySubscribe(1) error: %v", err)
			}
			ch2, unsub2, err := st.TrySubscribe()
			if err != nil {
				t.Fatalf("TrySubscribe(2) error: %v", err)
			}
			if _, _, err := st.TrySubscribe(); !errors.Is(err, store.ErrTooManySubscribers) {
				t.Fatalf("TrySubscribe(3) error = %v, want %v", err, store.ErrTooManySubscribers)
			}

			// Subscribe() rejects cleanly by returning an immediately closed channel.
			rejectedCh, rejectedUnsub := st.Subscribe()
			if _, ok := <-rejectedCh; ok {
				t.Fatal("Subscribe() over cap returned open channel, want closed")
			}
			rejectedUnsub()

			// Unsubscribing frees a slot.
			unsub1()
			if _, ok := <-ch1; ok {
				t.Fatal("unsubscribed ch1 still open")
			}
			ch3, unsub3, err := st.TrySubscribe()
			if err != nil {
				t.Fatalf("TrySubscribe(after unsub) error: %v", err)
			}

			// Concurrent broadcasts + unsubscribes must remain race-free and panic-free.
			var wg sync.WaitGroup
			wg.Add(2)
			go func() {
				defer wg.Done()
				for range 10 {
					if _, err := st.RefreshLease(); err != nil {
						t.Errorf("RefreshLease() error: %v", err)
						return
					}
				}
			}()
			go func() {
				defer wg.Done()
				time.Sleep(time.Millisecond)
				unsub2()
				for range ch3 {
					// Drain until closed.
					break
				}
				unsub3()
			}()
			wg.Wait()
			_ = ch2
		})
	}
}

func TestSQLiteBeginImmediateConcurrentWritersAndReadOnlySnapshots(t *testing.T) {
	t.Parallel()

	st1, dbPath, signer, _, clk := newTestSQLiteStore(t)
	st2, err := store.NewSQLiteStore(dbPath, signer, 24*time.Hour, clk.Now)
	if err != nil {
		t.Fatalf("NewSQLiteStore(second handle) error: %v", err)
	}
	t.Cleanup(func() { _ = st2.Close() })

	// Enroll one node so concurrent ListAllocations and ListPeers have data.
	if _, err := st1.EnrollNode(1, testWGKey(91), keytable.IPv4(10, 253, 9, 1), nil, "us-east"); err != nil {
		t.Fatalf("EnrollNode(1) error: %v", err)
	}

	var wg sync.WaitGroup
	wg.Add(3)
	go func() {
		defer wg.Done()
		for i := uint64(2); i <= 6; i++ {
			if _, err := st1.EnrollNode(i, testWGKey(byte(100+i)), keytable.IPv4(10, 253, 9, byte(i)), nil, "us-east"); err != nil {
				t.Errorf("st1.EnrollNode(%d) error: %v", i, err)
				return
			}
		}
	}()
	go func() {
		defer wg.Done()
		for range 5 {
			if _, _, err := st2.AllocateNextClientIP(1, 32); err != nil {
				t.Errorf("st2.AllocateNextClientIP(1) error: %v", err)
				return
			}
		}
	}()
	go func() {
		defer wg.Done()
		for range 10 {
			if _, err := st1.ListPeers(); err != nil {
				t.Errorf("st1.ListPeers() error: %v", err)
				return
			}
			if _, err := st2.ListAllocations(1); err != nil {
				t.Errorf("st2.ListAllocations(1) error: %v", err)
				return
			}
		}
	}()
	wg.Wait()

	allocs, err := st1.ListAllocations(1)
	if err != nil {
		t.Fatalf("ListAllocations(1) error: %v", err)
	}
	if len(allocs) != 5 {
		t.Fatalf("ListAllocations(1) len = %d, want 5", len(allocs))
	}
}

func TestSQLiteEnrollNodeFullAtomicSingleEpochAndRollback(t *testing.T) {
	t.Parallel()

	st, _, _, verifier, clk := newTestSQLiteStore(t)

	dk1, err := mlkem.GenerateKey1024()
	if err != nil {
		t.Fatalf("mlkem.GenerateKey1024(1) error: %v", err)
	}
	dk2, err := mlkem.GenerateKey1024()
	if err != nil {
		t.Fatalf("mlkem.GenerateKey1024(2) error: %v", err)
	}
	commit1 := sha256.Sum256(dk1.EncapsulationKey().Bytes())
	commit2 := sha256.Sum256(dk2.EncapsulationKey().Bytes())

	clientIP1 := keytable.IPv4(10, 128, 10, 1)
	clientIP2 := keytable.IPv4(10, 128, 10, 2)

	// Atomic full enrollment advances epoch by exactly 1 and persists all fields.
	skt1, err := st.EnrollNodeFull(
		1,
		testWGKey(61),
		keytable.IPv4(10, 253, 20, 1),
		[]*rcnpb.UnderlayEndpoint{{Host: "198.51.100.21", Port: 51820}},
		[]uint32{clientIP1, clientIP2},
		"us-east",
		commit1[:],
		"alice",
	)
	if err != nil {
		t.Fatalf("EnrollNodeFull(1) error: %v", err)
	}
	if got := st.LatestEpoch(); got != 1 {
		t.Fatalf("LatestEpoch() after EnrollNodeFull(1) = %d, want 1", got)
	}
	kt1, err := verifier.VerifySignedKeyTable(skt1, clk.Now(), 0)
	if err != nil {
		t.Fatalf("VerifySignedKeyTable(1) error: %v", err)
	}
	if kt1.Epoch != 1 || len(kt1.Peers) != 1 {
		t.Fatalf("kt1 = (epoch=%d peers=%d), want (1, 1)", kt1.Epoch, len(kt1.Peers))
	}
	p1 := kt1.Peers[0]
	if p1.NodeId != 1 || p1.Username != "alice" || !bytes.Equal(p1.MlkemPubkeySha256, commit1[:]) || len(p1.ClientIps) != 2 {
		t.Fatalf("peer 1 mismatch: %+v", p1)
	}

	// Duplicate ML-KEM commitment must roll back completely (zero partial state, epoch stays 1).
	clientIP3 := keytable.IPv4(10, 128, 10, 3)
	if _, err := st.EnrollNodeFull(
		2,
		testWGKey(62),
		keytable.IPv4(10, 253, 20, 2),
		nil,
		[]uint32{clientIP3},
		"us-west",
		commit1[:],
		"bob",
	); !errors.Is(err, store.ErrCommitmentInUse) {
		t.Fatalf("EnrollNodeFull(dup commit) err = %v, want %v", err, store.ErrCommitmentInUse)
	}

	// Duplicate username must roll back completely (zero partial state, epoch stays 1).
	if _, err := st.EnrollNodeFull(
		2,
		testWGKey(62),
		keytable.IPv4(10, 253, 20, 2),
		nil,
		[]uint32{clientIP3},
		"us-west",
		commit2[:],
		"alice",
	); !errors.Is(err, store.ErrUsernameInUse) {
		t.Fatalf("EnrollNodeFull(dup username) err = %v, want %v", err, store.ErrUsernameInUse)
	}

	// Duplicate in-use client IP must roll back completely.
	if _, err := st.EnrollNodeFull(
		2,
		testWGKey(62),
		keytable.IPv4(10, 253, 20, 2),
		nil,
		[]uint32{clientIP1},
		"us-west",
		commit2[:],
		"bob",
	); !errors.Is(err, store.ErrIPInUse) {
		t.Fatalf("EnrollNodeFull(dup client IP) err = %v, want %v", err, store.ErrIPInUse)
	}

	if got := st.LatestEpoch(); got != 1 {
		t.Fatalf("LatestEpoch() after rejected EnrollNodeFull calls = %d, want 1", got)
	}
	peers, err := st.ListPeers()
	if err != nil {
		t.Fatalf("ListPeers() error: %v", err)
	}
	if len(peers) != 1 || peers[0].NodeId != 1 {
		t.Fatalf("peers after rejected EnrollNodeFull = %+v, want only node 1", peers)
	}

	// Retrying node 2 with the SAME nodeID, WG key, mgmtIP, and clientIP3 must
	// succeed in a single epoch (proving ever_nodes, ever_keys, and allocations
	// were not polluted by the rolled-back attempts).
	skt2, err := st.EnrollNodeFull(
		2,
		testWGKey(62),
		keytable.IPv4(10, 253, 20, 2),
		nil,
		[]uint32{clientIP3},
		"us-west",
		commit2[:],
		"bob",
	)
	if err != nil {
		t.Fatalf("EnrollNodeFull(2 retry) error: %v", err)
	}
	if got := st.LatestEpoch(); got != 2 {
		t.Fatalf("LatestEpoch() after EnrollNodeFull(2) = %d, want 2", got)
	}
	kt2, err := verifier.VerifySignedKeyTable(skt2, clk.Now(), 1)
	if err != nil {
		t.Fatalf("VerifySignedKeyTable(2) error: %v", err)
	}
	if kt2.Epoch != 2 || len(kt2.Peers) != 2 || kt2.Peers[1].Username != "bob" || !bytes.Equal(kt2.Peers[1].MlkemPubkeySha256, commit2[:]) {
		t.Fatalf("kt2 mismatch: epoch=%d peers=%+v", kt2.Epoch, kt2.Peers)
	}
}
