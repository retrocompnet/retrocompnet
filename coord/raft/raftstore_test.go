package raft_test

import (
	"bytes"
	"context"
	"crypto/sha256"
	"crypto/tls"
	"crypto/x509"
	"errors"
	"net"
	"net/http"
	"path/filepath"
	"sync"
	"testing"
	"time"

	"google.golang.org/protobuf/proto"

	"retrocomp.network/coord/auth"
	"retrocomp.network/coord/raft"
	"retrocomp.network/coord/store"
	rcnpb "retrocomp.network/librcn-api"
	"retrocomp.network/pkg/crdt"
	"retrocomp.network/pkg/keytable"
)

type raftCoordReplica struct {
	id         raft.NodeID
	addr       string
	walPath    string
	dbPath     string
	wal        *raft.SQLiteWAL
	sqlStore   *store.SQLiteStore
	raftStore  *raft.RaftStore
	transport  *raft.HTTPTransport
	httpServer *http.Server
	cancel     context.CancelFunc
	wg         sync.WaitGroup
	running    bool
}

func startRaftCoordReplica(
	t *testing.T,
	id raft.NodeID,
	peerIDs []raft.NodeID,
	peerAddrs map[raft.NodeID]string,
	addr string,
	walPath, dbPath string,
	signer *keytable.SignerV1,
	serverTLS, clientTLS *tls.Config,
) *raftCoordReplica {
	t.Helper()

	wal, err := raft.NewSQLiteWAL(walPath)
	if err != nil {
		t.Fatalf("NewSQLiteWAL(node %d) error = %v", id, err)
	}
	applyClock := raft.NewApplyClock(time.Now)
	sqlStore, err := store.NewSQLiteStore(dbPath, signer, time.Hour, applyClock.Now)
	if err != nil {
		_ = wal.Close()
		t.Fatalf("NewSQLiteStore(node %d) error = %v", id, err)
	}
	tr, err := raft.NewHTTPTransport(raft.HTTPTransportConfig{
		PeerAddrs: peerAddrs,
		ClientTLS: clientTLS,
		Timeout:   time.Second,
	})
	if err != nil {
		_ = sqlStore.Close()
		_ = wal.Close()
		t.Fatalf("NewHTTPTransport(node %d) error = %v", id, err)
	}
	rs, err := raft.NewRaftStore(raft.RaftStoreConfig{
		NodeConfig: raft.Config{
			ID:           id,
			Peers:        peerIDs,
			Transport:    tr,
			Storage:      wal,
			TickInterval: 50 * time.Millisecond,
			RPCTimeout:   time.Second,
		},
		Backing:        sqlStore,
		ApplyClock:     applyClock,
		ProposeTimeout: 5 * time.Second,
	})
	if err != nil {
		tr.Close()
		_ = sqlStore.Close()
		_ = wal.Close()
		t.Fatalf("NewRaftStore(node %d) error = %v", id, err)
	}

	rawLis, err := net.Listen("tcp", addr)
	if err != nil {
		tr.Close()
		_ = rs.Close()
		_ = wal.Close()
		t.Fatalf("net.Listen(node %d, %q) error = %v", id, addr, err)
	}
	tlsLis := tls.NewListener(rawLis, serverTLS.Clone())

	srv := &http.Server{
		Handler:           tr.Handler(rs.Node()),
		ReadHeaderTimeout: 2 * time.Second,
	}

	ctx, cancel := context.WithCancel(context.Background())
	rep := &raftCoordReplica{
		id:         id,
		addr:       rawLis.Addr().String(),
		walPath:    walPath,
		dbPath:     dbPath,
		wal:        wal,
		sqlStore:   sqlStore,
		raftStore:  rs,
		transport:  tr,
		httpServer: srv,
		cancel:     cancel,
		running:    true,
	}

	rep.wg.Add(2)
	go func() {
		defer rep.wg.Done()
		if err := srv.Serve(tlsLis); err != nil && !errors.Is(err, http.ErrServerClosed) {
			t.Errorf("replica %d http.Server.Serve() error = %v", id, err)
		}
	}()
	go func() {
		defer rep.wg.Done()
		if err := rs.Run(ctx); err != nil && !errors.Is(err, context.Canceled) {
			t.Errorf("replica %d RaftStore.Run() error = %v", id, err)
		}
	}()

	return rep
}

func (r *raftCoordReplica) stop(t *testing.T) {
	t.Helper()
	if !r.running {
		return
	}
	r.running = false
	r.cancel()
	if err := r.httpServer.Close(); err != nil && !errors.Is(err, http.ErrServerClosed) {
		t.Errorf("replica %d httpServer.Close() error = %v", r.id, err)
	}
	r.transport.Close()
	r.wg.Wait()
	if err := r.raftStore.Close(); err != nil {
		t.Errorf("replica %d raftStore.Close() error = %v", r.id, err)
	}
	if err := r.wal.Close(); err != nil {
		t.Errorf("replica %d wal.Close() error = %v", r.id, err)
	}
}

func findLeaderReplica(t *testing.T, replicas map[raft.NodeID]*raftCoordReplica, exclude raft.NodeID, timeout time.Duration) *raftCoordReplica {
	t.Helper()
	deadline := time.Now().Add(timeout)
	for time.Now().Before(deadline) {
		for id, rep := range replicas {
			if id == exclude || !rep.running {
				continue
			}
			if rep.raftStore.Node().Status().Role == raft.RoleLeader {
				return rep
			}
		}
		time.Sleep(15 * time.Millisecond)
	}
	t.Fatalf("no RaftStore leader elected within %v", timeout)
	return nil
}

func doLeaderMutation(
	t *testing.T,
	replicas map[raft.NodeID]*raftCoordReplica,
	leader **raftCoordReplica,
	exclude raft.NodeID,
	op string,
	fn func(*raft.RaftStore) error,
) {
	t.Helper()
	deadline := time.Now().Add(15 * time.Second)
	for time.Now().Before(deadline) {
		if *leader == nil || !(*leader).running || (*leader).raftStore.Node().Status().Role != raft.RoleLeader {
			*leader = findLeaderReplica(t, replicas, exclude, time.Until(deadline))
		}
		err := fn((*leader).raftStore)
		if err == nil {
			return
		}
		if errors.Is(err, raft.ErrNotLeader) {
			*leader = nil
			time.Sleep(25 * time.Millisecond)
			continue
		}
		t.Fatalf("%s error = %v", op, err)
	}
	t.Fatalf("%s timed out retrying on ErrNotLeader", op)
}

func waitReplicasApplied(t *testing.T, replicas map[raft.NodeID]*raftCoordReplica, wantIndex uint64, timeout time.Duration) {
	t.Helper()
	deadline := time.Now().Add(timeout)
	for time.Now().Before(deadline) {
		allReady := true
		for _, rep := range replicas {
			if !rep.running {
				continue
			}
			if rep.raftStore.Node().Status().LastApplied < wantIndex {
				allReady = false
				break
			}
		}
		if allReady {
			return
		}
		time.Sleep(15 * time.Millisecond)
	}
	for id, rep := range replicas {
		if rep.running {
			t.Logf("replica %d status = %+v", id, rep.raftStore.Node().Status())
		}
	}
	t.Fatalf("replicas did not reach LastApplied >= %d within %v", wantIndex, timeout)
}

func assertReplicasConverged(t *testing.T, replicas map[raft.NodeID]*raftCoordReplica, verifier *keytable.Verifier) {
	t.Helper()

	var refID raft.NodeID
	var refKT *rcnpb.KeyTable
	var refPeers []*rcnpb.PeerRecord
	var refRevoked []store.RevocationRecord
	var refCerts []*crdt.RevocationCertificate

	for _, id := range []raft.NodeID{1, 2, 3} {
		rep := replicas[id]
		if !rep.running {
			continue
		}
		latest := rep.raftStore.Latest()
		kt, err := verifier.VerifySignedKeyTable(latest, time.Now(), 0)
		if err != nil {
			t.Fatalf("replica %d Latest() failed signature verification: %v", id, err)
		}
		peers, err := rep.raftStore.ListPeers()
		if err != nil {
			t.Fatalf("replica %d ListPeers() error = %v", id, err)
		}
		revoked, err := rep.raftStore.ListRevoked()
		if err != nil {
			t.Fatalf("replica %d ListRevoked() error = %v", id, err)
		}
		certs := rep.raftStore.RevocationCerts()
		for _, cert := range certs {
			if err := crdt.VerifyRevocationCert(verifier, cert); err != nil {
				t.Fatalf("replica %d RevocationCert verify failed: %v", id, err)
			}
		}

		if refKT == nil {
			refID = id
			refKT = kt
			refPeers = peers
			refRevoked = revoked
			refCerts = certs
			continue
		}

		if kt.Epoch != refKT.Epoch {
			t.Errorf("replica %d epoch = %d, want %d (replica %d)", id, kt.Epoch, refKT.Epoch, refID)
		}
		if kt.IssuedAtUnix != refKT.IssuedAtUnix || kt.ExpiresAtUnix != refKT.ExpiresAtUnix {
			t.Errorf("replica %d lease = [%d, %d], want [%d, %d] (replica %d)",
				id, kt.IssuedAtUnix, kt.ExpiresAtUnix,
				refKT.IssuedAtUnix, refKT.ExpiresAtUnix, refID)
		}
		if len(peers) != len(refPeers) {
			t.Fatalf("replica %d len(ListPeers) = %d, want %d (replica %d)", id, len(peers), len(refPeers), refID)
		}
		for i := range peers {
			if !proto.Equal(peers[i], refPeers[i]) {
				t.Errorf("replica %d peers[%d] = %+v, want %+v", id, i, peers[i], refPeers[i])
			}
		}
		if len(revoked) != len(refRevoked) {
			t.Fatalf("replica %d len(ListRevoked) = %d, want %d", id, len(revoked), len(refRevoked))
		}
		for i := range revoked {
			if revoked[i].WGPublicKey != refRevoked[i].WGPublicKey ||
				revoked[i].Epoch != refRevoked[i].Epoch ||
				!revoked[i].RevokedAt.Equal(refRevoked[i].RevokedAt) {
				t.Errorf("replica %d revoked[%d] = %+v, want %+v", id, i, revoked[i], refRevoked[i])
			}
		}
		if len(certs) != len(refCerts) {
			t.Fatalf("replica %d len(RevocationCerts) = %d, want %d", id, len(certs), len(refCerts))
		}
		for i := range certs {
			if certs[i].WGPublicKey != refCerts[i].WGPublicKey ||
				certs[i].RevokedEpoch != refCerts[i].RevokedEpoch ||
				certs[i].RevokedAtUnix != refCerts[i].RevokedAtUnix {
				t.Errorf("replica %d cert[%d] = %+v, want %+v", id, i, certs[i], refCerts[i])
			}
		}
	}
}

func TestRaftStoreThreeNodeSQLiteHAAndFailover(t *testing.T) {
	t.Parallel()

	signer, err := keytable.GenerateSignerV1("ha-cluster-v1")
	if err != nil {
		t.Fatalf("GenerateSignerV1() error = %v", err)
	}
	verifier, err := keytable.NewVerifier(rcnpb.CryptoSuiteVersion_CRYPTO_SUITE_VERSION_V1, signer.PublicKeyV1())
	if err != nil {
		t.Fatalf("NewVerifier() error = %v", err)
	}

	ca, err := auth.GenerateCA("raftstore-ha-ca", time.Hour)
	if err != nil {
		t.Fatalf("GenerateCA() error = %v", err)
	}
	certPEM, keyPEM, err := ca.IssueServerCert([]string{"localhost"}, []net.IP{net.ParseIP("127.0.0.1")}, time.Hour)
	if err != nil {
		t.Fatalf("IssueServerCert() error = %v", err)
	}
	serverCert, err := tls.X509KeyPair(certPEM, keyPEM)
	if err != nil {
		t.Fatalf("X509KeyPair() error = %v", err)
	}
	caPool := x509.NewCertPool()
	if !caPool.AppendCertsFromPEM(ca.CertPEM) {
		t.Fatal("caPool.AppendCertsFromPEM() returned false")
	}
	serverTLS := &tls.Config{
		MinVersion:   tls.VersionTLS13,
		Certificates: []tls.Certificate{serverCert},
	}
	clientTLS := &tls.Config{
		MinVersion: tls.VersionTLS13,
		RootCAs:    caPool,
	}

	peerIDs := []raft.NodeID{1, 2, 3}
	addrs := make(map[raft.NodeID]string, len(peerIDs))
	peerAddrs := make(map[raft.NodeID]string, len(peerIDs))
	// Reserve 3 loopback ports cleanly before constructing transports.
	tempListeners := make([]net.Listener, 0, len(peerIDs))
	for _, id := range peerIDs {
		l, err := net.Listen("tcp", "127.0.0.1:0")
		if err != nil {
			t.Fatalf("reserve port for node %d: %v", id, err)
		}
		addrs[id] = l.Addr().String()
		peerAddrs[id] = "https://" + l.Addr().String()
		tempListeners = append(tempListeners, l)
	}
	for _, l := range tempListeners {
		_ = l.Close()
	}

	replicas := make(map[raft.NodeID]*raftCoordReplica, len(peerIDs))
	for _, id := range peerIDs {
		dir := t.TempDir()
		replicas[id] = startRaftCoordReplica(
			t, id, peerIDs, peerAddrs, addrs[id],
			filepath.Join(dir, "raft-wal.db"),
			filepath.Join(dir, "coord.db"),
			signer, serverTLS, clientTLS,
		)
	}
	t.Cleanup(func() {
		for _, rep := range replicas {
			rep.stop(t)
		}
	})

	leader := findLeaderReplica(t, replicas, 0, 15*time.Second)

	// Confirm proposing on a follower fails with *NotLeaderError wrapping ErrNotLeader.
	for id, rep := range replicas {
		if id == leader.id {
			continue
		}
		_, err := rep.raftStore.RefreshLease()
		var notLeader *raft.NotLeaderError
		if !errors.Is(err, raft.ErrNotLeader) || !errors.As(err, &notLeader) {
			t.Fatalf("follower %d RefreshLease() error = %v, want *NotLeaderError wrapping ErrNotLeader", id, err)
		}
		break
	}

	// Execute a full suite of mutations through the leader's RaftStore.
	var keyA, keyB [32]byte
	keyA[0], keyA[31] = 0x11, 0x21
	keyB[0], keyB[31] = 0x22, 0x32

	doLeaderMutation(t, replicas, &leader, 0, "EnrollNode(101)", func(rs *raft.RaftStore) error {
		_, err := rs.EnrollNode(101, keyA, keytable.IPv4(10, 253, 1, 1), []*rcnpb.UnderlayEndpoint{{Host: "198.51.100.1", Port: 51820}}, "us-east")
		return err
	})
	doLeaderMutation(t, replicas, &leader, 0, "EnrollNode(102)", func(rs *raft.RaftStore) error {
		_, err := rs.EnrollNode(102, keyB, keytable.IPv4(10, 253, 1, 2), []*rcnpb.UnderlayEndpoint{{Host: "198.51.100.2", Port: 51820}}, "us-west")
		return err
	})
	doLeaderMutation(t, replicas, &leader, 0, "SetUsername(101)", func(rs *raft.RaftStore) error {
		_, err := rs.SetUsername(101, "alice")
		return err
	})
	var allocInfo store.AllocationInfo
	doLeaderMutation(t, replicas, &leader, 0, "AllocateNextClientIP(101)", func(rs *raft.RaftStore) error {
		var err error
		allocInfo, _, err = rs.AllocateNextClientIP(101, 4)
		return err
	})
	if allocInfo.Address != keytable.IPv4(10, 128, 0, 1) {
		t.Fatalf("AllocateNextClientIP(101) IP = %s, want 10.128.0.1", keytable.FormatIPv4(allocInfo.Address))
	}
	commitHash := sha256.Sum256([]byte("mlkem-key-alice"))
	doLeaderMutation(t, replicas, &leader, 0, "SetMLKEMCommitment(101)", func(rs *raft.RaftStore) error {
		_, err := rs.SetMLKEMCommitment(101, commitHash)
		return err
	})
	doLeaderMutation(t, replicas, &leader, 0, "RevokeNode(102)", func(rs *raft.RaftStore) error {
		_, err := rs.RevokeNode(102)
		return err
	})

	commitBeforeFailover := leader.raftStore.Node().Status().CommitIndex
	waitReplicasApplied(t, replicas, commitBeforeFailover, 15*time.Second)
	assertReplicasConverged(t, replicas, verifier)

	// Verify revocation certificate is present on all 3 replicas.
	for id, rep := range replicas {
		certs := rep.raftStore.RevocationCerts()
		if len(certs) != 1 || certs[0].WGPublicKey != keyB {
			t.Fatalf("replica %d RevocationCerts() = %+v, want 1 cert for keyB", id, certs)
		}
		kt, err := verifier.VerifySignedKeyTable(rep.raftStore.Latest(), time.Now(), 0)
		if err != nil {
			t.Fatalf("replica %d VerifySignedKeyTable() error = %v", id, err)
		}
		if kt.Epoch != 6 {
			t.Fatalf("replica %d epoch = %d, want 6", id, kt.Epoch)
		}
	}

	// Shut down the elected leader and verify automatic failover on remaining 2 replicas.
	crashedID := leader.id
	crashedAddr := leader.addr
	crashedWALPath := leader.walPath
	crashedDBPath := leader.dbPath
	leader.stop(t)

	newLeader := findLeaderReplica(t, replicas, crashedID, 15*time.Second)
	if newLeader.id == crashedID {
		t.Fatalf("new leader ID %d equals crashed leader ID", newLeader.id)
	}

	// Commit additional mutations while the old leader is down.
	var keyC [32]byte
	keyC[0], keyC[31] = 0x33, 0x43
	doLeaderMutation(t, replicas, &newLeader, crashedID, "EnrollNode(103) after failover", func(rs *raft.RaftStore) error {
		_, err := rs.EnrollNode(103, keyC, keytable.IPv4(10, 253, 1, 3), []*rcnpb.UnderlayEndpoint{{Host: "198.51.100.3", Port: 51820}}, "eu-central")
		return err
	})
	doLeaderMutation(t, replicas, &newLeader, crashedID, "SetUsername(103) after failover", func(rs *raft.RaftStore) error {
		_, err := rs.SetUsername(103, "charlie")
		return err
	})
	var allocC store.AllocationInfo
	doLeaderMutation(t, replicas, &newLeader, crashedID, "AllocateNextClientIP(103) after failover", func(rs *raft.RaftStore) error {
		var err error
		allocC, _, err = rs.AllocateNextClientIP(103, 4)
		return err
	})
	if allocC.Address != keytable.IPv4(10, 128, 0, 2) {
		t.Fatalf("AllocateNextClientIP(103) IP = %s, want 10.128.0.2", keytable.FormatIPv4(allocC.Address))
	}

	// Restart the crashed replica from its persisted SQLiteWAL + SQLiteStore.
	replicas[crashedID] = startRaftCoordReplica(
		t, crashedID, peerIDs, peerAddrs, crashedAddr,
		crashedWALPath, crashedDBPath,
		signer, serverTLS, clientTLS,
	)

	finalCommit := newLeader.raftStore.Node().Status().CommitIndex
	waitReplicasApplied(t, replicas, finalCommit, 15*time.Second)
	assertReplicasConverged(t, replicas, verifier)

	// Confirm recovered replica has all post-failover mutations and exact epoch 9.
	recovered := replicas[crashedID]
	recoveredKT, err := verifier.VerifySignedKeyTable(recovered.raftStore.Latest(), time.Now(), 0)
	if err != nil {
		t.Fatalf("recovered replica %d VerifySignedKeyTable() error = %v", crashedID, err)
	}
	if recoveredKT.Epoch != 9 {
		t.Fatalf("recovered replica %d epoch = %d, want 9", crashedID, recoveredKT.Epoch)
	}
	peers, err := recovered.raftStore.ListPeers()
	if err != nil {
		t.Fatalf("recovered.ListPeers() error = %v", err)
	}
	if len(peers) != 2 {
		t.Fatalf("recovered len(ListPeers) = %d, want 2 (nodes 101 and 103)", len(peers))
	}
	if peers[0].NodeId != 101 || peers[0].Username != "alice" || !bytes.Equal(peers[0].MlkemPubkeySha256, commitHash[:]) {
		t.Errorf("recovered peers[0] = %+v, want node 101 alice with commitment", peers[0])
	}
	if peers[1].NodeId != 103 || peers[1].Username != "charlie" {
		t.Errorf("recovered peers[1] = %+v, want node 103 charlie", peers[1])
	}
	allocs103, err := recovered.raftStore.ListAllocations(103)
	if err != nil || len(allocs103) != 1 || allocs103[0].Address != keytable.IPv4(10, 128, 0, 2) {
		t.Errorf("recovered ListAllocations(103) = (%+v, %v), want [10.128.0.2]", allocs103, err)
	}

	// Verify emergency BumpEpoch replicates across all 3 nodes cleanly.
	doLeaderMutation(t, replicas, &newLeader, 0, "BumpEpoch(9)", func(rs *raft.RaftStore) error {
		_, err := rs.BumpEpoch(9)
		if errors.Is(err, raft.ErrNotLeader) {
			return err
		}
		if !errors.Is(err, store.ErrInvalidInput) {
			t.Errorf("BumpEpoch(9) at epoch 9 error = %v, want %v", err, store.ErrInvalidInput)
		}
		return nil
	})
	doLeaderMutation(t, replicas, &newLeader, 0, "BumpEpoch(250)", func(rs *raft.RaftStore) error {
		_, err := rs.BumpEpoch(250)
		return err
	})
	bumpCommit := newLeader.raftStore.Node().Status().CommitIndex
	waitReplicasApplied(t, replicas, bumpCommit, 15*time.Second)
	assertReplicasConverged(t, replicas, verifier)
	for id, rep := range replicas {
		kt, vErr := verifier.VerifySignedKeyTable(rep.raftStore.Latest(), time.Now(), 9)
		if vErr != nil {
			t.Fatalf("replica %d VerifySignedKeyTable(250) error = %v", id, vErr)
		}
		if kt.Epoch != 250 {
			t.Errorf("replica %d epoch after BumpEpoch(250) = %d, want 250", id, kt.Epoch)
		}
	}
}

type injectedErrorStore struct {
	*store.MemoryStore
	mu        sync.Mutex
	enrollErr error
}

func (s *injectedErrorStore) setEnrollErr(err error) {
	s.mu.Lock()
	s.enrollErr = err
	s.mu.Unlock()
}

func (s *injectedErrorStore) EnrollNode(nodeID uint64, wgPubKey [32]byte, mgmtIP uint32, underlays []*rcnpb.UnderlayEndpoint, relayRegion string) (*rcnpb.SignedKeyTable, error) {
	s.mu.Lock()
	err := s.enrollErr
	s.mu.Unlock()
	if err != nil {
		return nil, err
	}
	return s.MemoryStore.EnrollNode(nodeID, wgPubKey, mgmtIP, underlays, relayRegion)
}

func TestRaftStoreDomainErrorsDoNotHaltRaft(t *testing.T) {
	t.Parallel()

	signer, err := keytable.GenerateSignerV1("raft-domain-err-v1")
	if err != nil {
		t.Fatalf("GenerateSignerV1() error = %v", err)
	}
	applyClock := raft.NewApplyClock(time.Now)
	memStore, err := store.NewMemoryStore(signer, time.Hour, applyClock.Now)
	if err != nil {
		t.Fatalf("NewMemoryStore() error = %v", err)
	}
	backing := &injectedErrorStore{MemoryStore: memStore}

	wal, err := raft.NewSQLiteWAL(filepath.Join(t.TempDir(), "raft-wal.db"))
	if err != nil {
		t.Fatalf("NewSQLiteWAL() error = %v", err)
	}
	t.Cleanup(func() {
		if closeErr := wal.Close(); closeErr != nil {
			t.Errorf("wal.Close() error = %v", closeErr)
		}
	})

	net := raft.NewNetwork()
	rs, err := raft.NewRaftStore(raft.RaftStoreConfig{
		NodeConfig: raft.Config{
			ID:           1,
			Peers:        []raft.NodeID{1},
			Transport:    net,
			Storage:      wal,
			TickInterval: 10 * time.Millisecond,
			RPCTimeout:   500 * time.Millisecond,
		},
		Backing:        backing,
		ApplyClock:     applyClock,
		ProposeTimeout: 5 * time.Second,
	})
	if err != nil {
		t.Fatalf("NewRaftStore() error = %v", err)
	}
	net.Register(rs.Node())
	t.Cleanup(func() {
		if closeErr := rs.Close(); closeErr != nil {
			t.Errorf("rs.Close() error = %v", closeErr)
		}
	})

	ctx, cancel := context.WithCancel(t.Context())
	runErrCh := make(chan error, 1)
	go func() {
		runErrCh <- rs.Run(ctx)
	}()
	t.Cleanup(func() {
		cancel()
		if runErr := <-runErrCh; runErr != nil && !errors.Is(runErr, context.Canceled) {
			t.Errorf("RaftStore.Run() error = %v", runErr)
		}
	})

	// Wait for single-node Raft leader election.
	deadline := time.Now().Add(5 * time.Second)
	for time.Now().Before(deadline) {
		if rs.Node().Status().Role == raft.RoleLeader {
			break
		}
		time.Sleep(10 * time.Millisecond)
	}
	if rs.Node().Status().Role != raft.RoleLeader {
		t.Fatalf("single-node RaftStore did not elect leader; status = %+v", rs.Node().Status())
	}

	var keyA [32]byte
	keyA[0], keyA[31] = 0x11, 0x21

	// Bare domain errors from pkg/keytable must be returned to the caller and
	// advance LastApplied without halting RaftStore.Run.
	for _, tc := range []struct {
		name string
		err  error
	}{
		{name: "bare_invalid_relay_region", err: keytable.ErrInvalidRelayRegion},
		{name: "bare_unsorted_peers", err: keytable.ErrUnsortedPeers},
	} {
		beforeApplied := rs.Node().Status().LastApplied
		backing.setEnrollErr(tc.err)
		_, err := rs.EnrollNode(101, keyA, keytable.IPv4(10, 253, 1, 1), nil, "us-east")
		if !errors.Is(err, tc.err) {
			t.Fatalf("%s: EnrollNode() error = %v, want %v", tc.name, err, tc.err)
		}
		select {
		case runErr := <-runErrCh:
			t.Fatalf("%s: RaftStore.Run() halted unexpectedly with error: %v", tc.name, runErr)
		default:
		}
		if after := rs.Node().Status().LastApplied; after <= beforeApplied {
			t.Fatalf("%s: LastApplied did not advance (%d -> %d)", tc.name, beforeApplied, after)
		}
	}

	// Real store-rejected invalid relay region must also be treated as a domain error.
	backing.setEnrollErr(nil)
	if _, err := rs.EnrollNode(101, keyA, keytable.IPv4(10, 253, 1, 1), nil, "INVALID_REGION!"); !errors.Is(err, keytable.ErrInvalidRelayRegion) {
		t.Fatalf("real invalid relay region: EnrollNode() error = %v, want %v", err, keytable.ErrInvalidRelayRegion)
	}
	select {
	case runErr := <-runErrCh:
		t.Fatalf("real invalid relay region: RaftStore.Run() halted unexpectedly with error: %v", runErr)
	default:
	}

	// Subsequent valid mutation must commit cleanly on the still-healthy Raft node.
	if _, err := rs.EnrollNode(101, keyA, keytable.IPv4(10, 253, 1, 1), nil, "us-east"); err != nil {
		t.Fatalf("valid EnrollNode(101) after domain errors failed: %v", err)
	}
}

func TestNode_ProposeObservesUpdatedLastAppliedImmediately(t *testing.T) {
	t.Parallel()

	wal, err := raft.NewSQLiteWAL(filepath.Join(t.TempDir(), "wal.db"))
	if err != nil {
		t.Fatalf("NewSQLiteWAL() error = %v", err)
	}
	t.Cleanup(func() { _ = wal.Close() })

	net := raft.NewNetwork()
	node, err := raft.New(raft.Config{
		ID:           1,
		Peers:        []raft.NodeID{1},
		Transport:    net,
		Storage:      wal,
		TickInterval: 10 * time.Millisecond,
		RPCTimeout:   500 * time.Millisecond,
		Apply: func(raft.LogEntry) error {
			return nil
		},
	})
	if err != nil {
		t.Fatalf("raft.New() error = %v", err)
	}
	net.Register(node)

	ctx, cancel := context.WithCancel(context.Background())
	runErrCh := make(chan error, 1)
	go func() {
		runErrCh <- node.Run(ctx)
	}()
	t.Cleanup(func() {
		cancel()
		if runErr := <-runErrCh; runErr != nil && !errors.Is(runErr, context.Canceled) {
			t.Errorf("Node.Run() error = %v", runErr)
		}
	})

	deadline := time.Now().Add(5 * time.Second)
	for time.Now().Before(deadline) {
		if node.Status().Role == raft.RoleLeader {
			break
		}
		time.Sleep(10 * time.Millisecond)
	}
	if node.Status().Role != raft.RoleLeader {
		t.Fatalf("single-node raft did not elect leader; status = %+v", node.Status())
	}

	for i := range 25 {
		propCtx, propCancel := context.WithTimeout(ctx, 5*time.Second)
		entry, err := node.Propose(propCtx, []byte{byte(i + 1)})
		propCancel()
		if err != nil {
			t.Fatalf("Propose(%d) error = %v", i, err)
		}
		if got := node.Status().LastApplied; got < entry.Index {
			t.Fatalf("iter %d: Status().LastApplied = %d immediately after Propose, want >= %d", i, got, entry.Index)
		}
	}
}
