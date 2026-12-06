package raft_test

import (
	"bytes"
	"context"
	"crypto/tls"
	"crypto/x509"
	"errors"
	"fmt"
	"net"
	"net/http"
	"sync"
	"testing"
	"time"

	"retrocomp.network/coord/auth"
	"retrocomp.network/coord/raft"
)

func TestHTTPTransportTLSThreeNodeCluster(t *testing.T) {
	t.Parallel()

	ca, err := auth.GenerateCA("raft-tls-test-ca", time.Hour)
	if err != nil {
		t.Fatalf("auth.GenerateCA() error = %v", err)
	}
	certPEM, keyPEM, err := ca.IssueServerCert([]string{"localhost"}, []net.IP{net.ParseIP("127.0.0.1")}, time.Hour)
	if err != nil {
		t.Fatalf("ca.IssueServerCert() error = %v", err)
	}
	serverCert, err := tls.X509KeyPair(certPEM, keyPEM)
	if err != nil {
		t.Fatalf("tls.X509KeyPair() error = %v", err)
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
	listeners := make(map[raft.NodeID]net.Listener, len(peerIDs))
	peerAddrs := make(map[raft.NodeID]string, len(peerIDs))

	for _, id := range peerIDs {
		rawLis, err := net.Listen("tcp", "127.0.0.1:0")
		if err != nil {
			t.Fatalf("net.Listen(node %d) error = %v", id, err)
		}
		tlsLis := tls.NewListener(rawLis, serverTLS.Clone())
		listeners[id] = tlsLis
		peerAddrs[id] = "https://" + rawLis.Addr().String()
	}

	var appliedMu sync.Mutex
	applied := make(map[raft.NodeID][]raft.LogEntry, len(peerIDs))

	nodes := make(map[raft.NodeID]*raft.Node, len(peerIDs))
	transports := make(map[raft.NodeID]*raft.HTTPTransport, len(peerIDs))
	servers := make(map[raft.NodeID]*http.Server, len(peerIDs))

	for _, id := range peerIDs {
		tr, err := raft.NewHTTPTransport(raft.HTTPTransportConfig{
			PeerAddrs: peerAddrs,
			ClientTLS: clientTLS,
			Timeout:   time.Second,
		})
		if err != nil {
			t.Fatalf("NewHTTPTransport(node %d) error = %v", id, err)
		}
		transports[id] = tr

		nodeID := id
		node, err := raft.New(raft.Config{
			ID:           nodeID,
			Peers:        peerIDs,
			Transport:    tr,
			TickInterval: 15 * time.Millisecond,
			RPCTimeout:   500 * time.Millisecond,
			Apply: func(e raft.LogEntry) error {
				appliedMu.Lock()
				applied[nodeID] = append(applied[nodeID], e)
				appliedMu.Unlock()
				return nil
			},
		})
		if err != nil {
			t.Fatalf("raft.New(node %d) error = %v", id, err)
		}
		nodes[id] = node

		srv := &http.Server{
			Handler:           tr.Handler(node),
			ReadHeaderTimeout: 2 * time.Second,
		}
		servers[id] = srv
	}

	ctx, cancel := context.WithCancel(context.Background())
	var wg sync.WaitGroup
	for _, id := range peerIDs {
		srv := servers[id]
		lis := listeners[id]
		node := nodes[id]

		wg.Add(2)
		go func() {
			defer wg.Done()
			if err := srv.Serve(lis); err != nil && !errors.Is(err, http.ErrServerClosed) {
				t.Errorf("http.Server.Serve() error = %v", err)
			}
		}()
		go func() {
			defer wg.Done()
			if err := node.Run(ctx); err != nil && !errors.Is(err, context.Canceled) {
				t.Errorf("node.Run() error = %v", err)
			}
		}()
	}

	t.Cleanup(func() {
		cancel()
		shutdownCtx, shutdownCancel := context.WithTimeout(context.Background(), 3*time.Second)
		defer shutdownCancel()
		for _, id := range peerIDs {
			_ = servers[id].Shutdown(shutdownCtx)
			transports[id].Close()
		}
		wg.Wait()
	})

	// Wait for leader election over TLS 1.3.
	var leader *raft.Node
	deadline := time.Now().Add(5 * time.Second)
	for time.Now().Before(deadline) {
		for _, id := range peerIDs {
			if nodes[id].Status().Role == raft.RoleLeader {
				leader = nodes[id]
				break
			}
		}
		if leader != nil {
			break
		}
		time.Sleep(15 * time.Millisecond)
	}
	if leader == nil {
		t.Fatal("no Raft leader elected over TLS 1.3 within 5s")
	}

	// Propose 5 commands through the leader and confirm all 3 nodes apply identical logs.
	wantEntries := make([]raft.LogEntry, 0, 5)
	var prevIdx uint64
	for i := 1; i <= 5; i++ {
		cmd := []byte(fmt.Sprintf("tls-cmd-%d", i))
		propCtx, propCancel := context.WithTimeout(ctx, 3*time.Second)
		entry, err := leader.Propose(propCtx, cmd)
		propCancel()
		if err != nil {
			t.Fatalf("leader.Propose(%q) error = %v", cmd, err)
		}
		if entry.Index <= prevIdx {
			t.Fatalf("leader.Propose(%q) index = %d, want > %d", cmd, entry.Index, prevIdx)
		}
		if !bytes.Equal(entry.Command, cmd) {
			t.Fatalf("leader.Propose(%q) command = %q, want %q", cmd, entry.Command, cmd)
		}
		prevIdx = entry.Index
		wantEntries = append(wantEntries, entry)
	}

	lastIdx := wantEntries[len(wantEntries)-1].Index
	waitDeadline := time.Now().Add(5 * time.Second)
	for time.Now().Before(waitDeadline) {
		allApplied := true
		for _, id := range peerIDs {
			if nodes[id].Status().LastApplied < lastIdx {
				allApplied = false
				break
			}
		}
		if allApplied {
			break
		}
		time.Sleep(15 * time.Millisecond)
	}

	appliedMu.Lock()
	defer appliedMu.Unlock()
	for _, id := range peerIDs {
		got := applied[id]
		if len(got) != len(wantEntries) {
			t.Fatalf("node %d applied %d entries, want %d", id, len(got), len(wantEntries))
		}
		for i, want := range wantEntries {
			if got[i].Index != want.Index || got[i].Term != want.Term || !bytes.Equal(got[i].Command, want.Command) {
				t.Errorf("node %d applied[%d] = {Index:%d Term:%d Command:%q}, want {Index:%d Term:%d Command:%q}",
					id, i, got[i].Index, got[i].Term, got[i].Command, want.Index, want.Term, want.Command)
			}
		}
	}
}
