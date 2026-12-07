package main

import (
	"context"
	"errors"
	"io"
	"log/slog"
	"net"
	"os"
	"path/filepath"
	"slices"
	"sync"
	"syscall"
	"testing"
	"time"

	"retrocomp.network/coord/auth"
	"retrocomp.network/coord/dnsync"
	"retrocomp.network/coord/raft"
	"retrocomp.network/coord/reaper"
	"retrocomp.network/coord/server"
	"retrocomp.network/coord/store"
	rcnpb "retrocomp.network/librcn-api"
	rcndns "retrocomp.network/pkg/dns"
	"retrocomp.network/pkg/keytable"
)

func TestValidateConfig(t *testing.T) {
	t.Parallel()

	base := config{
		listenAddr:     "127.0.0.1:0",
		stunListenAddr: "127.0.0.1:0",
		leaseTTL:       time.Hour,
		keyID:          "coord-v1",
		maxIPsPerNode:  server.DefaultMaxAllocationsPerNode,
		authMode:       authModeWGIP,
	}

	tests := []struct {
		name    string
		mutate  func(*config)
		wantErr bool
	}{
		{
			name:   "valid_default_wg_ip",
			mutate: func(*config) {},
		},
		{
			name: "valid_mtls_with_tls_files",
			mutate: func(c *config) {
				c.authMode = authModeMTLS
				c.tlsCert = "server.crt"
				c.tlsKey = "server.key"
				c.tlsClientCA = "ca.pem"
			},
		},
		{
			name: "valid_wg_ip_or_mtls_without_tls",
			mutate: func(c *config) {
				c.authMode = authModeWGIPOrMTLS
			},
		},
		{
			name: "mtls_missing_client_ca",
			mutate: func(c *config) {
				c.authMode = authModeMTLS
				c.tlsCert = "server.crt"
				c.tlsKey = "server.key"
			},
			wantErr: true,
		},
		{
			name: "tls_cert_without_key",
			mutate: func(c *config) {
				c.tlsCert = "server.crt"
			},
			wantErr: true,
		},
		{
			name: "tls_client_ca_without_cert",
			mutate: func(c *config) {
				c.tlsClientCA = "ca.pem"
			},
			wantErr: true,
		},
		{
			name: "invalid_auth_mode",
			mutate: func(c *config) {
				c.authMode = "none"
			},
			wantErr: true,
		},
		{
			name: "non_positive_lease_ttl",
			mutate: func(c *config) {
				c.leaseTTL = 0
			},
			wantErr: true,
		},
		{
			name: "non_positive_max_ips",
			mutate: func(c *config) {
				c.maxIPsPerNode = 0
			},
			wantErr: true,
		},
		{
			name: "endpoint_dns_port_out_of_range",
			mutate: func(c *config) {
				c.endpointDNSPort = 70000
			},
			wantErr: true,
		},
		{
			name: "valid_reaper_enabled",
			mutate: func(c *config) {
				c.enableReaper = true
				c.reaperInterval = reaper.DefaultInterval
				c.neglectTTL = reaper.DefaultNeglectTTL
				c.endpointMetricsPort = reaper.DefaultEndpointMetricsPort
			},
		},
		{
			name: "reaper_non_positive_interval",
			mutate: func(c *config) {
				c.enableReaper = true
				c.reaperInterval = 0
				c.neglectTTL = reaper.DefaultNeglectTTL
				c.endpointMetricsPort = reaper.DefaultEndpointMetricsPort
			},
			wantErr: true,
		},
		{
			name: "reaper_non_positive_neglect_ttl",
			mutate: func(c *config) {
				c.enableReaper = true
				c.reaperInterval = reaper.DefaultInterval
				c.neglectTTL = 0
				c.endpointMetricsPort = reaper.DefaultEndpointMetricsPort
			},
			wantErr: true,
		},
		{
			name: "reaper_invalid_metrics_port",
			mutate: func(c *config) {
				c.enableReaper = true
				c.reaperInterval = reaper.DefaultInterval
				c.neglectTTL = reaper.DefaultNeglectTTL
				c.endpointMetricsPort = 70000
			},
			wantErr: true,
		},
		{
			name: "valid_compact_and_concurrency_flags",
			mutate: func(c *config) {
				c.compactBroadcast = true
				c.maxConcurrentFullSyncs = 32
				c.reaperConcurrency = 8
			},
		},
		{
			name: "negative_max_concurrent_full_syncs",
			mutate: func(c *config) {
				c.maxConcurrentFullSyncs = -1
			},
			wantErr: true,
		},
		{
			name: "negative_reaper_concurrency",
			mutate: func(c *config) {
				c.reaperConcurrency = -1
			},
			wantErr: true,
		},
		{
			name: "valid_raft_cluster_flags",
			mutate: func(c *config) {
				c.raftID = 2
				c.raftListen = ":9444"
				c.raftPeers = "1=https://c1:9444,2=https://c2:9444,3=https://c3:9444"
				c.raftWALPath = "/tmp/raft-wal.db"
			},
		},
		{
			name: "raft_listen_without_raft_id",
			mutate: func(c *config) {
				c.raftListen = ":9444"
			},
			wantErr: true,
		},
		{
			name: "raft_id_missing_listen",
			mutate: func(c *config) {
				c.raftID = 1
				c.raftPeers = "1=https://c1:9444"
			},
			wantErr: true,
		},
		{
			name: "raft_id_missing_peers",
			mutate: func(c *config) {
				c.raftID = 1
				c.raftListen = ":9444"
			},
			wantErr: true,
		},
		{
			name: "raft_peers_missing_self_id",
			mutate: func(c *config) {
				c.raftID = 3
				c.raftListen = ":9444"
				c.raftPeers = "1=https://c1:9444,2=https://c2:9444"
			},
			wantErr: true,
		},
		{
			name: "raft_peers_malformed_url",
			mutate: func(c *config) {
				c.raftID = 1
				c.raftListen = ":9444"
				c.raftPeers = "1=ftp://c1:9444"
			},
			wantErr: true,
		},
	}

	for _, tt := range tests {
		t.Run(tt.name, func(t *testing.T) {
			t.Parallel()
			cfg := base
			tt.mutate(&cfg)
			err := validateConfig(cfg)
			if (err != nil) != tt.wantErr {
				t.Fatalf("validateConfig(%s) error = %v, wantErr %v", tt.name, err, tt.wantErr)
			}
		})
	}
}

func TestBuildAuthenticator(t *testing.T) {
	t.Parallel()

	signer, err := keytable.GenerateSignerV1("coord-cmd-test")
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

	for _, mode := range []string{authModeWGIP, authModeMTLS, authModeWGIPOrMTLS} {
		if _, err := buildAuthenticator(st, mode); err != nil {
			t.Errorf("buildAuthenticator(%q) error: %v", mode, err)
		}
	}
	if _, err := buildAuthenticator(st, "bogus"); err == nil {
		t.Error("buildAuthenticator(\"bogus\") = nil error, want error")
	}
}

func TestRunWithMTLSAndEmbeddedSTUNShutdown(t *testing.T) {
	t.Parallel()

	dir := t.TempDir()
	ca, err := auth.GenerateCA("coord-main-test-ca", time.Hour)
	if err != nil {
		t.Fatalf("GenerateCA() error: %v", err)
	}
	certPEM, keyPEM, err := ca.IssueServerCert([]string{"localhost"}, []net.IP{net.IPv4(127, 0, 0, 1)}, time.Hour)
	if err != nil {
		t.Fatalf("IssueServerCert() error: %v", err)
	}
	caFile := filepath.Join(dir, "ca.pem")
	certFile := filepath.Join(dir, "server.crt")
	keyFile := filepath.Join(dir, "server.key")
	for p, b := range map[string][]byte{caFile: ca.CertPEM, certFile: certPEM, keyFile: keyPEM} {
		if err := os.WriteFile(p, b, 0o600); err != nil {
			t.Fatalf("os.WriteFile(%q) error: %v", p, err)
		}
	}

	ctx, cancel := context.WithCancel(t.Context())
	logger := slog.New(slog.NewTextHandler(io.Discard, nil))
	cfg := config{
		listenAddr:     "127.0.0.1:0",
		stunListenAddr: "127.0.0.1:0",
		leaseTTL:       time.Hour,
		keyID:          "coord-main-test",
		maxIPsPerNode:  server.DefaultMaxAllocationsPerNode,
		tlsCert:        certFile,
		tlsKey:         keyFile,
		tlsClientCA:    caFile,
		authMode:       authModeWGIPOrMTLS,
	}

	errCh := make(chan error, 1)
	go func() {
		errCh <- run(ctx, logger, cfg)
	}()

	// Give listeners a brief moment to start, then trigger graceful shutdown.
	time.Sleep(100 * time.Millisecond)
	cancel()

	select {
	case err := <-errCh:
		if err != nil {
			t.Fatalf("run() returned error on graceful shutdown: %v", err)
		}
	case <-time.After(5 * time.Second):
		t.Fatal("run() did not shut down within 5s")
	}
}

func TestRunWithEmbeddedDNS(t *testing.T) {
	t.Parallel()

	ctx, cancel := context.WithCancel(t.Context())
	defer cancel()

	dnsReady := make(chan string, 1)
	logger := slog.New(slog.NewTextHandler(io.Discard, nil))
	cfg := config{
		listenAddr:     "127.0.0.1:0",
		stunListenAddr: "",
		dnsListenAddr:  "127.0.0.1:0",
		dnsReady:       dnsReady,
		leaseTTL:       time.Hour,
		keyID:          "coord-dns-test",
		maxIPsPerNode:  server.DefaultMaxAllocationsPerNode,
		authMode:       authModeWGIP,
	}

	errCh := make(chan error, 1)
	go func() {
		errCh <- run(ctx, logger, cfg)
	}()

	var dnsAddr string
	select {
	case dnsAddr = <-dnsReady:
	case err := <-errCh:
		t.Fatalf("run() exited before DNS ready: %v", err)
	case <-time.After(5 * time.Second):
		t.Fatal("timed out waiting for embedded DNS server")
	}

	queryCtx, queryCancel := context.WithTimeout(t.Context(), 3*time.Second)
	defer queryCancel()

	tests := []struct {
		qname  string
		wantIP uint32
	}{
		{qname: "ns.svc.i.retrocomp.network.", wantIP: keytable.DNSServerIP},
		{qname: "mgmt.svc.i.retrocomp.network.", wantIP: keytable.RPCServerIP},
		{qname: "coord.svc.i.retrocomp.network.", wantIP: keytable.RPCServerIP},
	}
	for _, tt := range tests {
		ips, rcode, err := rcndns.QueryA(queryCtx, dnsAddr, tt.qname)
		if err != nil {
			t.Fatalf("QueryA(%q) error: %v", tt.qname, err)
		}
		if rcode != rcndns.RcodeNoError || !slices.Equal(ips, []uint32{tt.wantIP}) {
			t.Errorf("QueryA(%q) = (%v, %d), want ([%s], NOERROR)", tt.qname, ips, rcode, keytable.FormatIPv4(tt.wantIP))
		}
	}

	cancel()
	select {
	case err := <-errCh:
		if err != nil {
			t.Fatalf("run() returned error on graceful shutdown: %v", err)
		}
	case <-time.After(5 * time.Second):
		t.Fatal("run() did not shut down within 5s")
	}
}

func TestRunWithEmbeddedDNSLiveDelegationSync(t *testing.T) {
	t.Parallel()

	ctx, cancel := context.WithCancel(t.Context())
	defer cancel()

	// Spin up Bob's endpoint DNS server serving bbs.bob.user.i.retrocomp.network.
	bobZone := rcndns.NewZoneStore("bob.user.i.retrocomp.network.")
	bobZone.SetRecords("bbs.bob.user.i.retrocomp.network.", rcndns.TypeA, []rcndns.Record{
		rcndns.ARecord("bbs.bob.user.i.retrocomp.network.", 60, keytable.IPv4(10, 128, 0, 42)),
	})
	bobPC, err := net.ListenPacket("udp4", "127.0.0.1:0")
	if err != nil {
		t.Fatalf("ListenPacket(bob DNS) error: %v", err)
	}
	bobDNS := rcndns.NewServer(rcndns.Config{Zone: bobZone})
	var bobWG sync.WaitGroup
	bobWG.Add(1)
	go func() {
		defer bobWG.Done()
		_ = bobDNS.Serve(ctx, bobPC) // Exits cleanly on cancel/Close.
	}()
	t.Cleanup(func() {
		cancel()
		if closeErr := bobPC.Close(); closeErr != nil && !errors.Is(closeErr, net.ErrClosed) {
			t.Errorf("bobPC.Close() error: %v", closeErr)
		}
		bobWG.Wait()
	})
	bobAddr := bobPC.LocalAddr().String()

	dnsReady := make(chan string, 1)
	dnsZoneReady := make(chan *rcndns.ZoneStore, 1)
	dnsSyncerReady := make(chan *dnsync.Syncer, 1)
	storeReady := make(chan store.Store, 1)
	logger := slog.New(slog.NewTextHandler(io.Discard, nil))
	cfg := config{
		listenAddr:      "127.0.0.1:0",
		stunListenAddr:  "",
		dnsListenAddr:   "127.0.0.1:0",
		endpointDNSPort: 5353,
		dnsAddrResolver: func(peer *rcnpb.PeerRecord) string {
			if peer.Username == "bob" {
				return bobAddr
			}
			return keytable.FormatIPv4(peer.MgmtIp.Address) + ":5353"
		},
		dnsReady:       dnsReady,
		dnsZoneReady:   dnsZoneReady,
		dnsSyncerReady: dnsSyncerReady,
		storeReady:     storeReady,
		leaseTTL:       time.Hour,
		keyID:          "coord-dns-sync-test",
		maxIPsPerNode:  server.DefaultMaxAllocationsPerNode,
		authMode:       authModeWGIP,
	}

	errCh := make(chan error, 1)
	go func() {
		errCh <- run(ctx, logger, cfg)
	}()

	var (
		dnsAddr     string
		centralZone *rcndns.ZoneStore
		syncer      *dnsync.Syncer
		st          store.Store
	)
	waitReady := func() {
		timeout := time.After(5 * time.Second)
		for dnsAddr == "" || centralZone == nil || syncer == nil || st == nil {
			select {
			case dnsAddr = <-dnsReady:
			case centralZone = <-dnsZoneReady:
			case syncer = <-dnsSyncerReady:
			case st = <-storeReady:
			case err := <-errCh:
				t.Fatalf("run() exited before ready: %v", err)
			case <-timeout:
				t.Fatal("timed out waiting for coord embedded DNS + syncer")
			}
		}
	}
	waitReady()

	opCtx, opCancel := context.WithTimeout(t.Context(), 5*time.Second)
	defer opCancel()

	// Before enrollment, bbs.bob.user.i.retrocomp.network. returns NXDOMAIN.
	_, rcode, err := rcndns.QueryA(opCtx, dnsAddr, "bbs.bob.user.i.retrocomp.network.")
	if err != nil || rcode != rcndns.RcodeNXDomain {
		t.Fatalf("QueryA(before enroll) = (rcode=%d, err=%v), want (NXDOMAIN, nil)", rcode, err)
	}

	// Enroll peer with username "bob" on the live store.
	var wgKey [keytable.WGKeySize]byte
	for i := range wgKey {
		wgKey[i] = byte(i + 7)
	}
	if _, err := st.EnrollNode(2, wgKey, keytable.IPv4(10, 253, 0, 2), nil, "us-east"); err != nil {
		t.Fatalf("EnrollNode(2) error: %v", err)
	}
	if _, err := st.SetUsername(2, "bob"); err != nil {
		t.Fatalf("SetUsername(2, bob) error: %v", err)
	}

	if err := syncer.WaitForZone(opCtx, "bob.user.i.retrocomp.network.", true); err != nil {
		t.Fatalf("WaitForZone(bob, true) error: %v", err)
	}
	del, ok := centralZone.FindDelegation("bbs.bob.user.i.retrocomp.network.")
	if !ok || del.GlueIP != keytable.IPv4(10, 253, 0, 2) || del.NameserverHost != "ns.bob.user.i.retrocomp.network." {
		t.Fatalf("FindDelegation(bob) = (%+v, %v), want bob delegation with glue 10.253.0.2", del, ok)
	}

	// Live UDP query to coord's embedded DNS server resolves through Bob's endpoint DNS!
	ips, rcode, err := rcndns.QueryA(opCtx, dnsAddr, "bbs.bob.user.i.retrocomp.network.")
	if err != nil {
		t.Fatalf("QueryA(after SetUsername) error: %v", err)
	}
	if rcode != rcndns.RcodeNoError || !slices.Equal(ips, []uint32{keytable.IPv4(10, 128, 0, 42)}) {
		t.Fatalf("QueryA(after SetUsername) = (%v, %d), want ([10.128.0.42], NOERROR)", ips, rcode)
	}

	// Revoking node 2 automatically strips the delegation and returns NXDOMAIN.
	if _, err := st.RevokeNode(2); err != nil {
		t.Fatalf("RevokeNode(2) error: %v", err)
	}
	if err := syncer.WaitForZone(opCtx, "bob.user.i.retrocomp.network.", false); err != nil {
		t.Fatalf("WaitForZone(bob, false) error: %v", err)
	}
	_, rcode, err = rcndns.QueryA(opCtx, dnsAddr, "bbs.bob.user.i.retrocomp.network.")
	if err != nil || rcode != rcndns.RcodeNXDomain {
		t.Fatalf("QueryA(after RevokeNode) = (rcode=%d, err=%v), want (NXDOMAIN, nil)", rcode, err)
	}

	cancel()
	select {
	case err := <-errCh:
		if err != nil {
			t.Fatalf("run() returned error on graceful shutdown: %v", err)
		}
	case <-time.After(5 * time.Second):
		t.Fatal("run() did not shut down within 5s")
	}
}

func TestRunWithReaperEnabledAndGracefulShutdown(t *testing.T) {
	t.Parallel()

	ctx, cancel := context.WithCancel(t.Context())
	defer cancel()

	reaperReady := make(chan *reaper.Reaper, 1)
	logger := slog.New(slog.NewTextHandler(io.Discard, nil))
	cfg := config{
		listenAddr:          "127.0.0.1:0",
		stunListenAddr:      "",
		leaseTTL:            time.Hour,
		keyID:               "coord-reaper-test",
		maxIPsPerNode:       server.DefaultMaxAllocationsPerNode,
		authMode:            authModeWGIP,
		enableReaper:        true,
		reaperInterval:      15 * time.Millisecond,
		neglectTTL:          reaper.DefaultNeglectTTL,
		endpointMetricsPort: reaper.DefaultEndpointMetricsPort,
		reaperScrape: func(_ context.Context, _ *rcnpb.PeerRecord) (*reaper.EndpointMetrics, error) {
			return &reaper.EndpointMetrics{Up: true}, nil
		},
		reaperReady: reaperReady,
	}

	errCh := make(chan error, 1)
	go func() {
		errCh <- run(ctx, logger, cfg)
	}()

	var r *reaper.Reaper
	select {
	case r = <-reaperReady:
	case err := <-errCh:
		t.Fatalf("run() exited before reaper ready: %v", err)
	case <-time.After(5 * time.Second):
		t.Fatal("timed out waiting for reaper startup")
	}

	deadline := time.Now().Add(3 * time.Second)
	for r.Stats().Sweeps < 2 {
		if time.Now().After(deadline) {
			cancel()
			t.Fatalf("timed out waiting for reaper sweeps >= 2, got %d", r.Stats().Sweeps)
		}
		time.Sleep(10 * time.Millisecond)
	}

	cancel()
	select {
	case err := <-errCh:
		if err != nil {
			t.Fatalf("run() returned error on graceful shutdown: %v", err)
		}
	case <-time.After(5 * time.Second):
		t.Fatal("run() did not shut down within 5s")
	}
}

func TestRunWithRaftEnabledAndGracefulShutdown(t *testing.T) {
	t.Parallel()

	ctx, cancel := context.WithCancel(t.Context())
	defer cancel()

	dir := t.TempDir()
	storeReady := make(chan store.Store, 1)
	raftAddrReady := make(chan string, 1)
	logger := slog.New(slog.NewTextHandler(io.Discard, nil))

	cfg := config{
		listenAddr:     "127.0.0.1:0",
		stunListenAddr: "",
		dbPath:         filepath.Join(dir, "coord.db"),
		leaseTTL:       time.Hour,
		keyID:          "coord-raft-test",
		maxIPsPerNode:  server.DefaultMaxAllocationsPerNode,
		authMode:       authModeWGIP,
		raftID:         1,
		raftListen:     "127.0.0.1:0",
		raftPeers:      "1=http://127.0.0.1:19444",
		raftWALPath:    filepath.Join(dir, "raft-wal.db"),
		storeReady:     storeReady,
		raftAddrReady:  raftAddrReady,
	}

	errCh := make(chan error, 1)
	go func() {
		errCh <- run(ctx, logger, cfg)
	}()

	var st store.Store
	select {
	case st = <-storeReady:
	case err := <-errCh:
		t.Fatalf("run() exited before store ready: %v", err)
	case <-time.After(5 * time.Second):
		t.Fatal("timed out waiting for store startup")
	}

	select {
	case addr := <-raftAddrReady:
		if addr == "" {
			t.Fatal("raftAddrReady returned empty listen address")
		}
	case err := <-errCh:
		t.Fatalf("run() exited before raft ready: %v", err)
	case <-time.After(5 * time.Second):
		t.Fatal("timed out waiting for raft HTTP listener startup")
	}

	rs, ok := st.(*raft.RaftStore)
	if !ok {
		t.Fatalf("store type = %T, want *raft.RaftStore", st)
	}

	deadline := time.Now().Add(5 * time.Second)
	for rs.Node().Status().Role != raft.RoleLeader {
		if time.Now().After(deadline) {
			cancel()
			t.Fatalf("single-node RaftStore did not become leader within 5s, status = %+v", rs.Node().Status())
		}
		time.Sleep(15 * time.Millisecond)
	}

	var wgKey [keytable.WGKeySize]byte
	wgKey[0] = 0x55
	if _, err := st.EnrollNode(7, wgKey, keytable.IPv4(10, 253, 5, 7), nil, "us-east"); err != nil {
		t.Fatalf("st.EnrollNode(7) through RaftStore error = %v", err)
	}
	peers, err := st.ListPeers()
	if err != nil || len(peers) != 1 || peers[0].NodeId != 7 {
		t.Fatalf("st.ListPeers() = (%+v, %v), want [node 7]", peers, err)
	}

	cancel()
	select {
	case err := <-errCh:
		if err != nil {
			t.Fatalf("run() returned error on graceful shutdown: %v", err)
		}
	case <-time.After(5 * time.Second):
		t.Fatal("run() did not shut down within 5s")
	}
}

func TestRunSQLiteExternalWritePollingAndSIGHUP(t *testing.T) {
	t.Parallel()

	t.Run("periodic_polling", func(t *testing.T) {
		t.Parallel()

		dir := t.TempDir()
		dbPath := filepath.Join(dir, "coord.db")
		keyPath := filepath.Join(dir, "coord.key")

		signer, err := keytable.GenerateSignerV1("coord-poll-test")
		if err != nil {
			t.Fatalf("GenerateSignerV1() error: %v", err)
		}
		if err := keytable.SaveSignerV1(keyPath, signer); err != nil {
			t.Fatalf("SaveSignerV1() error: %v", err)
		}
		verifier, err := keytable.NewVerifier(rcnpb.CryptoSuiteVersion_CRYPTO_SUITE_VERSION_V1, signer.PublicKeyV1())
		if err != nil {
			t.Fatalf("NewVerifier() error: %v", err)
		}

		ctx, cancel := context.WithCancel(t.Context())
		defer cancel()

		storeReady := make(chan store.Store, 1)
		logger := slog.New(slog.NewTextHandler(io.Discard, nil))
		cfg := config{
			listenAddr:         "127.0.0.1:0",
			stunListenAddr:     "",
			dbPath:             dbPath,
			sqlitePollInterval: 20 * time.Millisecond,
			sighupCh:           make(chan os.Signal, 1),
			keyFile:            keyPath,
			leaseTTL:           time.Hour,
			keyID:              "coord-poll-test",
			maxIPsPerNode:      server.DefaultMaxAllocationsPerNode,
			authMode:           authModeWGIP,
			storeReady:         storeReady,
		}

		errCh := make(chan error, 1)
		go func() {
			errCh <- run(ctx, logger, cfg)
		}()

		var st store.Store
		select {
		case st = <-storeReady:
		case err := <-errCh:
			t.Fatalf("run() exited before store ready: %v", err)
		case <-time.After(5 * time.Second):
			t.Fatal("timed out waiting for SQLite store startup")
		}

		subCh, unsub := st.Subscribe()
		defer unsub()

		nocStore, err := store.NewSQLiteStore(dbPath, signer, time.Hour, time.Now)
		if err != nil {
			t.Fatalf("NewSQLiteStore(noc) error: %v", err)
		}
		t.Cleanup(func() {
			if closeErr := nocStore.Close(); closeErr != nil {
				t.Errorf("nocStore.Close() error: %v", closeErr)
			}
		})

		var wgKey [keytable.WGKeySize]byte
		for i := range wgKey {
			wgKey[i] = byte(i + 31)
		}
		if _, err := nocStore.EnrollNode(1, wgKey, keytable.IPv4(10, 253, 20, 1), nil, "us-east"); err != nil {
			t.Fatalf("nocStore.EnrollNode(1) error: %v", err)
		}

		waitForEpoch := func(wantEpoch uint64, wantPeers int) {
			t.Helper()
			deadline := time.After(3 * time.Second)
			for {
				select {
				case skt, ok := <-subCh:
					if !ok {
						t.Fatal("subscriber channel closed unexpectedly")
					}
					kt, vErr := verifier.VerifySignedKeyTable(skt, time.Now(), 0)
					if vErr != nil {
						t.Fatalf("VerifySignedKeyTable() error: %v", vErr)
					}
					if kt.Epoch >= wantEpoch {
						if kt.Epoch != wantEpoch || len(kt.Peers) != wantPeers {
							t.Fatalf("reloaded KeyTable = (epoch=%d, peers=%d), want (%d, %d)", kt.Epoch, len(kt.Peers), wantEpoch, wantPeers)
						}
						return
					}
				case <-deadline:
					t.Fatalf("timed out waiting for polled reload to epoch %d", wantEpoch)
				}
			}
		}

		waitForEpoch(1, 1)

		// External revoke must also propagate via periodic polling.
		if _, err := nocStore.RevokeNode(1); err != nil {
			t.Fatalf("nocStore.RevokeNode(1) error: %v", err)
		}
		waitForEpoch(2, 0)

		cancel()
		select {
		case err := <-errCh:
			if err != nil {
				t.Fatalf("run() returned error on graceful shutdown: %v", err)
			}
		case <-time.After(5 * time.Second):
			t.Fatal("run() did not shut down within 5s")
		}
	})

	t.Run("sighup_with_polling_disabled", func(t *testing.T) {
		t.Parallel()

		dir := t.TempDir()
		dbPath := filepath.Join(dir, "coord.db")
		keyPath := filepath.Join(dir, "coord.key")

		signer, err := keytable.GenerateSignerV1("coord-sighup-test")
		if err != nil {
			t.Fatalf("GenerateSignerV1() error: %v", err)
		}
		if err := keytable.SaveSignerV1(keyPath, signer); err != nil {
			t.Fatalf("SaveSignerV1() error: %v", err)
		}
		verifier, err := keytable.NewVerifier(rcnpb.CryptoSuiteVersion_CRYPTO_SUITE_VERSION_V1, signer.PublicKeyV1())
		if err != nil {
			t.Fatalf("NewVerifier() error: %v", err)
		}

		ctx, cancel := context.WithCancel(t.Context())
		defer cancel()

		sighupCh := make(chan os.Signal, 1)
		storeReady := make(chan store.Store, 1)
		logger := slog.New(slog.NewTextHandler(io.Discard, nil))
		cfg := config{
			listenAddr:         "127.0.0.1:0",
			stunListenAddr:     "",
			dbPath:             dbPath,
			sqlitePollInterval: 0, // Polling disabled; only SIGHUP triggers reload.
			sighupCh:           sighupCh,
			keyFile:            keyPath,
			leaseTTL:           time.Hour,
			keyID:              "coord-sighup-test",
			maxIPsPerNode:      server.DefaultMaxAllocationsPerNode,
			authMode:           authModeWGIP,
			storeReady:         storeReady,
		}

		errCh := make(chan error, 1)
		go func() {
			errCh <- run(ctx, logger, cfg)
		}()

		var st store.Store
		select {
		case st = <-storeReady:
		case err := <-errCh:
			t.Fatalf("run() exited before store ready: %v", err)
		case <-time.After(5 * time.Second):
			t.Fatal("timed out waiting for SQLite store startup")
		}

		subCh, unsub := st.Subscribe()
		defer unsub()

		nocStore, err := store.NewSQLiteStore(dbPath, signer, time.Hour, time.Now)
		if err != nil {
			t.Fatalf("NewSQLiteStore(noc) error: %v", err)
		}
		t.Cleanup(func() {
			if closeErr := nocStore.Close(); closeErr != nil {
				t.Errorf("nocStore.Close() error: %v", closeErr)
			}
		})

		var wgKey [keytable.WGKeySize]byte
		for i := range wgKey {
			wgKey[i] = byte(i + 61)
		}
		if _, err := nocStore.EnrollNode(5, wgKey, keytable.IPv4(10, 253, 21, 5), nil, "eu-central"); err != nil {
			t.Fatalf("nocStore.EnrollNode(5) error: %v", err)
		}

		// With polling disabled, no automatic reload occurs before SIGHUP.
		select {
		case unexpected := <-subCh:
			t.Fatalf("unexpected broadcast while polling disabled: %+v", unexpected)
		case <-time.After(60 * time.Millisecond):
		}

		// Sending SIGHUP triggers immediate reload and broadcast.
		sighupCh <- syscall.SIGHUP
		select {
		case skt, ok := <-subCh:
			if !ok {
				t.Fatal("subscriber channel closed unexpectedly")
			}
			kt, vErr := verifier.VerifySignedKeyTable(skt, time.Now(), 0)
			if vErr != nil {
				t.Fatalf("VerifySignedKeyTable(sighup) error: %v", vErr)
			}
			if kt.Epoch != 1 || len(kt.Peers) != 1 || kt.Peers[0].NodeId != 5 {
				t.Fatalf("after SIGHUP: epoch=%d peers=%+v, want epoch 1 with node 5", kt.Epoch, kt.Peers)
			}
		case <-time.After(3 * time.Second):
			t.Fatal("timed out waiting for SIGHUP-triggered reload")
		}

		cancel()
		select {
		case err := <-errCh:
			if err != nil {
				t.Fatalf("run() returned error on graceful shutdown: %v", err)
			}
		case <-time.After(5 * time.Second):
			t.Fatal("run() did not shut down within 5s")
		}
	})
}
