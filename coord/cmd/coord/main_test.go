package main

import (
	"context"
	"crypto/tls"
	"errors"
	"io"
	"log/slog"
	"net"
	"net/http"
	"os"
	"path/filepath"
	"runtime"
	"slices"
	"strconv"
	"strings"
	"sync"
	"sync/atomic"
	"syscall"
	"testing"
	"time"

	"google.golang.org/grpc"
	"google.golang.org/grpc/credentials"

	"retrocomp.network/coord/auth"
	"retrocomp.network/coord/dnsync"
	"retrocomp.network/coord/raft"
	"retrocomp.network/coord/reaper"
	"retrocomp.network/coord/server"
	"retrocomp.network/coord/store"
	"retrocomp.network/coord/stun"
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
			name: "negative_max_conns_per_ip",
			mutate: func(c *config) {
				c.maxConnsPerIP = -1
			},
			wantErr: true,
		},
		{
			name: "negative_max_conns_global",
			mutate: func(c *config) {
				c.maxConnsGlobal = -1
			},
			wantErr: true,
		},
		{
			name: "max_conns_per_ip_exceeds_global",
			mutate: func(c *config) {
				c.maxConnsPerIP = 32
				c.maxConnsGlobal = 16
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
		{
			name: "raft_tls_without_peer_ca",
			mutate: func(c *config) {
				c.tlsCert = "server.crt"
				c.tlsKey = "server.key"
				c.raftID = 1
				c.raftListen = ":9444"
				c.raftPeers = "1=https://c1:9444"
			},
			wantErr: true,
		},
		{
			name: "raft_tls_with_dedicated_raft_tls_ca",
			mutate: func(c *config) {
				c.tlsCert = "server.crt"
				c.tlsKey = "server.key"
				c.raftID = 1
				c.raftListen = ":9444"
				c.raftPeers = "1=https://c1:9444"
				c.raftTLSCA = "raft-ca.pem"
			},
		},
		{
			name: "raft_tls_with_tls_client_ca_fallback",
			mutate: func(c *config) {
				c.tlsCert = "server.crt"
				c.tlsKey = "server.key"
				c.tlsClientCA = "ca.pem"
				c.raftID = 1
				c.raftListen = ":9444"
				c.raftPeers = "1=https://c1:9444"
			},
		},
		{
			name: "raft_tls_ca_without_raft_id",
			mutate: func(c *config) {
				c.tlsCert = "server.crt"
				c.tlsKey = "server.key"
				c.raftTLSCA = "raft-ca.pem"
			},
			wantErr: true,
		},
		{
			name: "raft_tls_ca_without_tls_cert",
			mutate: func(c *config) {
				c.raftID = 1
				c.raftListen = ":9444"
				c.raftPeers = "1=https://c1:9444"
				c.raftTLSCA = "raft-ca.pem"
			},
			wantErr: true,
		},
		{
			name: "raft_tls_rejects_http_peer_url",
			mutate: func(c *config) {
				c.tlsCert = "server.crt"
				c.tlsKey = "server.key"
				c.raftTLSCA = "raft-ca.pem"
				c.raftID = 1
				c.raftListen = ":9444"
				c.raftPeers = "1=http://c1:9444"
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
	node1CertPEM, node1KeyPEM, err := ca.IssueNodeCert(1, time.Hour)
	if err != nil {
		t.Fatalf("IssueNodeCert(1) error: %v", err)
	}
	untrustedCA, err := auth.GenerateCA("coord-untrusted-test-ca", time.Hour)
	if err != nil {
		t.Fatalf("GenerateCA(untrusted) error: %v", err)
	}
	untrustedCertPEM, untrustedKeyPEM, err := untrustedCA.IssueNodeCert(1, time.Hour)
	if err != nil {
		t.Fatalf("untrustedCA.IssueNodeCert(1) error: %v", err)
	}

	caFile := filepath.Join(dir, "ca.pem")
	certFile := filepath.Join(dir, "server.crt")
	keyFile := filepath.Join(dir, "server.key")
	node1CertFile := filepath.Join(dir, "node1.crt")
	node1KeyFile := filepath.Join(dir, "node1.key")
	untrustedCertFile := filepath.Join(dir, "untrusted.crt")
	untrustedKeyFile := filepath.Join(dir, "untrusted.key")
	for p, b := range map[string][]byte{
		caFile:            ca.CertPEM,
		certFile:          certPEM,
		keyFile:           keyPEM,
		node1CertFile:     node1CertPEM,
		node1KeyFile:      node1KeyPEM,
		untrustedCertFile: untrustedCertPEM,
		untrustedKeyFile:  untrustedKeyPEM,
	} {
		if err := os.WriteFile(p, b, 0o600); err != nil {
			t.Fatalf("os.WriteFile(%q) error: %v", p, err)
		}
	}

	ctx, cancel := context.WithCancel(t.Context())
	defer cancel()

	grpcReady := make(chan string, 1)
	stunReady := make(chan string, 1)
	storeReady := make(chan store.Store, 1)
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
		authMode:       authModeMTLS,
		grpcReady:      grpcReady,
		stunReady:      stunReady,
		storeReady:     storeReady,
	}

	errCh := make(chan error, 1)
	go func() {
		errCh <- run(ctx, logger, cfg)
	}()

	waitCtx, waitCancel := context.WithTimeout(ctx, 5*time.Second)
	defer waitCancel()

	var (
		grpcAddr string
		stunAddr string
		st       store.Store
	)
	for grpcAddr == "" || stunAddr == "" || st == nil {
		select {
		case grpcAddr = <-grpcReady:
		case stunAddr = <-stunReady:
		case st = <-storeReady:
		case runErr := <-errCh:
			t.Fatalf("run() exited before ready: %v", runErr)
		case <-waitCtx.Done():
			t.Fatal("timed out waiting for coord gRPC and STUN listeners")
		}
	}

	// Enroll node 1 so mTLS authentication against the live store succeeds.
	var wgKey [keytable.WGKeySize]byte
	wgKey[0] = 0x42
	if _, err := st.EnrollNode(1, wgKey, keytable.IPv4(10, 253, 40, 1), nil, "us-east"); err != nil {
		t.Fatalf("EnrollNode(1) error: %v", err)
	}

	// (a) Server-TLS-only client without a client cert (zero-secret blind relay)
	// CAN call GetKeyTable, while mutating RPC UpdateUnderlay MUST fail with
	// Unauthenticated under --auth-mode=mtls.
	noCertTLS, err := auth.NewClientTLSConfig("", "", caFile, "localhost")
	if err != nil {
		t.Fatalf("NewClientTLSConfig(no cert) error: %v", err)
	}
	noCertConn, err := grpc.NewClient(grpcAddr, grpc.WithTransportCredentials(credentials.NewTLS(noCertTLS)))
	if err != nil {
		t.Fatalf("grpc.NewClient(no cert) error: %v", err)
	}
	t.Cleanup(func() {
		if closeErr := noCertConn.Close(); closeErr != nil {
			t.Errorf("noCertConn.Close() error: %v", closeErr)
		}
	})
	noCertClient := rcnpb.NewCoordinationClient(noCertConn)
	relaySKT, err := noCertClient.GetKeyTable(waitCtx, &rcnpb.SyncRequest{LastSeenEpoch: 0})
	if err != nil {
		t.Fatalf("GetKeyTable(server-TLS-only blind relay) error: %v", err)
	}
	if relaySKT == nil || len(relaySKT.CanonicalPayload) == 0 {
		t.Fatalf("GetKeyTable(server-TLS-only blind relay) returned empty SignedKeyTable: %+v", relaySKT)
	}
	if _, err := noCertClient.UpdateUnderlay(waitCtx, &rcnpb.UpdateUnderlayRequest{
		UnderlayEndpoints: []*rcnpb.UnderlayEndpoint{{Host: "198.51.100.11", Port: 51820}},
	}); err == nil || !strings.Contains(err.Error(), "Unauthenticated") {
		t.Fatalf("UpdateUnderlay(missing client cert) err = %v, want Unauthenticated", err)
	}

	// (b) Untrusted client cert fails TLS 1.3 handshake. auth.NewClientTLSConfig
	// presents the client cert via GetClientCertificate so Go's TLS client does
	// not silently omit it when its issuer is absent from the server's
	// CertificateRequest CAs.
	untrustedTLS, err := auth.NewClientTLSConfig(untrustedCertFile, untrustedKeyFile, caFile, "localhost")
	if err != nil {
		t.Fatalf("NewClientTLSConfig(untrusted) error: %v", err)
	}
	untrustedConn, err := grpc.NewClient(grpcAddr, grpc.WithTransportCredentials(credentials.NewTLS(untrustedTLS)))
	if err != nil {
		t.Fatalf("grpc.NewClient(untrusted) error: %v", err)
	}
	t.Cleanup(func() {
		if closeErr := untrustedConn.Close(); closeErr != nil {
			t.Errorf("untrustedConn.Close() error: %v", closeErr)
		}
	})
	untrustedClient := rcnpb.NewCoordinationClient(untrustedConn)
	untrustedCtx, untrustedCancel := context.WithTimeout(ctx, 2*time.Second)
	defer untrustedCancel()
	if _, err := untrustedClient.GetKeyTable(untrustedCtx, &rcnpb.SyncRequest{LastSeenEpoch: 0}); err == nil {
		t.Fatal("GetKeyTable(untrusted client cert) succeeded, want TLS handshake failure")
	}

	// (c) Valid mTLS client cert over TLS 1.3 succeeds on GetKeyTable and an
	// authenticated RPC (UpdateUnderlay).
	validTLS, err := auth.NewClientTLSConfig(node1CertFile, node1KeyFile, caFile, "localhost")
	if err != nil {
		t.Fatalf("NewClientTLSConfig(valid) error: %v", err)
	}
	validConn, err := grpc.NewClient(grpcAddr, grpc.WithTransportCredentials(credentials.NewTLS(validTLS)))
	if err != nil {
		t.Fatalf("grpc.NewClient(valid) error: %v", err)
	}
	t.Cleanup(func() {
		if closeErr := validConn.Close(); closeErr != nil {
			t.Errorf("validConn.Close() error: %v", closeErr)
		}
	})
	validClient := rcnpb.NewCoordinationClient(validConn)

	skt, err := validClient.GetKeyTable(waitCtx, &rcnpb.SyncRequest{LastSeenEpoch: 0})
	if err != nil {
		t.Fatalf("GetKeyTable(valid mTLS) error: %v", err)
	}
	if skt == nil || len(skt.CanonicalPayload) == 0 {
		t.Fatalf("GetKeyTable(valid mTLS) returned empty SignedKeyTable: %+v", skt)
	}
	if _, err := validClient.UpdateUnderlay(waitCtx, &rcnpb.UpdateUnderlayRequest{
		UnderlayEndpoints: []*rcnpb.UnderlayEndpoint{{Host: "198.51.100.10", Port: 51820}},
	}); err != nil {
		t.Fatalf("UpdateUnderlay(valid mTLS) error: %v", err)
	}

	// Send a real STUN Binding Request to the embedded STUN port and verify the
	// returned mapped IP:port matches the client's UDP socket.
	dialer := &net.Dialer{}
	stunConn, err := dialer.DialContext(waitCtx, "udp4", stunAddr)
	if err != nil {
		t.Fatalf("dial STUN %q error: %v", stunAddr, err)
	}
	t.Cleanup(func() {
		if closeErr := stunConn.Close(); closeErr != nil && !errors.Is(closeErr, net.ErrClosed) {
			t.Errorf("stunConn.Close() error: %v", closeErr)
		}
	})
	mapped, err := stun.DiscoverUnderlayConn(waitCtx, stunConn)
	if err != nil {
		t.Fatalf("stun.DiscoverUnderlayConn(%q) error: %v", stunAddr, err)
	}
	localUDP, ok := stunConn.LocalAddr().(*net.UDPAddr)
	if !ok {
		t.Fatalf("stunConn.LocalAddr() type = %T, want *net.UDPAddr", stunConn.LocalAddr())
	}
	wantIP := localUDP.AddrPort().Addr().Unmap()
	if mapped.Addr().Unmap() != wantIP || mapped.Port() != uint16(localUDP.Port) {
		t.Fatalf("STUN mapped address = %s, want %s:%d", mapped, wantIP, localUDP.Port)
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

func TestRunShutdownUnblocksActiveWatchKeyTableUpdatesStream(t *testing.T) {
	t.Parallel()

	dir := t.TempDir()
	ca, err := auth.GenerateCA("coord-watch-shutdown-ca", time.Hour)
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
	defer cancel()

	grpcReady := make(chan string, 1)
	storeReady := make(chan store.Store, 1)
	logger := slog.New(slog.NewTextHandler(io.Discard, nil))
	cfg := config{
		listenAddr:     "127.0.0.1:0",
		stunListenAddr: "",
		leaseTTL:       time.Hour,
		keyID:          "coord-watch-shutdown",
		maxIPsPerNode:  server.DefaultMaxAllocationsPerNode,
		tlsCert:        certFile,
		tlsKey:         keyFile,
		authMode:       authModeWGIP,
		grpcReady:      grpcReady,
		storeReady:     storeReady,
	}

	errCh := make(chan error, 1)
	go func() {
		errCh <- run(ctx, logger, cfg)
	}()

	var (
		grpcAddr string
		st       store.Store
	)
	timeout := time.After(5 * time.Second)
	for grpcAddr == "" || st == nil {
		select {
		case grpcAddr = <-grpcReady:
		case st = <-storeReady:
		case runErr := <-errCh:
			t.Fatalf("run() exited before ready: %v", runErr)
		case <-timeout:
			t.Fatal("timed out waiting for coord gRPC server startup")
		}
	}

	// Enroll a peer so epoch advances to 1 and WatchKeyTableUpdates immediately
	// delivers an initial snapshot before parking in its watch loop.
	var wgKey [keytable.WGKeySize]byte
	wgKey[0] = 0x7a
	if _, err := st.EnrollNode(1, wgKey, keytable.IPv4(10, 253, 30, 1), nil, "us-east"); err != nil {
		t.Fatalf("EnrollNode(1) error: %v", err)
	}

	clientTLS, err := auth.NewClientTLSConfig("", "", caFile, "localhost")
	if err != nil {
		t.Fatalf("NewClientTLSConfig() error: %v", err)
	}
	conn, err := grpc.NewClient(grpcAddr, grpc.WithTransportCredentials(credentials.NewTLS(clientTLS)))
	if err != nil {
		t.Fatalf("grpc.NewClient(%q) error: %v", grpcAddr, err)
	}
	defer func() {
		_ = conn.Close()
	}()

	client := rcnpb.NewCoordinationClient(conn)
	stream, err := client.WatchKeyTableUpdates(t.Context(), &rcnpb.SyncRequest{LastSeenEpoch: 0})
	if err != nil {
		t.Fatalf("WatchKeyTableUpdates() error: %v", err)
	}
	if upd, err := stream.Recv(); err != nil || upd.GetFullTable() == nil {
		t.Fatalf("initial stream.Recv() = (%+v, %v), want initial FullTable update", upd, err)
	}

	// Keep the watch stream open and cancel run's context; run() must exit
	// cleanly within 2 seconds without deadlocking on GracefulStop.
	cancel()
	select {
	case runErr := <-errCh:
		if runErr != nil {
			t.Fatalf("run() returned error on shutdown with active watch stream: %v", runErr)
		}
	case <-time.After(2 * time.Second):
		t.Fatal("run() deadlocked on shutdown with an active WatchKeyTableUpdates stream (>2s)")
	}

	// The client stream must also observe clean termination (EOF or RPC error).
	if _, recvErr := stream.Recv(); recvErr == nil {
		t.Error("stream.Recv() succeeded after server shutdown, want EOF/error")
	}
}

func TestParseFlagsRejectsPositionalArgs(t *testing.T) {
	t.Parallel()

	cfg, err := parseFlags([]string{
		"--listen=127.0.0.1:9443",
		"--auth-mode=mtls",
		"--raft-tls-ca=raft-ca.pem",
	}, io.Discard)
	if err != nil {
		t.Fatalf("parseFlags(valid) error: %v", err)
	}
	if cfg.listenAddr != "127.0.0.1:9443" || cfg.authMode != authModeMTLS || cfg.raftTLSCA != "raft-ca.pem" {
		t.Fatalf("parseFlags(valid) = %+v, unexpected fields", cfg)
	}

	cases := []struct {
		name string
		args []string
	}{
		{
			name: "stray_dash_before_auth_mode",
			args: []string{"--listen=127.0.0.1:9443", "-", "--auth-mode=mtls"},
		},
		{
			name: "positional_token_before_raft_tls_ca",
			args: []string{"--listen=127.0.0.1:9443", "extra", "--raft-tls-ca=raft-ca.pem"},
		},
		{
			name: "double_dash_hiding_security_flag",
			args: []string{"--listen=127.0.0.1:9443", "--", "--auth-mode=mtls"},
		},
		{
			name: "trailing_positional_arg",
			args: []string{"--auth-mode=wg-ip", "unexpected"},
		},
	}

	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			t.Parallel()
			_, err := parseFlags(tc.args, io.Discard)
			if err == nil || !strings.Contains(err.Error(), "unexpected positional arguments") {
				t.Fatalf("parseFlags(%v) err = %v, want unexpected positional arguments error", tc.args, err)
			}
		})
	}
}

func TestConnTrackingListenerClosePeer(t *testing.T) {
	t.Parallel()

	rawLis, err := net.Listen("tcp", "127.0.0.1:0")
	if err != nil {
		t.Fatalf("net.Listen() error: %v", err)
	}
	tracker := newConnTrackingListener(rawLis)
	t.Cleanup(func() { _ = tracker.Close() })

	acceptedCh := make(chan net.Conn, 1)
	go func() {
		c, acceptErr := tracker.Accept()
		if acceptErr == nil {
			acceptedCh <- c
		}
	}()

	clientConn, err := net.Dial("tcp", tracker.Addr().String())
	if err != nil {
		t.Fatalf("net.Dial() error: %v", err)
	}
	t.Cleanup(func() { _ = clientConn.Close() })

	var serverConn net.Conn
	select {
	case serverConn = <-acceptedCh:
	case <-time.After(2 * time.Second):
		t.Fatal("timed out waiting for Accept")
	}
	t.Cleanup(func() { _ = serverConn.Close() })

	peerAddr := serverConn.RemoteAddr().String()
	readErrCh := make(chan error, 1)
	go func() {
		buf := make([]byte, 1)
		_, rErr := serverConn.Read(buf)
		readErrCh <- rErr
	}()

	// ClosePeer must forcibly close the tracked connection and unblock Read.
	tracker.ClosePeer(peerAddr)
	select {
	case rErr := <-readErrCh:
		if rErr == nil {
			t.Fatal("serverConn.Read() succeeded after ClosePeer, want error")
		}
	case <-time.After(2 * time.Second):
		t.Fatal("serverConn.Read() did not unblock after ClosePeer")
	}

	// Closing a nonexistent peer is a safe no-op.
	tracker.ClosePeer("127.0.0.1:1")
}

func TestConnTrackingListenerPerIPLimit(t *testing.T) {
	t.Parallel()

	rawLis, err := net.Listen("tcp", "127.0.0.1:0")
	if err != nil {
		t.Fatalf("net.Listen() error: %v", err)
	}
	tracker := newConnTrackingListener(rawLis)
	if tracker.maxPerIP != 8 || tracker.maxGlobal != 512 {
		t.Fatalf("default limits = (perIP=%d, global=%d), want (8, 512)", tracker.maxPerIP, tracker.maxGlobal)
	}
	t.Cleanup(func() { _ = tracker.Close() })

	acceptedCh := make(chan net.Conn, defaultMaxConnsPerIP+4)
	go func() {
		for {
			c, acceptErr := tracker.Accept()
			if acceptErr != nil {
				return
			}
			acceptedCh <- c
		}
	}()

	var clientConns []net.Conn
	var serverConns []net.Conn
	t.Cleanup(func() {
		for _, c := range clientConns {
			_ = c.Close()
		}
		for _, c := range serverConns {
			_ = c.Close()
		}
	})

	for i := range defaultMaxConnsPerIP {
		cc, dialErr := net.Dial("tcp", tracker.Addr().String())
		if dialErr != nil {
			t.Fatalf("net.Dial(%d) error: %v", i, dialErr)
		}
		clientConns = append(clientConns, cc)

		select {
		case sc := <-acceptedCh:
			serverConns = append(serverConns, sc)
		case <-time.After(2 * time.Second):
			t.Fatalf("timed out waiting for Accept(%d)", i)
		}
	}

	// Excess connection from the same IP must be immediately closed inside Accept
	// and never returned to the caller.
	excessClient, err := net.Dial("tcp", tracker.Addr().String())
	if err != nil {
		t.Fatalf("net.Dial(excess) error: %v", err)
	}
	t.Cleanup(func() { _ = excessClient.Close() })

	_ = excessClient.SetReadDeadline(time.Now().Add(2 * time.Second))
	buf := make([]byte, 1)
	_, readErr := excessClient.Read(buf)
	if readErr == nil {
		t.Fatal("excess connection remained open, want immediate close by per-IP limit")
	}
	var netErr net.Error
	if errors.As(readErr, &netErr) && netErr.Timeout() {
		t.Fatalf("excess connection read timed out instead of immediate close by per-IP limit: %v", readErr)
	}
	select {
	case unexpected := <-acceptedCh:
		_ = unexpected.Close()
		t.Fatal("excess connection was returned by Accept, want immediate rejection")
	default:
	}

	// Closing one tracked connection via ClosePeer must release its per-IP slot.
	tracker.ClosePeer(serverConns[0].RemoteAddr().String())
	replacementClient, err := net.Dial("tcp", tracker.Addr().String())
	if err != nil {
		t.Fatalf("net.Dial(replacement) error: %v", err)
	}
	clientConns = append(clientConns, replacementClient)
	select {
	case sc := <-acceptedCh:
		serverConns = append(serverConns, sc)
	case <-time.After(2 * time.Second):
		t.Fatal("replacement connection was not accepted after ClosePeer freed per-IP slot")
	}
}

type fakeConn struct {
	net.Conn
	remote net.Addr
	closed atomic.Bool
}

func (c *fakeConn) RemoteAddr() net.Addr { return c.remote }
func (c *fakeConn) Close() error {
	c.closed.Store(true)
	return nil
}

type fakeListener struct {
	conns chan net.Conn
	done  chan struct{}
}

func (l *fakeListener) Accept() (net.Conn, error) {
	select {
	case c := <-l.conns:
		return c, nil
	case <-l.done:
		return nil, net.ErrClosed
	}
}

func (l *fakeListener) Close() error {
	select {
	case <-l.done:
	default:
		close(l.done)
	}
	return nil
}

func (l *fakeListener) Addr() net.Addr {
	return &net.TCPAddr{IP: net.IPv4(127, 0, 0, 1), Port: 9443}
}

func TestConnTrackingListenerGlobalLimit(t *testing.T) {
	t.Parallel()

	inner := &fakeListener{
		conns: make(chan net.Conn, 8),
		done:  make(chan struct{}),
	}
	const maxGlobal = 3
	tracker := newConnTrackingListenerWithLimits(inner, defaultMaxConnsPerIP, maxGlobal)
	t.Cleanup(func() { _ = tracker.Close() })

	// Feed 4 connections from 4 distinct IPs (each below defaultMaxConnsPerIP), then verify
	// only the first 3 are returned and the 4th is immediately closed by maxGlobal.
	var fakes []*fakeConn
	for i := range maxGlobal + 1 {
		fc := &fakeConn{
			remote: &net.TCPAddr{IP: net.IPv4(198, 51, 100, byte(i+1)), Port: 40000 + i},
		}
		fakes = append(fakes, fc)
		inner.conns <- fc
	}

	var accepted []net.Conn
	for i := range maxGlobal {
		c, err := tracker.Accept()
		if err != nil {
			t.Fatalf("Accept(%d) error: %v", i, err)
		}
		accepted = append(accepted, c)
	}

	// Start a goroutine that calls Accept; it should immediately reject fakes[3]
	// and block waiting for the next connection once a slot frees up.
	nextAccepted := make(chan net.Conn, 1)
	go func() {
		c, err := tracker.Accept()
		if err == nil {
			nextAccepted <- c
		}
	}()

	deadline := time.Now().Add(2 * time.Second)
	for !fakes[3].closed.Load() && time.Now().Before(deadline) {
		time.Sleep(5 * time.Millisecond)
	}
	if !fakes[3].closed.Load() {
		t.Fatal("4th connection from distinct IP was not immediately closed by global limit")
	}

	// Free one global slot and verify a 5th connection is now accepted.
	_ = accepted[0].Close()
	fifth := &fakeConn{remote: &net.TCPAddr{IP: net.IPv4(198, 51, 100, 99), Port: 40099}}
	inner.conns <- fifth
	select {
	case c := <-nextAccepted:
		_ = c.Close()
	case <-time.After(2 * time.Second):
		t.Fatal("5th connection was not accepted after freeing a global slot")
	}
	for _, c := range accepted[1:] {
		_ = c.Close()
	}
}

func startSlowlorisTestCoord(
	t *testing.T,
	holdTimeout time.Duration,
	maxFullSyncs int,
) (grpcAddr string, st store.Store, clientTLS *tls.Config) {
	t.Helper()

	dir := t.TempDir()
	ca, err := auth.GenerateCA("coord-slowloris-test-ca", time.Hour)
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
	grpcReady := make(chan string, 1)
	storeReady := make(chan store.Store, 1)
	logger := slog.New(slog.NewTextHandler(io.Discard, nil))
	cfg := config{
		listenAddr:             "127.0.0.1:0",
		stunListenAddr:         "",
		leaseTTL:               time.Hour,
		keyID:                  "coord-slowloris-test",
		maxIPsPerNode:          server.DefaultMaxAllocationsPerNode,
		maxConcurrentFullSyncs: maxFullSyncs,
		fullSyncHoldTimeout:    holdTimeout,
		tlsCert:                certFile,
		tlsKey:                 keyFile,
		authMode:               authModeWGIP,
		grpcReady:              grpcReady,
		storeReady:             storeReady,
	}

	errCh := make(chan error, 1)
	go func() {
		errCh <- run(ctx, logger, cfg)
	}()
	var exited bool
	t.Cleanup(func() {
		cancel()
		if exited {
			return
		}
		if runErr := <-errCh; runErr != nil {
			t.Errorf("run() exited with error: %v", runErr)
		}
	})

	startupDeadline := time.After(5 * time.Second)
	for grpcAddr == "" || st == nil {
		select {
		case grpcAddr = <-grpcReady:
		case st = <-storeReady:
		case runErr := <-errCh:
			exited = true
			t.Fatalf("run() exited before ready: %v", runErr)
		case <-startupDeadline:
			t.Fatal("timed out waiting for coord startup")
		}
	}

	// Enroll 100 peers with 16 ~165-byte underlay hostnames each (~330 KiB
	// KeyTable >> 64 KiB HTTP/2 initial window and gRPC defaultWriteQuota).
	longHost := strings.Repeat("a", 50) + "." + strings.Repeat("b", 50) + "." + strings.Repeat("c", 50) + ".example.net"
	underlays := make([]*rcnpb.UnderlayEndpoint, keytable.MaxUnderlayEndpointsPerPeer)
	for j := range underlays {
		underlays[j] = &rcnpb.UnderlayEndpoint{Host: longHost, Port: uint32(51820 + j)}
	}
	for i := 1; i <= 100; i++ {
		var wgKey [keytable.WGKeySize]byte
		wgKey[0] = byte(i)
		wgKey[1] = 0x6b
		if _, err := st.EnrollNode(uint64(i), wgKey, keytable.IPv4(10, 253, 41, byte(i)), underlays, "us-east"); err != nil {
			t.Fatalf("EnrollNode(%d) error: %v", i, err)
		}
	}

	clientTLS, err = auth.NewClientTLSConfig("", "", caFile, "localhost")
	if err != nil {
		t.Fatalf("NewClientTLSConfig() error: %v", err)
	}
	return grpcAddr, st, clientTLS
}

func TestRunCancelledGetKeyTableDoesNotKillHealthySharedConnection(t *testing.T) {
	t.Parallel()

	const holdTimeout = 100 * time.Millisecond
	grpcAddr, st, clientTLS := startSlowlorisTestCoord(t, holdTimeout, 0)

	conn, err := grpc.NewClient(grpcAddr, grpc.WithTransportCredentials(credentials.NewTLS(clientTLS.Clone())))
	if err != nil {
		t.Fatalf("grpc.NewClient() error: %v", err)
	}
	defer func() { _ = conn.Close() }()
	client := rcnpb.NewCoordinationClient(conn)

	// Establish an active WatchKeyTableUpdates stream on the shared TCP connection.
	watchCtx, watchCancel := context.WithCancel(t.Context())
	defer watchCancel()
	watchStream, err := client.WatchKeyTableUpdates(watchCtx, &rcnpb.SyncRequest{LastSeenEpoch: 0})
	if err != nil {
		t.Fatalf("WatchKeyTableUpdates() error: %v", err)
	}
	initUpd, err := watchStream.Recv()
	if err != nil || initUpd.GetFullTable() == nil {
		t.Fatalf("initial WatchKeyTableUpdates Recv() = (%+v, %v), want FullTable", initUpd, err)
	}

	// Issue cancelled GetKeyTable RPCs and a cancelled WatchKeyTable stream
	// (sending wire-level RST_STREAM before draining) on the exact same shared
	// TCP connection.
	for range 5 {
		cancelCtx, cancelRPC := context.WithCancel(t.Context())
		cancelRPC()
		_, _ = client.GetKeyTable(cancelCtx, &rcnpb.SyncRequest{})
	}
	for range 3 {
		shortCtx, cancelShort := context.WithTimeout(t.Context(), time.Nanosecond)
		_, _ = client.GetKeyTable(shortCtx, &rcnpb.SyncRequest{})
		cancelShort()
	}
	for range 3 {
		rstCtx, rstCancel := context.WithCancel(t.Context())
		if s, watchErr := client.WatchKeyTable(rstCtx, &rcnpb.SyncRequest{LastSeenEpoch: 0}); watchErr == nil {
			rstCancel()
			_, _ = s.Recv()
		} else {
			rstCancel()
		}
	}

	// Wait well past holdTimeout; the shared TCP connection and active watch
	// stream must remain healthy and deliver subsequent delta updates.
	time.Sleep(holdTimeout * 3)
	if _, err := st.RefreshLease(); err != nil {
		t.Fatalf("RefreshLease() error: %v", err)
	}
	nextUpd, err := watchStream.Recv()
	if err != nil {
		t.Fatalf("WatchKeyTableUpdates.Recv() failed after cancelled GetKeyTable RPCs: %v", err)
	}
	if nextUpd.GetDelta() == nil && nextUpd.GetFullTable() == nil {
		t.Fatalf("unexpected empty KeyTableUpdate after RefreshLease: %+v", nextUpd)
	}
	if _, err := client.GetKeyTable(t.Context(), &rcnpb.SyncRequest{}); err != nil {
		t.Fatalf("subsequent healthy GetKeyTable() on shared connection failed: %v", err)
	}
}

func TestConnTrackingListenerSetsTCPUserTimeout(t *testing.T) {
	t.Parallel()
	if runtime.GOOS != "linux" {
		t.Skip("TCP_USER_TIMEOUT is only supported on Linux")
	}

	rawLis, err := net.Listen("tcp", "127.0.0.1:0")
	if err != nil {
		t.Fatalf("net.Listen() error: %v", err)
	}
	tracker := newConnTrackingListener(rawLis)
	t.Cleanup(func() { _ = tracker.Close() })

	acceptedCh := make(chan net.Conn, 1)
	go func() {
		c, acceptErr := tracker.Accept()
		if acceptErr == nil {
			acceptedCh <- c
		}
	}()

	clientConn, err := net.Dial("tcp", tracker.Addr().String())
	if err != nil {
		t.Fatalf("net.Dial() error: %v", err)
	}
	t.Cleanup(func() { _ = clientConn.Close() })

	var serverConn net.Conn
	select {
	case serverConn = <-acceptedCh:
	case <-time.After(2 * time.Second):
		t.Fatal("timed out waiting for Accept")
	}
	t.Cleanup(func() { _ = serverConn.Close() })

	if _, ok := serverConn.(*trackedConn); !ok {
		t.Fatalf("accepted conn type = %T, want *trackedConn", serverConn)
	}
	got, err := getTCPUserTimeout(serverConn)
	if err != nil {
		t.Fatalf("getTCPUserTimeout() error: %v", err)
	}
	if got != defaultTCPUserTimeout {
		t.Fatalf("TCP_USER_TIMEOUT = %v, want %v", got, defaultTCPUserTimeout)
	}
}

func TestRunShutdownUnblocksPreHandshakeTCPConn(t *testing.T) {
	t.Parallel()

	dir := t.TempDir()
	ca, err := auth.GenerateCA("coord-prehandshake-shutdown-ca", time.Hour)
	if err != nil {
		t.Fatalf("GenerateCA() error: %v", err)
	}
	certPEM, keyPEM, err := ca.IssueServerCert([]string{"localhost"}, []net.IP{net.IPv4(127, 0, 0, 1)}, time.Hour)
	if err != nil {
		t.Fatalf("IssueServerCert() error: %v", err)
	}
	certFile := filepath.Join(dir, "server.crt")
	keyFile := filepath.Join(dir, "server.key")
	for p, b := range map[string][]byte{certFile: certPEM, keyFile: keyPEM} {
		if err := os.WriteFile(p, b, 0o600); err != nil {
			t.Fatalf("os.WriteFile(%q) error: %v", p, err)
		}
	}

	ctx, cancel := context.WithCancel(t.Context())
	defer cancel()

	grpcReady := make(chan string, 1)
	logger := slog.New(slog.NewTextHandler(io.Discard, nil))
	cfg := config{
		listenAddr:              "127.0.0.1:0",
		stunListenAddr:          "",
		leaseTTL:                time.Hour,
		keyID:                   "coord-prehandshake-shutdown",
		maxIPsPerNode:           server.DefaultMaxAllocationsPerNode,
		grpcGracefulStopTimeout: 200 * time.Millisecond,
		tlsCert:                 certFile,
		tlsKey:                  keyFile,
		authMode:                authModeWGIP,
		grpcReady:               grpcReady,
	}

	errCh := make(chan error, 1)
	go func() {
		errCh <- run(ctx, logger, cfg)
	}()

	var grpcAddr string
	select {
	case grpcAddr = <-grpcReady:
	case runErr := <-errCh:
		t.Fatalf("run() exited before ready: %v", runErr)
	case <-time.After(5 * time.Second):
		t.Fatal("timed out waiting for coord startup")
	}

	// Hold a 0-byte raw TCP socket open without sending a TLS ClientHello so
	// gRPC's handleRawConn parks in pre-handshake waiting for ConnectionTimeout (10s).
	rawConn, err := net.Dial("tcp", grpcAddr)
	if err != nil {
		t.Fatalf("net.Dial(%q) error: %v", grpcAddr, err)
	}
	t.Cleanup(func() { _ = rawConn.Close() })

	// Give gRPC a brief moment to accept rawConn and enter handleRawConn.
	time.Sleep(50 * time.Millisecond)

	start := time.Now()
	cancel()
	select {
	case runErr := <-errCh:
		if runErr != nil {
			t.Fatalf("run() returned error on shutdown with stalled pre-handshake conn: %v", runErr)
		}
	case <-time.After(3 * time.Second):
		t.Fatal("run() hung on shutdown with 0-byte pre-handshake TCP socket (>3s)")
	}
	if elapsed := time.Since(start); elapsed >= 3*time.Second {
		t.Fatalf("shutdown took %v, want well below 10s ConnectionTimeout", elapsed)
	}

	// The stalled client socket must have been closed by connTracker.CloseAll().
	_ = rawConn.SetReadDeadline(time.Now().Add(2 * time.Second))
	buf := make([]byte, 1)
	_, readErr := rawConn.Read(buf)
	if readErr == nil {
		t.Fatal("raw pre-handshake TCP socket remained open after shutdown")
	}
	var netErr net.Error
	if errors.As(readErr, &netErr) && netErr.Timeout() {
		t.Fatalf("raw pre-handshake TCP socket timed out instead of closing: %v", readErr)
	}
}

func TestParseFlagsMaxConnsLimits(t *testing.T) {
	t.Parallel()

	defCfg, err := parseFlags(nil, io.Discard)
	if err != nil {
		t.Fatalf("parseFlags(defaults) error: %v", err)
	}
	if defCfg.maxConnsPerIP != defaultMaxConnsPerIP || defCfg.maxConnsGlobal != defaultMaxConnsGlobal {
		t.Fatalf("default limits = (perIP=%d, global=%d), want (%d, %d)",
			defCfg.maxConnsPerIP, defCfg.maxConnsGlobal, defaultMaxConnsPerIP, defaultMaxConnsGlobal)
	}

	customCfg, err := parseFlags([]string{"--max-conns-per-ip=16", "--max-conns-global=64"}, io.Discard)
	if err != nil {
		t.Fatalf("parseFlags(custom) error: %v", err)
	}
	if customCfg.maxConnsPerIP != 16 || customCfg.maxConnsGlobal != 64 {
		t.Fatalf("custom limits = (perIP=%d, global=%d), want (16, 64)",
			customCfg.maxConnsPerIP, customCfg.maxConnsGlobal)
	}

	equalCfg, err := parseFlags([]string{"--max-conns-per-ip=32", "--max-conns-global=32"}, io.Discard)
	if err != nil {
		t.Fatalf("parseFlags(equal) error: %v", err)
	}
	if equalCfg.maxConnsPerIP != 32 || equalCfg.maxConnsGlobal != 32 {
		t.Fatalf("equal limits = (perIP=%d, global=%d), want (32, 32)",
			equalCfg.maxConnsPerIP, equalCfg.maxConnsGlobal)
	}

	badCases := []struct {
		name string
		args []string
	}{
		{name: "zero_per_ip", args: []string{"--max-conns-per-ip=0"}},
		{name: "negative_per_ip", args: []string{"--max-conns-per-ip=-3"}},
		{name: "zero_global", args: []string{"--max-conns-global=0"}},
		{name: "negative_global", args: []string{"--max-conns-global=-10"}},
		{name: "per_ip_gt_global", args: []string{"--max-conns-per-ip=17", "--max-conns-global=16"}},
		{name: "per_ip_gt_default_global", args: []string{"--max-conns-per-ip=1024"}},
	}
	for _, tc := range badCases {
		t.Run(tc.name, func(t *testing.T) {
			t.Parallel()
			if _, err := parseFlags(tc.args, io.Discard); err == nil {
				t.Fatalf("parseFlags(%v) succeeded, want error", tc.args)
			}
		})
	}
}

func TestExtractPeerIPIPv6Slash64Bucketing(t *testing.T) {
	t.Parallel()

	a1 := &net.TCPAddr{IP: net.ParseIP("2001:db8:abcd:1234::1"), Port: 40001}
	a2 := &net.TCPAddr{IP: net.ParseIP("2001:db8:abcd:1234:dead:beef:cafe:2"), Port: 40002}
	b1 := &net.TCPAddr{IP: net.ParseIP("2001:db8:abcd:1235::1"), Port: 40003}
	loop6 := &net.TCPAddr{IP: net.ParseIP("::1"), Port: 40004}
	v4 := &net.TCPAddr{IP: net.ParseIP("198.51.100.42"), Port: 40005}
	v4Mapped := &net.TCPAddr{IP: net.ParseIP("::ffff:198.51.100.42"), Port: 40006}

	if got1, got2 := extractPeerIP(a1), extractPeerIP(a2); got1 != "2001:db8:abcd:1234::/64" || got1 != got2 {
		t.Fatalf("same /64 buckets = (%q, %q), want both %q", got1, got2, "2001:db8:abcd:1234::/64")
	}
	if gotB := extractPeerIP(b1); gotB != "2001:db8:abcd:1235::/64" {
		t.Fatalf("distinct /64 bucket = %q, want %q", gotB, "2001:db8:abcd:1235::/64")
	}
	if gotLoop := extractPeerIP(loop6); gotLoop != "::1" {
		t.Fatalf("IPv6 loopback bucket = %q, want %q", gotLoop, "::1")
	}
	if gotV4 := extractPeerIP(v4); gotV4 != "198.51.100.42" {
		t.Fatalf("IPv4 bucket = %q, want %q", gotV4, "198.51.100.42")
	}
	if gotMapped := extractPeerIP(v4Mapped); gotMapped != "198.51.100.42" {
		t.Fatalf("IPv4-mapped IPv6 bucket = %q, want %q", gotMapped, "198.51.100.42")
	}

	// Verify connTrackingListener enforces maxPerIP across distinct /128s in the
	// same /64 while allowing connections from a different /64.
	inner := &fakeListener{
		conns: make(chan net.Conn, 8),
		done:  make(chan struct{}),
	}
	tracker := newConnTrackingListenerWithLimits(inner, 2, 10)
	t.Cleanup(func() { _ = tracker.Close() })

	fc1 := &fakeConn{remote: &net.TCPAddr{IP: net.ParseIP("2001:db8:1:2::1"), Port: 50001}}
	fc2 := &fakeConn{remote: &net.TCPAddr{IP: net.ParseIP("2001:db8:1:2::2"), Port: 50002}}
	fc3SameSlash64 := &fakeConn{remote: &net.TCPAddr{IP: net.ParseIP("2001:db8:1:2:ffff::3"), Port: 50003}}
	fc4OtherSlash64 := &fakeConn{remote: &net.TCPAddr{IP: net.ParseIP("2001:db8:1:3::1"), Port: 50004}}
	inner.conns <- fc1
	inner.conns <- fc2
	inner.conns <- fc3SameSlash64
	inner.conns <- fc4OtherSlash64

	c1, err := tracker.Accept()
	if err != nil {
		t.Fatalf("Accept(1) error: %v", err)
	}
	defer func() { _ = c1.Close() }()
	c2, err := tracker.Accept()
	if err != nil {
		t.Fatalf("Accept(2) error: %v", err)
	}
	defer func() { _ = c2.Close() }()

	// Third Accept must reject fc3SameSlash64 (3rd /128 in the same /64) and
	// immediately return fc4OtherSlash64 (distinct /64).
	c3, err := tracker.Accept()
	if err != nil {
		t.Fatalf("Accept(3) error: %v", err)
	}
	defer func() { _ = c3.Close() }()

	if !fc3SameSlash64.closed.Load() {
		t.Fatal("3rd /128 in same IPv6 /64 was not immediately closed by per-IP limit")
	}
	if c3.RemoteAddr().String() != fc4OtherSlash64.remote.String() {
		t.Fatalf("Accept(3) returned %q, want %q", c3.RemoteAddr().String(), fc4OtherSlash64.remote.String())
	}
}

func parsePrometheusGaugeLine(t *testing.T, body, metricName string) int64 {
	t.Helper()
	prefix := metricName + " "
	for _, line := range strings.Split(body, "\n") {
		if strings.HasPrefix(line, prefix) {
			raw := strings.TrimSpace(strings.TrimPrefix(line, prefix))
			v, err := strconv.ParseInt(raw, 10, 64)
			if err != nil {
				t.Fatalf("parse %s value %q: %v", metricName, raw, err)
			}
			return v
		}
	}
	t.Fatalf("metric %q not found in body:\n%s", metricName, body)
	return 0
}

func TestParseFlagsMetricsListen(t *testing.T) {
	t.Parallel()

	defCfg, err := parseFlags(nil, io.Discard)
	if err != nil {
		t.Fatalf("parseFlags(nil) error: %v", err)
	}
	if defCfg.metricsListenAddr != "" {
		t.Fatalf("default metricsListenAddr = %q, want empty", defCfg.metricsListenAddr)
	}

	customCfg, err := parseFlags([]string{"--metrics-listen=127.0.0.1:9100"}, io.Discard)
	if err != nil {
		t.Fatalf("parseFlags(--metrics-listen) error: %v", err)
	}
	if customCfg.metricsListenAddr != "127.0.0.1:9100" {
		t.Fatalf("metricsListenAddr = %q, want %q", customCfg.metricsListenAddr, "127.0.0.1:9100")
	}
}

func TestRunWithMetricsEndpoint(t *testing.T) {
	t.Parallel()

	ctx, cancel := context.WithCancel(t.Context())
	defer cancel()

	metricsReady := make(chan string, 1)
	storeReady := make(chan store.Store, 1)
	logger := slog.New(slog.NewTextHandler(io.Discard, nil))
	cfg := config{
		listenAddr:        "127.0.0.1:0",
		stunListenAddr:    "",
		metricsListenAddr: "127.0.0.1:0",
		leaseTTL:          time.Hour,
		keyID:             "coord-metrics-test",
		maxIPsPerNode:     server.DefaultMaxAllocationsPerNode,
		authMode:          authModeWGIP,
		metricsReady:      metricsReady,
		storeReady:        storeReady,
	}

	errCh := make(chan error, 1)
	go func() {
		errCh <- run(ctx, logger, cfg)
	}()

	var (
		metricsAddr string
		st          store.Store
	)
	waitTimeout := time.After(5 * time.Second)
	for metricsAddr == "" || st == nil {
		select {
		case metricsAddr = <-metricsReady:
		case st = <-storeReady:
		case runErr := <-errCh:
			t.Fatalf("run() exited before ready: %v", runErr)
		case <-waitTimeout:
			t.Fatal("timed out waiting for coord metrics listener")
		}
	}

	client := &http.Client{
		Timeout:   3 * time.Second,
		Transport: &http.Transport{},
	}
	t.Cleanup(client.CloseIdleConnections)
	baseURL := "http://" + metricsAddr

	fetchMetrics := func() (int, http.Header, string) {
		t.Helper()
		resp, err := client.Get(baseURL + "/metrics")
		if err != nil {
			t.Fatalf("GET /metrics error: %v", err)
		}
		defer func() { _ = resp.Body.Close() }()
		raw, err := io.ReadAll(resp.Body)
		if err != nil {
			t.Fatalf("read GET /metrics body: %v", err)
		}
		return resp.StatusCode, resp.Header, string(raw)
	}

	// Initial standalone metrics snapshot.
	code, hdr, body := fetchMetrics()
	if code != http.StatusOK {
		t.Fatalf("GET /metrics status = %d, want %d; body=%q", code, http.StatusOK, body)
	}
	if got := hdr.Get("Content-Type"); got != metricsContentType {
		t.Errorf("Content-Type = %q, want %q", got, metricsContentType)
	}
	if got := hdr.Get("Cache-Control"); got != "no-store" {
		t.Errorf("Cache-Control = %q, want %q", got, "no-store")
	}
	if got := hdr.Get("X-Content-Type-Options"); got != "nosniff" {
		t.Errorf("X-Content-Type-Options = %q, want %q", got, "nosniff")
	}

	for _, want := range []string{
		"rcn_coord_up 1",
		"rcn_coord_epoch 0",
		"rcn_coord_peers_total 0",
		"rcn_coord_raft_enabled 0",
		"rcn_coord_raft_is_leader 1",
		"rcn_coord_raft_term 0",
		"rcn_coord_raft_last_applied 0",
		"rcn_coord_full_syncs_served_total 0",
		"rcn_coord_deltas_served_total 0",
		"rcn_coord_full_sync_backpressure_drops_total 0",
	} {
		if !strings.Contains(body, want+"\n") {
			t.Errorf("GET /metrics missing %q in:\n%s", want, body)
		}
	}
	nowUnix := time.Now().Unix()
	leaseExp := parsePrometheusGaugeLine(t, body, "rcn_coord_lease_expires_unix")
	if leaseExp <= nowUnix || leaseExp > nowUnix+int64(2*time.Hour/time.Second) {
		t.Errorf("rcn_coord_lease_expires_unix = %d, want in (%d, %d]", leaseExp, nowUnix, nowUnix+7200)
	}

	// Enroll two peers and verify epoch and peer count update.
	var key1, key2 [keytable.WGKeySize]byte
	key1[0] = 0x11
	key2[0] = 0x22
	if _, err := st.EnrollNode(1, key1, keytable.IPv4(10, 253, 50, 1), nil, "us-east"); err != nil {
		t.Fatalf("EnrollNode(1) error: %v", err)
	}
	if _, err := st.EnrollNode(2, key2, keytable.IPv4(10, 253, 50, 2), nil, "us-west"); err != nil {
		t.Fatalf("EnrollNode(2) error: %v", err)
	}
	code, _, body = fetchMetrics()
	if code != http.StatusOK {
		t.Fatalf("GET /metrics (after enroll) status = %d, want 200", code)
	}
	for _, want := range []string{"rcn_coord_epoch 2", "rcn_coord_peers_total 2"} {
		if !strings.Contains(body, want+"\n") {
			t.Errorf("GET /metrics (after enroll) missing %q in:\n%s", want, body)
		}
	}

	// HEAD /metrics returns 200 with empty body.
	headResp, err := client.Head(baseURL + "/metrics")
	if err != nil {
		t.Fatalf("HEAD /metrics error: %v", err)
	}
	headBody, _ := io.ReadAll(headResp.Body)
	_ = headResp.Body.Close()
	if headResp.StatusCode != http.StatusOK || len(headBody) != 0 {
		t.Errorf("HEAD /metrics = (code=%d, bodyLen=%d), want (200, 0)", headResp.StatusCode, len(headBody))
	}

	// POST /metrics returns 405 Method Not Allowed.
	postResp, err := client.Post(baseURL+"/metrics", "text/plain", nil)
	if err != nil {
		t.Fatalf("POST /metrics error: %v", err)
	}
	_, _ = io.Copy(io.Discard, postResp.Body)
	_ = postResp.Body.Close()
	if postResp.StatusCode != http.StatusMethodNotAllowed {
		t.Errorf("POST /metrics status = %d, want %d", postResp.StatusCode, http.StatusMethodNotAllowed)
	}
	if allow := postResp.Header.Get("Allow"); allow != "GET, HEAD" {
		t.Errorf("POST /metrics Allow = %q, want %q", allow, "GET, HEAD")
	}

	// GET /other returns 404 Not Found.
	otherResp, err := client.Get(baseURL + "/other")
	if err != nil {
		t.Fatalf("GET /other error: %v", err)
	}
	_, _ = io.Copy(io.Discard, otherResp.Body)
	_ = otherResp.Body.Close()
	if otherResp.StatusCode != http.StatusNotFound {
		t.Errorf("GET /other status = %d, want %d", otherResp.StatusCode, http.StatusNotFound)
	}

	client.CloseIdleConnections()

	// Clean shutdown on context cancellation.
	cancel()
	select {
	case runErr := <-errCh:
		if runErr != nil {
			t.Fatalf("run() returned error on graceful shutdown: %v", runErr)
		}
	case <-time.After(5 * time.Second):
		t.Fatal("run() did not shut down within 5s")
	}
}

func TestRunWithMetricsEndpointRaftMode(t *testing.T) {
	t.Parallel()

	ctx, cancel := context.WithCancel(t.Context())
	defer cancel()

	dir := t.TempDir()
	metricsReady := make(chan string, 1)
	storeReady := make(chan store.Store, 1)
	logger := slog.New(slog.NewTextHandler(io.Discard, nil))
	cfg := config{
		listenAddr:        "127.0.0.1:0",
		stunListenAddr:    "",
		metricsListenAddr: "127.0.0.1:0",
		dbPath:            filepath.Join(dir, "coord.db"),
		leaseTTL:          time.Hour,
		keyID:             "coord-raft-metrics-test",
		maxIPsPerNode:     server.DefaultMaxAllocationsPerNode,
		authMode:          authModeWGIP,
		raftID:            1,
		raftListen:        "127.0.0.1:0",
		raftPeers:         "1=http://127.0.0.1:19445",
		raftWALPath:       filepath.Join(dir, "raft-wal.db"),
		metricsReady:      metricsReady,
		storeReady:        storeReady,
	}

	errCh := make(chan error, 1)
	go func() {
		errCh <- run(ctx, logger, cfg)
	}()

	var (
		metricsAddr string
		st          store.Store
	)
	waitTimeout := time.After(5 * time.Second)
	for metricsAddr == "" || st == nil {
		select {
		case metricsAddr = <-metricsReady:
		case st = <-storeReady:
		case runErr := <-errCh:
			t.Fatalf("run() exited before ready: %v", runErr)
		case <-waitTimeout:
			t.Fatal("timed out waiting for raft coord startup")
		}
	}

	rs, ok := st.(*raft.RaftStore)
	if !ok {
		t.Fatalf("store type = %T, want *raft.RaftStore", st)
	}
	deadline := time.Now().Add(5 * time.Second)
	for rs.Node().Status().Role != raft.RoleLeader && time.Now().Before(deadline) {
		time.Sleep(10 * time.Millisecond)
	}
	if rs.Node().Status().Role != raft.RoleLeader {
		t.Fatalf("single-node Raft did not elect leader: status=%+v", rs.Node().Status())
	}

	var key1 [keytable.WGKeySize]byte
	key1[0] = 0x33
	if _, err := st.EnrollNode(1, key1, keytable.IPv4(10, 253, 51, 1), nil, "us-east"); err != nil {
		t.Fatalf("EnrollNode(1) via Raft error: %v", err)
	}

	client := &http.Client{
		Timeout:   3 * time.Second,
		Transport: &http.Transport{},
	}
	t.Cleanup(client.CloseIdleConnections)
	resp, err := client.Get("http://" + metricsAddr + "/metrics")
	if err != nil {
		t.Fatalf("GET /metrics error: %v", err)
	}
	raw, err := io.ReadAll(resp.Body)
	_ = resp.Body.Close()
	if err != nil {
		t.Fatalf("read /metrics body: %v", err)
	}
	if resp.StatusCode != http.StatusOK {
		t.Fatalf("GET /metrics status = %d, want 200", resp.StatusCode)
	}
	body := string(raw)
	for _, want := range []string{
		"rcn_coord_up 1",
		"rcn_coord_epoch 1",
		"rcn_coord_peers_total 1",
		"rcn_coord_raft_enabled 1",
		"rcn_coord_raft_is_leader 1",
	} {
		if !strings.Contains(body, want+"\n") {
			t.Errorf("GET /metrics (raft) missing %q in:\n%s", want, body)
		}
	}
	if term := parsePrometheusGaugeLine(t, body, "rcn_coord_raft_term"); term < 1 {
		t.Errorf("rcn_coord_raft_term = %d, want >= 1", term)
	}
	if applied := parsePrometheusGaugeLine(t, body, "rcn_coord_raft_last_applied"); applied < 1 {
		t.Errorf("rcn_coord_raft_last_applied = %d, want >= 1", applied)
	}

	cancel()
	select {
	case runErr := <-errCh:
		if runErr != nil {
			t.Fatalf("run() returned error on graceful shutdown: %v", runErr)
		}
	case <-time.After(5 * time.Second):
		t.Fatal("run() did not shut down within 5s")
	}
}
