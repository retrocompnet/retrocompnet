package main

import (
	"bytes"
	"context"
	"crypto/ecdsa"
	"crypto/elliptic"
	"crypto/rand"
	"crypto/tls"
	"crypto/x509"
	"crypto/x509/pkix"
	"encoding/pem"
	"errors"
	"io"
	"log/slog"
	"math/big"
	"net"
	"net/http"
	"os"
	"path/filepath"
	"strings"
	"testing"
	"time"

	"google.golang.org/grpc"
	"google.golang.org/grpc/credentials"

	"retrocomp.network/coord/server"
	"retrocomp.network/coord/store"
	"retrocomp.network/coord/stun"
	"retrocomp.network/pkg/keytable"
	"retrocomp.network/relay"
)

func testWGKey(seed byte) [keytable.WGKeySize]byte {
	var k [keytable.WGKeySize]byte
	for i := range k {
		k[i] = seed + byte(i*7+1)
	}
	k[keytable.WGKeySize-1] &= 0x7f
	return k
}

func generateTestTLS13Material(t *testing.T, dir, dnsName string) (caPath string, serverCert tls.Certificate) {
	t.Helper()

	caKey, err := ecdsa.GenerateKey(elliptic.P256(), rand.Reader)
	if err != nil {
		t.Fatalf("generate CA key: %v", err)
	}
	now := time.Now().UTC()
	caTmpl := &x509.Certificate{
		SerialNumber:          big.NewInt(1),
		Subject:               pkix.Name{CommonName: "rcn-test-ca"},
		NotBefore:             now.Add(-time.Hour),
		NotAfter:              now.Add(24 * time.Hour),
		KeyUsage:              x509.KeyUsageCertSign | x509.KeyUsageCRLSign,
		BasicConstraintsValid: true,
		IsCA:                  true,
	}
	caDER, err := x509.CreateCertificate(rand.Reader, caTmpl, caTmpl, &caKey.PublicKey, caKey)
	if err != nil {
		t.Fatalf("create CA cert: %v", err)
	}
	caCert, err := x509.ParseCertificate(caDER)
	if err != nil {
		t.Fatalf("parse CA cert: %v", err)
	}
	caPEM := pem.EncodeToMemory(&pem.Block{Type: "CERTIFICATE", Bytes: caDER})
	caPath = filepath.Join(dir, "ca.crt")
	if err := os.WriteFile(caPath, caPEM, 0o600); err != nil {
		t.Fatalf("write CA cert: %v", err)
	}

	srvKey, err := ecdsa.GenerateKey(elliptic.P256(), rand.Reader)
	if err != nil {
		t.Fatalf("generate server key: %v", err)
	}
	srvTmpl := &x509.Certificate{
		SerialNumber: big.NewInt(2),
		Subject:      pkix.Name{CommonName: dnsName},
		NotBefore:    now.Add(-time.Hour),
		NotAfter:     now.Add(24 * time.Hour),
		KeyUsage:     x509.KeyUsageDigitalSignature,
		ExtKeyUsage:  []x509.ExtKeyUsage{x509.ExtKeyUsageServerAuth},
		DNSNames:     []string{dnsName},
		IPAddresses:  []net.IP{net.IPv4(127, 0, 0, 1)},
	}
	srvDER, err := x509.CreateCertificate(rand.Reader, srvTmpl, caCert, &srvKey.PublicKey, caKey)
	if err != nil {
		t.Fatalf("create server cert: %v", err)
	}
	srvKeyDER, err := x509.MarshalECPrivateKey(srvKey)
	if err != nil {
		t.Fatalf("marshal server key: %v", err)
	}
	srvCertPEM := pem.EncodeToMemory(&pem.Block{Type: "CERTIFICATE", Bytes: srvDER})
	srvKeyPEM := pem.EncodeToMemory(&pem.Block{Type: "EC PRIVATE KEY", Bytes: srvKeyDER})
	serverCert, err = tls.X509KeyPair(srvCertPEM, srvKeyPEM)
	if err != nil {
		t.Fatalf("load server X509KeyPair: %v", err)
	}
	return caPath, serverCert
}

func TestParseFlags(t *testing.T) {
	t.Parallel()

	validTests := []struct {
		name string
		args []string
		want config
	}{
		{
			name: "defaults",
			args: nil,
			want: config{
				listenAddr:     ":51820",
				stunListenAddr: ":3478",
				peerTTL:        relay.DefaultPeerTTL,
				maxPeers:       relay.DefaultMaxPeers,
			},
		},
		{
			name: "coord_tls_flags",
			args: []string{
				"--listen", "127.0.0.1:51821",
				"--stun-listen", "",
				"--metrics-listen", "127.0.0.1:9101",
				"--coord-addr", "coord.example:9443",
				"--coord-pub-file", "/etc/rcn/coord-pub.json",
				"--coord-tls-ca", "/etc/rcn-tls/ca.crt",
				"--coord-tls-server-name", "coord.example",
				"--peer-ttl", "2m",
				"--max-peers", "256",
			},
			want: config{
				listenAddr:         "127.0.0.1:51821",
				stunListenAddr:     "",
				metricsListenAddr:  "127.0.0.1:9101",
				coordAddr:          "coord.example:9443",
				coordPubFile:       "/etc/rcn/coord-pub.json",
				coordTLSCA:         "/etc/rcn-tls/ca.crt",
				coordTLSServerName: "coord.example",
				peerTTL:            2 * time.Minute,
				maxPeers:           256,
			},
		},
		{
			name: "bool_flags",
			args: []string{
				"--allow-unauthenticated-peers",
				"--coord-insecure=true",
			},
			want: config{
				listenAddr:                ":51820",
				stunListenAddr:            ":3478",
				allowUnauthenticatedPeers: true,
				coordInsecure:             true,
				peerTTL:                   relay.DefaultPeerTTL,
				maxPeers:                  relay.DefaultMaxPeers,
			},
		},
	}

	for _, tc := range validTests {
		t.Run(tc.name, func(t *testing.T) {
			t.Parallel()
			got, err := parseFlags(tc.args)
			if err != nil {
				t.Fatalf("parseFlags(%q) error = %v, want nil", tc.args, err)
			}
			if got != tc.want {
				t.Errorf("parseFlags(%q) = %+v, want %+v", tc.args, got, tc.want)
			}
		})
	}

	invalidTests := []struct {
		name           string
		args           []string
		wantErrContain []string
	}{
		{
			name: "positional_before_coord_tls_ca",
			args: []string{
				"--coord-addr", "coord.example:9443",
				"--coord-pub-file", "/etc/rcn/coord-pub.json",
				"unexpected-token",
				"--coord-tls-ca", "/etc/rcn-tls/ca.crt",
			},
			wantErrContain: []string{"unexpected-token", "--coord-tls-ca"},
		},
		{
			name: "value_flag_swallows_next_flag",
			args: []string{
				"--coord-addr",
				"--coord-pub-file", "/etc/rcn/coord-pub.json",
				"--coord-tls-ca", "/etc/rcn-tls/ca.crt",
			},
			wantErrContain: []string{"/etc/rcn/coord-pub.json", "--coord-tls-ca"},
		},
		{
			name: "bool_flag_space_value_before_coord_tls_ca",
			args: []string{
				"--coord-insecure", "false",
				"--coord-tls-ca", "/etc/rcn-tls/ca.crt",
			},
			wantErrContain: []string{"false", "--coord-tls-ca"},
		},
		{
			name: "double_dash_before_coord_tls_ca",
			args: []string{
				"--coord-addr", "coord.example:9443",
				"--",
				"--coord-tls-ca", "/etc/rcn-tls/ca.crt",
			},
			wantErrContain: []string{"--coord-tls-ca"},
		},
		{
			name: "empty_positional_token_before_coord_tls_ca",
			args: []string{
				"",
				"--coord-tls-ca", "/etc/rcn-tls/ca.crt",
			},
			wantErrContain: []string{`""`, "--coord-tls-ca"},
		},
		{
			name:           "trailing_positional_argument",
			args:           []string{"--allow-unauthenticated-peers", "extra-arg"},
			wantErrContain: []string{"extra-arg"},
		},
		{
			name: "unknown_flag",
			args: []string{"--no-such-flag"},
		},
		{
			name: "invalid_duration",
			args: []string{"--peer-ttl=notaduration"},
		},
	}

	for _, tc := range invalidTests {
		t.Run(tc.name, func(t *testing.T) {
			t.Parallel()
			got, err := parseFlags(tc.args)
			if err == nil {
				t.Fatalf("parseFlags(%q) = %+v, nil; want error", tc.args, got)
			}
			for _, sub := range tc.wantErrContain {
				if !strings.Contains(err.Error(), sub) {
					t.Errorf("parseFlags(%q) error = %q, want substring %q", tc.args, err.Error(), sub)
				}
			}
		})
	}
}

func TestValidateConfig(t *testing.T) {
	t.Parallel()

	base := config{
		listenAddr:                "127.0.0.1:0",
		stunListenAddr:            "127.0.0.1:0",
		allowUnauthenticatedPeers: true,
		peerTTL:                   relay.DefaultPeerTTL,
		maxPeers:                  relay.DefaultMaxPeers,
	}

	tests := []struct {
		name    string
		mutate  func(*config)
		wantErr bool
	}{
		{
			name:   "valid_allow_unauthenticated_peers",
			mutate: func(*config) {},
		},
		{
			name: "valid_without_stun",
			mutate: func(c *config) {
				c.stunListenAddr = ""
			},
		},
		{
			name: "valid_with_coord_allowlist",
			mutate: func(c *config) {
				c.allowUnauthenticatedPeers = false
				c.coordAddr = "127.0.0.1:9443"
				c.coordPubFile = "/etc/rcn/coord-pub.json"
			},
		},
		{
			name: "valid_with_coord_tls_ca_and_sni",
			mutate: func(c *config) {
				c.allowUnauthenticatedPeers = false
				c.coordAddr = "coord-public.rcn.svc.cluster.local:9443"
				c.coordPubFile = "/etc/rcn/coord-pub.json"
				c.coordTLSCA = "/etc/rcn-tls/ca.crt"
				c.coordTLSServerName = "coord-public.rcn.svc.cluster.local"
			},
		},
		{
			name: "valid_with_coord_insecure",
			mutate: func(c *config) {
				c.allowUnauthenticatedPeers = false
				c.coordAddr = "127.0.0.1:9443"
				c.coordPubFile = "/etc/rcn/coord-pub.json"
				c.coordInsecure = true
			},
		},
		{
			name: "missing_coord_without_allow_unauthenticated_peers",
			mutate: func(c *config) {
				c.allowUnauthenticatedPeers = false
			},
			wantErr: true,
		},
		{
			name: "allow_unauthenticated_peers_with_coord",
			mutate: func(c *config) {
				c.allowUnauthenticatedPeers = true
				c.coordAddr = "127.0.0.1:9443"
				c.coordPubFile = "/etc/rcn/coord-pub.json"
			},
			wantErr: true,
		},
		{
			name: "empty_listen_addr",
			mutate: func(c *config) {
				c.listenAddr = ""
			},
			wantErr: true,
		},
		{
			name: "non_positive_peer_ttl",
			mutate: func(c *config) {
				c.peerTTL = 0
			},
			wantErr: true,
		},
		{
			name: "non_positive_max_peers",
			mutate: func(c *config) {
				c.maxPeers = 0
			},
			wantErr: true,
		},
		{
			name: "coord_addr_without_pub_file",
			mutate: func(c *config) {
				c.allowUnauthenticatedPeers = false
				c.coordAddr = "127.0.0.1:9443"
			},
			wantErr: true,
		},
		{
			name: "coord_pub_file_without_addr",
			mutate: func(c *config) {
				c.allowUnauthenticatedPeers = false
				c.coordPubFile = "/etc/rcn/coord-pub.json"
			},
			wantErr: true,
		},
		{
			name: "coord_insecure_with_tls_ca",
			mutate: func(c *config) {
				c.allowUnauthenticatedPeers = false
				c.coordAddr = "127.0.0.1:9443"
				c.coordPubFile = "/etc/rcn/coord-pub.json"
				c.coordInsecure = true
				c.coordTLSCA = "/etc/rcn-tls/ca.crt"
			},
			wantErr: true,
		},
		{
			name: "coord_insecure_with_tls_server_name",
			mutate: func(c *config) {
				c.allowUnauthenticatedPeers = false
				c.coordAddr = "127.0.0.1:9443"
				c.coordPubFile = "/etc/rcn/coord-pub.json"
				c.coordInsecure = true
				c.coordTLSServerName = "coord-public.rcn.svc.cluster.local"
			},
			wantErr: true,
		},
		{
			name: "coord_tls_ca_without_coord_addr",
			mutate: func(c *config) {
				c.coordTLSCA = "/etc/rcn-tls/ca.crt"
			},
			wantErr: true,
		},
		{
			name: "coord_insecure_without_coord_addr",
			mutate: func(c *config) {
				c.coordInsecure = true
			},
			wantErr: true,
		},
	}

	for _, tc := range tests {
		t.Run(tc.name, func(t *testing.T) {
			t.Parallel()
			cfg := base
			tc.mutate(&cfg)
			err := validateConfig(cfg)
			if (err != nil) != tc.wantErr {
				t.Fatalf("validateConfig(%s) error = %v, wantErr %v", tc.name, err, tc.wantErr)
			}
		})
	}
}

func TestCoordTransportCredentials(t *testing.T) {
	t.Parallel()

	dir := t.TempDir()
	badPEMPath := filepath.Join(dir, "bad.crt")
	if err := os.WriteFile(badPEMPath, []byte("not-a-pem-cert"), 0o600); err != nil {
		t.Fatalf("write bad PEM: %v", err)
	}
	caPath, _ := generateTestTLS13Material(t, dir, "coord-public.rcn.svc.cluster.local")

	if creds, err := coordTransportCredentials(config{coordInsecure: true}); err != nil || creds.Info().SecurityProtocol != "insecure" {
		t.Fatalf("coordTransportCredentials(insecure) = (%v, %v), want insecure creds", creds, err)
	}
	if creds, err := coordTransportCredentials(config{}); err != nil || creds.Info().SecurityProtocol != "tls" {
		t.Fatalf("coordTransportCredentials(default TLS 1.3) = (%v, %v), want tls creds", creds, err)
	}
	if creds, err := coordTransportCredentials(config{
		coordTLSCA:         caPath,
		coordTLSServerName: "coord-public.rcn.svc.cluster.local",
	}); err != nil || creds.Info().SecurityProtocol != "tls" {
		t.Fatalf("coordTransportCredentials(custom CA) = (%v, %v), want tls creds", creds, err)
	}
	if _, err := coordTransportCredentials(config{coordTLSCA: filepath.Join(dir, "missing.crt")}); err == nil {
		t.Error("coordTransportCredentials(missing CA) = nil error, want error")
	}
	if _, err := coordTransportCredentials(config{coordTLSCA: badPEMPath}); err == nil {
		t.Error("coordTransportCredentials(invalid PEM) = nil error, want error")
	}
}

type noopAuth struct{}

func (noopAuth) AuthenticateNode(context.Context) (uint64, error) {
	return 0, errors.New("unauthenticated")
}

func runLiveCoordAllowlistSyncTest(t *testing.T, useTLS bool) {
	t.Helper()

	dir := t.TempDir()
	signer, err := keytable.GenerateSignerV1("relay-cmd-test-v1")
	if err != nil {
		t.Fatalf("GenerateSignerV1() error: %v", err)
	}
	pubPath := filepath.Join(dir, "coord-pub.json")
	if err := keytable.SavePublicKeyV1(pubPath, signer.PublicKeyV1()); err != nil {
		t.Fatalf("SavePublicKeyV1() error: %v", err)
	}
	st, err := store.NewMemoryStore(signer, time.Hour, time.Now)
	if err != nil {
		t.Fatalf("NewMemoryStore() error: %v", err)
	}
	t.Cleanup(func() {
		if closeErr := st.Close(); closeErr != nil {
			t.Errorf("store.Close() error: %v", closeErr)
		}
	})

	keyA := testWGKey(11)
	keyB := testWGKey(22)
	keyUnauth := testWGKey(99)
	if _, err := st.EnrollNode(1, keyA, keytable.IPv4(10, 253, 0, 1), nil, "us-west"); err != nil {
		t.Fatalf("EnrollNode(A) error: %v", err)
	}
	if _, err := st.EnrollNode(2, keyB, keytable.IPv4(10, 253, 0, 2), nil, "us-west"); err != nil {
		t.Fatalf("EnrollNode(B) error: %v", err)
	}

	coordSrv, err := server.New(st, noopAuth{})
	if err != nil {
		t.Fatalf("server.New() error: %v", err)
	}

	lis, err := net.Listen("tcp", "127.0.0.1:0")
	if err != nil {
		t.Fatalf("net.Listen() error: %v", err)
	}

	var serverOpts []grpc.ServerOption
	var caPath string
	const serverName = "coord-public.rcn.svc.cluster.local"
	if useTLS {
		var srvCert tls.Certificate
		caPath, srvCert = generateTestTLS13Material(t, dir, serverName)
		serverOpts = append(serverOpts, grpc.Creds(credentials.NewTLS(&tls.Config{
			Certificates: []tls.Certificate{srvCert},
			MinVersion:   tls.VersionTLS13,
		})))
	}
	grpcSrv := grpc.NewServer(serverOpts...)
	coordSrv.Register(grpcSrv)
	serveDone := make(chan struct{})
	go func() {
		defer close(serveDone)
		if serveErr := grpcSrv.Serve(lis); serveErr != nil && !errors.Is(serveErr, grpc.ErrServerStopped) {
			return
		}
	}()
	t.Cleanup(func() {
		grpcSrv.Stop()
		if closeErr := lis.Close(); closeErr != nil && !errors.Is(closeErr, net.ErrClosed) {
			t.Errorf("lis.Close() error: %v", closeErr)
		}
		<-serveDone
	})

	ctx, cancel := context.WithCancel(t.Context())
	defer cancel()
	logger := slog.New(slog.NewTextHandler(io.Discard, nil))

	relayAddrCh := make(chan string, 1)
	serverCh := make(chan *relay.Server, 1)
	filterCh := make(chan *relay.KeyTableFilter, 1)
	cfg := config{
		listenAddr:     "127.0.0.1:0",
		stunListenAddr: "",
		coordAddr:      lis.Addr().String(),
		coordPubFile:   pubPath,
		peerTTL:        relay.DefaultPeerTTL,
		maxPeers:       100,
		relayAddrReady: relayAddrCh,
		serverReady:    serverCh,
		filterReady:    filterCh,
	}
	if useTLS {
		cfg.coordTLSCA = caPath
		cfg.coordTLSServerName = serverName
	} else {
		cfg.coordInsecure = true
	}

	errCh := make(chan error, 1)
	go func() {
		errCh <- run(ctx, logger, cfg)
	}()

	waitCtx, waitCancel := context.WithTimeout(ctx, 5*time.Second)
	defer waitCancel()

	var relayAddr string
	var relaySrv *relay.Server
	var filter *relay.KeyTableFilter
	for relayAddr == "" || relaySrv == nil || filter == nil {
		select {
		case relayAddr = <-relayAddrCh:
		case relaySrv = <-serverCh:
		case filter = <-filterCh:
		case err := <-errCh:
			t.Fatalf("run() exited before ready: %v", err)
		case <-waitCtx.Done():
			t.Fatal("timed out waiting for relay startup hooks")
		}
	}

	// Prove coord was actually contacted and epoch 2 synced to the allowlist.
	if err := filter.WaitForEpoch(waitCtx, 2); err != nil {
		t.Fatalf("filter.WaitForEpoch(2) error: %v", err)
	}

	// Unauthorized peer UDP REGISTER must be dropped and not registered.
	clientUnauth, err := relay.Dial(relayAddr, keyUnauth)
	if err != nil {
		t.Fatalf("relay.Dial(unauth) error: %v", err)
	}
	t.Cleanup(func() {
		if closeErr := clientUnauth.Close(); closeErr != nil {
			t.Errorf("clientUnauth.Close() error: %v", closeErr)
		}
	})
	if err := clientUnauth.Register(); err != nil {
		t.Fatalf("clientUnauth.Register() error: %v", err)
	}
	deadline := time.Now().Add(3 * time.Second)
	for relaySrv.Stats().DroppedUnauthorized == 0 && time.Now().Before(deadline) {
		time.Sleep(5 * time.Millisecond)
	}
	if got := relaySrv.Stats().DroppedUnauthorized; got == 0 {
		t.Fatal("expected unauthorized REGISTER to increment DroppedUnauthorized")
	}
	if got := relaySrv.ActivePeers(); got != 0 {
		t.Fatalf("ActivePeers() after unauthorized REGISTER = %d, want 0", got)
	}

	// Enrolled peers UDP REGISTER must succeed and forward traffic verbatim.
	clientA, err := relay.Dial(relayAddr, keyA)
	if err != nil {
		t.Fatalf("relay.Dial(A) error: %v", err)
	}
	t.Cleanup(func() {
		if closeErr := clientA.Close(); closeErr != nil {
			t.Errorf("clientA.Close() error: %v", closeErr)
		}
	})
	clientB, err := relay.Dial(relayAddr, keyB)
	if err != nil {
		t.Fatalf("relay.Dial(B) error: %v", err)
	}
	t.Cleanup(func() {
		if closeErr := clientB.Close(); closeErr != nil {
			t.Errorf("clientB.Close() error: %v", closeErr)
		}
	})
	if err := clientA.Register(); err != nil {
		t.Fatalf("clientA.Register() error: %v", err)
	}
	if err := clientB.Register(); err != nil {
		t.Fatalf("clientB.Register() error: %v", err)
	}

	deadline = time.Now().Add(3 * time.Second)
	for relaySrv.ActivePeers() < 2 && time.Now().Before(deadline) {
		time.Sleep(5 * time.Millisecond)
	}
	if got := relaySrv.ActivePeers(); got != 2 {
		t.Fatalf("ActivePeers() after enrolled REGISTERs = %d, want 2", got)
	}

	payload := []byte("live-allowlist-synced-payload")
	if err := clientA.Forward(keyB, payload); err != nil {
		t.Fatalf("clientA.Forward() error: %v", err)
	}
	gotSender, gotPayload, err := clientB.ReadPacket(waitCtx)
	if err != nil {
		t.Fatalf("clientB.ReadPacket() error: %v", err)
	}
	if gotSender != keyA || !bytes.Equal(gotPayload, payload) {
		t.Fatalf("clientB.ReadPacket() = (senderMatch=%v, payload=%q), want (true, %q)",
			gotSender == keyA, gotPayload, payload)
	}

	cancel()

	select {
	case err := <-errCh:
		if err != nil {
			t.Fatalf("run() with coord allowlist returned error: %v", err)
		}
	case <-time.After(5 * time.Second):
		t.Fatal("run() with coord allowlist did not shut down within 5s")
	}
}

func TestRunGracefulShutdown(t *testing.T) {
	t.Parallel()

	t.Run("relay_and_embedded_stun", func(t *testing.T) {
		t.Parallel()

		ctx, cancel := context.WithCancel(t.Context())
		defer cancel()
		logger := slog.New(slog.NewTextHandler(io.Discard, nil))

		relayAddrCh := make(chan string, 1)
		stunAddrCh := make(chan string, 1)
		serverCh := make(chan *relay.Server, 1)
		cfg := config{
			listenAddr:                "127.0.0.1:0",
			stunListenAddr:            "127.0.0.1:0",
			allowUnauthenticatedPeers: true,
			peerTTL:                   relay.DefaultPeerTTL,
			maxPeers:                  relay.DefaultMaxPeers,
			relayAddrReady:            relayAddrCh,
			stunReady:                 stunAddrCh,
			serverReady:               serverCh,
		}

		errCh := make(chan error, 1)
		go func() {
			errCh <- run(ctx, logger, cfg)
		}()

		waitCtx, waitCancel := context.WithTimeout(ctx, 5*time.Second)
		defer waitCancel()

		var (
			relayAddr string
			stunAddr  string
			relaySrv  *relay.Server
		)
		for relayAddr == "" || stunAddr == "" || relaySrv == nil {
			select {
			case relayAddr = <-relayAddrCh:
			case stunAddr = <-stunAddrCh:
			case relaySrv = <-serverCh:
			case err := <-errCh:
				t.Fatalf("run() exited before ready: %v", err)
			case <-waitCtx.Done():
				t.Fatal("timed out waiting for relay and embedded STUN listeners")
			}
		}

		// Send a real UDP relay REGISTER packet and confirm ActivePeers + stats.
		client, err := relay.Dial(relayAddr, testWGKey(42))
		if err != nil {
			t.Fatalf("relay.Dial(%q) error: %v", relayAddr, err)
		}
		t.Cleanup(func() {
			if closeErr := client.Close(); closeErr != nil {
				t.Errorf("client.Close() error: %v", closeErr)
			}
		})
		if err := client.Register(); err != nil {
			t.Fatalf("client.Register() error: %v", err)
		}
		deadline := time.Now().Add(3 * time.Second)
		for (relaySrv.ActivePeers() == 0 || relaySrv.Stats().RegisteredPackets == 0) && time.Now().Before(deadline) {
			time.Sleep(5 * time.Millisecond)
		}
		if got := relaySrv.ActivePeers(); got != 1 {
			t.Fatalf("ActivePeers() after REGISTER = %d, want 1", got)
		}
		if got := relaySrv.Stats().RegisteredPackets; got < 1 {
			t.Fatalf("Stats().RegisteredPackets = %d, want >= 1", got)
		}

		// Send a real STUN Binding Request to the embedded STUN port and verify
		// the XOR-MAPPED-ADDRESS matches the client's bound UDP IP:port.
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
	})

	t.Run("with_live_coord_allowlist_sync", func(t *testing.T) {
		t.Parallel()
		runLiveCoordAllowlistSyncTest(t, false)
	})

	t.Run("with_live_coord_allowlist_sync_tls13", func(t *testing.T) {
		t.Parallel()
		runLiveCoordAllowlistSyncTest(t, true)
	})
}

func TestRunWithMetricsEndpoint(t *testing.T) {
	t.Parallel()

	dir := t.TempDir()
	signer, err := keytable.GenerateSignerV1("relay-metrics-test-v1")
	if err != nil {
		t.Fatalf("GenerateSignerV1() error: %v", err)
	}
	pubPath := filepath.Join(dir, "coord-pub.json")
	if err := keytable.SavePublicKeyV1(pubPath, signer.PublicKeyV1()); err != nil {
		t.Fatalf("SavePublicKeyV1() error: %v", err)
	}
	st, err := store.NewMemoryStore(signer, time.Hour, time.Now)
	if err != nil {
		t.Fatalf("NewMemoryStore() error: %v", err)
	}
	t.Cleanup(func() {
		if closeErr := st.Close(); closeErr != nil {
			t.Errorf("store.Close() error: %v", closeErr)
		}
	})

	keyA := testWGKey(31)
	keyB := testWGKey(32)
	keyUnauth := testWGKey(88)
	if _, err := st.EnrollNode(1, keyA, keytable.IPv4(10, 253, 10, 1), nil, "us-west"); err != nil {
		t.Fatalf("EnrollNode(A) error: %v", err)
	}
	if _, err := st.EnrollNode(2, keyB, keytable.IPv4(10, 253, 10, 2), nil, "us-west"); err != nil {
		t.Fatalf("EnrollNode(B) error: %v", err)
	}

	coordSrv, err := server.New(st, noopAuth{})
	if err != nil {
		t.Fatalf("server.New() error: %v", err)
	}
	lis, err := net.Listen("tcp", "127.0.0.1:0")
	if err != nil {
		t.Fatalf("net.Listen() error: %v", err)
	}
	grpcSrv := grpc.NewServer()
	coordSrv.Register(grpcSrv)
	serveDone := make(chan struct{})
	go func() {
		defer close(serveDone)
		if serveErr := grpcSrv.Serve(lis); serveErr != nil && !errors.Is(serveErr, grpc.ErrServerStopped) {
			return
		}
	}()
	t.Cleanup(func() {
		grpcSrv.Stop()
		if closeErr := lis.Close(); closeErr != nil && !errors.Is(closeErr, net.ErrClosed) {
			t.Errorf("lis.Close() error: %v", closeErr)
		}
		<-serveDone
	})

	ctx, cancel := context.WithCancel(t.Context())
	defer cancel()
	logger := slog.New(slog.NewTextHandler(io.Discard, nil))

	relayAddrCh := make(chan string, 1)
	metricsAddrCh := make(chan string, 1)
	serverCh := make(chan *relay.Server, 1)
	filterCh := make(chan *relay.KeyTableFilter, 1)
	cfg := config{
		listenAddr:        "127.0.0.1:0",
		stunListenAddr:    "",
		metricsListenAddr: "127.0.0.1:0",
		coordAddr:         lis.Addr().String(),
		coordPubFile:      pubPath,
		coordInsecure:     true,
		peerTTL:           relay.DefaultPeerTTL,
		maxPeers:          100,
		relayAddrReady:    relayAddrCh,
		metricsReady:      metricsAddrCh,
		serverReady:       serverCh,
		filterReady:       filterCh,
	}

	errCh := make(chan error, 1)
	go func() {
		errCh <- run(ctx, logger, cfg)
	}()

	waitCtx, waitCancel := context.WithTimeout(ctx, 5*time.Second)
	defer waitCancel()

	var (
		relayAddr   string
		metricsAddr string
		relaySrv    *relay.Server
		filter      *relay.KeyTableFilter
	)
	for relayAddr == "" || metricsAddr == "" || relaySrv == nil || filter == nil {
		select {
		case relayAddr = <-relayAddrCh:
		case metricsAddr = <-metricsAddrCh:
		case relaySrv = <-serverCh:
		case filter = <-filterCh:
		case runErr := <-errCh:
			t.Fatalf("run() exited before ready: %v", runErr)
		case <-waitCtx.Done():
			t.Fatal("timed out waiting for relay startup hooks")
		}
	}

	if err := filter.WaitForEpoch(waitCtx, 2); err != nil {
		t.Fatalf("filter.WaitForEpoch(2) error: %v", err)
	}

	// Trigger unauthorized drop, 2 registrations, and 1 forwarded packet.
	clientUnauth, err := relay.Dial(relayAddr, keyUnauth)
	if err != nil {
		t.Fatalf("relay.Dial(unauth) error: %v", err)
	}
	t.Cleanup(func() { _ = clientUnauth.Close() })
	if err := clientUnauth.Register(); err != nil {
		t.Fatalf("clientUnauth.Register() error: %v", err)
	}

	clientA, err := relay.Dial(relayAddr, keyA)
	if err != nil {
		t.Fatalf("relay.Dial(A) error: %v", err)
	}
	t.Cleanup(func() { _ = clientA.Close() })
	clientB, err := relay.Dial(relayAddr, keyB)
	if err != nil {
		t.Fatalf("relay.Dial(B) error: %v", err)
	}
	t.Cleanup(func() { _ = clientB.Close() })
	if err := clientA.Register(); err != nil {
		t.Fatalf("clientA.Register() error: %v", err)
	}
	if err := clientB.Register(); err != nil {
		t.Fatalf("clientB.Register() error: %v", err)
	}

	deadline := time.Now().Add(3 * time.Second)
	for (relaySrv.ActivePeers() < 2 || relaySrv.Stats().DroppedUnauthorized == 0) && time.Now().Before(deadline) {
		time.Sleep(5 * time.Millisecond)
	}

	payload := []byte("metrics-payload-12345")
	if err := clientA.Forward(keyB, payload); err != nil {
		t.Fatalf("clientA.Forward() error: %v", err)
	}
	if _, _, err := clientB.ReadPacket(waitCtx); err != nil {
		t.Fatalf("clientB.ReadPacket() error: %v", err)
	}

	httpClient := &http.Client{
		Timeout:   3 * time.Second,
		Transport: &http.Transport{},
	}
	t.Cleanup(httpClient.CloseIdleConnections)
	baseURL := "http://" + metricsAddr

	resp, err := httpClient.Get(baseURL + "/metrics")
	if err != nil {
		t.Fatalf("GET /metrics error: %v", err)
	}
	raw, err := io.ReadAll(resp.Body)
	_ = resp.Body.Close()
	if err != nil {
		t.Fatalf("read GET /metrics body: %v", err)
	}
	if resp.StatusCode != http.StatusOK {
		t.Fatalf("GET /metrics status = %d, want 200", resp.StatusCode)
	}
	if got := resp.Header.Get("Content-Type"); got != metricsContentType {
		t.Errorf("Content-Type = %q, want %q", got, metricsContentType)
	}
	if got := resp.Header.Get("Cache-Control"); got != "no-store" {
		t.Errorf("Cache-Control = %q, want %q", got, "no-store")
	}
	if got := resp.Header.Get("X-Content-Type-Options"); got != "nosniff" {
		t.Errorf("X-Content-Type-Options = %q, want %q", got, "nosniff")
	}

	body := string(raw)
	wantLines := []string{
		"rcn_relay_up 1",
		"rcn_relay_active_peers 2",
		"rcn_relay_keytable_epoch 2",
		"rcn_relay_lease_expired 0",
		"rcn_relay_registered_packets_total 2",
		"rcn_relay_forwarded_packets_total 1",
		"rcn_relay_forwarded_bytes_total 21",
		"rcn_relay_dropped_malformed_total 0",
		"rcn_relay_dropped_unauthorized_total 1",
		"rcn_relay_dropped_unknown_dest_total 0",
		"rcn_relay_dropped_peer_limit_total 0",
		"rcn_relay_dropped_rate_limited_total 0",
	}
	for _, want := range wantLines {
		if !strings.Contains(body, want+"\n") {
			t.Errorf("GET /metrics missing line %q in:\n%s", want, body)
		}
	}

	// HEAD /metrics returns 200 with empty body.
	headResp, err := httpClient.Head(baseURL + "/metrics")
	if err != nil {
		t.Fatalf("HEAD /metrics error: %v", err)
	}
	headBody, _ := io.ReadAll(headResp.Body)
	_ = headResp.Body.Close()
	if headResp.StatusCode != http.StatusOK || len(headBody) != 0 {
		t.Errorf("HEAD /metrics = (code=%d, bodyLen=%d), want (200, 0)", headResp.StatusCode, len(headBody))
	}

	// POST /metrics returns 405 Method Not Allowed.
	postResp, err := httpClient.Post(baseURL+"/metrics", "text/plain", nil)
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
	otherResp, err := httpClient.Get(baseURL + "/other")
	if err != nil {
		t.Fatalf("GET /other error: %v", err)
	}
	_, _ = io.Copy(io.Discard, otherResp.Body)
	_ = otherResp.Body.Close()
	if otherResp.StatusCode != http.StatusNotFound {
		t.Errorf("GET /other status = %d, want %d", otherResp.StatusCode, http.StatusNotFound)
	}

	httpClient.CloseIdleConnections()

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

func TestRunWithMetricsEndpointUnauthenticatedMode(t *testing.T) {
	t.Parallel()

	ctx, cancel := context.WithCancel(t.Context())
	defer cancel()
	logger := slog.New(slog.NewTextHandler(io.Discard, nil))

	metricsAddrCh := make(chan string, 1)
	cfg := config{
		listenAddr:                "127.0.0.1:0",
		stunListenAddr:            "",
		metricsListenAddr:         "127.0.0.1:0",
		allowUnauthenticatedPeers: true,
		peerTTL:                   relay.DefaultPeerTTL,
		maxPeers:                  relay.DefaultMaxPeers,
		metricsReady:              metricsAddrCh,
	}

	errCh := make(chan error, 1)
	go func() {
		errCh <- run(ctx, logger, cfg)
	}()

	var metricsAddr string
	select {
	case metricsAddr = <-metricsAddrCh:
	case runErr := <-errCh:
		t.Fatalf("run() exited before ready: %v", runErr)
	case <-time.After(5 * time.Second):
		t.Fatal("timed out waiting for relay metrics listener")
	}

	httpClient := &http.Client{
		Timeout:   3 * time.Second,
		Transport: &http.Transport{},
	}
	t.Cleanup(httpClient.CloseIdleConnections)
	resp, err := httpClient.Get("http://" + metricsAddr + "/metrics")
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
		"rcn_relay_up 1",
		"rcn_relay_active_peers 0",
		"rcn_relay_keytable_epoch 0",
		"rcn_relay_lease_expired 0",
	} {
		if !strings.Contains(body, want+"\n") {
			t.Errorf("GET /metrics (unauth) missing %q in:\n%s", want, body)
		}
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
