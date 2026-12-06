package main

import (
	"context"
	"io"
	"log/slog"
	"net"
	"os"
	"path/filepath"
	"testing"
	"time"

	"retrocomp.network/coord/auth"
	"retrocomp.network/coord/server"
	"retrocomp.network/coord/store"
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
