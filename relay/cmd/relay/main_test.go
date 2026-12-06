package main

import (
	"context"
	"errors"
	"io"
	"log/slog"
	"net"
	"path/filepath"
	"testing"
	"time"

	"google.golang.org/grpc"

	"retrocomp.network/coord/server"
	"retrocomp.network/coord/store"
	"retrocomp.network/pkg/keytable"
	"retrocomp.network/relay"
)

func TestValidateConfig(t *testing.T) {
	t.Parallel()

	base := config{
		listenAddr:     "127.0.0.1:0",
		stunListenAddr: "127.0.0.1:0",
		peerTTL:        relay.DefaultPeerTTL,
		maxPeers:       relay.DefaultMaxPeers,
	}

	tests := []struct {
		name    string
		mutate  func(*config)
		wantErr bool
	}{
		{
			name:   "valid_defaults",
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
				c.coordAddr = "127.0.0.1:9443"
				c.coordPubFile = "/etc/rcn/coord-pub.json"
			},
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
				c.coordAddr = "127.0.0.1:9443"
			},
			wantErr: true,
		},
		{
			name: "coord_pub_file_without_addr",
			mutate: func(c *config) {
				c.coordPubFile = "/etc/rcn/coord-pub.json"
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

type noopAuth struct{}

func (noopAuth) AuthenticateNode(context.Context) (uint64, error) {
	return 0, errors.New("unauthenticated")
}

func TestRunGracefulShutdown(t *testing.T) {
	t.Parallel()

	t.Run("relay_and_embedded_stun", func(t *testing.T) {
		t.Parallel()

		ctx, cancel := context.WithCancel(t.Context())
		logger := slog.New(slog.NewTextHandler(io.Discard, nil))
		cfg := config{
			listenAddr:     "127.0.0.1:0",
			stunListenAddr: "127.0.0.1:0",
			peerTTL:        relay.DefaultPeerTTL,
			maxPeers:       relay.DefaultMaxPeers,
		}

		errCh := make(chan error, 1)
		go func() {
			errCh <- run(ctx, logger, cfg)
		}()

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
	})

	t.Run("with_live_coord_allowlist_sync", func(t *testing.T) {
		t.Parallel()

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
		logger := slog.New(slog.NewTextHandler(io.Discard, nil))
		cfg := config{
			listenAddr:     "127.0.0.1:0",
			stunListenAddr: "",
			coordAddr:      lis.Addr().String(),
			coordPubFile:   pubPath,
			peerTTL:        relay.DefaultPeerTTL,
			maxPeers:       100,
		}

		errCh := make(chan error, 1)
		go func() {
			errCh <- run(ctx, logger, cfg)
		}()

		time.Sleep(150 * time.Millisecond)
		cancel()

		select {
		case err := <-errCh:
			if err != nil {
				t.Fatalf("run() with coord allowlist returned error: %v", err)
			}
		case <-time.After(5 * time.Second):
			t.Fatal("run() with coord allowlist did not shut down within 5s")
		}
	})
}
