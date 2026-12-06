// The relay command runs the Retrocomp Network (RCN) blind encrypted
// WireGuard UDP relay, optionally serving embedded RFC 5389 STUN Binding
// Requests and streaming public-key-only allowlists from the coordination
// server. The relay holds zero private keys and never decrypts forwarded
// payloads.
package main

import (
	"context"
	"errors"
	"flag"
	"fmt"
	"log/slog"
	"net"
	"os"
	"os/signal"
	"sync"
	"syscall"
	"time"

	"google.golang.org/grpc"
	"google.golang.org/grpc/credentials/insecure"

	"retrocomp.network/coord/stun"
	rcnpb "retrocomp.network/librcn-api"
	"retrocomp.network/pkg/keytable"
	"retrocomp.network/relay"
)

var (
	listenAddr     = flag.String("listen", ":51820", "UDP listen address for blind encrypted WireGuard relay")
	stunListenAddr = flag.String("stun-listen", ":3478", "UDP listen address for embedded RFC 5389 STUN server (empty disables STUN)")
	coordAddr      = flag.String("coord-addr", "", "optional coordination server gRPC address for public-key allowlist sync")
	coordPubFile   = flag.String("coord-pub-file", "", "optional pinned CRYPTO_SUITE_VERSION_V1 public key file for allowlist verification")
	peerTTL        = flag.Duration("peer-ttl", relay.DefaultPeerTTL, "idle expiration TTL for registered peer UDP mappings")
	maxPeers       = flag.Int("max-peers", relay.DefaultMaxPeers, "maximum number of simultaneously registered peer mappings")
)

type config struct {
	listenAddr     string
	stunListenAddr string
	coordAddr      string
	coordPubFile   string
	peerTTL        time.Duration
	maxPeers       int
}

func main() {
	flag.Parse()

	logger := slog.New(slog.NewTextHandler(os.Stderr, &slog.HandlerOptions{Level: slog.LevelInfo}))
	ctx, stop := signal.NotifyContext(context.Background(), syscall.SIGINT, syscall.SIGTERM)
	defer stop()

	cfg := config{
		listenAddr:     *listenAddr,
		stunListenAddr: *stunListenAddr,
		coordAddr:      *coordAddr,
		coordPubFile:   *coordPubFile,
		peerTTL:        *peerTTL,
		maxPeers:       *maxPeers,
	}
	if err := run(ctx, logger, cfg); err != nil {
		logger.Error("blind relay exited with error", "err", err)
		os.Exit(1)
	}
}

func validateConfig(cfg config) error {
	if cfg.listenAddr == "" {
		return errors.New("listen address must be non-empty")
	}
	if cfg.peerTTL <= 0 {
		return fmt.Errorf("peer-ttl must be positive, got %v", cfg.peerTTL)
	}
	if cfg.maxPeers <= 0 {
		return fmt.Errorf("max-peers must be positive, got %d", cfg.maxPeers)
	}
	if (cfg.coordAddr == "") != (cfg.coordPubFile == "") {
		return errors.New("coord-addr and coord-pub-file must both be set or both be empty")
	}
	return nil
}

func run(ctx context.Context, logger *slog.Logger, cfg config) error {
	if err := validateConfig(cfg); err != nil {
		return err
	}

	runCtx, cancelRun := context.WithCancel(ctx)
	defer cancelRun()

	var (
		filter     *relay.KeyTableFilter
		grpcConn   *grpc.ClientConn
		allowPeer  func(wgPub [keytable.WGKeySize]byte) bool
		coordSync  bool
		watchWG    sync.WaitGroup
		relayErrCh = make(chan error, 1)
		stunErrCh  = make(chan error, 1)
	)

	if cfg.coordAddr != "" {
		pubKey, err := keytable.LoadPublicKeyV1(cfg.coordPubFile)
		if err != nil {
			return fmt.Errorf("load pinned coord public key %q: %w", cfg.coordPubFile, err)
		}
		verifier, err := keytable.NewVerifier(rcnpb.CryptoSuiteVersion_CRYPTO_SUITE_VERSION_V1, pubKey)
		if err != nil {
			return fmt.Errorf("initialize keytable verifier: %w", err)
		}
		filter, err = relay.NewKeyTableFilter(verifier, time.Now)
		if err != nil {
			return fmt.Errorf("initialize keytable filter: %w", err)
		}
		grpcConn, err = grpc.NewClient(
			cfg.coordAddr,
			grpc.WithTransportCredentials(insecure.NewCredentials()),
		)
		if err != nil {
			return fmt.Errorf("dial coordination server %q: %w", cfg.coordAddr, err)
		}
		defer func() {
			if closeErr := grpcConn.Close(); closeErr != nil {
				logger.Warn("close coordination gRPC connection", "err", closeErr)
			}
		}()
		allowPeer = filter.AllowPeer
		coordSync = true
	}

	relaySrv, err := relay.NewServer(relay.Config{
		PeerTTL:   cfg.peerTTL,
		MaxPeers:  cfg.maxPeers,
		AllowPeer: allowPeer,
	})
	if err != nil {
		return fmt.Errorf("initialize blind relay server: %w", err)
	}

	lc := net.ListenConfig{}
	relayConn, err := lc.ListenPacket(runCtx, "udp", cfg.listenAddr)
	if err != nil {
		return fmt.Errorf("listen relay UDP on %q: %w", cfg.listenAddr, err)
	}
	defer func() {
		if closeErr := relayConn.Close(); closeErr != nil && !errors.Is(closeErr, net.ErrClosed) {
			logger.Warn("close relay UDP listener", "err", closeErr)
		}
	}()

	var stunSrv *stun.Server
	var stunConn *net.UDPConn
	if cfg.stunListenAddr != "" {
		pc, err := lc.ListenPacket(runCtx, "udp", cfg.stunListenAddr)
		if err != nil {
			return fmt.Errorf("listen STUN UDP on %q: %w", cfg.stunListenAddr, err)
		}
		udpConn, ok := pc.(*net.UDPConn)
		if !ok {
			_ = pc.Close() // Non-UDP listener cannot serve STUN.
			return fmt.Errorf("STUN listener %q is not a UDP socket", cfg.stunListenAddr)
		}
		stunConn = udpConn
		stunSrv = stun.NewServer()
		defer func() {
			if closeErr := stunConn.Close(); closeErr != nil && !errors.Is(closeErr, net.ErrClosed) {
				logger.Warn("close STUN UDP listener", "err", closeErr)
			}
		}()
	}

	if coordSync {
		coordClient := rcnpb.NewCoordinationClient(grpcConn)
		watchWG.Add(1)
		go func() {
			defer watchWG.Done()
			// Watch only returns ctx.Err() once runCtx is canceled.
			_ = filter.Watch(runCtx, coordClient)
		}()
		logger.Info("streaming public-key allowlist from coordination server",
			"coord_addr", cfg.coordAddr,
			"coord_pub_file", cfg.coordPubFile,
		)
	}

	watchWG.Add(1)
	go func() {
		defer watchWG.Done()
		if err := relaySrv.Serve(runCtx, relayConn); err != nil && !errors.Is(err, context.Canceled) {
			relayErrCh <- err
		}
	}()

	if stunSrv != nil {
		watchWG.Add(1)
		go func() {
			defer watchWG.Done()
			if err := stunSrv.Serve(runCtx, stunConn); err != nil && !errors.Is(err, context.Canceled) {
				stunErrCh <- err
			}
		}()
		logger.Info("embedded STUN server listening", "addr", stunConn.LocalAddr().String())
	}

	logger.Info("blind encrypted UDP relay listening",
		"addr", relayConn.LocalAddr().String(),
		"peer_ttl", cfg.peerTTL,
		"max_peers", cfg.maxPeers,
		"allowlist_enabled", coordSync,
	)

	var relayErr error
	var stunErr error
	select {
	case <-ctx.Done():
		logger.Info("shutting down blind encrypted UDP relay")
		cancelRun()
	case relayErr = <-relayErrCh:
		logger.Error("blind relay server exited unexpectedly", "err", relayErr)
		cancelRun()
	case stunErr = <-stunErrCh:
		logger.Error("embedded STUN server exited unexpectedly", "err", stunErr)
		cancelRun()
	}

	watchWG.Wait()

	stats := relaySrv.Stats()
	logger.Info("blind encrypted UDP relay stopped",
		"registered_packets", stats.RegisteredPackets,
		"forwarded_packets", stats.ForwardedPackets,
		"forwarded_bytes", stats.ForwardedBytes,
		"dropped_malformed", stats.DroppedMalformed,
		"dropped_unauthorized", stats.DroppedUnauthorized,
		"dropped_unknown_dest", stats.DroppedUnknownDest,
		"dropped_peer_limit", stats.DroppedPeerLimit,
	)
	if stunSrv != nil {
		logger.Info("embedded STUN server stopped",
			"requests", stunSrv.Requests.Load(),
			"responses", stunSrv.Responses.Load(),
			"invalid_packets", stunSrv.InvalidPackets.Load(),
		)
	}

	if relayErr == nil {
		select {
		case relayErr = <-relayErrCh:
		default:
		}
	}
	if stunErr == nil {
		select {
		case stunErr = <-stunErrCh:
		default:
		}
	}

	if relayErr != nil {
		return fmt.Errorf("serve relay: %w", relayErr)
	}
	if stunErr != nil {
		return fmt.Errorf("serve STUN: %w", stunErr)
	}
	return nil
}
