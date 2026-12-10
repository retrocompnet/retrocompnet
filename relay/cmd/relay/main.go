// The relay command runs the Retrocomp Network (RCN) blind encrypted
// WireGuard UDP relay, optionally serving embedded RFC 5389 STUN Binding
// Requests and streaming public-key-only allowlists from the coordination
// server. The relay holds zero private keys and never decrypts forwarded
// payloads.
package main

import (
	"bytes"
	"context"
	"crypto/tls"
	"crypto/x509"
	"errors"
	"flag"
	"fmt"
	"log/slog"
	"net"
	"net/http"
	"os"
	"os/signal"
	"sync"
	"syscall"
	"time"

	"google.golang.org/grpc"
	"google.golang.org/grpc/credentials"
	"google.golang.org/grpc/credentials/insecure"

	"retrocomp.network/coord/stun"
	rcnpb "retrocomp.network/librcn-api"
	"retrocomp.network/pkg/keytable"
	"retrocomp.network/relay"
)

const metricsContentType = "text/plain; version=0.0.4; charset=utf-8"

type config struct {
	listenAddr                string
	stunListenAddr            string
	metricsListenAddr         string
	coordAddr                 string
	coordPubFile              string
	allowUnauthenticatedPeers bool
	coordTLSCA                string
	coordTLSServerName        string
	coordInsecure             bool
	peerTTL                   time.Duration
	maxPeers                  int

	// Optional hooks for in-process testing.
	relayAddrReady chan<- string
	stunReady      chan<- string
	metricsReady   chan<- string
	serverReady    chan<- *relay.Server
	filterReady    chan<- *relay.KeyTableFilter
}

func parseFlags(args []string) (config, error) {
	fs := flag.NewFlagSet("relay", flag.ContinueOnError)
	var cfg config
	fs.StringVar(&cfg.listenAddr, "listen", ":51820", "UDP listen address for blind encrypted WireGuard relay")
	fs.StringVar(&cfg.stunListenAddr, "stun-listen", ":3478", "UDP listen address for embedded RFC 5389 STUN server (empty disables STUN)")
	fs.StringVar(&cfg.metricsListenAddr, "metrics-listen", "", "optional HTTP listen address for read-only Prometheus /metrics endpoint (empty disables metrics)")
	fs.StringVar(&cfg.coordAddr, "coord-addr", "", "coordination server gRPC address for public-key allowlist sync (required unless --allow-unauthenticated-peers is set)")
	fs.StringVar(&cfg.coordPubFile, "coord-pub-file", "", "pinned CRYPTO_SUITE_VERSION_V1 public key file for allowlist verification (required with --coord-addr)")
	fs.BoolVar(&cfg.allowUnauthenticatedPeers, "allow-unauthenticated-peers", false, "disable coordination allowlist enforcement and accept any WireGuard public key (local dev/testing only)")
	fs.StringVar(&cfg.coordTLSCA, "coord-tls-ca", "", "optional PEM CA certificate file for verifying the coordination server over TLS 1.3")
	fs.StringVar(&cfg.coordTLSServerName, "coord-tls-server-name", "", "optional TLS SNI server name override when dialing the coordination server")
	fs.BoolVar(&cfg.coordInsecure, "coord-insecure", false, "use plaintext gRPC instead of TLS 1.3 when dialing the coordination server (local dev/testing only)")
	fs.DurationVar(&cfg.peerTTL, "peer-ttl", relay.DefaultPeerTTL, "idle expiration TTL for registered peer UDP mappings")
	fs.IntVar(&cfg.maxPeers, "max-peers", relay.DefaultMaxPeers, "maximum number of simultaneously registered peer mappings")

	if err := fs.Parse(args); err != nil {
		return config{}, err
	}
	if fs.NArg() != 0 {
		return config{}, fmt.Errorf("unexpected positional arguments: %q", fs.Args())
	}
	return cfg, nil
}

func main() {
	logger := slog.New(slog.NewTextHandler(os.Stderr, &slog.HandlerOptions{Level: slog.LevelInfo}))
	cfg, err := parseFlags(os.Args[1:])
	if err != nil {
		if errors.Is(err, flag.ErrHelp) {
			os.Exit(0)
		}
		logger.Error("invalid command-line flags", "err", err)
		os.Exit(2)
	}

	ctx, stop := signal.NotifyContext(context.Background(), syscall.SIGINT, syscall.SIGTERM)
	defer stop()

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
	if cfg.allowUnauthenticatedPeers && (cfg.coordAddr != "" || cfg.coordPubFile != "") {
		return errors.New("allow-unauthenticated-peers cannot be combined with coord-addr or coord-pub-file")
	}
	if (cfg.coordAddr == "") != (cfg.coordPubFile == "") {
		return errors.New("coord-addr and coord-pub-file must both be set or both be empty")
	}
	if cfg.coordAddr == "" && !cfg.allowUnauthenticatedPeers {
		return errors.New("coord-addr and coord-pub-file are required unless --allow-unauthenticated-peers is set")
	}
	if cfg.coordInsecure && (cfg.coordTLSCA != "" || cfg.coordTLSServerName != "") {
		return errors.New("coord-insecure cannot be combined with coord-tls-ca or coord-tls-server-name")
	}
	if cfg.coordAddr == "" && (cfg.coordTLSCA != "" || cfg.coordTLSServerName != "" || cfg.coordInsecure) {
		return errors.New("coord-tls-ca, coord-tls-server-name, and coord-insecure require coord-addr")
	}
	return nil
}

func coordTransportCredentials(cfg config) (credentials.TransportCredentials, error) {
	if cfg.coordInsecure {
		return insecure.NewCredentials(), nil
	}
	tlsCfg := &tls.Config{
		MinVersion: tls.VersionTLS13,
		ServerName: cfg.coordTLSServerName,
	}
	if cfg.coordTLSCA != "" {
		caPEM, err := os.ReadFile(cfg.coordTLSCA)
		if err != nil {
			return nil, fmt.Errorf("read coord TLS CA %q: %w", cfg.coordTLSCA, err)
		}
		pool := x509.NewCertPool()
		if !pool.AppendCertsFromPEM(caPEM) {
			return nil, fmt.Errorf("parse coord TLS CA %q: no valid PEM certificates found", cfg.coordTLSCA)
		}
		tlsCfg.RootCAs = pool
	}
	return credentials.NewTLS(tlsCfg), nil
}

func run(ctx context.Context, logger *slog.Logger, cfg config) error {
	if err := validateConfig(cfg); err != nil {
		return err
	}

	runCtx, cancelRun := context.WithCancel(ctx)
	defer cancelRun()

	var (
		filter       *relay.KeyTableFilter
		grpcConn     *grpc.ClientConn
		allowPeer    func(wgPub [keytable.WGKeySize]byte) bool
		coordSync    bool
		watchWG      sync.WaitGroup
		relayErrCh   = make(chan error, 1)
		stunErrCh    = make(chan error, 1)
		metricsErrCh = make(chan error, 1)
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
		transportCreds, err := coordTransportCredentials(cfg)
		if err != nil {
			return fmt.Errorf("configure coordination TLS credentials: %w", err)
		}
		grpcConn, err = grpc.NewClient(
			cfg.coordAddr,
			grpc.WithTransportCredentials(transportCreds),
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

	var metricsHTTPServer *http.Server
	var metricsLis net.Listener
	if cfg.metricsListenAddr != "" {
		metricsLis, err = lc.Listen(runCtx, "tcp", cfg.metricsListenAddr)
		if err != nil {
			return fmt.Errorf("listen metrics HTTP on %q: %w", cfg.metricsListenAddr, err)
		}
		defer func() {
			if closeErr := metricsLis.Close(); closeErr != nil && !errors.Is(closeErr, net.ErrClosed) {
				logger.Warn("close metrics HTTP listener", "err", closeErr)
			}
		}()
		metricsHTTPServer = newMetricsHTTPServer(relaySrv, filter)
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
			"coord_insecure", cfg.coordInsecure,
		)
	} else {
		logger.Warn("running blind relay without peer allowlist enforcement (--allow-unauthenticated-peers)")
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

	if metricsHTTPServer != nil {
		watchWG.Add(1)
		go func() {
			defer watchWG.Done()
			if err := metricsHTTPServer.Serve(metricsLis); err != nil && !errors.Is(err, http.ErrServerClosed) {
				metricsErrCh <- err
			}
		}()
		logger.Info("metrics HTTP server listening", "addr", metricsLis.Addr().String())
	}

	if cfg.filterReady != nil && filter != nil {
		cfg.filterReady <- filter
	}
	if cfg.serverReady != nil {
		cfg.serverReady <- relaySrv
	}
	if cfg.relayAddrReady != nil {
		cfg.relayAddrReady <- relayConn.LocalAddr().String()
	}
	if cfg.stunReady != nil && stunConn != nil {
		cfg.stunReady <- stunConn.LocalAddr().String()
	}
	if cfg.metricsReady != nil && metricsLis != nil {
		cfg.metricsReady <- metricsLis.Addr().String()
	}

	logger.Info("blind encrypted UDP relay listening",
		"addr", relayConn.LocalAddr().String(),
		"peer_ttl", cfg.peerTTL,
		"max_peers", cfg.maxPeers,
		"allowlist_enabled", coordSync,
	)

	var relayErr error
	var stunErr error
	var metricsErr error
	shutdownMetricsHTTP := func() {
		if metricsHTTPServer == nil {
			return
		}
		shutdownCtx, shutdownCancel := context.WithTimeout(context.Background(), 5*time.Second)
		defer shutdownCancel()
		if err := metricsHTTPServer.Shutdown(shutdownCtx); err != nil && !errors.Is(err, http.ErrServerClosed) {
			logger.Warn("shutdown metrics HTTP server", "err", err)
			_ = metricsHTTPServer.Close()
		}
	}
	select {
	case <-ctx.Done():
		logger.Info("shutting down blind encrypted UDP relay")
		cancelRun()
		shutdownMetricsHTTP()
	case relayErr = <-relayErrCh:
		logger.Error("blind relay server exited unexpectedly", "err", relayErr)
		cancelRun()
		shutdownMetricsHTTP()
	case stunErr = <-stunErrCh:
		logger.Error("embedded STUN server exited unexpectedly", "err", stunErr)
		cancelRun()
		shutdownMetricsHTTP()
	case metricsErr = <-metricsErrCh:
		logger.Error("metrics HTTP server exited unexpectedly", "err", metricsErr)
		cancelRun()
		shutdownMetricsHTTP()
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
		"dropped_rate_limited", stats.DroppedRateLimited,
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
	if metricsErr == nil {
		select {
		case metricsErr = <-metricsErrCh:
		default:
		}
	}

	if relayErr != nil {
		return fmt.Errorf("serve relay: %w", relayErr)
	}
	if stunErr != nil {
		return fmt.Errorf("serve STUN: %w", stunErr)
	}
	if metricsErr != nil {
		return fmt.Errorf("serve metrics: %w", metricsErr)
	}
	return nil
}

func newMetricsHTTPServer(srv *relay.Server, filter *relay.KeyTableFilter) *http.Server {
	return &http.Server{
		Handler:           newMetricsHandler(srv, filter),
		ReadHeaderTimeout: 5 * time.Second,
		ReadTimeout:       5 * time.Second,
		WriteTimeout:      5 * time.Second,
		IdleTimeout:       30 * time.Second,
		MaxHeaderBytes:    4096,
	}
}

func newMetricsHandler(srv *relay.Server, filter *relay.KeyTableFilter) http.Handler {
	return http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
		w.Header().Set("Cache-Control", "no-store")
		w.Header().Set("X-Content-Type-Options", "nosniff")
		if r.URL.Path != "/metrics" {
			http.NotFound(w, r)
			return
		}
		if r.Method != http.MethodGet && r.Method != http.MethodHead {
			w.Header().Set("Allow", "GET, HEAD")
			http.Error(w, "method not allowed", http.StatusMethodNotAllowed)
			return
		}

		var (
			activePeers  int
			stats        relay.Stats
			epoch        uint64
			leaseExpired int
		)
		if srv != nil {
			activePeers = srv.ActivePeers()
			stats = srv.Stats()
		}
		if filter != nil {
			epoch = filter.Epoch()
			if filter.LeaseExpired() {
				leaseExpired = 1
			}
		}

		var buf bytes.Buffer
		_, _ = fmt.Fprintf(&buf, "# HELP rcn_relay_up Whether the RCN blind UDP relay is up.\n")
		_, _ = fmt.Fprintf(&buf, "# TYPE rcn_relay_up gauge\n")
		_, _ = fmt.Fprintf(&buf, "rcn_relay_up 1\n")
		_, _ = fmt.Fprintf(&buf, "# HELP rcn_relay_active_peers Number of currently registered active peer UDP mappings.\n")
		_, _ = fmt.Fprintf(&buf, "# TYPE rcn_relay_active_peers gauge\n")
		_, _ = fmt.Fprintf(&buf, "rcn_relay_active_peers %d\n", activePeers)
		_, _ = fmt.Fprintf(&buf, "# HELP rcn_relay_keytable_epoch Highest verified KeyTable epoch applied by the allowlist filter (0 in unauthenticated mode).\n")
		_, _ = fmt.Fprintf(&buf, "# TYPE rcn_relay_keytable_epoch gauge\n")
		_, _ = fmt.Fprintf(&buf, "rcn_relay_keytable_epoch %d\n", epoch)
		_, _ = fmt.Fprintf(&buf, "# HELP rcn_relay_lease_expired Whether the active KeyTable lease has expired (1 = expired, 0 = valid or unauthenticated mode).\n")
		_, _ = fmt.Fprintf(&buf, "# TYPE rcn_relay_lease_expired gauge\n")
		_, _ = fmt.Fprintf(&buf, "rcn_relay_lease_expired %d\n", leaseExpired)
		_, _ = fmt.Fprintf(&buf, "# HELP rcn_relay_registered_packets_total Total number of valid peer REGISTER and KEEPALIVE packets processed.\n")
		_, _ = fmt.Fprintf(&buf, "# TYPE rcn_relay_registered_packets_total counter\n")
		_, _ = fmt.Fprintf(&buf, "rcn_relay_registered_packets_total %d\n", stats.RegisteredPackets)
		_, _ = fmt.Fprintf(&buf, "# HELP rcn_relay_forwarded_packets_total Total number of opaque packets forwarded between peers.\n")
		_, _ = fmt.Fprintf(&buf, "# TYPE rcn_relay_forwarded_packets_total counter\n")
		_, _ = fmt.Fprintf(&buf, "rcn_relay_forwarded_packets_total %d\n", stats.ForwardedPackets)
		_, _ = fmt.Fprintf(&buf, "# HELP rcn_relay_forwarded_bytes_total Total number of opaque payload bytes forwarded between peers.\n")
		_, _ = fmt.Fprintf(&buf, "# TYPE rcn_relay_forwarded_bytes_total counter\n")
		_, _ = fmt.Fprintf(&buf, "rcn_relay_forwarded_bytes_total %d\n", stats.ForwardedBytes)
		_, _ = fmt.Fprintf(&buf, "# HELP rcn_relay_dropped_malformed_total Total number of malformed relay frames dropped.\n")
		_, _ = fmt.Fprintf(&buf, "# TYPE rcn_relay_dropped_malformed_total counter\n")
		_, _ = fmt.Fprintf(&buf, "rcn_relay_dropped_malformed_total %d\n", stats.DroppedMalformed)
		_, _ = fmt.Fprintf(&buf, "# HELP rcn_relay_dropped_unauthorized_total Total number of frames dropped from unauthorized peers.\n")
		_, _ = fmt.Fprintf(&buf, "# TYPE rcn_relay_dropped_unauthorized_total counter\n")
		_, _ = fmt.Fprintf(&buf, "rcn_relay_dropped_unauthorized_total %d\n", stats.DroppedUnauthorized)
		_, _ = fmt.Fprintf(&buf, "# HELP rcn_relay_dropped_unknown_dest_total Total number of forward frames dropped due to unknown destination peer.\n")
		_, _ = fmt.Fprintf(&buf, "# TYPE rcn_relay_dropped_unknown_dest_total counter\n")
		_, _ = fmt.Fprintf(&buf, "rcn_relay_dropped_unknown_dest_total %d\n", stats.DroppedUnknownDest)
		_, _ = fmt.Fprintf(&buf, "# HELP rcn_relay_dropped_peer_limit_total Total number of register frames dropped because max_peers was reached.\n")
		_, _ = fmt.Fprintf(&buf, "# TYPE rcn_relay_dropped_peer_limit_total counter\n")
		_, _ = fmt.Fprintf(&buf, "rcn_relay_dropped_peer_limit_total %d\n", stats.DroppedPeerLimit)
		_, _ = fmt.Fprintf(&buf, "# HELP rcn_relay_dropped_rate_limited_total Total number of frames dropped by the per-source-IP rate limiter.\n")
		_, _ = fmt.Fprintf(&buf, "# TYPE rcn_relay_dropped_rate_limited_total counter\n")
		_, _ = fmt.Fprintf(&buf, "rcn_relay_dropped_rate_limited_total %d\n", stats.DroppedRateLimited)

		w.Header().Set("Content-Type", metricsContentType)
		if r.Method == http.MethodHead {
			w.WriteHeader(http.StatusOK)
			return
		}
		_, _ = buf.WriteTo(w)
	})
}
