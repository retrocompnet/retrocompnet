// The coord command runs the Retrocomp Network (RCN) Central Coordination
// Server, publishing hybrid-signed (ECDSA P-384 + ML-DSA-65) KeyTables,
// serving client IP allocations over gRPC, and optionally answering RFC 5389
// STUN Binding Requests for NAT underlay discovery.
package main

import (
	"bytes"
	"context"
	"crypto/sha256"
	"crypto/tls"
	"crypto/x509"
	"encoding/binary"
	"encoding/hex"
	"errors"
	"flag"
	"fmt"
	"io"
	"log/slog"
	"net"
	"net/http"
	"net/netip"
	"net/url"
	"os"
	"os/signal"
	"slices"
	"strconv"
	"strings"
	"sync"
	"syscall"
	"time"

	"google.golang.org/grpc"
	"google.golang.org/grpc/credentials"
	"google.golang.org/grpc/keepalive"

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

const (
	authModeWGIP       = "wg-ip"
	authModeMTLS       = "mtls"
	authModeWGIPOrMTLS = "wg-ip-or-mtls"

	defaultMaxConnsPerIP           = 8
	defaultMaxConnsGlobal          = 512
	defaultTCPUserTimeout          = 10 * time.Second
	defaultGRPCGracefulStopTimeout = 5 * time.Second
	metricsContentType             = "text/plain; version=0.0.4; charset=utf-8"
)

type config struct {
	listenAddr              string
	stunListenAddr          string
	dnsListenAddr           string
	metricsListenAddr       string
	endpointDNSPort         uint
	dnsAddrResolver         func(peer *rcnpb.PeerRecord) string
	dnsReady                chan<- string
	dnsZoneReady            chan<- *rcndns.ZoneStore
	dnsSyncerReady          chan<- *dnsync.Syncer
	storeReady              chan<- store.Store
	dbPath                  string
	sqlitePollInterval      time.Duration
	sighupCh                <-chan os.Signal
	keyFile                 string
	autoGenKey              bool
	pubOut                  string
	leaseTTL                time.Duration
	keyID                   string
	maxIPsPerNode           int
	compactBroadcast        bool
	maxConcurrentFullSyncs  int
	fullSyncHoldTimeout     time.Duration
	maxConnsPerIP           int
	maxConnsGlobal          int
	grpcGracefulStopTimeout time.Duration
	reaperConcurrency       int
	tlsCert                 string
	tlsKey                  string
	tlsClientCA             string
	authMode                string
	enableReaper            bool
	reaperInterval          time.Duration
	neglectTTL              time.Duration
	endpointMetricsPort     int
	reaperScrape            reaper.ScrapeFunc
	reaperReady             chan<- *reaper.Reaper
	raftID                  uint64
	raftListen              string
	raftPeers               string
	raftWALPath             string
	raftTLSCA               string
	raftAddrReady           chan<- string
	grpcReady               chan<- string
	stunReady               chan<- string
	metricsReady            chan<- string
}

func parseFlags(args []string, errOut io.Writer) (config, error) {
	fs := flag.NewFlagSet("coord", flag.ContinueOnError)
	if errOut != nil {
		fs.SetOutput(errOut)
	}
	var cfg config
	fs.StringVar(&cfg.listenAddr, "listen", ":9443", "gRPC listen address")
	fs.StringVar(&cfg.stunListenAddr, "stun-listen", ":3478", "UDP listen address for embedded RFC 5389 STUN server (empty disables STUN)")
	fs.StringVar(&cfg.dnsListenAddr, "dns-listen", "", "UDP listen address for embedded internal RCN DNS server (empty disables DNS)")
	fs.StringVar(&cfg.metricsListenAddr, "metrics-listen", "", "optional HTTP listen address for read-only Prometheus /metrics endpoint (empty disables metrics)")
	fs.UintVar(&cfg.endpointDNSPort, "endpoint-dns-port", uint(dnsync.DefaultEndpointDNSPort), "UDP port where enrolled endpoints serve delegated user DNS zones")
	fs.StringVar(&cfg.dbPath, "db-path", "", "SQLite database path (empty uses an ephemeral in-memory store)")
	fs.DurationVar(&cfg.sqlitePollInterval, "sqlite-poll-interval", time.Second, "interval to poll SQLite for external writes such as rcn-noc (<= 0 disables polling; SIGHUP always triggers reload)")
	fs.StringVar(&cfg.keyFile, "key-file", "", "persistent CRYPTO_SUITE_VERSION_V1 signing key file (empty generates an ephemeral key)")
	fs.BoolVar(&cfg.autoGenKey, "auto-gen-key", true, "generate and save --key-file if it does not yet exist")
	fs.StringVar(&cfg.pubOut, "pub-out", "", "optional path to export the pinned CRYPTO_SUITE_VERSION_V1 public key bundle")
	fs.DurationVar(&cfg.leaseTTL, "lease-ttl", 24*time.Hour, "KeyTable lease validity duration")
	fs.StringVar(&cfg.keyID, "key-id", "coord-v1", "CRYPTO_SUITE_VERSION_V1 signing key identifier")
	fs.IntVar(&cfg.maxIPsPerNode, "max-ips-per-node", server.DefaultMaxAllocationsPerNode, "maximum client overlay IPs per enrolled node")
	fs.StringVar(&cfg.tlsCert, "tls-cert", "", "optional PEM server certificate file for gRPC TLS/mTLS")
	fs.StringVar(&cfg.tlsKey, "tls-key", "", "optional PEM server private key file for gRPC TLS/mTLS")
	fs.StringVar(&cfg.tlsClientCA, "tls-client-ca", "", "optional PEM client CA bundle for gRPC mTLS verification")
	fs.StringVar(&cfg.authMode, "auth-mode", authModeWGIP, "node authentication mode: wg-ip, mtls, or wg-ip-or-mtls")
	fs.BoolVar(&cfg.enableReaper, "enable-reaper", false, "enable automated client IP allocation TTL and 30-day peer neglect reaper")
	fs.DurationVar(&cfg.reaperInterval, "reaper-interval", reaper.DefaultInterval, "interval between allocation TTL and neglect reaper sweeps")
	fs.DurationVar(&cfg.neglectTTL, "neglect-ttl", reaper.DefaultNeglectTTL, "duration an unreachable peer may remain active before neglect revocation")
	fs.IntVar(&cfg.endpointMetricsPort, "endpoint-metrics-port", reaper.DefaultEndpointMetricsPort, "TCP port where enrolled endpoints serve /metrics for the reaper")
	fs.BoolVar(&cfg.compactBroadcast, "compact-broadcast", false, "omit 1,568-byte ML-KEM-1024 public keys from broadcast KeyTables and deltas (peers fetch on demand via GetPeerMLKEMKey)")
	fs.IntVar(&cfg.maxConcurrentFullSyncs, "max-concurrent-full-syncs", server.DefaultMaxConcurrentFullSyncs, "maximum concurrent full KeyTable snapshot syncs served simultaneously")
	fs.IntVar(&cfg.maxConnsPerIP, "max-conns-per-ip", defaultMaxConnsPerIP, "maximum concurrent TCP connections per client IP (IPv4 /32 or IPv6 /64)")
	fs.IntVar(&cfg.maxConnsGlobal, "max-conns-global", defaultMaxConnsGlobal, "maximum total concurrent TCP connections")
	fs.IntVar(&cfg.reaperConcurrency, "reaper-concurrency", reaper.DefaultMaxConcurrency, "maximum concurrent endpoint metrics scrapes during a reaper sweep")
	fs.Uint64Var(&cfg.raftID, "raft-id", 0, "Raft cluster node ID (0 disables Raft and runs in standalone single-node mode)")
	fs.StringVar(&cfg.raftListen, "raft-listen", "", "HTTP/TLS listen address for Raft peer RPCs (e.g. :9444)")
	fs.StringVar(&cfg.raftPeers, "raft-peers", "", "comma-separated id=url list of Raft cluster peers (e.g. 1=https://c1:9444,2=https://c2:9444,3=https://c3:9444)")
	fs.StringVar(&cfg.raftWALPath, "raft-wal-path", "", "optional SQLite Raft WAL database path (empty uses ephemeral in-memory Raft log)")
	fs.StringVar(&cfg.raftTLSCA, "raft-tls-ca", "", "optional dedicated PEM CA bundle for Raft peer mTLS verification (defaults to --tls-client-ca when TLS is enabled)")

	if err := fs.Parse(args); err != nil {
		return config{}, err
	}
	if fs.NArg() > 0 {
		return config{}, fmt.Errorf("unexpected positional arguments: %v", fs.Args())
	}
	if cfg.maxConnsPerIP <= 0 {
		return config{}, fmt.Errorf("max-conns-per-ip must be positive, got %d", cfg.maxConnsPerIP)
	}
	if cfg.maxConnsGlobal <= 0 {
		return config{}, fmt.Errorf("max-conns-global must be positive, got %d", cfg.maxConnsGlobal)
	}
	if cfg.maxConnsPerIP > cfg.maxConnsGlobal {
		return config{}, fmt.Errorf("max-conns-per-ip (%d) must be <= max-conns-global (%d)", cfg.maxConnsPerIP, cfg.maxConnsGlobal)
	}
	return cfg, nil
}

func main() {
	logger := slog.New(slog.NewTextHandler(os.Stderr, &slog.HandlerOptions{Level: slog.LevelInfo}))
	cfg, err := parseFlags(os.Args[1:], os.Stderr)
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
		logger.Error("coordination server exited with error", "err", err)
		os.Exit(1)
	}
}

func validateConfig(cfg config) error {
	if cfg.leaseTTL <= 0 {
		return fmt.Errorf("lease-ttl must be positive, got %v", cfg.leaseTTL)
	}
	if cfg.maxIPsPerNode <= 0 {
		return fmt.Errorf("max-ips-per-node must be positive, got %d", cfg.maxIPsPerNode)
	}
	if cfg.maxConcurrentFullSyncs < 0 {
		return fmt.Errorf("max-concurrent-full-syncs must be non-negative, got %d", cfg.maxConcurrentFullSyncs)
	}
	if cfg.maxConnsPerIP < 0 {
		return fmt.Errorf("max-conns-per-ip must be positive, got %d", cfg.maxConnsPerIP)
	}
	if cfg.maxConnsGlobal < 0 {
		return fmt.Errorf("max-conns-global must be positive, got %d", cfg.maxConnsGlobal)
	}
	effMaxConnsPerIP := cfg.maxConnsPerIP
	if effMaxConnsPerIP == 0 {
		effMaxConnsPerIP = defaultMaxConnsPerIP
	}
	effMaxConnsGlobal := cfg.maxConnsGlobal
	if effMaxConnsGlobal == 0 {
		effMaxConnsGlobal = defaultMaxConnsGlobal
	}
	if effMaxConnsPerIP > effMaxConnsGlobal {
		return fmt.Errorf("max-conns-per-ip (%d) must be <= max-conns-global (%d)", effMaxConnsPerIP, effMaxConnsGlobal)
	}
	if cfg.reaperConcurrency < 0 {
		return fmt.Errorf("reaper-concurrency must be non-negative, got %d", cfg.reaperConcurrency)
	}
	if cfg.endpointDNSPort > 65535 {
		return fmt.Errorf("endpoint-dns-port must be <= 65535, got %d", cfg.endpointDNSPort)
	}
	if cfg.reaperInterval < 0 {
		return fmt.Errorf("reaper-interval must be non-negative, got %v", cfg.reaperInterval)
	}
	if cfg.neglectTTL < 0 {
		return fmt.Errorf("neglect-ttl must be non-negative, got %v", cfg.neglectTTL)
	}
	if cfg.endpointMetricsPort < 0 || cfg.endpointMetricsPort > 65535 {
		return fmt.Errorf("endpoint-metrics-port must be in 0..65535, got %d", cfg.endpointMetricsPort)
	}
	if cfg.enableReaper {
		if cfg.reaperInterval <= 0 {
			return fmt.Errorf("reaper-interval must be positive when --enable-reaper is set, got %v", cfg.reaperInterval)
		}
		if cfg.neglectTTL <= 0 {
			return fmt.Errorf("neglect-ttl must be positive when --enable-reaper is set, got %v", cfg.neglectTTL)
		}
		if cfg.endpointMetricsPort <= 0 {
			return fmt.Errorf("endpoint-metrics-port must be in 1..65535 when --enable-reaper is set, got %d", cfg.endpointMetricsPort)
		}
	}
	if (cfg.tlsCert == "") != (cfg.tlsKey == "") {
		return errors.New("tls-cert and tls-key must both be set or both be empty")
	}
	if cfg.tlsClientCA != "" && cfg.tlsCert == "" {
		return errors.New("tls-client-ca requires tls-cert and tls-key")
	}
	switch cfg.authMode {
	case authModeWGIP, authModeWGIPOrMTLS:
	case authModeMTLS:
		if cfg.tlsCert == "" || cfg.tlsClientCA == "" {
			return errors.New("auth-mode=mtls requires --tls-cert, --tls-key, and --tls-client-ca")
		}
	default:
		return fmt.Errorf("invalid auth-mode %q: want %q, %q, or %q", cfg.authMode, authModeWGIP, authModeMTLS, authModeWGIPOrMTLS)
	}
	if cfg.raftID == 0 {
		if cfg.raftListen != "" || cfg.raftPeers != "" || cfg.raftWALPath != "" || cfg.raftTLSCA != "" {
			return errors.New("raft-listen, raft-peers, raft-wal-path, and raft-tls-ca require --raft-id > 0")
		}
	} else {
		if cfg.raftListen == "" {
			return errors.New("raft-listen is required when --raft-id > 0")
		}
		if cfg.raftTLSCA != "" && cfg.tlsCert == "" {
			return errors.New("raft-tls-ca requires tls-cert and tls-key")
		}
		if cfg.tlsCert != "" && cfg.raftTLSCA == "" && cfg.tlsClientCA == "" {
			return errors.New("raft with TLS enabled requires --raft-tls-ca or --tls-client-ca")
		}
		peerMap, _, err := parseRaftPeers(cfg.raftPeers)
		if err != nil {
			return fmt.Errorf("invalid raft-peers: %w", err)
		}
		if _, ok := peerMap[raft.NodeID(cfg.raftID)]; !ok {
			return fmt.Errorf("raft-peers must include self raft-id %d", cfg.raftID)
		}
		if cfg.tlsCert != "" {
			for id, addr := range peerMap {
				if !strings.HasPrefix(addr, "https://") {
					return fmt.Errorf("raft peer %d URL %q must use https:// when TLS is enabled", id, addr)
				}
			}
		}
	}
	return nil
}

func parseRaftPeers(raw string) (map[raft.NodeID]string, []raft.NodeID, error) {
	trimmed := strings.TrimSpace(raw)
	if trimmed == "" {
		return nil, nil, errors.New("raft-peers must be non-empty")
	}
	parts := strings.Split(trimmed, ",")
	peerMap := make(map[raft.NodeID]string, len(parts))
	peerIDs := make([]raft.NodeID, 0, len(parts))
	for _, part := range parts {
		entry := strings.TrimSpace(part)
		idStr, rawURL, ok := strings.Cut(entry, "=")
		if !ok {
			return nil, nil, fmt.Errorf("entry %q must be in id=url format", entry)
		}
		idVal, err := strconv.ParseUint(strings.TrimSpace(idStr), 10, 64)
		if err != nil || idVal == 0 {
			return nil, nil, fmt.Errorf("invalid peer node ID %q", idStr)
		}
		nodeID := raft.NodeID(idVal)
		if _, dup := peerMap[nodeID]; dup {
			return nil, nil, fmt.Errorf("duplicate peer node ID %d", nodeID)
		}
		addr := strings.TrimRight(strings.TrimSpace(rawURL), "/")
		parsed, err := url.Parse(addr)
		if err != nil || (parsed.Scheme != "http" && parsed.Scheme != "https") || parsed.Host == "" {
			return nil, nil, fmt.Errorf("invalid peer URL %q for node %d", rawURL, nodeID)
		}
		peerMap[nodeID] = addr
		peerIDs = append(peerIDs, nodeID)
	}
	slices.Sort(peerIDs)
	return peerMap, peerIDs, nil
}

func buildAuthenticator(st store.Store, mode string) (server.NodeAuthenticator, error) {
	switch mode {
	case authModeWGIP:
		return auth.NewWireGuardIPAuthenticator(st)
	case authModeMTLS:
		return auth.NewMTLSAuthenticator(st)
	case authModeWGIPOrMTLS:
		mtlsAuth, err := auth.NewMTLSAuthenticator(st)
		if err != nil {
			return nil, err
		}
		wgAuth, err := auth.NewWireGuardIPAuthenticator(st)
		if err != nil {
			return nil, err
		}
		return auth.NewChainedAuthenticator(mtlsAuth, wgAuth)
	default:
		return nil, fmt.Errorf("unsupported auth-mode %q", mode)
	}
}

func run(ctx context.Context, logger *slog.Logger, cfg config) error {
	if err := validateConfig(cfg); err != nil {
		return err
	}

	signer, err := loadOrCreateSigner(logger, cfg)
	if err != nil {
		return err
	}

	if cfg.pubOut != "" {
		if err := keytable.SavePublicKeyV1(cfg.pubOut, signer.PublicKeyV1()); err != nil {
			return fmt.Errorf("export public key to %q: %w", cfg.pubOut, err)
		}
		logger.Info("exported pinned CRYPTO_SUITE_VERSION_V1 public key", "pub_out", cfg.pubOut)
	}

	ecdsaFP, mldsaFP, err := publicKeyFingerprints(signer.PublicKeyV1())
	if err != nil {
		return fmt.Errorf("compute public key fingerprints: %w", err)
	}
	logger.Info("initialized CRYPTO_SUITE_VERSION_V1 authority key",
		"key_id", signer.KeyID(),
		"ecdsa_p384_sha256", ecdsaFP,
		"mldsa65_sha256", mldsaFP,
	)

	var applyClock *raft.ApplyClock
	storeNow := time.Now
	if cfg.raftID > 0 {
		applyClock = raft.NewApplyClock(time.Now)
		storeNow = applyClock.Now
	}

	var st store.Store
	var sqlStore *store.SQLiteStore
	if cfg.dbPath == "" {
		memStore, memErr := store.NewMemoryStore(signer, cfg.leaseTTL, storeNow)
		if memErr != nil {
			return fmt.Errorf("initialize memory store: %w", memErr)
		}
		memStore.SetCompactBroadcast(cfg.compactBroadcast)
		st = memStore
		logger.Info("using ephemeral in-memory coordination store", "compact_broadcast", cfg.compactBroadcast)
	} else {
		var sqlErr error
		sqlStore, sqlErr = store.NewSQLiteStore(cfg.dbPath, signer, cfg.leaseTTL, storeNow)
		if sqlErr != nil {
			return fmt.Errorf("initialize sqlite store %q: %w", cfg.dbPath, sqlErr)
		}
		sqlStore.SetCompactBroadcast(cfg.compactBroadcast)
		st = sqlStore
		logger.Info("using persistent SQLite coordination store", "db_path", cfg.dbPath, "compact_broadcast", cfg.compactBroadcast)
	}
	defer func() {
		if closeErr := st.Close(); closeErr != nil {
			logger.Warn("close store", "err", closeErr)
		}
	}()

	var raftStore *raft.RaftStore
	var raftTransport *raft.HTTPTransport
	var raftHTTPServer *http.Server
	var raftLis net.Listener
	if cfg.raftID > 0 {
		peerMap, peerIDs, err := parseRaftPeers(cfg.raftPeers)
		if err != nil {
			return fmt.Errorf("parse raft peers: %w", err)
		}
		var raftStorage raft.Storage
		if cfg.raftWALPath != "" {
			wal, err := raft.NewSQLiteWAL(cfg.raftWALPath)
			if err != nil {
				return fmt.Errorf("initialize raft sqlite WAL %q: %w", cfg.raftWALPath, err)
			}
			raftStorage = wal
			defer func() {
				if closeErr := wal.Close(); closeErr != nil {
					logger.Warn("close raft WAL", "err", closeErr)
				}
			}()
		}

		var raftServerTLS, raftClientTLS *tls.Config
		if cfg.tlsCert != "" {
			raftCA := cfg.raftTLSCA
			if raftCA == "" {
				raftCA = cfg.tlsClientCA
			}
			raftServerTLS, err = auth.NewServerTLSConfig(cfg.tlsCert, cfg.tlsKey, raftCA)
			if err != nil {
				return fmt.Errorf("initialize raft server TLS config: %w", err)
			}
			raftServerTLS.ClientAuth = tls.RequireAndVerifyClientCert
			raftClientTLS, err = auth.NewClientTLSConfig(cfg.tlsCert, cfg.tlsKey, raftCA, "")
			if err != nil {
				return fmt.Errorf("initialize raft client TLS config: %w", err)
			}
		}

		var verifyServerCert func(*x509.Certificate, raft.NodeID) error
		if raftClientTLS != nil {
			verifyServerCert = raft.VerifyCoordPeerCert
		}
		raftTransport, err = raft.NewHTTPTransport(raft.HTTPTransportConfig{
			PeerAddrs:        peerMap,
			ClientTLS:        raftClientTLS,
			RequirePeerCert:  raftServerTLS != nil,
			VerifyServerCert: verifyServerCert,
		})
		if err != nil {
			return fmt.Errorf("initialize raft HTTP transport: %w", err)
		}
		defer raftTransport.Close()

		raftStore, err = raft.NewRaftStore(raft.RaftStoreConfig{
			NodeConfig: raft.Config{
				ID:        raft.NodeID(cfg.raftID),
				Peers:     peerIDs,
				Transport: raftTransport,
				Storage:   raftStorage,
			},
			Backing:    st,
			ApplyClock: applyClock,
		})
		if err != nil {
			return fmt.Errorf("initialize raft store: %w", err)
		}
		st = raftStore

		rawRaftLis, err := net.Listen("tcp", cfg.raftListen)
		if err != nil {
			return fmt.Errorf("listen raft peer transport on %q: %w", cfg.raftListen, err)
		}
		if raftServerTLS != nil {
			raftLis = tls.NewListener(rawRaftLis, raftServerTLS)
		} else {
			raftLis = rawRaftLis
		}
		defer func() {
			if closeErr := raftLis.Close(); closeErr != nil && !errors.Is(closeErr, net.ErrClosed) {
				logger.Warn("close raft listener", "err", closeErr)
			}
		}()

		raftHTTPServer = &http.Server{
			Handler:           raftTransport.Handler(raftStore.Node()),
			ReadHeaderTimeout: 5 * time.Second,
			ReadTimeout:       10 * time.Second,
			WriteTimeout:      10 * time.Second,
			IdleTimeout:       60 * time.Second,
		}
		logger.Info("initialized Raft consensus store",
			"raft_id", cfg.raftID,
			"raft_listen", raftLis.Addr().String(),
			"raft_peers", len(peerIDs),
			"raft_wal_path", cfg.raftWALPath,
		)
	}

	if cfg.storeReady != nil {
		select {
		case cfg.storeReady <- st:
		default:
		}
	}

	runCtx, cancelRun := context.WithCancel(ctx)
	defer cancelRun()

	authn, err := buildAuthenticator(st, cfg.authMode)
	if err != nil {
		return fmt.Errorf("initialize node authenticator: %w", err)
	}

	rawLis, err := net.Listen("tcp", cfg.listenAddr)
	if err != nil {
		return fmt.Errorf("listen on %q: %w", cfg.listenAddr, err)
	}
	connTracker := newConnTrackingListenerWithLimits(rawLis, cfg.maxConnsPerIP, cfg.maxConnsGlobal)
	lis := connTracker
	defer func() {
		if closeErr := lis.Close(); closeErr != nil && !errors.Is(closeErr, net.ErrClosed) {
			logger.Warn("close listener", "err", closeErr)
		}
	}()

	srvOpts := []server.Option{
		server.WithMaxAllocationsPerNode(cfg.maxIPsPerNode),
		server.WithShutdownCh(runCtx.Done()),
		server.WithAbortSlowClient(connTracker.ClosePeer),
	}
	if cfg.maxConcurrentFullSyncs > 0 {
		srvOpts = append(srvOpts, server.WithMaxConcurrentFullSyncs(cfg.maxConcurrentFullSyncs))
	}
	if cfg.fullSyncHoldTimeout > 0 {
		srvOpts = append(srvOpts, server.WithFullSyncHoldTimeout(cfg.fullSyncHoldTimeout))
	}
	coordSrv, err := server.New(st, authn, srvOpts...)
	if err != nil {
		return fmt.Errorf("initialize coordination server: %w", err)
	}

	grpcOpts := []grpc.ServerOption{
		grpc.MaxConcurrentStreams(8),
		grpc.MaxHeaderListSize(16 << 10),
		grpc.MaxRecvMsgSize(64 << 10),
		grpc.ConnectionTimeout(10 * time.Second),
		grpc.WriteBufferSize(32 << 10),
		grpc.KeepaliveParams(keepalive.ServerParameters{
			MaxConnectionIdle:     5 * time.Minute,
			MaxConnectionAge:      15 * time.Minute,
			MaxConnectionAgeGrace: 10 * time.Second,
			Time:                  30 * time.Second,
			Timeout:               defaultTCPUserTimeout,
		}),
		grpc.KeepaliveEnforcementPolicy(keepalive.EnforcementPolicy{
			MinTime:             15 * time.Second,
			PermitWithoutStream: true,
		}),
	}
	if cfg.tlsCert != "" {
		tlsCfg, err := auth.NewServerTLSConfig(cfg.tlsCert, cfg.tlsKey, cfg.tlsClientCA)
		if err != nil {
			return fmt.Errorf("initialize gRPC TLS config: %w", err)
		}
		if cfg.tlsClientCA != "" && (cfg.authMode == authModeMTLS || cfg.authMode == authModeWGIPOrMTLS) {
			tlsCfg.ClientAuth = tls.VerifyClientCertIfGiven
		}
		grpcOpts = append(grpcOpts, grpc.Creds(credentials.NewTLS(tlsCfg)))
	}

	var stunSrv *stun.Server
	var stunConn *net.UDPConn
	if cfg.stunListenAddr != "" {
		lc := net.ListenConfig{}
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

	var dnsSrv *rcndns.Server
	var dnsConn net.PacketConn
	var centralZone *rcndns.ZoneStore
	var dnsSyncer *dnsync.Syncer
	if cfg.dnsListenAddr != "" {
		lc := net.ListenConfig{}
		pc, err := lc.ListenPacket(runCtx, "udp", cfg.dnsListenAddr)
		if err != nil {
			return fmt.Errorf("listen DNS UDP on %q: %w", cfg.dnsListenAddr, err)
		}
		dnsConn = pc
		centralZone = rcndns.NewCentralRCNZone()
		dnsPort := uint16(cfg.endpointDNSPort)
		if dnsPort == 0 {
			dnsPort = dnsync.DefaultEndpointDNSPort
		}
		dnsSyncer, err = dnsync.New(dnsync.Config{
			Store:           st,
			Zone:            centralZone,
			EndpointDNSPort: dnsPort,
			AddrResolver:    cfg.dnsAddrResolver,
			Logger:          logger,
		})
		if err != nil {
			_ = dnsConn.Close() // Best-effort cleanup on syncer init failure.
			return fmt.Errorf("initialize DNS delegation syncer: %w", err)
		}
		dnsSrv = rcndns.NewServer(rcndns.Config{
			Zone: centralZone,
		})
		defer func() {
			if closeErr := dnsConn.Close(); closeErr != nil && !errors.Is(closeErr, net.ErrClosed) {
				logger.Warn("close DNS UDP listener", "err", closeErr)
			}
		}()
	}

	var allocReaper *reaper.Reaper
	if cfg.enableReaper {
		scrapeFn := cfg.reaperScrape
		var scrapeJitter time.Duration
		if scrapeFn == nil {
			scrapeFn = reaper.HTTPScraper(nil, cfg.endpointMetricsPort)
			scrapeJitter = 50 * time.Millisecond
		}
		allocReaper, err = reaper.New(reaper.Config{
			Store:          st,
			Scrape:         scrapeFn,
			Interval:       cfg.reaperInterval,
			NeglectTTL:     cfg.neglectTTL,
			MaxConcurrency: cfg.reaperConcurrency,
			ScrapeJitter:   scrapeJitter,
			Logger:         logger,
		})
		if err != nil {
			return fmt.Errorf("initialize allocation reaper: %w", err)
		}
	}

	var metricsHTTPServer *http.Server
	var metricsLis net.Listener
	if cfg.metricsListenAddr != "" {
		metricsLis, err = net.Listen("tcp", cfg.metricsListenAddr)
		if err != nil {
			return fmt.Errorf("listen metrics HTTP on %q: %w", cfg.metricsListenAddr, err)
		}
		defer func() {
			if closeErr := metricsLis.Close(); closeErr != nil && !errors.Is(closeErr, net.ErrClosed) {
				logger.Warn("close metrics HTTP listener", "err", closeErr)
			}
		}()
		metricsHTTPServer = newMetricsHTTPServer(st, coordSrv, raftStore)
	}

	grpcServer := grpc.NewServer(grpcOpts...)
	coordSrv.Register(grpcServer)

	refreshInterval := cfg.leaseTTL / 2
	if refreshInterval < time.Second {
		refreshInterval = time.Second
	}

	var wg sync.WaitGroup
	raftErrCh := make(chan error, 2)
	if raftStore != nil {
		wg.Add(2)
		go func() {
			defer wg.Done()
			if err := raftHTTPServer.Serve(raftLis); err != nil && !errors.Is(err, http.ErrServerClosed) {
				raftErrCh <- fmt.Errorf("raft HTTP server: %w", err)
			}
		}()
		go func() {
			defer wg.Done()
			if err := raftStore.Run(runCtx); err != nil && !errors.Is(err, context.Canceled) {
				raftErrCh <- fmt.Errorf("raft node: %w", err)
			}
		}()
		if cfg.raftAddrReady != nil {
			select {
			case cfg.raftAddrReady <- raftLis.Addr().String():
			default:
			}
		}
	}

	wg.Add(1)
	go func() {
		defer wg.Done()
		runLeaseRefresher(runCtx, logger, st, refreshInterval)
	}()

	// Watch for external SQLite writes (e.g. rcn-noc CLI) via SIGHUP and optional
	// background polling when running in standalone SQLite mode. Raft mode owns
	// all mutations through its replicated state machine and skips external DB polling.
	if sqlStore != nil && raftStore == nil {
		sighupCh := cfg.sighupCh
		if sighupCh == nil {
			sigCh := make(chan os.Signal, 1)
			signal.Notify(sigCh, syscall.SIGHUP)
			defer signal.Stop(sigCh)
			sighupCh = sigCh
		}
		wg.Add(1)
		go func() {
			defer wg.Done()
			runSQLiteReloader(runCtx, logger, sqlStore, cfg.sqlitePollInterval, sighupCh)
		}()
		logger.Info("sqlite external-write reloader started", "poll_interval", cfg.sqlitePollInterval)
	}

	stunErrCh := make(chan error, 1)
	if stunSrv != nil {
		wg.Add(1)
		go func() {
			defer wg.Done()
			if err := stunSrv.Serve(runCtx, stunConn); err != nil && !errors.Is(err, context.Canceled) {
				stunErrCh <- err
			}
		}()
		boundSTUNAddr := stunConn.LocalAddr().String()
		if cfg.stunReady != nil {
			select {
			case cfg.stunReady <- boundSTUNAddr:
			default:
			}
		}
		logger.Info("embedded STUN server listening", "addr", boundSTUNAddr)
	}

	dnsErrCh := make(chan error, 2)
	if dnsSrv != nil {
		wg.Add(2)
		go func() {
			defer wg.Done()
			if err := dnsSyncer.Run(runCtx); err != nil && !errors.Is(err, context.Canceled) {
				dnsErrCh <- fmt.Errorf("dns delegation syncer: %w", err)
			}
		}()
		go func() {
			defer wg.Done()
			if err := dnsSrv.Serve(runCtx, dnsConn); err != nil && !errors.Is(err, context.Canceled) {
				dnsErrCh <- err
			}
		}()
		boundDNSAddr := dnsConn.LocalAddr().String()
		if cfg.dnsZoneReady != nil {
			select {
			case cfg.dnsZoneReady <- centralZone:
			default:
			}
		}
		if cfg.dnsSyncerReady != nil {
			select {
			case cfg.dnsSyncerReady <- dnsSyncer:
			default:
			}
		}
		if cfg.dnsReady != nil {
			select {
			case cfg.dnsReady <- boundDNSAddr:
			default:
			}
		}
		logger.Info("embedded internal DNS server listening",
			"addr", boundDNSAddr,
			"endpoint_dns_port", cfg.endpointDNSPort,
		)
	}

	reaperErrCh := make(chan error, 1)
	if allocReaper != nil {
		wg.Add(1)
		go func() {
			defer wg.Done()
			if err := allocReaper.Run(runCtx); err != nil && !errors.Is(err, context.Canceled) {
				reaperErrCh <- err
			}
		}()
		if cfg.reaperReady != nil {
			select {
			case cfg.reaperReady <- allocReaper:
			default:
			}
		}
		logger.Info("allocation TTL & neglect reaper started",
			"reaper_interval", cfg.reaperInterval,
			"neglect_ttl", cfg.neglectTTL,
			"endpoint_metrics_port", cfg.endpointMetricsPort,
		)
	}

	metricsErrCh := make(chan error, 1)
	if metricsHTTPServer != nil {
		wg.Add(1)
		go func() {
			defer wg.Done()
			if err := metricsHTTPServer.Serve(metricsLis); err != nil && !errors.Is(err, http.ErrServerClosed) {
				metricsErrCh <- err
			}
		}()
		boundMetricsAddr := metricsLis.Addr().String()
		if cfg.metricsReady != nil {
			select {
			case cfg.metricsReady <- boundMetricsAddr:
			default:
			}
		}
		logger.Info("metrics HTTP server listening", "addr", boundMetricsAddr)
	}

	serveErrCh := make(chan error, 1)
	go func() {
		serveErrCh <- grpcServer.Serve(lis)
	}()
	if cfg.grpcReady != nil {
		select {
		case cfg.grpcReady <- lis.Addr().String():
		default:
		}
	}

	logger.Info("coordination server listening",
		"addr", lis.Addr().String(),
		"auth_mode", cfg.authMode,
		"tls_enabled", cfg.tlsCert != "",
		"mtls_enabled", cfg.tlsClientCA != "",
		"lease_ttl", cfg.leaseTTL,
		"refresh_interval", refreshInterval,
		"max_ips_per_node", cfg.maxIPsPerNode,
	)

	var serveErr error
	var stunErr error
	var dnsErr error
	var reaperErr error
	var raftErr error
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
	shutdownRaftHTTP := func() {
		if raftHTTPServer == nil {
			return
		}
		shutdownCtx, shutdownCancel := context.WithTimeout(context.Background(), 5*time.Second)
		defer shutdownCancel()
		if err := raftHTTPServer.Shutdown(shutdownCtx); err != nil && !errors.Is(err, http.ErrServerClosed) {
			logger.Warn("shutdown raft HTTP server", "err", err)
		}
	}
	gracefulStopTimeout := cfg.grpcGracefulStopTimeout
	if gracefulStopTimeout <= 0 {
		gracefulStopTimeout = defaultGRPCGracefulStopTimeout
	}
	stopGRPC := func() {
		done := make(chan struct{})
		go func() {
			grpcServer.GracefulStop()
			close(done)
		}()
		timer := time.NewTimer(gracefulStopTimeout)
		defer timer.Stop()
		select {
		case <-done:
		case <-timer.C:
			logger.Warn("gRPC GracefulStop timed out; forcing immediate Stop")
			connTracker.CloseAll()
			grpcServer.Stop()
			<-done
		}
	}
	select {
	case <-ctx.Done():
		logger.Info("shutting down coordination server")
		cancelRun()
		shutdownMetricsHTTP()
		shutdownRaftHTTP()
		stopGRPC()
		serveErr = <-serveErrCh
	case serveErr = <-serveErrCh:
		cancelRun()
		shutdownMetricsHTTP()
		shutdownRaftHTTP()
	case stunErr = <-stunErrCh:
		logger.Error("embedded STUN server exited unexpectedly", "err", stunErr)
		cancelRun()
		shutdownMetricsHTTP()
		shutdownRaftHTTP()
		stopGRPC()
		serveErr = <-serveErrCh
	case dnsErr = <-dnsErrCh:
		logger.Error("embedded DNS server exited unexpectedly", "err", dnsErr)
		cancelRun()
		shutdownMetricsHTTP()
		shutdownRaftHTTP()
		stopGRPC()
		serveErr = <-serveErrCh
	case reaperErr = <-reaperErrCh:
		logger.Error("allocation reaper exited unexpectedly", "err", reaperErr)
		cancelRun()
		shutdownMetricsHTTP()
		shutdownRaftHTTP()
		stopGRPC()
		serveErr = <-serveErrCh
	case raftErr = <-raftErrCh:
		logger.Error("raft subsystem exited unexpectedly", "err", raftErr)
		cancelRun()
		shutdownMetricsHTTP()
		shutdownRaftHTTP()
		stopGRPC()
		serveErr = <-serveErrCh
	case metricsErr = <-metricsErrCh:
		logger.Error("metrics HTTP server exited unexpectedly", "err", metricsErr)
		cancelRun()
		shutdownMetricsHTTP()
		shutdownRaftHTTP()
		stopGRPC()
		serveErr = <-serveErrCh
	}

	wg.Wait()
	if allocReaper != nil {
		rs := allocReaper.Stats()
		logger.Info("allocation TTL & neglect reaper stopped",
			"sweeps", rs.Sweeps,
			"neglect_revocations", rs.NeglectRevocations,
			"allocations_evaluated", rs.AllocationsEvaluated,
			"allocations_deallocated", rs.AllocationsDeallocated,
		)
	}
	if stunSrv != nil {
		logger.Info("embedded STUN server stopped",
			"requests", stunSrv.Requests.Load(),
			"responses", stunSrv.Responses.Load(),
			"invalid_packets", stunSrv.InvalidPackets.Load(),
		)
	}
	if dnsSrv != nil {
		st := dnsSrv.Stats()
		logger.Info("embedded internal DNS server stopped",
			"queries", st.Queries,
			"authoritative_answers", st.AuthoritativeAnswers,
			"delegated_forwards", st.DelegatedForwards,
			"delegation_failures", st.DelegationFailures,
			"nxdomains", st.NXDomains,
			"form_errors", st.FormErrors,
			"delegation_syncs", dnsSyncer.SyncCount.Load(),
			"delegated_users", dnsSyncer.DelegatedUsers.Load(),
		)
	}
	if stunErr == nil {
		select {
		case stunErr = <-stunErrCh:
		default:
		}
	}
	if dnsErr == nil {
		select {
		case dnsErr = <-dnsErrCh:
		default:
		}
	}
	if reaperErr == nil {
		select {
		case reaperErr = <-reaperErrCh:
		default:
		}
	}
	if raftErr == nil {
		select {
		case raftErr = <-raftErrCh:
		default:
		}
	}
	if metricsErr == nil {
		select {
		case metricsErr = <-metricsErrCh:
		default:
		}
	}

	if serveErr != nil && !errors.Is(serveErr, grpc.ErrServerStopped) {
		return fmt.Errorf("serve gRPC: %w", serveErr)
	}
	if stunErr != nil {
		return fmt.Errorf("serve STUN: %w", stunErr)
	}
	if dnsErr != nil {
		return fmt.Errorf("serve DNS: %w", dnsErr)
	}
	if reaperErr != nil {
		return fmt.Errorf("run reaper: %w", reaperErr)
	}
	if raftErr != nil {
		return fmt.Errorf("run raft: %w", raftErr)
	}
	if metricsErr != nil {
		return fmt.Errorf("serve metrics: %w", metricsErr)
	}
	return nil
}

func newMetricsHTTPServer(st store.Store, coordSrv *server.Server, raftStore *raft.RaftStore) *http.Server {
	return &http.Server{
		Handler:           newMetricsHandler(st, coordSrv, raftStore),
		ReadHeaderTimeout: 5 * time.Second,
		ReadTimeout:       5 * time.Second,
		WriteTimeout:      5 * time.Second,
		IdleTimeout:       30 * time.Second,
		MaxHeaderBytes:    4096,
	}
}

type latestEpochReader interface {
	LatestEpoch() uint64
}

// parseKeyTableMetrics extracts epoch (field 1), expires_at_unix (field 3), and
// repeated peer record count (field 4) directly from a serialized rcnpb.KeyTable
// protobuf payload without allocating per-peer structs.
func parseKeyTableMetrics(b []byte) (epoch uint64, expiresAtUnix int64, peerCount int, ok bool) {
	if len(b) == 0 {
		return 0, 0, 0, false
	}
	for len(b) > 0 {
		tag, n := binary.Uvarint(b)
		if n <= 0 {
			return 0, 0, 0, false
		}
		b = b[n:]
		fieldNum := tag >> 3
		wireType := tag & 0x7
		switch wireType {
		case 0: // varint
			val, vn := binary.Uvarint(b)
			if vn <= 0 {
				return 0, 0, 0, false
			}
			b = b[vn:]
			switch fieldNum {
			case 1:
				epoch = val
			case 3:
				expiresAtUnix = int64(val)
			}
		case 1: // 64-bit
			if len(b) < 8 {
				return 0, 0, 0, false
			}
			b = b[8:]
		case 2: // length-delimited
			length, ln := binary.Uvarint(b)
			if ln <= 0 || length > uint64(len(b)-ln) {
				return 0, 0, 0, false
			}
			b = b[ln+int(length):]
			if fieldNum == 4 {
				peerCount++
			}
		case 5: // 32-bit
			if len(b) < 4 {
				return 0, 0, 0, false
			}
			b = b[4:]
		default:
			return 0, 0, 0, false
		}
	}
	return epoch, expiresAtUnix, peerCount, true
}

func newMetricsHandler(st store.Store, coordSrv *server.Server, raftStore *raft.RaftStore) http.Handler {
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
			epoch        uint64
			leaseExpires int64
			peersTotal   int
			raftEnabled  int
			raftIsLeader int
			raftTerm     uint64
			raftApplied  uint64
			srvStats     server.Stats
		)

		if st != nil {
			parsed := false
			if latest := st.Latest(); latest != nil {
				if ep, exp, peers, ok := parseKeyTableMetrics(latest.GetCanonicalPayload()); ok {
					epoch = ep
					leaseExpires = exp
					peersTotal = peers
					parsed = true
				}
			}
			if !parsed {
				if er, ok := st.(latestEpochReader); ok {
					epoch = er.LatestEpoch()
				}
				if peers, err := st.ListPeers(); err == nil {
					peersTotal = len(peers)
				}
			}
		}

		if raftStore != nil {
			raftEnabled = 1
			rs := raftStore.Node().Status()
			if rs.Role == raft.RoleLeader {
				raftIsLeader = 1
			}
			raftTerm = rs.Term
			raftApplied = rs.LastApplied
		} else {
			raftIsLeader = 1
		}

		if coordSrv != nil {
			srvStats = coordSrv.Stats()
		}

		var buf bytes.Buffer
		_, _ = fmt.Fprintf(&buf, "# HELP rcn_coord_up Whether the RCN coordination server is up.\n")
		_, _ = fmt.Fprintf(&buf, "# TYPE rcn_coord_up gauge\n")
		_, _ = fmt.Fprintf(&buf, "rcn_coord_up 1\n")
		_, _ = fmt.Fprintf(&buf, "# HELP rcn_coord_epoch Current authoritative KeyTable epoch.\n")
		_, _ = fmt.Fprintf(&buf, "# TYPE rcn_coord_epoch gauge\n")
		_, _ = fmt.Fprintf(&buf, "rcn_coord_epoch %d\n", epoch)
		_, _ = fmt.Fprintf(&buf, "# HELP rcn_coord_lease_expires_unix Unix timestamp when the current KeyTable lease expires (0 if unavailable).\n")
		_, _ = fmt.Fprintf(&buf, "# TYPE rcn_coord_lease_expires_unix gauge\n")
		_, _ = fmt.Fprintf(&buf, "rcn_coord_lease_expires_unix %d\n", leaseExpires)
		_, _ = fmt.Fprintf(&buf, "# HELP rcn_coord_peers_total Number of active enrolled peers in the current KeyTable.\n")
		_, _ = fmt.Fprintf(&buf, "# TYPE rcn_coord_peers_total gauge\n")
		_, _ = fmt.Fprintf(&buf, "rcn_coord_peers_total %d\n", peersTotal)
		_, _ = fmt.Fprintf(&buf, "# HELP rcn_coord_raft_enabled Whether Raft consensus mode is enabled (1 = Raft, 0 = standalone).\n")
		_, _ = fmt.Fprintf(&buf, "# TYPE rcn_coord_raft_enabled gauge\n")
		_, _ = fmt.Fprintf(&buf, "rcn_coord_raft_enabled %d\n", raftEnabled)
		_, _ = fmt.Fprintf(&buf, "# HELP rcn_coord_raft_is_leader Whether this coordinator is the active leader (1 = Raft leader or standalone, 0 = follower/candidate).\n")
		_, _ = fmt.Fprintf(&buf, "# TYPE rcn_coord_raft_is_leader gauge\n")
		_, _ = fmt.Fprintf(&buf, "rcn_coord_raft_is_leader %d\n", raftIsLeader)
		_, _ = fmt.Fprintf(&buf, "# HELP rcn_coord_raft_term Current Raft consensus term (0 in standalone mode).\n")
		_, _ = fmt.Fprintf(&buf, "# TYPE rcn_coord_raft_term gauge\n")
		_, _ = fmt.Fprintf(&buf, "rcn_coord_raft_term %d\n", raftTerm)
		_, _ = fmt.Fprintf(&buf, "# HELP rcn_coord_raft_last_applied Highest Raft log index applied to the state machine (0 in standalone mode).\n")
		_, _ = fmt.Fprintf(&buf, "# TYPE rcn_coord_raft_last_applied gauge\n")
		_, _ = fmt.Fprintf(&buf, "rcn_coord_raft_last_applied %d\n", raftApplied)
		_, _ = fmt.Fprintf(&buf, "# HELP rcn_coord_full_syncs_served_total Total number of full KeyTable snapshots served.\n")
		_, _ = fmt.Fprintf(&buf, "# TYPE rcn_coord_full_syncs_served_total counter\n")
		_, _ = fmt.Fprintf(&buf, "rcn_coord_full_syncs_served_total %d\n", srvStats.FullSyncsServed)
		_, _ = fmt.Fprintf(&buf, "# HELP rcn_coord_deltas_served_total Total number of incremental KeyTable deltas served.\n")
		_, _ = fmt.Fprintf(&buf, "# TYPE rcn_coord_deltas_served_total counter\n")
		_, _ = fmt.Fprintf(&buf, "rcn_coord_deltas_served_total %d\n", srvStats.DeltasServed)
		_, _ = fmt.Fprintf(&buf, "# HELP rcn_coord_full_sync_backpressure_drops_total Total number of full KeyTable sync requests dropped due to concurrency backpressure.\n")
		_, _ = fmt.Fprintf(&buf, "# TYPE rcn_coord_full_sync_backpressure_drops_total counter\n")
		_, _ = fmt.Fprintf(&buf, "rcn_coord_full_sync_backpressure_drops_total %d\n", srvStats.FullSyncBackpressureDrops)

		w.Header().Set("Content-Type", metricsContentType)
		if r.Method == http.MethodHead {
			w.WriteHeader(http.StatusOK)
			return
		}
		_, _ = buf.WriteTo(w)
	})
}

func loadOrCreateSigner(logger *slog.Logger, cfg config) (*keytable.SignerV1, error) {
	if cfg.keyFile == "" {
		signer, err := keytable.GenerateSignerV1(cfg.keyID)
		if err != nil {
			return nil, fmt.Errorf("generate ephemeral signer: %w", err)
		}
		logger.Info("generated ephemeral signing key", "key_id", signer.KeyID())
		return signer, nil
	}

	signer, err := keytable.LoadSignerV1(cfg.keyFile)
	if err == nil {
		logger.Info("loaded persistent signing key", "key_id", signer.KeyID(), "key_file", cfg.keyFile)
		return signer, nil
	}
	if !errors.Is(err, os.ErrNotExist) || !cfg.autoGenKey {
		return nil, fmt.Errorf("load signer %q: %w", cfg.keyFile, err)
	}

	signer, err = keytable.GenerateSignerV1(cfg.keyID)
	if err != nil {
		return nil, fmt.Errorf("generate signer: %w", err)
	}
	if err := keytable.SaveSignerV1(cfg.keyFile, signer); err != nil {
		return nil, fmt.Errorf("save signer %q: %w", cfg.keyFile, err)
	}
	logger.Info("generated and persisted new signing key", "key_id", signer.KeyID(), "key_file", cfg.keyFile)
	return signer, nil
}

func runLeaseRefresher(ctx context.Context, logger *slog.Logger, st store.Store, interval time.Duration) {
	ticker := time.NewTicker(interval)
	defer ticker.Stop()

	for {
		select {
		case <-ctx.Done():
			return
		case <-ticker.C:
			if _, err := st.RefreshLease(); err != nil {
				if errors.Is(err, raft.ErrNotLeader) {
					logger.Debug("skip lease refresh on Raft follower", "err", err)
					continue
				}
				logger.Error("refresh key table lease", "err", err)
				continue
			}
			logger.Info("refreshed key table lease")
		}
	}
}

func runSQLiteReloader(
	ctx context.Context,
	logger *slog.Logger,
	st *store.SQLiteStore,
	pollInterval time.Duration,
	sighupCh <-chan os.Signal,
) {
	var tickC <-chan time.Time
	if pollInterval > 0 {
		ticker := time.NewTicker(pollInterval)
		defer ticker.Stop()
		tickC = ticker.C
	}

	reload := func(trigger string) {
		reloaded, epoch, err := st.ReloadIfStale()
		if err != nil {
			logger.Error("reload sqlite store", "trigger", trigger, "err", err)
			return
		}
		if reloaded {
			logger.Info("reloaded sqlite store from external writer", "trigger", trigger, "epoch", epoch)
		}
	}

	for {
		select {
		case <-ctx.Done():
			return
		case _, ok := <-sighupCh:
			if !ok {
				sighupCh = nil
				continue
			}
			reload("sighup")
		case <-tickC:
			reload("poll")
		}
	}
}

func publicKeyFingerprints(pk *keytable.PublicKeyV1) (ecdsaFP, mldsaFP string, err error) {
	ecdsaDER, err := x509.MarshalPKIXPublicKey(pk.ECDSA)
	if err != nil {
		return "", "", fmt.Errorf("marshal ECDSA public key: %w", err)
	}
	ecdsaSum := sha256.Sum256(ecdsaDER)
	mldsaSum := sha256.Sum256(pk.MLDSA.Bytes())
	return hex.EncodeToString(ecdsaSum[:]), hex.EncodeToString(mldsaSum[:]), nil
}

// connTrackingListener wraps a net.Listener and indexes active connections by
// RemoteAddr().String() so stalled slowloris peers can be forcibly disconnected
// by peer address without touching gRPC ServerStream concurrently. It also
// enforces per-IP and global concurrent TCP connection limits inside Accept
// before gRPC allocates HTTP/2 transport state or subscriber slots.
type connTrackingListener struct {
	net.Listener

	maxPerIP  int
	maxGlobal int

	mu          sync.Mutex
	closed      bool
	conns       map[string]map[*trackedConn]struct{}
	countByIP   map[string]int
	totalActive int
}

func newConnTrackingListener(inner net.Listener) *connTrackingListener {
	return newConnTrackingListenerWithLimits(inner, defaultMaxConnsPerIP, defaultMaxConnsGlobal)
}

func newConnTrackingListenerWithLimits(inner net.Listener, maxPerIP, maxGlobal int) *connTrackingListener {
	if maxPerIP <= 0 {
		maxPerIP = defaultMaxConnsPerIP
	}
	if maxGlobal <= 0 {
		maxGlobal = defaultMaxConnsGlobal
	}
	return &connTrackingListener{
		Listener:  inner,
		maxPerIP:  maxPerIP,
		maxGlobal: maxGlobal,
		conns:     make(map[string]map[*trackedConn]struct{}),
		countByIP: make(map[string]int),
	}
}

func peerIPBucket(addr netip.Addr) string {
	addr = addr.Unmap()
	if addr.Is6() && !addr.IsLoopback() {
		return netip.PrefixFrom(addr, 64).Masked().String()
	}
	return addr.String()
}

func extractPeerIP(ra net.Addr) string {
	if ra == nil {
		return ""
	}
	if tcpAddr, ok := ra.(*net.TCPAddr); ok && len(tcpAddr.IP) > 0 {
		if addr, ok := netip.AddrFromSlice(tcpAddr.IP); ok {
			return peerIPBucket(addr)
		}
		return tcpAddr.IP.String()
	}
	raw := ra.String()
	if raw == "" {
		return ""
	}
	host, _, err := net.SplitHostPort(raw)
	if err != nil {
		host = raw
	}
	if addr, err := netip.ParseAddr(host); err == nil {
		return peerIPBucket(addr)
	}
	return host
}

func (l *connTrackingListener) Close() error {
	l.mu.Lock()
	l.closed = true
	l.mu.Unlock()
	return l.Listener.Close()
}

func (l *connTrackingListener) Accept() (net.Conn, error) {
	for {
		conn, err := l.Listener.Accept()
		if err != nil {
			return nil, err
		}
		var peerAddr, peerIP string
		if ra := conn.RemoteAddr(); ra != nil {
			peerAddr = ra.String()
			peerIP = extractPeerIP(ra)
		}
		tc := &trackedConn{
			Conn:     conn,
			listener: l,
			peerAddr: peerAddr,
			peerIP:   peerIP,
		}
		if !l.tryRegister(tc) {
			_ = conn.Close()
			continue
		}
		_ = setTCPUserTimeout(conn, defaultTCPUserTimeout)
		return tc, nil
	}
}

func (l *connTrackingListener) tryRegister(tc *trackedConn) bool {
	l.mu.Lock()
	defer l.mu.Unlock()

	if l.closed {
		return false
	}
	if l.maxGlobal > 0 && l.totalActive >= l.maxGlobal {
		return false
	}
	if tc.peerIP != "" && l.maxPerIP > 0 && l.countByIP[tc.peerIP] >= l.maxPerIP {
		return false
	}
	l.totalActive++
	if tc.peerIP != "" {
		l.countByIP[tc.peerIP]++
	}
	set := l.conns[tc.peerAddr]
	if set == nil {
		set = make(map[*trackedConn]struct{}, 1)
		l.conns[tc.peerAddr] = set
	}
	set[tc] = struct{}{}
	tc.tracked = true
	return true
}

func (l *connTrackingListener) removeLocked(tc *trackedConn) {
	if !tc.tracked {
		return
	}
	tc.tracked = false
	l.totalActive--
	if tc.peerIP != "" {
		l.countByIP[tc.peerIP]--
		if l.countByIP[tc.peerIP] <= 0 {
			delete(l.countByIP, tc.peerIP)
		}
	}
	if set := l.conns[tc.peerAddr]; set != nil {
		delete(set, tc)
		if len(set) == 0 {
			delete(l.conns, tc.peerAddr)
		}
	}
}

func (l *connTrackingListener) remove(tc *trackedConn) {
	l.mu.Lock()
	l.removeLocked(tc)
	l.mu.Unlock()
}

// CloseAll atomically removes all tracked active connections and forcibly
// closes each underlying connection so pre-handshake sockets unblock shutdown.
func (l *connTrackingListener) CloseAll() {
	l.mu.Lock()
	var toClose []*trackedConn
	if l.totalActive > 0 {
		toClose = make([]*trackedConn, 0, l.totalActive)
		for _, set := range l.conns {
			for tc := range set {
				toClose = append(toClose, tc)
				l.removeLocked(tc)
			}
		}
	}
	l.mu.Unlock()

	for _, tc := range toClose {
		_ = tc.Close()
	}
}

// ClosePeer forcibly closes all active connections currently tracked for addr.
func (l *connTrackingListener) ClosePeer(addr string) {
	if addr == "" {
		return
	}
	l.mu.Lock()
	set := l.conns[addr]
	var toClose []*trackedConn
	if len(set) > 0 {
		toClose = make([]*trackedConn, 0, len(set))
		for tc := range set {
			toClose = append(toClose, tc)
			l.removeLocked(tc)
		}
	}
	l.mu.Unlock()

	for _, tc := range toClose {
		_ = tc.Close()
	}
}

type trackedConn struct {
	net.Conn
	listener *connTrackingListener
	peerAddr string
	peerIP   string
	tracked  bool
	once     sync.Once
}

func (c *trackedConn) Close() error {
	c.once.Do(func() {
		if c.listener != nil {
			c.listener.remove(c)
		}
	})
	return c.Conn.Close()
}
