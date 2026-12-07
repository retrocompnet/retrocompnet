// The coord command runs the Retrocomp Network (RCN) Central Coordination
// Server, publishing hybrid-signed (ECDSA P-384 + ML-DSA-65) KeyTables,
// serving client IP allocations over gRPC, and optionally answering RFC 5389
// STUN Binding Requests for NAT underlay discovery.
package main

import (
	"context"
	"crypto/sha256"
	"crypto/tls"
	"crypto/x509"
	"encoding/hex"
	"errors"
	"flag"
	"fmt"
	"log/slog"
	"net"
	"net/http"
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
)

var (
	listenAddr             = flag.String("listen", ":9443", "gRPC listen address")
	stunListenAddr         = flag.String("stun-listen", ":3478", "UDP listen address for embedded RFC 5389 STUN server (empty disables STUN)")
	dnsListenAddr          = flag.String("dns-listen", "", "UDP listen address for embedded internal RCN DNS server (empty disables DNS)")
	endpointDNSPort        = flag.Uint("endpoint-dns-port", uint(dnsync.DefaultEndpointDNSPort), "UDP port where enrolled endpoints serve delegated user DNS zones")
	dbPath                 = flag.String("db-path", "", "SQLite database path (empty uses an ephemeral in-memory store)")
	sqlitePollInterval     = flag.Duration("sqlite-poll-interval", time.Second, "interval to poll SQLite for external writes such as rcn-noc (<= 0 disables polling; SIGHUP always triggers reload)")
	keyFile                = flag.String("key-file", "", "persistent CRYPTO_SUITE_VERSION_V1 signing key file (empty generates an ephemeral key)")
	autoGenKey             = flag.Bool("auto-gen-key", true, "generate and save --key-file if it does not yet exist")
	pubOut                 = flag.String("pub-out", "", "optional path to export the pinned CRYPTO_SUITE_VERSION_V1 public key bundle")
	leaseTTL               = flag.Duration("lease-ttl", 24*time.Hour, "KeyTable lease validity duration")
	keyID                  = flag.String("key-id", "coord-v1", "CRYPTO_SUITE_VERSION_V1 signing key identifier")
	maxIPsPerNode          = flag.Int("max-ips-per-node", server.DefaultMaxAllocationsPerNode, "maximum client overlay IPs per enrolled node")
	tlsCert                = flag.String("tls-cert", "", "optional PEM server certificate file for gRPC TLS/mTLS")
	tlsKey                 = flag.String("tls-key", "", "optional PEM server private key file for gRPC TLS/mTLS")
	tlsClientCA            = flag.String("tls-client-ca", "", "optional PEM client CA bundle for gRPC mTLS verification")
	authMode               = flag.String("auth-mode", authModeWGIP, "node authentication mode: wg-ip, mtls, or wg-ip-or-mtls")
	enableReaper           = flag.Bool("enable-reaper", false, "enable automated client IP allocation TTL and 30-day peer neglect reaper")
	reaperInterval         = flag.Duration("reaper-interval", reaper.DefaultInterval, "interval between allocation TTL and neglect reaper sweeps")
	neglectTTL             = flag.Duration("neglect-ttl", reaper.DefaultNeglectTTL, "duration an unreachable peer may remain active before neglect revocation")
	endpointMetricsPort    = flag.Int("endpoint-metrics-port", reaper.DefaultEndpointMetricsPort, "TCP port where enrolled endpoints serve /metrics for the reaper")
	compactBroadcast       = flag.Bool("compact-broadcast", false, "omit 1,568-byte ML-KEM-1024 public keys from broadcast KeyTables and deltas (peers fetch on demand via GetPeerMLKEMKey)")
	maxConcurrentFullSyncs = flag.Int("max-concurrent-full-syncs", server.DefaultMaxConcurrentFullSyncs, "maximum concurrent full KeyTable snapshot syncs served simultaneously")
	reaperConcurrency      = flag.Int("reaper-concurrency", reaper.DefaultMaxConcurrency, "maximum concurrent endpoint metrics scrapes during a reaper sweep")
	raftID                 = flag.Uint64("raft-id", 0, "Raft cluster node ID (0 disables Raft and runs in standalone single-node mode)")
	raftListen             = flag.String("raft-listen", "", "HTTP/TLS listen address for Raft peer RPCs (e.g. :9444)")
	raftPeers              = flag.String("raft-peers", "", "comma-separated id=url list of Raft cluster peers (e.g. 1=https://c1:9444,2=https://c2:9444,3=https://c3:9444)")
	raftWALPath            = flag.String("raft-wal-path", "", "optional SQLite Raft WAL database path (empty uses ephemeral in-memory Raft log)")
	raftTLSCA              = flag.String("raft-tls-ca", "", "optional dedicated PEM CA bundle for Raft peer mTLS verification (defaults to --tls-client-ca when TLS is enabled)")
)

type config struct {
	listenAddr             string
	stunListenAddr         string
	dnsListenAddr          string
	endpointDNSPort        uint
	dnsAddrResolver        func(peer *rcnpb.PeerRecord) string
	dnsReady               chan<- string
	dnsZoneReady           chan<- *rcndns.ZoneStore
	dnsSyncerReady         chan<- *dnsync.Syncer
	storeReady             chan<- store.Store
	dbPath                 string
	sqlitePollInterval     time.Duration
	sighupCh               <-chan os.Signal
	keyFile                string
	autoGenKey             bool
	pubOut                 string
	leaseTTL               time.Duration
	keyID                  string
	maxIPsPerNode          int
	compactBroadcast       bool
	maxConcurrentFullSyncs int
	reaperConcurrency      int
	tlsCert                string
	tlsKey                 string
	tlsClientCA            string
	authMode               string
	enableReaper           bool
	reaperInterval         time.Duration
	neglectTTL             time.Duration
	endpointMetricsPort    int
	reaperScrape           reaper.ScrapeFunc
	reaperReady            chan<- *reaper.Reaper
	raftID                 uint64
	raftListen             string
	raftPeers              string
	raftWALPath            string
	raftTLSCA              string
	raftAddrReady          chan<- string
	grpcReady              chan<- string
	stunReady              chan<- string
}

func main() {
	flag.Parse()

	logger := slog.New(slog.NewTextHandler(os.Stderr, &slog.HandlerOptions{Level: slog.LevelInfo}))
	ctx, stop := signal.NotifyContext(context.Background(), syscall.SIGINT, syscall.SIGTERM)
	defer stop()

	cfg := config{
		listenAddr:             *listenAddr,
		stunListenAddr:         *stunListenAddr,
		dnsListenAddr:          *dnsListenAddr,
		endpointDNSPort:        *endpointDNSPort,
		dbPath:                 *dbPath,
		sqlitePollInterval:     *sqlitePollInterval,
		keyFile:                *keyFile,
		autoGenKey:             *autoGenKey,
		pubOut:                 *pubOut,
		leaseTTL:               *leaseTTL,
		keyID:                  *keyID,
		maxIPsPerNode:          *maxIPsPerNode,
		tlsCert:                *tlsCert,
		tlsKey:                 *tlsKey,
		tlsClientCA:            *tlsClientCA,
		authMode:               *authMode,
		enableReaper:           *enableReaper,
		reaperInterval:         *reaperInterval,
		neglectTTL:             *neglectTTL,
		endpointMetricsPort:    *endpointMetricsPort,
		compactBroadcast:       *compactBroadcast,
		maxConcurrentFullSyncs: *maxConcurrentFullSyncs,
		reaperConcurrency:      *reaperConcurrency,
		raftID:                 *raftID,
		raftListen:             *raftListen,
		raftPeers:              *raftPeers,
		raftWALPath:            *raftWALPath,
		raftTLSCA:              *raftTLSCA,
	}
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

		raftTransport, err = raft.NewHTTPTransport(raft.HTTPTransportConfig{
			PeerAddrs:       peerMap,
			ClientTLS:       raftClientTLS,
			RequirePeerCert: raftServerTLS != nil,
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

	srvOpts := []server.Option{
		server.WithMaxAllocationsPerNode(cfg.maxIPsPerNode),
		server.WithShutdownCh(runCtx.Done()),
	}
	if cfg.maxConcurrentFullSyncs > 0 {
		srvOpts = append(srvOpts, server.WithMaxConcurrentFullSyncs(cfg.maxConcurrentFullSyncs))
	}
	coordSrv, err := server.New(st, authn, srvOpts...)
	if err != nil {
		return fmt.Errorf("initialize coordination server: %w", err)
	}

	var grpcOpts []grpc.ServerOption
	if cfg.tlsCert != "" {
		tlsCfg, err := auth.NewServerTLSConfig(cfg.tlsCert, cfg.tlsKey, cfg.tlsClientCA)
		if err != nil {
			return fmt.Errorf("initialize gRPC TLS config: %w", err)
		}
		if cfg.tlsClientCA != "" && cfg.authMode == authModeWGIPOrMTLS {
			tlsCfg.ClientAuth = tls.VerifyClientCertIfGiven
		}
		grpcOpts = append(grpcOpts, grpc.Creds(credentials.NewTLS(tlsCfg)))
	}

	lis, err := net.Listen("tcp", cfg.listenAddr)
	if err != nil {
		return fmt.Errorf("listen on %q: %w", cfg.listenAddr, err)
	}
	defer func() {
		if closeErr := lis.Close(); closeErr != nil && !errors.Is(closeErr, net.ErrClosed) {
			logger.Warn("close listener", "err", closeErr)
		}
	}()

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
	stopGRPC := func() {
		done := make(chan struct{})
		go func() {
			grpcServer.GracefulStop()
			close(done)
		}()
		timer := time.NewTimer(5 * time.Second)
		defer timer.Stop()
		select {
		case <-done:
		case <-timer.C:
			logger.Warn("gRPC GracefulStop timed out; forcing immediate Stop")
			grpcServer.Stop()
			<-done
		}
	}
	select {
	case <-ctx.Done():
		logger.Info("shutting down coordination server")
		cancelRun()
		shutdownRaftHTTP()
		stopGRPC()
		serveErr = <-serveErrCh
	case serveErr = <-serveErrCh:
		cancelRun()
		shutdownRaftHTTP()
	case stunErr = <-stunErrCh:
		logger.Error("embedded STUN server exited unexpectedly", "err", stunErr)
		cancelRun()
		shutdownRaftHTTP()
		stopGRPC()
		serveErr = <-serveErrCh
	case dnsErr = <-dnsErrCh:
		logger.Error("embedded DNS server exited unexpectedly", "err", dnsErr)
		cancelRun()
		shutdownRaftHTTP()
		stopGRPC()
		serveErr = <-serveErrCh
	case reaperErr = <-reaperErrCh:
		logger.Error("allocation reaper exited unexpectedly", "err", reaperErr)
		cancelRun()
		shutdownRaftHTTP()
		stopGRPC()
		serveErr = <-serveErrCh
	case raftErr = <-raftErrCh:
		logger.Error("raft subsystem exited unexpectedly", "err", raftErr)
		cancelRun()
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
	return nil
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
