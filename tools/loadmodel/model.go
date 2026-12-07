// Package loadmodel measures exact wire sizes and cryptographic timings from
// Retrocomp Network (RCN) protocol packages and computes bandwidth, packet-rate,
// CPU, memory, and scaling-cliff projections across network sizes.
package loadmodel

import (
	"bytes"
	"compress/gzip"
	"crypto/sha256"
	"encoding/binary"
	"fmt"
	"math"
	"net/netip"
	"runtime"
	"time"

	"google.golang.org/protobuf/proto"

	"retrocomp.network/coord/stun"
	"retrocomp.network/endpoint/pqdaemon"
	rcnpb "retrocomp.network/librcn-api"
	"retrocomp.network/pkg/dns"
	"retrocomp.network/pkg/keytable"
	"retrocomp.network/pkg/pqpsk"
	"retrocomp.network/relay"
)

// Protocol transport, framing, and hardware budget constants.
const (
	// IPv4UDPHeaderBytes is the fixed IPv4 (20 B) + UDP (8 B) wire overhead.
	IPv4UDPHeaderBytes = 28

	// GRPCDefaultMaxMsgBytes is gRPC-Go's default 4 MiB maximum receive message limit.
	GRPCDefaultMaxMsgBytes = 4 * 1024 * 1024

	// WireGuard RFC/whitepaper fixed IPv4/UDP payload sizes (bytes).
	WGHandshakeInitPayloadBytes = 148
	WGHandshakeRespPayloadBytes = 92
	WGKeepalivePayloadBytes     = 32
	WGDataEncapPayloadBytes     = 32

	// WireGuard wire packet sizes including IPv4 + UDP headers (bytes).
	WGHandshakeInitWireBytes = WGHandshakeInitPayloadBytes + IPv4UDPHeaderBytes // 176 B
	WGHandshakeRespWireBytes = WGHandshakeRespPayloadBytes + IPv4UDPHeaderBytes // 120 B
	WGKeepaliveWireBytes     = WGKeepalivePayloadBytes + IPv4UDPHeaderBytes     // 60 B
	WGDataEncapWireBytes     = WGDataEncapPayloadBytes + IPv4UDPHeaderBytes     // 60 B

	// WGRekeyIntervalSeconds is WireGuard's REKEY_AFTER_TIME (120 seconds).
	WGRekeyIntervalSeconds = 120.0

	// DefaultBenchmarkIterations is the number of timed iterations per primitive
	// in BenchmarkCryptoPrimitives.
	DefaultBenchmarkIterations = 20

	// TCP/TLS/HTTP2 framing assumptions for gRPC streams and HTTP scrapes.
	tcpSegmentPayloadBytes = 1400.0
	tcpFrameOverheadBytes  = 54.0 // 20B IPv4 + 20B TCP + ~14B TLS/HTTP2 record framing.
	tcpAckWireBytes        = 52.0 // 20B IPv4 + 20B TCP + 12B TCP timestamps option.

	// Auxiliary control-plane RPC framing estimates (wire bytes).
	churnRPCReqWireBytes    = 320.0 // UpdateUnderlay / IPAllocation gRPC request + TLS/TCP.
	churnRPCRespWireBytes   = 220.0 // gRPC acknowledgement + TLS/TCP.
	reaperHTTPReqWireBytes  = 180.0 // HTTP GET /metrics request + TCP framing.
	lazyMLKEMFetchWireBytes = 1720.0

	// Endpoint memory estimates (bytes).
	endpointBaseRAMBytes             = 24 * 1024 * 1024 // Go runtime + endpoint + SQLite + UI.
	endpointEagerPeerRAMBytes        = 8704             // ~8.5 KiB/peer (proto + parsed ML-KEM + maps + kernel wg0 + sync buffer).
	endpointCompactIdlePeerRAMBytes  = 1536             // ~1.5 KiB/peer (compact proto + maps + kernel wg0).
	endpointCompactActivePeerRAMByte = 6144             // ~6.0 KiB/active peer (cached ML-KEM key + pqdaemon state).

	// Raspberry Pi 3 / Pi Zero 2 W feasibility thresholds.
	piOverloadWGSyncPerSec     = 2.0
	piDegradedWGSyncPerSec     = 0.5
	piOverloadTotalKBps        = 8000.0 // 64 Mbps sustained on 100 Mbps USB-bus Fast Ethernet.
	piOverloadControlKBps      = 1000.0 // 8 Mbps pure control-plane churn.
	piDegradedControlKBps      = 100.0
	piOverloadPQHandshakesSec  = 25.0
	piDegradedPQHandshakesSec  = 5.0
	piDegradedIdleKeepalivePPS = 50.0
	piOverloadRAMMB            = 384.0 // Safe headroom ceiling on 512 MiB Pi Zero 2 W.
	piDegradedRAMMB            = 192.0
)

// ScaleMode selects the control-plane and mesh-maintenance architecture modeled
// by Evaluate.
type ScaleMode int

const (
	// ModeEagerBaseline models the current implementation: full SignedKeyTable
	// broadcast per event to all N watchers, eager 2-minute pqdaemon rotation
	// and 25-second WireGuard PersistentKeepalive across all N-1 peers, and
	// unbatched per-event wg syncconf execution.
	ModeEagerBaseline ScaleMode = iota

	// ModeScaledOptimized models delta KeyTable updates (changed PeerRecord + V1
	// signatures), lazy on-demand ML-KEM-1024 key fetch (removing 1,568 B/peer
	// from broadcast tables), active-pair-only PQ PSK rotation and WireGuard
	// keepalives (degree k + 1 coord link), and 1-second debounced wg syncconf
	// batching.
	ModeScaledOptimized
)

// String returns a human-readable label for m.
func (m ScaleMode) String() string {
	switch m {
	case ModeEagerBaseline:
		return "Eager Baseline (Current)"
	case ModeScaledOptimized:
		return "Scaled Optimized"
	default:
		return fmt.Sprintf("ScaleMode(%d)", int(m))
	}
}

// PiVerdict classifies Raspberry Pi 3 / Pi Zero 2 W feasibility for a scenario.
type PiVerdict int

const (
	// VerdictOK indicates comfortable headroom on a Raspberry Pi 3 / Pi Zero 2 W.
	VerdictOK PiVerdict = iota

	// VerdictDegraded indicates elevated background CPU, network, or RAM pressure.
	VerdictDegraded

	// VerdictOverloaded indicates a hard operational limit or resource saturation.
	VerdictOverloaded
)

// String returns the canonical uppercase verdict string.
func (v PiVerdict) String() string {
	switch v {
	case VerdictOK:
		return "OK"
	case VerdictDegraded:
		return "DEGRADED"
	case VerdictOverloaded:
		return "OVERLOADED"
	default:
		return fmt.Sprintf("PiVerdict(%d)", int(v))
	}
}

// KeyTableSizeSample records exact measured protobuf and gzip sizes for a
// SignedKeyTable containing Peers enrolled nodes.
type KeyTableSizeSample struct {
	Peers            int
	FullBytes        int
	FullGzipBytes    int
	CompactBytes     int
	CompactGzipBytes int
}

// WireSizes holds exact wire sizes measured directly from RCN's production
// protobuf schemas and binary encoders.
type WireSizes struct {
	V1EnvelopeOverheadBytes int
	ECDSASigBytes           int
	MLDSASigBytes           int
	FullPerPeerBytes        float64
	CompactPerPeerBytes     float64
	FullGzipRatio           float64
	CompactGzipRatio        float64
	DeltaFullBytes          int
	DeltaCompactBytes       int

	MLKEMPublicKeyBytes  int
	PQMessageBytes       int
	PQMessageWireBytes   int
	PQRoundTripWireBytes int

	RelayRegisterBytes     int
	RelayRegisterWireBytes int
	RelayHeaderBytes       int
	RelayEncapWireBytes    int

	STUNRequestBytes      int
	STUNRequestWireBytes  int
	STUNResponseBytes     int
	STUNResponseWireBytes int

	DNSQueryBytes        int
	DNSQueryWireBytes    int
	DNSResponseBytes     int
	DNSResponseWireBytes int

	ReaperMetricsBytes int

	KeyTableSamples []KeyTableSizeSample
}

// EstimateFullKeyTableBytes returns the exact measured byte size for sampled
// peer counts or the linear-extrapolated SignedKeyTable wire size with embedded
// ML-KEM-1024 public keys.
func (w WireSizes) EstimateFullKeyTableBytes(peers int) int {
	if peers <= 0 {
		return w.V1EnvelopeOverheadBytes
	}
	for _, s := range w.KeyTableSamples {
		if s.Peers == peers {
			return s.FullBytes
		}
	}
	return int(math.Round(float64(w.V1EnvelopeOverheadBytes) + float64(peers)*w.FullPerPeerBytes))
}

// EstimateCompactKeyTableBytes returns the exact measured byte size for sampled
// peer counts or the linear-extrapolated SignedKeyTable wire size carrying only
// 32-byte ML-KEM SHA-256 commitments (lazy on-demand key fetch).
func (w WireSizes) EstimateCompactKeyTableBytes(peers int) int {
	if peers <= 0 {
		return w.V1EnvelopeOverheadBytes
	}
	for _, s := range w.KeyTableSamples {
		if s.Peers == peers {
			return s.CompactBytes
		}
	}
	return int(math.Round(float64(w.V1EnvelopeOverheadBytes) + float64(peers)*w.CompactPerPeerBytes))
}

// EstimateFullKeyTableGzipBytes estimates the gzip-compressed byte size of a
// full SignedKeyTable with embedded ML-KEM-1024 keys.
func (w WireSizes) EstimateFullKeyTableGzipBytes(peers int) int {
	for _, s := range w.KeyTableSamples {
		if s.Peers == peers {
			return s.FullGzipBytes
		}
	}
	raw := float64(w.EstimateFullKeyTableBytes(peers))
	if w.FullGzipRatio <= 1.0 {
		return int(math.Round(raw))
	}
	return int(math.Round(raw / w.FullGzipRatio))
}

// EstimateCompactKeyTableGzipBytes estimates the gzip-compressed byte size of a
// commitment-only SignedKeyTable.
func (w WireSizes) EstimateCompactKeyTableGzipBytes(peers int) int {
	for _, s := range w.KeyTableSamples {
		if s.Peers == peers {
			return s.CompactGzipBytes
		}
	}
	raw := float64(w.EstimateCompactKeyTableBytes(peers))
	if w.CompactGzipRatio <= 1.0 {
		return int(math.Round(raw))
	}
	return int(math.Round(raw / w.CompactGzipRatio))
}

// CryptoTimings holds host micro-benchmark latencies for RCN's post-quantum
// hybrid control-plane and data-plane cryptographic primitives.
type CryptoTimings struct {
	Iterations              int
	GoOS                    string
	GoArch                  string
	NumCPU                  int
	SignKeyTable10          time.Duration
	SignKeyTable100         time.Duration
	SignKeyTable1000        time.Duration
	SignKeyTable1000Compact time.Duration
	VerifyKeyTable10        time.Duration
	VerifyKeyTable100       time.Duration
	VerifyKeyTable1000      time.Duration
	VerifyKeyTable1000Comp  time.Duration
	PQInitiate              time.Duration
	PQRespond               time.Duration
	PQFinalize              time.Duration
	PQFullExchange          time.Duration
}

// WorkloadParams defines the network scale, protocol timers, NAT environment,
// retrocomputing data traffic, and architecture mode evaluated by Evaluate.
type WorkloadParams struct {
	Participants               int
	ClientIPsPerNode           float64
	CoordChurnPerNodePerHour   float64
	ReconnectStormFraction     float64
	ReconnectStormWindow       time.Duration
	LeaseRefreshInterval       time.Duration
	PQRotateInterval           time.Duration
	WGKeepaliveInterval        time.Duration
	STUNInterval               time.Duration
	RelayKeepaliveInterval     time.Duration
	ReaperScrapeInterval       time.Duration
	DNSQueriesPerNodePerMin    float64
	SymmetricNATFraction       float64
	ActivePeerDegree           int
	RetroDataKBpsPerActivePair float64
	AvgRetroPacketPayloadBytes int
	SyncDebounceWindow         time.Duration
	Mode                       ScaleMode
}

// DefaultWorkloadParams returns the baseline RCN workload parameters for a
// network of participants nodes under mode.
func DefaultWorkloadParams(participants int, mode ScaleMode) WorkloadParams {
	if participants < 1 {
		participants = 1
	}
	activeDegree := min(max(participants-1, 0), 8)
	return WorkloadParams{
		Participants:               participants,
		ClientIPsPerNode:           2.0,
		CoordChurnPerNodePerHour:   0.25,
		ReconnectStormFraction:     0.10,
		ReconnectStormWindow:       60 * time.Second,
		LeaseRefreshInterval:       12 * time.Hour,
		PQRotateInterval:           pqdaemon.DefaultRotateInterval,
		WGKeepaliveInterval:        25 * time.Second,
		STUNInterval:               5 * time.Minute,
		RelayKeepaliveInterval:     30 * time.Second,
		ReaperScrapeInterval:       time.Hour,
		DNSQueriesPerNodePerMin:    2.0,
		SymmetricNATFraction:       0.20,
		ActivePeerDegree:           activeDegree,
		RetroDataKBpsPerActivePair: 16.0,
		AvgRetroPacketPayloadBytes: 256,
		SyncDebounceWindow:         time.Second,
		Mode:                       mode,
	}
}

// CoordReport holds coordination-server control-plane bandwidth, packet rates,
// burst-storm transfers, and signing load.
type CoordReport struct {
	SnapshotBytes           int
	SnapshotGzipBytes       int
	BroadcastEventBytes     int
	ExceedsGRPCDefaultLimit bool
	SigningRatePerSec       float64
	WatchEgressKBps         float64
	WatchEgressMbps         float64
	WatchEgressPPS          float64
	STUNIngressKBps         float64
	STUNEgressKBps          float64
	STUNPPS                 float64
	DNSIngressKBps          float64
	DNSEgressKBps           float64
	DNSPPS                  float64
	ReaperIngressKBps       float64
	ReaperEgressKBps        float64
	ReaperPPS               float64
	LazyMLKEMEgressKBps     float64
	TotalIngressKBps        float64
	TotalEgressKBps         float64
	TotalIngressMbps        float64
	TotalEgressMbps         float64
	TotalPPS                float64
	StormNodes              int
	StormTransferGB         float64
	StormGzipTransferGB     float64
	StormEgressMbps         float64
	StormGzipEgressMbps     float64
	MonthlyEgressTB         float64
}

// EndpointReport holds per-endpoint (Raspberry Pi 3 / Pi Zero 2 W) bandwidth,
// packet rates, wg syncconf churn, memory footprint, and feasibility verdict.
type EndpointReport struct {
	ControlIngressKBps float64
	ControlEgressKBps  float64
	PQPeers            int
	PQHandshakesPerSec float64
	PQBandwidthKBps    float64 // Bidirectional (TX + RX).
	PQPPS              float64 // Bidirectional (TX + RX).
	WGKeepalivePeers   int
	WGIdleKBps         float64 // Bidirectional keepalive + Noise rekey.
	WGIdlePPS          float64
	ActiveDataPeers    int
	ActiveDataKBps     float64 // Bidirectional retro data + WG encap.
	ActiveDataPPS      float64
	TotalIngressKBps   float64
	TotalEgressKBps    float64
	TotalPPS           float64
	WGSyncConfPerSec   float64
	EstimatedRAMMB     float64
	Verdict            PiVerdict
	BottleneckReason   string
}

// RelayLoadReport holds blind-relay traffic under one NAT relay-fallback
// probability assumption.
type RelayLoadReport struct {
	RelayedPairFraction    float64
	RegisterIngressKBps    float64
	PQKBps                 float64 // One-way (relay ingress == relay egress).
	WGIdleKBps             float64 // One-way.
	ActiveDataKBps         float64 // One-way.
	IngressMbps            float64
	EgressMbps             float64
	TotalBidirectionalMbps float64
	IngressPPS             float64
	EgressPPS              float64
	TotalPPS               float64
	MonthlyEgressTB        float64
}

// RelayReport holds blind encrypted UDP relay projections for both conservative
// ("either peer behind symmetric NAT") and symmetric-to-symmetric fallback models.
type RelayReport struct {
	SymmetricNATFraction float64
	Conservative         RelayLoadReport // p = 1 - (1 - f_sym)^2
	SymToSym             RelayLoadReport // p = f_sym^2
}

// MeshReport compares distributed direct P2P data-plane throughput against
// centralized control-plane and relay throughput.
type MeshReport struct {
	ActivePairs                float64
	TotalDataPlaneMbps         float64
	DirectP2PDataMbps          float64 // Under conservative relay fallback.
	RelayedDataMbps            float64 // Under conservative relay fallback.
	CentralControlAndRelayMbps float64 // Coord egress + conservative relay egress.
	DataPlaneOffloadFraction   float64 // Direct P2P fraction of data plane.
}

// ScenarioReport aggregates all control-plane, endpoint, relay, and mesh-wide
// capacity projections for one WorkloadParams configuration.
type ScenarioReport struct {
	Params   WorkloadParams
	Coord    CoordReport
	Endpoint EndpointReport
	Relay    RelayReport
	Mesh     MeshReport
}

// MeasureWireSizes builds valid RCN protobuf KeyTables and protocol frames using
// the real production encoders and returns exact measured wire sizes.
func MeasureWireSizes() (WireSizes, error) {
	signer, err := keytable.GenerateSignerV1("coord-sjc-v1")
	if err != nil {
		return WireSizes{}, fmt.Errorf("generate V1 signer: %w", err)
	}

	now := time.Unix(1775000000, 0).UTC()
	emptyKT := &rcnpb.KeyTable{
		Epoch:         1,
		IssuedAtUnix:  now.Unix(),
		ExpiresAtUnix: now.Add(24 * time.Hour).Unix(),
		SuiteVersion:  rcnpb.CryptoSuiteVersion_CRYPTO_SUITE_VERSION_V1,
	}
	emptySKT, err := signer.SignKeyTable(emptyKT)
	if err != nil {
		return WireSizes{}, fmt.Errorf("sign empty key table: %w", err)
	}

	var ecdsaSigBytes, mldsaSigBytes int
	for _, sig := range emptySKT.Signatures {
		switch sig.Algorithm {
		case rcnpb.SignatureAlgorithm_SIGNATURE_ALGORITHM_ECDSA_P384_SHA384:
			ecdsaSigBytes = len(sig.Signature)
		case rcnpb.SignatureAlgorithm_SIGNATURE_ALGORITHM_ML_DSA_65:
			mldsaSigBytes = len(sig.Signature)
		}
	}

	// Pre-build 1,000 realistic, valid PeerRecords (with real deterministic
	// ML-KEM-1024 keys) so N=1, 10, 100, 1000 share identical peer fixtures.
	fullPeers, compactPeers, err := buildSamplePeers(1000)
	if err != nil {
		return WireSizes{}, err
	}

	sampleCounts := []int{1, 10, 100, 1000}
	samples := make([]KeyTableSizeSample, 0, len(sampleCounts))
	for idx, n := range sampleCounts {
		epoch := uint64(idx + 2)
		fullSKT, signErr := signPeers(signer, epoch, now, fullPeers[:n])
		if signErr != nil {
			return WireSizes{}, fmt.Errorf("sign full key table (N=%d): %w", n, signErr)
		}
		compactSKT, signErr := signPeers(signer, epoch, now, compactPeers[:n])
		if signErr != nil {
			return WireSizes{}, fmt.Errorf("sign compact key table (N=%d): %w", n, signErr)
		}

		fullWire, err := proto.Marshal(fullSKT)
		if err != nil {
			return WireSizes{}, fmt.Errorf("marshal full signed key table (N=%d): %w", n, err)
		}
		compactWire, err := proto.Marshal(compactSKT)
		if err != nil {
			return WireSizes{}, fmt.Errorf("marshal compact signed key table (N=%d): %w", n, err)
		}
		fullGzip, err := gzipSize(fullWire)
		if err != nil {
			return WireSizes{}, fmt.Errorf("gzip full signed key table (N=%d): %w", n, err)
		}
		compactGzip, err := gzipSize(compactWire)
		if err != nil {
			return WireSizes{}, fmt.Errorf("gzip compact signed key table (N=%d): %w", n, err)
		}

		samples = append(samples, KeyTableSizeSample{
			Peers:            n,
			FullBytes:        proto.Size(fullSKT),
			FullGzipBytes:    fullGzip,
			CompactBytes:     proto.Size(compactSKT),
			CompactGzipBytes: compactGzip,
		})
	}

	// Compute marginal per-peer bytes between N=100 and N=1000 so varint
	// lengths reflect realistic multi-hundred-node tables.
	sample100 := samples[2]
	sample1000 := samples[3]
	fullPerPeer := float64(sample1000.FullBytes-sample100.FullBytes) / float64(sample1000.Peers-sample100.Peers)
	compactPerPeer := float64(sample1000.CompactBytes-sample100.CompactBytes) / float64(sample1000.Peers-sample100.Peers)

	// Measure pqdaemon message using actual encoder.
	pqMsg := &pqdaemon.Message{
		Version:   pqdaemon.ProtocolVersion,
		Type:      pqdaemon.MsgTypeInit,
		Epoch:     1,
		SessionID: 42,
	}
	pqWire, err := pqdaemon.EncodeMessage(pqMsg)
	if err != nil {
		return WireSizes{}, fmt.Errorf("encode pqdaemon message: %w", err)
	}

	// Measure relay frames using actual encoder.
	regFrame, err := relay.EncodeFrame(&relay.Frame{
		Version: relay.ProtocolVersion,
		Type:    relay.MsgTypeRegister,
	})
	if err != nil {
		return WireSizes{}, fmt.Errorf("encode relay register frame: %w", err)
	}
	fwdFrame, err := relay.EncodeFrame(&relay.Frame{
		Version: relay.ProtocolVersion,
		Type:    relay.MsgTypeForward,
	})
	if err != nil {
		return WireSizes{}, fmt.Errorf("encode relay forward frame: %w", err)
	}

	// Measure STUN Binding Request and Response using actual encoder.
	var txID [12]byte
	stunReq := stun.BuildBindingRequest(txID)
	stunResp, err := stun.BuildBindingResponse(txID, netip.MustParseAddrPort("198.51.100.42:51820"))
	if err != nil {
		return WireSizes{}, fmt.Errorf("build STUN binding response: %w", err)
	}

	// Measure realistic internal RCN DNS query and response using actual encoder.
	dnsName := "vax780.alice.user.i.retrocomp.network."
	dnsQueryMsg := &dns.Message{
		Header: dns.Header{
			ID:               0x1234,
			RecursionDesired: true,
		},
		Questions: []dns.Question{
			{Name: dnsName, Type: dns.TypeA, Class: dns.ClassIN},
		},
	}
	dnsQueryWire, err := dns.EncodeMessage(dnsQueryMsg)
	if err != nil {
		return WireSizes{}, fmt.Errorf("encode DNS query: %w", err)
	}
	dnsRespMsg := &dns.Message{
		Header: dns.Header{
			ID:               0x1234,
			Response:         true,
			Authoritative:    true,
			RecursionDesired: true,
		},
		Questions: dnsQueryMsg.Questions,
		Answers: []dns.Record{
			dns.ARecord(dnsName, 300, keytable.IPv4(10, 128, 0, 1)),
		},
	}
	dnsRespWire, err := dns.EncodeMessage(dnsRespMsg)
	if err != nil {
		return WireSizes{}, fmt.Errorf("encode DNS response: %w", err)
	}

	reaperMetricsBytes := measureSampleReaperMetricsBytes()

	return WireSizes{
		V1EnvelopeOverheadBytes: proto.Size(emptySKT),
		ECDSASigBytes:           ecdsaSigBytes,
		MLDSASigBytes:           mldsaSigBytes,
		FullPerPeerBytes:        fullPerPeer,
		CompactPerPeerBytes:     compactPerPeer,
		FullGzipRatio:           float64(sample1000.FullBytes) / float64(sample1000.FullGzipBytes),
		CompactGzipRatio:        float64(sample1000.CompactBytes) / float64(sample1000.CompactGzipBytes),
		DeltaFullBytes:          samples[0].FullBytes,
		DeltaCompactBytes:       samples[0].CompactBytes,
		MLKEMPublicKeyBytes:     pqpsk.MLKEM1024PublicKeySize,
		PQMessageBytes:          len(pqWire),
		PQMessageWireBytes:      len(pqWire) + IPv4UDPHeaderBytes,
		PQRoundTripWireBytes:    2 * (len(pqWire) + IPv4UDPHeaderBytes),
		RelayRegisterBytes:      len(regFrame),
		RelayRegisterWireBytes:  len(regFrame) + IPv4UDPHeaderBytes,
		RelayHeaderBytes:        len(fwdFrame),
		RelayEncapWireBytes:     len(fwdFrame) + IPv4UDPHeaderBytes,
		STUNRequestBytes:        len(stunReq),
		STUNRequestWireBytes:    len(stunReq) + IPv4UDPHeaderBytes,
		STUNResponseBytes:       len(stunResp),
		STUNResponseWireBytes:   len(stunResp) + IPv4UDPHeaderBytes,
		DNSQueryBytes:           len(dnsQueryWire),
		DNSQueryWireBytes:       len(dnsQueryWire) + IPv4UDPHeaderBytes,
		DNSResponseBytes:        len(dnsRespWire),
		DNSResponseWireBytes:    len(dnsRespWire) + IPv4UDPHeaderBytes,
		ReaperMetricsBytes:      reaperMetricsBytes,
		KeyTableSamples:         samples,
	}, nil
}

// BenchmarkCryptoPrimitives runs short deterministic micro-benchmarks (20
// iterations each) measuring host latency of KeyTable V1 hybrid signing and
// verification and ML-KEM-1024 pairwise PSK exchange primitives.
func BenchmarkCryptoPrimitives() (CryptoTimings, error) {
	return BenchmarkCryptoPrimitivesN(DefaultBenchmarkIterations)
}

// BenchmarkCryptoPrimitivesN runs iterations timed runs per cryptographic
// primitive (clamped to >= 1) and returns mean per-operation durations.
func BenchmarkCryptoPrimitivesN(iterations int) (CryptoTimings, error) {
	if iterations < 1 {
		iterations = 1
	}

	signer, err := keytable.GenerateSignerV1("bench-coord-v1")
	if err != nil {
		return CryptoTimings{}, fmt.Errorf("generate benchmark signer: %w", err)
	}
	verifier, err := keytable.NewVerifier(rcnpb.CryptoSuiteVersion_CRYPTO_SUITE_VERSION_V1, signer.PublicKeyV1())
	if err != nil {
		return CryptoTimings{}, fmt.Errorf("construct benchmark verifier: %w", err)
	}

	fullPeers, compactPeers, err := buildSamplePeers(1000)
	if err != nil {
		return CryptoTimings{}, err
	}

	now := time.Unix(1775000000, 0).UTC()
	benchSignVerify := func(peers []*rcnpb.PeerRecord) (time.Duration, time.Duration, error) {
		kt := &rcnpb.KeyTable{
			Epoch:         10,
			IssuedAtUnix:  now.Unix(),
			ExpiresAtUnix: now.Add(24 * time.Hour).Unix(),
			Peers:         peers,
			SuiteVersion:  rcnpb.CryptoSuiteVersion_CRYPTO_SUITE_VERSION_V1,
		}
		// Warmup once so caches and allocations settle.
		skt, err := signer.SignKeyTable(kt)
		if err != nil {
			return 0, 0, err
		}
		if _, err := verifier.VerifySignedKeyTable(skt, now, 0); err != nil {
			return 0, 0, err
		}

		signStart := time.Now()
		for range iterations {
			skt, err = signer.SignKeyTable(kt)
			if err != nil {
				return 0, 0, err
			}
		}
		signDur := time.Since(signStart) / time.Duration(iterations)

		verifyStart := time.Now()
		for range iterations {
			if _, err := verifier.VerifySignedKeyTable(skt, now, 0); err != nil {
				return 0, 0, err
			}
		}
		verifyDur := time.Since(verifyStart) / time.Duration(iterations)
		return signDur, verifyDur, nil
	}

	sign10, verify10, err := benchSignVerify(fullPeers[:10])
	if err != nil {
		return CryptoTimings{}, fmt.Errorf("benchmark N=10 key table: %w", err)
	}
	sign100, verify100, err := benchSignVerify(fullPeers[:100])
	if err != nil {
		return CryptoTimings{}, fmt.Errorf("benchmark N=100 key table: %w", err)
	}
	sign1000, verify1000, err := benchSignVerify(fullPeers[:1000])
	if err != nil {
		return CryptoTimings{}, fmt.Errorf("benchmark N=1000 key table: %w", err)
	}
	sign1000Comp, verify1000Comp, err := benchSignVerify(compactPeers[:1000])
	if err != nil {
		return CryptoTimings{}, fmt.Errorf("benchmark N=1000 compact key table: %w", err)
	}

	// Benchmark ML-KEM-1024 + HKDF-SHA-384 pairwise PSK exchange.
	aliceKP, err := deterministicMLKEMKeyPair(90001)
	if err != nil {
		return CryptoTimings{}, fmt.Errorf("generate alice ML-KEM keypair: %w", err)
	}
	bobKP, err := deterministicMLKEMKeyPair(90002)
	if err != nil {
		return CryptoTimings{}, fmt.Errorf("generate bob ML-KEM keypair: %w", err)
	}

	var aliceWG, bobWG [32]byte
	aliceWG[0] = 1
	bobWG[0] = 2
	aliceID := pqpsk.PeerIdentity{WGPublicKey: aliceWG, MLKEMCommitment: aliceKP.CommitmentSHA256()}
	bobID := pqpsk.PeerIdentity{WGPublicKey: bobWG, MLKEMCommitment: bobKP.CommitmentSHA256()}

	var initTotal, respTotal, finTotal time.Duration
	for i := range iterations {
		epoch := uint64(i + 1)

		t0 := time.Now()
		ss, initCT, err := pqpsk.Initiate(bobKP.EncapsulationKey())
		if err != nil {
			return CryptoTimings{}, fmt.Errorf("pqpsk.Initiate: %w", err)
		}
		initTotal += time.Since(t0)

		t1 := time.Now()
		respCT, _, err := pqpsk.Respond(bobKP, aliceKP.EncapsulationKey(), initCT, bobID, aliceID, epoch)
		if err != nil {
			return CryptoTimings{}, fmt.Errorf("pqpsk.Respond: %w", err)
		}
		respTotal += time.Since(t1)

		t2 := time.Now()
		if _, err := pqpsk.Finalize(aliceKP, ss, respCT, aliceID, bobID, epoch); err != nil {
			return CryptoTimings{}, fmt.Errorf("pqpsk.Finalize: %w", err)
		}
		finTotal += time.Since(t2)
	}

	pqInit := initTotal / time.Duration(iterations)
	pqResp := respTotal / time.Duration(iterations)
	pqFin := finTotal / time.Duration(iterations)

	return CryptoTimings{
		Iterations:              iterations,
		GoOS:                    runtime.GOOS,
		GoArch:                  runtime.GOARCH,
		NumCPU:                  runtime.NumCPU(),
		SignKeyTable10:          sign10,
		SignKeyTable100:         sign100,
		SignKeyTable1000:        sign1000,
		SignKeyTable1000Compact: sign1000Comp,
		VerifyKeyTable10:        verify10,
		VerifyKeyTable100:       verify100,
		VerifyKeyTable1000:      verify1000,
		VerifyKeyTable1000Comp:  verify1000Comp,
		PQInitiate:              pqInit,
		PQRespond:               pqResp,
		PQFinalize:              pqFin,
		PQFullExchange:          pqInit + pqResp + pqFin,
	}, nil
}

// Evaluate computes exact steady-state and burst-storm bandwidth, packet rates,
// CPU/sync rates, memory footprint, and Raspberry Pi feasibility for params.
func Evaluate(sizes WireSizes, params WorkloadParams) ScenarioReport {
	p := normalizeParams(params)
	n := float64(p.Participants)
	remotePeers := max(p.Participants-1, 0)
	activePeers := min(remotePeers, p.ActivePeerDegree)

	// 1. Control-plane event and signing rate.
	churnEventsPerSec := (n * p.CoordChurnPerNodePerHour) / 3600.0
	leaseEventsPerSec := 1.0 / p.LeaseRefreshInterval.Seconds()
	rawEventsPerSec := churnEventsPerSec + leaseEventsPerSec

	var (
		snapshotBytes     int
		snapshotGzipBytes int
		broadcastBytes    int
		signingRatePerSec float64
	)

	// Scale per-peer size if ClientIPsPerNode differs from the 2-IP fixture (~6 B/IP).
	extraClientIPBytes := (p.ClientIPsPerNode - 2.0) * 6.0

	if p.Mode == ModeScaledOptimized {
		baseCompact := float64(sizes.EstimateCompactKeyTableBytes(p.Participants)) + n*extraClientIPBytes
		snapshotBytes = max(int(math.Round(baseCompact)), sizes.V1EnvelopeOverheadBytes)
		ratio := max(sizes.CompactGzipRatio, 1.0)
		snapshotGzipBytes = max(int(math.Round(float64(snapshotBytes)/ratio)), 1)

		maxBatchRate := 1.0 / p.SyncDebounceWindow.Seconds()
		signingRatePerSec = math.Min(rawEventsPerSec, maxBatchRate)
		changedPeersPerBatch := math.Max(1.0, rawEventsPerSec*p.SyncDebounceWindow.Seconds())
		perCompactPeer := math.Max(1.0, sizes.CompactPerPeerBytes+extraClientIPBytes)
		broadcastBytes = int(math.Round(float64(sizes.V1EnvelopeOverheadBytes) + changedPeersPerBatch*perCompactPeer))
	} else {
		baseFull := float64(sizes.EstimateFullKeyTableBytes(p.Participants)) + n*extraClientIPBytes
		snapshotBytes = max(int(math.Round(baseFull)), sizes.V1EnvelopeOverheadBytes)
		ratio := max(sizes.FullGzipRatio, 1.0)
		snapshotGzipBytes = max(int(math.Round(float64(snapshotBytes)/ratio)), 1)

		signingRatePerSec = rawEventsPerSec
		broadcastBytes = snapshotBytes
	}

	watchWireBytesPerMsg, watchPktsPerMsg := tcpWireBytesAndPackets(float64(broadcastBytes))
	watchAckBytesPerMsg := math.Ceil(watchPktsPerMsg/2.0) * tcpAckWireBytes
	watchAckPktsPerMsg := math.Ceil(watchPktsPerMsg / 2.0)

	watchEgressBytesPerSec := signingRatePerSec * n * watchWireBytesPerMsg
	watchEgressPPS := signingRatePerSec * n * watchPktsPerMsg
	watchIngressAckBytesPerSec := signingRatePerSec * n * watchAckBytesPerMsg
	watchIngressAckPPS := signingRatePerSec * n * watchAckPktsPerMsg

	// STUN traffic on coord.
	stunReqPerSec := n / p.STUNInterval.Seconds()
	stunIngressBps := stunReqPerSec * float64(sizes.STUNRequestWireBytes)
	stunEgressBps := stunReqPerSec * float64(sizes.STUNResponseWireBytes)
	stunPPS := 2.0 * stunReqPerSec

	// Internal root DNS traffic on coord.
	dnsReqPerSec := (n * p.DNSQueriesPerNodePerMin) / 60.0
	dnsIngressBps := dnsReqPerSec * float64(sizes.DNSQueryWireBytes)
	dnsEgressBps := dnsReqPerSec * float64(sizes.DNSResponseWireBytes)
	dnsPPS := 2.0 * dnsReqPerSec

	// Reaper /metrics HTTP scrapes initiated by coord.
	reaperScrapesPerSec := n / p.ReaperScrapeInterval.Seconds()
	metricsBodyBytes := float64(sizes.ReaperMetricsBytes) + math.Max(0, p.ClientIPsPerNode-2.0)*140.0
	metricsWireBytes, metricsPkts := tcpWireBytesAndPackets(metricsBodyBytes)
	reaperIngressBps := reaperScrapesPerSec * metricsWireBytes
	reaperEgressBps := reaperScrapesPerSec * reaperHTTPReqWireBytes
	reaperPPS := reaperScrapesPerSec * (metricsPkts + 2.0)

	// Inbound churn mutation RPCs (UpdateUnderlay, IPAllocation).
	churnIngressBps := churnEventsPerSec * churnRPCReqWireBytes
	churnEgressBps := churnEventsPerSec * churnRPCRespWireBytes
	churnPPS := churnEventsPerSec * 2.0

	// Lazy on-demand ML-KEM-1024 public key fetches (ModeScaledOptimized only).
	var lazyMLKEMEgressBps, lazyMLKEMIngressBps, lazyMLKEMPPS float64
	if p.Mode == ModeScaledOptimized && activePeers > 0 {
		// Assume each active relationship refreshes/fetches a peer's 1,568B key
		// once per hour on average (cached locally once verified against the
		// KeyTable's 32B SHA-256 commitment).
		fetchesPerSec := (n * float64(activePeers)) / 3600.0
		lazyMLKEMEgressBps = fetchesPerSec * lazyMLKEMFetchWireBytes
		lazyMLKEMIngressBps = fetchesPerSec * 160.0
		lazyMLKEMPPS = fetchesPerSec * 3.0
	}

	coordTotalIngressBps := watchIngressAckBytesPerSec + stunIngressBps + dnsIngressBps + reaperIngressBps + churnIngressBps + lazyMLKEMIngressBps
	coordTotalEgressBps := watchEgressBytesPerSec + stunEgressBps + dnsEgressBps + reaperEgressBps + churnEgressBps + lazyMLKEMEgressBps
	coordTotalPPS := watchEgressPPS + watchIngressAckPPS + stunPPS + dnsPPS + reaperPPS + churnPPS + lazyMLKEMPPS

	// Reconnect storm: ReconnectStormFraction of fleet pulls full snapshot simultaneously.
	stormNodes := int(math.Ceil(n * p.ReconnectStormFraction))
	if stormNodes < 1 && p.ReconnectStormFraction > 0 {
		stormNodes = 1
	}
	snapWireBytes, _ := tcpWireBytesAndPackets(float64(snapshotBytes))
	snapGzipWireBytes, _ := tcpWireBytesAndPackets(float64(snapshotGzipBytes))
	stormTransferBytes := float64(stormNodes) * snapWireBytes
	stormGzipTransferBytes := float64(stormNodes) * snapGzipWireBytes
	stormWindowSec := p.ReconnectStormWindow.Seconds()

	coordReport := CoordReport{
		SnapshotBytes:           snapshotBytes,
		SnapshotGzipBytes:       snapshotGzipBytes,
		BroadcastEventBytes:     broadcastBytes,
		ExceedsGRPCDefaultLimit: snapshotBytes > GRPCDefaultMaxMsgBytes,
		SigningRatePerSec:       signingRatePerSec,
		WatchEgressKBps:         watchEgressBytesPerSec / 1000.0,
		WatchEgressMbps:         bytesPerSecToMbps(watchEgressBytesPerSec),
		WatchEgressPPS:          watchEgressPPS,
		STUNIngressKBps:         stunIngressBps / 1000.0,
		STUNEgressKBps:          stunEgressBps / 1000.0,
		STUNPPS:                 stunPPS,
		DNSIngressKBps:          dnsIngressBps / 1000.0,
		DNSEgressKBps:           dnsEgressBps / 1000.0,
		DNSPPS:                  dnsPPS,
		ReaperIngressKBps:       reaperIngressBps / 1000.0,
		ReaperEgressKBps:        reaperEgressBps / 1000.0,
		ReaperPPS:               reaperPPS,
		LazyMLKEMEgressKBps:     lazyMLKEMEgressBps / 1000.0,
		TotalIngressKBps:        coordTotalIngressBps / 1000.0,
		TotalEgressKBps:         coordTotalEgressBps / 1000.0,
		TotalIngressMbps:        bytesPerSecToMbps(coordTotalIngressBps),
		TotalEgressMbps:         bytesPerSecToMbps(coordTotalEgressBps),
		TotalPPS:                coordTotalPPS,
		StormNodes:              stormNodes,
		StormTransferGB:         stormTransferBytes / 1e9,
		StormGzipTransferGB:     stormGzipTransferBytes / 1e9,
		StormEgressMbps:         bytesPerSecToMbps(stormTransferBytes / stormWindowSec),
		StormGzipEgressMbps:     bytesPerSecToMbps(stormGzipTransferBytes / stormWindowSec),
		MonthlyEgressTB:         (coordTotalEgressBps * 30.0 * 86400.0) / 1e12,
	}

	// 2. Per-endpoint (Raspberry Pi) control, PQ, WireGuard idle, and data-plane load.
	epCtrlIngressBps := coordTotalEgressBps / n
	epCtrlEgressBps := coordTotalIngressBps / n
	epCtrlPPS := coordTotalPPS / n

	var pqPeers, wgKeepalivePeers int
	if p.Mode == ModeScaledOptimized {
		pqPeers = activePeers
		if remotePeers > 0 {
			wgKeepalivePeers = activePeers + 1 // Active retro peers + 1 coord/services link.
		} else {
			wgKeepalivePeers = 1 // Coord/services link.
		}
	} else {
		pqPeers = remotePeers
		wgKeepalivePeers = remotePeers
	}

	// Each pqdaemon peer completes 1 round-trip (1 TX + 1 RX, deterministic
	// lower-key initiator) per PQRotateInterval.
	pqHandshakesPerSec := float64(pqPeers) / p.PQRotateInterval.Seconds()
	pqOneWayBps := pqHandshakesPerSec * float64(sizes.PQMessageWireBytes)
	pqBidirBps := pqHandshakesPerSec * float64(sizes.PQRoundTripWireBytes)
	pqPPS := 2.0 * pqHandshakesPerSec

	// WireGuard idle maintenance: 1 keepalive each direction per WGKeepaliveInterval
	// plus 1 Noise_IKpsk2 handshake (176B Init + 120B Resp = 296B round-trip) every 120s.
	wgKeepaliveOneWayBps := float64(wgKeepalivePeers) * (float64(WGKeepaliveWireBytes)/p.WGKeepaliveInterval.Seconds() + float64(WGHandshakeInitWireBytes+WGHandshakeRespWireBytes)/(2.0*WGRekeyIntervalSeconds))
	wgIdleBidirBps := 2.0 * wgKeepaliveOneWayBps
	wgIdlePPS := float64(wgKeepalivePeers) * (2.0/p.WGKeepaliveInterval.Seconds() + 2.0/WGRekeyIntervalSeconds)

	// Active retro data-plane P2P traffic.
	payloadPktsPerSecPerPair := (p.RetroDataKBpsPerActivePair * 1000.0) / float64(p.AvgRetroPacketPayloadBytes)
	wireBytesPerRetroPkt := float64(p.AvgRetroPacketPayloadBytes + WGDataEncapWireBytes)
	activeDataBidirBps := float64(activePeers) * payloadPktsPerSecPerPair * wireBytesPerRetroPkt
	activeDataOneWayBps := activeDataBidirBps / 2.0
	activeDataPPS := float64(activePeers) * payloadPktsPerSecPerPair

	// wg syncconf execution frequency.
	var wgSyncPerSec float64
	if p.Mode == ModeScaledOptimized {
		rawLocalUpdates := rawEventsPerSec + pqHandshakesPerSec
		wgSyncPerSec = math.Min(rawLocalUpdates, 1.0/p.SyncDebounceWindow.Seconds())
	} else {
		// Current syncer executes wg syncconf on every KeyTable update AND every
		// pqdaemon SetPeerPSK callback.
		wgSyncPerSec = rawEventsPerSec + pqHandshakesPerSec
	}

	// Endpoint RAM estimate.
	var ramBytes float64
	if p.Mode == ModeScaledOptimized {
		idlePeers := float64(max(remotePeers-activePeers, 0))
		ramBytes = endpointBaseRAMBytes +
			idlePeers*endpointCompactIdlePeerRAMBytes +
			float64(activePeers)*endpointCompactActivePeerRAMByte +
			float64(snapshotBytes)*2.0
	} else {
		ramBytes = endpointBaseRAMBytes +
			float64(remotePeers)*endpointEagerPeerRAMBytes +
			float64(snapshotBytes)*2.0
	}

	epTotalIngressBps := epCtrlIngressBps + pqOneWayBps + wgKeepaliveOneWayBps + activeDataOneWayBps
	epTotalEgressBps := epCtrlEgressBps + pqOneWayBps + wgKeepaliveOneWayBps + activeDataOneWayBps
	epTotalPPS := epCtrlPPS + pqPPS + wgIdlePPS + activeDataPPS

	epReport := EndpointReport{
		ControlIngressKBps: epCtrlIngressBps / 1000.0,
		ControlEgressKBps:  epCtrlEgressBps / 1000.0,
		PQPeers:            pqPeers,
		PQHandshakesPerSec: pqHandshakesPerSec,
		PQBandwidthKBps:    pqBidirBps / 1000.0,
		PQPPS:              pqPPS,
		WGKeepalivePeers:   wgKeepalivePeers,
		WGIdleKBps:         wgIdleBidirBps / 1000.0,
		WGIdlePPS:          wgIdlePPS,
		ActiveDataPeers:    activePeers,
		ActiveDataKBps:     activeDataBidirBps / 1000.0,
		ActiveDataPPS:      activeDataPPS,
		TotalIngressKBps:   epTotalIngressBps / 1000.0,
		TotalEgressKBps:    epTotalEgressBps / 1000.0,
		TotalPPS:           epTotalPPS,
		WGSyncConfPerSec:   wgSyncPerSec,
		EstimatedRAMMB:     ramBytes / (1024.0 * 1024.0),
	}
	epReport.Verdict, epReport.BottleneckReason = classifyPiFeasibility(coordReport.ExceedsGRPCDefaultLimit, epReport)

	// 3. Blind encrypted UDP relay load (both conservative and symmetric-to-symmetric).
	fSym := p.SymmetricNATFraction
	pConservative := 1.0 - (1.0-fSym)*(1.0-fSym)
	pSymToSym := fSym * fSym

	activePairs := (n * float64(activePeers)) / 2.0
	var pqMeshPairs, wgMeshPairs float64
	if p.Mode == ModeScaledOptimized {
		pqMeshPairs = activePairs
		wgMeshPairs = activePairs
	} else {
		allMeshPairs := (n * float64(remotePeers)) / 2.0
		pqMeshPairs = allMeshPairs
		wgMeshPairs = allMeshPairs
	}

	var registeredRelayNodes float64
	if p.Mode == ModeScaledOptimized {
		registeredRelayNodes = n * fSym
	} else {
		registeredRelayNodes = n
	}

	relayReport := RelayReport{
		SymmetricNATFraction: fSym,
		Conservative:         evalRelayLoad(sizes, p, pConservative, registeredRelayNodes, pqMeshPairs, wgMeshPairs, activePairs, payloadPktsPerSecPerPair),
		SymToSym:             evalRelayLoad(sizes, p, pSymToSym, registeredRelayNodes, pqMeshPairs, wgMeshPairs, activePairs, payloadPktsPerSecPerPair),
	}

	// 4. Mesh-wide aggregate comparison (direct P2P data vs centralized servers).
	totalDataPlaneBps := activePairs * payloadPktsPerSecPerPair * wireBytesPerRetroPkt
	relayedDataPlaneBps := totalDataPlaneBps * pConservative
	directDataPlaneBps := totalDataPlaneBps - relayedDataPlaneBps
	offloadFrac := 1.0 - pConservative
	if totalDataPlaneBps == 0 {
		offloadFrac = 1.0
	}

	meshReport := MeshReport{
		ActivePairs:                activePairs,
		TotalDataPlaneMbps:         bytesPerSecToMbps(totalDataPlaneBps),
		DirectP2PDataMbps:          bytesPerSecToMbps(directDataPlaneBps),
		RelayedDataMbps:            bytesPerSecToMbps(relayedDataPlaneBps),
		CentralControlAndRelayMbps: coordReport.TotalEgressMbps + relayReport.Conservative.EgressMbps,
		DataPlaneOffloadFraction:   offloadFrac,
	}

	return ScenarioReport{
		Params:   p,
		Coord:    coordReport,
		Endpoint: epReport,
		Relay:    relayReport,
		Mesh:     meshReport,
	}
}

func evalRelayLoad(
	sizes WireSizes,
	p WorkloadParams,
	pairFrac float64,
	registeredNodes float64,
	pqMeshPairs float64,
	wgMeshPairs float64,
	activePairs float64,
	payloadPktsPerSecPerPair float64,
) RelayLoadReport {
	// Relay registration / keepalive frames are ingress-only to the relay.
	regPPS := registeredNodes / p.RelayKeepaliveInterval.Seconds()
	regIngressBps := regPPS * float64(sizes.RelayRegisterWireBytes)

	// Relayed pqdaemon handshakes: 2 datagrams per pair per rotation interval.
	relayedPQPairs := pqMeshPairs * pairFrac
	pqOneWayPPS := (relayedPQPairs * 2.0) / p.PQRotateInterval.Seconds()
	pqFrameWireBytes := float64(sizes.PQMessageBytes + sizes.RelayEncapWireBytes)
	pqOneWayBps := pqOneWayPPS * pqFrameWireBytes

	// Relayed WireGuard keepalives + Noise rekeys.
	relayedWGPairs := wgMeshPairs * pairFrac
	wgKAPPS := (relayedWGPairs * 2.0) / p.WGKeepaliveInterval.Seconds()
	wgRekeyPPS := (relayedWGPairs * 2.0) / WGRekeyIntervalSeconds
	wgKAFrameBytes := float64(WGKeepalivePayloadBytes + sizes.RelayEncapWireBytes)
	wgRekeyAvgFrameBytes := float64(WGHandshakeInitPayloadBytes+WGHandshakeRespPayloadBytes)/2.0 + float64(sizes.RelayEncapWireBytes)
	wgOneWayPPS := wgKAPPS + wgRekeyPPS
	wgOneWayBps := wgKAPPS*wgKAFrameBytes + wgRekeyPPS*wgRekeyAvgFrameBytes

	// Relayed active retro data pairs.
	relayedDataPairs := activePairs * pairFrac
	dataOneWayPPS := relayedDataPairs * payloadPktsPerSecPerPair
	dataFrameWireBytes := float64(p.AvgRetroPacketPayloadBytes + WGDataEncapPayloadBytes + sizes.RelayEncapWireBytes)
	dataOneWayBps := dataOneWayPPS * dataFrameWireBytes

	ingressBps := regIngressBps + pqOneWayBps + wgOneWayBps + dataOneWayBps
	egressBps := pqOneWayBps + wgOneWayBps + dataOneWayBps
	ingressPPS := regPPS + pqOneWayPPS + wgOneWayPPS + dataOneWayPPS
	egressPPS := pqOneWayPPS + wgOneWayPPS + dataOneWayPPS

	return RelayLoadReport{
		RelayedPairFraction:    pairFrac,
		RegisterIngressKBps:    regIngressBps / 1000.0,
		PQKBps:                 pqOneWayBps / 1000.0,
		WGIdleKBps:             wgOneWayBps / 1000.0,
		ActiveDataKBps:         dataOneWayBps / 1000.0,
		IngressMbps:            bytesPerSecToMbps(ingressBps),
		EgressMbps:             bytesPerSecToMbps(egressBps),
		TotalBidirectionalMbps: bytesPerSecToMbps(ingressBps + egressBps),
		IngressPPS:             ingressPPS,
		EgressPPS:              egressPPS,
		TotalPPS:               ingressPPS + egressPPS,
		MonthlyEgressTB:        (egressBps * 30.0 * 86400.0) / 1e12,
	}
}

func classifyPiFeasibility(exceedsGRPC bool, ep EndpointReport) (PiVerdict, string) {
	if exceedsGRPC {
		return VerdictOverloaded, "KeyTable exceeds 4 MiB gRPC default frame limit"
	}
	if ep.WGSyncConfPerSec > piOverloadWGSyncPerSec {
		return VerdictOverloaded, fmt.Sprintf("wg syncconf storm (%.2f exec/s)", ep.WGSyncConfPerSec)
	}
	if ep.EstimatedRAMMB > piOverloadRAMMB {
		return VerdictOverloaded, fmt.Sprintf("RAM footprint %.0f MiB exceeds Pi Zero 2 W headroom", ep.EstimatedRAMMB)
	}
	if ep.TotalIngressKBps+ep.TotalEgressKBps > piOverloadTotalKBps {
		return VerdictOverloaded, fmt.Sprintf("NIC saturation (%.1f Mbps)", (ep.TotalIngressKBps+ep.TotalEgressKBps)*8.0/1000.0)
	}
	if ep.ControlIngressKBps > piOverloadControlKBps {
		return VerdictOverloaded, fmt.Sprintf("control-plane ingress flood (%.1f KB/s)", ep.ControlIngressKBps)
	}
	if ep.PQHandshakesPerSec > piOverloadPQHandshakesSec {
		return VerdictOverloaded, fmt.Sprintf("ML-KEM-1024 CPU saturation (%.1f hs/s)", ep.PQHandshakesPerSec)
	}

	if ep.WGSyncConfPerSec > piDegradedWGSyncPerSec {
		return VerdictDegraded, fmt.Sprintf("frequent wg syncconf (%.2f exec/s)", ep.WGSyncConfPerSec)
	}
	if ep.ControlIngressKBps > piDegradedControlKBps {
		return VerdictDegraded, fmt.Sprintf("elevated control ingress (%.1f KB/s)", ep.ControlIngressKBps)
	}
	if ep.PQHandshakesPerSec > piDegradedPQHandshakesSec {
		return VerdictDegraded, fmt.Sprintf("elevated PQ handshake rate (%.1f hs/s)", ep.PQHandshakesPerSec)
	}
	if ep.WGIdlePPS > piDegradedIdleKeepalivePPS {
		return VerdictDegraded, fmt.Sprintf("elevated WG keepalive chatter (%.0f pps)", ep.WGIdlePPS)
	}
	if ep.EstimatedRAMMB > piDegradedRAMMB {
		return VerdictDegraded, fmt.Sprintf("elevated RAM usage (%.0f MiB)", ep.EstimatedRAMMB)
	}

	return VerdictOK, "within Pi 3 / Pi Zero 2 W budget"
}

func normalizeParams(p WorkloadParams) WorkloadParams {
	if p.Participants < 1 {
		p.Participants = 1
	}
	if p.ClientIPsPerNode < 0 || math.IsNaN(p.ClientIPsPerNode) || math.IsInf(p.ClientIPsPerNode, 0) {
		p.ClientIPsPerNode = 2.0
	}
	if p.CoordChurnPerNodePerHour < 0 || math.IsNaN(p.CoordChurnPerNodePerHour) || math.IsInf(p.CoordChurnPerNodePerHour, 0) {
		p.CoordChurnPerNodePerHour = 0.25
	}
	if p.ReconnectStormFraction < 0 || math.IsNaN(p.ReconnectStormFraction) || math.IsInf(p.ReconnectStormFraction, 0) {
		p.ReconnectStormFraction = 0.10
	}
	if p.ReconnectStormFraction > 1.0 {
		p.ReconnectStormFraction = 1.0
	}
	if p.ReconnectStormWindow <= 0 {
		p.ReconnectStormWindow = 60 * time.Second
	}
	if p.LeaseRefreshInterval <= 0 {
		p.LeaseRefreshInterval = 12 * time.Hour
	}
	if p.PQRotateInterval <= 0 {
		p.PQRotateInterval = pqdaemon.DefaultRotateInterval
	}
	if p.WGKeepaliveInterval <= 0 {
		p.WGKeepaliveInterval = 25 * time.Second
	}
	if p.STUNInterval <= 0 {
		p.STUNInterval = 5 * time.Minute
	}
	if p.RelayKeepaliveInterval <= 0 {
		p.RelayKeepaliveInterval = 30 * time.Second
	}
	if p.ReaperScrapeInterval <= 0 {
		p.ReaperScrapeInterval = time.Hour
	}
	if p.DNSQueriesPerNodePerMin < 0 || math.IsNaN(p.DNSQueriesPerNodePerMin) || math.IsInf(p.DNSQueriesPerNodePerMin, 0) {
		p.DNSQueriesPerNodePerMin = 2.0
	}
	if p.SymmetricNATFraction < 0 || math.IsNaN(p.SymmetricNATFraction) || math.IsInf(p.SymmetricNATFraction, 0) {
		p.SymmetricNATFraction = 0.20
	}
	if p.SymmetricNATFraction > 1.0 {
		p.SymmetricNATFraction = 1.0
	}
	if p.ActivePeerDegree < 0 {
		p.ActivePeerDegree = 0
	}
	if p.RetroDataKBpsPerActivePair < 0 || math.IsNaN(p.RetroDataKBpsPerActivePair) || math.IsInf(p.RetroDataKBpsPerActivePair, 0) {
		p.RetroDataKBpsPerActivePair = 0
	}
	if p.AvgRetroPacketPayloadBytes < 1 {
		p.AvgRetroPacketPayloadBytes = 256
	}
	if p.SyncDebounceWindow <= 0 {
		p.SyncDebounceWindow = time.Second
	}
	return p
}

func tcpWireBytesAndPackets(payloadBytes float64) (wireBytes, packets float64) {
	if payloadBytes <= 0 {
		return 0, 0
	}
	packets = math.Ceil(payloadBytes / tcpSegmentPayloadBytes)
	wireBytes = payloadBytes + packets*tcpFrameOverheadBytes
	return wireBytes, packets
}

func bytesPerSecToMbps(bytesPerSec float64) float64 {
	return (bytesPerSec * 8.0) / 1e6
}

func buildSamplePeers(count int) (fullPeers, compactPeers []*rcnpb.PeerRecord, err error) {
	fullPeers = make([]*rcnpb.PeerRecord, 0, count)
	compactPeers = make([]*rcnpb.PeerRecord, 0, count)

	for i := 1; i <= count; i++ {
		kp, err := deterministicMLKEMKeyPair(uint64(i))
		if err != nil {
			return nil, nil, fmt.Errorf("generate ML-KEM keypair for peer %d: %w", i, err)
		}
		ekBytes := kp.EncapsulationKeyBytes()
		commit := kp.CommitmentSHA256()

		wgPub := make([]byte, keytable.WGKeySize)
		var seedBuf [8]byte
		binary.BigEndian.PutUint64(seedBuf[:], uint64(i))
		wgHash := sha256.Sum256(append([]byte("rcn-loadmodel-wg-"), seedBuf[:]...))
		copy(wgPub, wgHash[:])
		wgPub[keytable.WGKeySize-1] &= 0x7f

		mgmtIP := keytable.IPv4(10, 253, byte(i>>8), byte(i))
		clientBase := (i - 1) * 2
		clientIP1 := keytable.IPv4(10, 128+byte(clientBase>>16), byte(clientBase>>8), byte(clientBase))
		clientIP2 := keytable.IPv4(10, 128+byte((clientBase+1)>>16), byte((clientBase+1)>>8), byte(clientBase+1))

		underlay := []*rcnpb.UnderlayEndpoint{
			{
				Host: fmt.Sprintf("198.51.%d.%d", (i>>8)%256, (i%254)+1),
				Port: 51820,
			},
		}
		username := fmt.Sprintf("user-%05d", i)

		full := &rcnpb.PeerRecord{
			NodeId:            uint64(i),
			WgPublicKey:       wgPub,
			MgmtIp:            &rcnpb.Ipv4Address{Address: mgmtIP},
			ClientIps:         []*rcnpb.Ipv4Address{{Address: clientIP1}, {Address: clientIP2}},
			UnderlayEndpoints: underlay,
			RelayRegion:       "sjc",
			MlkemPublicKey:    ekBytes,
			MlkemPubkeySha256: commit[:],
			Username:          username,
		}
		compact := &rcnpb.PeerRecord{
			NodeId:            uint64(i),
			WgPublicKey:       wgPub,
			MgmtIp:            &rcnpb.Ipv4Address{Address: mgmtIP},
			ClientIps:         []*rcnpb.Ipv4Address{{Address: clientIP1}, {Address: clientIP2}},
			UnderlayEndpoints: underlay,
			RelayRegion:       "sjc",
			MlkemPubkeySha256: commit[:],
			Username:          username,
		}
		fullPeers = append(fullPeers, full)
		compactPeers = append(compactPeers, compact)
	}
	return fullPeers, compactPeers, nil
}

func deterministicMLKEMKeyPair(id uint64) (*pqpsk.KeyPair, error) {
	var in [16]byte
	copy(in[:8], "RCNMLKEM")
	binary.BigEndian.PutUint64(in[8:], id)
	h1 := sha256.Sum256(in[:])
	in[0] = '2'
	h2 := sha256.Sum256(in[:])
	var seed [pqpsk.MLKEM1024SeedSize]byte
	copy(seed[:32], h1[:])
	copy(seed[32:], h2[:])
	return pqpsk.NewKeyPairFromSeed(seed[:])
}

func signPeers(signer *keytable.SignerV1, epoch uint64, now time.Time, peers []*rcnpb.PeerRecord) (*rcnpb.SignedKeyTable, error) {
	kt := &rcnpb.KeyTable{
		Epoch:         epoch,
		IssuedAtUnix:  now.Unix(),
		ExpiresAtUnix: now.Add(24 * time.Hour).Unix(),
		Peers:         peers,
		SuiteVersion:  rcnpb.CryptoSuiteVersion_CRYPTO_SUITE_VERSION_V1,
	}
	return signer.SignKeyTable(kt)
}

func gzipSize(data []byte) (int, error) {
	var buf bytes.Buffer
	zw := gzip.NewWriter(&buf)
	if _, err := zw.Write(data); err != nil {
		return 0, err
	}
	if err := zw.Close(); err != nil {
		return 0, err
	}
	return buf.Len(), nil
}

// measureSampleReaperMetricsBytes builds a realistic HTTP/1.1 /metrics response
// matching endpoint/controllers/metrics.go for an endpoint with 2 client IPs.
func measureSampleReaperMetricsBytes() int {
	const sample = "HTTP/1.1 200 OK\r\n" +
		"Content-Type: text/plain; version=0.0.4; charset=utf-8\r\n" +
		"Content-Length: 1732\r\n" +
		"\r\n" +
		"# HELP rcn_up Whether the RCN endpoint daemon is up.\n" +
		"# TYPE rcn_up gauge\n" +
		"rcn_up 1\n" +
		"# HELP rcn_sync_epoch Highest verified KeyTable epoch applied by the endpoint.\n" +
		"# TYPE rcn_sync_epoch gauge\n" +
		"rcn_sync_epoch 1042\n" +
		"# HELP rcn_peer_count Number of active remote WireGuard peers.\n" +
		"# TYPE rcn_peer_count gauge\n" +
		"rcn_peer_count 99\n" +
		"# HELP rcn_pq_psk_peers Number of active remote WireGuard peers with negotiated post-quantum PresharedKeys.\n" +
		"# TYPE rcn_pq_psk_peers gauge\n" +
		"rcn_pq_psk_peers 99\n" +
		"# HELP rcn_lease_expired Whether the active KeyTable lease has expired (1 = expired, 0 = valid).\n" +
		"# TYPE rcn_lease_expired gauge\n" +
		"rcn_lease_expired 0\n" +
		"# HELP rcn_coord_connected Whether the coordination stream is currently connected (1 = connected, 0 = disconnected).\n" +
		"# TYPE rcn_coord_connected gauge\n" +
		"rcn_coord_connected 1\n" +
		"# HELP rcn_nat_mapping_count Number of configured 1:1 NAT mappings.\n" +
		"# TYPE rcn_nat_mapping_count gauge\n" +
		"rcn_nat_mapping_count 2\n" +
		"# HELP rcn_stun_discoveries Total number of STUN underlay discoveries completed.\n" +
		"# TYPE rcn_stun_discoveries counter\n" +
		"rcn_stun_discoveries 288\n" +
		"# HELP rcn_relay_connected Whether the blind UDP relay fallback client is currently connected (1 = connected, 0 = disconnected).\n" +
		"# TYPE rcn_relay_connected gauge\n" +
		"rcn_relay_connected 1\n" +
		"# HELP rcn_relayed_packets_total Total number of opaque packets sent and received via the blind UDP relay.\n" +
		"# TYPE rcn_relayed_packets_total counter\n" +
		"rcn_relayed_packets_total 12480\n" +
		"# HELP rcn_allocation_pings_ok Successful local LAN ping probes per allocated client overlay IP.\n" +
		"# TYPE rcn_allocation_pings_ok counter\n" +
		"rcn_allocation_pings_ok{ip=\"10.128.0.1\"} 1440\n" +
		"rcn_allocation_pings_ok{ip=\"10.128.0.2\"} 1440\n" +
		"# HELP rcn_allocation_pings_total Total local LAN ping probes attempted per allocated client overlay IP.\n" +
		"# TYPE rcn_allocation_pings_total counter\n" +
		"rcn_allocation_pings_total{ip=\"10.128.0.1\"} 1440\n" +
		"rcn_allocation_pings_total{ip=\"10.128.0.2\"} 1440\n" +
		"# HELP rcn_allocation_rx_packets Inbound overlay packets observed per allocated client overlay IP.\n" +
		"# TYPE rcn_allocation_rx_packets counter\n" +
		"rcn_allocation_rx_packets{ip=\"10.128.0.1\"} 58210\n" +
		"rcn_allocation_rx_packets{ip=\"10.128.0.2\"} 19402\n"
	return len(sample)
}
