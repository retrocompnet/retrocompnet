package loadmodel_test

import (
	"math"
	"math/rand/v2"
	"os"
	"strconv"
	"strings"
	"sync"
	"testing"
	"time"

	"retrocomp.network/endpoint/pqdaemon"
	"retrocomp.network/relay"
	"retrocomp.network/tools/loadmodel"
)

var (
	sharedSizesOnce sync.Once
	sharedSizes     loadmodel.WireSizes
	sharedSizesErr  error
)

func mustWireSizes(t *testing.T) loadmodel.WireSizes {
	t.Helper()
	sharedSizesOnce.Do(func() {
		sharedSizes, sharedSizesErr = loadmodel.MeasureWireSizes()
	})
	if sharedSizesErr != nil {
		t.Fatalf("MeasureWireSizes() unexpected error: %v", sharedSizesErr)
	}
	return sharedSizes
}

func genSeed(t *testing.T) uint64 {
	t.Helper()
	var seed uint64
	if raw := os.Getenv("RCN_GEN_SEED"); raw != "" {
		parsed, err := strconv.ParseUint(raw, 0, 64)
		if err != nil {
			t.Fatalf("parse RCN_GEN_SEED=%q: %v", raw, err)
		}
		seed = parsed
	} else {
		seed = uint64(time.Now().UnixNano())
	}
	t.Logf("generative seed=%d (reproduce with RCN_GEN_SEED=%d)", seed, seed)
	return seed
}

func TestMeasureWireSizes(t *testing.T) {
	sizes := mustWireSizes(t)

	if sizes.PQMessageBytes != pqdaemon.MessageSize || sizes.PQMessageBytes != 1624 {
		t.Errorf("PQMessageBytes = %d, want %d", sizes.PQMessageBytes, pqdaemon.MessageSize)
	}
	if sizes.PQMessageWireBytes != 1652 {
		t.Errorf("PQMessageWireBytes = %d, want 1652", sizes.PQMessageWireBytes)
	}
	if sizes.PQRoundTripWireBytes != 3304 {
		t.Errorf("PQRoundTripWireBytes = %d, want 3304", sizes.PQRoundTripWireBytes)
	}
	if sizes.RelayHeaderBytes != relay.ForwardHeaderSize || sizes.RelayHeaderBytes != 74 {
		t.Errorf("RelayHeaderBytes = %d, want %d", sizes.RelayHeaderBytes, relay.ForwardHeaderSize)
	}
	if sizes.RelayEncapWireBytes != 102 {
		t.Errorf("RelayEncapWireBytes = %d, want 102", sizes.RelayEncapWireBytes)
	}
	if sizes.RelayRegisterBytes != relay.RegisterFrameSize || sizes.RelayRegisterBytes != 40 {
		t.Errorf("RelayRegisterBytes = %d, want %d", sizes.RelayRegisterBytes, relay.RegisterFrameSize)
	}
	if sizes.STUNRequestBytes != 20 || sizes.STUNRequestWireBytes != 48 {
		t.Errorf("STUNRequest = (%d, %d), want (20, 48)", sizes.STUNRequestBytes, sizes.STUNRequestWireBytes)
	}
	if sizes.STUNResponseBytes != 32 || sizes.STUNResponseWireBytes != 60 {
		t.Errorf("STUNResponse = (%d, %d), want (32, 60)", sizes.STUNResponseBytes, sizes.STUNResponseWireBytes)
	}
	if sizes.DNSQueryBytes < 40 || sizes.DNSResponseBytes <= sizes.DNSQueryBytes {
		t.Errorf("DNS sizes = (query=%d, resp=%d), want query >= 40 and resp > query", sizes.DNSQueryBytes, sizes.DNSResponseBytes)
	}
	if sizes.V1EnvelopeOverheadBytes < 3400 {
		t.Errorf("V1EnvelopeOverheadBytes = %d, want >= 3400 (ECDSA P-384 + ML-DSA-65)", sizes.V1EnvelopeOverheadBytes)
	}
	if sizes.MLDSASigBytes != 3309 {
		t.Errorf("MLDSASigBytes = %d, want 3309 (FIPS 204 ML-DSA-65)", sizes.MLDSASigBytes)
	}
	if sizes.FullPerPeerBytes <= float64(sizes.MLKEMPublicKeyBytes) {
		t.Errorf("FullPerPeerBytes = %.2f, want > %d", sizes.FullPerPeerBytes, sizes.MLKEMPublicKeyBytes)
	}
	if sizes.CompactPerPeerBytes <= 50 || sizes.CompactPerPeerBytes >= 300 {
		t.Errorf("CompactPerPeerBytes = %.2f, want in (50, 300)", sizes.CompactPerPeerBytes)
	}
	if sizes.DeltaCompactBytes >= sizes.DeltaFullBytes {
		t.Errorf("DeltaCompactBytes (%d) >= DeltaFullBytes (%d), want strictly less", sizes.DeltaCompactBytes, sizes.DeltaFullBytes)
	}

	if len(sizes.KeyTableSamples) != 4 {
		t.Fatalf("len(KeyTableSamples) = %d, want 4", len(sizes.KeyTableSamples))
	}
	prevFull, prevCompact := 0, 0
	for _, s := range sizes.KeyTableSamples {
		if s.FullBytes <= prevFull {
			t.Errorf("KeyTable FullBytes not strictly increasing at N=%d: got %d <= %d", s.Peers, s.FullBytes, prevFull)
		}
		if s.CompactBytes <= prevCompact {
			t.Errorf("KeyTable CompactBytes not strictly increasing at N=%d: got %d <= %d", s.Peers, s.CompactBytes, prevCompact)
		}
		if s.CompactBytes >= s.FullBytes {
			t.Errorf("KeyTable CompactBytes (%d) >= FullBytes (%d) at N=%d", s.CompactBytes, s.FullBytes, s.Peers)
		}
		if s.FullGzipBytes <= 0 || s.CompactGzipBytes <= 0 {
			t.Errorf("non-positive gzip bytes at N=%d: full=%d compact=%d", s.Peers, s.FullGzipBytes, s.CompactGzipBytes)
		}
		prevFull = s.FullBytes
		prevCompact = s.CompactBytes
	}

	// Verify estimation helpers at sampled and unsampled points.
	if got := sizes.EstimateFullKeyTableBytes(0); got != sizes.V1EnvelopeOverheadBytes {
		t.Errorf("EstimateFullKeyTableBytes(0) = %d, want %d", got, sizes.V1EnvelopeOverheadBytes)
	}
	if got := sizes.EstimateCompactKeyTableBytes(0); got != sizes.V1EnvelopeOverheadBytes {
		t.Errorf("EstimateCompactKeyTableBytes(0) = %d, want %d", got, sizes.V1EnvelopeOverheadBytes)
	}
	if got := sizes.EstimateFullKeyTableBytes(10000); got <= loadmodel.GRPCDefaultMaxMsgBytes {
		t.Errorf("EstimateFullKeyTableBytes(10000) = %d, want > %d", got, loadmodel.GRPCDefaultMaxMsgBytes)
	}
	if got := sizes.EstimateCompactKeyTableBytes(10000); got >= loadmodel.GRPCDefaultMaxMsgBytes {
		t.Errorf("EstimateCompactKeyTableBytes(10000) = %d, want < %d", got, loadmodel.GRPCDefaultMaxMsgBytes)
	}
}

func TestBenchmarkCryptoPrimitivesN(t *testing.T) {
	timings, err := loadmodel.BenchmarkCryptoPrimitivesN(2)
	if err != nil {
		t.Fatalf("BenchmarkCryptoPrimitivesN(2) error: %v", err)
	}
	if timings.Iterations != 2 {
		t.Errorf("Iterations = %d, want 2", timings.Iterations)
	}
	checks := []struct {
		name string
		dur  time.Duration
	}{
		{"SignKeyTable10", timings.SignKeyTable10},
		{"SignKeyTable100", timings.SignKeyTable100},
		{"SignKeyTable1000", timings.SignKeyTable1000},
		{"SignKeyTable1000Compact", timings.SignKeyTable1000Compact},
		{"VerifyKeyTable10", timings.VerifyKeyTable10},
		{"VerifyKeyTable100", timings.VerifyKeyTable100},
		{"VerifyKeyTable1000", timings.VerifyKeyTable1000},
		{"VerifyKeyTable1000Comp", timings.VerifyKeyTable1000Comp},
		{"PQInitiate", timings.PQInitiate},
		{"PQRespond", timings.PQRespond},
		{"PQFinalize", timings.PQFinalize},
		{"PQFullExchange", timings.PQFullExchange},
	}
	for _, c := range checks {
		if c.dur <= 0 {
			t.Errorf("%s = %v, want > 0", c.name, c.dur)
		}
	}
}

func TestEvaluateMonotonicityAndOptimizationGains(t *testing.T) {
	sizes := mustWireSizes(t)
	scales := []int{10, 100, 1000, 10000}

	for _, mode := range []loadmodel.ScaleMode{loadmodel.ModeEagerBaseline, loadmodel.ModeScaledOptimized} {
		t.Run(mode.String(), func(t *testing.T) {
			var prev loadmodel.ScenarioReport
			for i, n := range scales {
				rep := loadmodel.Evaluate(sizes, loadmodel.DefaultWorkloadParams(n, mode))
				assertFiniteNonNegative(t, rep)
				if i > 0 {
					if rep.Coord.TotalEgressMbps <= prev.Coord.TotalEgressMbps {
						t.Errorf("Coord.TotalEgressMbps not monotonic at N=%d: got %f <= %f", n, rep.Coord.TotalEgressMbps, prev.Coord.TotalEgressMbps)
					}
					if rep.Coord.TotalPPS <= prev.Coord.TotalPPS {
						t.Errorf("Coord.TotalPPS not monotonic at N=%d: got %f <= %f", n, rep.Coord.TotalPPS, prev.Coord.TotalPPS)
					}
					if rep.Relay.Conservative.EgressMbps <= prev.Relay.Conservative.EgressMbps {
						t.Errorf("Relay.Conservative.EgressMbps not monotonic at N=%d: got %f <= %f", n, rep.Relay.Conservative.EgressMbps, prev.Relay.Conservative.EgressMbps)
					}
					if rep.Relay.Conservative.TotalPPS <= prev.Relay.Conservative.TotalPPS {
						t.Errorf("Relay.Conservative.TotalPPS not monotonic at N=%d: got %f <= %f", n, rep.Relay.Conservative.TotalPPS, prev.Relay.Conservative.TotalPPS)
					}
					if rep.Coord.SnapshotBytes <= prev.Coord.SnapshotBytes {
						t.Errorf("Coord.SnapshotBytes not monotonic at N=%d: got %d <= %d", n, rep.Coord.SnapshotBytes, prev.Coord.SnapshotBytes)
					}
				}
				prev = rep
			}
		})
	}

	// Verify ModeScaledOptimized strictly reduces coord egress and per-Pi idle
	// overhead at N >= 1000, and detects the 4 MiB gRPC frame cliff at N=10000.
	for _, n := range []int{1000, 10000} {
		base := loadmodel.Evaluate(sizes, loadmodel.DefaultWorkloadParams(n, loadmodel.ModeEagerBaseline))
		opt := loadmodel.Evaluate(sizes, loadmodel.DefaultWorkloadParams(n, loadmodel.ModeScaledOptimized))

		if opt.Coord.TotalEgressMbps >= base.Coord.TotalEgressMbps {
			t.Errorf("N=%d: optimized Coord.TotalEgressMbps (%f) >= baseline (%f)", n, opt.Coord.TotalEgressMbps, base.Coord.TotalEgressMbps)
		}
		if opt.Endpoint.ControlIngressKBps >= base.Endpoint.ControlIngressKBps {
			t.Errorf("N=%d: optimized Endpoint.ControlIngressKBps (%f) >= baseline (%f)", n, opt.Endpoint.ControlIngressKBps, base.Endpoint.ControlIngressKBps)
		}
		if opt.Endpoint.PQBandwidthKBps >= base.Endpoint.PQBandwidthKBps {
			t.Errorf("N=%d: optimized Endpoint.PQBandwidthKBps (%f) >= baseline (%f)", n, opt.Endpoint.PQBandwidthKBps, base.Endpoint.PQBandwidthKBps)
		}
		if opt.Endpoint.WGIdleKBps >= base.Endpoint.WGIdleKBps {
			t.Errorf("N=%d: optimized Endpoint.WGIdleKBps (%f) >= baseline (%f)", n, opt.Endpoint.WGIdleKBps, base.Endpoint.WGIdleKBps)
		}
		if opt.Endpoint.WGSyncConfPerSec >= base.Endpoint.WGSyncConfPerSec {
			t.Errorf("N=%d: optimized Endpoint.WGSyncConfPerSec (%f) >= baseline (%f)", n, opt.Endpoint.WGSyncConfPerSec, base.Endpoint.WGSyncConfPerSec)
		}
		if opt.Relay.Conservative.EgressMbps >= base.Relay.Conservative.EgressMbps {
			t.Errorf("N=%d: optimized Relay.Conservative.EgressMbps (%f) >= baseline (%f)", n, opt.Relay.Conservative.EgressMbps, base.Relay.Conservative.EgressMbps)
		}
	}

	base10k := loadmodel.Evaluate(sizes, loadmodel.DefaultWorkloadParams(10000, loadmodel.ModeEagerBaseline))
	opt10k := loadmodel.Evaluate(sizes, loadmodel.DefaultWorkloadParams(10000, loadmodel.ModeScaledOptimized))
	if !base10k.Coord.ExceedsGRPCDefaultLimit {
		t.Errorf("N=10000 baseline ExceedsGRPCDefaultLimit = false, want true (snapshot=%d B)", base10k.Coord.SnapshotBytes)
	}
	if base10k.Endpoint.Verdict != loadmodel.VerdictOverloaded {
		t.Errorf("N=10000 baseline Pi Verdict = %v, want %v", base10k.Endpoint.Verdict, loadmodel.VerdictOverloaded)
	}
	if opt10k.Coord.ExceedsGRPCDefaultLimit {
		t.Errorf("N=10000 optimized ExceedsGRPCDefaultLimit = true, want false (snapshot=%d B)", opt10k.Coord.SnapshotBytes)
	}
	if opt10k.Endpoint.Verdict == loadmodel.VerdictOverloaded {
		t.Errorf("N=10000 optimized Pi Verdict = OVERLOADED (%s), want OK or DEGRADED", opt10k.Endpoint.BottleneckReason)
	}
}

func TestFormatMarkdownReportAndLabels(t *testing.T) {
	sizes := mustWireSizes(t)
	timings := loadmodel.CryptoTimings{
		Iterations:              2,
		GoOS:                    "linux",
		GoArch:                  "amd64",
		NumCPU:                  4,
		SignKeyTable10:          200 * time.Microsecond,
		SignKeyTable100:         2 * time.Millisecond,
		SignKeyTable1000:        25 * time.Millisecond,
		SignKeyTable1000Compact: 3 * time.Millisecond,
		VerifyKeyTable10:        150 * time.Microsecond,
		VerifyKeyTable100:       1500 * time.Microsecond,
		VerifyKeyTable1000:      18 * time.Millisecond,
		VerifyKeyTable1000Comp:  2 * time.Millisecond,
		PQInitiate:              40 * time.Microsecond,
		PQRespond:               90 * time.Microsecond,
		PQFinalize:              50 * time.Microsecond,
		PQFullExchange:          180 * time.Microsecond,
	}

	var base, opt []loadmodel.ScenarioReport
	for _, n := range []int{10, 100, 1000, 10000} {
		base = append(base, loadmodel.Evaluate(sizes, loadmodel.DefaultWorkloadParams(n, loadmodel.ModeEagerBaseline)))
		opt = append(opt, loadmodel.Evaluate(sizes, loadmodel.DefaultWorkloadParams(n, loadmodel.ModeScaledOptimized)))
	}

	md := loadmodel.FormatMarkdownReport(sizes, timings, base, opt)
	for _, want := range []string{
		"## 1. Measured Protocol Wire Framing",
		"## 2. Measured `SignedKeyTable` Scaling & Gzip Compression",
		"## 3. Live Cryptographic Micro-Benchmarks",
		"## 4. Coordination Control Plane (`coord`) Comparison",
		"## 5. Per-Endpoint (Raspberry Pi 3 / Pi Zero 2 W) Comparison",
		"## 6. Blind Encrypted Relay (`relay`) & Mesh Offload Comparison",
		"EXCEEDS 4 MiB",
		"OVERLOADED",
	} {
		if !strings.Contains(md, want) {
			t.Errorf("FormatMarkdownReport() missing expected substring %q", want)
		}
	}

	if got := loadmodel.ScaleMode(99).String(); !strings.Contains(got, "99") {
		t.Errorf("unknown ScaleMode.String() = %q, want to contain 99", got)
	}
	if got := loadmodel.PiVerdict(99).String(); !strings.Contains(got, "99") {
		t.Errorf("unknown PiVerdict.String() = %q, want to contain 99", got)
	}
	if got := loadmodel.VerdictDegraded.String(); got != "DEGRADED" {
		t.Errorf("VerdictDegraded.String() = %q, want DEGRADED", got)
	}
}

func TestEvaluateDefensiveNormalization(t *testing.T) {
	sizes := mustWireSizes(t)
	bad := loadmodel.WorkloadParams{
		Participants:               0,
		ClientIPsPerNode:           math.NaN(),
		CoordChurnPerNodePerHour:   math.Inf(1),
		ReconnectStormFraction:     5.0,
		ReconnectStormWindow:       0,
		LeaseRefreshInterval:       -time.Second,
		PQRotateInterval:           0,
		WGKeepaliveInterval:        0,
		STUNInterval:               0,
		RelayKeepaliveInterval:     0,
		ReaperScrapeInterval:       0,
		DNSQueriesPerNodePerMin:    -10,
		SymmetricNATFraction:       2.5,
		ActivePeerDegree:           -3,
		RetroDataKBpsPerActivePair: math.NaN(),
		AvgRetroPacketPayloadBytes: 0,
		SyncDebounceWindow:         0,
		Mode:                       loadmodel.ModeScaledOptimized,
	}
	rep := loadmodel.Evaluate(sizes, bad)
	assertFiniteNonNegative(t, rep)
	if rep.Params.Participants != 1 {
		t.Errorf("normalized Participants = %d, want 1", rep.Params.Participants)
	}
}

func TestGenerativeCapacityModelInvariants(t *testing.T) {
	sizes := mustWireSizes(t)
	seed := genSeed(t)
	rng := rand.New(rand.NewPCG(seed, seed^0x9e3779b97f4a7c15))

	const trials = 500
	for trial := range trials {
		n := 1 + rng.IntN(25000)
		params := loadmodel.WorkloadParams{
			Participants:               n,
			ClientIPsPerNode:           float64(rng.IntN(16)),
			CoordChurnPerNodePerHour:   rng.Float64() * 4.0,
			ReconnectStormFraction:     rng.Float64(),
			ReconnectStormWindow:       time.Duration(1+rng.IntN(600)) * time.Second,
			LeaseRefreshInterval:       time.Duration(1+rng.IntN(48)) * time.Hour,
			PQRotateInterval:           time.Duration(10+rng.IntN(600)) * time.Second,
			WGKeepaliveInterval:        time.Duration(5+rng.IntN(120)) * time.Second,
			STUNInterval:               time.Duration(30+rng.IntN(1200)) * time.Second,
			RelayKeepaliveInterval:     time.Duration(5+rng.IntN(120)) * time.Second,
			ReaperScrapeInterval:       time.Duration(5+rng.IntN(240)) * time.Minute,
			DNSQueriesPerNodePerMin:    rng.Float64() * 20.0,
			SymmetricNATFraction:       rng.Float64(),
			ActivePeerDegree:           rng.IntN(32),
			RetroDataKBpsPerActivePair: rng.Float64() * 500.0,
			AvgRetroPacketPayloadBytes: 64 + rng.IntN(1336),
			SyncDebounceWindow:         time.Duration(100+rng.IntN(5000)) * time.Millisecond,
			Mode:                       loadmodel.ModeEagerBaseline,
		}

		base := loadmodel.Evaluate(sizes, params)
		assertFiniteNonNegative(t, base)

		params.Mode = loadmodel.ModeScaledOptimized
		opt := loadmodel.Evaluate(sizes, params)
		assertFiniteNonNegative(t, opt)

		// Invariant 1: Compact snapshot never exceeds full snapshot.
		if opt.Coord.SnapshotBytes > base.Coord.SnapshotBytes {
			t.Fatalf("trial %d (N=%d): opt SnapshotBytes (%d) > base (%d)", trial, n, opt.Coord.SnapshotBytes, base.Coord.SnapshotBytes)
		}

		// Invariant 2: Conservative relay probability >= SymToSym probability.
		for _, rep := range []loadmodel.ScenarioReport{base, opt} {
			if rep.Relay.Conservative.RelayedPairFraction+1e-12 < rep.Relay.SymToSym.RelayedPairFraction {
				t.Fatalf("trial %d: Conservative frac %f < SymToSym frac %f", trial, rep.Relay.Conservative.RelayedPairFraction, rep.Relay.SymToSym.RelayedPairFraction)
			}
			if rep.Relay.Conservative.EgressMbps+1e-12 < rep.Relay.SymToSym.EgressMbps {
				t.Fatalf("trial %d: Conservative EgressMbps %f < SymToSym %f", trial, rep.Relay.Conservative.EgressMbps, rep.Relay.SymToSym.EgressMbps)
			}
			// Invariant 3: Direct + Relayed data plane equals Total data plane.
			sum := rep.Mesh.DirectP2PDataMbps + rep.Mesh.RelayedDataMbps
			if math.Abs(sum-rep.Mesh.TotalDataPlaneMbps) > 1e-6*(1.0+rep.Mesh.TotalDataPlaneMbps) {
				t.Fatalf("trial %d: Direct (%f) + Relayed (%f) != Total (%f)", trial, rep.Mesh.DirectP2PDataMbps, rep.Mesh.RelayedDataMbps, rep.Mesh.TotalDataPlaneMbps)
			}
			// Invariant 4: Coord total egress >= watch egress.
			if rep.Coord.TotalEgressMbps+1e-12 < rep.Coord.WatchEgressMbps {
				t.Fatalf("trial %d: Coord TotalEgressMbps (%f) < WatchEgressMbps (%f)", trial, rep.Coord.TotalEgressMbps, rep.Coord.WatchEgressMbps)
			}
			// Invariant 5: Relay ingress >= egress (registration/keepalive is ingress-only).
			if rep.Relay.Conservative.IngressMbps+1e-12 < rep.Relay.Conservative.EgressMbps {
				t.Fatalf("trial %d: Relay IngressMbps (%f) < EgressMbps (%f)", trial, rep.Relay.Conservative.IngressMbps, rep.Relay.Conservative.EgressMbps)
			}
		}
	}
}

func assertFiniteNonNegative(t *testing.T, r loadmodel.ScenarioReport) {
	t.Helper()
	vals := []struct {
		name string
		v    float64
	}{
		{"Coord.SigningRatePerSec", r.Coord.SigningRatePerSec},
		{"Coord.WatchEgressKBps", r.Coord.WatchEgressKBps},
		{"Coord.WatchEgressMbps", r.Coord.WatchEgressMbps},
		{"Coord.WatchEgressPPS", r.Coord.WatchEgressPPS},
		{"Coord.STUNIngressKBps", r.Coord.STUNIngressKBps},
		{"Coord.STUNEgressKBps", r.Coord.STUNEgressKBps},
		{"Coord.STUNPPS", r.Coord.STUNPPS},
		{"Coord.DNSIngressKBps", r.Coord.DNSIngressKBps},
		{"Coord.DNSEgressKBps", r.Coord.DNSEgressKBps},
		{"Coord.DNSPPS", r.Coord.DNSPPS},
		{"Coord.ReaperIngressKBps", r.Coord.ReaperIngressKBps},
		{"Coord.ReaperEgressKBps", r.Coord.ReaperEgressKBps},
		{"Coord.ReaperPPS", r.Coord.ReaperPPS},
		{"Coord.LazyMLKEMEgressKBps", r.Coord.LazyMLKEMEgressKBps},
		{"Coord.TotalIngressKBps", r.Coord.TotalIngressKBps},
		{"Coord.TotalEgressKBps", r.Coord.TotalEgressKBps},
		{"Coord.TotalIngressMbps", r.Coord.TotalIngressMbps},
		{"Coord.TotalEgressMbps", r.Coord.TotalEgressMbps},
		{"Coord.TotalPPS", r.Coord.TotalPPS},
		{"Coord.StormTransferGB", r.Coord.StormTransferGB},
		{"Coord.StormGzipTransferGB", r.Coord.StormGzipTransferGB},
		{"Coord.StormEgressMbps", r.Coord.StormEgressMbps},
		{"Coord.StormGzipEgressMbps", r.Coord.StormGzipEgressMbps},
		{"Coord.MonthlyEgressTB", r.Coord.MonthlyEgressTB},
		{"Endpoint.ControlIngressKBps", r.Endpoint.ControlIngressKBps},
		{"Endpoint.ControlEgressKBps", r.Endpoint.ControlEgressKBps},
		{"Endpoint.PQHandshakesPerSec", r.Endpoint.PQHandshakesPerSec},
		{"Endpoint.PQBandwidthKBps", r.Endpoint.PQBandwidthKBps},
		{"Endpoint.PQPPS", r.Endpoint.PQPPS},
		{"Endpoint.WGIdleKBps", r.Endpoint.WGIdleKBps},
		{"Endpoint.WGIdlePPS", r.Endpoint.WGIdlePPS},
		{"Endpoint.ActiveDataKBps", r.Endpoint.ActiveDataKBps},
		{"Endpoint.ActiveDataPPS", r.Endpoint.ActiveDataPPS},
		{"Endpoint.TotalIngressKBps", r.Endpoint.TotalIngressKBps},
		{"Endpoint.TotalEgressKBps", r.Endpoint.TotalEgressKBps},
		{"Endpoint.TotalPPS", r.Endpoint.TotalPPS},
		{"Endpoint.WGSyncConfPerSec", r.Endpoint.WGSyncConfPerSec},
		{"Endpoint.EstimatedRAMMB", r.Endpoint.EstimatedRAMMB},
		{"Relay.Conservative.IngressMbps", r.Relay.Conservative.IngressMbps},
		{"Relay.Conservative.EgressMbps", r.Relay.Conservative.EgressMbps},
		{"Relay.Conservative.TotalPPS", r.Relay.Conservative.TotalPPS},
		{"Relay.SymToSym.IngressMbps", r.Relay.SymToSym.IngressMbps},
		{"Relay.SymToSym.EgressMbps", r.Relay.SymToSym.EgressMbps},
		{"Relay.SymToSym.TotalPPS", r.Relay.SymToSym.TotalPPS},
		{"Mesh.TotalDataPlaneMbps", r.Mesh.TotalDataPlaneMbps},
		{"Mesh.DirectP2PDataMbps", r.Mesh.DirectP2PDataMbps},
		{"Mesh.RelayedDataMbps", r.Mesh.RelayedDataMbps},
		{"Mesh.CentralControlAndRelayMbps", r.Mesh.CentralControlAndRelayMbps},
		{"Mesh.DataPlaneOffloadFraction", r.Mesh.DataPlaneOffloadFraction},
	}
	for _, item := range vals {
		if math.IsNaN(item.v) || math.IsInf(item.v, 0) || item.v < 0 {
			t.Fatalf("invalid metric %s = %v (N=%d, mode=%v)", item.name, item.v, r.Params.Participants, r.Params.Mode)
		}
	}
	if r.Coord.SnapshotBytes < 0 || r.Coord.BroadcastEventBytes < 0 || r.Coord.StormNodes < 0 {
		t.Fatalf("negative integer field in CoordReport: %+v", r.Coord)
	}
	if r.Endpoint.PQPeers < 0 || r.Endpoint.WGKeepalivePeers < 0 || r.Endpoint.ActiveDataPeers < 0 {
		t.Fatalf("negative integer field in EndpointReport: %+v", r.Endpoint)
	}
}
