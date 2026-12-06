// The loadmodel command measures exact RCN wire sizes and cryptographic
// primitive latencies and prints a complete capacity and bandwidth report across
// network scales N = 10, 100, 1,000, and 10,000.
package main

import (
	"flag"
	"fmt"
	"os"

	"retrocomp.network/tools/loadmodel"
)

var benchIterations = flag.Int("bench-iters", loadmodel.DefaultBenchmarkIterations, "number of timed iterations per cryptographic micro-benchmark")

func main() {
	flag.Parse()
	if err := run(*benchIterations); err != nil {
		fmt.Fprintf(os.Stderr, "loadmodel: %v\n", err)
		os.Exit(1)
	}
}

func run(iters int) error {
	sizes, err := loadmodel.MeasureWireSizes()
	if err != nil {
		return fmt.Errorf("measure wire sizes: %w", err)
	}
	timings, err := loadmodel.BenchmarkCryptoPrimitivesN(iters)
	if err != nil {
		return fmt.Errorf("benchmark crypto primitives: %w", err)
	}

	scales := []int{10, 100, 1000, 10000}
	baseline := make([]loadmodel.ScenarioReport, 0, len(scales))
	optimized := make([]loadmodel.ScenarioReport, 0, len(scales))
	for _, n := range scales {
		baseline = append(baseline, loadmodel.Evaluate(sizes, loadmodel.DefaultWorkloadParams(n, loadmodel.ModeEagerBaseline)))
		optimized = append(optimized, loadmodel.Evaluate(sizes, loadmodel.DefaultWorkloadParams(n, loadmodel.ModeScaledOptimized)))
	}

	fmt.Print(loadmodel.FormatMarkdownReport(sizes, timings, baseline, optimized))

	// Print auxiliary sensitivity tables (NAT fraction sweep + burst retro file transfer + exact cliffs).
	fmt.Printf("## 7. Blind Relay Sensitivity Sweep ($f_{\\text{sym}} \\in \\{10\\%%, 20\\%%, 30\\%%\\}$, Scaled Optimized)\n\n")
	fmt.Printf("| $N$ | $f_{\\text{sym}}$ | Conservative Egress ($1-(1-f)^2$, Mbps / TB/mo) | Sym-to-Sym Egress ($f^2$, Mbps / TB/mo) | Direct P2P Offload |\n")
	fmt.Printf("| ---: | ---: | ---: | ---: | ---: |\n")
	for _, n := range scales {
		for _, fSym := range []float64{0.10, 0.20, 0.30} {
			params := loadmodel.DefaultWorkloadParams(n, loadmodel.ModeScaledOptimized)
			params.SymmetricNATFraction = fSym
			rep := loadmodel.Evaluate(sizes, params)
			fmt.Printf("| %d | %.0f%% | %.3f Mbps / %.3f TB | %.3f Mbps / %.3f TB | %.1f%% |\n",
				n, fSym*100.0,
				rep.Relay.Conservative.EgressMbps, rep.Relay.Conservative.MonthlyEgressTB,
				rep.Relay.SymToSym.EgressMbps, rep.Relay.SymToSym.MonthlyEgressTB,
				rep.Mesh.DataPlaneOffloadFraction*100.0)
		}
	}
	fmt.Println()

	fmt.Printf("## 8. Burst Retro File Transfer Scenario (250 KB/s per Active Pair, 1,024 B Avg Payload, Scaled Optimized)\n\n")
	fmt.Printf("| $N$ | Per-Endpoint Active Data (KB/s) | Per-Endpoint Total PPS | Pi Verdict | Relay Conservative Egress (Mbps) | Mesh Direct P2P (Mbps) |\n")
	fmt.Printf("| ---: | ---: | ---: | :--- | ---: | ---: |\n")
	for _, n := range scales {
		params := loadmodel.DefaultWorkloadParams(n, loadmodel.ModeScaledOptimized)
		params.RetroDataKBpsPerActivePair = 250.0
		params.AvgRetroPacketPayloadBytes = 1024
		rep := loadmodel.Evaluate(sizes, params)
		fmt.Printf("| %d | %.1f | %.1f | **%s** (%s) | %.2f | %.2f |\n",
			n,
			rep.Endpoint.ActiveDataKBps,
			rep.Endpoint.TotalPPS,
			rep.Endpoint.Verdict,
			rep.Endpoint.BottleneckReason,
			rep.Relay.Conservative.EgressMbps,
			rep.Mesh.DirectP2PDataMbps)
	}
	fmt.Println()

	// Exact scaling thresholds for Eager Baseline.
	grpcCliffN := int((float64(loadmodel.GRPCDefaultMaxMsgBytes-sizes.V1EnvelopeOverheadBytes) / sizes.FullPerPeerBytes))
	wgSyncOverloadN := findThresholdN(sizes, loadmodel.ModeEagerBaseline, func(r loadmodel.ScenarioReport) bool {
		return r.Endpoint.WGSyncConfPerSec > 2.0
	})
	coord10MbpsN := findThresholdN(sizes, loadmodel.ModeEagerBaseline, func(r loadmodel.ScenarioReport) bool {
		return r.Coord.TotalEgressMbps >= 10.0
	})
	coord100MbpsN := findThresholdN(sizes, loadmodel.ModeEagerBaseline, func(r loadmodel.ScenarioReport) bool {
		return r.Coord.TotalEgressMbps >= 100.0
	})
	coord1GbpsN := findThresholdN(sizes, loadmodel.ModeEagerBaseline, func(r loadmodel.ScenarioReport) bool {
		return r.Coord.TotalEgressMbps >= 1000.0
	})
	optCoord100MbpsN := findThresholdN(sizes, loadmodel.ModeScaledOptimized, func(r loadmodel.ScenarioReport) bool {
		return r.Coord.TotalEgressMbps >= 100.0
	})

	fmt.Printf("## 9. Exact Scaling Cliffs (Default Workload Parameters)\n\n")
	fmt.Printf("- Eager Baseline `wg syncconf` > 2.0 exec/s (Pi 3 overload): **N = %d**\n", wgSyncOverloadN)
	fmt.Printf("- Eager Baseline `coord` steady egress >= 10 Mbps: **N = %d**\n", coord10MbpsN)
	fmt.Printf("- Eager Baseline `coord` steady egress >= 100 Mbps: **N = %d**\n", coord100MbpsN)
	fmt.Printf("- Eager Baseline `coord` steady egress >= 1 Gbps: **N = %d**\n", coord1GbpsN)
	fmt.Printf("- Eager Baseline full `SignedKeyTable` exceeds 4 MiB gRPC default limit: **N = %d**\n", grpcCliffN+1)
	fmt.Printf("- Scaled Optimized `coord` steady egress >= 100 Mbps (triggers HA read-replica fanout): **N = %d**\n", optCoord100MbpsN)
	return nil
}

func findThresholdN(sizes loadmodel.WireSizes, mode loadmodel.ScaleMode, pred func(loadmodel.ScenarioReport) bool) int {
	lo, hi := 1, 100000
	if !pred(loadmodel.Evaluate(sizes, loadmodel.DefaultWorkloadParams(hi, mode))) {
		return -1
	}
	for lo < hi {
		mid := lo + (hi-lo)/2
		if pred(loadmodel.Evaluate(sizes, loadmodel.DefaultWorkloadParams(mid, mode))) {
			hi = mid
		} else {
			lo = mid + 1
		}
	}
	return lo
}
