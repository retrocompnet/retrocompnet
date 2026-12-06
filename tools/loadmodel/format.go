package loadmodel

import (
	"fmt"
	"strings"
	"time"
)

// FormatMarkdownReport renders measured wire sizes, live cryptographic
// micro-benchmark timings, and side-by-side baseline vs. scaled-optimized
// capacity tables in GitHub-Flavored Markdown.
func FormatMarkdownReport(sizes WireSizes, timings CryptoTimings, baseline, optimized []ScenarioReport) string {
	var b strings.Builder

	// strings.Builder writes never fail.
	_, _ = fmt.Fprintf(&b, "## 1. Measured Protocol Wire Framing\n\n")
	_, _ = fmt.Fprintf(&b, "| Protocol / Frame | Payload (B) | Transport Overhead (B) | Total Wire (B) | Notes |\n")
	_, _ = fmt.Fprintf(&b, "| :--- | ---: | ---: | ---: | :--- |\n")
	_, _ = fmt.Fprintf(&b, "| `SignedKeyTable` V1 Envelope (`N=0`) | %d | — | %d | ECDSA-P384 (%d B) + ML-DSA-65 (%d B) + proto header |\n",
		sizes.V1EnvelopeOverheadBytes, sizes.V1EnvelopeOverheadBytes, sizes.ECDSASigBytes, sizes.MLDSASigBytes)
	_, _ = fmt.Fprintf(&b, "| `PeerRecord` (Full, w/ ML-KEM-1024) | %.1f | — | %.1f | Marginal per peer (includes %d B ML-KEM-1024 key) |\n",
		sizes.FullPerPeerBytes, sizes.FullPerPeerBytes, sizes.MLKEMPublicKeyBytes)
	_, _ = fmt.Fprintf(&b, "| `PeerRecord` (Compact, commitment only) | %.1f | — | %.1f | Marginal per peer (32 B SHA-256 commitment; lazy key fetch) |\n",
		sizes.CompactPerPeerBytes, sizes.CompactPerPeerBytes)
	_, _ = fmt.Fprintf(&b, "| Single-Peer Signed Delta (Full) | %d | — | %d | 1 full `PeerRecord` + V1 hybrid signatures |\n",
		sizes.DeltaFullBytes, sizes.DeltaFullBytes)
	_, _ = fmt.Fprintf(&b, "| Single-Peer Signed Delta (Compact) | %d | — | %d | 1 compact `PeerRecord` + V1 hybrid signatures |\n",
		sizes.DeltaCompactBytes, sizes.DeltaCompactBytes)
	_, _ = fmt.Fprintf(&b, "| `pqdaemon` RCNP Datagram (`Init`/`Resp`) | %d | %d | %d | %d B round-trip (2 messages per rotation) |\n",
		sizes.PQMessageBytes, IPv4UDPHeaderBytes, sizes.PQMessageWireBytes, sizes.PQRoundTripWireBytes)
	_, _ = fmt.Fprintf(&b, "| `relay` RCNR Register / Keepalive | %d | %d | %d | 40 B control frame + IPv4/UDP |\n",
		sizes.RelayRegisterBytes, IPv4UDPHeaderBytes, sizes.RelayRegisterWireBytes)
	_, _ = fmt.Fprintf(&b, "| `relay` RCNR Forward Encapsulation | %d | %d | %d | Fixed header added to forwarded opaque payload |\n",
		sizes.RelayHeaderBytes, IPv4UDPHeaderBytes, sizes.RelayEncapWireBytes)
	_, _ = fmt.Fprintf(&b, "| `stun` RFC 5389 Binding Request | %d | %d | %d | UDP 3478 underlay probe |\n",
		sizes.STUNRequestBytes, IPv4UDPHeaderBytes, sizes.STUNRequestWireBytes)
	_, _ = fmt.Fprintf(&b, "| `stun` RFC 5389 Binding Response (IPv4) | %d | %d | %d | `XOR-MAPPED-ADDRESS` reply |\n",
		sizes.STUNResponseBytes, IPv4UDPHeaderBytes, sizes.STUNResponseWireBytes)
	_, _ = fmt.Fprintf(&b, "| `dns` Internal Query (`A`, 38-char FQDN) | %d | %d | %d | `vax780.alice.user.i.retrocomp.network.` |\n",
		sizes.DNSQueryBytes, IPv4UDPHeaderBytes, sizes.DNSQueryWireBytes)
	_, _ = fmt.Fprintf(&b, "| `dns` Internal Response (1 `A` RR) | %d | %d | %d | Authoritative answer without compression |\n",
		sizes.DNSResponseBytes, IPv4UDPHeaderBytes, sizes.DNSResponseWireBytes)
	_, _ = fmt.Fprintf(&b, "| WireGuard Handshake Initiation | %d | %d | %d | Noise_IKpsk2 Init |\n",
		WGHandshakeInitPayloadBytes, IPv4UDPHeaderBytes, WGHandshakeInitWireBytes)
	_, _ = fmt.Fprintf(&b, "| WireGuard Handshake Response | %d | %d | %d | Noise_IKpsk2 Resp |\n",
		WGHandshakeRespPayloadBytes, IPv4UDPHeaderBytes, WGHandshakeRespWireBytes)
	_, _ = fmt.Fprintf(&b, "| WireGuard Keepalive / Data Encap | %d | %d | %d | 16 B header + 16 B Poly1305 tag + IPv4/UDP |\n",
		WGKeepalivePayloadBytes, IPv4UDPHeaderBytes, WGKeepaliveWireBytes)
	_, _ = fmt.Fprintf(&b, "| Reaper `/metrics` HTTP Response (2 IPs) | %d | — | %d | OpenMetrics exposition + HTTP/1.1 headers |\n\n",
		sizes.ReaperMetricsBytes, sizes.ReaperMetricsBytes)

	_, _ = fmt.Fprintf(&b, "## 2. Measured `SignedKeyTable` Scaling & Gzip Compression\n\n")
	_, _ = fmt.Fprintf(&b, "| Peers ($N$) | Full Proto (B) | Full Gzip (B) | Full Ratio | Compact Proto (B) | Compact Gzip (B) | Compact Ratio | Full vs. 4 MiB gRPC Limit |\n")
	_, _ = fmt.Fprintf(&b, "| ---: | ---: | ---: | ---: | ---: | ---: | ---: | :--- |\n")
	for _, s := range sizes.KeyTableSamples {
		fullRatio := float64(s.FullBytes) / float64(max(s.FullGzipBytes, 1))
		compRatio := float64(s.CompactBytes) / float64(max(s.CompactGzipBytes, 1))
		status := "OK"
		if s.FullBytes > GRPCDefaultMaxMsgBytes {
			status = "EXCEEDS 4 MiB"
		}
		_, _ = fmt.Fprintf(&b, "| %d | %s | %s | %.2fx | %s | %s | %.2fx | %s |\n",
			s.Peers, formatInt(s.FullBytes), formatInt(s.FullGzipBytes), fullRatio,
			formatInt(s.CompactBytes), formatInt(s.CompactGzipBytes), compRatio, status)
	}
	estFull10k := sizes.EstimateFullKeyTableBytes(10000)
	estFull10kGz := sizes.EstimateFullKeyTableGzipBytes(10000)
	estComp10k := sizes.EstimateCompactKeyTableBytes(10000)
	estComp10kGz := sizes.EstimateCompactKeyTableGzipBytes(10000)
	_, _ = fmt.Fprintf(&b, "| 10,000 (est.) | %s | %s | %.2fx | %s | %s | %.2fx | EXCEEDS 4 MiB (%.1fx) |\n\n",
		formatInt(estFull10k), formatInt(estFull10kGz), sizes.FullGzipRatio,
		formatInt(estComp10k), formatInt(estComp10kGz), sizes.CompactGzipRatio,
		float64(estFull10k)/float64(GRPCDefaultMaxMsgBytes))

	_, _ = fmt.Fprintf(&b, "## 3. Live Cryptographic Micro-Benchmarks (%s/%s, %d vCPU, %d iters)\n\n",
		timings.GoOS, timings.GoArch, timings.NumCPU, timings.Iterations)
	_, _ = fmt.Fprintf(&b, "| Operation | Mean Latency | Max Single-Core Throughput |\n")
	_, _ = fmt.Fprintf(&b, "| :--- | ---: | ---: |\n")
	writeTimingRow(&b, "`SignerV1.SignKeyTable` (Full, N=10)", timings.SignKeyTable10)
	writeTimingRow(&b, "`SignerV1.SignKeyTable` (Full, N=100)", timings.SignKeyTable100)
	writeTimingRow(&b, "`SignerV1.SignKeyTable` (Full, N=1,000)", timings.SignKeyTable1000)
	writeTimingRow(&b, "`SignerV1.SignKeyTable` (Compact, N=1,000)", timings.SignKeyTable1000Compact)
	writeTimingRow(&b, "`Verifier.VerifySignedKeyTable` (Full, N=10)", timings.VerifyKeyTable10)
	writeTimingRow(&b, "`Verifier.VerifySignedKeyTable` (Full, N=100)", timings.VerifyKeyTable100)
	writeTimingRow(&b, "`Verifier.VerifySignedKeyTable` (Full, N=1,000)", timings.VerifyKeyTable1000)
	writeTimingRow(&b, "`Verifier.VerifySignedKeyTable` (Compact, N=1,000)", timings.VerifyKeyTable1000Comp)
	writeTimingRow(&b, "`pqpsk.Initiate` (ML-KEM-1024 Encaps)", timings.PQInitiate)
	writeTimingRow(&b, "`pqpsk.Respond` (Decaps + Encaps + HKDF-SHA-384)", timings.PQRespond)
	writeTimingRow(&b, "`pqpsk.Finalize` (Decaps + HKDF-SHA-384)", timings.PQFinalize)
	writeTimingRow(&b, "Full Pairwise ML-KEM-1024 Exchange (both peers CPU)", timings.PQFullExchange)
	_, _ = fmt.Fprintf(&b, "\n")

	_, _ = fmt.Fprintf(&b, "## 4. Coordination Control Plane (`coord`) Comparison\n\n")
	writeCoordTable(&b, "Eager Baseline (Current)", baseline)
	writeCoordTable(&b, "Scaled Optimized", optimized)

	_, _ = fmt.Fprintf(&b, "## 5. Per-Endpoint (Raspberry Pi 3 / Pi Zero 2 W) Comparison\n\n")
	writeEndpointTable(&b, "Eager Baseline (Current)", baseline)
	writeEndpointTable(&b, "Scaled Optimized", optimized)

	_, _ = fmt.Fprintf(&b, "## 6. Blind Encrypted Relay (`relay`) & Mesh Offload Comparison\n\n")
	writeRelayTable(&b, "Eager Baseline (Current)", baseline)
	writeRelayTable(&b, "Scaled Optimized", optimized)

	return b.String()
}

func writeTimingRow(b *strings.Builder, label string, d time.Duration) {
	opsPerSec := 0.0
	if d > 0 {
		opsPerSec = float64(time.Second) / float64(d)
	}
	_, _ = fmt.Fprintf(b, "| %s | %s | %.1f ops/s |\n", label, formatDuration(d), opsPerSec)
}

func writeCoordTable(b *strings.Builder, title string, reports []ScenarioReport) {
	_, _ = fmt.Fprintf(b, "### %s\n\n", title)
	_, _ = fmt.Fprintf(b, "| $N$ | Snapshot | Broadcast | >4 MiB? | Signs/s | Egress (Mbps) | Ingress (Mbps) | Total PPS | 10%% Storm (GB / Mbps over 60s) | Monthly Egress (TB) |\n")
	_, _ = fmt.Fprintf(b, "| ---: | ---: | ---: | :---: | ---: | ---: | ---: | ---: | ---: | ---: |\n")
	for _, r := range reports {
		c := r.Coord
		limitFlag := "No"
		if c.ExceedsGRPCDefaultLimit {
			limitFlag = "**YES**"
		}
		_, _ = fmt.Fprintf(b, "| %s | %s | %s | %s | %.4f | %.4f | %.4f | %.1f | %.3f GB / %.2f Mbps | %.4f |\n",
			formatInt(r.Params.Participants),
			formatBytes(c.SnapshotBytes),
			formatBytes(c.BroadcastEventBytes),
			limitFlag,
			c.SigningRatePerSec,
			c.TotalEgressMbps,
			c.TotalIngressMbps,
			c.TotalPPS,
			c.StormTransferGB,
			c.StormEgressMbps,
			c.MonthlyEgressTB)
	}
	_, _ = fmt.Fprintf(b, "\n")
}

func writeEndpointTable(b *strings.Builder, title string, reports []ScenarioReport) {
	_, _ = fmt.Fprintf(b, "### %s\n\n", title)
	_, _ = fmt.Fprintf(b, "| $N$ | Ctrl In (KB/s) | PQ Bidir (KB/s) | PQ hs/s | WG Idle (KB/s) | Active Data (KB/s) | Total PPS | `wg syncconf`/s | Est. RAM (MiB) | Pi Verdict |\n")
	_, _ = fmt.Fprintf(b, "| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | :--- |\n")
	for _, r := range reports {
		e := r.Endpoint
		_, _ = fmt.Fprintf(b, "| %s | %.2f | %.2f | %.3f | %.2f | %.2f | %.1f | %.3f | %.1f | **%s** (%s) |\n",
			formatInt(r.Params.Participants),
			e.ControlIngressKBps,
			e.PQBandwidthKBps,
			e.PQHandshakesPerSec,
			e.WGIdleKBps,
			e.ActiveDataKBps,
			e.TotalPPS,
			e.WGSyncConfPerSec,
			e.EstimatedRAMMB,
			e.Verdict,
			e.BottleneckReason)
	}
	_, _ = fmt.Fprintf(b, "\n")
}

func writeRelayTable(b *strings.Builder, title string, reports []ScenarioReport) {
	_, _ = fmt.Fprintf(b, "### %s\n\n", title)
	_, _ = fmt.Fprintf(b, "| $N$ | Conservative Egress ($1-(1-f)^2$, Mbps / pps) | Sym-to-Sym Egress ($f^2$, Mbps / pps) | Mesh Direct P2P Data (Mbps) | Central Control+Relay (Mbps) | P2P Data Offload |\n")
	_, _ = fmt.Fprintf(b, "| ---: | ---: | ---: | ---: | ---: | ---: |\n")
	for _, r := range reports {
		cons := r.Relay.Conservative
		s2s := r.Relay.SymToSym
		_, _ = fmt.Fprintf(b, "| %s | %.3f Mbps / %.0f pps | %.3f Mbps / %.0f pps | %.2f | %.3f | %.1f%% |\n",
			formatInt(r.Params.Participants),
			cons.EgressMbps,
			cons.EgressPPS,
			s2s.EgressMbps,
			s2s.EgressPPS,
			r.Mesh.DirectP2PDataMbps,
			r.Mesh.CentralControlAndRelayMbps,
			r.Mesh.DataPlaneOffloadFraction*100.0)
	}
	_, _ = fmt.Fprintf(b, "\n")
}

func formatInt(v int) string {
	neg := v < 0
	if neg {
		v = -v
	}
	s := fmt.Sprintf("%d", v)
	n := len(s)
	if n <= 3 {
		if neg {
			return "-" + s
		}
		return s
	}
	var out strings.Builder
	if neg {
		out.WriteByte('-')
	}
	rem := n % 3
	if rem > 0 {
		out.WriteString(s[:rem])
		if n > rem {
			out.WriteByte(',')
		}
	}
	for i := rem; i < n; i += 3 {
		if i > rem {
			out.WriteByte(',')
		}
		out.WriteString(s[i : i+3])
	}
	return out.String()
}

func formatBytes(n int) string {
	switch {
	case n >= 1024*1024:
		return fmt.Sprintf("%.2f MiB", float64(n)/(1024.0*1024.0))
	case n >= 1024:
		return fmt.Sprintf("%.1f KiB", float64(n)/1024.0)
	default:
		return fmt.Sprintf("%d B", n)
	}
}

func formatDuration(d time.Duration) string {
	switch {
	case d >= time.Second:
		return fmt.Sprintf("%.3f s", d.Seconds())
	case d >= time.Millisecond:
		return fmt.Sprintf("%.3f ms", float64(d)/float64(time.Millisecond))
	case d >= time.Microsecond:
		return fmt.Sprintf("%.1f µs", float64(d)/float64(time.Microsecond))
	default:
		return fmt.Sprintf("%d ns", d.Nanoseconds())
	}
}
