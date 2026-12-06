# Retrocomp Network (RCN) — Quantitative Capacity, Bandwidth & Packet-Behavior Model

**Status:** Measured Engineering Baseline & Scaling Analysis  
**Organization:** Retrocomp Networks Foundation, Inc.  
**Executable Simulator:** [`tools/loadmodel/`](../tools/loadmodel/) (`bazel run //tools/loadmodel/cmd/loadmodel`)  
**Companion Documents:**
- [System Design Document (v2)](DESIGN.md)
- [NOC Operations Manual](OPERATIONS_MANUAL.md)
- [Formal Mathematical Model & Verification](../formal/MODEL.md)

---

## 1. Executive Summary & Safe Operating Envelopes

Retrocomp Network (RCN) separates a centralized, hybrid post-quantum-signed **Control & Services Plane** (`coord`: gRPC `Coordination`/`IPAllocation`, RFC 5389 STUN, internal root DNS, and `/metrics` reaper) from a distributed **Peer-to-Peer WireGuard Data Plane** (`endpoint`: direct P2P WireGuard tunnels + `pqdaemon` ML-KEM-1024 pairwise PSK rotation) with an optional stateless **Blind Encrypted UDP Relay** (`relay`) fallback for endpoints behind symmetric NAT or CGNAT.

To replace back-of-the-envelope estimates with ground-truth telemetry, the executable simulator in [`tools/loadmodel/`](../tools/loadmodel/) constructs valid protobuf `KeyTable` snapshots, signs and verifies them with the real production `CRYPTO_SUITE_VERSION_V1` signer (`pkg/keytable`), encodes real wire frames through `endpoint/pqdaemon`, `relay`, `coord/stun`, and `pkg/dns`, and benchmarks live host latencies on `pkg/keytable` and `pkg/pqpsk`.

### Safe Operating Envelopes ($N = 10, 100, 1{,}000, 10{,}000$)

Target baseline infrastructure per Terraform ([`infrastructure/terraform/variables.tf`](../infrastructure/terraform/variables.tf)):
- **Control Server (`coord-sjc`) & Blind Relay (`relay-sjc`):** Vultr `vc2-1c-1gb` ($6/mo — 1 vCPU, 1 GiB RAM, 1 Gbps NIC, 1 TB/mo included egress).
- **Subscriber Appliance (`endpoint`):** Raspberry Pi 3 Model B (1 GiB RAM, 100 Mbps USB-bus Fast Ethernet) or Raspberry Pi Zero 2 W (512 MiB RAM, Wi-Fi), running Alpine `rcn-os`.

| Network Scale ($N$) | **Eager Baseline (Current Code)** | **Scaled Optimized Architecture** | Primary Constraint / Infrastructure Requirement |
| ---: | :--- | :--- | :--- |
| **$N = 10$** | **SAFE** (`coord` 0.0016 Mbps, Pi **OK** at 0.08 `wg syncconf`/s, Relay 2.81 Mbps cons. / 0.31 Mbps s2s) | **SAFE** (`coord` 0.0009 Mbps, Pi **OK**, Relay 2.81 Mbps cons. / 0.31 Mbps s2s) | Runs trivially on a single $6/mo `vc2-1c-1gb` `coord` + single `vc2-1c-1gb` `relay` + Pi Zero 2 W. |
| **$N = 100$** | **SAFE / EARLY WARNING** (`coord` 1.01 Mbps / 0.33 TB/mo; Pi **DEGRADED** at 0.83 `wg syncconf`/s; Relay 28.7 Mbps cons. / 3.19 Mbps s2s) | **SAFE** (`coord` 0.028 Mbps / 0.009 TB/mo; Pi **OK** at 0.07 `wg syncconf`/s; Relay 28.1 Mbps cons. / 3.13 Mbps s2s) | Current code works out of the box on a single $6/mo `coord` up to ~$N \approx 145$ (1 TB/mo egress cap). Relay bandwidth depends heavily on hole-punching success ($p = f^2$ vs. $1-(1-f)^2$). |
| **$N = 1{,}000$** | **BROKEN / OVERLOADED** (`coord` **984.7 Mbps** / 319 TB/mo saturates 1 Gbps NIC; Pi **OVERLOADED** at 8.39 `wg syncconf`/s; Relay 342.9 Mbps cons.) | **SAFE ON `coord` & PI** (`coord` **2.16 Mbps** / 0.70 TB/mo — **455× reduction**; Pi **OK** at 0.14 `wg syncconf`/s, 25.8 MiB RAM; Relay 281.3 Mbps cons. / 31.3 Mbps s2s) | Scaled Optimized runs `coord` for 1,000 nodes on a **single $6/mo `vc2-1c-1gb`** under 1 TB/mo! Blind relay requires 2–4 regional nodes (or hole-punching to approach $f^2$ = 31.3 Mbps). |
| **$N = 10{,}000$** | **IMPOSSIBLE** (`SignedKeyTable` = **16.24 MiB** — **4.1× over gRPC 4 MiB hard limit**; `coord` 982.6 Gbps; Pi 84.0 `wg syncconf`/s; Relay 9.03 Gbps) | **FEASIBLE W/ SHARDED FANOUT & RELAYS** (Snapshot **1.26 MiB** raw / **868 KiB** gzip — under 4 MiB limit; `coord` 210.0 Mbps; Pi **DEGRADED** at 0.76 `wg syncconf`/s, 41.2 MiB RAM; Relay 2.81 Gbps cons. / 312.6 Mbps s2s) | Requires 2–4 HA read-replica `coord` watch-fanout servers, in-process netlink (`wgctrl`) or 5s sync debounce on Pi endpoints, and regionally sharded blind relays (10–20 Gbps aggregate or hole-punching). |

### Headline Architectural Findings

1. **Gzip Alone Cannot Solve `KeyTable` Bloat:** Real measurements show a full `SignedKeyTable` with embedded 1,568-byte ML-KEM-1024 public keys achieves a **1.00× gzip compression ratio** (`1,705,918 B` raw → `1,706,073 B` gzipped at $N = 1{,}000$) because ML-KEM-1024 lattice public keys are maximum-entropy pseudorandom polynomials. Moving ML-KEM keys to lazy on-demand fetch (keeping the 32-byte SHA-256 commitment in `PeerRecord`) shrinks the broadcast table by **12.7× raw** (`134,795 B`) and unlocks **1.48× gzip compression** (`90,859 B` at $N = 1{,}000$; `889,275 B` at $N = 10{,}000$).
2. **ML-KEM-1024 Re-Parsing Dominates Control-Plane CPU:** `keytable.ValidateKeyTable` re-parses every embedded `mlkem.NewEncapsulationKey1024` key and re-hashes its SHA-256 commitment on every sign and verify. Removing embedded ML-KEM keys from the broadcast table speeds up `SignerV1.SignKeyTable` at $N = 1{,}000$ by **26.1×** (`38.305 ms` → `1.470 ms`) and `Verifier.VerifySignedKeyTable` by **23.9×** (`37.494 ms` → `1.569 ms`).
3. **Eager `wg syncconf` Hits Raspberry Pi Hardware Before Bandwidth Does:** Because `endpoint/pqdaemon` currently rotates PSKs every 2 minutes across all $N-1$ peers and `endpoint/syncer.SetPeerPSK` immediately invokes `wg syncconf`, Raspberry Pi endpoints cross the `2.0 exec/s` overload cliff at **$N = 240$** — long before hitting the 4 MiB gRPC frame limit at **$N = 2{,}462$**.
4. **P2P Mesh Offloads 64%–96% of Data-Plane Traffic:** Even at $N = 10{,}000$ with 8 active retro peers per node (`40,000` concurrent pairs moving `6.32 Gbps` of aggregate retro traffic), **64.0% (`4.04 Gbps`)** bypasses central infrastructure under conservative relay fallback ($p = 1-(1-f)^2 = 36\%$), rising to **96.0% (`6.07 Gbps`)** when endpoint-independent NATs successfully hole-punch with symmetric NAT peers ($p = f^2 = 4\%$).

---

## 2. Exact Measured Wire Framing & Crypto Micro-Benchmarks

All byte counts below were measured directly by `tools/loadmodel` invoking RCN's real production serializers (`pkg/keytable`, `librcn-api`, `endpoint/pqdaemon`, `relay`, `coord/stun`, `pkg/dns`) and `compress/gzip`.

### 2.1 Measured Protocol Frame Sizes

| Protocol / Frame | Payload (B) | Transport Overhead (B) | Total Wire (B) | Notes |
| :--- | ---: | ---: | ---: | :--- |
| `SignedKeyTable` V1 Envelope (`N=0`) | 3,473 | — | 3,473 | ECDSA-P384 (102 B ASN.1) + ML-DSA-65 (3,309 B) + proto envelope |
| `PeerRecord` (Full, w/ ML-KEM-1024) | 1,702.6 | — | 1,702.6 | Marginal per peer (1 mgmt IP, 2 client IPs, 1 underlay, username, 1,568 B ML-KEM key) |
| `PeerRecord` (Compact, commitment only) | 131.6 | — | 131.6 | Marginal per peer (32 B SHA-256 commitment; lazy on-demand ML-KEM fetch) |
| Single-Peer Signed Delta (Full) | 5,176 | — | 5,176 | 1 full `PeerRecord` + V1 hybrid signatures |
| Single-Peer Signed Delta (Compact) | 3,604 | — | 3,604 | 1 compact `PeerRecord` + V1 hybrid signatures |
| `pqdaemon` RCNP Datagram (`Init` / `Resp`) | 1,624 | 28 | 1,652 | `pqdaemon.MessageSize` + IPv4/UDP; **3,304 B** round-trip (2 messages) |
| `relay` RCNR Register / Keepalive | 40 | 28 | 68 | `relay.RegisterFrameSize` + IPv4/UDP |
| `relay` RCNR Forward Encapsulation | 74 | 28 | 102 | `relay.ForwardHeaderSize` + IPv4/UDP added to every relayed packet |
| `stun` RFC 5389 Binding Request | 20 | 28 | 48 | `stun.HeaderSize` + IPv4/UDP (UDP 3478) |
| `stun` RFC 5389 Binding Response (IPv4) | 32 | 28 | 60 | `XOR-MAPPED-ADDRESS` IPv4 attribute + IPv4/UDP |
| `dns` Internal Query (`A`, 38-char FQDN) | 55 | 28 | 83 | `vax780.alice.user.i.retrocomp.network.` IN A |
| `dns` Internal Response (1 `A` RR) | 108 | 28 | 136 | Authoritative answer without name-compression pointers (`pkg/dns/wire.go`) |
| WireGuard Handshake Initiation | 148 | 28 | 176 | Noise_IKpsk2 Initiation (every 120s while active) |
| WireGuard Handshake Response | 92 | 28 | 120 | Noise_IKpsk2 Response (296 B round-trip) |
| WireGuard Keepalive / Data Encap | 32 | 28 | 60 | 16 B WG transport header + 16 B Poly1305 AEAD tag + IPv4/UDP |
| Reaper `/metrics` HTTP Response (2 IPs) | 2,237 | — | 2,237 | OpenMetrics exposition matching `endpoint/controllers/metrics.go` + HTTP/1.1 headers |

### 2.2 Measured `SignedKeyTable` Scaling & Gzip Compression

| Peers ($N$) | Full Proto (B) | Full Gzip (B) | Full Ratio | Compact Proto (B) | Compact Gzip (B) | Compact Ratio | Full vs. 4 MiB gRPC Limit |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | :--- |
| 1 | 5,176 | 5,201 | 1.00× | 3,604 | 3,629 | 0.99× | OK |
| 10 | 20,478 | 20,503 | 1.00× | 4,757 | 4,465 | 1.07× | OK |
| 100 | 173,570 | 173,605 | 1.00× | 16,371 | 12,216 | 1.34× | OK |
| 1,000 | 1,705,918 | 1,706,073 | 1.00× | 134,795 | 90,859 | 1.48× | OK |
| 10,000 (est.) | 17,029,562 | 17,029,562 | 1.00× | 1,319,295 | 889,275 | 1.48× | **EXCEEDS 4 MiB (4.1×)** |

> **Key Takeaway:** Because ML-KEM-1024 public keys represent 92.1% (`1,568 / 1,702.6 B`) of each full `PeerRecord` and have full cryptographic entropy, enabling gRPC gzip compression without decoupling ML-KEM keys yields **0% savings**. Once ML-KEM keys are moved to on-demand fetch, compact snapshots stay at **1.26 MiB uncompressed (868 KiB gzipped)** even at $N = 10{,}000$.

### 2.3 Live Cryptographic Micro-Benchmarks

Measured on the build host (`linux/amd64`, 32 vCPU, 20 timed iterations per primitive after warmup via `bazel run //tools/loadmodel/cmd/loadmodel`):

| Operation | Mean Latency | Max Single-Core Throughput | Notes |
| :--- | ---: | ---: | :--- |
| `SignerV1.SignKeyTable` (Full, $N=10$) | 766.4 µs | 1,304.9 ops/s | ECDSA-P384 + ML-DSA-65 + full `ValidateKeyTable` |
| `SignerV1.SignKeyTable` (Full, $N=100$) | 4.426 ms | 226.0 ops/s | Dominated by ML-KEM key parsing in `ValidateKeyTable` |
| `SignerV1.SignKeyTable` (Full, $N=1{,}000$) | 38.305 ms | 26.1 ops/s | 1,000 × `mlkem.NewEncapsulationKey1024` + SHA-256 checks |
| `SignerV1.SignKeyTable` (Compact, $N=1{,}000$) | 1.470 ms | 680.1 ops/s | **26.1× faster** without embedded ML-KEM re-parsing |
| `Verifier.VerifySignedKeyTable` (Full, $N=10$) | 873.2 µs | 1,145.2 ops/s | Hybrid verify + unmarshal + full `ValidateKeyTable` |
| `Verifier.VerifySignedKeyTable` (Full, $N=100$) | 4.315 ms | 231.8 ops/s | ~4–6× slower on ARMv8 Cortex-A53 (~20–25 ms on Pi 3) |
| `Verifier.VerifySignedKeyTable` (Full, $N=1{,}000$) | 37.494 ms | 26.7 ops/s | ~150–225 ms per update on Pi 3 Cortex-A53 |
| `Verifier.VerifySignedKeyTable` (Compact, $N=1{,}000$) | 1.569 ms | 637.4 ops/s | **23.9× faster** (~6–10 ms on Pi 3 Cortex-A53) |
| `pqpsk.Initiate` (ML-KEM-1024 Encaps) | 39.1 µs | 25,606.9 ops/s | Initiator encapsulation |
| `pqpsk.Respond` (Decaps + Encaps + HKDF-SHA-384) | 98.6 µs | 10,139.0 ops/s | Responder full handshake step |
| `pqpsk.Finalize` (Decaps + HKDF-SHA-384) | 59.6 µs | 16,781.6 ops/s | Initiator finalization step |
| Full Pairwise ML-KEM-1024 Exchange (both peers) | 197.3 µs | 5,069.2 ops/s | ~1 ms total CPU on Pi 3 Cortex-A53 — negligible vs. `wg syncconf` |

---

## 3. Closed-Form Mathematical Model & Hardware Budgets

### 3.1 Unit Conventions & Baseline Workload Parameters

- **Networking rates:** Decimal SI units (`1 KB/s = 1,000 B/s`, `1 Mbps = 1,000,000 bits/s = 125,000 B/s`, `1 TB = 10^{12} B`).
- **Memory & gRPC message limits:** Binary IEC units (`1 KiB = 1,024 B`, `1 MiB = 1,048,576 B`).
- **TCP/TLS/HTTP2 framing:** Each gRPC or HTTP payload $S$ splits into $P(S) = \lceil S / 1400 \rceil$ segments with $54\text{ B}$ IPv4/TCP/TLS/HTTP2 overhead per segment: $W_{\text{TCP}}(S) = S + 54 \cdot \lceil S / 1400 \rceil$, plus delayed TCP ACKs ($\lceil P(S)/2 \rceil \times 52\text{ B}$).

Default parameters (`loadmodel.DefaultWorkloadParams`):
- Node churn rate $\lambda = 0.25\text{ events/node/hr}$ (STUN reflexive IP/port changes, IP allocation/release, joins/revocations)
- Lease refresh interval $T_{\text{lease}} = 12\text{ h}$ (`24h / 2`)
- Client overlay IPs per node: $2.0$
- `pqdaemon` PSK rotation interval $T_{\text{pq}} = 2\text{ min}$ (`120 s`)
- WireGuard `PersistentKeepalive` interval $T_{\text{ka}} = 25\text{ s}$; Noise rekey $T_{\text{rekey}} = 120\text{ s}$
- STUN discovery interval $T_{\text{stun}} = 5\text{ min}$ (`300 s`); Relay keepalive $T_{\text{rka}} = 30\text{ s}$
- Reaper `/metrics` scrape interval $T_{\text{reaper}} = 1\text{ h}$ (`3,600 s`)
- Internal DNS query rate: $2.0\text{ queries/node/min}$
- Symmetric NAT / CGNAT fraction $f_{\text{sym}} = 0.20$ (20%, with sensitivity sweep at 10% and 30%)
- Active concurrent retrocomputing peer degree $k = \min(N - 1, 8)$
- Typical retrocomputing traffic per active pair: $16\text{ KB/s}$ bidirectional payload (Telnet/BBS/IRC/Gopher/VAX DECnet-over-IP/HTTP-1.0/FTP mix, $256\text{ B}$ average payload; plus a $250\text{ KB/s}$, $1{,}024\text{ B}$ burst file-transfer scenario)
- Reconnect storm burst: $10\%$ of fleet ($N_{\text{storm}} = \lceil 0.10 N \rceil$) re-fetching full snapshot over $T_{\text{storm}} = 60\text{ s}$
- Debounce / coalescing window in Scaled Optimized: $\Delta t_{\text{batch}} = 1\text{ s}$

### 3.2 Closed-Form Scaling Equations

Let $N$ be the enrolled peer count, $k = \min(N - 1, 8)$ the active retro peer degree, and $E_{\text{active}} = \frac{N k}{2}$ the mesh-wide active peer pairs.

1. **Control-Plane Mutation & Signing Rate:**
   $$\Lambda_{\text{raw}} = \frac{N \cdot \lambda}{3600} + \frac{1}{T_{\text{lease}}} = \Theta(N \lambda)$$
   In **Eager Baseline**, every mutation signs and broadcasts the full snapshot $S_{\text{full}}(N) = S_{\text{v1}} + N \cdot S_{\text{full\_peer}}$ to all $N$ watchers:
   $$B_{\text{coord}}^{\text{eager}} = \Lambda_{\text{raw}} \cdot N \cdot W_{\text{TCP}}(S_{\text{full}}(N)) = \mathcal{O}(N^2 \Lambda_{\text{raw}}) = \mathcal{O}(N^3 \lambda)$$
   In **Scaled Optimized**, mutations coalesce over $\Delta t_{\text{batch}}$ into $\Lambda_{\text{sign}} = \min(\Lambda_{\text{raw}}, 1/\Delta t_{\text{batch}})$ signed compact deltas carrying $b = \max(1, \Lambda_{\text{raw}} \Delta t_{\text{batch}})$ changed commitment-only `PeerRecord`s ($S_{\text{delta}} = S_{\text{v1}} + b \cdot S_{\text{compact\_peer}}$):
   $$B_{\text{coord}}^{\text{opt}} = \Lambda_{\text{sign}} \cdot N \cdot W_{\text{TCP}}(S_{\text{delta}}) + B_{\text{aux}}(N) = \mathcal{O}(N \Lambda_{\text{raw}}) = \mathcal{O}(N^2 \lambda)$$
   with a per-event constant reduced from $1.70\text{ MiB}$ ($N=1{,}000$) to $3.60\text{ KiB}$ (**473× smaller per broadcast**).

2. **Per-Endpoint (Raspberry Pi) Idle Maintenance:**
   - **Eager Baseline** maintains `pqdaemon` rotation and WireGuard `PersistentKeepalive` with all $N - 1$ peers and runs `wg syncconf` on every KeyTable update and every PSK callback:
     $$B_{\text{ep,idle}}^{\text{eager}} = \frac{N - 1}{T_{\text{pq}}} \cdot 3304 + (N - 1)\left(\frac{120}{T_{\text{ka}}} + \frac{296}{120}\right) = \mathcal{O}(N)$$
     $$R_{\text{syncconf}}^{\text{eager}} = \Lambda_{\text{raw}} + \frac{N - 1}{T_{\text{pq}}} = \mathcal{O}(N)$$
   - **Scaled Optimized** restricts PQ rotation and keepalives to active pairs ($k$ peers, plus 1 coordination tunnel) and debounces `wg syncconf` over $\Delta t_{\text{batch}}$:
     $$B_{\text{ep,idle}}^{\text{opt}} = \frac{k}{T_{\text{pq}}} \cdot 3304 + (k + 1)\left(\frac{120}{T_{\text{ka}}} + \frac{296}{120}\right) = \mathcal{O}(k) = \mathcal{O}(1)$$
     $$R_{\text{syncconf}}^{\text{opt}} = \min\!\left(\Lambda_{\text{raw}} + \frac{k}{T_{\text{pq}}},\ \frac{1}{\Delta t_{\text{batch}}}\right) \le \frac{1}{\Delta t_{\text{batch}}}$$

3. **Blind Encrypted Relay (`relay`):**
   Given symmetric-NAT fraction $f_{\text{sym}}$, the fraction of pairs requiring blind relay fallback is bounded by:
   - **Conservative ("either peer symmetric", no hole-punching):** $p_{\text{either}} = 1 - (1 - f_{\text{sym}})^2 = 2 f_{\text{sym}} - f_{\text{sym}}^2$ ($36\%$ at $f_{\text{sym}} = 0.20$).
   - **Symmetric-to-Symmetric ("both peers symmetric", cone-to-symmetric hole-punching succeeds):** $p_{\text{both}} = f_{\text{sym}}^2$ ($4\%$ at $f_{\text{sym}} = 0.20$).

   Every relayed packet incurs $102\text{ B}$ (`74 B` RCNR forward header + `28 B` IPv4/UDP) on both ingress and egress. Letting $E_{\text{idle}}$ be the maintained idle mesh pairs ($N(N-1)/2$ eager vs. $N k / 2$ optimized):
   $$B_{\text{relay,egress}}(p) = p \cdot \left[E_{\text{active}} \cdot r_{\text{pkt}} \cdot (L_{\text{payload}} + 134) + E_{\text{idle}} \cdot \left(\frac{2 \cdot 1726}{T_{\text{pq}}} + \frac{2 \cdot 134}{T_{\text{ka}}} + \frac{444}{120}\right)\right]$$
   Under **Scaled Optimized**, idle relay chatter is $\mathcal{O}(N k p)$ (< 0.1% of active data) instead of $\mathcal{O}(N^2 p)$, so total relay load scales linearly as $\mathcal{O}(N k p_{\text{relayed}})$.

4. **Reconnect Storm Burst ($10\%$ Simultaneous Reconnect):**
   $$V_{\text{storm}} = \lceil 0.10 N \rceil \cdot W_{\text{TCP}}(S_{\text{snap}}(N)), \qquad B_{\text{storm}} = \frac{8 \cdot V_{\text{storm}}}{T_{\text{storm}} \cdot 10^6}\text{ Mbps}$$

### 3.3 Hardware Resource Budgets

| Platform | CPU / NIC / RAM / Transfer Envelope | Modeled Operational Thresholds |
| :--- | :--- | :--- |
| **Vultr `vc2-1c-1gb`** (`coord` / `relay`, $6/mo) | 1 vCPU, 1 GiB RAM, 1 Gbps NIC, **1 TB/mo** included egress (~3.09 Mbps sustained) | Safe steady egress: $\le 3$ Mbps (single 1 TB quota), $\le 100$ Mbps (single vCPU TLS/gRPC fanout with overage or upgraded plan), $\le 150\text{ kpps}$ single-core UDP relay. |
| **Raspberry Pi 3 / Pi Zero 2 W** (`endpoint`) | Quad-core Cortex-A53, **512 MiB–1 GiB RAM**, 100 Mbps USB-bus Fast Ethernet / Wi-Fi | **OK:** `wg syncconf` $\le 0.5$/s, control ingress $\le 100$ KB/s, RAM $\le 192$ MiB. **OVERLOADED:** Snapshot $> 4$ MiB, `wg syncconf` $> 2.0$/s, NIC $> 64$ Mbps, PQ $> 25$ hs/s, or RAM $> 384$ MiB. |

---

## 4. Complete Side-by-Side Comparison Tables ($N = 10, 100, 1{,}000, 10{,}000$)

### 4.1 Coordination Control Plane (`coord`)

#### Eager Baseline (Current Implementation)

| $N$ | Snapshot | Broadcast | >4 MiB? | Signs/s | Egress (Mbps) | Ingress (Mbps) | Total PPS | 10% Storm (GB / Mbps over 60s) | Monthly Egress (TB) |
| ---: | ---: | ---: | :---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 10 | 20.0 KiB | 20.0 KiB | No | 0.0007 | 0.0016 | 0.0003 | 0.9 | 0.000 GB / 0.00 Mbps | 0.0005 |
| 100 | 169.5 KiB | 169.5 KiB | No | 0.0070 | 1.0087 | 0.0209 | 137.1 | 0.002 GB / 0.24 Mbps | 0.3268 |
| 1,000 | 1.63 MiB | 1.63 MiB | No | 0.0695 | **984.6687** | 17.6569 | 127,130.8 | 0.177 GB / 23.62 Mbps | **319.0327** |
| 10,000 | 16.24 MiB | 16.24 MiB | **YES** | 0.6945 | **982,611.9143** | 17,571.0959 | 126,713,302.8 | 17.686 GB / 2,358.19 Mbps | **318,366.2602** |

#### Scaled Optimized Architecture

| $N$ | Snapshot | Broadcast | >4 MiB? | Signs/s | Egress (Mbps) | Ingress (Mbps) | Total PPS | 10% Storm (GB / Mbps over 60s) | Monthly Egress (TB) |
| ---: | ---: | ---: | :---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 10 | 4.6 KiB | 3.5 KiB | No | 0.0007 | 0.0009 | 0.0003 | 0.8 | 0.000 GB / 0.00 Mbps | 0.0003 |
| 100 | 16.0 KiB | 3.5 KiB | No | 0.0070 | 0.0279 | 0.0037 | 11.6 | 0.000 GB / 0.02 Mbps | 0.0090 |
| 1,000 | 131.6 KiB | 3.5 KiB | No | 0.0695 | **2.1624** | 0.0894 | 428.6 | 0.014 GB / 1.87 Mbps | **0.7006** |
| 10,000 | 1.26 MiB | 3.5 KiB | No | 0.6945 | **209.9744** | 6.0944 | 35,535.9 | 1.370 GB / 182.70 Mbps | **68.0317** |

> **Auxiliary `coord` traffic (STUN + DNS + Reaper):** Across all modes, non-KeyTable `coord` services remain tiny even at $N = 10{,}000$: STUN = `66.7 pps` (`3.6 KB/s` in+out), internal DNS = `666.7 pps` (`73.0 KB/s` in+out), and hourly Reaper `/metrics` scrapes = `2.78 scrapes/s` (`6.9 KB/s` ingress). Control-plane bandwidth is overwhelmingly dominated by `WatchKeyTable` fanout.

### 4.2 Per-Endpoint (Raspberry Pi 3 / Pi Zero 2 W)

#### Eager Baseline (Current Implementation)

| $N$ | Ctrl In (KB/s) | PQ Bidir (KB/s) | PQ hs/s | WG Idle (KB/s) | Active Data (KB/s) | Total PPS | `wg syncconf`/s | Est. RAM (MiB) | Pi Feasibility Verdict |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | :--- |
| 10 | 0.02 | 0.25 | 0.075 | 0.07 | 158.00 | 501.1 | 0.076 | 24.1 | **OK** (within Pi 3 / Pi Zero 2 W budget) |
| 100 | 1.26 | 2.73 | 0.825 | 0.72 | 158.00 | 512.6 | 0.832 | 25.2 | **DEGRADED** (frequent `wg syncconf` 0.83 exec/s) |
| 1,000 | 123.08 | 27.51 | 8.325 | 7.26 | 158.00 | 740.4 | **8.394** | 35.5 | **OVERLOADED** (`wg syncconf` storm 8.39 exec/s) |
| 10,000 | 12,282.65 | 275.31 | 83.325 | 72.66 | 158.00 | 14,304.6 | **84.019** | 139.5 | **OVERLOADED** (`KeyTable` exceeds 4 MiB gRPC default frame limit) |

#### Scaled Optimized Architecture

| $N$ | Ctrl In (KB/s) | PQ Bidir (KB/s) | PQ hs/s | WG Idle (KB/s) | Active Data (KB/s) | Total PPS | `wg syncconf`/s | Est. RAM (MiB) | Pi Feasibility Verdict |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | :--- |
| 10 | 0.01 | 0.22 | 0.067 | 0.07 | 158.00 | 501.1 | 0.067 | 24.1 | **OK** (within Pi 3 / Pi Zero 2 W budget) |
| 100 | 0.03 | 0.22 | 0.067 | 0.07 | 158.00 | 501.1 | 0.074 | 24.2 | **OK** (within Pi 3 / Pi Zero 2 W budget) |
| 1,000 | 0.27 | 0.22 | 0.067 | 0.07 | 158.00 | 501.4 | 0.136 | 25.8 | **OK** (within Pi 3 / Pi Zero 2 W budget) |
| 10,000 | 2.62 | 0.22 | 0.067 | 0.07 | 158.00 | 504.6 | 0.761 | 41.2 | **DEGRADED** (frequent `wg syncconf` 0.76 exec/s; fixed by netlink `wgctrl` or 5s debounce) |

### 4.3 Blind Encrypted Relay (`relay`) & Mesh Offload ($f_{\text{sym}} = 20\%$)

#### Eager Baseline (Current Implementation)

| $N$ | Conservative Egress ($1-(1-f)^2 = 36\%$, Mbps / pps) | Sym-to-Sym Egress ($f^2 = 4\%$, Mbps / pps) | Mesh Direct P2P Data (Mbps) | Central Control+Relay (Mbps) | P2P Data Offload |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 10 | 2.814 Mbps / 902 pps | 0.313 Mbps / 100 pps | 4.04 | 2.815 | 64.0% |
| 100 | 28.696 Mbps / 9,202 pps | 3.188 Mbps / 1,022 pps | 40.45 | 29.704 | 64.0% |
| 1,000 | 342.927 Mbps / 110,380 pps | 38.103 Mbps / 12,264 pps | 404.48 | 1,327.595 | 64.0% |
| 10,000 | **9,026.258 Mbps** / 2,939,796 pps | 1,002.918 Mbps / 326,644 pps | 4,044.80 | 991,638.172 | 64.0% |

#### Scaled Optimized Architecture

| $N$ | Conservative Egress ($1-(1-f)^2 = 36\%$, Mbps / pps) | Sym-to-Sym Egress ($f^2 = 4\%$, Mbps / pps) | Mesh Direct P2P Data (Mbps) | Central Control+Relay (Mbps) | P2P Data Offload |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 10 | 2.813 Mbps / 902 pps | 0.313 Mbps / 100 pps | 4.04 | 2.814 | 64.0% |
| 100 | 28.130 Mbps / 9,016 pps | 3.126 Mbps / 1,002 pps | 40.45 | 28.158 | 64.0% |
| 1,000 | 281.298 Mbps / 90,163 pps | 31.255 Mbps / 10,018 pps | 404.48 | 283.460 | 64.0% |
| 10,000 | **2,812.975 Mbps** / 901,632 pps | **312.553 Mbps** / 100,181 pps | 4,044.80 | 3,022.950 | 64.0% |

> **Impact of Idle Relay Elimination:** At $N = 10{,}000$, Eager Baseline wastes **6.21 Gbps** (`9,026 - 2,813 Mbps`) and **2.04 Mpps** on the blind relay solely forwarding idle `pqdaemon` rotations and 25-second WireGuard keepalives between peers that are not communicating.

### 4.4 Blind Relay Sensitivity Sweep ($f_{\text{sym}} \in \{10\%, 20\%, 30\%\}$, Scaled Optimized)

| $N$ | $f_{\text{sym}}$ | Conservative Egress ($1-(1-f)^2$, Mbps / TB/mo) | Sym-to-Sym Egress ($f^2$, Mbps / TB/mo) | Direct P2P Data Offload (Cons. / S2S) |
| ---: | ---: | ---: | ---: | ---: |
| 10 | 10% | 1.485 Mbps / 0.481 TB | 0.078 Mbps / 0.025 TB | 81.0% / 99.0% |
| 10 | 20% | 2.813 Mbps / 0.911 TB | 0.313 Mbps / 0.101 TB | 64.0% / 96.0% |
| 10 | 30% | 3.985 Mbps / 1.291 TB | 0.703 Mbps / 0.228 TB | 49.0% / 91.0% |
| 100 | 10% | 14.846 Mbps / 4.810 TB | 0.781 Mbps / 0.253 TB | 81.0% / 99.0% |
| 100 | 20% | 28.130 Mbps / 9.114 TB | 3.126 Mbps / 1.013 TB | 64.0% / 96.0% |
| 100 | 30% | 39.850 Mbps / 12.912 TB | 7.032 Mbps / 2.279 TB | 49.0% / 91.0% |
| 1,000 | 10% | 148.463 Mbps / 48.102 TB | 7.814 Mbps / 2.532 TB | 81.0% / 99.0% |
| 1,000 | 20% | 281.298 Mbps / 91.140 TB | 31.255 Mbps / 10.127 TB | 64.0% / 96.0% |
| 1,000 | 30% | 398.505 Mbps / 129.116 TB | 70.324 Mbps / 22.785 TB | 49.0% / 91.0% |
| 10,000 | 10% | 1,484.626 Mbps / 481.019 TB | 78.138 Mbps / 25.317 TB | 81.0% / 99.0% |
| 10,000 | 20% | 2,812.975 Mbps / 911.404 TB | 312.553 Mbps / 101.267 TB | 64.0% / 96.0% |
| 10,000 | 30% | 3,985.048 Mbps / 1,291.156 TB | 703.244 Mbps / 227.851 TB | 49.0% / 91.0% |

> **9× Relay Cost Leverage from NAT Traversal:** At $f_{\text{sym}} = 20\%$, upgrading traversal so cone-to-symmetric pairs hole-punch directly (moving from $1-(1-f)^2 = 36\%$ down to $f^2 = 4\%$) cuts blind relay bandwidth and monthly cloud egress bills by exactly **9.0×** across every network scale!

### 4.5 Burst Retro File Transfer Scenario (250 KB/s per Active Pair, 1,024 B Payload, Scaled Optimized)

Models sustained vintage FTP/ISO/disk-image transfers (`250 KB/s` across all $k=8$ active peers simultaneously = `2.0 MB/s` payload / `16.9 Mbps` wire per Pi endpoint):

| $N$ | Per-Endpoint Active Data (KB/s) | Per-Endpoint Total PPS | Pi Feasibility Verdict | Relay Conservative Egress (Mbps) | Mesh Direct P2P (Mbps) |
| ---: | ---: | ---: | :--- | ---: | ---: |
| 10 | 2,117.2 | 1,954.2 | **OK** (within Pi 3 / Pi Zero 2 W budget) | 32.57 | 54.20 |
| 100 | 2,117.2 | 1,954.2 | **OK** (within Pi 3 / Pi Zero 2 W budget) | 325.74 | 542.00 |
| 1,000 | 2,117.2 | 1,954.6 | **OK** (within Pi 3 / Pi Zero 2 W budget) | 3,257.37 | 5,420.00 |
| 10,000 | 2,117.2 | 1,957.7 | **DEGRADED** (frequent `wg syncconf` 0.76 exec/s) | 32,573.73 | 54,200.00 |

---

## 5. Identified Scaling Cliffs & Phased Engineering Roadmap

Exact thresholds solved directly by `tools/loadmodel` under default workload parameters:

| Exact Threshold ($N$) | Trigger / Bottleneck | Impact |
| ---: | :--- | :--- |
| **$N \approx 145$** | Eager Baseline `coord` steady egress crosses **3.09 Mbps (1 TB/mo)** | Exceeds single $6/mo Vultr `vc2-1c-1gb` monthly transfer allowance. |
| **$N = 216$** | Eager Baseline `coord` steady egress crosses **10 Mbps** | Control-plane chatter becomes non-trivial on small VPS instances. |
| **$N = 240$** | Eager Baseline endpoint `wg syncconf` crosses **2.0 exec/s** | Raspberry Pi 3 / Pi Zero 2 W CPU & SD/tmpfs thrashing from unbatched `SetPeerPSK` + `wg syncconf`. |
| **$N = 467$** | Eager Baseline `coord` steady egress crosses **100 Mbps** | Single-vCPU TLS/HTTP2 watch fanout CPU saturation. |
| **$N = 1{,}006$** | Eager Baseline `coord` steady egress crosses **1 Gbps** | Saturates a 1 Gbps NIC entirely on control-plane broadcasts. |
| **$N = 2{,}462$** | Eager Baseline full `SignedKeyTable` exceeds **4 MiB (`4,194,304 B`)** | **Hard outage:** gRPC-Go rejects every `WatchKeyTable` / `GetKeyTable` frame with `RESOURCE_EXHAUSTED`. |
| **$N = 6{,}896$** | Scaled Optimized `coord` steady egress crosses **100 Mbps** | Triggers horizontal HA read-replica watch-fanout servers. |

### Phased Engineering Roadmap

1. **Phase 0 ($N \le 150$) — Ship Current v2 Code As-Is**
   - Single $6/mo Vultr `vc2-1c-1gb` for `coord-sjc` (`< 1 TB/mo`), single `vc2-1c-1gb` for `relay-sjc` (monitor relay egress if $f_{\text{sym}} \ge 20\%$ with heavy active traffic), and Raspberry Pi 3 / Pi Zero 2 W endpoints.
   - Zero protocol changes required.
2. **Phase 1 ($N \approx 150 \to 500$) — Endpoint Local Efficiency**
   - **Debounce `wg syncconf` (1–5 s batching)** in `endpoint/syncer` (or migrate `endpoint/wireguard` from subprocess `wg syncconf` to in-process Linux netlink `genetlink`/`wgctrl` per-peer delta updates).
   - **Active-pair-only `PersistentKeepalive` and lazy `pqdaemon` rotation:** enable 25s keepalives and 2-minute ML-KEM-1024 rotation only for the coordination tunnel and peers with recent WireGuard handshake/traffic activity (degree $k$), eliminating the $N=240$ Pi overload cliff and $\mathcal{O}(N^2)$ idle relay traffic.
3. **Phase 2 ($N \approx 500 \to 2{,}400$) — Control-Plane Delta Sync & Lazy ML-KEM Fetch**
   - **Remove 1,568-byte `mlkem_public_key` from broadcast `KeyTable`:** broadcast only the 32-byte `mlkem_pubkey_sha256` commitment and fetch/cache the 1,568-byte key lazily on first peer communication (authenticated locally against the signed commitment!). Cuts snapshot size **12.7×**, unlocks **1.48×** gzip compression, speeds up `SignKeyTable`/`VerifySignedKeyTable` by **24–26×**, and eliminates the $N = 2{,}462$ 4 MiB gRPC cliff.
   - **Signed `KeyTableDelta` streaming + 1s server coalescing:** cuts `coord` egress at $N = 1{,}000$ by **455×** (`984.7 Mbps` → `2.16 Mbps`), keeping 1,000 nodes inside a single $6/mo VPS!
   - **Improve NAT hole-punching (birthday/port-prediction + IPv6 dual-stack underlay preference):** shifts relay fallback from $1-(1-f)^2$ toward $f^2$, reducing relay egress by up to **9×**.
4. **Phase 3 ($N \approx 2{,}500 \to 10{,}000+$) — Horizontal Fanout & Regional Sharded Relays**
   - **Stateless HA read-replica `coord` watch-fanout nodes:** primary `coord` signs coalesced compact deltas (`< 1 sign/s`) and replicates signed envelopes to 2–4 regional fanout replicas (handling `210 Mbps` steady egress and `1.37 GB` 10% reconnect storms effortlessly).
   - **Regionally sharded blind relays (`relay-{sjc,ewr,fra,nrt}`):** leverage the existing `PeerRecord.relay_region` field to horizontally partition symmetric-NAT relay traffic (`2.81 Gbps` conservative / `312.6 Mbps` sym-to-sym at $N = 10{,}000$) across inexpensive regional nodes with high-egress bandwidth plans (or unmetered 10 Gbps peers).
   - **In-process WireGuard netlink (`wgctrl`):** eliminates the final `0.76 exec/s` `wg syncconf` degradation on Pi endpoints at $N = 10{,}000$.

> **Operational Execution Runbooks:** For concrete NOC alert thresholds (Yellow/Orange/Red), the 4-stage multi-region blind relay sharding & IPv6-first rollout playbook, and emergency relay drain procedures translating these models into day-to-day operations, see [NOC Operations Manual — Section 7 (Blind Relay Horizontal Scaling Plan)](OPERATIONS_MANUAL.md#7-blind-relay-horizontal-scaling-plan). For zero-downtime `coord` / Raft HA cluster upgrades and the 4-axis cryptographic/wire/schema versioning policy, see [Section 8 (Coordinator Rollouts, Upgrades & Multi-Axis Versioning Plan)](OPERATIONS_MANUAL.md#8-coordinator-rollouts-upgrades--multi-axis-versioning-plan).

---

## 6. Reproducibility & Verification

Reproduce every wire size, live crypto benchmark, scenario table, sensitivity sweep, and scaling cliff directly from the repository:

```bash
# Run the executable capacity simulator and print the full measured report:
bazel run //tools/loadmodel/cmd/loadmodel

# Run all unit tests and time-seeded generative invariant checks with the Go race detector:
bazel test --@rules_go//go/config:race --nocache_test_results --test_output=errors //tools/loadmodel/...

# Reproduce a specific generative sweep seed:
bazel test --test_env=RCN_GEN_SEED=12345 //tools/loadmodel/...

# Run the 1,000-node scale and anti-thundering-herd validation suite under -race:
bazel test --@rules_go//go/config:race --nocache_test_results --test_output=all \
  --test_arg=-test.v \
  --test_arg=-test.run='TestScale1000|TestThunderingHerd|TestDebouncedWG|TestPQDaemonStaggered' \
  //testing/mockmesh:mockmesh_test
```

---

## 7. Implemented Scaling & Anti-Thundering-Herd Status

The Phase 1 & Phase 2 control-plane and endpoint optimizations analyzed in Sections 1–5 are now implemented across `coord/store`, `coord/server`, `endpoint/syncer`, `endpoint/wireguard`, and `endpoint/pqdaemon`, and validated end-to-end under the Go race detector (`-race`) in [`testing/mockmesh/thundering_herd_test.go`](../testing/mockmesh/thundering_herd_test.go):

- **Compact broadcast & on-demand ML-KEM-1024 fetch (`SetCompactBroadcast`, `GetPeerMLKEMKey`):** Broadcast snapshots and deltas omit 1,568-byte ML-KEM-1024 public keys while preserving the signed 32-byte SHA-256 commitment and `MlkemKeyRegistered` flag; peers fetch keys lazily and verify them locally via `pqpsk.VerifyCommitment`.
- **Signed incremental `KeyTableDelta` streaming (`WatchKeyTableUpdates`, `UseDeltaSync`):** Consecutive mutations stream as signed compact deltas carrying `full_table_sha384` integrity checks, eliminating full-snapshot fanout on steady-state churn and post-restart catch-up.
- **Full-sync concurrency backpressure & full-jitter reconnect backoff (`WithMaxConcurrentFullSyncs`, `WithFullSyncWaitTimeout`, `FullJitterBackoff`):** Bounds simultaneous full-snapshot sends on `coord` and spreads reconnect storms across time.
- **Debounced `wg syncconf` PSK batching, lazy keepalives & staggered PQ rotation (`PSKApplyDebounce`, `LazyKeepalive`, `StaggeredRotation`):** Coalesces rapid PSK bursts while bypassing debounce immediately on KeyTable updates/revocations, emits `PersistentKeepalive = 25` only for active peers, and paces ML-KEM-1024 rotations across the rotation interval with jitter.

### Measured End-to-End Validation Results (`-race`, `//testing/mockmesh:mockmesh_test`)

| Validation Test | Scenario | Measured Result |
| :--- | :--- | :--- |
| `TestScale1000PeersCompactDeltaSyncAndOnDemandMLKEM` | $N = 1{,}000$ compact peers, 15 live mutations (7 IP allocs, 7 underlay updates, 1 revocation) + on-demand `GetPeerMLKEMKey` | Compact full snapshot: **`74,066 B` (`72.3 KiB`)** (< 180 KiB target, **~23×** smaller than 1.63 MiB full snapshot); signed deltas: **`3,536–3,645 B`** (`3,603 B` avg, **>460×** smaller than 1.63 MiB); `15/15` applied as deltas (`full_tables=1`), converged to `999` peers with revoked Node 500 returning `codes.NotFound`. |
| `TestThunderingHerdReconnectStorm` | 128 concurrent `Syncer` clients (`BackoffBase=15ms`, `BackoffMax=250ms`) vs. `coord` (`MaxConcurrentFullSyncs=16`, `WaitTimeout=500ms`) across simultaneous server crash/restart | **128/128** converged post-restart with zero errors and zero goroutine leaks (`3 -> 3`); full-jitter reconnect spread **`8.566 ms`** (`min=1.463ms`, `median=6.096ms`, `max=10.029ms`); peak concurrent full syncs **`3/16`** initially and **`0/16`** post-restart (`128/128` served via incremental deltas, `FullSyncBackpressureDrops=0`). |
| `TestDebouncedWGSyncConfUnder200PeerPSKStorm` | 200 peers (`PSKApplyDebounce=120ms`, `LazyKeepalive=true`), 3 active peers, 199 rapid `SetPeerPSK` calls + immediate revocation delta | `PersistentKeepalive = 25` emitted for **`3/199`** peers only; 199 rapid `SetPeerPSK` calls coalesced into **`1`** `ApplyPeers` call; revocation delta for peer #10 bypassed debounce and executed in **`6.221 ms`** (`< 40ms`). |
| `TestPQDaemonStaggeredRotationAntiHerd` | 100 ML-KEM peers (`RotateInterval=2m`, `StaggeredRotation=true`, `RotationJitterFraction=0.15`), stepped across 12 × 10s intervals | All 4 quartiles populated (`[34, 28, 21, 17]`, max **`34%`** `< 45%`); **`100/100`** initiator-eligible peers rotated smoothly across all 12 intervals (`[14, 10, 10, 10, 8, 10, 7, 6, 8, 7, 6, 7]`). |
