# Retrocomp Network (RCN) — Design Evaluation & Project Execution Plan

This document provides an engineering evaluation of the Retrocomp Network draft specification (`design.pdf`), audits the current repository state, and lays out a concrete **Phases 0–6 Execution Plan** to deliver a secure, maintainable alpha/beta launch.

---

## 1. Executive Summary & Architectural Shift

### The Core Decision: Commit Fully to a Distributed Public-Key Mesh

The repository and `design.pdf` have begun transitioning away from an older centralized architecture toward a pure distributed mesh:
- **Legacy Architecture (retired):** Centralized **Ingress Routers** terminating subscriber WireGuard tunnels + a ring of **4 BIRD BGP Core Routers** (`core-lax`, `core-atl`, `core-ord`, `core-nyc`) forwarding all subscriber traffic (previously `librcn-api/ingress.proto` — deleted — and legacy `infrastructure/terraform/instances.tf` — replaced by the HA `coord` + `relay` stack).
- **Target Architecture (locked-in direction):** A **Full Distributed Public-Key Network** consisting of:
  1. **One Central Coordination & Services Plane** (hybrid PQ-signed key-table distribution, subscriber enrollment/revocation, IP allocation/TTL management, STUN discovery, root internal DNS, and telemetry/metrics).
  2. **Direct Peer-to-Peer WireGuard Endpoint Mesh** (all subscriber data-plane traffic flows encrypted end-to-end directly between Raspberry Pi Endpoints running **Alpine Linux** via `raspi-alpine/builder`, with an optional **DERP-style blind encrypted relay** fallback only when symmetric NAT/CGNAT prevents UDP hole punching).

### Why This Shift Wins
- **Eliminates Core/Ingress Transit Cost & Complexity:** No 6-VM Vultr BGP ring (`instances.tf`), no BIRD route propagation, no per-allocation `Ingress.SetUpAllocation` RPCs (legacy `librcn-api/ingress.proto` deleted and superseded by `librcn-api/coord.proto`), and no centralized data-plane bandwidth bottleneck.
- **True End-to-End Encryption (Even Under Blind Relay):** The central server distributes public keys and signed, time-leased routing metadata (`KeyTable`) but never sees or terminates subscriber traffic—even when symmetric-NAT peers fall back to the untrusted blind relay (formally proved across **39 zero-axiom Rocq theorems** in `formal/`, notably `no_central_data_transit`, `no_central_data_termination`, `relayed_p2p_connectivity`, `mlkem_registration_preserves_commitment`, and `mlkem_keys_globally_unique` in `formal/Proofs.v`).
- **Data-Plane Resilience with Bounded Revocation:** Already-synced peers continue communicating directly during brief control-plane maintenance, while fail-closed `LEASE_TTL` expiry guarantees bounded-time revocation even under complete network partition (`bounded_revocation_under_partition` and `lease_refresh_restores_sync` in `formal/Proofs.v`).

### Target Architecture Diagram

```mermaid
flowchart TB
  subgraph ControlPlane["Control & Services Plane (Central HA Stack)"]
    Coord["Coordination Server (Hybrid PQ-Signed KeyTables: ECDSA-P384 + ML-DSA-65)"]
    STUN["STUN / Discovery Service (UDP 3478)"]
    DNS["Internal Root DNS (10.254.254.253)"]
    Metrics["Telemetry & TTL Evaluator (10.254.254.254)"]
    Relay["Optional DERP-Style Blind Relay (Encrypted Ciphertext Only)"]
  end

  subgraph PeerA["Subscriber A LAN"]
    RetroA["Retro Machines (1:1 NAT)"]
    EpA["RCN Endpoint A (RPi / Alpine / WireGuard wg0)"]
    RetroA <--> EpA
  end

  subgraph PeerB["Subscriber B LAN"]
    RetroB["Retro Machines (1:1 NAT)"]
    EpB["RCN Endpoint B (RPi / Alpine / WireGuard wg0)"]
    RetroB <--> EpB
  end

  EpA -->|"Signed KeyTable Sync + IPAlloc (gRPC/TLS)"| Coord
  EpB -->|"Signed KeyTable Sync + IPAlloc (gRPC/TLS)"| Coord
  EpA -.->|"Reflexive IP:Port Discovery"| STUN
  EpB -.->|"Reflexive IP:Port Discovery"| STUN
  EpA <-->|"Direct P2P WireGuard Tunnel (Primary Data Plane)"| EpB
  EpA -.->|"Encrypted WG Fallback (Symmetric NAT / CGNAT Only)"| Relay
  Relay -.->|"Opaque Ciphertext Forward"| EpB
  EpA -.->|"DNS Queries (.i.retrocomp.network)"| DNS
  EpB -.->|"Metrics Push / Scrape"| Metrics
```

---

## 2. Design Evaluation of `design.pdf` & Current Repository

Findings are grouped by severity and tied directly to `design.pdf` pages, the **39 verified Rocq theorems** in `formal/` (`Types.v`: 7, `KeyTable.v`: 7, `AllocationTTL.v`: 7, `Proofs.v`: 18), and inspected source files.

### 2.1 Critical / Architectural Findings

#### 1. Split-Brain Specification & Infrastructure
- **Evidence:** `design.pdf` describes a direct P2P WireGuard mesh on pp. 2 and 5–6, while pp. 3–4, 6, 9–10, and 18–19 still specify Ingress servers, BIRD Core routers, and Ingress RPCs. In the repository:
  - `librcn-api/ingress.proto` has been deleted and superseded by `librcn-api/coord.proto` (`network.retrocomp.coord.Coordination`) in Phase 0.
  - `infrastructure/terraform/instances.tf`, `firewall.tf`, and `cloud-config/{coord,relay}.yaml` have been replaced with the HA Control/Services (`coord`) + stateless blind-relay (`relay`) topology (replacing the legacy 4 `core-*` BIRD + 2 `ingress-*` VMs).
- **Resolution:** Update `design.pdf` (or publish a canonical Markdown spec) to remove Ingress and Core router concepts, and replace the 6-VM Terraform topology with a lean HA Control/Services + stateless blind-relay stack.

#### 2. Overlay IPv4 CIDR Bug & Diagram Typo
- **Evidence:** `design.pdf` specifies `10.127.0.0/9` for dynamically allocated client overlay IPs (and lists `10.254.254.354` on the p. 2 diagram, an invalid octet $>255$ meant to be `10.254.254.254`).
- **Formal Proof (`formal/Types.v` — 7 verified theorems):**
  - `design_pdf_cidr_misaligned` proves $\text{ipv4}(10, 127, 0, 0) \bmod 2^{23} \neq 0$: `10.127.0.0/9` is unaligned (its aligned `/9` base is `10.0.0.0/9`, which collides with common residential/corporate `10.0.0.0/8` LANs).
  - `design_pdf_upper_slash9_overlaps_service` proves the upper aligned `/9` (`10.128.0.0/9`) collides with both `10.253.0.0/16` (management) and `10.254.0.0/16` (services, including `10.254.254.254`).
- **Resolution:** Adopt the formally verified disjoint partition from `formal/Types.v` (already encoded as the contract in `librcn-api/coord.proto`):
  - **Services:** `10.254.0.0/16` (`10.254.254.254` RPC/API, `10.254.254.253` DNS)
  - **Management:** `10.253.0.0/16` (65,534 Endpoint management IPs)
  - **Clients:** **`10.128.0.0/10`** (`10.128.0.0`–`10.191.255.255`; $4{,}194{,}304$ IPs, strictly aligned, zero overlap with low `10.0.0.0/10` LANs or high management/service blocks). Fix `design.pdf` p. 2 typo to `10.254.254.254`.

#### 3. P2P NAT Traversal Fails Under Symmetric NAT / CGNAT
- **Evidence:** `design.pdf` assumes STUN discovery alone establishes direct WireGuard peer connectivity.
- **Reality:** STUN + UDP hole punching works for full-cone and restricted-cone NATs, but **fails when both peers are behind symmetric NAT or ISP CGNAT** (increasingly standard on residential fiber/cable/5G ISPs).
- **Formal Proof (`formal/Proofs.v`):**
  - `relayed_p2p_connectivity` proves full 3-step end-to-end packet delivery (`Step_SendViaBlindRelay` → `Step_BlindRelayForward` → `Step_ReceiveDirect`) across an untrusted blind relay (`TransitMode = BlindRelay`).
  - `no_central_data_termination` proves that adding blind relay fallback leaves every field of `server` untouched, tags every queued relay packet `BlindRelay`, and prevents the relay (or any unregistered outsider) from delivering forged packets.
- **Resolution:** Implement coordinated WireGuard UDP hole punching (ICE-like endpoint exchange via the coordination server + STUN) as the primary `DirectP2P` fast path, paired with a lightweight **DERP-style blind encrypted relay** over TCP/HTTPS 443 as a fallback forwarding opaque WireGuard ciphertext keyed solely by destination `wg_public_key`.

#### 4. Full-Mesh $O(N)$ Scaling on Raspberry Pi 3 / Pi Zero Hardware
- **Evidence:** In an $N$-node full WireGuard mesh, each Endpoint maintains $N - 1$ peer entries. If every Endpoint sends `PersistentKeepalive = 25s` to all $N - 1$ peers and polls full key-table snapshots frequently, CPU, RAM, and control bandwidth degrade on Pi Zero / Pi 3 hardware.
- **Resolution:**
  - **Lazy Handshakes:** Configure `PersistentKeepalive` **only** toward the Coordination/Services peer (and temporarily for actively communicating peers or hole-punching). WireGuard initiates handshakes on demand when a packet matches a peer's `AllowedIPs`.
  - **Efficient Sync:** Deliver key-table updates over a long-lived `WatchKeyTable` gRPC server-streaming connection using compressed snapshots (at ~120 bytes/peer uncompressed, 1,000 peers is ~120 KB raw / ~40 KB zstd-compressed).

---

### 2.2 Security & Cryptography Findings

#### 1. WireGuard-Style Versioned Hybrid Post-Quantum Signing, Anti-Rollback & Bounded Partitioned Revocation
- **Formal Insight (`formal/Proofs.v` — 18 distributed theorems; `formal/KeyTable.v` — 7 theorems):**
  - `reachable_nodes_authentic_and_wf` and `node_epoch_monotone` hold **only** because `Step_NodeSync` verifies a server signature (`cm_signed = true`), strictly increasing epochs (`nd_max_epoch < kt_epoch`), and an unexpired lease (`sys_time <= kt_expires_at`).
  - `revocation_enforced_after_sync` proves immediate enforcement once `e_rev <= nd_max_epoch`.
  - **`bounded_revocation_under_partition`** closes the stale-epoch eclipse/partition window mathematically: once `t_rev + LEASE_TTL < sys_time`, **every** node—even a completely partitioned node that never received epoch `e_rev`—either has already synced (`pk` omitted) or holds an expired pre-revocation table (`kt_expires_at <= t_rev + LEASE_TTL < sys_time`) that **fails closed** on send and receive. `lease_refresh_restores_sync` proves `Step_RefreshLease` + `Step_NodeSync` immediately restores active sync when connectivity returns.
- **Cryptographic Architecture (`librcn-api/coord.proto`):**
  - Adopt **WireGuard-style versioned cryptographic suites** (`CryptoSuiteVersion`) with **zero open cipher-suite negotiation** (eliminating algorithm-negotiation downgrade attacks):
    - **`CRYPTO_SUITE_VERSION_V1`** mandates a **fixed hybrid signature suite**: **ECDSA-P384 (SHA-384, FIPS 186-5) + ML-DSA-65 (FIPS 204)**, using **Go 1.27.4 standard library `crypto/ecdsa` + `crypto/mldsa`** with **zero third-party crypto dependencies**.
    - **Why Hybrid ECDSA-P384 + ML-DSA-65 (and Why Ed25519 Is Excluded):** Classical-only signature algorithms (including Ed25519 and standalone ECDSA) are vulnerable to Shor's algorithm on a cryptographically relevant quantum computer; conversely, lattice-based signatures are newer than elliptic curves. Requiring **both** ECDSA-P384 and ML-DSA-65 signatures to verify over the domain-separated SHA-384 digest of `SignedKeyTable.canonical_payload` provides classical maturity *and* NIST-standardized post-quantum unforgeability. Ed25519 is explicitly rejected/superseded and prohibited in `coord.proto`; `SLH-DSA-SHA2-128s` (FIPS 205) is reserved in `SignatureAlgorithm` for future suite versions / root recovery keys.
    - **Anti-Downgrade Binding:** `KeyTable.suite_version` is cryptographically bound inside the signed payload and must exactly match `SignedKeyTable.suite_version`. Endpoints enforce a configured `min_suite_version` floor, pin the coordination authority's verification keys in read-only RCN OS firmware (supporting key-ID rollover), and persist `nd_max_epoch` durably in SQLite so reboots cannot trigger rollback.
  - **Fail-Closed Lease Enforcement:** Every signed `KeyTable` embeds `issued_at_unix` and `expires_at_unix` (`LEASE_TTL = 24h` default). Push streams (`WatchKeyTable`) + periodic `Step_RefreshLease` renewals keep healthy peers synced; any Endpoint partitioned past `expires_at_unix` fails closed by pruning non-coordination WireGuard peers until it re-syncs.
  - **Data-Plane Post-Quantum Hardening (Option A — Implemented):** WireGuard's Noise_IKpsk2 handshake supports a 256-bit `PresharedKey` mixed into symmetric session keys. RCN implements **Option A**: human-vetted in-person `SHA-256(mlkem_pubkey)` commitment recorded at enrollment, verified on-wire via `Coordination.RegisterMLKEMKey` (formally proved in `formal/Proofs.v` by `mlkem_registration_preserves_commitment` and `mlkem_keys_globally_unique`), and pairwise **ML-KEM-1024** (`crypto/mlkem`) WireGuard `PresharedKey` derivation in `pkg/pqpsk` (wired into `endpoint/wireguard`) for harvest-now, decrypt-later resistance without modifying the kernel WireGuard protocol.

#### 2. Source-IP Authentication Preconditions (`IPAllocation` gRPC)
- **Evidence:** `design.pdf` authenticates `IPAllocation` RPCs (`Request`, `Release`, `GetAll`) solely by inspecting the caller's management source IP (`10.253.x.x`).
- **Formal Insight (`formal/KeyTable.v`):** `mgmt_ip_authenticates_node` proves that source-IP authentication is sound **if and only if** `WF_KeyTable` holds and the server enforces WireGuard `AllowedIPs` cryptokey routing. However, it provides no defense-in-depth if an Endpoint OS is compromised or if the RPC service is accidentally exposed outside `wg0`.
- **Resolution:** Bind the gRPC services listener strictly to the WireGuard interface (`10.254.254.254`), require **TLS / mTLS** (using P-384 / hybrid-capable credentials or WireGuard-key-bound signed request tokens) on both public `coord.retrocomp.network` (HTTPS/gRPC-TLS) and internal `10.254.254.254` RPCs.

#### 3. Key Rotation & Revocation Semantics (`design.pdf` p. 8 Open Question)
- **Evidence:** `design.pdf` p. 8 leaves *"Key rotation?"* as an open question and conflates abuse revocation with 30-day inactivity removal.
- **Resolution:**
  - **Atomic Key Rotation:** Implement `Step_KeyRotate` (`Coordination.RotateKey` in `librcn-api/coord.proto`): an authenticated Endpoint submits a fresh `new_wg_public_key` never previously enrolled, the server atomically swaps `pr_pubkey` in the next epoch, permanently appends `(old_pk, new_epoch, sys_time)` to `srv_revoked` and `new_pk` to `srv_ever_keys`, and pushes the new signed epoch.
  - **Distinguish Permanent Revocation vs. Neglect Suspension:**
    - *Abuse / Compromise Revocation:* Permanent removal (`Step_RevokeNode`); key is forever blacklisted in `srv_revoked`, all client IPs immediately released.
    - *30-Day Neglect Suspension:* Temporarily removes the peer from the active `KeyTable` (freeing active mesh slots and halting traffic) while holding subscriber metadata in a grace state for self-service or NOC reinstatement with a newly generated key.

#### 4. Self-Reported Metrics vs. IP Hoarding Trust Boundary
- **Evidence:** In the old Ingress architecture, Ingress routers independently observed traffic. In a pure P2P mesh, Endpoints self-report `/metrics` (`packets_in`, `pings_ok`, `pings_total`) to justify keeping dynamically allocated client IPs.
- **Risk:** A malicious subscriber could spoof `/metrics` to artificially promote and hoard client IPs indefinitely.
- **Resolution:** Enforce hard **per-subscriber IP quotas** (e.g., default max 8–16 client IPs, higher tiers NOC-approved) and optionally have the central Services host perform lightweight periodic ICMP/TCP probes to allocated client IPs to cross-check Endpoint-reported liveness.

---

### 2.3 Protocol & Lifecycle Findings

#### 1. The TTL Bucket Paradox (596 Days vs. 30-Day Neglect) & Spec Drift
- **Formal Proof (`formal/AllocationTTL.v` — 7 verified theorems):**
  - `ttl_max_reclamation_days` proves that an IP at bucket `5` (`365` days) takes **`365 + 148 + 54 + 20 + 7 + 2 = 596 days` (~1.63 years)** of consecutive unhealthy periods to be reclaimed by step-down demotion!
  - Yet `design.pdf` revokes an unreachable Endpoint's key after **30 days** of neglect. Unless Endpoint revocation/suspension immediately reclaims or accelerates demotion of its child client IPs, orphaned IPs linger for up to 1.63 years.
- **Edge Case & Proto Drift:**
  - `pings_total = 0` causes division-by-zero if evaluated naively as `pings_ok / pings_total >= 0.5`; adopt `formal/AllocationTTL.v`'s integer predicate `(pkt_count >= 1) && (pings_total >= 1) && (pings_total <= 2 * pings_ok)`.
  - `design.pdf` refers to `GetIPs` and `IPv4Address`, whereas `librcn-api/services.proto` defines `GetAll` and `common.Ipv4Address`. Reconcile spec and `.proto` before Phase 1 freeze.
- **Recommendation:** Cap maximum bucket TTL at `180` days (or keep `365` days *only* for active Endpoints) and explicitly bind Endpoint 30-day neglect/revocation to immediate release of its client IPs.

#### 2. 1:1 NAT Limitations for Vintage Protocols & Delegated DNS Failure Modes
- **1:1 NAT ALGs:** Stateless 1:1 NAT handles standard IP/TCP/UDP cleanly, but vintage protocols that embed IPv4 literals inside application payloads (Active FTP `PORT`, IRC DCC, H.323, some vintage gaming/BBS doors) break unless an ALG rewrites payloads or the retro machine natively receives its overlay IP via routed `/32` / secondary VLAN. Document this limitation clearly in the User Guide and support optional routed mode on the Endpoint for capable retro stacks (Linux/BSD/classic MacTCP/Trumpet Winsock).
- **Delegated DNS (`$USER.user.i.retrocomp.network`):** Delegating authoritative subzones to subscriber Endpoints running local BIND9/CoreDNS causes multi-second resolver timeouts or `SERVFAIL` whenever a subscriber powers off their Pi.
  - **Mitigation:** Prefer **Endpoint-pushed DNS records** (stored and served authoritatively by the central HA internal DNS server `10.254.254.253`, updated via an authenticated gRPC/API call from the Endpoint UI) rather than live delegation to intermittently powered Raspberry Pis. Keep local Endpoint DNS strictly as a stub/caching forwarder for the LAN.

#### 3. Single Point of Failure Analysis for the Central Coordination Server
- Having one logical Coordination Server does **not** put it in the data plane: if the server restarts or suffers a short outage, all already-synced P2P WireGuard tunnels keep passing packets uninterrupted.
- To avoid a control-plane SPOF, deploy an active/standby (or 2-node) Coordination stack behind DNS/anycast with replicated PostgreSQL/Litestream-backed state, automated backups, and a `24h` key-table lease window so planned maintenance never disrupts live peers.

---

### 2.4 Operations, Legal & Hardware Findings

| Area | Current Gap / Discrepancy | Action Required |
| :--- | :--- | :--- |
| **Incomplete `design.pdf`** | Terms of Service is blank (p. 14); Operations Manual has stubs (p. 10); User Guide lacks image download links (p. 15). | Complete ToS/AUP (acceptable use, privacy, human-vetted membership, abuse revocation), NOC runbooks, and flashing guide prior to pilot launch. |
| **OS Base (Locked-In: Alpine Linux)** | `design.pdf` p. 5 states Debian/Raspbian, whereas `rcn-os/build_image.sh` builds **Alpine Linux** via `ghcr.io/raspi-alpine/builder` (`rcn_os.env`: `ARCH=aarch64`, `OVERLAY=true`, read-only `ro` rootfs). | **Alpine Linux (`raspi-alpine/builder`) is locked in** as the official `rcn-os` base—immutable read-only rootfs and minimal footprint fit Raspberry Pi appliances far better than Debian. Update `design.pdf` p. 5 to replace the Debian reference with Alpine Linux. |
| **Hardware OOBE** | Pi Zero W (Wi-Fi only) needs a first-boot `hostap` captive portal for Wi-Fi onboarding; Pi 3/4/5 has wired Ethernet (`eth0`) where DHCP + mDNS (`rcn.local` via Avahi) works immediately. | Support both: immediate mDNS/HTTP setup on wired Ethernet (`eth0`), plus automatic fallback `hostap` setup AP (`RCN-Setup-XXXX`) if no Ethernet link or Wi-Fi config is present after 30s. |
| **SD Card Longevity** | Read-only rootfs with persistent `/data` needs RAM-backed logging to prevent SD card wearout. | Mount `/var/log` and transient runtime state on **`tmpfs`** with size caps (`size=32M`), writing only low-frequency SQLite config/key-table updates to `/data/user`. |

---

### 2.5 Existing Codebase Debt & Phase 0 Bug Audit

Inspection of the repository identified eight concrete build, runtime, and packaging defects—six resolved during Phase 0 and two scheduled for Phases 3–4:

1. **Broken `librcn-api/BUILD.bazel` Targets — Fixed in Phase 0:**
   - Added missing `common_proto` and `coord_proto` targets, migrated compiler labels to `@rules_go//proto:go_grpc_v2`, removed duplicate `services.proto` target definitions, and deleted `librcn-api/ingress.proto` (along with its `ingress_proto` target). `bazel build //librcn-api/...` now succeeds cleanly.
2. **Gazelle / Go Module Import Path Mismatch — Fixed in Phase 0:**
   - Updated root `BUILD.bazel` `# gazelle:prefix retrocomp.network` and migrated all Go imports in `endpoint/` (`endpoint.go`, `controllers/`, `db/`, `updater/`, `wireguard/`) to `"retrocomp.network/endpoint/..."`.
3. **`endpoint/db/db.go` & `endpoint/db/migrations/0001_settings.sql` — Fixed in Phase 0:**
   - Added `PRIMARY KEY` on `Settings.key`, switched `PutKey()` to upsert semantics (`INSERT OR REPLACE`) with proper `tx.Exec` error handling and rollback, fixed `New()` to return the post-migration schema version, and added unit tests in `endpoint/db/db_test.go`.
4. **`endpoint/controllers/dashboard.go` & `endpoint/tmpl/base.tmpl` — Fixed in Phase 0:**
   - Added the missing `Title` field to dashboard template data, checked `ExecuteTemplate` errors, and verified rendering in `endpoint/controllers/controllers_test.go`.
5. **`endpoint/controllers/api.go` — Fixed in Phase 0:**
   - Fixed `/api/v1` subrouter wiring and added handler coverage in `endpoint/controllers/controllers_test.go`.
6. **`endpoint/updater/updater.go` — Fixed in Phase 0 (cryptographic OTA verification in Phase 4):**
   - Fixed `r.Body.Close()` leak, guarded empty `release.Assets`, replaced fatal loop exit with retry/backoff, and added `endpoint/updater/updater_test.go`. (Detached hybrid ECDSA-P384 + ML-DSA-65 release signature verification lands in Phase 4.)
7. **`rcn-os/init.sh` Shebang Typo & Stage 60 — Fixed / Implemented:**
   - Fixed line 1 from `@!/sbin/openrc-run` to `#!/sbin/openrc-run` and added `rcn-os/stages/60/` to install `/usr/bin/endpoint`, enable OpenRC, and configure `tmpfs`/firewall/trust bundles on Alpine Linux.
8. **`endpoint/wireguard/wireguard.go` — Core Implemented (Phase 3):**
   - Implemented P2P peer reconciliation, `AllowedIPs` mapping, and backend abstraction in `endpoint/wireguard/` (kernel `wgctrl` + `vishvananda/netlink` adapter remains for Linux deployment).

---

## 3. Phased Project Execution Plan (Phases 0–6)

| Phase | Name | Core Outcome |
| :---: | :--- | :--- |
| **0** | Design Freeze & Repo Cleanup | **Code & formalization complete** (`10.128.0.0/10`, 39/39 Rocq proofs, `coord.proto`, clean Bazel build/tests, bugs fixed); `design.pdf` source edits remaining |
| **1** | Control-Plane Protocol & API (`librcn-api`, `pkg/keytable`, `pkg/pqpsk`) | **Implemented:** `coord.proto` (incl. `RegisterMLKEMKey` / Option A commitment) + `services.proto`, Go 1.27.4 hybrid ECDSA-P384 + ML-DSA-65 (`pkg/keytable`), pairwise ML-KEM-1024 PSK (`pkg/pqpsk`), 8 native Go fuzz targets + 3 AFL++ harnesses |
| **2** | Central Coordination & Services Server (`coord`) | **Implemented:** `coord/store` SQLite store, `coord/auth` request auth, `coord/server` (`Coordination` + `IPAllocation` gRPC), `coord/stun` RFC 5389 STUN server, `coord/cmd/coord`, `coord/cmd/rcn-noc` CLI |
| **3** | Endpoint Daemon & P2P WireGuard Data Plane (`endpoint`) | **Core implemented:** `endpoint/wireguard` peer reconciler + ML-KEM-1024 PSKs, `endpoint/syncer` fail-closed lease watchdog, `endpoint/nat` STUN + 1:1 `nftables` renderer; kernel `wgctrl`/netlink, relay transport & Web UI views remaining |
| **4** | Internal DNS & RCN OS Image (`rcn-os`) | **OS stage implemented:** `rcn-os/stages/60/` Alpine Pi image build stage (`raspi-alpine/builder`) with `endpoint` OpenRC service & `tmpfs` logs; internal DNS server & signed OTA rollout remaining |
| **5** | Infrastructure & Deployment (`infrastructure`) | **Terraform stack implemented & validated:** HA `coord` + stateless `relay` VMs (`instances.tf`, `ips.tf`, `firewall.tf`, `cloud-config/{coord,relay}.yaml`) replacing legacy Core/Ingress VMs |
| **6** | Integration, Formal Conformance & Pilot Launch | **In-process simulation implemented** (16/16 Bazel `-race` test targets incl. `testing/mockmesh`, `endpoint/functional_test.go`); netns/containerlab e2e, ToS/Ops Manual, pilot remaining |

---

### Phase 0: Design Freeze & Repository Cleanup
**Goal:** Establish a single, consistent architectural baseline and green build before adding new features.

- **Checklist & File Targets:**
  - [x] Formally verify the distributed P2P + blind-relay + fail-closed lease + Option A ML-KEM commitment model in Rocq (`formal/{Types,KeyTable,AllocationTTL,DistributedNetwork,Proofs,Verify}.v` — **39/39 zero-axiom theorems**, including `bounded_revocation_under_partition`, `no_central_data_termination`, `relayed_p2p_connectivity`, `lease_refresh_restores_sync`, `mlkem_registration_preserves_commitment`, and `mlkem_keys_globally_unique`) and synchronize `formal/MODEL.md`.
  - [x] Author `librcn-api/coord.proto` defining WireGuard-style versioned hybrid PQ signing (`CRYPTO_SUITE_VERSION_V1 = ECDSA-P384 + ML-DSA-65`), Option A ML-KEM-1024 commitment/registration (`mlkem_pubkey_sha256`, `mlkem_pubkey`, `RegisterMLKEMKey`), `KeyTable` (`epoch`, `issued_at_unix`, `expires_at_unix`, `peers`, `suite_version`), `SignedKeyTable`, and `service Coordination` (`GetKeyTable`, `WatchKeyTable`, `UpdateUnderlay`, `RotateKey`, `RegisterMLKEMKey`).
  - [x] Delete `librcn-api/ingress.proto` (and remove `ingress_proto`) and fix `librcn-api/BUILD.bazel` so `bazel build //librcn-api/...` succeeds cleanly.
  - [x] Fix root `BUILD.bazel` gazelle prefix to `retrocomp.network` and align Go imports across `endpoint/` (`endpoint/endpoint.go`, `endpoint/controllers/`, `endpoint/db/`, `endpoint/updater/`, `endpoint/wireguard/`) so `bazel build //endpoint/...` and `bazel test //endpoint/...` pass.
  - [x] Fix existing bugs and add unit tests in:
    - `endpoint/db/migrations/0001_settings.sql`, `endpoint/db/db.go`, and `endpoint/db/db_test.go`.
    - `endpoint/controllers/dashboard.go`, `endpoint/controllers/api.go`, `endpoint/tmpl/base.tmpl`, and `endpoint/controllers/controllers_test.go`.
    - `endpoint/updater/updater.go` and `endpoint/updater/updater_test.go`.
    - `rcn-os/init.sh` (fixed `#!/sbin/openrc-run` shebang).
  - [ ] Update `design.pdf` source (or publish canonical Markdown spec `docs/SPEC.md`) to remove Ingress/BIRD Core routers, fix the CIDR plan to `10.128.0.0/10` + `10.253.0.0/16` + `10.254.0.0/16`, fix `10.254.254.354` → `10.254.254.254`, replace Debian (p. 5) with **Alpine Linux (`raspi-alpine/builder`)**, and document `CRYPTO_SUITE_VERSION_V1`.
- **Exit Criteria:** `bazel build //endpoint/... //librcn-api/...`, `bazel test //endpoint/...`, and `cd formal && make verify` all pass (green today), plus `design.pdf` source reconciliation.

---

### Phase 1: Control-Plane Protocol, Crypto Suite & API (`librcn-api`)
**Goal:** Finalize protobuf/gRPC contracts and implement the shared Go 1.27.4 hybrid PQ canonical signing/verification package mirroring `formal/`.

- **Deliverables & File Targets:**
  - Build on `librcn-api/coord.proto` (created in Phase 0):
    - Already defined: `CryptoSuiteVersion` (`CRYPTO_SUITE_VERSION_V1`), `SignatureAlgorithm` (`ECDSA_P384_SHA384`, `ML_DSA_65`, reserved `SLH_DSA_SHA2_128S`), `Signature`, `SignedKeyTable`, `UnderlayEndpoint`, `PeerRecord` (with Option A `mlkem_pubkey_sha256` commitment and registered `mlkem_pubkey`), `KeyTable`, and `service Coordination` (`GetKeyTable`, `WatchKeyTable`, `UpdateUnderlay`, `RotateKey`, `RegisterMLKEMKey`).
    - Add `UpdateDNSRecords(DNSUpdateRequest) returns (common.Nothing)` (either in `coord.proto` or `services.proto`, replacing brittle live BIND9 delegation).
  - Finalize `librcn-api/services.proto`: reconcile naming (`IPAllocation.Request`, `Release`, `GetAll`), add quota/TTL fields, and define `MetricsReport` (or Prometheus scrape contract).
  - **Implemented (`pkg/keytable/`, `pkg/pqpsk/`, & `fuzz/afl/`):** Shared Go 1.27.4 hybrid PQ signing/verification, `WF_KeyTable` validation, and `AllocationTTL` state machine (`pkg/keytable/`), Option A pairwise **ML-KEM-1024** WireGuard `PresharedKey` exchange (`pkg/pqpsk/`), golden/negative security tests, 8 native Go fuzz targets across `pkg/keytable`, `pkg/pqpsk`, `coord/stun`, and `endpoint/nat`, and 3 AFL++ coverage-guided harnesses (`fuzz/afl/`: `fuzz-validate`, `fuzz-verify`, `fuzz-keyfile`).
  - Remaining: add `UpdateDNSRecords` RPC and finalize `MetricsReport` scrape contract.
- **Exit Criteria:** Generated Go stubs and hybrid PQ sign/verify + `WF_KeyTable` unit/golden tests pass under Bazel.

---

### Phase 2: Central Coordination & Services Server (`coord/`)
**Goal:** Build the central control-plane daemon enforcing every `WF_KeyTable`, lease, and revocation invariant from `formal/`.

- **Deliverables & File Targets:**
  - Go package `coord/` (core implemented):
    - **Storage Layer (`coord/store/` — implemented):** In-memory and persistent **SQLite store** (`coord/store/sqlite.go`) enforcing `UNIQUE` constraints on `node_id`, `pubkey`, `mgmt_ip`, and every allocated `client_ip`, plus append-only `revoked_keys` (storing `(pk, e_rev, t_rev)`) and `ever_keys` tables (mirroring `ServerState`), validated with generative invariant tests (`coord/store/generative_test.go`).
    - **Key-Table Signer, Epoch Manager & IP Allocator/TTL Engine (`coord/store/`, `coord/server/` — implemented):** Strictly monotonic `srv_epoch`, `CRYPTO_SUITE_VERSION_V1` hybrid **ECDSA-P384 + ML-DSA-65** signing with configurable `expires_at_unix` lease (`24h` default) and `Step_RefreshLease` renewal, pub/sub `WatchKeyTable` broadcaster, and `10.128.0.0/10` IP allocator implementing `formal/AllocationTTL.v`.
    - **gRPC Servers & Request Auth (`coord/auth/`, `coord/server/`, `coord/cmd/coord/` — implemented):** `coord/auth` caller authentication & WireGuard/TLS identity enforcement; `Coordination` gRPC (`GetKeyTable`, `WatchKeyTable`, `UpdateUnderlay`, `RotateKey`, `RegisterMLKEMKey`) and `IPAllocation` gRPC (`Request`, `Release`, `GetAll` in `coord/server/ipalloc.go`).
    - **NOC Admin CLI (`coord/cmd/rcn-noc/` — implemented):** Human-vetted subscriber enrollment (with Option A in-person `SHA-256(mlkem_pubkey)` commitment), revocation, lease refresh, key-table inspection, and hybrid signing-key management against the SQLite store.
    - **STUN Service (`coord/stun/` — implemented):** Lightweight RFC 5389 STUN responder (`coord/stun/stun.go`) with unit tests and `FuzzSTUNParse` fuzz target.
- **Exit Criteria:** Server passes full unit & property tests checking `WF_KeyTable`, monotonic epoch increments, permanent key blacklist on revoke/rotate, lease refresh, and TTL decay/reclamation bounds.

---

### Phase 3: Endpoint Daemon & P2P WireGuard Data Plane (`endpoint/`)
**Goal:** Turn `endpoint/` into a production-ready P2P WireGuard appliance daemon.

- **Deliverables & File Targets:**
  - **WireGuard Manager (`endpoint/wireguard/` — core implemented):**
    - Implemented deterministic P2P peer reconciliation (`AllowedIPs = [mgmt_ip/32, client_ip/32...]`, self-peer filtering, lazy handshakes without global keepalive storms), Option A pairwise **ML-KEM-1024** `PresharedKey` integration via `pkg/pqpsk`, and backend interface (`endpoint/wireguard/wireguard.go`); kernel `golang.zx2c4.com/wireguard/wgctrl` + `vishvananda/netlink` driver remains for appliance integration.
  - **Key-Table Verifier & Fail-Closed Lease Watchdog (`endpoint/syncer/` — implemented):**
    - Implemented in `endpoint/syncer/syncer.go`: verifies `CRYPTO_SUITE_VERSION_V1` hybrid **ECDSA-P384 + ML-DSA-65** signatures (Go 1.27.4 stdlib) against pinned RCN root keys, enforces `min_suite_version` anti-downgrade floor and inner/outer `suite_version` equality, enforces strictly monotonic `epoch > nd_max_epoch` persisted in SQLite, and enforces fail-closed peer pruning when `now > expires_at_unix`.
  - **NAT Traversal, 1:1 NAT & Forwarding Manager (`endpoint/nat/` — core implemented):**
    - Implemented `endpoint/nat/nat.go` (`nftables` 1:1 `dnat`/`snat` ruleset renderer with `FuzzRenderNFTables` fuzz coverage and reflexive underlay tracking); UDP hole-punching handshake coordination and optional **DERP-style blind encrypted relay** transport client remain for symmetric NAT / CGNAT fallback.
  - **Web Dashboard & Metrics (`endpoint/controllers/`, `endpoint/tmpl/`):**
    - Implement `/`, `/ip` (request/release/map 1:1 NAT), `/dns` (manage hostnames under `$USER.user.i.retrocomp.network`), `/settings` (key rotation, Wi-Fi/network status, OTA status), and `/metrics` (Prometheus endpoint for packet/ping counters).
- **Exit Criteria:** Two Endpoint binaries running in isolated Linux network namespaces sync from `coord`, establish a direct encrypted WireGuard tunnel (and fall back cleanly through the blind relay when direct UDP is blocked), route 1:1 NAT traffic end-to-end, and immediately drop traffic upon revocation or lease expiry.

---

### Phase 4: Internal DNS & RCN OS Image (`rcn-os/`)
**Goal:** Produce a repeatable, read-only, field-updatable **Alpine Linux** Raspberry Pi OS image (`raspi-alpine/builder`).

- **Deliverables & File Targets:**
  - **Internal DNS (`coord/dns/` or CoreDNS plugin):** Serve `i.retrocomp.network` and subscriber records `$HOST.$USER.user.i.retrocomp.network` authoritatively from `10.254.254.253`, backed by the coordination store (eliminating offline-Pi delegation timeouts).
  - **RCN OS Build Stages (`rcn-os/stages/60/` — implemented on locked-in Alpine Linux / `raspi-alpine/builder`):**
    - Stage 60 installs `/usr/bin/endpoint`, `/etc/init.d/endpoint` (from fixed `rcn-os/init.sh`), and enables OpenRC (`rc-update add endpoint default`), with `tmpfs` `/var/log`, read-only rootfs (`OVERLAY=true`), persistent `/data/user`, `nftables`, `wireguard-tools`, and pinned coordination `CRYPTO_SUITE_VERSION_V1` trust bundle config.
  - **Signed OTA Updater (`endpoint/updater/`):** Verify detached hybrid **ECDSA-P384 + ML-DSA-65** (`CRYPTO_SUITE_VERSION_V1`) signature + SHA-384 digest of downloaded release artifacts before staging A/B (or overlay) image updates.
- **Exit Criteria:** `rcn-os/build_image.sh` outputs a bootable Alpine `.img` that boots on Raspberry Pi hardware (or QEMU `aarch64`), starts `endpoint` automatically, exposes the Web UI, and completes first-boot enrollment.

---

### Phase 5: Infrastructure & Deployment (`infrastructure/`)
**Goal:** Replace the legacy 6-VM Core/Ingress Terraform setup with a hardened, cost-efficient HA Control/Services deployment.

- **Deliverables & File Targets (Terraform stack implemented & validated):**
  - Replaced `infrastructure/terraform/instances.tf` (legacy 4 `core-*` + 2 `ingress-*`) with HA Control/Services (`coord`) and stateless blind-relay (`relay`) nodes (`instances.tf`, `ips.tf`, `variables.tf`).
  - Populated `infrastructure/terraform/firewall.tf` with explicit least-privilege ingress/egress rules for `coord` and `relay`.
  - Replaced `cloud-config/core.yaml` and `cloud-config/ingress.yaml` with `cloud-config/coord.yaml` and `cloud-config/relay.yaml`.
  - Remaining: staging `terraform apply` and observability dashboards/alerting (epoch lag, failed hybrid signature verifications, lease expiry warnings, relay fallback ratio, IP pool utilization).
- **Exit Criteria:** `terraform validate` and staging `terraform apply` bring up the full control plane with working TLS, STUN, DNS, blind relay, and zero BIRD/Ingress components.

---

### Phase 6: End-to-End Integration, Formal Conformance & Pilot Launch
**Goal:** Prove the implementation satisfies all 39 formally verified properties under adversarial conditions and launch the closed alpha.

- **Deliverables & File Targets:**
  - **Multi-Node Mesh Simulation & Test Harness (`testing/mockmesh/` & `endpoint/functional_test.go` — implemented; Linux netns/Containerlab `tests/e2e/` remaining):**
    - In-process adversarial mesh simulator (`testing/mockmesh/`) and full control+data-plane functional tests (`endpoint/functional_test.go`) already exercise scenarios 1–6 below directly against `coord/store`, `coord/server`, `endpoint/syncer`, and `endpoint/wireguard`; expand to Containerlab / Docker / Linux netns for real kernel WireGuard verification:
    1. Enrollment, key-table convergence, and direct P2P data transfer (`direct_p2p_connectivity`, `key_table_convergence_step`).
    2. Forged unsigned / single-signature / suite-downgraded key-table injection & stale signed epoch replay (`reachable_nodes_authentic_and_wf`, `node_epoch_monotone`).
    3. Node revocation & key rotation under active compromised-key flooding—direct and relayed (`revocation_enforced_after_sync`).
    4. Partitioned-node fail-closed lease expiration & post-partition lease refresh recovery (`bounded_revocation_under_partition`, `lease_refresh_restores_sync`).
    5. Symmetric-NAT pair falling back seamlessly to the untrusted encrypted blind relay without exposing plaintext or allowing relay spoofing (`relayed_p2p_connectivity`, `no_central_data_termination`).
    6. Accelerated client IP TTL promotion, demotion, and reclamation (`AllocationTTL.v`).
  - **Documentation & Governance:** Complete Terms of Service / AUP (`design.pdf` p. 14), NOC Operations Manual (enrollment vetting, abuse revocation, hybrid signing-key rollover), and Subscriber Quick-Start Guide with image checksums.
  - **Closed Alpha Pilot:** Onboard 5–10 human-vetted retrocomputing operators across diverse residential ISPs (including CGNAT/symmetric NAT) and vintage systems (BBS, IRC, FTP, Gopher, HTTP/1.0) for a 30-day soak test prior to broader beta.
- **Exit Criteria:** All adversarial e2e tests pass continuously in CI; 30-day pilot completes with zero unmitigated security incidents and documented operational runbooks.
