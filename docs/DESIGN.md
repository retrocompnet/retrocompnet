# Retrocomp Network (RCN) — System Design Document (v2)

**Status:** Canonical v2 Architecture Specification  
**Organization:** Retrocomp Networks Foundation, Inc.  
**Supersedes:** Draft design sections of `design.pdf` (pp. 1–8, 17–20)  
**Companion Documents:**
- [NOC Operations Manual](OPERATIONS_MANUAL.md)
- [2 AM On-Call NOC Playbooks](NOC_PLAYBOOKS.md)
- [Terms of Service & Acceptable Use Policy](TERMS_OF_SERVICE.md)
- [Subscriber User Guide](USER_GUIDE.md)
- [Formal Mathematical Model & Verification](../formal/MODEL.md)
- [Design Evaluation & Project Execution Plan](DESIGN_EVALUATION_AND_PLAN.md)

---

## 1. Overview & v2 Reconciliation Summary

The **Retrocomp Network (`retrocomp.network`, RCN)** is a private, human-vetted, encrypted IPv4 overlay network ("pocket internet") enabling retrocomputing enthusiasts to expose and interconnect vintage hardware—VAXen, Amigas, classic Macs, DOS/Windows 9x PCs, Sun workstations, and serial-attached 8-bit machines—without exposing fragile, unpatched operating systems to the hostile public internet, state-sponsored scanners, or autonomous AI/LLM agents (such as OpenClaw).

### 1.1 Goals & Non-Goals

**Goals**
- Provide a safe, flat-routed IPv4 overlay for hosting and transiting vintage computing protocols across the public internet.
- Enforce strict, in-person human vetting so every participant is an accountable adult human—excluding automated attackers and AI/LLM agents.
- Protect unencrypted vintage protocols (Telnet, FTP, Gopher, HTTP/1.0, IRC, BBS doors) in modern, post-quantum-hardened end-to-end encryption over the public internet.
- Keep onboarding and day-to-day management approachable for hobbyists via a turnkey Raspberry Pi appliance (`rcn-os`).

**Non-Goals**
- Replacing the general public internet (use a regular ISP for modern web services).
- Serving as a general-purpose VPN or commercial hosting platform for modern workloads.
- Re-deploying legacy, insecure core routing protocols (RIP, unauthenticated BGP rings) on the overlay backbone.

### 1.2 Reconciliation with `design.pdf` (v1 Draft → v2 Canonical)

This v2 design resolves every architectural inconsistency and defect identified in the draft `design.pdf` specification:

| Area | Legacy `design.pdf` Draft (Retired) | Canonical v2 Architecture (Implemented) | Verification / Code Reference |
| :--- | :--- | :--- | :--- |
| **Data-Plane Topology** | Hybrid draft mixing P2P WireGuard with 4 BIRD BGP Core routers (`core-*`) and 2 centralized Ingress routers (`ingress-*`) | **Full Distributed Public-Key Mesh**: direct P2P WireGuard tunnels between Endpoints + optional stateless **Blind Encrypted Relay** (`relay`) fallback for symmetric NAT / CGNAT | `formal/Proofs.v` (`no_central_data_transit`, `no_central_data_termination`, `relayed_p2p_connectivity`); `librcn-api/ingress.proto` deleted |
| **Client Overlay CIDR** | `10.127.0.0/9` (unaligned `/9` prefix; upper `/9` `10.128.0.0/9` collides with `10.253/16` & `10.254/16`) | **`10.128.0.0/10`** (`10.128.0.0`–`10.191.255.255`, 4,194,304 aligned addresses, strictly disjoint from management, service, and low `10.0.0.0/10` LANs) | `formal/Types.v` (`design_pdf_cidr_misaligned`, `design_pdf_upper_slash9_overlaps_service`, `service_client_disjoint`, `mgmt_client_disjoint`); `pkg/keytable/subnets.go` |
| **RPC Service IP Typo** | `10.254.254.354` (invalid octet > 255 on p. 2 diagram) | **`10.254.254.254`** (`rpc_server_ip`) | `formal/Types.v` (`rpc_is_service`); `pkg/keytable/subnets.go` |
| **Endpoint Appliance OS** | Customized Debian / Raspbian (p. 5) | **Alpine Linux (`aarch64`)** built via `ghcr.io/raspi-alpine/builder` with read-only `ro` ext4 rootfs, `OVERLAY=true`, `/var/log` on `tmpfs` (`32M`), and persistent `/data/user` | `rcn-os/rcn_os.env`, `rcn-os/build_image.sh`, `rcn-os/stages/60/` |
| **Control-Plane Security** | Unsigned/unspecified sync; "Key rotation?" and "Use SSL?" open (p. 8) | WireGuard-style versioned **`CRYPTO_SUITE_VERSION_V1`** (**ECDSA-P384/SHA-384 + ML-DSA-65**), TLS 1.3 / mTLS, monotonic epochs, fail-closed `24h` `LEASE_TTL`, atomic `Coordination.RotateKey` | `librcn-api/coord.proto`, `pkg/keytable/crypto.go`, `coord/auth/auth.go`, `formal/Proofs.v` |
| **Data-Plane Post-Quantum Hardening** | Classical WireGuard X25519 only | **Option A**: in-person `SHA-256(mlkem_pubkey)` commitment → `Coordination.RegisterMLKEMKey` → live P2P `endpoint/pqdaemon` ML-KEM-1024 + HKDF-SHA-384 WireGuard `PresharedKey` rotation | `pkg/pqpsk/pqpsk.go`, `endpoint/pqdaemon/`, `formal/Proofs.v` (`mlkem_registration_preserves_commitment`, `mlkem_keys_globally_unique`) |
| **RPC Naming Drift** | `GetIPs` / `IPv4Address` (pp. 4–7) | `IPAllocation.{Request,Release,GetAll}` and `network.retrocomp.common.Ipv4Address` | `librcn-api/services.proto`, `librcn-api/common.proto` |

---

## 2. System Architecture

RCN strictly separates its **Control & Services Plane** from its **Peer-to-Peer Data Plane**. The Central Coordination Server distributes cryptographically signed peer tables, manages IP allocations, and answers STUN/DNS queries, but **never forwards or terminates subscriber data-plane traffic**.

```mermaid
flowchart TB
  subgraph ControlPlane["Control and Services Plane (StatefulSet/coord on VKE, 3-Node Raft HA)"]
    CoordGRPC["Coordination and IPAllocation gRPC Server (TCP 9443 / 10.254.254.254)"]
    Store["3-Node Raft SQLite WAL Store and CRYPTO_SUITE_VERSION_V1 Signer"]
    CoordSTUN["Embedded RFC 5389 STUN Server (UDP 3478)"]
    RootDNS["Internal Root DNS (10.254.254.253 / UDP+TCP 53)"]
    CoordGRPC <--> Store
  end

  subgraph RelayPlane["Optional Blind Encrypted Relay (Deployment/relay-us-west on VKE)"]
    RelayUDP["Stateless RCNR UDP Relay (UDP 51820, Zero Private Keys)"]
    RelaySTUN["Embedded RFC 5389 STUN Server (UDP 3478)"]
    RelayFilter["Public-Key-Only KeyTable Allowlist Filter"]
    RelayUDP <--> RelayFilter
  end

  subgraph SubA["Subscriber A Home Network"]
    RetroA["Vintage Hosts (192.168.x.x / Static LAN IP)"]
    EpA["RCN Endpoint A (RPi / Alpine rcn-os / wg0 + nftables + pqdaemon)"]
    RetroA <-->|"1:1 Bidirectional NAT"| EpA
  end

  subgraph SubB["Subscriber B Home Network"]
    RetroB["Vintage Hosts (10.0.x.x / Static LAN IP)"]
    EpB["RCN Endpoint B (RPi / Alpine rcn-os / wg0 + nftables + pqdaemon)"]
    RetroB <-->|"1:1 Bidirectional NAT"| EpB
  end

  EpA -->|"WatchKeyTable / GetKeyTable / IPAllocation (gRPC TLS)"| CoordGRPC
  EpB -->|"WatchKeyTable / GetKeyTable / IPAllocation (gRPC TLS)"| CoordGRPC
  RelayFilter -->|"WatchKeyTable Allowlist Sync"| CoordGRPC
  EpA -.->|"Reflexive IP:Port Discovery"| CoordSTUN
  EpB -.->|"Reflexive IP:Port Discovery"| CoordSTUN
  EpA <-->|"Direct P2P WireGuard (X25519 + ML-KEM-1024 PSK, UDP 51820)"| EpB
  EpA <-->|"Live Pairwise ML-KEM-1024 PSK Rotation (RCNP, UDP 51821)"| EpB
  EpA -.->|"Opaque Ciphertext Fallback (Symmetric NAT / CGNAT)"| RelayUDP
  RelayUDP -.->|"Opaque Ciphertext Forward (Keyed by WG PubKey)"| EpB
  EpA -.->|"Split-Horizon DNS Queries (.i.retrocomp.network)"| RootDNS
```

### 2.1 Central Coordination & Services Plane (`coord`)

Implemented in `coord/cmd/coord`, `coord/server`, `coord/store`, `coord/auth`, and `coord/stun`:
- **`network.retrocomp.coord.Coordination` gRPC Service** (`librcn-api/coord.proto`):
  - `GetKeyTable(SyncRequest) returns (SignedKeyTable)`: Unary fetch of the latest signed `KeyTable` when newer than `last_seen_epoch`.
  - `WatchKeyTable(SyncRequest) returns (stream SignedKeyTable)`: Long-lived server-streaming subscription pushing newly minted epochs (enrollments, revocations, IP allocations, underlay updates, lease refreshes) immediately to all connected Endpoints and blind relays.
  - `UpdateUnderlay(UpdateUnderlayRequest) returns (UpdateUnderlayResponse)`: Allows an authenticated Endpoint to publish its STUN-discovered reflexive UDP `host:port` endpoints for direct P2P hole punching.
  - `RotateKey(RotateKeyRequest) returns (RotateKeyResponse)`: Atomically replaces the calling Endpoint's WireGuard static public key with a fresh key never previously enrolled (`srv_ever_keys`), permanently blacklisting the retiring key in `revoked_keys`.
  - `RegisterMLKEMKey(RegisterMLKEMKeyRequest) returns (RegisterMLKEMKeyResponse)`: Verifies and publishes an Endpoint's 1,568-byte ML-KEM-1024 encapsulation key against its in-person NOC SHA-256 commitment (`mlkem_pubkey_sha256`).
- **`network.retrocomp.services.IPAllocation` gRPC Service** (`librcn-api/services.proto`):
  - `Request(common.Nothing) returns (AllocationResponse)`: Allocates the lowest unused IPv4 address in `10.128.0.0/10` to the authenticated Endpoint, enforcing `--max-ips-per-node` (default `16`).
  - `Release(ReleaseRequest) returns (common.Nothing)`: Releases a client IP owned by the authenticated Endpoint (rejecting cross-node release attempts with `PermissionDenied`).
  - `GetAll(common.Nothing) returns (stream AllocationResponse)`: Streams all currently allocated client IPs for the calling Endpoint along with `days_since_allocated` and `time_to_live_days`.
- **Embedded RFC 5389 STUN Responder (`coord/stun`)**: Listens on UDP `3478` (configurable via `--stun-listen`) so Endpoints discover their public reflexive `IP:port` without relying on third-party public STUN infrastructure.
- **Persistent SQLite WAL Store & 3-Node Raft HA on VKE (`coord/store/sqlite.go`, `coord/raft/`)**: Uses `PRAGMA journal_mode=WAL`, `foreign_keys=ON`, `busy_timeout=5000`, and single-writer serialization across six tables (`meta`, `peers`, `allocations`, `ever_nodes`, `ever_keys`, `revoked_keys`). In production on **Vultr Kubernetes Engine (VKE)**, `coord` deploys in namespace `rcn` as a 3-replica `StatefulSet/coord` (`coord-0`, `coord-1`, `coord-2`) running `go.etcd.io/raft/v3` over `Service/coord-headless` (`:9444` mTLS), backed by per-pod `PersistentVolumeClaim`s (`coord.db` + `raft.db`), `Secret/rcn-coord-signing-key`, `Secret/rcn-coord-tls`, and `PodDisruptionBudget/coord-pdb` (`minAvailable: 2`). Every state mutation validates `WF_KeyTable` and signs the resulting `KeyTable` inside an atomic transaction before committing and fanning out to `WatchKeyTable` subscribers.
- **Automatic Lease Refresher**: Background ticker runs at `leaseTTL / 2` (every **12 hours** for the default `24h` lease) calling `RefreshLease()` (`Step_RefreshLease`) so healthy connected Endpoints continuously renew leases without service disruption.

### 2.2 Direct Peer-to-Peer WireGuard Data Plane (`endpoint`)

Implemented in `endpoint/` (daemon binary `/usr/bin/endpoint` on Alpine `rcn-os`):
- **WireGuard Cryptokey Routing (`endpoint/wireguard`)**: Reconciles the local `wg0` interface deterministically against the latest verified `KeyTable`. For every remote peer record, `AllowedIPs` is programmed to `{mgmt_ip/32} ∪ {client_ip/32 ...}`. Self-peer entries are filtered out. To scale cleanly on Raspberry Pi 3 / Zero 2 W hardware, `PersistentKeepalive` is enabled only where required (coordination/active peers), relying on WireGuard's on-demand lazy handshakes for idle mesh peers.
- **Key-Table Verifier & Fail-Closed Lease Watchdog (`endpoint/syncer`)**: Verifies `CRYPTO_SUITE_VERSION_V1` signatures, checks `min_suite_version`, enforces strictly monotonic `epoch > last_seen_epoch` persisted in `/data/user/endpoint.db`, and enforces fail-closed lease expiry (`now > expires_at_unix`). Upon lease expiry, the syncer prunes remote WireGuard peers and invokes `pqdaemon.PurgeAll()`.
- **Local Web Management UI, JSON API & OpenMetrics (`endpoint/controllers`)**: Listens on `:80` (`--listen`) serving HTML views (`/`, `/ip`, `/dns`, `/settings`), JSON APIs (`/api/v1/{health,status,peers,settings,nat}`), and Prometheus/OpenMetrics gauges at `/metrics`.
- **Resilience to Control-Plane Maintenance**: Because `coord` is absent from the data plane, already-synced peers continue exchanging direct P2P traffic uninterrupted during `coord` restarts or maintenance windows for up to the remaining `24h` lease duration.

### 2.3 Blind Encrypted WireGuard Relay Fallback (`relay`)

Implemented in `relay/` and `relay/cmd/relay`:
- **Why Needed**: STUN + UDP hole punching succeeds across full-cone and restricted-cone NATs, but fails when both peers sit behind symmetric NAT or ISP CGNAT.
- **Zero-Trust Blind Design**: The relay (`Deployment/relay-us-west` and regional siblings `Deployment/relay-us-east`, `Deployment/relay-eu` on Vultr VKE, exposed via `LoadBalancer` `Service` with `externalTrafficPolicy: Local` on UDP `51820` + embedded STUN on UDP `3478`) holds **zero subscriber private keys**, mounts only the public `ConfigMap/rcn-coord-pub` bundle, performs **zero WireGuard decryption**, and never inspects or modifies payload bytes.
- **Versioned Wire Protocol (`relay/protocol.go`)**:
  - 4-byte ASCII magic `RCNR`, fixed `Version = 1`, `Flags = 0`.
  - `MsgTypeRegister (1)` & `MsgTypeKeepalive (3)` (40 bytes): `Magic[4] | Version[1] | Type[1] | Flags[2] | SenderWGPub[32]`. Registers or refreshes the peer's source UDP `IP:port` mapping (bounded by `--peer-ttl` and `--max-peers`).
  - `MsgTypeForward (2)` (74-byte header + up to `4,096`-byte opaque payload): `... | ReceiverWGPub[32] | PayloadLen[2] | Payload[N]`. Supports both standard WireGuard MTU frames and 1,624-byte `pqdaemon` ML-KEM-1024 datagrams.
- **Optional Public-Key Allowlist (`relay.KeyTableFilter`)**: When started with `--coord-addr` and `--coord-pub-file`, the relay streams `WatchKeyTable`, verifies `CRYPTO_SUITE_VERSION_V1` signatures and lease expiration, and drops packets from or to non-enrolled/revoked public keys—preventing unauthorized bandwidth abuse while still holding zero secret material.

> **Operational Runbooks & Playbooks:** For Kubernetes (VKE) multi-region home-relay sharding (`PeerRecord.relay_region`, zero cross-relay trunking), Yellow/Orange/Red relay capacity thresholds, IPv6-first underlay rollout, and emergency drain procedures, see [NOC Operations Manual — Section 7 (Blind Relay Horizontal Scaling Plan)](OPERATIONS_MANUAL.md#7-blind-relay-horizontal-scaling-plan). For 3-node `go.etcd.io/raft/v3` `StatefulSet/coord` rolling upgrades and stale-backup `bump-epoch` recovery, see [Section 8](OPERATIONS_MANUAL.md#8-coordinator-rollouts-upgrades--multi-axis-versioning-plan). For fast-reference 2 AM on-call `kubectl` + `rcn-noc` checklists, see [NOC_PLAYBOOKS.md](NOC_PLAYBOOKS.md).

---

## 3. IP Addressing Plan & 1:1 NAT Model

RCN uses RFC 1918 `10.0.0.0/8` rather than Class E `240.0.0.0/4` because many vintage TCP/IP stacks (including classic Windows, MacTCP, and early UNIX stacks) reject or drop Class E routes. Numbering starts from the high end of `10.0.0.0/8` to minimize collisions with common `10.0.0.0/16` home and corporate LANs.

### 3.1 Formally Verified Subnet Partition

All three subnets are proved pairwise disjoint in `formal/Types.v` (`service_mgmt_disjoint`, `service_client_disjoint`, `mgmt_client_disjoint`) and enforced in `pkg/keytable/subnets.go`:

| Subnet / CIDR | Address Range | Capacity | Allocation Authority | Purpose |
| :--- | :--- | ---: | :--- | :--- |
| **`10.254.0.0/16`** | `10.254.0.0` – `10.254.255.255` | 65,536 | NOC static | Central RCN network services subnet (`is_service_ip`) |
| ↳ `10.254.254.254` | Single host (`rpc_server_ip`) | 1 | Fixed | Central RPC / `IPAllocation` / Coordination internal endpoint |
| ↳ `10.254.254.253` | Single host (`dns_server_ip`) | 1 | Fixed | Internal root DNS server (`i.retrocomp.network`) |
| **`10.253.0.0/16`** | `10.253.0.0` – `10.253.255.255` | 65,536 | NOC manual (`rcn-noc enroll`) | Per-Endpoint management IPs (`is_mgmt_ip`); 1 per enrolled Endpoint; never routed to retro client LANs |
| **`10.128.0.0/10`** | `10.128.0.0` – `10.191.255.255` | 4,194,304 | Dynamic via `IPAllocation` RPC | Dynamically allocated retro-client overlay IPs (`is_client_ip`), mapped 1:1 to subscriber LAN hosts |
| *Unallocated Reserve* | `10.192.0.0` – `10.252.255.255` | 3,997,696 | Reserved | Future expansion / buffer between client pool and management subnet |
| *Avoided Low Space* | `10.0.0.0/9` (`10.0.0.0`–`10.127.255.255`) | — | Never used by RCN | Avoids collisions with common residential/corporate `10.0.x.x` LANs |

> **Why `10.127.0.0/9` Was Retired:** `formal/Types.v` proves `design_pdf_cidr_misaligned` (`ipv4(10,127,0,0) mod 2^23 ≠ 0`) and `design_pdf_upper_slash9_overlaps_service` (`10.254.254.254` falls inside `10.128.0.0/9`). Adopting `10.128.0.0/10` guarantees CIDR alignment and strict isolation.

### 3.2 1:1 Bidirectional `nftables` NAT Model

Each subscriber Endpoint bridges its local retro LAN (`eth0`, e.g., `192.168.1.0/24`) to its allocated `10.128.0.0/10` client overlay IPs via deterministic, atomic 1:1 NAT rules rendered by `endpoint/nat/nat.go`:

- **Strict Bijection**: `nat.ValidateMappings` enforces that every `overlay_client_ip` lies in `10.128.0.0/10`, every `local_lan_ip` is a valid IPv4 address, and neither side contains duplicates.
- **Injection-Proof Rendering**: Table (`--nat-table`, default `rcn_nat`) and interface identifiers (`--wg-iface wg0`, `--lan-iface eth0`) are validated against `[a-zA-Z0-9_-]+` before rendering an atomic `nft -f -` script (`table ip rcn_nat` flushed and reloaded cleanly):
  - `chain prerouting` (`type nat hook prerouting priority dstnat`): rewrites incoming `wg0` traffic addressed to `<overlay_client_ip>` via `dnat to <local_lan_ip>`.
  - `chain postrouting` (`type nat hook postrouting priority srcnat`): rewrites outbound `lan -> wg0` traffic sourced from `<local_lan_ip>` via `snat to <overlay_client_ip>`.
- **Persistence**: Mappings are persisted in `/data/user/endpoint.db` under `nat.mappings_json`, serialized by `natMu` against concurrent API updates, and re-applied automatically on daemon startup.
- **Vintage Protocol Limitation (Embedded IPv4 Literals)**: Stateless 1:1 NAT transparently supports TCP, UDP, and ICMP, including Telnet, HTTP, Gopher, SSH, NNTP, SMTP, and **Passive FTP (`PASV`)**. Protocols that embed raw IPv4 literals inside application payloads (Active FTP `PORT`, IRC DCC, H.323) will embed the LAN IP unless an ALG rewrites them or the vintage host is configured in optional routed mode. Subscribers should prefer Passive FTP where supported.

---

## 4. Cryptography & Trust Model

RCN follows **WireGuard's versioned-suite philosophy**: cryptographic parameters are bound to immutable, numbered suite versions with **zero open cipher-suite negotiation**, eliminating downgrade and algorithm-confusion attacks. All cryptographic primitives in v2 rely strictly on the **Go 1.27.4 standard library** (`crypto/ecdsa`, `crypto/mldsa`, `crypto/mlkem`, `crypto/hkdf`, `crypto/sha256`, `crypto/sha512`) with **zero third-party cryptographic dependencies**.

### 4.1 Control-Plane Hybrid Post-Quantum Signing (`CRYPTO_SUITE_VERSION_V1`)

Defined in `librcn-api/coord.proto` and implemented in `pkg/keytable/crypto.go`:

- **Mandatory Hybrid Suite (`CRYPTO_SUITE_VERSION_V1 = 1`)**:
  1. **Classical**: **ECDSA over NIST P-384 with SHA-384** (`SIGNATURE_ALGORITHM_ECDSA_P384_SHA384`, FIPS 186-5), signing the domain-separated digest `SHA-384("rcn-keytable-v1\x00" || canonical_payload)`.
  2. **Post-Quantum**: **ML-DSA-65** (`SIGNATURE_ALGORITHM_ML_DSA_65`, FIPS 204), signing `canonical_payload` with FIPS 204 context `"rcn-keytable-v1"`.
  - **Ed25519 is explicitly excluded** from `coord.proto` and rejected by the verifier.
  - **`SLH-DSA-SHA2-128s` (FIPS 205)** is reserved as `SIGNATURE_ALGORITHM_SLH_DSA_SHA2_128S = 3` for future suite versions (`CRYPTO_SUITE_VERSION_V2`) and offline root recovery keys.
- **Fail-Closed Verification Pipeline (`Verifier.VerifySignedKeyTable`)**:
  1. Rejects nil envelopes or any `SignedKeyTable.suite_version < min_suite_version` (default floor `CRYPTO_SUITE_VERSION_V1`).
  2. Requires **exact cardinality of 2 signatures**: one `ECDSA_P384_SHA384` and one `ML_DSA_65`, both referencing the **same non-empty `key_id`** present in the Endpoint's pinned read-only trust bundle (`--coord-pub-file`).
  3. Verifies **both** signatures over the deterministic protobuf bytes `SignedKeyTable.canonical_payload`.
  4. Unmarshals `KeyTable` and verifies `KeyTable.suite_version == SignedKeyTable.suite_version` (cryptographic anti-downgrade binding).
  5. Enforces **strict epoch monotonicity**: `KeyTable.epoch > last_seen_epoch` (persisted in SQLite `syncer.last_seen_epoch` to prevent rollback across reboots).
  6. Enforces **fail-closed lease validity**: `now.Unix() <= KeyTable.expires_at_unix` (default `LEASE_TTL = 24h`). If an Endpoint is partitioned past `expires_at_unix`, it tears down non-coordination WireGuard peers and purges all PQ PSKs until it receives a newly signed, unexpired `KeyTable`.
  7. Validates every `WF_KeyTable` structural invariant (`pkg/keytable/validate.go`): valid subnets, unique `node_id`, unique `wg_public_key`, globally disjoint `AllowedIPs`, valid Option A ML-KEM commitment bindings, and globally unique ML-KEM public keys.

> **Suite & Protocol Versioning:** For the 4-phase `CRYPTO_SUITE_VERSION_V1` → `V2` anti-downgrade cutover, `key_id` overlap rotation + `coord-recovery-v1` safe-deposit-box recovery, Protobuf/`RCNP`/`RCNR` wire evolution, and SQLite schema migration rules, see [NOC Operations Manual — Section 8.4 (4-Axis Versioning Policy)](OPERATIONS_MANUAL.md#84-4-axis-versioning-policy-wireguard-style-immutable-suites).

### 4.2 Option A Data-Plane Post-Quantum Hardening (`pkg/pqpsk` + `endpoint/pqdaemon`)

WireGuard's Noise_IKpsk2 handshake provides classical X25519 forward secrecy, which is vulnerable to future **harvest-now, decrypt-later (HNDL)** attacks by a cryptographically relevant quantum computer unless mixed with a post-quantum 256-bit `PresharedKey`. Because an ML-KEM-1024 encapsulation key is **1,568 bytes**—far too large to transcribe onto physical NOC carbon-paper enrollment forms—RCN implements **Option A (Out-of-Band Commitment + Live Pairwise Rotation)**:

1. **First-Boot Key Generation**: On initial startup, `endpoint` generates and persists a Curve25519 WireGuard keypair and a 64-byte FIPS 203 ML-KEM-1024 seed (`mlkem.GenerateKey1024`). The web dashboard displays both:
   - **44-character base64 WireGuard Public Key** (32 bytes)
   - **44-character base64 ML-KEM-1024 Fingerprint** = `Base64(SHA-256(mlkem_encapsulation_key))` (32 bytes)
2. **In-Person Commitment Enrollment**: At the in-person NOC meeting, both 44-character strings are recorded on the duplicate carbon-paper form and enrolled via `rcn-noc enroll --wg-pubkey-b64 ... --mlkem-sha256-b64 ...` (or later via `rcn-noc set-mlkem-commit`).
3. **Authenticated Online Key Registration (`Coordination.RegisterMLKEMKey`)**: When the Endpoint comes online, it uploads its full 1,568-byte `mlkem_public_key`. The `coord` server accepts it **if and only if**:
   - The peer has a pre-recorded non-zero `mlkem_pubkey_sha256` commitment;
   - `SHA-256(mlkem_public_key) == mlkem_pubkey_sha256` in constant time (`pqpsk.VerifyCommitment`);
   - The ML-KEM key is not already registered to any other peer (`mlkem_keys_globally_unique`).
4. **Live Peer-to-Peer ML-KEM-1024 PSK Rotation (`endpoint/pqdaemon`)**:
   - Listens on UDP `51821` (`--pq-listen`, default rotation interval `--pq-rotate-interval 2m`, pending handshake TTL `30s`).
   - Exchanges fixed-size **1,624-byte** datagrams:
     `Magic("RCNP")[4] | Version(1)[1] | Type(Init=1|Resp=2)[1] | Flags(0)[2] | Epoch[8] | SessionID[8] | SenderWGPub[32] | MLKEM1024Ciphertext[1568]`.
   - Deterministic tie-breaking: the peer with lexicographically smaller WireGuard public key (`bytes.Compare(selfWGPub, peerWGPub) < 0`) initiates; the peer responds with a reverse encapsulation so both sides contribute fresh ML-KEM-1024 randomness (2-message mutual KEM).
   - Both peers canonically order identities `(lowID, highID)` by WireGuard public key and derive the identical 32-byte WireGuard `PresharedKey` via **HKDF-SHA-384** (`pkg/pqpsk/pqpsk.go`):
     - `IKM = ss_low_to_high || ss_high_to_low` (64 bytes)
     - `Info = "rcn-wg-psk-v1\x00" || wgLow || wgHigh || commitLow || commitHigh || bigEndian64(epoch)`
   - Single-use pending sessions prevent replay; peer revocation, commitment change, or KeyTable lease expiry immediately zeroes and deletes PSKs (`PurgeAll()`).

### 4.3 Node Authentication (`coord/auth`)

Mutating `Coordination` RPCs (`UpdateUnderlay`, `RotateKey`, `RegisterMLKEMKey`) and all `IPAllocation` RPCs (`Request`, `Release`, `GetAll`) authenticate the calling Endpoint via `--auth-mode`:

| Mode | Implementation | Mechanism & Security Precondition |
| :--- | :--- | :--- |
| **`wg-ip`** *(default)* | `WireGuardIPAuthenticator` | Inspects the gRPC peer IPv4 address, verifies it lies in `10.253.0.0/16`, and resolves the unique active `PeerRecord` owning that management IP. Mathematically sound when `coord` listens on `wg0` (`10.254.254.254`) under `WF_KeyTable` (`formal/KeyTable.v`: `mgmt_ip_authenticates_node`). |
| **`mtls`** | `MTLSAuthenticator` | Enforces **TLS 1.3** (`tls.RequireAndVerifyClientCert`) signed by `--tls-client-ca` (ECDSA P-384 CA via `auth.GenerateCA`), extracting the canonical positive `node_id` from SPIFFE URI SAN `spiffe://retrocomp.network/node/<node_id>` and/or CommonName `node-<node_id>` (rejecting disagreements), and verifying the node is active and non-revoked in the store. |
| **`wg-ip-or-mtls`** | `ChainedAuthenticator` | Uses `tls.VerifyClientCertIfGiven`; attempts `MTLSAuthenticator` first, falling back to `WireGuardIPAuthenticator`, failing closed with `codes.Unauthenticated` if neither succeeds. Ideal for zero-downtime migration from `wg-ip` to strict `mtls`. |

---

## 5. Dynamic IP Allocation & Exponential TTL Lifecycle

Every vintage client machine—even a client-only Windows 98 PC—requires an overlay client IP from `10.128.0.0/10` to participate cleanly on the flat overlay. Allocations are **revocable leases**, never permanent property, governed by two controls:

1. **Per-Subscriber Hard Quota**: Enforced by `coord/server/ipalloc.go` (`DefaultMaxAllocationsPerNode = 16`, configurable via `--max-ips-per-node`). Prevents IP hoarding even if a compromised Endpoint were to spoof self-reported liveness metrics.
2. **6-Bucket Exponential TTL State Machine** (`formal/AllocationTTL.v`, `pkg/keytable/ttl.go`):

| Bucket Index | 0 | 1 | 2 | 3 | 4 | 5 (`MaxTTLBucketIdx`) |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: |
| **TTL Duration (Days)** | **2** | **7** | **20** | **54** | **148** | **365** |

At the end of each TTL period, health is evaluated using exact integer arithmetic (`PeriodHealthy`, avoiding floating-point and division-by-zero edge cases when `pings_total == 0`):

`period_healthy(pkt_count, pings_ok, pings_total) ↔ (pkt_count ≥ 1) ∧ (pings_total ≥ 1) ∧ (pings_total ≤ 2 × pings_ok)`

- **Healthy Period**: Promotes to `min(idx + 1, 5)` (saturating at `365` days).
- **Unhealthy Period**: Demotes `idx + 1 -> idx`, or **deallocates (`None`)** from bucket `0` (`2` days).

### Reconciling the 596-Day Worst-Case Reclamation vs. 30-Day Neglect Policy

`formal/AllocationTTL.v` proves `ttl_max_reclamation_days`: an idle IP starting at bucket `5` (`365` days) takes **exactly 596 days** (365 + 148 + 54 + 20 + 7 + 2) of consecutive unhealthy periods to step down to deallocation on its own. Meanwhile, RCN's operational neglect policy removes an Endpoint that fails to respond for **30 days**.

To prevent orphaned allocations from lingering up to 1.63 years after an Endpoint disappears, `coord/store/sqlite.go` enforces `ON DELETE CASCADE` on `allocations(node_id)` referencing `peers(node_id)`: **revoking or 30-day-suspending an Endpoint immediately releases all of its child `10.128.0.0/10` client IPs in the same atomic epoch transition**.

---

## 6. Split-Horizon DNS Hierarchy

RCN operates a split-horizon namespace rooted at `retrocomp.network` so internal overlay hostnames never collide with public TLDs:

| Zone / Record | Visibility | Authoritative Host | Purpose |
| :--- | :--- | :--- | :--- |
| `retrocomp.network` | Public | Public DNS | Project website, announcements, downloads |
| `coord.retrocomp.network` | Public | Public DNS → `Service/coord` (`StatefulSet/coord` on VKE) | Public control-plane endpoint (gRPC TLS `:9443`, STUN `:3478`) |
| `*.relay.retrocomp.network` | Public | Public DNS → `Service/relay-*` (`Deployment/relay-*` on VKE) | Regional blind encrypted WireGuard relays (`:51820`, STUN `:3478`) |
| `i.retrocomp.network` | Internal Overlay Only | `10.254.254.253` | Root of the private RCN overlay namespace |
| `svc.i.retrocomp.network` | Internal Overlay Only | `10.254.254.253` | Core network services (`ns.svc.i.retrocomp.network` → `10.254.254.253`, `mgmt.svc.i.retrocomp.network` → `10.254.254.254`) |
| `user.i.retrocomp.network` | Internal Overlay Only | `10.254.254.253` | Parent zone for all subscriber subdomains |
| `$USER.user.i.retrocomp.network` | Internal Overlay Only | Delegated / Central-backed | Per-subscriber hostnames (e.g., `crystaldragon.jtgans.user.i.retrocomp.network`) |

**Resolver Search & Short Names**: Endpoints configure client search domains in order: `$USER.user.i.retrocomp.network` first, then `user.i.retrocomp.network`, with `ndots:2`. This lets subscribers connect using ergonomic short names such as `crystaldragon.jtgans` (resolving to `crystaldragon.jtgans.user.i.retrocomp.network`) or bare hostnames on their own LAN (`vax1`).

**Offline Endpoint Mitigation (Fast `SERVFAIL` / Central Authoritative Backing)**: In the draft design, delegating `$USER.user.i.retrocomp.network` directly to a local BIND9 instance on a subscriber's Raspberry Pi caused multi-second resolver stalls whenever a subscriber powered off their Pi. In v2, the root internal DNS server (`10.254.254.253`) enforces short negative/delegation timeouts yielding **fast `SERVFAIL`** for unreachable delegated Endpoints, with the roadmap moving subscriber records to authenticated Endpoint-pushed updates served authoritatively from `10.254.254.253` while the Pi runs a lightweight local caching stub.

---

## 7. Formal Verification & Verification/Fuzzing Pyramid

RCN combines machine-checked theorem proving with multi-layered automated testing so the Go implementation matches the mathematical specification under active network and cryptographic adversaries:

```
                      /\
                     /  \       Layer 5: Rocq 9.3.0 Formal Proofs
                    / 39 \      (formal/: 39 zero-axiom theorems, Corelib only)
                   /------\
                  /  AFL++ \    Layer 4: Coverage-Guided Native Fuzzing
                 / 3 Harns  \   (fuzz/afl/: fuzz-validate, fuzz-verify, fuzz-keyfile)
                /------------\
               / Go Native    \ Layer 3: 10 Native Go Fuzz Targets
              / 10 Fuzz Tests  \ (keytable, pqpsk, stun, nat, pqdaemon, relay)
             /------------------\
            / Time-Seeded Gen.   \ Layer 2: 5 Generative Invariant Suites
           / Invariant Testing    \ (keytable, store, server, syncer, mockmesh)
          /------------------------\
         /  Go -race Unit & Mock    \ Layer 1: Deterministic & Adversarial Tests
        /   Mesh Functional Tests    \ (bazel test --features=race //...)
       /______________________________\
```

### 7.1 Machine-Checked Rocq 9.3.0 Formal Proofs (`formal/`)

Compiled and kernel-checked (`cd formal && make verify`) with **zero axioms** (`Closed under the global context` for all **39 theorems** across 22 small-step operational transitions):

- **`formal/Types.v` (7 theorems)**: `service_mgmt_disjoint`, `service_client_disjoint`, `mgmt_client_disjoint`, `rpc_is_service`, `dns_is_service`, `design_pdf_cidr_misaligned`, `design_pdf_upper_slash9_overlaps_service`.
- **`formal/KeyTable.v` (7 theorems)**: `LEASE_TTL_pos`, `peer_owns_ipb_iff`, `lookup_by_node_complete`, `lookup_by_key_complete`, `lookup_by_ip_complete`, `cryptokey_routing_unique_owner`, `mgmt_ip_authenticates_node`.
- **`formal/AllocationTTL.v` (7 theorems)**: `bucket_days_bounds`, `bucket_days_strictly_increasing`, `ttl_step_preserves_bounds`, `ttl_healthy_monotone`, `ttl_healthy_saturates_at_365`, `ttl_unhealthy_dealloc_bound`, `ttl_max_reclamation_days` (596 days).
- **`formal/Proofs.v` (18 theorems)**: `reachable_server_wf`, `reachable_nodes_authentic_and_wf`, `node_epoch_monotone_step`, `node_epoch_monotone`, `clock_monotone_step`, `clock_monotone`, `no_central_data_transit`, `no_central_data_termination`, `delivered_packet_source_authenticated`, `outsider_cannot_deliver`, `revocation_enforced_after_sync`, `bounded_revocation_under_partition`, `direct_p2p_connectivity`, `relayed_p2p_connectivity`, `key_table_convergence_step`, `lease_refresh_restores_sync`, `mlkem_registration_preserves_commitment`, `mlkem_keys_globally_unique`.

### 7.2 Automated Race, Generative & Fuzzing Verification

- **Race-Detected Unit & Functional Mesh Tests (`bazel test //...)`**: Full coverage across `pkg/keytable`, `pkg/pqpsk`, `coord/{auth,store,server,stun,cmd/*}`, `endpoint/{controllers,db,nat,pqdaemon,syncer,updater,wireguard}`, `relay`, and `testing/mockmesh` (in-process adversarial mesh simulator + `endpoint/functional_test.go`).
- **5 Time-Seeded Generative Property Suites**: `pkg/keytable/generative_test.go`, `coord/store/generative_test.go`, `coord/server/generative_test.go`, `endpoint/syncer/generative_test.go`, and `testing/mockmesh/generative_test.go` execute randomized sequences of enrollments, allocations, rotations, revocations, partitions, clock advances, and malformed injections checking every `SysInv` invariant after every step.
- **10 Native Go Fuzz Targets (`go test -fuzz`)**:
  - `pkg/keytable`: `FuzzValidateKeyTable`, `FuzzVerifySignedKeyTable`, `FuzzTTLStep`, `FuzzLoadSignerV1`, `FuzzLoadPublicKeyV1`
  - `pkg/pqpsk`: `FuzzPQPSKExchange`
  - `coord/stun`: `FuzzSTUNParse`
  - `endpoint/nat`: `FuzzRenderNFTables`
  - `endpoint/pqdaemon`: `FuzzParsePQMessage`
  - `relay`: `FuzzParseRelayFrame`
- **3 AFL++ (`afl-fuzz++5.03c`) Persistent-Mode Harnesses (`fuzz/afl/`)**: `fuzz-validate`, `fuzz-verify`, and `fuzz-keyfile` instrument Go basic blocks (`-tags=libfuzzer`) under a C `LLVM-PCGUARD` forkserver driver (`__AFL_LOOP(1000)`) converting any invariant violation into `SIGABRT`.
