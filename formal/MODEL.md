# Retrocomp Network (RCN) — Formal Mathematical Model & Verification

This document specifies the mathematical model of the **Retrocomp Network (RCN)** distributed public-key overlay network, formalized and machine-checked in **Rocq 9.3.0** (`Corelib` only, **zero axioms**, zero external library dependencies) under `formal/`.

All symbol names, state records, operational transitions, and theorem identifiers below correspond verbatim to the compiled modules:

| Module | File | Role |
| :--- | :--- | :--- |
| `RCN.Types` | `formal/Types.v` | Core identifier domains (including `MLKEMPubKey` & `MLKEMCommit`), IPv4 arithmetic, RFC1918 `10.0.0.0/8` subnet partition, CIDR bug proofs |
| `RCN.KeyTable` | `formal/KeyTable.v` | Peer records (with Option A ML-KEM commitment & key fields), time-leased versioned key tables (`LEASE_TTL := 24`), incremental `KeyTableDelta` / `apply_delta` / `DeltaValidFor`, well-formedness (`WF_KeyTable commit_fn`), cryptokey routing lookups |
| `RCN.AllocationTTL` | `formal/AllocationTTL.v` | Dynamic client IP exponential TTL state machine and reclamation bounds |
| `RCN.DistributedNetwork` | `formal/DistributedNetwork.v` | Asynchronous distributed state space (discrete clock + full snapshots + signed incremental deltas `DeltaMsg`/`net_deltas` + direct P2P + blind relay + Option A ML-KEM commitment binding) and 26-rule small-step operational semantics |
| `RCN.Proofs` | `formal/Proofs.v` | Global inductive invariant (`SysInv commit_fn`) and 20 distributed safety, security, Option A ML-KEM binding, lease-bounded revocation, incremental delta sync, and connectivity theorems |
| `RCN.CRDT` | `formal/CRDT.v` | State-based join-semilattice CRDTs: `RevocationGSet` (immediate out-of-band cutoff), `LocatorLWWMap` (STUN/NAT underlay churn orthogonality), and `LivenessMaxReg` (no false neglect revocations) |
| `RCN.MerkleGossip` | `formal/MerkleGossip.v` | Binary Merkle trees over `PeerRecord` leaves and anti-entropy `IHAVE`/`IWANT` reconciliation soundness under explicit `HashInjective` (zero axioms) |
| `RCN.RaftCoord` | `formal/RaftCoord.v` | Multi-node Raft consensus for split `coord` clusters: constructive pigeonhole `quorum_intersection`, Election Safety, small-step Log Matching, committed entry uniqueness, and linearizable `KeyTable` State Machine Safety |
| `RCN.CoordFailure` | `formal/CoordFailure.v` | Coordinator crash/outage semantics (`CoordDownStep`/`CoordDownSteps`), lease-window P2P survival (`DirectP2P` & `BlindRelay`), deterministic fail-closed expiry, coordinated recovery, stale-backup rollback lockout & epoch-bump recovery, and out-of-band `RevocationGSet` enforcement during outage |
| `RCN.EndpointFailure` | `formal/EndpointFailure.v` | Endpoint failure modes: crash/offline isolation (`NodeOfflineStep`/`NodeOfflineSteps`), durable anti-rollback across reboots (`reboot_node`), Raspberry Pi no-RTC clock-skew bypass diagnosis & dual-clock monotonic lease remedy (`lease_valid_dual`), SD card loss revoke+reenroll safety, and bounded Byzantine/compromised endpoint blast radius (`AdversaryAction`) |
| `RCN.ABUpdateCrashSafety` | `formal/ABUpdateCrashSafety.v` | Exact `raspi-alpine` U-Boot `uboot.dat` CRC32 + `BOOT_LIMIT := 2` A/B rootfs OTA state machine (`ABStep`/`ABSteps`) and crash-safe immutable read-only lowerdir rootfs + persisted `/data` ext4 (`data=journal,commit=1`) + SQLite `DELETE`/`synchronous=FULL` rollback journal + volatile `tmpfs` power-pull model (`FSStep`/`FSSteps`) |
| `RCN.Verify` | `formal/Verify.v` | `Print Assumptions` audit over all 90 exported theorems across all 12 modules |

---

## 1. System Overview & Architecture

RCN is a **distributed public-key overlay network** separated cleanly into two planes:

1. **Control Plane (Central Coordination & Key-Distribution Server):**
   - Acts as the sole authority for subscriber enrollment, WireGuard public-key registration, key rotation, revocation, RFC1918 overlay IP allocation, and peer underlay endpoint (`IP:port`) discovery.
   - Publishes **cryptographically signed, monotonically versioned, time-leased key tables** `T = (e, t_issued, t_expires, R)` and **signed incremental deltas** (`KeyTableDelta` bound to their authoritative target table via `full_table_sha384`) onto an untrusted, asynchronous control network, where every freshly minted table carries a fixed lease duration `LEASE_TTL := 24` and fails closed once `sys_time > kt_expires_at`.
   - **Never forwards or terminates subscriber data-plane packets.**

2. **Data Plane (Direct Peer-to-Peer WireGuard Endpoint Mesh + Untrusted Blind Relay Fallback):**
   - Each enrolled Endpoint synchronizes its local WireGuard peer table either from authentic, unexpired full control-plane snapshots (`Step_NodeSync`) or from authentic, unexpired signed incremental deltas (`Step_NodeSyncDelta`) whose epoch strictly exceeds its local high-water mark (`nd_max_epoch`) and whose resulting table matches the signed target digest (`full_table_sha384`).
   - Endpoints exchange encrypted traffic **directly peer-to-peer** (`DirectP2P`) over the underlay network using WireGuard **cryptokey routing**: every incoming and outgoing packet is bound to a unique peer public key and its `AllowedIPs` list (`pr_mgmt_ip :: pr_client_ips`).
   - When symmetric NAT or ISP CGNAT blocks direct UDP hole punching, Endpoints can route opaque, end-to-end encrypted WireGuard packets through a **DERP-style untrusted blind relay** (`BlindRelay`). The blind relay holds no registered node keys, never terminates WireGuard encryption, and never mutates central server state.
   - There are **no** centralized Ingress routers or BIRD Core transit routers in the data path.

---

## 2. Formal State Space

### 2.1 Core Domains & Overlay IPv4 Addressing (`Types.v`)

The formalization models six discrete identifier domains as natural numbers (`ℕ`):

| Symbol | Rocq Type | Meaning |
| :--- | :--- | :--- |
| `N` | `NodeId := nat` | Unique subscriber Endpoint identifier |
| `K` | `PubKey := nat` | WireGuard static public key |
| `U` | `UnderlayAddr := nat` | Public internet underlay transport address (`IP:port`) |
| `I` | `OverlayIP := nat` | 32-bit IPv4 overlay address, encoded via `ipv4 a b c d` |
| `M` | `MLKEMPubKey := nat` | Full 1,568-byte ML-KEM-1024 encapsulation key (Option A) |
| `H` | `MLKEMCommit := nat` | Short cryptographic commitment hash enrolled in person at the NOC (Option A) |

Dotted-quad IPv4 addresses are mapped to `ℕ` by:

```text
ipv4(a, b, c, d) = a × 2^24 + b × 2^16 + c × 2^8 + d = 16777216a + 65536b + 256c + d
```

#### Corrected RFC1918 `10.0.0.0/8` Subnet Partition

The overlay address space is partitioned into three pairwise-disjoint subnets:

| Set | Rocq Predicate | CIDR Block | Address Range | Purpose |
| :--- | :--- | :--- | :--- | :--- |
| `I_svc` | `is_service_ip ip` | `10.254.0.0/16` | `[10.254.0.0, 10.255.0.0)` | Central network services (RPC, DNS, metrics) |
| `I_mgmt` | `is_mgmt_ip ip` | `10.253.0.0/16` | `[10.253.0.0, 10.254.0.0)` | Per-Endpoint management IPs (1 per enrolled node) |
| `I_cli` | `is_client_ip ip` | `10.128.0.0/10` | `[10.128.0.0, 10.192.0.0)` | Dynamically allocated retro-client overlay IPs (4,194,304 addresses) |

Two well-known service endpoints are distinguished in `Types.v` and proved to lie in `I_svc`:
- `rpc_server_ip := ipv4 10 254 254 254` (`10.254.254.254`)
- `dns_server_ip := ipv4 10 254 254 253` (`10.254.254.253`)

#### Formal Diagnosis of the `design.pdf` CIDR Bug

The draft `design.pdf` proposes `10.127.0.0/9` (and implicitly the upper `/9`, `10.128.0.0/9`) for client overlay allocations. `Types.v` proves two mathematical defects in that specification:

1. **Prefix Misalignment (`design_pdf_cidr_misaligned`):** A `/9` block has size `2^23 = 8,388,608`. Because
   ```text
   ipv4(10, 127, 0, 0) = 20 × 8,388,608 + 127 × 65,536,
   ```
   we have `ipv4(10, 127, 0, 0) mod 8,388,608 = 127 × 65,536 ≠ 0`. Thus `10.127.0.0/9` is not a valid CIDR network boundary (its true `/9` base is `10.0.0.0/9`, which collides with common home/corporate `10.0.0.0/8` LANs).
2. **Subnet Collision (`design_pdf_upper_slash9_overlaps_service`):** Shifting up to the aligned upper `/9`, `10.128.0.0/9` (`[10.128.0.0, 11.0.0.0)`), swallows both the management subnet `10.253.0.0/16` and the service subnet `10.254.0.0/16`—in particular, `rpc_server_ip` (`10.254.254.254`) falls inside `10.128.0.0/9` while also satisfying `is_service_ip`.

Replacing the client pool with **`10.128.0.0/10`** (`10.128.0.0`–`10.191.255.255`) yields an aligned CIDR block with > 4.19M client IPs, zero overlap with `I_mgmt` or `I_svc`, and zero overlap with low `10.0.0.0/10` LANs.

---

### 2.2 Peer Records, Time-Leased Versioned Key Tables & Cryptokey Routing (`KeyTable.v`)

A peer entry (`PeerRecord`) binds an Endpoint's identity, WireGuard public key, overlay addresses, underlay locator, and optional Option A post-quantum ML-KEM-1024 commitment and registered encapsulation key:

```text
r = (pr_node, pr_pubkey, pr_mgmt_ip, pr_client_ips, pr_underlay, pr_mlkem_commit, pr_mlkem_key)
  ∈ N × K × I × List(I) × U × Option(H) × Option(M)
```

where:
- `pr_mlkem_commit : option MLKEMCommit` stores the short commitment hash enrolled in person on NOC carbon paper (or recorded later by the NOC via `Step_SetMLKEMCommitment`).
- `pr_mlkem_key : option MLKEMPubKey` stores the full 1,568-byte ML-KEM-1024 encapsulation key registered online once verified against `pr_mlkem_commit` (`Step_RegisterMLKEMKey`).

To keep the formalization **100% axiom-free**, commitment verification is universally parameterized over an arbitrary hash/commitment function `commit_fn : MLKEMPubKey -> MLKEMCommit`—so all proofs hold simultaneously for **every** commitment function `H` (including SHA-256).

The WireGuard `AllowedIPs` set of record `r` is:

```text
peer_allowed_ips(r) = r.pr_mgmt_ip :: r.pr_client_ips
```

with ownership proposition `peer_owns_ip r ip := In ip (peer_allowed_ips r)` and computable boolean decision procedure `peer_owns_ipb r ip`.

To bound revocation latency even under complete network partition, every server-signed key table carries an explicit fail-closed lease duration:

```text
LEASE_TTL := 24   (e.g., 24 discrete hours; proved positive via LEASE_TTL_pos : 0 < LEASE_TTL)
```

A versioned, time-leased key table (`KeyTable`) is a 4-tuple:

```text
T = (kt_epoch, kt_issued_at, kt_expires_at, kt_entries) = (e, t_issued, t_expires, R)
  ∈ ℕ × ℕ × ℕ × List(PeerRecord)
```

Every table minted by the coordination server at global clock time `t = sys_time` sets `kt_issued_at := t` and `kt_expires_at := t + LEASE_TTL`. Nodes enforce fail-closed lease checks (`sys_time <= kt_expires_at`) on synchronization, sending, and receiving.

#### Well-Formedness Predicates

1. **Record Well-Formedness (`WF_PeerRecord commit_fn r`):**
   - `r.pr_mgmt_ip ∈ I_mgmt`,
   - `∀ ip ∈ r.pr_client_ips, ip ∈ I_cli`,
   - `NoDup(r.pr_client_ips)`, and
   - **Option A ML-KEM Commitment Binding:**
     ```coq
     match r.(pr_mlkem_key), r.(pr_mlkem_commit) with
     | Some mk, Some h => commit_fn mk = h
     | Some _, None => False
     | None, _ => True
     end
     ```
     An uncommitted (`pr_mlkem_commit = None`) or mismatched (`commit_fn mk <> h`) ML-KEM key is never well-formed (`WF_PeerRecord_mlkem_commit`).

   Because `I_mgmt ∩ I_cli = ∅`, `WF_PeerRecord` implies `NoDup(peer_allowed_ips(r))` (`WF_PeerRecord_allowed_NoDup`) and that the *only* management IP owned by `r` is `r.pr_mgmt_ip` (`WF_PeerRecord_mgmt_ip_only`).

2. **Table Well-Formedness (`WF_KeyTable commit_fn T`):**
   - Every `r ∈ T.kt_entries` satisfies `WF_PeerRecord commit_fn r`;
   - `NoDup(map pr_node T.kt_entries)` (unique `NodeId`);
   - `NoDup(map pr_pubkey T.kt_entries)` (unique `PubKey`);
   - **Global `AllowedIPs` Disjointness:**
     ```text
     ∀ r1, r2 ∈ T.kt_entries, ∀ ip ∈ I,
       peer_owns_ip(r1, ip) ∧ peer_owns_ip(r2, ip) → r1 = r2
     ```
   - **Global ML-KEM Public Key Uniqueness:**
     ```text
     ∀ r1, r2 ∈ T.kt_entries, ∀ mk ∈ M,
       r1.pr_mlkem_key = Some mk ∧ r2.pr_mlkem_key = Some mk → r1 = r2
     ```

Under `WF_KeyTable commit_fn T`, the three lookup functions—`lookup_by_node`, `lookup_by_key`, and `lookup_by_ip`—are both **sound** and **complete**, forming a well-defined cryptokey-routing correspondence between `(NodeId, PubKey)` and disjoint sets of overlay IPs. In particular, any management IP uniquely identifies the owning peer record, its `NodeId`, and its `PubKey` (`mgmt_ip_authenticates_node`).

#### Incremental Signed Key Table Deltas (`KeyTableDelta`, `apply_delta`, `DeltaValidFor`)

To avoid re-transmitting the entire peer table on every control-plane update, `KeyTable.v` formalizes incremental deltas:

```coq
Record KeyTableDelta := {
  kd_base_epoch : nat;
  kd_new_epoch : nat;
  kd_issued_at : nat;
  kd_expires_at : nat;
  kd_upserts : list PeerRecord;
  kd_removals : list NodeId;
}.
```

Pure delta application `apply_delta (base : KeyTable) (d : KeyTableDelta) : KeyTable` removes all nodes listed in `kd_removals` from `base.(kt_entries)` (`remove_nodes_from_list`), replaces existing records or appends new records from `kd_upserts` (`upsert_peers` / `upsert_peer`), and updates `kt_epoch := d.(kd_new_epoch)`, `kt_issued_at := d.(kd_issued_at)`, and `kt_expires_at := d.(kd_expires_at)`.

A delta `d` is valid between authentic tables `base` and `next` (`DeltaValidFor commit_fn base next d`) iff:

```text
d.kd_base_epoch = base.kt_epoch
  ∧ base.kt_epoch < d.kd_new_epoch
  ∧ apply_delta(base, d) = next
  ∧ WF_KeyTable(commit_fn, next)
```

directly modeling the Go verifier's cryptographic `full_table_sha384` + `ValidateKeyTable` checks.

---

### 2.3 Dynamic Allocation Exponential TTL State Machine (`AllocationTTL.v`)

Client overlay IPs are leased using a 6-bucket exponential TTL schedule (`ttl_buckets`):

| Bucket Index `idx` | 0 | 1 | 2 | 3 | 4 | 5 (`max_bucket_idx`) |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: |
| **`bucket_days idx`** | `2` | `7` | `20` | `54` | `148` | `365` |

At the end of each TTL period, an allocation's health is evaluated from packet and ping telemetry (`period_healthy`):

```text
period_healthy(pkt_count, pings_ok, pings_total)
  ↔ (pkt_count ≥ 1) ∧ (pings_total ≥ 1) ∧ (pings_total ≤ 2 × pings_ok)
```

Notice the explicit guard `1 <=? pings_total` (eliminating division-by-zero when no pings were sent) and exact integer arithmetic (`pings_total <= 2 * pings_ok`, equivalent to ≥ 50% ping response rate).

The single-period transition function `ttl_step : nat -> bool -> option nat` is:

```text
ttl_step(i, true)      = Some(min(i + 1, 5))
ttl_step(0, false)     = None
ttl_step(i + 1, false) = Some(i)
```

Iterated unhealthy decay (`ttl_decay_steps`) and cumulative reclamation duration (`ttl_reclamation_days`) yield two exact bounds:
- **Maximum Demotion Steps:** From any valid bucket `i ≤ 5`, `i + 1 ≤ 6` consecutive unhealthy periods guarantee deallocation (`None`).
- **Worst-Case Reclamation Horizon:** From the maximum bucket (`idx = 5`), consecutive demotions require:
  ```text
  ttl_reclamation_days(5) = 365 + 148 + 54 + 20 + 7 + 2 = 596 days (≈ 1.63 years)
  ```

---

### 2.4 Global Distributed State (`DistributedNetwork.v`)

Data-plane transit modes are modeled by an explicit algebraic type:

```coq
Inductive TransitMode : Type :=
| DirectP2P
| BlindRelay.
```

The global system state `SysState` is a 7-tuple `Σ = (t, S, M, C, Δ, D, B)`:

1. **Global Discrete Clock `t` (`sys_time : nat`):**
   - Monotonically increasing discrete time (advanced by `Step_Tick`), used to timestamp issued leases (`kt_issued_at`, `kt_expires_at`) and key revocations (`t_rev`), and to enforce fail-closed lease expiry on Endpoints.

2. **Central Server State `S` (`ServerState`):**
   - `srv_epoch : nat` — Current strictly monotonic table version counter.
   - `srv_table : KeyTable` — Current authoritative key table (with `kt_epoch = srv_epoch`).
   - `srv_revoked : list (PubKey * nat * nat)` — Append-only revocation log recording `(pk, e_rev, t_rev)` whenever a key is revoked or rotated away at epoch `e_rev` and clock time `t_rev`.
   - `srv_ever_keys : list PubKey` — Append-only registry of every public key ever admitted by the server (prevents key reuse after revocation/rotation).
   - `srv_history : list KeyTable` — Ghost history of every authentic key table ever minted by the server.

3. **Node State Map `M : N ⇀ NodeState` (`nodes : NodeId -> option NodeState`):**
   Each enrolled node `u` maintains:
   - `nd_id : NodeId` — Node identifier.
   - `nd_pubkey : PubKey` — Current active WireGuard public key held by the node.
   - `nd_local_table : KeyTable` — Currently installed WireGuard peer table.
   - `nd_max_epoch : nat` — Monotonic high-water mark of accepted key-table epochs.
   - `nd_delivered : list DataPacket` — History of data packets accepted and delivered by the node's WireGuard layer.

4. **Asynchronous Control Network Pool `C` (`net_ctrl : list ControlMsg`):**
   Each control message is `ControlMsg := { cm_signed : bool; cm_table : KeyTable }`, where `cm_signed = true` models an unforgeable cryptographic signature by the coordination server.

5. **Asynchronous Incremental Delta Pool `Δ` (`net_deltas : list DeltaMsg`):**
   Each incremental delta message is `DeltaMsg := { dm_signed : bool; dm_delta : KeyTableDelta; dm_target : KeyTable }`, where an authentic signed delta (`dm_signed = true`) carries the authoritative target `dm_target ∈ srv_history` satisfying `DeltaValidFor commit_fn base dm_target dm_delta`, modeling cryptographic `full_table_sha384` binding to the exact post-delta table.

6. **Asynchronous Data Network Pool `D` (`net_data : list DataPacket`):**
   Each WireGuard data-plane packet is:
   `DataPacket := { dp_sender_pk; dp_receiver_pk; dp_src_ip; dp_dst_ip; dp_payload; dp_mode }`,
   where `dp_mode : TransitMode` distinguishes direct peer-to-peer underlay frames (`DirectP2P`) from frames relayed through the untrusted blind relay (`BlindRelay`).

7. **Untrusted Blind Relay Queue `B` (`net_relay : list DataPacket`):**
   Models a DERP-style stateless encrypted packet relay. Endpoints behind symmetric NAT/CGNAT deposit `BlindRelay`-tagged encrypted packets into `net_relay` (`Step_SendViaBlindRelay`), and the relay blindly forwards opaque packets into `net_data` (`Step_BlindRelayForward`) without holding any node private keys or terminating tunnels.

**Initial State (`init_state`):**
- `sys_time = 0`.
- `srv_epoch = 0`, `srv_table = empty_key_table` (`kt_epoch = 0, kt_issued_at = 0, kt_expires_at = 0, kt_entries = []`), `srv_revoked = []`, `srv_ever_keys = []`, `srv_history = [empty_key_table]`.
- `nodes = fun _ => None`, `net_ctrl = []`, `net_deltas = []`, `net_data = []`, `net_relay = []`.

---

## 3. Adversary & Fault Model

The operational semantics `Step` explicitly models a hostile asynchronous network combining network faults, eclipses/partitions, an untrusted blind relay, and active Dolev-Yao adversaries:

1. **Asynchronous Unreliable Network (Drop, Duplicate, Reorder, Partition):**
   - Messages in `net_ctrl`, `net_deltas`, `net_data`, and `net_relay` are stored in unordered pools and read via set membership (`In cm st.(net_ctrl)`, `In dm st.(net_deltas)`, `In pkt st.(net_data)`, `In pkt st.(net_relay)`) *without* removing them on receipt. This natively models arbitrary **reordering**, arbitrary **delay**, and unbounded **duplication / replay** across control, delta, direct data, and relay channels.
   - `Step_NetworkDropCtrl`, `Step_NetworkDropDelta`, `Step_NetworkDropData`, and `Step_NetworkDropRelay` allow the network (or an active eclipse attacker) to drop any in-flight full control snapshot, incremental delta, data packet, or relay message at any time—including indefinitely partitioning a victim Endpoint from the coordination server while `Step_Tick` advances `sys_time`.

2. **Control-Plane & Delta Forgery / Rollback / Replay Attacks:**
   - `Step_AdversaryForgeControl` allows an attacker to inject an **arbitrary** `KeyTable` (`forged_table`, even malformed or containing attacker keys or forged expiry timestamps) into `net_ctrl` with `cm_signed = false`.
   - `Step_AdversaryForgeDelta` allows an attacker to inject an **arbitrary** `KeyTableDelta` and `forged_target` into `net_deltas` with `dm_signed = false`.
   - Because authentic older snapshots and deltas remain in `net_ctrl` and `net_deltas`, an attacker can also replay any previously signed stale snapshot or delta to attempt a **rollback attack** (e.g., to reinstate a revoked peer) or apply an out-of-order delta against a mismatched base table. `Step_NodeSync` and `Step_NodeSyncDelta` defeat forgery, rollback, mismatched base application, and expired-lease replay by requiring `cm_signed = true` / `dm_signed = true`, strict epoch increase (`nd_max_epoch < kt_epoch` / `kd_base_epoch = nd_max_epoch /\ nd_max_epoch < kd_new_epoch`), unexpired leases (`sys_time <= kt_expires_at` / `kd_expires_at`), and exact target equality (`apply_delta nd_local_table dm_delta = dm_target`, modeling `full_table_sha384`).

3. **Outsider & Untrusted-Relay Data-Plane Spoofing:**
   - `Step_AdversarySpoofData` allows an active attacker (including a malicious blind relay) holding any public key `adv_pk` never admitted by the server (`~ In adv_pk srv_ever_keys`) to inject arbitrary data packets claiming any `src_ip`, `dst_ip`, `recv_pk`, `payload`, and `dp_mode` (`DirectP2P` or `BlindRelay`).

4. **Post-Revocation Compromised-Key Flooding (Direct & Relayed):**
   - `Step_RevokedOrCompromisedSend` and `Step_RevokedOrCompromisedSendRelay` allow an adversary who has compromised a revoked or rotated-away private key `(pk, e_rev, t_rev) ∈ srv_revoked` to continue injecting packets signed under `pk`—either directly onto `net_data` (with any `dp_mode`) or through `net_relay` (`BlindRelay`)—with arbitrary `src_ip`, `dst_ip`, `recv_pk`, and `payload` at any time after revocation.

**Cryptographic Assumption (Idealized Signature / WireGuard Binding):**
- Forged control messages carry `cm_signed = false` (EUF-CMA unforgeability of the coordination server's versioned hybrid signature suite; see Section 6.1).
- In the data plane, `dp_sender_pk` denotes the authenticated WireGuard static public key verified by the Noise_IKpsk2 handshake; an adversary or blind relay cannot forge packets under an honest node's uncompromised private key.

---

## 4. Small-Step Operational Semantics (`DistributedNetwork.v`)

The single-step relation `Step (commit_fn : MLKEMPubKey -> MLKEMCommit) : SysState -> SysState -> Prop`, its reflexive-transitive closure `Steps commit_fn : SysState -> SysState -> Prop` (`Steps_Refl`, `Steps_Snoc`), and reachability `Reachable commit_fn st := Steps commit_fn init_state st` are universally parameterized over an arbitrary commitment function `commit_fn`.

All **26 transitions** of `Step commit_fn` are summarized below:

| # | Transition | Category | Key Preconditions / Guards | State Effect |
| :-: | :--- | :--- | :--- | :--- |
| 1 | `Step_EnrollNode` | Server Control | `nodes nid = None`; `lookup_by_node srv_table nid = None`; `pk ∉ srv_ever_keys`; `is_mgmt_ip mgmt_ip`; `ip_unused srv_table mgmt_ip`; optional `commit_opt : option MLKEMCommit` | `srv_epoch++`; mint table with `kt_issued_at := sys_time`, `kt_expires_at := sys_time + LEASE_TTL` and prepended `PeerRecord` (`pr_client_ips = []`, `pr_mlkem_commit := commit_opt`, `pr_mlkem_key := None`); add `pk` to `srv_ever_keys`; init `NodeState` at epoch `0`; emit signed `ControlMsg` |
| 2 | `Step_AllocateClientIP` | Server Control | `lookup_by_node srv_table nid = Some r`; `is_client_ip client_ip`; `ip_unused srv_table client_ip` | `srv_epoch++`; mint leased table prepending `client_ip` to `nid`'s `pr_client_ips`; append to `srv_history`; emit signed `ControlMsg` |
| 3 | `Step_ReleaseClientIP` | Server Control | `lookup_by_node srv_table nid = Some r`; `In client_ip r.(pr_client_ips)` | `srv_epoch++`; mint leased table removing `client_ip` from `nid`'s `pr_client_ips`; append to `srv_history`; emit signed `ControlMsg` |
| 4 | `Step_UpdateUnderlay` | Server Control | `lookup_by_node srv_table nid = Some r` | `srv_epoch++`; mint leased table updating `nid`'s `pr_underlay` to `new_underlay`; append to `srv_history`; emit signed `ControlMsg` |
| 5 | `Step_RevokeNode` | Server Control | `lookup_by_node srv_table nid = Some r` | `srv_epoch++`; mint leased table removing `nid` from `kt_entries`; record `(r.pr_pubkey, new_epoch, sys_time)` in `srv_revoked`; emit signed `ControlMsg` |
| 6 | `Step_KeyRotate` | Server Control | `lookup_by_node srv_table nid = Some r`; `nodes nid = Some nd`; `new_pk ∉ srv_ever_keys` | `srv_epoch++`; mint leased table replacing `nid`'s key with `new_pk` and update `nd.nd_pubkey`; record `(r.pr_pubkey, new_epoch, sys_time)` in `srv_revoked`; add `new_pk` to `srv_ever_keys`; emit signed `ControlMsg` |
| 7 | `Step_SetMLKEMCommitment` | Server Control (Option A) | `lookup_by_node srv_table nid = Some r`; `r.(pr_mlkem_key) = None` | `srv_epoch++`; mint leased table recording NOC in-person commitment `pr_mlkem_commit := Some h` for `nid`; append to `srv_history`; emit signed `ControlMsg` |
| 8 | `Step_RegisterMLKEMKey` | Server Control (Option A) | `lookup_by_node srv_table nid = Some r`; `r.(pr_mlkem_commit) = Some h`; `commit_fn mk = h`; `forall r' ∈ srv_table, r'.pr_node <> nid -> r'.pr_mlkem_key <> Some mk` | `srv_epoch++`; mint leased table registering `pr_mlkem_key := Some mk` for `nid`; append to `srv_history`; emit signed `ControlMsg` |
| 9 | `Step_RefreshLease` | Server Control | *(none)* | `srv_epoch++`; re-sign current `kt_entries` with fresh lease `kt_issued_at := sys_time`, `kt_expires_at := sys_time + LEASE_TTL`; append to `srv_history`; emit signed `ControlMsg` |
| 10 | `Step_PublishDelta` | Server Control (Delta) | `base ∈ srv_history`; `next ∈ srv_history`; `DeltaValidFor commit_fn base next d` | Emit signed `DeltaMsg` `{ dm_signed := true; dm_delta := d; dm_target := next }` onto `net_deltas` (`server` unchanged) |
| 11 | `Step_Tick` | Clock | *(none)* | Advance global discrete clock `sys_time := S sys_time` (all other state unchanged) |
| 12 | `Step_NodeSync` | Node Control | `nodes nid = Some nd`; `cm ∈ net_ctrl`; `cm.cm_signed = true`; `nd.nd_max_epoch < cm.cm_table.kt_epoch`; `sys_time <= cm.cm_table.kt_expires_at` | Install `nd_local_table := cm.cm_table` and advance `nd_max_epoch := cm.cm_table.kt_epoch` |
| 13 | `Step_NodeSyncDelta` | Node Control (Delta) | `nodes nid = Some nd`; `dm ∈ net_deltas`; `dm.dm_signed = true`; `dm.dm_delta.kd_base_epoch = nd.nd_max_epoch`; `nd.nd_max_epoch < dm.dm_delta.kd_new_epoch`; `sys_time <= dm.dm_delta.kd_expires_at`; `apply_delta nd.nd_local_table dm.dm_delta = dm.dm_target` | Install `nd_local_table := apply_delta nd.nd_local_table dm.dm_delta` and advance `nd_max_epoch := dm.dm_delta.kd_new_epoch` |
| 14 | `Step_SendDirect` | Data Plane | `nodes nid = Some nd`; `sys_time <= nd_local_table.kt_expires_at`; `lookup_by_key nd_local_table nd_pubkey = Some self_rec`; `peer_owns_ip self_rec src_ip`; `lookup_by_ip nd_local_table dst_ip = Some peer_rec` | Emit `DataPacket` with `dp_sender_pk = nd_pubkey`, `dp_receiver_pk = peer_rec.pr_pubkey`, `dp_mode = DirectP2P` onto `net_data` (`server` unchanged) |
| 15 | `Step_SendViaBlindRelay` | Data Plane (Relay) | Same guards as `Step_SendDirect` (including unexpired local lease `sys_time <= nd_local_table.kt_expires_at`) | Emit `DataPacket` with `dp_sender_pk = nd_pubkey`, `dp_receiver_pk = peer_rec.pr_pubkey`, `dp_mode = BlindRelay` onto `net_relay` (`server` unchanged) |
| 16 | `Step_BlindRelayForward` | Data Plane (Relay) | `pkt ∈ net_relay`; `pkt.dp_mode = BlindRelay` | Forward opaque ciphertext `pkt` unmodified from `net_relay` to `net_data` (`server` and `nodes` unchanged) |
| 17 | `Step_ReceiveDirect` | Data Plane | `nodes nid = Some nd`; `pkt ∈ net_data`; `sys_time <= nd_local_table.kt_expires_at`; `pkt.dp_receiver_pk = nd_pubkey`; `lookup_by_key nd_local_table pkt.dp_sender_pk = Some sender_rec`; `peer_owns_ip sender_rec pkt.dp_src_ip`; `lookup_by_key nd_local_table nd_pubkey = Some self_rec`; `peer_owns_ip self_rec pkt.dp_dst_ip` | Append `pkt` (whether `DirectP2P` or `BlindRelay`) to `nd.nd_delivered` (`server` unchanged) |
| 18 | `Step_RevokedOrCompromisedSend` | Adversary | `(pk, e_rev, t_rev) ∈ srv_revoked` | Inject `DataPacket` with `dp_sender_pk = pk`, arbitrary `recv_pk, src_ip, dst_ip, payload, mode` into `net_data` |
| 19 | `Step_RevokedOrCompromisedSendRelay` | Adversary | `(pk, e_rev, t_rev) ∈ srv_revoked` | Inject `DataPacket` with `dp_sender_pk = pk`, arbitrary `recv_pk, src_ip, dst_ip, payload`, `dp_mode = BlindRelay` into `net_relay` |
| 20 | `Step_AdversaryForgeControl` | Adversary | *(none)* | Inject arbitrary `forged_table` with `cm_signed = false` into `net_ctrl` |
| 21 | `Step_AdversaryForgeDelta` | Adversary | *(none)* | Inject arbitrary `forged_delta` and `forged_target` with `dm_signed = false` into `net_deltas` |
| 22 | `Step_AdversarySpoofData` | Adversary | `adv_pk ∉ srv_ever_keys` | Inject `DataPacket` with `dp_sender_pk = adv_pk`, arbitrary `recv_pk, src_ip, dst_ip, payload, mode` into `net_data` |
| 23 | `Step_NetworkDropCtrl` | Network Fault | `net_ctrl = l1 ++ cm :: l2` | Remove `cm` from `net_ctrl` (`net_ctrl := l1 ++ l2`) |
| 24 | `Step_NetworkDropDelta` | Network Fault | `net_deltas = l1 ++ dm :: l2` | Remove `dm` from `net_deltas` (`net_deltas := l1 ++ l2`) |
| 25 | `Step_NetworkDropData` | Network Fault | `net_data = l1 ++ pkt :: l2` | Remove `pkt` from `net_data` (`net_data := l1 ++ l2`) |
| 26 | `Step_NetworkDropRelay` | Network Fault | `net_relay = l1 ++ pkt :: l2` | Remove `pkt` from `net_relay` (`net_relay := l1 ++ l2`) |

---

## 5. Inductive Invariant & Verified Theorems

### 5.1 Global Inductive Invariant (`SysInv` in `Proofs.v`)

The core verification result is `SysInv_reachable : forall commit_fn st, Reachable commit_fn st -> SysInv commit_fn st`, established by proving `SysInv_init` and `SysInv_step` across all **26 transitions**. `SysInv commit_fn st` bundles **14 structural invariants**:

1. `inv_empty_in_history` — `empty_key_table ∈ srv_history`.
2. `inv_srv_table_in_history` — The server's current `srv_table` is in `srv_history`.
3. `inv_srv_epoch` — `srv_table.kt_epoch = srv_epoch`.
4. `inv_history_wf` — Every key table ever published in `srv_history` satisfies `WF_KeyTable commit_fn` (including Option A ML-KEM commitment binding and ML-KEM key uniqueness).
5. `inv_history_epochs` — Every table in `srv_history` has `kt_epoch <= srv_epoch`.
6. `inv_history_times` — Every table `kt ∈ srv_history` satisfies `kt.kt_issued_at <= sys_time` and `kt.kt_expires_at <= kt.kt_issued_at + LEASE_TTL`.
7. `inv_history_keys_ever` — Every `pr_pubkey` in every historical table belongs to `srv_ever_keys`.
8. `inv_revoked_meta` — Every `(pk, e_rev, t_rev) ∈ srv_revoked` satisfies `pk ∈ srv_ever_keys`, `e_rev <= srv_epoch`, and `t_rev <= sys_time`.
9. `inv_revoked_enforced` — For every `(pk, e_rev, t_rev) ∈ srv_revoked` and every `kt ∈ srv_history` with `e_rev <= kt.kt_epoch`, `lookup_by_key kt pk = None`.
10. `inv_revoked_pre_expiry` — For every `(pk, e_rev, t_rev) ∈ srv_revoked` and every pre-revocation table `kt ∈ srv_history` with `kt.kt_epoch < e_rev`, `kt.kt_expires_at <= t_rev + LEASE_TTL`.
11. `inv_signed_ctrl_in_history` — Every signed message in `net_ctrl` (`cm_signed = true`) carries a table in `srv_history`.
12. `inv_signed_delta_in_history` — Every signed delta in `net_deltas` (`dm_signed = true`) has some authentic `base ∈ srv_history` and authentic `dm_target ∈ srv_history` satisfying `DeltaValidFor commit_fn base dm_target dm_delta`.
13. `inv_net_relay_mode` — Every in-flight packet queued in `net_relay` carries `dp_mode = BlindRelay`.
14. `inv_nodes` — Every enrolled node `nd` holds `nd_local_table ∈ srv_history` with `nd_local_table.kt_epoch = nd_max_epoch`, and every delivered packet in `nd_delivered` is authenticated against some historical `kt ∈ srv_history` where `lookup_by_key kt dp_sender_pk = Some sender_rec` and `peer_owns_ip sender_rec dp_src_ip`.

---

### 5.2 Complete Catalog of All 90 Verified Theorems

All **90 theorems** listed in `formal/Verify.v` are verified **Closed under the global context** (zero axioms, zero `Admitted`).

#### A. Addressing & CIDR Partition (`Types.v` — 7 Theorems)

| # | Theorem Name | What It Proves & Engineering Significance |
| :-: | :--- | :--- |
| 1 | `service_mgmt_disjoint` | `I_svc ∩ I_mgmt = ∅`; service IPs can never collide with node management IPs. |
| 2 | `service_client_disjoint` | `I_svc ∩ I_cli = ∅`; dynamically allocated client IPs can never hijack RPC/DNS service addresses. |
| 3 | `mgmt_client_disjoint` | `I_mgmt ∩ I_cli = ∅`; client IPs can never spoof a peer's management IP. |
| 4 | `rpc_is_service` | `rpc_server_ip` (`10.254.254.254`) lies strictly inside `10.254.0.0/16`. |
| 5 | `dns_is_service` | `dns_server_ip` (`10.254.254.253`) lies strictly inside `10.254.0.0/16`. |
| 6 | `design_pdf_cidr_misaligned` | `ipv4 10 127 0 0 mod 8388608 <> 0`; proves `design.pdf`'s `10.127.0.0/9` is an invalid unaligned CIDR prefix. |
| 7 | `design_pdf_upper_slash9_overlaps_service` | `rpc_server_ip` lies inside both `10.128.0.0/9` and `10.254.0.0/16`; proves the aligned upper `/9` collides with core services. |

#### B. Key Table, Lease Bounds & Cryptokey Routing (`KeyTable.v` — 7 Theorems)

| # | Theorem Name | What It Proves & Engineering Significance |
| :-: | :--- | :--- |
| 8 | `LEASE_TTL_pos` | `0 < LEASE_TTL` (`LEASE_TTL := 24`), guaranteeing every freshly issued table has a positive non-trivial validity window. |
| 9 | `peer_owns_ipb_iff` | Equivalence of boolean `peer_owns_ipb` and propositional `peer_owns_ip`; ensures executable lookup filters match specification. |
| 10 | `lookup_by_node_complete` | Under `WF_KeyTable`, every member record is uniquely found by `pr_node`. |
| 11 | `lookup_by_key_complete` | Under `WF_KeyTable`, every member record is uniquely found by `pr_pubkey`. |
| 12 | `lookup_by_ip_complete` | Under `WF_KeyTable`, any overlay IP owned by a member resolves deterministically to that record. |
| 13 | `cryptokey_routing_unique_owner` | No two distinct peers can claim the same overlay IP (`AllowedIPs` unambiguity). |
| 14 | `mgmt_ip_authenticates_node` | Under `WF_KeyTable`, a management-subnet IP uniquely binds to one `PeerRecord`, its exact `pr_mgmt_ip`, its `pr_node`, and its `pr_pubkey`—establishing the mathematical precondition under which WireGuard source-IP authentication for gRPC calls is sound. |

#### C. Dynamic IP Allocation TTL State Machine (`AllocationTTL.v` — 7 Theorems)

| # | Theorem Name | What It Proves & Engineering Significance |
| :-: | :--- | :--- |
| 15 | `bucket_days_bounds` | Every valid bucket index `0 ≤ i ≤ 5` has TTL in `[2, 365]` days. |
| 16 | `bucket_days_strictly_increasing` | Bucket durations are strictly increasing across indices `0..5`. |
| 17 | `ttl_step_preserves_bounds` | Any non-deallocating `ttl_step` transition keeps the bucket index within `0..5`. |
| 18 | `ttl_healthy_monotone` | A healthy period never decreases bucket index or TTL duration. |
| 19 | `ttl_healthy_saturates_at_365` | Bucket `5` (`365` days) is a fixed point under healthy periods (no out-of-bounds growth). |
| 20 | `ttl_unhealthy_dealloc_bound` | From any bucket `idx <= 5`, `S idx <= 6` consecutive unhealthy periods guarantee deallocation (`None`). |
| 21 | `ttl_max_reclamation_days` | Worst-case step-down reclamation from bucket `5` takes exactly **596 days** (`365+148+54+20+7+2`). |

#### D. Distributed Protocol Safety, Security, Option A ML-KEM Binding, Incremental Delta Sync, Partitioned Revocation & Connectivity (`Proofs.v` — 20 Theorems)

| # | Theorem Name | What It Proves & Engineering Significance |
| :-: | :--- | :--- |
| 22 | `reachable_server_wf` | For every `commit_fn`, in every reachable state, `srv_table` and all tables in `srv_history` satisfy `WF_KeyTable commit_fn`, and every signed message in `net_ctrl` came from `srv_history`. |
| 23 | `reachable_nodes_authentic_and_wf` | Even under active `Step_AdversaryForgeControl`, every node's `nd_local_table` is an authentic server-minted, well-formed key table (`WF_KeyTable commit_fn`). |
| 24 | `node_epoch_monotone_step` | No single transition ever decreases a node's `nd_max_epoch` (anti-rollback per step). |
| 25 | `node_epoch_monotone` | Across any multi-step trace `Steps commit_fn st st'`, `nd_max_epoch` is monotonically non-decreasing (defeats stale signed key-table replays). |
| 26 | `clock_monotone_step` | No single transition ever moves the global clock `sys_time` backward. |
| 27 | `clock_monotone` | Across any multi-step trace `Steps commit_fn st st'`, `sys_time` is monotonically non-decreasing. |
| 28 | `no_central_data_transit` | Every delivered packet uses `DirectP2P` or `BlindRelay`, and every transition mutating `net_data`, `net_relay`, or any node's `nd_delivered` leaves `server` completely unchanged (strict control/data plane separation). |
| 29 | `no_central_data_termination` | Even with DERP-style `BlindRelay` fallback: (1) every data-plane or relay transition leaves every field of `server` (`srv_epoch`, `srv_table`, `srv_revoked`, `srv_ever_keys`, `srv_history`) completely untouched; (2) every packet queued in `net_relay` is tagged `BlindRelay`; and (3) any outsider/relay-forged packet under an unregistered key can never be delivered. |
| 30 | `delivered_packet_source_authenticated` | Every delivered packet (direct or relayed) was authenticated against an authentic `WF_KeyTable commit_fn` in `srv_history` where `dp_sender_pk` uniquely owns `dp_src_ip` (no IP spoofing across peers). |
| 31 | `outsider_cannot_deliver` | No packet sent by an unknown key (`~ In dp_sender_pk srv_ever_keys`) can ever be delivered to any node, even under `Step_AdversarySpoofData`. |
| 32 | `revocation_enforced_after_sync` | Once `(pk, e_rev, t_rev) ∈ srv_revoked`: (a) every authentic table at epoch ≥ `e_rev` omits `pk`, and (b) any node with `e_rev <= nd_max_epoch` can neither deliver any new packet from `pk` (direct or relayed, even under `Step_RevokedOrCompromisedSend` / `Step_RevokedOrCompromisedSendRelay`) nor route outbound traffic to `pk`. |
| 33 | `bounded_revocation_under_partition` | Once `t_rev + LEASE_TTL < sys_time`, **every** node `v`—even a completely eclipsed/partitioned node that never synced to `e_rev`—either already synced (`e_rev <= nd_max_epoch` and `pk` is absent) or holds an expired pre-revocation table (`kt_expires_at <= t_rev + LEASE_TTL < sys_time`) that fails closed. No node can deliver any new packet from `pk` or route outbound traffic to `pk` while holding an unexpired lease. |
| 34 | `direct_p2p_connectivity` | Any two enrolled nodes synced to an unexpired `srv_table` can exchange packets directly in 2 steps (`Step_SendDirect`, `Step_ReceiveDirect`) with `dp_mode = DirectP2P` without touching `server`. |
| 35 | `relayed_p2p_connectivity` | Any two enrolled nodes synced to an unexpired `srv_table` (e.g., behind symmetric NAT/CGNAT) can exchange end-to-end encrypted packets in 3 steps (`Step_SendViaBlindRelay` → `Step_BlindRelayForward` → `Step_ReceiveDirect`) with `dp_mode = BlindRelay` without touching `server`. |
| 36 | `key_table_convergence_step` | Whenever the latest unexpired signed `srv_table` is present in `net_ctrl`, any lagging node (`nd_max_epoch < srv_epoch`) can advance directly to `srv_table` and `srv_epoch` in a single `Step_NodeSync` step. |
| 37 | `lease_refresh_restores_sync` | Even after arbitrary clock advancement (when all previously issued tables have expired), the server can execute `Step_RefreshLease` and any reachable node can immediately sync in 2 steps (`Step_RefreshLease` → `Step_NodeSync`) to a freshly leased, unexpired table. |
| 38 | `mlkem_registration_preserves_commitment` | **Option A Commitment Binding:** For every `commit_fn`, every reachable state, every authentic table `kt ∈ srv_history`, and every synced node's `nd_local_table`, any peer record with `pr_mlkem_key = Some mk` MUST satisfy `pr_mlkem_commit = Some (commit_fn mk)`. No peer can ever inject an uncommitted or mismatched ML-KEM-1024 key into the mesh. |
| 39 | `mlkem_keys_globally_unique` | **Option A Key Uniqueness:** For every `commit_fn`, every reachable state, every authentic table `kt ∈ srv_history`, and every synced node's `nd_local_table`, no two distinct peer records share the same registered ML-KEM-1024 public key. |
| 40 | `delta_sync_preserves_authenticity_and_wf` | **Signed Incremental Delta Safety:** Applying any accepted `Step_NodeSyncDelta` yields a reachable state whose node local table (`apply_delta nd_local_table dm_delta`) lies in `srv_history`, satisfies `WF_KeyTable commit_fn`, and strictly increases `nd_max_epoch`. Every signed delta in `net_deltas` binds to an authentic well-formed target in `srv_history`, and unsigned/forged deltas injected via `Step_AdversaryForgeDelta` can never install an unauthenticated table onto any node. |
| 41 | `delta_sync_enforces_revocation` | **Delta-Synced Revocation Enforcement:** Whenever a node advances via `Step_NodeSyncDelta` to `kd_new_epoch >= e_rev`, any revoked key `(pk, e_rev, t_rev)` is absent from `apply_delta nd_local_table d` (`lookup_by_key ... pk = None`), remains absent across all subsequent reachable states, and can never deliver packets to or receive packets routed from the synced node. |

#### E. Control-Plane CRDTs (`CRDT.v` — 13 Theorems)

| # | Theorem Name | What It Proves & Engineering Significance |
| :-: | :--- | :--- |
| 42 | `gset_merge_comm` | `gset_merge` is commutative modulo `gset_eq` (join-semilattice law 1 for `RevocationGSet`). |
| 43 | `gset_merge_assoc` | `gset_merge` is associative modulo `gset_eq` (join-semilattice law 2 for `RevocationGSet`). |
| 44 | `gset_merge_idem` | `gset_merge` is idempotent modulo `gset_eq` (join-semilattice law 3 for `RevocationGSet`). |
| 45 | `gset_revocation_monotone` | Revocations are strictly inflationary: once `gset_revoked s1 pk`, merging any `s2` preserves `gset_revoked (gset_merge s1 s2) pk`. |
| 46 | `gset_immediate_cutoff_despite_stale_epoch` | Receiving a signed `RevCert` for `pk` at epoch `e_rev` immediately denies `packet_allowed_with_gset kt rev_set pk ip` **even while `kt.(kt_epoch) < e_rev`**, closing the stale-epoch revocation window out-of-band. |
| 47 | `lww_merge_comm` | Pointwise commutativity of `lww_merge` via deterministic total lexicographic order `(loc_seq, loc_underlay, loc_relay)`. |
| 48 | `lww_merge_assoc` | Pointwise associativity of `lww_merge` across arbitrary replica merge orders. |
| 49 | `lww_merge_idem` | Pointwise idempotence of `lww_merge`. |
| 50 | `lww_orthogonal_to_keytable` | Updating `NodeControlState` via `ncs_merge_locators` leaves `WF_KeyTable commit_fn`, `lookup_by_ip`, `lookup_by_key`, and `ncs_revoked` completely invariant (STUN/NAT churn can never violate cryptokey-routing invariants). |
| 51 | `maxreg_merge_comm` | Pointwise commutativity of `maxreg_merge` (`Nat.max`). |
| 52 | `maxreg_merge_assoc` | Pointwise associativity of `maxreg_merge`. |
| 53 | `maxreg_merge_idem` | Pointwise idempotence of `maxreg_merge`. |
| 54 | `maxreg_no_false_neglect` | If any observer saw node `n` alive within `neglect_ttl` (`r1 n + neglect_ttl >= now`), merging any other observer `r2` preserves `maxreg_merge r1 r2 n + neglect_ttl >= now` (eliminating false neglect revocations). |

#### F. Signed Binary Merkle Trees & Anti-Entropy Gossip (`MerkleGossip.v` — 3 Theorems)

| # | Theorem Name | What It Proves & Engineering Significance |
| :-: | :--- | :--- |
| 55 | `merkle_root_determines_tree` | Under explicit `HashInjective h_leaf h_node` (a `Prop`, zero axioms), equal Merkle roots imply structurally identical `MerkleTree`s (`t1 = t2`). |
| 56 | `merkle_anti_entropy_soundness` | If a peer reconstructs `t_peer` via `IHAVE`/`IWANT` whose root matches `coord`'s signed root `merkle_root h_leaf h_node t_srv`, then `merkle_leaves t_peer = merkle_leaves t_srv`, `WF_KeyTable commit_fn` is preserved, and `lookup_by_key` / `lookup_by_ip` agree on all inputs. |
| 57 | `merkle_subtree_reconcile_sound` | When a peer's local left (or right) subtree digest already matches `coord`'s corresponding subtree digest, fetching only the differing sibling subtree via `IWANT` reconstructs the exact server tree and leaf list. |

#### G. Multi-Node Raft Consensus for Split `coord` Coordinators (`RaftCoord.v` — 5 Theorems)

| # | Theorem Name | What It Proves & Engineering Significance |
| :-: | :--- | :--- |
| 58 | `quorum_intersection` | **Constructive Pigeonhole Quorum Intersection:** For any `NoDup members` and any two majorities `Quorum members q1`, `Quorum members q2`, there exists a coordinator `v` in both `q1` and `q2`. |
| 59 | `raft_election_safety` | Under `SingleVotePerTerm votes`, at most one leader can obtain a `ValidLeaderGrant` quorum in any term `t` (`l1 = l2`). |
| 60 | `raft_log_matching_prefix` | Across every reachable state `RaftSteps (raft_init members) st` of the small-step Raft cluster, `SingleLeaderPerTerm st.(rs_leaders)` holds and `LogMatchingProperty st.(rs_logs)` holds: any two coordinator logs sharing an entry at `(idx, term)` agree on every index `j <= idx`. |
| 61 | `raft_committed_entry_unique` | By `quorum_intersection`, any two `CommittedEntry` witnesses at the same log index `idx` must hold the exact same `LogEntry` (`e1 = e2`). |
| 62 | `raft_state_machine_safety` | Given any well-formed state transition `ApplyCmdWF commit_fn apply_cmd` starting from epoch `0`, replaying every committed prefix `k <= S idx` across any two coordinator replicas yields identical prefixes, identical linearizable `KeyTable` states, `WF_KeyTable commit_fn`, and `kt_epoch = length committed_prefix = k`. |

#### H. Coordinator Failure, Outage Survival, Fail-Closed Expiry, Rollback Lockout & Recovery (`CoordFailure.v` — 8 Theorems)

| # | Theorem Name | What It Proves & Engineering Significance |
| :-: | :--- | :--- |
| 63 | `coord_down_steps_preserve_server` | Across any multi-step coordinator outage `CoordDownSteps commit_fn st st'`, the coordinator state `server` is strictly invariant (`st'.(server) = st.(server)`). |
| 64 | `coord_down_steps_are_steps` | Every coordinator-down execution `CoordDownSteps commit_fn st st'` embeds into `Steps commit_fn st st'`, so `SysInv` and all safety invariants hold throughout any coordinator outage. |
| 65 | `coord_outage_p2p_survives_within_lease` | For any `delta` clock ticks while `st.(sys_time) + delta <= st.(server).(srv_table).(kt_expires_at)`, active synced peers `u` and `v` retain full authenticated `DirectP2P` and `BlindRelay` connectivity using strictly `CoordDownSteps` (zero coordinator actions). |
| 66 | `coord_outage_fail_closed_after_lease_expiry` | Once `st.(sys_time) + LEASE_TTL < st'.(sys_time)` under `CoordDownSteps`, every table in `srv_history`, every node's `nd_local_table`, every signed `ControlMsg` in `net_ctrl`, and every signed `DeltaMsg` in `net_deltas` has expired (`< st'.(sys_time)`), falsifying `Step_SendDirect`, `Step_SendViaBlindRelay`, `Step_ReceiveDirect`, `Step_NodeSync`, and `Step_NodeSyncDelta`, and freezing all node states (`st''.(nodes) = st'.(nodes)` for every subsequent `CoordDownStep`). |
| 67 | `coord_recovery_restores_p2p_connectivity` | From any reachable state `st` (even after a multi-day outage where every node has expired), executing `Step_RefreshLease` followed by `Step_NodeSync` on active peers `u <> v` immediately restores unexpired leases and 2-step direct P2P connectivity (`Step_SendDirect` → `Step_ReceiveDirect`). |
| 68 | `stale_backup_blocks_sync` | If a coordinator is restored from a stale backup at `backup_epoch <= nd.(nd_max_epoch)`, every table at `kt_epoch <= backup_epoch` violates the `Step_NodeSync` guard (`~ (nd_max_epoch < kt_epoch)`), and when all signed control/delta messages on the network are at `<= backup_epoch`, no `Step` can modify `nd_local_table` or `nd_max_epoch` (anti-rollback locks out stale backups). |
| 69 | `epoch_bump_unblocks_sync` | Conversely, once the recovered coordinator bumps `srv_epoch` strictly above `nd.(nd_max_epoch)` (`nd_max_epoch < recovered_epoch`) and issues a fresh signed table (`sys_time <= kt_expires_at`), `Step_NodeSync` immediately succeeds and installs the recovered table with an unexpired lease. |
| 70 | `outage_crdt_revocation_still_enforced` | Even while the coordinator is completely dead (`CoordDownSteps`) and before `LEASE_TTL` expires, merging a previously coordinator-signed `RevCert` into a peer's `RevocationGSet` immediately blocks the revoked key (`~ packet_allowed_with_gset`) and keeps it permanently blocked across all further CRDT merges. |

#### I. Endpoint Failure Modes, Durable Anti-Rollback, No-RTC Clock Skew, SD Card Loss & Compromised Blast Radius (`EndpointFailure.v` — 9 Theorems)

| # | Theorem Name | What It Proves & Engineering Significance |
| :-: | :--- | :--- |
| 71 | `node_offline_steps_preserve_node` | Across any multi-step endpoint-offline execution `NodeOfflineSteps commit_fn c st st'`, the crashed endpoint `c`'s state is strictly invariant (`st'.(nodes) c = st.(nodes) c`). |
| 72 | `node_offline_steps_are_steps` | Every endpoint-offline execution `NodeOfflineSteps commit_fn c st st'` embeds into `Steps commit_fn st st'`, preserving `SysInv` and all safety invariants while node `c` is crashed. |
| 73 | `endpoint_crash_isolates_other_peers` | **Zero Crash Blast Radius:** While endpoint `c` is completely crashed/offline, any other distinct active synced peers `u <> v` (`u <> c`, `v <> c`) retain full 2-step `DirectP2P` (`Step_SendDirect` → `Step_ReceiveDirect`) and 3-step `BlindRelay` connectivity strictly via `NodeOfflineSteps commit_fn c` without touching `c` or `server`. |
| 74 | `endpoint_reboot_preserves_anti_rollback` | **Durable Anti-Rollback Across Reboot:** After wiping volatile memory (`reboot_node nd`: `nd_delivered := []`, empty `nd_local_table` at `nd_max_epoch`) while preserving durable SQLite `nd_id`, `nd_pubkey`, and `nd_max_epoch`, no table with `kt_epoch <= nd_max_epoch` (nor delta with `kd_new_epoch <= nd_max_epoch`) can ever be accepted across any post-reboot trace. |
| 75 | `pi_wall_clock_skew_bypass_diagnosis` | **Formal Diagnosis of RTC-less Pi Clock Skew:** Constructively proves that under a wall-clock-only check (`lease_valid_wall_only`), if an RTC-less Raspberry Pi boots at `wall_time = 0` (1970-01-01) while `true_time = kt_expires_at + 100` (100 ticks past expiry), `lease_valid_wall_only 0 kt` falsely evaluates to `True` (fail-open bypass). |
| 76 | `monotonic_lease_defeats_rtc_skew` | **Hardened Dual-Clock Lease Remedy (`lease_valid_dual`):** Under `SysInv`, every authentic server-issued table satisfies `kt_expires_at - kt_issued_at <= LEASE_TTL`; therefore for **any** arbitrary `wall_time` (including `0` or backwards NTP jumps), once `mono_elapsed > LEASE_TTL`, `~ lease_valid_dual wall_time mono_elapsed kt` holds unconditionally, and fast wall clocks (`wall_time > kt_expires_at`) also fail closed safely. |
| 77 | `sd_loss_revoke_and_reenroll_isolates_old_key` | **SD Card Loss & Key Replacement Safety:** Executing `Step_RevokeNode` for a lost/stolen Pi (`old_pk`) followed by `Step_EnrollNode` for the replacement Pi (`new_pk`) permanently isolates `old_pk` across all future states (every peer synced to `>= e_rev` or past `t_rev + LEASE_TTL` even under partition rejects `old_pk` and never routes to it), while restoring full bidirectional 2-step `DirectP2P` connectivity for `new_pk`. |
| 78 | `adversary_action_is_step` | Every Byzantine/compromised endpoint attack action (`Adv_ForgeControl`, `Adv_ForgeDelta`, `Adv_SpoofData`, `Adv_RevokedFlood`, `Adv_RevokedFloodRelay`) embeds into `Step commit_fn` while leaving `server` and `nodes` completely untouched. |
| 79 | `compromised_endpoint_blast_radius_bounded` | **Bounded Compromised Endpoint Blast Radius:** Even under arbitrary interleaved control/delta forgeries, outsider spoofs, and post-revocation direct/relayed floods, every honest node's `nd_local_table` remains an authentic `WF_KeyTable` from `srv_history`, no honest node ever accepts an IP-spoofed or outsider packet, and after NOC revokes the rooted Pi at `(pk, e_rev, t_rev)`, every peer synced to `>= e_rev` OR past `t_rev + LEASE_TTL` (even partitioned) rejects every packet from `pk`. |

#### J. A/B Rootfs Automated Upgrades & Crash-Safe `/data` + `OverlayFS` Power-Pull Safety (`ABUpdateCrashSafety.v` — 11 Theorems)

| # | Theorem Name | What It Proves & Engineering Significance |
| :-: | :--- | :--- |
| 80 | `ab_flash_preserves_active_slot` | Both `AB_FlashInactiveComplete` and `AB_FlashInactivePowerCut` are valid `ABStep` transitions that leave `ab_running` and `slot_of st' st.(ab_running)` strictly unchanged—flashing or losing power mid-flash can never corrupt the active running rootfs slot. |
| 81 | `ab_at_least_one_good_slot_invariant` | Starting from any state where `slot_of st0 st0.(ab_running) = SlotGood`, across ANY arbitrary sequence of `ABStep` transitions (including bad OTAs, mid-flash power cuts, mid-switch `uboot.dat` CRC32 corruptions, and repeated reboots), `st.(ab_slot_a) = SlotGood \/ st.(ab_slot_b) = SlotGood` ALWAYS holds. |
| 82 | `ab_bad_ota_rolls_back_in_two_boots` | Under exact `raspi-alpine` `uboot_select` (`BOOT_LIMIT := 2`), if `SlotA = SlotGood`, `SlotB <> SlotGood`, and `ab_uboot = UDValid 0 SlotB`, then Boot 1 tries `SlotB` (fails, `UDValid 1 SlotB`), Boot 2 tries `SlotB` (fails, `UDValid 2 SlotB`), and Boot 3 deterministically switches to `SlotA` and boots cleanly (`ab_running = SlotA`, `ab_booted_ok = true`, `ab_uboot = UDValid 0 SlotA`). |
| 83 | `ab_bad_ota_rolls_back_from_a_to_b` | Symmetric rollback guarantee: if `SlotB = SlotGood`, `SlotA <> SlotGood`, and `ab_uboot = UDValid 0 SlotA`, Boots 1–2 exhaust `BOOT_LIMIT = 2` on `SlotA` and Boot 3 deterministically recovers onto `SlotB` (`ab_running = SlotB`, `ab_booted_ok = true`, `ab_uboot = UDValid 0 SlotB`). |
| 84 | `ab_corrupt_uboot_dat_recovers_to_slot_a` | If `ab_slot_a = SlotGood` and `uboot.dat` fails CRC32 (`UDCorrupt`), a single `AB_Reboot` deterministically falls back to `SlotA` and boots cleanly (`ab_running = SlotA`, `ab_booted_ok = true`, `ab_uboot = UDValid 1 SlotA`). |
| 85 | `ab_corrupt_uboot_dat_recovers_to_slot_b_in_three_boots` | Even if `uboot.dat` is corrupted (`UDCorrupt`) when `SlotA <> SlotGood` and only `SlotB = SlotGood`, U-Boot's CRC32 fallback to `(SlotA, counter=1)` exhausts `BOOT_LIMIT = 2` on Boot 2 and deterministically recovers onto `SlotB` on Boot 3 (`ab_running = SlotB`, `ab_booted_ok = true`, `ab_uboot = UDValid 0 SlotB`). |
| 86 | `power_pull_preserves_ro_rootfs` | Across ANY arbitrary sequence of `FSStep` transitions (including arbitrary `FS_PowerPull`s, SQLite transactions, `/data` writes, and `tmpfs` log writes), the read-only lowerdir rootfs `fs_lower_ro` is 100% invariant. |
| 87 | `power_pull_preserves_committed_db_and_rolls_back_in_flight` | Under SQLite `journal_mode=DELETE` + `synchronous=FULL`: (1) when committed (`fs_db_journal = None`), `FS_PowerPull` preserves `fs_db_committed`, `fs_lower_ro`, and `fs_upper_data` verbatim while wiping only volatile `fs_tmpfs`; (2) power pull right after `FS_BeginTx` or (3) even after an uncommitted dirty page write (`FS_WriteInFlight`) deterministically rolls back `fs_db_committed` to the exact pre-transaction committed value with zero torn state. |
| 88 | `committed_tx_durable_across_power_pull` | Full SQLite durability lifecycle: `FS_BeginTx` → `FS_CommitTx new_val` → `FS_PowerPull` deterministically retains `new_val` in `fs_db_committed` with zero hanging writes lost. |
| 89 | `overlay_upgrade_visible_when_unshadowed` | Any unshadowed system config path `p` (`fs_upper_data p = None`) immediately exposes the upgraded rootfs value `new_lower p` through `overlay_lookup` after an A/B lowerdir swap (`fs_swap_lower_ro`). |
| 90 | `overlay_persisted_data_survives_upgrade` | Conversely, any persisted `/data` path `p` shadowed in `fs_upper_data` (`Some v`) survives an A/B rootfs lowerdir swap untouched through `overlay_lookup`. |

---

## 6. Model Boundaries & Real-World Engineering Implications

Formal verification is most valuable when its hypotheses and theorems translate directly into **mandatory engineering requirements**. Four concrete design mandates follow from our proofs:

### 6.1 WireGuard-Style Versioned Hybrid Post-Quantum Control-Plane Signatures
In `Proofs.v`, `reachable_nodes_authentic_and_wf` and `node_epoch_monotone` rely directly on the guards in `Step_NodeSync`:
- `cm.(cm_signed) = true`
- `nd.(nd_max_epoch) < cm.(cm_table).(kt_epoch)`
- `st.(sys_time) <= cm.(cm_table).(kt_expires_at)`

**Engineering Requirement (`librcn-api/coord.proto`):**
- Rather than open cipher-suite negotiation (a perennial source of downgrade bugs), RCN adopts **WireGuard-style versioned cryptographic suites** (`CryptoSuiteVersion`):
  - **`CRYPTO_SUITE_VERSION_V1`** fixes a mandatory **hybrid signature suite** combining **ECDSA-P384 (SHA-384, FIPS 186-5)** and **ML-DSA-65 (FIPS 204)** over the domain-separated SHA-384 digest of canonical serialized `KeyTable` bytes (`epoch`, `issued_at_unix`, `expires_at_unix`, `peers`, `suite_version`).
  - **Zero Third-Party Crypto Dependencies:** Both algorithms are provided natively by the **Go 1.27.4 standard library** (`crypto/ecdsa` + `crypto/mldsa`).
  - **Why Hybrid ECDSA-P384 + ML-DSA-65 (and Not Classical-Only ECDSA or Ed25519):** Any classical-only scheme—whether ECDSA or Ed25519—is broken by Shor's algorithm on a cryptographically relevant quantum computer (CRQC). Conversely, lattice-based post-quantum schemes are newer than elliptic-curve cryptography. Requiring **both** ECDSA-P384 and ML-DSA-65 to verify guarantees classical maturity *and* NIST-standardized post-quantum unforgeability (and `SLH-DSA-SHA2-128s` / FIPS 205 is reserved in `SignatureAlgorithm` for future suite versions / root recovery). Ed25519 is explicitly excluded from `coord.proto`.
  - **Anti-Downgrade Binding:** `suite_version` is embedded *inside* the signed `KeyTable` payload and must equal `SignedKeyTable.suite_version`. Endpoints enforce a configured `min_suite_version` floor (rejecting any unspecified or lower suite version), pin the coordination authority's verification keys in read-only RCN OS firmware, and persist `nd_max_epoch` durably in SQLite so reboots cannot trigger rollback.
- **Data-Plane PQ Hardening:** WireGuard's Noise_IKpsk2 handshake natively supports a 256-bit pre-shared key (`PresharedKey`) mixed into the session symmetric keys. In a future revision, peers can optionally rotate per-pair WireGuard PSKs via **Go 1.27.4 stdlib `crypto/mlkem`** (ML-KEM-768/1024) to add harvest-now, decrypt-later resistance to the P2P data plane without modifying the kernel WireGuard protocol.

### 6.2 Bounded-Time Revocation Under Network Partition (`bounded_revocation_under_partition`)
In an earlier version of the model without leases, `revocation_enforced_after_sync` required `e_rev <= nd.(nd_max_epoch)`, leaving an unbounded vulnerability if an adversary eclipse-partitioned a victim Endpoint via `Step_NetworkDropCtrl`.

The updated formalization closes this gap mathematically via `LEASE_TTL := 24`, `Step_Tick`, `Step_RefreshLease`, and fail-closed `sys_time <= kt_expires_at` guards on `Step_NodeSync`, `Step_SendDirect`, `Step_SendViaBlindRelay`, and `Step_ReceiveDirect`:
- `bounded_revocation_under_partition` proves that once `t_rev + LEASE_TTL < sys_time`, **no** node in the network—even one completely cut off from `net_ctrl`—can accept traffic from or route traffic to a revoked key.
- `lease_refresh_restores_sync` proves this fail-closed safety mechanism does not deadlock recovery: once connectivity returns, a single `Step_RefreshLease` + `Step_NodeSync` immediately restores active participation.

**Engineering Requirement:**
1. **Push + Heartbeat Control Sync:** Maintain a persistent `WatchKeyTable` gRPC server-streaming connection (backed by unary `GetKeyTable` polling) so revocations propagate in seconds under normal conditions and leases stay continuously refreshed (`Step_RefreshLease` well before the `24h` expiry).
2. **Monotonic Clock / Fail-Closed Enforcement:** Endpoints must enforce `now <= expires_at_unix` using a monotonic-guarded wall clock (e.g., NTP-verified boot time + monotonic delta, never allowing NTP backward jumps to extend an expired lease) and prune non-coordination WireGuard peers immediately upon lease expiration.

### 6.3 Symmetric NAT / CGNAT & Untrusted Encrypted Blind Relay (`no_central_data_termination`, `relayed_p2p_connectivity`)
Direct UDP delivery (`DirectP2P`) works for full-cone and address/port-restricted NATs, but fails when both peers sit behind symmetric NAT or ISP CGNAT. The updated model explicitly incorporates DERP-style blind relay transit (`BlindRelay`, `net_relay`, `Step_SendViaBlindRelay`, `Step_BlindRelayForward`):
- `relayed_p2p_connectivity` proves full 3-step end-to-end connectivity through the blind relay when direct UDP is unavailable.
- `no_central_data_termination` proves that adding the blind relay **never** puts the central server in the data plane and **never** empowers the relay (or any unregistered outsider) to forge or terminate subscriber packets.

**Engineering Requirement:**
- Implement STUN reflexive address discovery (`UpdateUnderlay`) and coordinated WireGuard UDP hole punching as the primary `DirectP2P` path.
- Deploy stateless **DERP-style blind encrypted relays** over HTTPS/TCP 443 that forward opaque WireGuard ciphertext frames keyed solely by destination `wg_public_key`, holding zero subscriber private keys and zero BGP/routing state.

### 6.4 Option A: In-Person ML-KEM-1024 Commitment & Registration Binding (`mlkem_registration_preserves_commitment`, `mlkem_keys_globally_unique`)
Because an ML-KEM-1024 encapsulation key is 1,568 bytes (too large to transcribe by hand on physical NOC carbon-paper enrollment forms), RCN separates **out-of-band in-person commitment** from **in-band full-key registration**:
1. **In-Person Commitment (`Step_EnrollNode` with `commit_opt = Some h`, or `Step_SetMLKEMCommitment`):** The subscriber generates an ML-KEM-1024 keypair offline and provides only the short cryptographic digest `h = H(mk)` (e.g., SHA-256) on physical NOC paperwork.
2. **Online Full-Key Registration (`Step_RegisterMLKEMKey`):** Once online, the Endpoint uploads its full 1,568-byte ML-KEM-1024 public key `mk`. The coordination server accepts the registration if and only if the peer already has a recorded commitment `Some h`, `commit_fn mk = h`, and `mk` is not already registered to any other peer.
3. **Verified Guarantees:** `mlkem_registration_preserves_commitment` and `mlkem_keys_globally_unique` prove (universally over *every* commitment function `commit_fn`, with zero axioms) that in every reachable state and every authentic server or node key table, every published ML-KEM-1024 public key matches the peer's in-person commitment and belongs to a unique peer—preventing post-quantum PSK-exchange key substitution even if an adversary later compromises the WireGuard classical layer before PQ registration.

### 6.5 Signed Incremental `KeyTableDelta` Synchronization (`delta_sync_preserves_authenticity_and_wf`, `delta_sync_enforces_revocation`)
Transmitting full `KeyTable` snapshots on every churn event scales poorly as mesh size grows, whereas naive unsigned or unanchored diffs risk state divergence or dropped revocations. The formal model captures RCN's signed incremental delta protocol:
1. **Server-Side Target Binding (`Step_PublishDelta`, `DeltaValidFor`):** Every signed `DeltaMsg` emitted by the server binds `dm_delta` to an authentic target table `dm_target ∈ srv_history` satisfying `apply_delta base dm_delta = dm_target` and `WF_KeyTable commit_fn dm_target` (corresponding to the Go implementation's `full_table_sha384` + `ValidateKeyTable` check).
2. **Endpoint Verification (`Step_NodeSyncDelta`):** An Endpoint accepts a delta only if `dm_signed = true`, `kd_base_epoch = nd_max_epoch`, `nd_max_epoch < kd_new_epoch`, `sys_time <= kd_expires_at`, and `apply_delta nd_local_table dm_delta = dm_target`. On any mismatch (e.g., missed intermediate delta or corrupted base state), the Endpoint rejects the delta and falls back to a full signed `KeyTable` sync (`Step_NodeSync`).
3. **Verified Guarantees:** `delta_sync_preserves_authenticity_and_wf` proves that accepted deltas preserve authenticity (`srv_history`), well-formedness (`WF_KeyTable commit_fn`), strict epoch progress, and immunity to `Step_AdversaryForgeDelta`; `delta_sync_enforces_revocation` proves that delta-synced revocations take immediate and permanent effect across all future reachable states.

### 6.6 Decentralized Control-Plane Extensions (`CRDT.v`, `MerkleGossip.v`, `RaftCoord.v`)
Scaling RCN beyond a single coordination node and closing stale-epoch windows motivates three orthogonal verified building blocks:
1. **Control-Plane CRDTs (`CRDT.v`):**
   - `RevocationGSet` lets endpoints gossip signed revocation certificates out-of-band so compromised keys are cut off immediately (`gset_immediate_cutoff_despite_stale_epoch`) even before full `KeyTable` epoch sync completes.
   - `LocatorLWWMap` separates high-churn STUN/NAT underlay endpoints from signed `KeyTable` epochs via a deterministic total join `(loc_seq, loc_underlay, loc_relay)`, proved strictly orthogonal to `WF_KeyTable` and cryptokey routing (`lww_orthogonal_to_keytable`).
   - `LivenessMaxReg` aggregates multi-observer reaper heartbeats via `Nat.max`, guaranteeing that merging stale observers never triggers false neglect revocations (`maxreg_no_false_neglect`).
2. **Signed Binary Merkle Anti-Entropy (`MerkleGossip.v`):**
   - Coordinators publish a signed Merkle root over `PeerRecord` leaves; peers reconcile only differing subtrees via `IHAVE`/`IWANT`. Under explicit `HashInjective h_leaf h_node` (zero axioms), matching the signed root guarantees exact leaf equality, `WF_KeyTable` preservation, and identical cryptokey routing (`merkle_root_determines_tree`, `merkle_anti_entropy_soundness`, `merkle_subtree_reconcile_sound`).
3. **Multi-Node Raft Coordinator Consensus (`RaftCoord.v`):**
   - Split `coord` clusters achieve high availability without split-brain key tables: constructive `quorum_intersection` implies `raft_election_safety` (at most one leader per term), which in turn drives `raft_log_matching_prefix`, `raft_committed_entry_unique`, and `raft_state_machine_safety` (every coordinator replica replays the exact same linearizable `WF_KeyTable` sequence with `kt_epoch = length committed_prefix`).

### 6.7 Coordinator Failure, Outage Survival & Disaster Recovery (`CoordFailure.v`)
Because RCN separates its central control plane from its decentralized WireGuard data plane, coordinator crashes exhibit crisp, machine-checked operational phases:
1. **Graceful Lease-Window Survival (`coord_outage_p2p_survives_within_lease`):** During a coordinator crash (`CoordDownSteps`, where `st'.(server) = st.(server)`), synced peers continue exchanging authenticated `DirectP2P` and `BlindRelay` traffic for the entire remaining `LEASE_TTL` window (`sys_time + delta <= kt_expires_at`) with zero coordinator involvement, while `coord_down_steps_are_steps` preserves all `SysInv` security invariants.
2. **Out-of-Band Emergency Revocation During Outage (`outage_crdt_revocation_still_enforced`):** Even while `coord` is dead and before `LEASE_TTL` expires, gossiping a previously `coord`-signed `RevCert` into peers' `RevocationGSet` CRDTs immediately cuts off the revoked key (`~ packet_allowed_with_gset`).
3. **Deterministic Fail-Closed Cutoff (`coord_outage_fail_closed_after_lease_expiry`):** Once an outage exceeds `LEASE_TTL` (`st.(sys_time) + LEASE_TTL < st'.(sys_time)`), every historical table, node local table, signed snapshot, and signed delta expires—blocking all data-plane sends/receives and all control/delta syncs network-wide rather than failing open with unbounded stale trust.
4. **Coordinated Recovery & Disaster-Restore Epoch Bumping (`coord_recovery_restores_p2p_connectivity`, `stale_backup_blocks_sync`, `epoch_bump_unblocks_sync`):**
   - When `coord` recovers with durable `srv_epoch` intact, a single `Step_RefreshLease` + `Step_NodeSync` per peer immediately restores unexpired leases and full direct P2P connectivity.
   - If `coord` is instead restored from a stale backup with `backup_epoch <= nd_max_epoch`, endpoints' monotonic epoch high-water marks mathematically reject every signed snapshot and delta from the stale backup (`stale_backup_blocks_sync`). Disaster recovery runbooks MUST explicitly bump `srv_epoch` strictly above the fleet's highest `nd_max_epoch` before issuing fresh signed tables, which immediately unblocks `Step_NodeSync` (`epoch_bump_unblocks_sync`).

### 6.8 Endpoint Failure Modes, No-RTC Hardening & Compromised Blast Radius (`EndpointFailure.v`)
Because RCN endpoints run on commodity Raspberry Pi hardware (which lacks a battery-backed RTC and relies on removable SD cards), `EndpointFailure.v` formalizes five mandatory endpoint resilience guarantees:
1. **Zero Peer Crash Blast Radius (`endpoint_crash_isolates_other_peers`):** Because the WireGuard data plane is purely decentralized (`DirectP2P` + `BlindRelay`), a crashed or powered-off endpoint `c` (`NodeOfflineSteps commit_fn c`) never disrupts connectivity between any other pair of active peers `u <> v`.
2. **Durable SQLite Anti-Rollback Across Reboots (`endpoint_reboot_preserves_anti_rollback`):** Endpoints MUST persist `nd_max_epoch` durably (e.g., `fsync`-backed SQLite) so that losing volatile RAM / kernel WireGuard peer tables on reboot (`reboot_node`) still strictly rejects replayed stale snapshots or deltas at `<= nd_max_epoch`.
3. **Dual-Clock Monotonic Lease Enforcement for RTC-less Raspberry Pis (`pi_wall_clock_skew_bypass_diagnosis`, `monotonic_lease_defeats_rtc_skew`):**
   - `pi_wall_clock_skew_bypass_diagnosis` proves that a naive wall-clock check (`wall_time <= kt_expires_at`) fails open when a Raspberry Pi boots without an RTC at `1970-01-01` (`wall_time = 0`), accepting tables expired arbitrarily long ago.
   - Endpoints MUST enforce the dual-clock check `lease_valid_dual` (`wall_time <= kt_expires_at /\ mono_elapsed <= kt_expires_at - kt_issued_at`), where `mono_elapsed` is measured from `CLOCK_MONOTONIC` / `CLOCK_BOOTTIME` since the table was received. Under `SysInv`, `kt_expires_at - kt_issued_at <= LEASE_TTL`, guaranteeing fail-closed expiry within `<= LEASE_TTL` regardless of `wall_time = 0` or backwards NTP jumps, while fast wall clocks also fail closed safely.
4. **SD Card Loss & Key Replacement (`sd_loss_revoke_and_reenroll_isolates_old_key`):** When a Pi's SD card dies or is stolen, NOC revokes `old_nid`/`old_pk` (`Step_RevokeNode`) and enrolls the replacement Pi with a fresh `new_pk` (`Step_EnrollNode`). The lost key is permanently isolated across all synced peers and (within `LEASE_TTL`) even across partitioned peers, while the replacement Pi immediately achieves full bidirectional `DirectP2P` connectivity.
5. **Bounded Rooted-Endpoint Blast Radius (`compromised_endpoint_blast_radius_bounded`):** Even if an adversary achieves root on a subscriber Pi and floods forged control tables, forged deltas, spoofed packets, and post-revocation direct/relayed traffic, honest peers' key tables remain authentic and well-formed, WireGuard cryptokey routing prevents IP spoofing across peers, and NOC revocation cuts off the compromised key on every synced peer immediately and on every partitioned peer within `LEASE_TTL`.

### 6.9 A/B Rootfs Automated Upgrades & Crash-Safe `/data` + `OverlayFS` (`ABUpdateCrashSafety.v`)
Because retro-computing subscribers routinely power off Raspberry Pi endpoints by pulling the plug—and because unattended OTA upgrades must never brick remote boxes—`ABUpdateCrashSafety.v` formalizes the exact `raspi-alpine` bootloader + storage crash-safety architecture:
1. **Inactive-Only Flashing & Permanent Good-Slot Invariant (`ab_flash_preserves_active_slot`, `ab_at_least_one_good_slot_invariant`):** The OTA updater only executes when the running slot booted cleanly (`ab_booted_ok = true`), verifies signatures (`sig_verified = true`), and writes strictly to `other_slot ab_running`. Across arbitrary mid-flash power cuts (`SlotPartialFlash`), bad OTAs (`SlotBad`), and `uboot.dat` CRC32 corruptions (`UDCorrupt`), at least one of `SlotA` or `SlotB` ALWAYS remains `SlotGood`.
2. **Exact `raspi-alpine` `uboot.dat` Rollback & CRC32 Recovery (`ab_bad_ota_rolls_back_in_two_boots`, `ab_bad_ota_rolls_back_from_a_to_b`, `ab_corrupt_uboot_dat_recovers_to_slot_a`, `ab_corrupt_uboot_dat_recovers_to_slot_b_in_three_boots`):** Modeling the exact 1024-byte CRC32-protected `uboot.dat` and `boot.cmd` `BOOT_LIMIT := 2` state machine proves symmetric 2-failure rollback (Boot 3 deterministically switches back to the good slot and resets counter to `0`), 1-boot recovery on `UDCorrupt` whenever `SlotA = SlotGood`, and guaranteed 3-boot recovery onto `SlotB` even if `uboot.dat` corrupts while only `SlotB = SlotGood`. Only `/usr/bin/endpoint` after healthy startup may call `AB_ConfirmBoot` to reset the boot counter to `0`.
3. **Immutable Read-Only Rootfs + Power-Pull-Safe `/data` SQLite + `OverlayFS` (`power_pull_preserves_ro_rootfs`, `power_pull_preserves_committed_db_and_rolls_back_in_flight`, `committed_tx_durable_across_power_pull`, `overlay_upgrade_visible_when_unshadowed`, `overlay_persisted_data_survives_upgrade`):**
   - Mounting rootfs slots read-only (`fs_lower_ro`) keeps the OS image 100% immutable across arbitrary power pulls.
   - Persisting SQLite on `/data` ext4 (`data=journal,commit=1`) with `journal_mode=DELETE` and `synchronous=FULL` guarantees zero lost committed transactions and deterministic pre-transaction rollback on sudden power pull—even after uncommitted dirty page writes—while volatile `/var/log` and `/run` live purely in `tmpfs` (`fs_tmpfs`).
   - Keeping system configs unshadowed in `/data/etc` (`fs_upper_data p = None`) ensures A/B lowerdir rootfs upgrades take effect immediately while persisted `/data` identity/configuration (`Some v`) survives every upgrade untouched.

---

## 7. Building & Verifying the Formalization

Requires **Rocq 9.3.0** (`rocq` CLI). From the repository root:

```bash
cd formal
make verify
```

`make verify` runs three stages:
1. `make all` — Compiles `Types.v`, `KeyTable.v`, `AllocationTTL.v`, `DistributedNetwork.v`, `Proofs.v`, `CRDT.v`, `MerkleGossip.v`, `RaftCoord.v`, `CoordFailure.v`, `EndpointFailure.v`, `ABUpdateCrashSafety.v`, and `Verify.v`.
2. `make check` — Runs the standalone `rocq check` kernel verifier across all twelve `.vo` object files.
3. Re-runs `Verify.v` and prints `Closed under the global context` for all **90 theorems**, confirming zero axioms and zero admitted proofs.

To clean compiled artifacts:

```bash
cd formal && make clean
```
