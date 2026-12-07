# Retrocomp Network (RCN) — Formal Mathematical Model & Verification

This document specifies the mathematical model of the **Retrocomp Network (RCN)** distributed public-key overlay network, formalized and machine-checked in **Rocq 9.3.0** (`Corelib` only, **zero axioms**, zero external library dependencies) under `formal/`.

All symbol names, state records, operational transitions, and theorem identifiers below correspond verbatim to the compiled modules:

| Module | File | Role |
| :--- | :--- | :--- |
| `RCN.Types` | `formal/Types.v` | Core identifier domains (including `MLKEMPubKey` & `MLKEMCommit`), 3-constructor `TransitMode` (`DirectP2P | BlindRelay | CentralCoord`), `Nat.compare` order lemmas, IPv4 arithmetic, RFC1918 `10.0.0.0/8` subnet partition, CIDR bug proofs |
| `RCN.KeyTable` | `formal/KeyTable.v` | Peer records (with Option A ML-KEM commitment & key fields), strictly ascending `SortedByNodeId` canonical order (`upsert_peer`), `lease_valid` (`kt_issued_at < kt_expires_at /\ now <= kt_expires_at`), incremental `KeyTableDelta` / `apply_delta` / `DeltaValidFor`, `WF_KeyTable commit_fn` (including `pr_mlkem_commit` uniqueness), `RevCert` / `RevocationGSet`, cryptokey routing lookups |
| `RCN.AllocationTTL` | `formal/AllocationTTL.v` | Dynamic client IP exponential TTL state machine and reclamation bounds |
| `RCN.DistributedNetwork` | `formal/DistributedNetwork.v` | Asynchronous distributed state space (discrete clock + full snapshots + signed incremental deltas `DeltaMsg`/`net_deltas` + direct P2P + blind relay + Option A ML-KEM commitment binding + `option KeyTable` / `nd_rev_set` in `NodeState`) and 29-rule small-step operational semantics (including `Step_NodeReboot`, `Step_MergeRevocation`, `Step_CompromisedActiveSpoof`) |
| `RCN.Proofs` | `formal/Proofs.v` | Global 15-field inductive invariant (`SysInv commit_fn`) and 23 distributed safety, security, Option A ML-KEM commitment & key uniqueness, lease-bounded revocation, CRDT revocation monotonicity, genuine reachability-inductive `no_central_data_transit`, incremental delta sync, and connectivity theorems |
| `RCN.CRDT` | `formal/CRDT.v` | State-based join-semilattice CRDTs: `RevocationGSet` (immediate out-of-band cutoff), `LocatorLWWMap` (STUN/NAT underlay churn orthogonality), and `LivenessMaxReg` (no false neglect revocations) |
| `RCN.MerkleGossip` | `formal/MerkleGossip.v` | Binary Merkle trees over `PeerRecord` leaves, 5-field `SignedMerkleRoot` (`smr_epoch`, `smr_issued`, `smr_expires`, `smr_leaf_count`, `smr_root`) with strict epoch increase, explicit inclusion-proof verification (`verify_leaf_proof`), and anti-entropy `IHAVE`/`IWANT` reconciliation soundness under explicit `HashInjective` (zero axioms) |
| `RCN.RaftCoord` | `formal/RaftCoord.v` | Multi-node Raft consensus for split `coord` clusters: constructive pigeonhole `quorum_intersection`, genuine `raft_election_safety` (from quorum intersection + single vote per term, zero baked-in guard), Section 5.4.1 `log_up_to_date` voting check, Figure 2 Rule 3 conflict-only overwrite, Log Matching, Leader Completeness, cross-state `raft_committed_entry_unique`, and cross-state linearizable `KeyTable` State Machine Safety with monotonic `ApplyCmdWF` |
| `RCN.CoordFailure` | `formal/CoordFailure.v` | Coordinator crash/outage semantics (`CoordDownStep`/`CoordDownSteps`), lease-window P2P survival (`DirectP2P` & `BlindRelay`), deterministic fail-closed expiry, coordinated recovery, stale-backup rollback lockout, honest `BackupRestore` + `BumpEpoch` revocation safety (with counterexample witness when a stale backup drops revocations), and `Reachable` `SysState` out-of-band `Step_MergeRevocation` enforcement during outage |
| `RCN.EndpointFailure` | `formal/EndpointFailure.v` | Endpoint failure modes: crash/offline isolation (`NodeOfflineStep`/`NodeOfflineSteps`), real `Step_NodeReboot` durable anti-rollback & cold-boot re-hydration (`kt_epoch = nd_max_epoch` iff `nd_local_table = None`), Raspberry Pi no-RTC clock-skew bypass diagnosis & hardened `lease_valid_dual` (`kt_issued_at < kt_expires_at`), SD card loss revoke+reenroll safety, and bounded compromised endpoint blast radius (including active enrolled `Step_CompromisedActiveSpoof` foreign `src_ip` rejection) |
| `RCN.ABUpdateCrashSafety` | `formal/ABUpdateCrashSafety.v` | Exact `raspi-alpine` U-Boot `uboot.dat` CRC32 + `BOOT_LIMIT := 2` A/B rootfs OTA state machine with authentic `OTASigValid` binding & guarded `AB_ConfirmBoot`, plus multi-step SQLite `DELETE`/`synchronous=FULL` crash phases (`TxWritingJournal`, `TxWritingDB`, `TxUnlinkingJournal`), immutable read-only lowerdir rootfs, and OverlayFS copy-up shadowing & whiteouts (`UAbsent | UFile | UWhiteout`) |
| `RCN.Verify` | `formal/Verify.v` | `Print Assumptions` audit over all 101 exported theorems across all 12 modules |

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

Every table minted by the coordination server at global clock time `t = sys_time` sets `kt_issued_at := t` and `kt_expires_at := t + LEASE_TTL` (so `kt_issued_at < kt_expires_at` holds unconditionally). Nodes enforce fail-closed lease validity `lease_valid sys_time kt := kt.kt_issued_at < kt.kt_expires_at /\ sys_time <= kt.kt_expires_at` (matching `ExpiresAtUnix > IssuedAtUnix` in Go) on synchronization, sending, and receiving.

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
   - **Canonical Ascending Order (`SortedByNodeId T.kt_entries`):** `T.kt_entries` is strictly sorted by ascending `pr_node` (matching `pkg/keytable/delta.go`), which directly implies `NoDup(map pr_node T.kt_entries)`;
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
   - **Global ML-KEM Commitment Uniqueness (matching `ErrDuplicateMLKEMCommitment`):**
     ```text
     ∀ r1, r2 ∈ T.kt_entries, ∀ h ∈ H,
       r1.pr_mlkem_commit = Some h ∧ r2.pr_mlkem_commit = Some h → r1 = r2
     ```
   - **Non-Degenerate Lease Window for Issued Tables:** `0 < T.kt_epoch -> T.kt_issued_at < T.kt_expires_at`.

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

Pure delta application `apply_delta (base : KeyTable) (d : KeyTableDelta) : KeyTable` removes all nodes listed in `kd_removals` from `base.(kt_entries)` (`remove_nodes_from_list`), inserts or replaces records from `kd_upserts` in **canonical strictly ascending `pr_node` order** (`upsert_peers` / `upsert_peer`, matching `pkg/keytable/delta.go`), and updates `kt_epoch := d.(kd_new_epoch)`, `kt_issued_at := d.(kd_issued_at)`, and `kt_expires_at := d.(kd_expires_at)`. Because `Step_EnrollNode` also inserts via `upsert_peer`, `apply_delta_single_enroll_sound` proves that a single-enrollment delta (`kd_upserts = [new_rec], kd_removals = []`) produces the exact post-enrollment table on ANY non-empty sorted table, and `apply_delta_preserves_wf` proves directly (by unfolding `apply_delta`) that well-formedness and `SortedByNodeId` are preserved.

A delta `d` is valid between authentic tables `base` and `next` (`DeltaValidFor commit_fn base next d`) iff:

```text
d.kd_base_epoch = base.kt_epoch
  ∧ base.kt_epoch < d.kd_new_epoch
  ∧ d.kd_issued_at < d.kd_expires_at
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

Data-plane transit modes are modeled by a 3-constructor algebraic type in `Types.v` (including a forbidden `CentralCoord` constructor so `no_central_data_transit` is proved by genuine reachability induction rather than a 2-constructor tautology):

```coq
Inductive TransitMode : Type :=
| DirectP2P
| BlindRelay
| CentralCoord.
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
   - `nd_local_table : option KeyTable` — Currently installed in-memory WireGuard peer table (`None` upon initial enrollment or after `Step_NodeReboot` until re-hydrated via `Step_NodeSync`).
   - `nd_max_epoch : nat` — Persisted monotonic high-water mark of accepted key-table epochs (survives `Step_NodeReboot`).
   - `nd_rev_set : RevocationGSet` — Persisted out-of-band CRDT revocation set (survives `Step_NodeReboot`, updated by `Step_MergeRevocation`, checked in `Step_ReceiveDirect`, `Step_SendDirect`, `Step_SendViaBlindRelay`).
   - `nd_delivered : list DataPacket` — History of data packets accepted and delivered by the node's WireGuard layer (volatile; cleared on `Step_NodeReboot`).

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

3. **Outsider, Untrusted-Relay & Active Compromised-Endpoint Data-Plane Spoofing:**
   - `Step_AdversarySpoofData` allows an active attacker (including a malicious blind relay) holding any public key `adv_pk` never admitted by the server (`~ In adv_pk srv_ever_keys`) to inject arbitrary data packets claiming any `src_ip`, `dst_ip`, `recv_pk`, `payload`, and non-central `dp_mode` (`mode <> CentralCoord`).
   - `Step_CompromisedActiveSpoof` allows an **active, enrolled, unrevoked** compromised endpoint `nid` (using its own legitimate `nd_pubkey`) to craft a packet with an **arbitrary spoofed `spoofed_src_ip`** (for example, another peer's overlay IP) onto `net_data`. WireGuard cryptokey routing (`peer_owns_ip sender_rec pkt.dp_src_ip` in `Step_ReceiveDirect`) still causes honest receivers to reject any packet whose `dp_src_ip` is not owned by `nd_pubkey`.

4. **Post-Revocation Compromised-Key Flooding (Direct & Relayed):**
   - `Step_RevokedOrCompromisedSend` and `Step_RevokedOrCompromisedSendRelay` allow an adversary who has compromised a revoked or rotated-away private key `(pk, e_rev, t_rev) ∈ srv_revoked` to continue injecting packets signed under `pk`—either directly onto `net_data` (with any `mode <> CentralCoord`) or through `net_relay` (`BlindRelay`)—with arbitrary `src_ip`, `dst_ip`, `recv_pk`, and `payload` at any time after revocation.

**Cryptographic Assumption (Idealized Signature / WireGuard Binding):**
- Forged control messages carry `cm_signed = false` (EUF-CMA unforgeability of the coordination server's versioned hybrid signature suite; see Section 6.1).
- In the data plane, `dp_sender_pk` denotes the authenticated WireGuard static public key verified by the Noise_IKpsk2 handshake; an adversary or blind relay cannot forge packets under an honest node's uncompromised private key.

---

## 4. Small-Step Operational Semantics (`DistributedNetwork.v`)

The single-step relation `Step (commit_fn : MLKEMPubKey -> MLKEMCommit) : SysState -> SysState -> Prop`, its reflexive-transitive closure `Steps commit_fn : SysState -> SysState -> Prop` (`Steps_Refl`, `Steps_Snoc`), and reachability `Reachable commit_fn st := Steps commit_fn init_state st` are universally parameterized over an arbitrary commitment function `commit_fn`.

All **29 transitions** of `Step commit_fn` are summarized below:

| # | Transition | Category | Key Preconditions / Guards | State Effect |
| :-: | :--- | :--- | :--- | :--- |
| 1 | `Step_EnrollNode` | Server Control | `nodes nid = None`; `lookup_by_node srv_table nid = None`; `pk ∉ srv_ever_keys`; `is_mgmt_ip mgmt_ip`; `ip_unused srv_table mgmt_ip`; optional `commit_opt` globally unique across `srv_table` | `srv_epoch++`; mint table with `kt_issued_at := sys_time`, `kt_expires_at := sys_time + LEASE_TTL` inserting `PeerRecord` via canonical sorted `upsert_peer` (`pr_client_ips = []`, `pr_mlkem_commit := commit_opt`, `pr_mlkem_key := None`); add `pk` to `srv_ever_keys`; init `NodeState` with `nd_local_table := None`, `nd_max_epoch := 0`, `nd_rev_set := []`; emit signed `ControlMsg` |
| 2 | `Step_AllocateClientIP` | Server Control | `lookup_by_node srv_table nid = Some r`; `is_client_ip client_ip`; `ip_unused srv_table client_ip` | `srv_epoch++`; mint leased table prepending `client_ip` to `nid`'s `pr_client_ips`; append to `srv_history`; emit signed `ControlMsg` |
| 3 | `Step_ReleaseClientIP` | Server Control | `lookup_by_node srv_table nid = Some r`; `In client_ip r.(pr_client_ips)` | `srv_epoch++`; mint leased table removing `client_ip` from `nid`'s `pr_client_ips`; append to `srv_history`; emit signed `ControlMsg` |
| 4 | `Step_UpdateUnderlay` | Server Control | `lookup_by_node srv_table nid = Some r` | `srv_epoch++`; mint leased table updating `nid`'s `pr_underlay` to `new_underlay`; append to `srv_history`; emit signed `ControlMsg` |
| 5 | `Step_RevokeNode` | Server Control | `lookup_by_node srv_table nid = Some r` | `srv_epoch++`; mint leased table removing `nid` from `kt_entries`; record `(r.pr_pubkey, new_epoch, sys_time)` in `srv_revoked`; emit signed `ControlMsg` |
| 6 | `Step_KeyRotate` | Server Control | `lookup_by_node srv_table nid = Some r`; `nodes nid = Some nd`; `new_pk ∉ srv_ever_keys` | `srv_epoch++`; mint leased table replacing `nid`'s key with `new_pk` and update `nd.nd_pubkey`; record `(r.pr_pubkey, new_epoch, sys_time)` in `srv_revoked`; add `new_pk` to `srv_ever_keys`; emit signed `ControlMsg` |
| 7 | `Step_SetMLKEMCommitment` | Server Control (Option A) | `lookup_by_node srv_table nid = Some r`; `forall r' ∈ srv_table, r'.pr_node <> nid -> r'.pr_mlkem_commit <> Some h` | `srv_epoch++`; mint leased table setting `pr_mlkem_commit := Some h` for `nid` (preserving `pr_mlkem_key` if `r.pr_mlkem_commit = Some h`, clearing `pr_mlkem_key := None` when the commitment changes, matching `coord/store/store.go`); append to `srv_history`; emit signed `ControlMsg` |
| 8 | `Step_RegisterMLKEMKey` | Server Control (Option A) | `lookup_by_node srv_table nid = Some r`; `r.(pr_mlkem_commit) = Some h`; `commit_fn mk = h`; `forall r' ∈ srv_table, r'.pr_node <> nid -> r'.pr_mlkem_key <> Some mk` | `srv_epoch++`; mint leased table registering `pr_mlkem_key := Some mk` for `nid`; append to `srv_history`; emit signed `ControlMsg` |
| 9 | `Step_RefreshLease` | Server Control | *(none)* | `srv_epoch++`; re-sign current `kt_entries` with fresh lease `kt_issued_at := sys_time`, `kt_expires_at := sys_time + LEASE_TTL`; append to `srv_history`; emit signed `ControlMsg` |
| 10 | `Step_PublishDelta` | Server Control (Delta) | `base ∈ srv_history`; `next ∈ srv_history`; `DeltaValidFor commit_fn base next d` | Emit signed `DeltaMsg` `{ dm_signed := true; dm_delta := d; dm_target := next }` onto `net_deltas` (`server` unchanged) |
| 11 | `Step_Tick` | Clock | *(none)* | Advance global discrete clock `sys_time := S sys_time` (all other state unchanged) |
| 12 | `Step_NodeSync` | Node Control | `nodes nid = Some nd`; `cm ∈ net_ctrl`; `cm.cm_signed = true`; `lease_valid sys_time cm.cm_table`; (`nd_max_epoch < kt_epoch` OR (`nd_local_table = None /\ nd_max_epoch = kt_epoch`)) | Install `nd_local_table := Some cm.cm_table` and advance `nd_max_epoch := cm.cm_table.kt_epoch` (allows cold-boot re-hydration at exact `nd_max_epoch` ONLY when `nd_local_table = None`; strictly rejects `< nd_max_epoch`) |
| 13 | `Step_NodeSyncDelta` | Node Control (Delta) | `nodes nid = Some nd`; `nd_local_table = Some local_kt`; `dm ∈ net_deltas`; `dm.dm_signed = true`; `kd_base_epoch = nd_max_epoch`; `nd_max_epoch < kd_new_epoch`; `kd_issued_at < kd_expires_at`; `sys_time <= kd_expires_at`; `apply_delta local_kt dm_delta = dm_target` | Install `nd_local_table := Some (apply_delta local_kt dm_delta)` and advance `nd_max_epoch := dm_delta.kd_new_epoch` |
| 14 | `Step_NodeReboot` | Endpoint Lifecycle | `nodes nid = Some nd` | Wipe volatile state (`nd_local_table := None`, `nd_delivered := []`) while preserving durable `nd_id`, `nd_pubkey`, `nd_max_epoch`, and `nd_rev_set` (`server` unchanged) |
| 15 | `Step_MergeRevocation` | CRDT Gossip | `nodes nid = Some nd`; every signed cert `c ∈ gossip` has `(c.rc_pubkey, c.rc_epoch, t_rev) ∈ srv_revoked` | Merge `nd_rev_set := gset_merge nd.nd_rev_set gossip` (`server` unchanged) |
| 16 | `Step_SendDirect` | Data Plane | `nodes nid = Some nd`; `nd_local_table = Some local_kt`; `lease_valid sys_time local_kt`; `lookup_by_key local_kt nd_pubkey = Some self_rec`; `~ gset_revoked nd_rev_set nd_pubkey`; `peer_owns_ip self_rec src_ip`; `lookup_by_ip local_kt dst_ip = Some peer_rec`; `~ gset_revoked nd_rev_set peer_rec.pr_pubkey` | Emit `DataPacket` with `dp_sender_pk = nd_pubkey`, `dp_receiver_pk = peer_rec.pr_pubkey`, `dp_mode = DirectP2P` onto `net_data` (`server` unchanged) |
| 17 | `Step_SendViaBlindRelay` | Data Plane (Relay) | Same guards as `Step_SendDirect` (including `lease_valid` and `~ gset_revoked`) | Emit `DataPacket` with `dp_sender_pk = nd_pubkey`, `dp_receiver_pk = peer_rec.pr_pubkey`, `dp_mode = BlindRelay` onto `net_relay` (`server` unchanged) |
| 18 | `Step_BlindRelayForward` | Data Plane (Relay) | `pkt ∈ net_relay`; `pkt.dp_mode = BlindRelay` | Forward opaque ciphertext `pkt` unmodified from `net_relay` to `net_data` (`server` and `nodes` unchanged) |
| 19 | `Step_ReceiveDirect` | Data Plane | `nodes nid = Some nd`; `nd_local_table = Some local_kt`; `pkt ∈ net_data`; `lease_valid sys_time local_kt`; `pkt.dp_receiver_pk = nd_pubkey`; `lookup_by_key local_kt pkt.dp_sender_pk = Some sender_rec`; `~ gset_revoked nd_rev_set pkt.dp_sender_pk`; `peer_owns_ip sender_rec pkt.dp_src_ip`; `lookup_by_key local_kt nd_pubkey = Some self_rec`; `~ gset_revoked nd_rev_set nd_pubkey`; `peer_owns_ip self_rec pkt.dp_dst_ip` | Append `pkt` (whether `DirectP2P` or `BlindRelay`) to `nd.nd_delivered` (`server` unchanged) |
| 20 | `Step_CompromisedActiveSpoof` | Adversary | `nodes nid = Some nd`; `In r st.(server).(srv_table).(kt_entries)`; `r.(pr_node) = nid`; `nd.(nd_pubkey) = r.(pr_pubkey)`; `mode <> CentralCoord` | Enrolled active compromised node injects `DataPacket` with `dp_sender_pk = nd.nd_pubkey` and arbitrary `spoofed_src_ip`, `dst_ip`, `recv_pk`, `payload`, `mode` onto `net_data` |
| 21 | `Step_RevokedOrCompromisedSend` | Adversary | `(pk, e_rev, t_rev) ∈ srv_revoked`; `mode <> CentralCoord` | Inject `DataPacket` with `dp_sender_pk = pk`, arbitrary `recv_pk, src_ip, dst_ip, payload, mode` into `net_data` |
| 22 | `Step_RevokedOrCompromisedSendRelay` | Adversary | `(pk, e_rev, t_rev) ∈ srv_revoked` | Inject `DataPacket` with `dp_sender_pk = pk`, arbitrary `recv_pk, src_ip, dst_ip, payload`, `dp_mode = BlindRelay` into `net_relay` |
| 23 | `Step_AdversaryForgeControl` | Adversary | *(none)* | Inject arbitrary `forged_table` with `cm_signed = false` into `net_ctrl` |
| 24 | `Step_AdversaryForgeDelta` | Adversary | *(none)* | Inject arbitrary `forged_delta` and `forged_target` with `dm_signed = false` into `net_deltas` |
| 25 | `Step_AdversarySpoofData` | Adversary | `adv_pk ∉ srv_ever_keys`; `mode <> CentralCoord` | Inject `DataPacket` with `dp_sender_pk = adv_pk`, arbitrary `recv_pk, src_ip, dst_ip, payload, mode` into `net_data` |
| 26 | `Step_NetworkDropCtrl` | Network Fault | `net_ctrl = l1 ++ cm :: l2` | Remove `cm` from `net_ctrl` (`net_ctrl := l1 ++ l2`) |
| 27 | `Step_NetworkDropDelta` | Network Fault | `net_deltas = l1 ++ dm :: l2` | Remove `dm` from `net_deltas` (`net_deltas := l1 ++ l2`) |
| 28 | `Step_NetworkDropData` | Network Fault | `net_data = l1 ++ pkt :: l2` | Remove `pkt` from `net_data` (`net_data := l1 ++ l2`) |
| 29 | `Step_NetworkDropRelay` | Network Fault | `net_relay = l1 ++ pkt :: l2` | Remove `pkt` from `net_relay` (`net_relay := l1 ++ l2`) |

---

## 5. Inductive Invariant & Verified Theorems

### 5.1 Global Inductive Invariant (`SysInv` in `Proofs.v`)

The core verification result is `SysInv_reachable : forall commit_fn st, Reachable commit_fn st -> SysInv commit_fn st`, established by proving `SysInv_init` and `SysInv_step` across all **29 transitions** (including `Step_NodeReboot`, `Step_MergeRevocation`, and `Step_CompromisedActiveSpoof`). `SysInv commit_fn st` bundles **15 structural invariants**:

1. `inv_empty_in_history` — `empty_key_table ∈ srv_history`.
2. `inv_srv_table_in_history` — The server's current `srv_table` is in `srv_history`.
3. `inv_srv_epoch` — `srv_table.kt_epoch = srv_epoch`.
4. `inv_history_wf` — Every key table ever published in `srv_history` satisfies `WF_KeyTable commit_fn` (including `SortedByNodeId`, Option A ML-KEM commitment binding, ML-KEM key uniqueness, ML-KEM commitment uniqueness, and `0 < kt_epoch -> kt_issued_at < kt_expires_at`).
5. `inv_history_epochs` — Every table in `srv_history` has `kt_epoch <= srv_epoch`.
6. `inv_history_times` — Every table `kt ∈ srv_history` satisfies `kt.kt_issued_at <= sys_time` and `kt.kt_expires_at <= kt.kt_issued_at + LEASE_TTL`.
7. `inv_history_keys_ever` — Every `pr_pubkey` in every historical table belongs to `srv_ever_keys`.
8. `inv_revoked_meta` — Every `(pk, e_rev, t_rev) ∈ srv_revoked` satisfies `pk ∈ srv_ever_keys`, `e_rev <= srv_epoch`, and `t_rev <= sys_time`.
9. `inv_revoked_enforced` — For every `(pk, e_rev, t_rev) ∈ srv_revoked` and every `kt ∈ srv_history` with `e_rev <= kt.kt_epoch`, `lookup_by_key kt pk = None`.
10. `inv_revoked_pre_expiry` — For every `(pk, e_rev, t_rev) ∈ srv_revoked` and every pre-revocation table `kt ∈ srv_history` with `kt.kt_epoch < e_rev`, `kt.kt_expires_at <= t_rev + LEASE_TTL`.
11. `inv_signed_ctrl_in_history` — Every signed message in `net_ctrl` (`cm_signed = true`) carries a table in `srv_history`.
12. `inv_signed_delta_in_history` — Every signed delta in `net_deltas` (`dm_signed = true`) has some authentic `base ∈ srv_history` and authentic `dm_target ∈ srv_history` satisfying `DeltaValidFor commit_fn base dm_target dm_delta`.
13. `inv_net_relay_mode` — Every in-flight packet queued in `net_relay` carries `dp_mode = BlindRelay`.
14. `inv_net_data_no_central` — Every in-flight packet in `net_data` carries `dp_mode = DirectP2P \/ dp_mode = BlindRelay` (never `CentralCoord`).
15. `inv_nodes` — Every enrolled node `nd` satisfies: (a) whenever `nd_local_table = Some kt`, `kt ∈ srv_history` and `kt.kt_epoch = nd_max_epoch`; (b) `nd_max_epoch <= srv_epoch`; (c) every signed cert in `nd_rev_set` corresponds to an authentic revocation in `srv_revoked`; and (d) every delivered packet in `nd_delivered` carries `dp_mode = DirectP2P \/ dp_mode = BlindRelay` and was authenticated against some historical `kt ∈ srv_history` where `lookup_by_key kt dp_sender_pk = Some sender_rec` and `peer_owns_ip sender_rec dp_src_ip`.

---

### 5.2 Complete Catalog of All 101 Verified Theorems

All **101 theorems** listed in `formal/Verify.v` are verified **Closed under the global context** (zero axioms, zero `Admitted`).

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

#### B. Key Table, Lease Bounds, Canonical Delta Sync & Cryptokey Routing (`KeyTable.v` — 9 Theorems)

| # | Theorem Name | What It Proves & Engineering Significance |
| :-: | :--- | :--- |
| 8 | `LEASE_TTL_pos` | `0 < LEASE_TTL` (`LEASE_TTL := 24`), guaranteeing every freshly issued table has a positive non-trivial validity window. |
| 9 | `peer_owns_ipb_iff` | Equivalence of boolean `peer_owns_ipb` and propositional `peer_owns_ip`; ensures executable lookup filters match specification. |
| 10 | `lookup_by_node_complete` | Under `WF_KeyTable`, every member record is uniquely found by `pr_node`. |
| 11 | `lookup_by_key_complete` | Under `WF_KeyTable`, every member record is uniquely found by `pr_pubkey`. |
| 12 | `lookup_by_ip_complete` | Under `WF_KeyTable`, any overlay IP owned by a member resolves deterministically to that record. |
| 13 | `cryptokey_routing_unique_owner` | No two distinct peers can claim the same overlay IP (`AllowedIPs` unambiguity). |
| 14 | `mgmt_ip_authenticates_node` | Under `WF_KeyTable`, a management-subnet IP uniquely binds to one `PeerRecord`, its exact `pr_mgmt_ip`, its `pr_node`, and its `pr_pubkey`—establishing the mathematical precondition under which WireGuard source-IP authentication for gRPC calls is sound. |
| 15 | `apply_delta_preserves_wf` | Unfolds `apply_delta` directly and proves that removing `kd_removals` and upserting `kd_upserts` via canonical sorted `upsert_peer` preserves both `SortedByNodeId` and full `WF_KeyTable commit_fn`. |
| 16 | `apply_delta_single_enroll_sound` | Proves that on ANY sorted well-formed table (including non-empty tables), applying a single-enrollment delta (`kd_upserts = [new_rec]`, `kd_removals = []`) produces the exact same canonical table as `Step_EnrollNode`'s `upsert_peer`, satisfying `DeltaValidFor`. |

#### C. Dynamic IP Allocation TTL State Machine (`AllocationTTL.v` — 7 Theorems)

| # | Theorem Name | What It Proves & Engineering Significance |
| :-: | :--- | :--- |
| 17 | `bucket_days_bounds` | Every valid bucket index `0 ≤ i ≤ 5` has TTL in `[2, 365]` days. |
| 18 | `bucket_days_strictly_increasing` | Bucket durations are strictly increasing across indices `0..5`. |
| 19 | `ttl_step_preserves_bounds` | Any non-deallocating `ttl_step` transition keeps the bucket index within `0..5`. |
| 20 | `ttl_healthy_monotone` | A healthy period never decreases bucket index or TTL duration. |
| 21 | `ttl_healthy_saturates_at_365` | Bucket `5` (`365` days) is a fixed point under healthy periods (no out-of-bounds growth). |
| 22 | `ttl_unhealthy_dealloc_bound` | From any bucket `idx <= 5`, `S idx <= 6` consecutive unhealthy periods guarantee deallocation (`None`). |
| 23 | `ttl_max_reclamation_days` | Worst-case step-down reclamation from bucket `5` takes exactly **596 days** (`365+148+54+20+7+2`). |

#### D. Distributed Protocol Safety, Security, Option A ML-KEM Binding, Incremental Delta Sync, Partitioned Revocation & Connectivity (`Proofs.v` — 23 Theorems)

| # | Theorem Name | What It Proves & Engineering Significance |
| :-: | :--- | :--- |
| 24 | `SysInv_reachable` | Global 15-field inductive invariant holds in every state reachable from `init_state` across all 29 `Step` transitions (including `Step_NodeReboot`, `Step_MergeRevocation`, and `Step_CompromisedActiveSpoof`). |
| 25 | `reachable_server_wf` | For every `commit_fn`, in every reachable state, `srv_table` and all tables in `srv_history` satisfy `WF_KeyTable commit_fn` (including `SortedByNodeId` and commitment uniqueness), and every signed message in `net_ctrl` came from `srv_history`. |
| 26 | `reachable_nodes_authentic_and_wf` | Even under active `Step_AdversaryForgeControl`, whenever `nd_local_table = Some kt`, `kt` is an authentic server-minted, well-formed key table (`WF_KeyTable commit_fn`). |
| 27 | `node_epoch_monotone_step` | No single transition (including `Step_NodeReboot`) ever decreases a node's `nd_max_epoch` (anti-rollback per step). |
| 28 | `node_epoch_monotone` | Across any multi-step trace `Steps commit_fn st st'`, `nd_max_epoch` is monotonically non-decreasing (defeats stale signed key-table replays). |
| 29 | `node_rev_set_monotone_step` | No single transition (including `Step_NodeReboot`) ever removes a revocation from `nd_rev_set`. |
| 30 | `node_rev_set_monotone` | Across any multi-step trace `Steps commit_fn st st'`, `gset_revoked nd.(nd_rev_set) pk` is permanently preserved. |
| 31 | `clock_monotone_step` | No single transition ever moves the global clock `sys_time` backward. |
| 32 | `clock_monotone` | Across any multi-step trace `Steps commit_fn st st'`, `sys_time` is monotonically non-decreasing. |
| 33 | `no_central_data_transit` | Genuine reachability induction over the 3-constructor `TransitMode` (`DirectP2P | BlindRelay | CentralCoord`): every delivered packet AND every in-flight packet in `net_data` satisfies `(dp_mode = DirectP2P \/ dp_mode = BlindRelay) /\ dp_mode <> CentralCoord`, and every transition mutating `net_data`, `net_relay`, or any node's `nd_delivered` leaves `server` completely unchanged. |
| 34 | `no_central_data_termination` | Even with DERP-style `BlindRelay` fallback: (1) every data-plane or relay transition leaves every field of `server` (`srv_epoch`, `srv_table`, `srv_revoked`, `srv_ever_keys`, `srv_history`) completely untouched; (2) every packet queued in `net_relay` is tagged `BlindRelay`; and (3) any outsider/relay-forged packet under an unregistered key can never be delivered. |
| 35 | `delivered_packet_source_authenticated` | Every delivered packet (direct or relayed) was authenticated against an authentic `WF_KeyTable commit_fn` in `srv_history` where `dp_sender_pk` uniquely owns `dp_src_ip` (no IP spoofing across peers, even under `Step_CompromisedActiveSpoof`). |
| 36 | `outsider_cannot_deliver` | No packet sent by an unknown key (`~ In dp_sender_pk srv_ever_keys`) can ever be delivered to any node, even under `Step_AdversarySpoofData`. |
| 37 | `revocation_enforced_after_sync` | Once `(pk, e_rev, t_rev) ∈ srv_revoked`: (a) every authentic table at epoch ≥ `e_rev` omits `pk`, and (b) any node with `e_rev <= nd_max_epoch` can neither deliver any new packet from `pk` (direct or relayed, even under `Step_RevokedOrCompromisedSend` / `Step_RevokedOrCompromisedSendRelay`) nor route outbound traffic to `pk`. |
| 38 | `bounded_revocation_under_partition` | Once `t_rev + LEASE_TTL < sys_time`, **every** node `v`—even a completely eclipsed/partitioned node that never synced to `e_rev`—either has no table, already synced (`e_rev <= nd_max_epoch` and `pk` is absent), or holds an expired pre-revocation table (`kt_expires_at <= t_rev + LEASE_TTL < sys_time`) that fails closed. No node can deliver any new packet from `pk` or route outbound traffic to `pk` while holding a valid lease. |
| 39 | `direct_p2p_connectivity` | Any two enrolled nodes synced to an unexpired `srv_table` can exchange packets directly in 2 steps (`Step_SendDirect`, `Step_ReceiveDirect`) with `dp_mode = DirectP2P` without touching `server`. |
| 40 | `relayed_p2p_connectivity` | Any two enrolled nodes synced to an unexpired `srv_table` (e.g., behind symmetric NAT/CGNAT) can exchange end-to-end encrypted packets in 3 steps (`Step_SendViaBlindRelay` → `Step_BlindRelayForward` → `Step_ReceiveDirect`) with `dp_mode = BlindRelay` without touching `server`. |
| 41 | `key_table_convergence_step` | Whenever the latest unexpired signed `srv_table` is present in `net_ctrl`, any lagging node (`nd_max_epoch < srv_epoch`, or cold-booted `nd_local_table = None` at `nd_max_epoch = srv_epoch`) can sync to `Some srv_table` and `srv_epoch` in a single `Step_NodeSync` step. |
| 42 | `lease_refresh_restores_sync` | Even after arbitrary clock advancement (when all previously issued tables have expired), the server can execute `Step_RefreshLease` and any reachable node can immediately sync in 2 steps (`Step_RefreshLease` → `Step_NodeSync`) to a freshly leased, unexpired table. |
| 43 | `mlkem_registration_preserves_commitment` | **Option A Commitment Binding:** For every `commit_fn`, every reachable state, every authentic table `kt ∈ srv_history`, and every synced node's `nd_local_table = Some kt`, any peer record with `pr_mlkem_key = Some mk` MUST satisfy `pr_mlkem_commit = Some (commit_fn mk)`—even after `Step_SetMLKEMCommitment` updates an existing peer's commitment (which clears `pr_mlkem_key := None` whenever the commitment changes). |
| 44 | `mlkem_keys_globally_unique` | **Option A Key & Commitment Uniqueness:** For every `commit_fn`, every reachable state, every authentic table `kt ∈ srv_history`, and every synced node's `nd_local_table = Some kt`, no two distinct peer records share the same registered ML-KEM-1024 public key (`pr_mlkem_key`) OR the same ML-KEM commitment (`pr_mlkem_commit`). |
| 45 | `delta_sync_preserves_authenticity_and_wf` | **Signed Incremental Delta Safety:** Applying any accepted `Step_NodeSyncDelta` yields a reachable state whose node local table (`Some (apply_delta local_kt dm_delta)`) lies in `srv_history`, satisfies `WF_KeyTable commit_fn` and `SortedByNodeId`, and strictly increases `nd_max_epoch`. Every signed delta in `net_deltas` binds to an authentic well-formed target in `srv_history`, and unsigned/forged deltas injected via `Step_AdversaryForgeDelta` can never install an unauthenticated table onto any node. |
| 46 | `delta_sync_enforces_revocation` | **Delta-Synced Revocation Enforcement:** Whenever a node advances via `Step_NodeSyncDelta` to `kd_new_epoch >= e_rev`, any revoked key `(pk, e_rev, t_rev)` is absent from `apply_delta local_kt d` (`lookup_by_key ... pk = None`), remains absent across all subsequent reachable states, and can never deliver packets to or receive packets routed from the synced node. |

#### E. Control-Plane CRDTs (`CRDT.v` — 13 Theorems)

| # | Theorem Name | What It Proves & Engineering Significance |
| :-: | :--- | :--- |
| 47 | `gset_merge_comm` | `gset_merge` is commutative modulo `gset_eq` (join-semilattice law 1 for `RevocationGSet`). |
| 48 | `gset_merge_assoc` | `gset_merge` is associative modulo `gset_eq` (join-semilattice law 2 for `RevocationGSet`). |
| 49 | `gset_merge_idem` | `gset_merge` is idempotent modulo `gset_eq` (join-semilattice law 3 for `RevocationGSet`). |
| 50 | `gset_revocation_monotone` | Revocations are strictly inflationary: once `gset_revoked s1 pk`, merging any `s2` preserves `gset_revoked (gset_merge s1 s2) pk`. |
| 51 | `gset_immediate_cutoff_despite_stale_epoch` | Receiving a signed `RevCert` for `pk` at epoch `e_rev` immediately denies `packet_allowed_with_gset kt rev_set pk ip` **even while `kt.(kt_epoch) < e_rev`**, closing the stale-epoch revocation window out-of-band. |
| 52 | `lww_merge_comm` | Pointwise commutativity of `lww_merge` via deterministic total lexicographic order `(loc_seq, loc_underlay, loc_relay)`. |
| 53 | `lww_merge_assoc` | Pointwise associativity of `lww_merge` across arbitrary replica merge orders. |
| 54 | `lww_merge_idem` | Pointwise idempotence of `lww_merge`. |
| 55 | `lww_orthogonal_to_keytable` | Updating `NodeControlState` via `ncs_merge_locators` leaves `WF_KeyTable commit_fn`, `lookup_by_ip`, `lookup_by_key`, and `ncs_revoked` completely invariant (STUN/NAT churn can never violate cryptokey-routing invariants). |
| 56 | `maxreg_merge_comm` | Pointwise commutativity of `maxreg_merge` (`Nat.max`). |
| 57 | `maxreg_merge_assoc` | Pointwise associativity of `maxreg_merge`. |
| 58 | `maxreg_merge_idem` | Pointwise idempotence of `maxreg_merge`. |
| 59 | `maxreg_no_false_neglect` | If any observer saw node `n` alive within `neglect_ttl` (`r1 n + neglect_ttl >= now`), merging any other observer `r2` preserves `maxreg_merge r1 r2 n + neglect_ttl >= now` (eliminating false neglect revocations). |

#### F. Signed Binary Merkle Trees & Anti-Entropy Gossip (`MerkleGossip.v` — 5 Theorems)

| # | Theorem Name | What It Proves & Engineering Significance |
| :-: | :--- | :--- |
| 60 | `merkle_root_determines_tree` | Under explicit `HashInjective h_leaf h_node` (a `Prop`, zero axioms), equal Merkle roots imply structurally identical `MerkleTree`s (`t1 = t2`). |
| 61 | `merkle_stale_root_rejected` | `SignedRootAcceptable` strictly rejects stale or equal-epoch signed roots (`smr_epoch <= local_epoch`), degenerate leases (`smr_expires <= smr_issued`), expired roots (`smr_expires < now`), and unsigned/forged roots (`smr_signed = false`). |
| 62 | `merkle_anti_entropy_soundness` | If a peer accepts a 5-field `SignedMerkleRoot` (`smr_epoch`, `smr_issued`, `smr_expires`, `smr_leaf_count`, `smr_root`, matching `pkg/merkle/merkle.go`) with strict epoch increase (`local_epoch < smr_epoch`) and reconstructs `t_peer` matching `smr_root`, then `t_peer = t_srv`, `merkle_leaves t_peer = merkle_leaves t_srv`, `length (merkle_leaves t_peer) = smr_leaf_count`, `WF_KeyTable commit_fn` is preserved, and `lookup_by_key` / `lookup_by_ip` agree on all inputs. |
| 63 | `merkle_inclusion_proof_sound` | Explicit bottom-up inclusion proof verification (`verify_leaf_proof`): whenever `eval_proof` from a leaf `r` along a `MerkleProof` equals the signed `smr_root` (under `HashInjective`), `r` is genuinely present in `merkle_leaves t_srv` and `t_srv`'s subtree at that exact path is `MLeaf r`—without assuming the verifier holds any sibling subtrees. |
| 64 | `merkle_subtree_reconcile_sound` | Combines subtree inclusion-proof verification (`eval_proof_subtree_sound`, proving an arbitrary fetched subtree `sub_new` matches the exact subtree at `path` in `t_srv` with zero sibling-subtree assumption) with local patching (`ProofSiblingsMatch` / `replace_subtree` reconstructing the exact full `t_srv` and its leaf list). |

#### G. Multi-Node Raft Consensus for Split `coord` Coordinators (`RaftCoord.v` — 6 Theorems)

| # | Theorem Name | What It Proves & Engineering Significance |
| :-: | :--- | :--- |
| 65 | `quorum_intersection` | **Constructive Pigeonhole Quorum Intersection:** For any `NoDup members` and any two majorities `Quorum members q1`, `Quorum members q2`, there exists a coordinator `v` in both `q1` and `q2`. |
| 66 | `raft_election_safety` | **Genuine Election Safety (Zero Baked-In Guard):** Removed the artificial uniqueness guard from `RStep_Elect`; proves directly from `quorum_intersection` and `SingleVotePerTerm` that at most one leader can be elected per term (`l1 = l2`), both standalone and across every reachable Raft state (`RaftInv`). |
| 67 | `raft_log_matching_prefix` | Across every reachable state `RaftSteps (raft_init members) st` (with Section 5.4.1 `log_up_to_date` in `RStep_Vote`, Figure 2 Rule 3 conflict-only overwrite in `RStep_AppendEntries*`, and current-term `rs_acks` tracking), `SingleLeaderPerTerm st.(rs_leaders)` and `LogMatchingProperty st.(rs_logs)` hold unconditionally. |
| 68 | `raft_leader_completeness` | **True Raft Leader Completeness (Figure 8 / Section 5.4.3):** Proved via strong induction on term over `quorum_intersection` and `log_up_to_date`: any entry committed in term `t_c` at index `idx` is present in the initial log of every leader elected in any later term `t' > t_c`, and remains permanently at index `idx` in every future leader's log. |
| 69 | `raft_committed_entry_unique` | **Cross-State Committed Entry Uniqueness:** For ANY reachable `st1` and ANY future state `st2` (`RaftSteps st1 st2`), any entry committed at index `idx` in `st1` has the exact same `(le_term, le_cmd)` in any commitment at `idx` in `st2` (and remains committed in `st2`). |
| 70 | `raft_state_machine_safety` | **Cross-State Linearizable `KeyTable` State Machine Safety:** Under relaxed monotonic `ApplyCmdWF` (`kt.(kt_epoch) <= (apply_cmd kt cmd).(kt_epoch)`, matching `BumpEpoch` and rejected/no-op commands in `coord/raft/raftstore.go`), for ANY reachable `st1` and ANY transition `RaftSteps st1 st2`, any committed prefix up to index `idx` in `st1` is byte-for-byte identical in `st2`, yields the exact same `WF_KeyTable commit_fn` state on both replicas, and has monotonically non-decreasing `kt_epoch`. |

#### H. Coordinator Failure, Outage Survival, Fail-Closed Expiry, Backup-Restore & Recovery (`CoordFailure.v` — 9 Theorems)

| # | Theorem Name | What It Proves & Engineering Significance |
| :-: | :--- | :--- |
| 71 | `coord_down_steps_preserve_server` | Across any multi-step coordinator outage `CoordDownSteps commit_fn st st'`, the coordinator state `server` is strictly invariant (`st'.(server) = st.(server)`). |
| 72 | `coord_down_steps_are_steps` | Every coordinator-down execution `CoordDownSteps commit_fn st st'` embeds into `Steps commit_fn st st'`, so `SysInv` and all safety invariants hold throughout any coordinator outage. |
| 73 | `coord_outage_p2p_survives_within_lease` | For any `delta` clock ticks while `st.(sys_time) + delta <= st.(server).(srv_table).(kt_expires_at)`, active synced peers `u` and `v` retain full authenticated `DirectP2P` and `BlindRelay` connectivity using strictly `CoordDownSteps` (zero coordinator actions). |
| 74 | `coord_outage_fail_closed_after_lease_expiry` | Once `st.(sys_time) + LEASE_TTL < st'.(sys_time)` under `CoordDownSteps`, every table in `srv_history`, every node's `nd_local_table`, every signed `ControlMsg` in `net_ctrl`, and every signed `DeltaMsg` in `net_deltas` has expired (`< st'.(sys_time)`), falsifying `Step_SendDirect`, `Step_SendViaBlindRelay`, `Step_ReceiveDirect`, `Step_NodeSync`, and `Step_NodeSyncDelta`, and freezing installed tables and `nd_delivered` across subsequent `CoordDownStep`s. |
| 75 | `coord_recovery_restores_p2p_connectivity` | From any reachable state `st` (even after a multi-day outage where every node has expired), executing `Step_RefreshLease` followed by `Step_NodeSync` on active peers `u <> v` immediately restores unexpired leases and 2-step direct P2P connectivity (`Step_SendDirect` → `Step_ReceiveDirect`). |
| 76 | `stale_backup_blocks_sync` | If a coordinator is restored from a stale backup at `backup_epoch < nd.(nd_max_epoch)` (or `<= nd_max_epoch` when `nd_local_table = Some _`), every stale table violates the `Step_NodeSync` guard, and when all signed control/delta messages on the network are stale, no `Step` can install a stale table or decrease `nd_max_epoch` (anti-rollback locks out stale backups). |
| 77 | `epoch_bump_unblocks_sync` | Models explicit `BackupRestore` + `BumpEpoch` (`restore_and_bump_table/server/sys`): bumping the restored backup's epoch strictly above `nd.(nd_max_epoch)` with a fresh lease immediately unblocks `Step_NodeSync` and installs the recovered table. |
| 78 | `backup_restore_bump_revocation_safety` | **Honest `BackupRestore` + `BumpEpoch` Revocation Condition & Counterexample Witness:** Proves (1) after restoring a backup and bumping `srv_epoch`, a previously revoked key `rev_pk` remains blocked at endpoint `v` IF the restored backup retains the revocation (`lookup_by_key backup_kt rev_pk = None`) OR endpoint `v` preserved `rev_pk` in its durable `nd_rev_set`; AND (2) constructs an explicit executable counterexample witness proving that if a stale backup dropped a post-backup revocation AND the endpoint lacks `nd_rev_set`, bumping `srv_epoch` re-admits `rev_pk` into `Step_ReceiveDirect`! |
| 79 | `outage_crdt_revocation_still_enforced` | Proved directly on `Reachable` `SysState` via `Step_MergeRevocation` + `CoordDownSteps`: even while `coord` is completely dead and endpoint `v` holds a stale, unexpired `nd_local_table` (`kt_epoch < e_rev`) still containing `pk`, executing `Step_MergeRevocation` immediately blocks `Step_ReceiveDirect` for `pk` in `st'` AND across every subsequent `Steps`-reachable state. |

#### I. Endpoint Failure Modes, Durable Anti-Rollback, No-RTC Clock Skew, SD Card Loss & Compromised Blast Radius (`EndpointFailure.v` — 9 Theorems)

| # | Theorem Name | What It Proves & Engineering Significance |
| :-: | :--- | :--- |
| 80 | `node_offline_steps_preserve_node` | Across any multi-step endpoint-offline execution `NodeOfflineSteps commit_fn c st st'`, the crashed endpoint `c`'s state is strictly invariant (`st'.(nodes) c = st.(nodes) c`). |
| 81 | `node_offline_steps_are_steps` | Every endpoint-offline execution `NodeOfflineSteps commit_fn c st st'` embeds into `Steps commit_fn st st'`, preserving `SysInv` and all safety invariants while node `c` is crashed. |
| 82 | `endpoint_crash_isolates_other_peers` | **Zero Crash Blast Radius:** While endpoint `c` is completely crashed/offline, any other distinct active synced peers `u <> v` (`u <> c`, `v <> c`) retain full 2-step `DirectP2P` (`Step_SendDirect` → `Step_ReceiveDirect`) and 3-step `BlindRelay` connectivity strictly via `NodeOfflineSteps commit_fn c` without touching `c` or `server`. |
| 83 | `endpoint_reboot_preserves_anti_rollback` | **Real `Step_NodeReboot` Durable Anti-Rollback & Cold-Boot Re-Hydration:** Executing `Step_NodeReboot` preserves `SysInv`, wipes volatile `nd_local_table := None` and `nd_delivered := []`, preserves durable `nd_max_epoch` and `nd_rev_set`, allows `Step_NodeSync` to re-hydrate at `kt_epoch = nd_max_epoch` ONLY while `nd_local_table = None` (matching `endpoint/syncer`), rejects same-epoch replay once hydrated, and strictly rejects every table/delta with epoch `< nd_max_epoch` across all post-reboot `Steps`. |
| 84 | `pi_wall_clock_skew_bypass_diagnosis` | **Formal Diagnosis of RTC-less Pi Clock Skew:** Constructively proves that under a wall-clock-only check (`lease_valid_wall_only`), if an RTC-less Raspberry Pi boots at `wall_time = 0` (1970-01-01) while `true_time = kt_expires_at + 100` (100 ticks past expiry), `lease_valid_wall_only 0 kt` falsely evaluates to `True` (fail-open bypass). |
| 85 | `monotonic_lease_defeats_rtc_skew` | **Hardened Dual-Clock Lease Remedy (`lease_valid_dual`):** Requires `kt_issued_at < kt_expires_at /\ wall_time <= kt_expires_at /\ mono_elapsed <= kt_expires_at - kt_issued_at`: explicitly rejects degenerate leases (`kt_expires_at <= kt_issued_at`), fails closed unconditionally for ANY `wall_time` (including `0`) once `mono_elapsed > LEASE_TTL` from table acceptance, and fails closed on fast wall clocks (`wall_time > kt_expires_at`). |
| 86 | `sd_loss_revoke_and_reenroll_isolates_old_key` | **SD Card Loss & Key Replacement Safety:** Executing `Step_RevokeNode` for a lost/stolen Pi (`old_pk`) followed by `Step_EnrollNode` for the replacement Pi (`new_pk`) permanently isolates `old_pk` across all future states (every peer synced to `>= e_rev` or past `t_rev + LEASE_TTL` even under partition rejects `old_pk` and never routes to it), while restoring full bidirectional 2-step `DirectP2P` connectivity for `new_pk`. |
| 87 | `adversary_action_is_step` | Every Byzantine/compromised endpoint attack action (`Adv_ForgeControl`, `Adv_ForgeDelta`, `Adv_SpoofData`, `Adv_CompromisedActiveSpoof`, `Adv_RevokedFlood`, `Adv_RevokedFloodRelay`) embeds into `Step commit_fn` while leaving `server` and `nodes` completely untouched. |
| 88 | `compromised_endpoint_blast_radius_bounded` | **Bounded Compromised Endpoint Blast Radius (Including Active Spoofing):** Even when an active, enrolled, unrevoked compromised node crafts packets with arbitrary foreign `spoofed_src_ip` via `Step_CompromisedActiveSpoof` (alongside control/delta forgeries, outsider spoofs, and post-revocation direct/relayed floods), honest receivers STILL reject every foreign-`src_ip` packet via WireGuard `AllowedIPs` cryptokey routing, honest key tables remain authentic `WF_KeyTable`s, and after NOC revokes the rooted Pi at `(pk, e_rev, t_rev)`, every peer synced to `>= e_rev` OR past `t_rev + LEASE_TTL` (even partitioned) rejects every packet from `pk`. |

#### J. A/B Rootfs Automated Upgrades & Crash-Safe `/data` + `OverlayFS` Power-Pull Safety (`ABUpdateCrashSafety.v` — 13 Theorems)

| # | Theorem Name | What It Proves & Engineering Significance |
| :-: | :--- | :--- |
| 89 | `ab_flash_preserves_active_slot` | Both `AB_FlashInactiveComplete` (guarded by authentic `OTASigValid` binding `(manifest, verified_img)` under the pinned authority key) and `AB_FlashInactivePowerCut` leave `ab_running` and `slot_of st' st.(ab_running)` strictly unchanged—flashing or losing power mid-flash can never corrupt the active running rootfs slot. |
| 90 | `ab_confirm_boot_guard_sound` | Matches `endpoint/updater/uboot.go`: `AB_ConfirmBoot` is mathematically impossible on corrupt `uboot.dat` (`UDCorrupt`), no-ops when boot counter `c = 0`, and refuses whenever `uboot.dat`'s active slot `s <> ab_running`. |
| 91 | `ab_at_least_one_good_slot_invariant` | Starting from any state where `slot_of st0 st0.(ab_running) = SlotGood`, across ANY arbitrary sequence of `ABStep` transitions (including bad OTAs, mid-flash power cuts, mid-switch `uboot.dat` CRC32 corruptions, and repeated reboots), `st.(ab_slot_a) = SlotGood \/ st.(ab_slot_b) = SlotGood` ALWAYS holds. |
| 92 | `ab_bad_ota_rolls_back_in_two_boots` | Under exact `raspi-alpine` `uboot_select` (`BOOT_LIMIT := 2`), if `SlotA = SlotGood`, `SlotB <> SlotGood`, and `ab_uboot = UDValid 0 SlotB`, then Boot 1 tries `SlotB` (fails, `UDValid 1 SlotB`), Boot 2 tries `SlotB` (fails, `UDValid 2 SlotB`), and Boot 3 deterministically switches to `SlotA` and boots cleanly (`ab_running = SlotA`, `ab_booted_ok = true`, `ab_uboot = UDValid 0 SlotA`). |
| 93 | `ab_bad_ota_rolls_back_from_a_to_b` | Symmetric rollback guarantee: if `SlotB = SlotGood`, `SlotA <> SlotGood`, and `ab_uboot = UDValid 0 SlotA`, Boots 1–2 exhaust `BOOT_LIMIT = 2` on `SlotA` and Boot 3 deterministically recovers onto `SlotB` (`ab_running = SlotB`, `ab_booted_ok = true`, `ab_uboot = UDValid 0 SlotB`). |
| 94 | `ab_corrupt_uboot_dat_recovers_to_slot_a` | If `ab_slot_a = SlotGood` and `uboot.dat` fails CRC32 (`UDCorrupt`), a single `AB_Reboot` deterministically falls back to `SlotA` and boots cleanly (`ab_running = SlotA`, `ab_booted_ok = true`, `ab_uboot = UDValid 1 SlotA`). |
| 95 | `ab_corrupt_uboot_dat_recovers_to_slot_b_in_three_boots` | Even if `uboot.dat` is corrupted (`UDCorrupt`) when `SlotA <> SlotGood` and only `SlotB = SlotGood`, U-Boot's CRC32 fallback to `(SlotA, counter=1)` exhausts `BOOT_LIMIT = 2` on Boot 2 and deterministically recovers onto `SlotB` on Boot 3 (`ab_running = SlotB`, `ab_booted_ok = true`, `ab_uboot = UDValid 0 SlotB`). |
| 96 | `power_pull_preserves_ro_rootfs` | Across ANY arbitrary sequence of `FSStep` transitions (including arbitrary `FS_PowerPull`s, multi-step SQLite transactions, OverlayFS upper/whiteout writes, and `tmpfs` log writes), the read-only lowerdir rootfs `fs_lower_ro` is 100% invariant. |
| 97 | `power_pull_preserves_committed_db_and_rolls_back_in_flight` | Inductive multi-step SQLite `DELETE`-journal crash recovery (`FSInv` across `TxIdle`, `TxWritingJournal`, `TxWritingDB` with arbitrary torn dirty pages, and `TxUnlinkingJournal`): executing `FS_PowerPull` from ANY reachable state deterministically recovers `fs_db_file = st.(fs_last_committed)`, clears `fs_journal_disk = JAbsent`, returns to `TxIdle`, preserves `FSInv`, leaves `fs_lower_ro` and `fs_upper_data` untouched, and wipes only volatile `fs_tmpfs`. |
| 98 | `committed_tx_durable_across_power_pull` | Full 6-step SQLite `DELETE`-journal commit lifecycle (`FS_TxStartJournal` → `FS_TxSyncJournal` → `FS_TxWriteDBFromJournal` → `FS_TxSyncDB` → `FS_TxBeginUnlinkJournal` → `FS_TxFinishUnlinkJournal` → `FS_PowerPull`) preserves `FSInv` and deterministically retains `new_val` in `fs_db_file`. |
| 99 | `overlay_upgrade_visible_when_unshadowed` | Any unshadowed system config path `p` (`fs_upper_data p = UAbsent`) immediately exposes the upgraded rootfs value `new_lower p` through `overlay_lookup` after an A/B lowerdir swap (`fs_swap_lower_ro`). |
| 100 | `overlay_persisted_data_survives_upgrade` | Any persisted `/data` file `p` (`fs_upper_data p = UFile v`) survives an A/B rootfs lowerdir swap untouched through `overlay_lookup`. |
| 101 | `overlay_shadow_and_whiteout_semantics` | **Honest OverlayFS Copy-Up Shadowing & Whiteouts:** Proves (1) a copy-up file `UFile old_v` in `/data/etc` **shadows** an upgraded lowerdir file `new_lower p = Some new_v` (`overlay_lookup` returns `Some old_v`, not `Some new_v`), (2) an OverlayFS whiteout `UWhiteout` **hides** `new_lower p` (`overlay_lookup` returns `None`), and (3) clearing the upper entry via `FS_ClearUpper` (`UAbsent`) immediately restores visibility of `new_lower p`. |

---

## 6. Model Boundaries & Real-World Engineering Implications

Formal verification is most valuable when its hypotheses, caveats, and theorems translate directly into **mandatory engineering requirements**. Concrete design mandates and model boundaries follow from our proofs:

### 6.1 WireGuard-Style Versioned Hybrid Post-Quantum Control-Plane Signatures
In `Proofs.v`, `reachable_nodes_authentic_and_wf` and `node_epoch_monotone` rely directly on the guards in `Step_NodeSync`:
- `cm.(cm_signed) = true`
- `nd.(nd_max_epoch) < cm.(cm_table).(kt_epoch)` (or cold-boot re-hydration `nd.(nd_local_table) = None /\ nd.(nd_max_epoch) = cm.(cm_table).(kt_epoch)`)
- `lease_valid st.(sys_time) cm.(cm_table)` (`kt_issued_at < kt_expires_at /\ sys_time <= kt_expires_at`)

**Engineering Requirement (`librcn-api/coord.proto`):**
- Rather than open cipher-suite negotiation (a perennial source of downgrade bugs), RCN adopts **WireGuard-style versioned cryptographic suites** (`CryptoSuiteVersion`):
  - **`CRYPTO_SUITE_VERSION_V1`** fixes a mandatory **hybrid signature suite** combining **ECDSA-P384 (SHA-384, FIPS 186-5)** and **ML-DSA-65 (FIPS 204)** over the domain-separated SHA-384 digest of canonical serialized `KeyTable` bytes (`epoch`, `issued_at_unix`, `expires_at_unix`, `peers`, `suite_version`).
  - **Zero Third-Party Crypto Dependencies:** Both algorithms are provided natively by the **Go 1.27.4 standard library** (`crypto/ecdsa` + `crypto/mldsa`).
  - **Why Hybrid ECDSA-P384 + ML-DSA-65 (and Not Classical-Only ECDSA or Ed25519):** Any classical-only scheme—whether ECDSA or Ed25519—is broken by Shor's algorithm on a cryptographically relevant quantum computer (CRQC). Conversely, lattice-based post-quantum schemes are newer than elliptic-curve cryptography. Requiring **both** ECDSA-P384 and ML-DSA-65 to verify guarantees classical maturity *and* NIST-standardized post-quantum unforgeability (and `SLH-DSA-SHA2-128s` / FIPS 205 is reserved in `SignatureAlgorithm` for future suite versions / root recovery). Ed25519 is explicitly excluded from `coord.proto`.
  - **Anti-Downgrade Binding:** `suite_version` is embedded *inside* the signed `KeyTable` payload and must equal `SignedKeyTable.suite_version`. Endpoints enforce a configured `min_suite_version` floor (rejecting any unspecified or lower suite version), pin the coordination authority's verification keys in read-only RCN OS firmware, and persist `nd_max_epoch` and `nd_rev_set` durably in SQLite so reboots cannot trigger rollback.
- **Data-Plane PQ Hardening:** WireGuard's Noise_IKpsk2 handshake natively supports a 256-bit pre-shared key (`PresharedKey`) mixed into the session symmetric keys. In a future revision, peers can optionally rotate per-pair WireGuard PSKs via **Go 1.27.4 stdlib `crypto/mlkem`** (ML-KEM-768/1024) to add harvest-now, decrypt-later resistance to the P2P data plane without modifying the kernel WireGuard protocol.

### 6.2 Bounded-Time Revocation Under Network Partition (`bounded_revocation_under_partition`)
In an earlier version of the model without leases, `revocation_enforced_after_sync` required `e_rev <= nd.(nd_max_epoch)`, leaving an unbounded vulnerability if an adversary eclipse-partitioned a victim Endpoint via `Step_NetworkDropCtrl`.

The updated formalization closes this gap mathematically via `LEASE_TTL := 24`, `Step_Tick`, `Step_RefreshLease`, and fail-closed `lease_valid` (`kt_issued_at < kt_expires_at /\ sys_time <= kt_expires_at`) guards on `Step_NodeSync`, `Step_SendDirect`, `Step_SendViaBlindRelay`, and `Step_ReceiveDirect`:
- `bounded_revocation_under_partition` proves that once `t_rev + LEASE_TTL < sys_time`, **no** node in the network—even one completely cut off from `net_ctrl`—can accept traffic from or route traffic to a revoked key.
- `lease_refresh_restores_sync` proves this fail-closed safety mechanism does not deadlock recovery: once connectivity returns, a single `Step_RefreshLease` + `Step_NodeSync` immediately restores active participation.

**Engineering Requirement:**
1. **Push + Heartbeat Control Sync:** Maintain a persistent `WatchKeyTable` gRPC server-streaming connection (backed by unary `GetKeyTable` polling) so revocations propagate in seconds under normal conditions and leases stay continuously refreshed (`Step_RefreshLease` well before the `24h` expiry).
2. **Monotonic Clock / Fail-Closed Enforcement:** Endpoints must enforce `lease_valid_dual` (`kt_issued_at < kt_expires_at /\ wall_time <= kt_expires_at /\ mono_elapsed <= kt_expires_at - kt_issued_at`) and prune non-coordination WireGuard peers immediately upon lease expiration.

### 6.3 Symmetric NAT / CGNAT & Untrusted Encrypted Blind Relay (`no_central_data_transit`, `no_central_data_termination`, `relayed_p2p_connectivity`)
Direct UDP delivery (`DirectP2P`) works for full-cone and address/port-restricted NATs, but fails when both peers sit behind symmetric NAT or ISP CGNAT. The model explicitly includes a 3-constructor `TransitMode` (`DirectP2P | BlindRelay | CentralCoord`) and DERP-style blind relay transit (`BlindRelay`, `net_relay`, `Step_SendViaBlindRelay`, `Step_BlindRelayForward`):
- `relayed_p2p_connectivity` proves full 3-step end-to-end connectivity through the blind relay when direct UDP is unavailable.
- `no_central_data_transit` (via genuine reachability induction, never a 2-constructor tautology) and `no_central_data_termination` prove that no in-flight or delivered packet ever uses `CentralCoord`, the central server is never touched by data-plane or relay transitions, and neither the relay nor any unregistered outsider can forge or terminate subscriber packets.

**Engineering Requirement:**
- Implement STUN reflexive address discovery (`UpdateUnderlay`) and coordinated WireGuard UDP hole punching as the primary `DirectP2P` path.
- Deploy stateless **DERP-style blind encrypted relays** over HTTPS/TCP 443 that forward opaque WireGuard ciphertext frames keyed solely by destination `wg_public_key`, holding zero subscriber private keys and zero BGP/routing state.

### 6.4 Option A: In-Person ML-KEM-1024 Commitment & Registration Binding (`mlkem_registration_preserves_commitment`, `mlkem_keys_globally_unique`)
Because an ML-KEM-1024 encapsulation key is 1,568 bytes (too large to transcribe by hand on physical NOC carbon-paper enrollment forms), RCN separates **out-of-band in-person commitment** from **in-band full-key registration**:
1. **In-Person Commitment (`Step_EnrollNode` with `commit_opt = Some h`, or `Step_SetMLKEMCommitment`):** The subscriber generates an ML-KEM-1024 keypair offline and provides only the short cryptographic digest `h = H(mk)` (e.g., SHA-256) on physical NOC paperwork. `WF_KeyTable` enforces global uniqueness of `pr_mlkem_commit` across peers (matching `ErrDuplicateMLKEMCommitment`), and updating an already-registered peer's commitment via `Step_SetMLKEMCommitment` clears `pr_mlkem_key := None` whenever the new commitment differs (matching `coord/store/store.go`).
2. **Online Full-Key Registration (`Step_RegisterMLKEMKey`):** Once online, the Endpoint uploads its full 1,568-byte ML-KEM-1024 public key `mk`. The coordination server accepts the registration if and only if the peer already has a recorded commitment `Some h`, `commit_fn mk = h`, and `mk` is not already registered to any other peer.
3. **Verified Guarantees:** `mlkem_registration_preserves_commitment` and `mlkem_keys_globally_unique` prove (universally over *every* commitment function `commit_fn`, with zero axioms) that in every reachable state and every authentic server or node key table, every published ML-KEM-1024 public key matches the peer's in-person commitment and both `pr_mlkem_key` and `pr_mlkem_commit` are globally unique across distinct peers.

### 6.5 Signed Incremental `KeyTableDelta` Synchronization (`apply_delta_preserves_wf`, `apply_delta_single_enroll_sound`, `delta_sync_preserves_authenticity_and_wf`, `delta_sync_enforces_revocation`)
Transmitting full `KeyTable` snapshots on every churn event scales poorly as mesh size grows, whereas naive unsigned or unanchored diffs risk state divergence or dropped revocations. The formal model captures RCN's canonical sorted incremental delta protocol:
1. **Canonical Ascending `pr_node` Ordering (`SortedByNodeId`, `upsert_peer`):** Both `Step_EnrollNode` and `apply_delta` maintain `kt_entries` strictly sorted by ascending `pr_node` (matching `pkg/keytable/delta.go`). `apply_delta_single_enroll_sound` proves that single-enrollment deltas match `Step_EnrollNode` verbatim on any non-empty table, and `apply_delta_preserves_wf` proves `apply_delta` directly preserves `SortedByNodeId` and `WF_KeyTable`.
2. **Server-Side Target Binding (`Step_PublishDelta`, `DeltaValidFor`):** Every signed `DeltaMsg` emitted by the server binds `dm_delta` to an authentic target table `dm_target ∈ srv_history` satisfying `kd_issued_at < kd_expires_at`, `apply_delta base dm_delta = dm_target`, and `WF_KeyTable commit_fn dm_target` (corresponding to Go's `full_table_sha384` + `ValidateKeyTable` check).
3. **Endpoint Verification (`Step_NodeSyncDelta`):** An Endpoint with an installed `nd_local_table = Some local_kt` accepts a delta only if `dm_signed = true`, `kd_base_epoch = nd_max_epoch`, `nd_max_epoch < kd_new_epoch`, `kd_issued_at < kd_expires_at`, `sys_time <= kd_expires_at`, and `apply_delta local_kt dm_delta = dm_target`. On any mismatch (or cold boot when `nd_local_table = None`), the Endpoint rejects the delta and falls back to a full signed `KeyTable` sync (`Step_NodeSync`).

### 6.6 Decentralized Control-Plane Extensions (`CRDT.v`, `MerkleGossip.v`, `RaftCoord.v`)
Scaling RCN beyond a single coordination node and closing stale-epoch windows motivates three orthogonal verified building blocks:
1. **Control-Plane CRDTs (`CRDT.v` + wired into `DistributedNetwork.v`):**
   - `RevocationGSet` is wired directly into `NodeState` (`nd_rev_set`), updated via `Step_MergeRevocation`, preserved across `Step_NodeReboot`, and checked in `Step_ReceiveDirect`, `Step_SendDirect`, and `Step_SendViaBlindRelay` so compromised keys are cut off immediately (`gset_immediate_cutoff_despite_stale_epoch`, `outage_crdt_revocation_still_enforced`) even while `nd_local_table` is at a stale epoch during coordinator outage.
   - `LocatorLWWMap` separates high-churn STUN/NAT underlay endpoints from signed `KeyTable` epochs via a deterministic total join `(loc_seq, loc_underlay, loc_relay)`, proved strictly orthogonal to `WF_KeyTable` and cryptokey routing (`lww_orthogonal_to_keytable`).
   - `LivenessMaxReg` aggregates multi-observer reaper heartbeats via `Nat.max`, guaranteeing that merging stale observers never triggers false neglect revocations (`maxreg_no_false_neglect`).
2. **Signed Binary Merkle Anti-Entropy (`MerkleGossip.v`):**
   - Coordinators publish a 5-field `SignedMerkleRoot` committing `(smr_epoch, smr_issued, smr_expires, smr_leaf_count, smr_root)` (matching `pkg/merkle/merkle.go`), and endpoints enforce strict epoch increase (`local_epoch < smr_epoch`, `merkle_stale_root_rejected`). Under explicit `HashInjective h_leaf h_node` (zero axioms), explicit inclusion proofs (`merkle_inclusion_proof_sound`) and subtree reconciliation (`merkle_subtree_reconcile_sound`, `merkle_anti_entropy_soundness`) guarantee exact leaf and subtree authenticity without assuming the peer already holds sibling subtrees.
3. **Multi-Node Raft Coordinator Consensus (`RaftCoord.v`):**
   - Split `coord` clusters achieve high availability without split-brain key tables: constructive `quorum_intersection` + `SingleVotePerTerm` genuinely proves `raft_election_safety` (with zero baked-in uniqueness guard in `RStep_Elect`), Section 5.4.1 `log_up_to_date` + Figure 2 Rule 3 conflict-only overwrite + current-term quorum ACKs prove `raft_log_matching_prefix`, `raft_leader_completeness`, and cross-state `raft_committed_entry_unique` / `raft_state_machine_safety` across arbitrary `RaftSteps st1 st2` transitions under monotonic `ApplyCmdWF` (`kt1.kt_epoch <= kt2.kt_epoch`, matching `BumpEpoch` and no-op/rejected commands in `coord/raft/raftstore.go`).

### 6.7 Coordinator Failure, Outage Survival & Disaster Recovery (`CoordFailure.v`)
Because RCN separates its central control plane from its decentralized WireGuard data plane, coordinator crashes exhibit crisp, machine-checked operational phases:
1. **Graceful Lease-Window Survival (`coord_outage_p2p_survives_within_lease`):** During a coordinator crash (`CoordDownSteps`, where `st'.(server) = st.(server)`), synced peers continue exchanging authenticated `DirectP2P` and `BlindRelay` traffic for the entire remaining `LEASE_TTL` window (`sys_time + delta <= kt_expires_at`) with zero coordinator involvement, while `coord_down_steps_are_steps` preserves all `SysInv` security invariants.
2. **Out-of-Band Emergency Revocation During Outage (`outage_crdt_revocation_still_enforced`):** Even while `coord` is dead and before `LEASE_TTL` expires, executing `Step_MergeRevocation` on a `Reachable` `SysState` immediately blocks `Step_ReceiveDirect` for the revoked key across all subsequent states even while `nd_local_table` remains at a stale unexpired epoch.
3. **Deterministic Fail-Closed Cutoff (`coord_outage_fail_closed_after_lease_expiry`):** Once an outage exceeds `LEASE_TTL` (`st.(sys_time) + LEASE_TTL < st'.(sys_time)`), every historical table, node local table, signed snapshot, and signed delta expires—blocking all data-plane sends/receives and all control/delta syncs network-wide rather than failing open with unbounded stale trust.
4. **Coordinated Recovery & Honest `BackupRestore` + `BumpEpoch` Caveat (`coord_recovery_restores_p2p_connectivity`, `stale_backup_blocks_sync`, `epoch_bump_unblocks_sync`, `backup_restore_bump_revocation_safety`):**
   - When `coord` recovers with durable `srv_epoch` intact, a single `Step_RefreshLease` + `Step_NodeSync` per peer immediately restores unexpired leases and full direct P2P connectivity.
   - If `coord` is restored from a stale backup at `backup_epoch <= nd_max_epoch`, endpoints' monotonic epoch high-water marks mathematically lock out the stale backup (`stale_backup_blocks_sync`). Bumping `srv_epoch` strictly above the fleet's highest `nd_max_epoch` unblocks `Step_NodeSync` (`epoch_bump_unblocks_sync`).
   - **Critical Operational Caveat (`backup_restore_bump_revocation_safety`):** Bumping `srv_epoch` on a stale backup is **only revocation-safe if** either (a) the operator re-applies all post-backup revocations to the restored database before bumping/signing (`lookup_by_key backup_kt rev_pk = None`), OR (b) endpoints retain those revocations in durable `nd_rev_set`. As proved by the explicit counterexample witness in `backup_restore_bump_revocation_safety`, bumping `srv_epoch` on a stale backup that silently dropped a revocation WILL re-admit the revoked key on any endpoint whose `nd_rev_set` lacks that `RevCert`. Disaster-recovery runbooks MUST replay an external append-only revocation log before invoking `BumpEpoch`.

### 6.8 Endpoint Failure Modes, No-RTC Hardening & Compromised Blast Radius (`EndpointFailure.v`)
Because RCN endpoints run on commodity Raspberry Pi hardware (which lacks a battery-backed RTC and relies on removable SD cards), `EndpointFailure.v` formalizes five mandatory endpoint resilience guarantees:
1. **Zero Peer Crash Blast Radius (`endpoint_crash_isolates_other_peers`):** Because the WireGuard data plane is purely decentralized (`DirectP2P` + `BlindRelay`), a crashed or powered-off endpoint `c` (`NodeOfflineSteps commit_fn c`) never disrupts connectivity between any other pair of active peers `u <> v`.
2. **Durable SQLite Anti-Rollback & Cold-Boot Re-Hydration (`endpoint_reboot_preserves_anti_rollback`):** Endpoints MUST persist `nd_max_epoch` and `nd_rev_set` durably (e.g., `fsync`-backed SQLite) so that losing volatile RAM / kernel WireGuard peer tables on `Step_NodeReboot` (`nd_local_table := None`) still strictly rejects stale snapshots/deltas with epoch `< nd_max_epoch`, while permitting cold-boot re-hydration at exact `kt_epoch = nd_max_epoch` ONLY while `nd_local_table = None` (matching `endpoint/syncer`).
3. **Dual-Clock Monotonic Lease Enforcement & Exact No-RTC Bound Caveat (`pi_wall_clock_skew_bypass_diagnosis`, `monotonic_lease_defeats_rtc_skew`):**
   - `pi_wall_clock_skew_bypass_diagnosis` proves that a naive wall-clock check (`wall_time <= kt_expires_at`) fails open when a Raspberry Pi boots without an RTC at `1970-01-01` (`wall_time = 0`), accepting tables expired arbitrarily long ago.
   - Endpoints MUST enforce the hardened dual-clock check `lease_valid_dual` (`kt_issued_at < kt_expires_at /\ wall_time <= kt_expires_at /\ mono_elapsed <= kt_expires_at - kt_issued_at`), rejecting degenerate leases (`kt_expires_at <= kt_issued_at`) as well as expired wall or monotonic clocks.
   - **Exact Monotonic Bound Caveat:** Because an RTC-less Raspberry Pi starts `CLOCK_MONOTONIC` from `0` at boot and measures `mono_elapsed` from **local table acceptance** (not from `kt_issued_at` in real wall time), the monotonic guard bounds stale-table survival to **at most one full lease duration (`<= kt_expires_at - kt_issued_at <= LEASE_TTL`) from local acceptance**—NOT from `kt_issued_at` if an eclipsed node received an already-stale table while its wall clock was stuck at `1970-01-01`. Consequently, endpoints MUST refuse to persist/reload expired tables across power-off without either authenticated NTP sync or fresh `coord` contact, and MUST require fresh contact (re-hydration from live `coord`, never a cached disk snapshot without NTP) on cold boot.
4. **SD Card Loss & Key Replacement (`sd_loss_revoke_and_reenroll_isolates_old_key`):** When a Pi's SD card dies or is stolen, NOC revokes `old_nid`/`old_pk` (`Step_RevokeNode`) and enrolls the replacement Pi with a fresh `new_pk` (`Step_EnrollNode`). The lost key is permanently isolated across all synced peers and (within `LEASE_TTL`) even across partitioned peers, while the replacement Pi immediately achieves full bidirectional `DirectP2P` connectivity.
5. **Bounded Rooted-Endpoint Blast Radius (`compromised_endpoint_blast_radius_bounded`):** Even if an adversary achieves root on an **active, enrolled, unrevoked** subscriber Pi and injects packets claiming another peer's overlay IP via `Step_CompromisedActiveSpoof` (as well as forged control tables, forged deltas, outsider spoofs, and post-revocation direct/relayed floods), honest peers' WireGuard `AllowedIPs` cryptokey routing still rejects every foreign-`src_ip` packet, honest key tables remain authentic and well-formed, and NOC revocation cuts off the compromised key on every synced peer immediately and on every partitioned peer within `LEASE_TTL`.

### 6.9 A/B Rootfs Automated Upgrades & Crash-Safe `/data` + `OverlayFS` (`ABUpdateCrashSafety.v`)
Because retro-computing subscribers routinely power off Raspberry Pi endpoints by pulling the plug—and because unattended OTA upgrades must never brick remote boxes—`ABUpdateCrashSafety.v` formalizes the exact `raspi-alpine` bootloader + storage crash-safety architecture:
1. **Authentic OTA Signature Binding, Guarded `AB_ConfirmBoot` & Permanent Good-Slot Invariant (`ab_flash_preserves_active_slot`, `ab_confirm_boot_guard_sound`, `ab_at_least_one_good_slot_invariant`):** The OTA updater only executes when the running slot booted cleanly (`ab_booted_ok = true`), verifies an authentic `OTASigValid` predicate binding `(manifest, verified_img)` under the pinned authority key, and writes strictly to `other_slot ab_running`. `AB_ConfirmBoot` strictly enforces `ab_uboot = UDValid c s /\ 0 < c /\ s = ab_running` (matching `endpoint/updater/uboot.go`: erroring on `UDCorrupt`, no-oping on `c = 0`, and refusing when `s <> ab_running`). Across arbitrary mid-flash power cuts (`SlotPartialFlash`), bad OTAs (`SlotBad`), and `uboot.dat` CRC32 corruptions (`UDCorrupt`), at least one of `SlotA` or `SlotB` ALWAYS remains `SlotGood`.
2. **Exact `raspi-alpine` `uboot.dat` Rollback & CRC32 Recovery (`ab_bad_ota_rolls_back_in_two_boots`, `ab_bad_ota_rolls_back_from_a_to_b`, `ab_corrupt_uboot_dat_recovers_to_slot_a`, `ab_corrupt_uboot_dat_recovers_to_slot_b_in_three_boots`):** Modeling the exact 1024-byte CRC32-protected `uboot.dat` and `boot.cmd` `BOOT_LIMIT := 2` state machine proves symmetric 2-failure rollback (Boot 3 deterministically switches back to the good slot and resets counter to `0`), 1-boot recovery on `UDCorrupt` whenever `SlotA = SlotGood`, and guaranteed 3-boot recovery onto `SlotB` even if `uboot.dat` corrupts while only `SlotB = SlotGood`.
3. **Immutable Read-Only Rootfs + Multi-Step SQLite `DELETE`-Journal Crash Recovery + Honest `OverlayFS` Shadowing/Whiteouts (`power_pull_preserves_ro_rootfs`, `power_pull_preserves_committed_db_and_rolls_back_in_flight`, `committed_tx_durable_across_power_pull`, `overlay_upgrade_visible_when_unshadowed`, `overlay_persisted_data_survives_upgrade`, `overlay_shadow_and_whiteout_semantics`):**
   - Mounting rootfs slots read-only (`fs_lower_ro`) keeps the OS image 100% immutable across arbitrary power pulls.
   - Modeling every multi-step SQLite `journal_mode=DELETE` + `synchronous=FULL` phase (`TxIdle`, `TxWritingJournal` partial/synced, `TxWritingDB` with arbitrary torn dirty pages, `TxUnlinkingJournal`) proves via the inductive invariant `FSInv` that sudden `FS_PowerPull` at ANY intermediate point deterministically recovers `fs_last_committed` with zero torn state, and that a completed 6-step commit is permanently durable.
   - Modeling OverlayFS upperdir entries as `UAbsent | UFile v | UWhiteout` makes the operational boundary explicit (`overlay_shadow_and_whiteout_semantics`): system configs stay upgrade-visible across A/B swaps **if and only if** `/data/etc` holds `UAbsent`—any copy-up (`UFile`) shadows the upgraded lowerdir file and any whiteout (`UWhiteout`) hides it until explicitly cleared (`FS_ClearUpper`). Thus RCN OS images MUST keep system configs unedited in `/data/etc` and store mutable node state exclusively under `/data/rcn/`.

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
3. Re-runs `Verify.v` and prints `Closed under the global context` for all **101 theorems**, confirming zero axioms and zero admitted proofs.

To clean compiled artifacts:

```bash
cd formal && make clean
```
