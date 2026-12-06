# Retrocomp Network (RCN) — Coordinator Failure Model & Disaster Recovery

**Status:** Engineering & Operations Reference (v2 Distributed Public-Key Network)  
**Scope:** Control-plane outage behavior, fail-closed security bounds, Raft HA failover, disaster recovery playbooks, and formal verification traceability  
**Related Docs:** [`DESIGN.md`](DESIGN.md), [`OPERATIONS_MANUAL.md`](OPERATIONS_MANUAL.md), [`CAPACITY_AND_BANDWIDTH_MODEL.md`](CAPACITY_AND_BANDWIDTH_MODEL.md), [`formal/MODEL.md`](../formal/MODEL.md)

---

## 1. Architectural Principle: Control Plane vs. Data Plane

In RCN v2, the Central Coordination Server (`coord`) is **purely a control-plane authority**:

- Zero subscriber data traffic ever transits `coord` (`CoordDataPackets == 0`).
- Every endpoint caches the latest verified `CRYPTO_SUITE_VERSION_V1` (ECDSA-P384 + ML-DSA-65) `SignedKeyTable`, enforces strict epoch monotonicity via durable `coord.last_seen_epoch` in local SQLite, and enforces a bounded time lease (`LEASE_TTL = 24h`).
- Consequently, **`coord` failures never take down active subscriber tunnels immediately**, yet a permanently partitioned or offline node **cannot remain trusted past `LEASE_TTL`** (bounded revocation guarantee).

---

## 2. Failure Taxonomy

### Mode 1: Raft Replica or Leader Failure (Quorum Intact)

In a 3-node `go.etcd.io/raft/v3` cluster (`coord/raft.RaftStore` over `SQLiteWAL` + `SQLiteStore` + mutual TLS 1.3 `HTTPTransport`), losing any single replica — including the active leader — preserves a 2-of-3 quorum:

1. **Leader Election:** The surviving two replicas detect missed heartbeats and elect a new leader in `< 1s` without split-brain (`raft_election_safety`, `raft_state_machine_safety`).
2. **Data Plane:** Active direct P2P WireGuard tunnels, blind relay forwarding, and direct UDP `pqdaemon` ML-KEM-1024 PSK rotations experience **zero interruption**.
3. **Control Plane:** Endpoints connected to the killed leader's gRPC stream reconnect automatically via VIP/DNS failover (`FullJitterBackoff`), resume `WatchKeyTable` / `WatchKeyTableUpdates`, and receive subsequent mutations (`EnrollNode`, `AllocateClientIP`, `RevokeNode`, `RefreshLease`) seamlessly.
4. **Node Recovery:** When the crashed replica restarts from its persisted `SQLiteWAL` + `SQLiteStore`, Raft replays missed committed entries idempotently (tracked via `AppliedIndexStorage`) until all three replicas hold bit-identical `SignedKeyTable` state.

### Mode 2: Total Coordinator Outage / Loss of Quorum

When all `coord` instances are unreachable (or 2+ of 3 Raft replicas fail, halting Raft quorum commits), the fleet progresses through three well-defined phases:

#### Phase A — Graceful Survival Window ($0 \le \Delta t \le \text{LEASE\_TTL}$, default $24\text{h}$)
- Endpoints continue validating against their last verified `SignedKeyTable` while `now <= expires_at_unix`.
- **Direct P2P WireGuard** tunnels and **blind relay** forwarding remain fully operational.
- **`pqdaemon`** continues direct peer-to-peer UDP ML-KEM-1024 PSK rotations using the verified peer commitments and keys already in the cached `KeyTable` (no `coord` RPC required for peers whose ML-KEM keys are already cached).
- **Out-of-band CRDT Revocations** (`crdt.RevocationCertificate`, domain `rcn-revoke-v1`) already signed by `coord` before the outage can still be gossiped peer-to-peer (`Syncer.MergeRevocationCert`), immediately evicting compromised keys and zeroing their PSKs even while `coord` is completely dead.
- Control-plane mutations (`EnrollNode`, `AllocateClientIP`, `RotateKey`, `UpdateUnderlay`, `RefreshLease`) fail closed until quorum returns.

#### Phase B — Fail-Closed Lease Cutoff ($\Delta t > \text{LEASE\_TTL}$, default $> 24\text{h}$)
- Once local wall time exceeds `expires_at_unix`, each endpoint's `Syncer` watchdog executes `CheckLease()`:
  - Immediately cancels any pending PSK debounce timer.
  - Calls `wireguard.Backend.PurgeAllPeers()` (removing all WireGuard peers from the kernel/memory interface).
  - Zeroes and clears all stored PSKs and invokes `OnLeaseExpired` -> `pqdaemon.Daemon.PurgeAll()`.
  - Marks `SyncStatus.LeaseExpired = true`.
- Simultaneously, `relay.KeyTableFilter` stops authorizing peers whose `KeyTable` lease has expired, failing closed at the relay edge.
- **Security Guarantee:** Even under a total `coord` outage or persistent eclipse attack, a revoked key's maximum exposure window is strictly bounded by `LEASE_TTL` ($24\text{h}$).

#### Phase C — Control-Plane Recovery
- When `coord` restarts from its durable `SQLiteStore` (or Raft regains quorum), the leader executes `RefreshLease()`, advancing the epoch monotonically ($E \to E + 1$) and signing a fresh `[now, now + LEASE_TTL]` window.
- Endpoints reconnect using jittered exponential backoff (`FullJitterBackoff`), verify the fresh `SignedKeyTable`, clear `LeaseExpired`, reinstall WireGuard peers, and resume `pqdaemon` ML-KEM-1024 PSK negotiation automatically.

### Mode 3: Catastrophic Disk Loss, Stale Backup Rollback Lockout & Signing-Key Loss

#### 3A. Stale Backup Rollback Lockout
If `coord`'s primary disk and all Raft WAL copies are lost and NOC restores a backup SQLite snapshot from epoch $E_{\text{bak}}$ (e.g., epoch `40`) while endpoints have already persisted `coord.last_seen_epoch` $= E_{\text{fleet}}$ (e.g., epoch `50`):

- A naive restart + `RefreshLease()` publishes epoch $E_{\text{bak}} + 1 = 41$.
- Every endpoint's `keytable.Verifier` **rejects** epoch `41` with `keytable.ErrEpochRollback` because $41 \le 50$.
- **Never weaken or bypass endpoint anti-rollback** and **never re-flash Raspberry Pi SD cards**: instead, NOC runs `rcn-noc bump-epoch --to <E>` (Playbook 1 below) to jump `coord`'s epoch strictly above the fleet high-water mark (e.g., `100`).
- **Revocation Audit Warning:** Any `RevokeNode` or `RotateKey` executed between $E_{\text{bak}}$ and $E_{\text{fleet}}$ must be re-applied from NOC physical/audit logs **before** starting `coord` and publishing the bumped epoch, so previously revoked keys cannot reappear in the new `KeyTable`.

#### 3B. Signing-Key Loss or Compromise
Because endpoints pin `coord`'s `CRYPTO_SUITE_VERSION_V1` public keys (`ECDSA-P384 + ML-DSA-65`) inside `rcn-os`:

- Losing the active online signing key (`coord-v1`) without a pre-pinned fallback would strand the fleet once `LEASE_TTL` expires.
- RCN mitigates this by pinning a second **Offline Recovery Key (`coord-recovery-v1`)** in `keytable.NewVerifier(CRYPTO_SUITE_VERSION_V1, coordV1Pub, coordRecoveryV1Pub)` and storing its private key physically inside the Foundation's bank safe-deposit box (Playbook 2 below).

---

## 3. Exact Component Impact Matrix

| Component | Mode 1: Raft Leader Kill (Quorum Intact) | Mode 2A: Total Outage ($0\text{--}24\text{h}$) | Mode 2B: Total Outage ($>24\text{h}$) | Mode 3: Stale Backup (Before `bump-epoch`) |
|---|---|---|---|---|
| **Direct P2P WG** | **Unaffected** (zero packet loss; peers intact) | **Unaffected** (cached `KeyTable` valid) | **Halted fail-closed** (`PurgeAllPeers()`) | Runs until old `LEASE_TTL` expires, then halts fail-closed |
| **`pqdaemon` PQ PSKs** | **Unaffected** (live UDP ML-KEM-1024 rotations continue) | **Unaffected** for peers with cached ML-KEM keys; on-demand `GetPeerMLKEMKey` fetches fail | **Purged fail-closed** (`pqd.PurgeAll()`, PSKs zeroed) | Continues until `LEASE_TTL` expires, then purged fail-closed |
| **Blind Relay** | **Unaffected** (`KeyTableFilter` reconnects to new leader) | **Unaffected** (relay honors cached `KeyTable` until `LEASE_TTL`) | **Halted fail-closed** (`KeyTableFilter.AllowPeer` returns `false`) | Honors old `KeyTable` until `LEASE_TTL`, rejects rollback table |
| **CRDT Revocations** | **Unaffected** (Raft replicates `RevocationGSet` certs) | **Pre-signed certs enforced** via out-of-band gossip (`MergeRevocationCert`); no *new* certs can be signed | **Fail-closed** (all peers already purged) | Pre-signed certs remain enforced locally; new revocations blocked until `bump-epoch` |
| **New Enrollments / IPAlloc** | **Brief `<1s` pause** during election, then unaffected | **Unavailable** (no quorum / no leader to sign epochs) | **Unavailable** | **Blocked on fleet** (new epochs rejected as `ErrEpochRollback` until `bump-epoch`) |
| **STUN Underlay** | **Unaffected** (`UpdateUnderlay` resumes on new leader) | STUN probes still discover public IP; `UpdateUnderlay` RPCs fail and retry; **existing underlays still route** | **N/A** (all WG peers purged) | `UpdateUnderlay` rejected by fleet until `bump-epoch` |
| **Internal DNS** | **Unaffected** (`dnsync` reconnects to new leader) | **Frozen at last synced zone** (existing A/PTR/NS records keep resolving locally) | **Frozen / unreachable** over purged WG tunnels | Frozen at last synced zone until `bump-epoch` |

---

## 4. Disaster Recovery Playbooks

### Playbook 1: Emergency Epoch Jump After Stale Backup Restore (`rcn-noc bump-epoch`)

Use this procedure whenever a coordinator SQLite database is restored from an older backup whose epoch is lower than (or unknown relative to) endpoints' persisted `coord.last_seen_epoch`.

1. **Stop `coord`** on all nodes so no stale epochs are served while auditing:
   ```bash
   sudo systemctl stop rcn-coord.service
   ```
2. **Restore the SQLite backup** cleanly (delete any mismatched `-wal` / `-shm` sidecar files from the damaged disk first):
   ```bash
   sudo rm -f /var/lib/rcn/coord.db-wal /var/lib/rcn/coord.db-shm
   sudo install -m 0600 /backups/coord-YYYYMMDD.db /var/lib/rcn/coord.db
   ```
3. **Re-apply missing revocations & enrollments** from NOC physical/audit records before bumping:
   ```bash
   rcn-noc revoke --db /var/lib/rcn/coord.db --key-file /etc/rcn/coord-v1.key --node-id <REVOKED_ID>
   ```
4. **Choose a safe target epoch `E_target`** strictly above the highest epoch any endpoint could have seen (check Prometheus `rcn_coord_epoch`, operator logs, or add a conservative safety margin such as `+10000` over the last known epoch).
5. **Execute `rcn-noc bump-epoch`**:
   ```bash
   rcn-noc bump-epoch \
     --db /var/lib/rcn/coord.db \
     --key-file /etc/rcn/coord-v1.key \
     --lease-ttl 24h \
     --to 100000
   # Output: bumped epoch to 100000
   ```
   *(If running a live Raft cluster that already has quorum, `RaftStore.BumpEpoch(minEpoch)` replicates the same epoch jump deterministically across all replicas.)*
6. **Restart `coord`** (or re-seed fresh Raft WALs from the restored snapshot on all 3 nodes) and confirm endpoints converge to epoch `100000` with zero `ErrEpochRollback` errors.

### Playbook 2: Signing-Key Loss or Compromise (`coord-recovery-v1`)

1. **Pre-Condition (Baked into `rcn-os`):** Every endpoint and blind relay pins **two** `CRYPTO_SUITE_VERSION_V1` public keys in `keytable.NewVerifier`:
   - `coord-v1`: active online signing key stored on `coord` hosts (`0600`).
   - `coord-recovery-v1`: cold offline signing key generated via `rcn-noc gen-key --key-id coord-recovery-v1`, printed/archived on encrypted media, and stored in the Foundation's bank **safe-deposit box** (never mounted on an internet-facing host).
2. **Activation on `coord-v1` Loss/Compromise:**
   - Retrieve `coord-recovery-v1` from the safe-deposit box under dual-custody NOC procedure.
   - Provision clean `coord` hardware, restore the audited SQLite database, and run `rcn-noc bump-epoch --key-file /etc/rcn/coord-recovery-v1.key --to <E_target>` to immediately sign an authoritative `SignedKeyTable` accepted by the entire fleet without touching subscriber SD cards.
   - Ship a routine `rcn-os` update retiring the lost/compromised `coord-v1` key and pinning a newly generated online key (`coord-v2`) plus a fresh offline recovery key (`coord-recovery-v2`).

### Playbook 3: Post-24h Fleet Recovery & Anti-Thundering-Herd Protection

When `coord` recovers after a `> 24h` outage, the entire fleet (up to $N = 10{,}000$ endpoints) wakes up in `LeaseExpired` state and reconnects concurrently. RCN prevents a recovery collapse through layered anti-herd controls (detailed in [`CAPACITY_AND_BANDWIDTH_MODEL.md`](CAPACITY_AND_BANDWIDTH_MODEL.md)):

1. **Full-Jitter Reconnect Backoff (`syncer.FullJitterBackoff`):** Endpoints reconnect uniformly across `[0, min(BackoffMax, BackoffBase * 2^attempt))`, spreading gRPC TLS handshakes and `WatchKeyTableUpdates` streams rather than spiking at $t = 0$.
2. **Compact Broadcast + Incremental Deltas:** `Store.SetCompactBroadcast(true)` omits 1,568-byte ML-KEM public keys from the initial full-table snapshot while preserving 32-byte SHA-256 commitments (`MlkemKeyRegistered = true`), cutting per-endpoint catchup payload by $> 90\%$.
3. **Staggered `pqdaemon` Rotations:** With `RotateInterval >= 1s` (`DefaultRotateInterval = 2m`), `pqdaemon` spreads initial per-peer ML-KEM-1024 handshakes uniformly over `[0, RotateInterval]` with `+/-15%` jitter, avoiding simultaneous $O(N^2)$ UDP bursts.
4. **PSK Apply Debounce & Lazy Keepalives:** `Syncer` coalesces bursts of rapid PSK updates (`PSKApplyDebounce`) while bypassing debounce immediately on any revocation or lease expiry, and suppresses unnecessary keepalives (`LazyKeepalive`) for idle peers.
5. **Jittered STUN Probes:** `traversal.STUNRefresher` jitters periodic probes by `+/-20%` (`DefaultSTUNJitterFraction`) so `UpdateUnderlay` RPCs do not align across the fleet.

---

## 5. Verification & Simulation Traceability

Every failure mode and recovery invariant above is backed by both machine-checked Rocq proofs (`formal/CoordFailure.v`, `formal/RaftCoord.v`) and race-tested end-to-end Go simulations (`testing/mockmesh/coord_failure_test.go`):

| Failure / Recovery Invariant | Formal Rocq Theorem (`formal/`) | End-to-End Go Simulation (`testing/mockmesh/coord_failure_test.go`) |
|---|---|---|
| **Raft quorum & leader kill safety** (no split-brain, single committed log, deterministic state machine) | `RaftCoord.v`: `quorum_intersection`, `raft_election_safety`, `raft_log_matching_prefix`, `raft_committed_entry_unique`, `raft_state_machine_safety` | `TestCoordFailure_ThreeNodeEtcdRaftLeaderKillZeroDataDisruption` |
| **Coordinator-down transition soundness** (server state frozen while endpoints step) | `CoordFailure.v`: `coord_down_steps_preserve_server`, `coord_down_steps_are_steps` | `TestCoordFailure_GracefulSurvivalAndFailClosedLeaseExpiry` |
| **Phase A: $0\text{--}24\text{h}$ graceful survival** (P2P WG & live PQ PSKs survive dead `coord`) | `CoordFailure.v`: `coord_outage_p2p_survives_within_lease` | `TestCoordFailure_GracefulSurvivalAndFailClosedLeaseExpiry` (Phase A) |
| **Phase B: $>24\text{h}$ fail-closed cutoff** (bounded revocation via `PurgeAllPeers` + PSK zeroing) | `CoordFailure.v`: `coord_outage_fail_closed_after_lease_expiry` | `TestCoordFailure_GracefulSurvivalAndFailClosedLeaseExpiry` (Phase B) |
| **Phase C: Coordinator recovery** (monotonic epoch refresh restores P2P + PQ PSKs) | `CoordFailure.v`: `coord_recovery_restores_p2p_connectivity` | `TestCoordFailure_GracefulSurvivalAndFailClosedLeaseExpiry` (Phase C) |
| **Stale backup rollback lockout** (anti-rollback rejects epoch $\le \text{last\_seen\_epoch}$) | `CoordFailure.v`: `stale_backup_blocks_sync` | `TestCoordFailure_StaleBackupRollbackLockoutAndBumpEpochRecovery` |
| **Emergency `BumpEpoch` recovery** (`rcn-noc bump-epoch --to <E>` unblocks fleet cleanly) | `CoordFailure.v`: `epoch_bump_unblocks_sync` | `TestCoordFailure_StaleBackupRollbackLockoutAndBumpEpochRecovery` (+ `coord/store` & `coord/cmd/rcn-noc` unit tests) |
| **Out-of-band CRDT revocation during outage** (pre-signed cert evicts revoked peer with `coord` dead) | `CoordFailure.v`: `outage_crdt_revocation_still_enforced` | `TestCoordFailure_OutOfBandCRDTRevocationDuringOutage` |
