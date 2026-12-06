# Retrocomp Network (RCN) — Endpoint Failure Model & Blast-Radius Containment

**Status:** Engineering & Operations Reference (v2 Distributed Public-Key Network)  
**Scope:** Single-endpoint crash isolation, durable anti-rollback, ISP partition & 30-day neglect policy, Raspberry Pi no-RTC clock-skew hardening, SD card loss & PhreakNet recovery, compromised endpoint blast radius, and formal verification traceability  
**Related Docs:** [`COORDINATOR_FAILURE_MODEL.md`](COORDINATOR_FAILURE_MODEL.md), [`DESIGN.md`](DESIGN.md), [`OPERATIONS_MANUAL.md`](OPERATIONS_MANUAL.md), [`TERMS_OF_SERVICE.md`](TERMS_OF_SERVICE.md), [`formal/EndpointFailure.v`](../formal/EndpointFailure.v)

---

## 1. Architectural Principle: Single-Subscriber Fault Isolation

In RCN v2, every subscriber operates an isolated Raspberry Pi Endpoint (`rcn-os`) holding only its own X25519 WireGuard static key, its own ML-KEM-1024 keypair, and a pinned `CRYPTO_SUITE_VERSION_V1` (ECDSA-P384 + ML-DSA-65) verifier for `coord`:

- **Zero Lateral Blast Radius:** Because active data tunnels are peer-to-peer WireGuard (`DirectP2P`) or public-key-filtered blind relays (`BlindRelay`), crashing, unplugging, or losing a single Endpoint has **zero impact** on any other pair of healthy peers.
- **Fail-Closed Verification & Bounded Leases:** Every Endpoint enforces strict monotonic anti-rollback via durable SQLite (`coord.last_seen_epoch`), hybrid authority signatures on full tables and deltas, and a **dual-clock lease check** (wall clock + OS monotonic uptime) bounded by `LEASE_TTL = 24h` (capped at `syncer.MaxLeaseDuration = 48h`).
- **Cryptokey Routing & Authenticated Control Boundaries:** WireGuard `AllowedIPs` binds every overlay IP uniquely to its owning public key, while `coord` enforces per-node authentication on `IPAllocation` and unique ownership on usernames.

---

## 2. Endpoint Failure Taxonomy

### Mode 1: Clean & Dirty Endpoint Reboot (Crash Isolation & Durable Anti-Rollback)

Whether an Endpoint experiences an orderly reboot or a sudden power-pull crash:

1. **Healthy Peer Isolation (`0` Disruption):** While crashed node `C` is offline, all other active peers (`A <-> B`) continue direct P2P WireGuard traffic, blind-relayed traffic, and live direct UDP `pqdaemon` ML-KEM-1024 PSK rotations with **zero interruption** (`endpoint_crash_isolates_other_peers`).
2. **Delegated User DNS Fast Failure:** Central RCN DNS delegates `<username>.user.i.retrocomp.network.` to the subscriber's Endpoint DNS over the overlay. While node `C` is down, queries for `C`'s hosts fail fast with `SERVFAIL` within the central forwarding timeout (`250ms–500ms`) without degrading resolution of central services or other subscribers' zones.
3. **Durable Anti-Rollback Across Reboot:** Rebooting wipes volatile in-memory WireGuard peer state and active PQ PSKs, while local SQLite (`endpoint/db.Database`) preserves the Endpoint's ML-KEM-1024 keypair and its highest verified epoch (`coord.last_seen_epoch`). On startup, `syncer.New` loads `coord.last_seen_epoch` immediately and **rejects** any replayed `SignedKeyTable` or `SignedKeyTableDelta` at `<= persistedEpoch` with `keytable.ErrEpochRollback` (`endpoint_reboot_preserves_anti_rollback`).
4. **Automatic Catchup:** Once the rebooted Endpoint reconnects to `coord`, receives a strictly newer epoch (or publishes its refreshed underlay via `UpdateUnderlay`), `Syncer` reconciles peers and `pqdaemon` negotiates fresh ML-KEM-1024 PSKs automatically.

### Mode 2: Subscriber ISP Partition (`0–24h` / `>24h` / `>30d` Neglect)

When a subscriber's home ISP drops or partitions the Endpoint from `coord` and/or the wider mesh, behavior transitions cleanly across three windows:

- **`0–24h` (Within `LEASE_TTL`):**
  - If the subscriber's home ISP is completely down, remote peers cannot reach that Endpoint (delegated DNS returns fast `SERVFAIL`), while healthy peers remain unaffected and the subscriber's local retro LAN continues operating locally.
  - If only `coord` is unreachable while direct/relayed peer paths remain intact, the Endpoint continues operating normally against its cached `SignedKeyTable` and rotating live ML-KEM-1024 PSKs with cached peers until `LEASE_TTL` expires.
- **`>24h` (Exceeds `LEASE_TTL`):**
  - Once local elapsed time exceeds the `KeyTable` lease (under **either** wall clock or monotonic uptime), `Syncer.CheckLease()` fails closed: cancels any pending PSK debounce timer, calls `wireguard.Backend.PurgeAllPeers()`, zeroes all stored PSKs, invokes `OnLeaseExpired` -> `pqdaemon.Daemon.PurgeAll()`, and marks `SyncStatus.LeaseExpired = true`.
  - Independently, `relay.KeyTableFilter` refuses to forward frames for expired or revoked peers. When ISP connectivity returns, `FullJitterBackoff` reconnects cleanly and installs the latest signed `KeyTable`.
- **`>30d` (Neglect Policy & Automatic Reclamation):**
  - `coord/reaper` scrapes Endpoint health (`rcn_up`) with HA observer liveness merging (`MergeLiveness`) to prevent false positives from single-observer partitions.
  - After **30 consecutive days** of unreachability (`RCNEndpointUnreachable30d`), NOC / automated neglect policy suspends/revokes the Endpoint from the active `KeyTable`, immediately releasing its child client overlay IPs (preventing orphaned allocations from lingering up to the 596-day worst-case TTL bucket step-down) and automatically removing its user DNS delegation via `coord/dnsync`.
  - Reinstating a neglect-suspended subscriber requires **PhreakNet voice authentication** using their physical 20-word recovery passphrase and enrolling a fresh Endpoint keypair.

### Mode 3: Raspberry Pi No-RTC 1970 Clock Skew & Dual-Clock Monotonic Defense

Raspberry Pi 3 and Zero 2 W hardware lack a battery-backed real-time clock (RTC). On cold boot without NTP (or under an active NTP eclipse / backward wall-clock jump), the system wall clock starts at `1970-01-01T00:00:00Z` (`unix = 0`):

1. **Vulnerability Diagnosis (Wall-Clock-Only Bypass):** A naive wall-clock-only expiry check (`wall_time <= expires_at_unix`) evaluates `0 <= expires_at_unix` as `true` indefinitely, failing open forever when `wall_time = 0` even after true time passes `expires_at_unix` (`pi_wall_clock_skew_bypass_diagnosis`).
2. **Hardened Dual-Clock Monotonic Defense (`endpoint/syncer/syncer.go`):**
   - `Syncer` pairs wall-clock checks (`Config.Now`) with an OS monotonic uptime clock (`Config.MonoNow`, defaulting to `start := time.Now(); func() time.Duration { return time.Since(start) }`, which uses Go's monotonic clock reading and is completely immune to `1970-01-01` boots and backward NTP/wall-clock jumps).
   - Whenever a verified `KeyTable` or `KeyTableDelta` is accepted, `Syncer` records `acceptedMono = monoNow()` and computes the nominal lease duration `leaseDuration = clamp(ExpiresAtUnix - IssuedAtUnix, 0, MaxLeaseDuration)` where `MaxLeaseDuration = 48h`.
   - `isLeaseExpiredLocked()` returns `true` whenever **either**:
     - `now().Unix() > expiresAt.Unix()` (wall clock expired, including fast-running clocks), **or**
     - `leaseDuration > 0 && monoNow() - acceptedMono > leaseDuration` (monotonic uptime exceeded the table's nominal lease duration).
   - Both `CheckLease()` and `SetPeerPSK()` (as well as debounced PSK flushes, `MarkPeerActive`, `ReapplyPeers`, and `SyncOnce`) enforce `isLeaseExpiredLocked()`, guaranteeing fail-closed `PurgeAllPeers()` + `pqdaemon.PurgeAll()` within `<= LEASE_TTL` regardless of arbitrary wall-clock skew (`monotonic_lease_defeats_rtc_skew`).

### Mode 4: SD Card Loss / Hardware Theft & PhreakNet 20-Word Recovery

Because an Endpoint's X25519 and ML-KEM-1024 private keys reside on the Raspberry Pi's microSD card, SD card failure, loss, or physical theft is treated as potential key compromise:

1. **Immediate Revocation:** NOC runs `rcn-noc revoke --node-id <OLD_ID>`, incrementing the epoch, removing `old_pk` from the active `KeyTable`, publishing a signed `crdt.RevocationCertificate`, and stripping the user's DNS delegation via `coord/dnsync`.
2. **Permanent Isolation of `old_pk`:** Every synced peer removes `old_pk` from WireGuard and zeroes its PQ PSK immediately; `relay.KeyTableFilter` immediately drops frames from `old_pk` (`DroppedUnauthorized`); and even completely partitioned peers reject `old_pk` once `t_rev + LEASE_TTL` elapses (`sd_loss_revoke_and_reenroll_isolates_old_key`).
3. **Zero-PII PhreakNet 20-Word Recovery:** RCN stores zero digital PII. To re-enroll replacement hardware, the subscriber calls NOC over **PhreakNet** (or the designated NOC voice line) and verbally verifies their pre-arranged **20-word physical recovery passphrase** against the paper record stored in the Foundation's bank safe-deposit box (NOC never asks for any computer password).
4. **Fresh Key Re-Enrollment & Automatic ML-KEM Bootstrap:** The subscriber flashes a fresh `rcn-os` image, generating brand-new X25519 and ML-KEM-1024 keys (`old_pk` can never be re-enrolled). NOC enrolls `new_pk` and sets `SetMLKEMCommitment`; the replacement Endpoint's `Syncer` automatically invokes `RegisterMLKEMKey`, restoring bidirectional direct P2P and live ML-KEM-1024 PQ PSKs with zero manual key-copy steps.

### Mode 5: Compromised / Rooted Raspberry Pi Blast Radius

Assume an adversary obtains full `root` shell access on a subscriber's Endpoint (`Node C`) and extracts its live X25519 + ML-KEM-1024 private keys. RCN strictly bounds the resulting blast radius across every attack surface (`adversary_action_is_step`, `compromised_endpoint_blast_radius_bounded`):

| Rooted Pi Attack Attempt | Defense Mechanism | Observed Outcome |
|---|---|---|
| **Forge unsigned/tampered `SignedKeyTable` or `SignedKeyTableDelta`** | Pinned `CRYPTO_SUITE_VERSION_V1` verifier (ECDSA-P384 + ML-DSA-65) on every Endpoint and relay | Rejected fail-closed (`keytable.ErrInvalidSignatureSet` / `keytable.ErrInvalidSignature`); honest peers' epoch and tables untouched |
| **Spoof another peer's management or client IP in data packets** | WireGuard cryptokey routing (`AllowedIPs` reconciled exclusively from verified `KeyTable`) | Rejected fail-closed (`mockmesh.ErrSourceNotAllowed`); no cross-subscriber IP spoofing possible |
| **Release another subscriber's client IP via `IPAllocation.Release`** | Authenticated gRPC caller identity (`NodeAuthenticator`) + allocation ownership check in `coord/server/ipalloc.go` | Rejected with `codes.PermissionDenied`; victim's allocation intact |
| **Hijack another subscriber's DNS username (`SetUsername`)** | Authoritative uniqueness constraint in `coord/store` (`SQLiteStore` / `MemoryStore`) | Rejected with `store.ErrUsernameInUse`; victim's DNS zone untouched |
| **Flood direct P2P & blind-relayed traffic after NOC zero-strike revocation** | `RevokeNode` + `Syncer` immediate removal (bypassing PSK debounce) + `relay.KeyTableFilter` | **100% dropped** by honest peers (`ErrUnknownPeer`) and blind relay (`DroppedUnauthorized`); `0` frames delivered; honest `A <-> B` traffic unaffected |

---

## 3. Endpoint Failure Summary Matrix

| Failure Mode | Blast Radius | Data Plane (`A <-> B` & Affected Node) | Internal DNS | Security / Revocation Bound | Recovery Path |
|---|---|---|---|---|---|
| **1. Clean / Dirty Reboot** | Affected node only (`0` peer impact) | Healthy peers unaffected; affected node's volatile WG/PSKs reset | Fast `SERVFAIL` (`< 1s`) for crashed node's delegated zone | SQLite `coord.last_seen_epoch` blocks replay `<= persistedEpoch` across reboot | Automatic reconnect, `UpdateUnderlay`, monotonic epoch catchup + fresh PQ PSK |
| **2. ISP Partition (`0–24h` / `>24h` / `>30d`)** | Affected node only | `0–24h`: cached peers OK if reachable; `>24h`: fail-closed purge; `>30d`: neglect revocation | `0–30d`: `SERVFAIL`; `>30d`: delegation stripped (`NXDOMAIN`) via `dnsync` | `<= LEASE_TTL` (`24h`) fail-closed cutoff; `30d` neglect reclaims client IPs | `<30d`: auto-reconnect with `FullJitterBackoff`; `>30d`: PhreakNet 20-word reinstatement |
| **3. Pi No-RTC 1970 Clock Skew** | Affected Pi only | Runs normally up to `24h` uptime; purges WG + PQ PSKs at `24h + 1s` uptime | Unaffected while within `24h` lease; stops on purge | Dual-clock (`wall \|\| monotonic <= clamp(TTL, 48h)`) defeats `1970-01-01` & backward jumps | Restores on NTP sync or fresh signed `KeyTable` epoch from `coord` |
| **4. SD Card Loss / Theft** | Affected subscriber only | `old_pk` cut off on sync (`<= 24h` if partitioned); replacement `new_pk` restores P2P + PQ PSK | Old delegation stripped on revoke; restored for replacement node | Permanent `old_pk` isolation on peers & `relay.KeyTableFilter` (no key reuse) | NOC revoke + PhreakNet 20-word voice auth + enroll fresh Pi + auto `RegisterMLKEMKey` |
| **5. Compromised / Rooted Pi** | Bounded to own keypair & own IPs until revoked | Cannot spoof peer IPs or forge tables; `100%` direct & relay flood dropped post-revocation | Cannot hijack peer usernames (`ErrUsernameInUse`); own zone stripped on revoke | Zero-strike revocation isolates within `ms` (synced) or `<= 24h` (partitioned) | NOC zero-strike revoke (`rcn-noc revoke`), audit logs, fresh hardware re-enrollment |

---

## 4. Operational Recovery Playbooks

### Playbook A: SD Card Loss / Theft & PhreakNet 20-Word Reinstatement

1. **Immediate Containment:** Revoke the lost or stolen Endpoint immediately so `old_pk` is stripped from all peers, blind relays, and central DNS delegations:
   ```bash
   rcn-noc revoke --db /var/lib/rcn/coord.db --key-file /etc/rcn/coord-v1.key --node-id <OLD_NODE_ID>
   ```
2. **Out-of-Band Identity Verification:** Receive the subscriber's call over **PhreakNet** (or designated NOC voice line) and verify their **20-word physical recovery passphrase** against the Foundation's paper record in the bank safe-deposit box. Never request any system password.
3. **Replacement Enrollment:** After the subscriber boots a freshly flashed `rcn-os` SD card and provides their new X25519 public key and 32-byte ML-KEM-1024 SHA-256 commitment:
   - Enroll the replacement node (`EnrollNode`) with a new `node_id` and `new_pk` (never reusing `old_pk`).
   - Record the commitment (`SetMLKEMCommitment`) and reassign the subscriber's username (`SetUsername`).
   - Confirm the replacement Endpoint automatically executes `RegisterMLKEMKey`, appears authorized on `relay.KeyTableFilter`, and completes live ML-KEM-1024 PSK handshakes.

### Playbook B: Zero-Strike Containment of a Compromised / Rooted Pi

1. **Revoke Immediately:** Execute `rcn-noc revoke --node-id <COMPROMISED_NODE_ID>` to publish a new `SignedKeyTable` epoch and signed `crdt.RevocationCertificate`.
2. **Verify Edge Enforcement:** Confirm `relay` Prometheus metrics show `DroppedUnauthorized` incrementing for any continued flood packets from the revoked key, and confirm central `dnsync` removed the node's `<username>.user.i.retrocomp.network.` delegation.
3. **Optional Out-of-Band Gossip:** If a network partition delays `WatchKeyTable` delivery to any peer, distribute the signed `RevocationCertificate` (`rcn-revoke-v1`) out-of-band so `Syncer.MergeRevocationCert` evicts the key immediately without waiting for `LEASE_TTL`.
4. **Re-Enrollment Gate:** Re-enroll the subscriber only after physical hardware wipe / fresh `rcn-os` flash and PhreakNet 20-word voice verification.

---

## 5. Formal Verification & End-to-End Simulation Traceability

Every endpoint failure invariant above is backed by machine-checked, axiom-free Rocq 9.3.0 proofs in [`formal/EndpointFailure.v`](../formal/EndpointFailure.v) (all 9 theorems) and race-tested Go unit & end-to-end simulations in [`endpoint/syncer/syncer_test.go`](../endpoint/syncer/syncer_test.go) and [`testing/mockmesh/endpoint_failure_test.go`](../testing/mockmesh/endpoint_failure_test.go):

| Failure / Security Invariant | Formal Rocq Theorem (`formal/EndpointFailure.v`) | Go Unit / End-to-End Simulation |
|---|---|---|
| **Offline-node step preservation & soundness** (crashed node state frozen while system advances) | `node_offline_steps_preserve_node`, `node_offline_steps_are_steps` | `testing/mockmesh/endpoint_failure_test.go`: `TestEndpointFailure_CrashIsolationAndRebootAntiRollback` |
| **Zero blast radius on healthy peers** (both `DirectP2P` and `BlindRelay` unaffected by peer crash) | `endpoint_crash_isolates_other_peers` | `testing/mockmesh/endpoint_failure_test.go`: `TestEndpointFailure_CrashIsolationAndRebootAntiRollback` |
| **Durable anti-rollback across reboot** (SQLite `nd_max_epoch` rejects replayed tables/deltas `<= persistedEpoch`) | `endpoint_reboot_preserves_anti_rollback` | `testing/mockmesh/endpoint_failure_test.go`: `TestEndpointFailure_CrashIsolationAndRebootAntiRollback` |
| **No-RTC Pi 1970 wall-clock bypass diagnosis** (wall-clock-only check fails open at `wall_time = 0`) | `pi_wall_clock_skew_bypass_diagnosis` | `endpoint/syncer/syncer_test.go`: `TestSyncer_MonotonicLeaseDefeatsPi1970ClockSkew` |
| **Dual-clock monotonic lease remedy** (wall + monotonic uptime fails closed in `<= LEASE_TTL` under 1970 freeze, `-10y` jump, and `+25h` fast clock) | `monotonic_lease_defeats_rtc_skew` | `endpoint/syncer/syncer_test.go`: `TestSyncer_MonotonicLeaseDefeatsPi1970ClockSkew`; `testing/mockmesh/endpoint_failure_test.go`: `TestEndpointFailure_PiNoRTC1970ClockSkewFailClosed` |
| **SD card loss revoke & re-enroll safety** (`old_pk` permanently isolated on peers & relay; replacement `new_pk` restores bidirectional P2P + PQ PSK) | `sd_loss_revoke_and_reenroll_isolates_old_key` | `testing/mockmesh/endpoint_failure_test.go`: `TestEndpointFailure_SDCardLossRevokeAndReenroll` |
| **Compromised endpoint adversary catalog soundness** (all 5 active attack classes are valid transitions leaving server/honest state intact) | `adversary_action_is_step` | `testing/mockmesh/endpoint_failure_test.go`: `TestEndpointFailure_CompromisedPiBlastRadiusBounded` |
| **Bounded compromised Pi blast radius** (authentic local tables, no IP spoofing, no unauthorized release/username hijack, `100%` post-revocation drop) | `compromised_endpoint_blast_radius_bounded` | `testing/mockmesh/endpoint_failure_test.go`: `TestEndpointFailure_CompromisedPiBlastRadiusBounded` |
