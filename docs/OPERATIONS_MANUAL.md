# Retrocomp Network (RCN) — NOC Operations Manual (v2)

**Status:** Production Runbook (v2 Distributed Public-Key Network)  
**Organization:** Retrocomp Networks Foundation, Inc.  
**Supersedes:** `design.pdf` pp. 9–10 (retiring legacy "Adding New Core Routers" and "Adding New Ingresses" stubs and completing Network Management & Monitoring)

---

## 1. General Operating Principles

- **Small, Trusted NOC Core**: Core control-plane infrastructure (`coord` and optional `relay` hosts) is operated exclusively by a small team of vetted Retrocomp Networks Foundation, Inc. administrators.
- **Strict Human-Only, In-Person Onboarding**: There are **no public signup APIs** ("no public clanker APIs"). Every subscriber must meet a NOC representative **in person** (for example, at a Vintage Computer Festival or local retrocomputing meetup) to prove they are an adult human and execute the physical Subscriber Agreement.
- **Zero-Strike Abuse Policy**: Violations of the [Terms of Service](TERMS_OF_SERVICE.md) or falsified identity result in **immediate public-key blacklisting (`rcn-noc revoke`)**. There is no three-strike system.
- **Control Plane Only**: NOC servers never inspect or terminate encrypted subscriber WireGuard tunnels. Operational visibility relies on control-plane state, signed epoch propagation, and Prometheus `/metrics` telemetry.

---

## 2. In-Person Human Vetting & Onboarding Checklist

Every NOC representative onboarding a new subscriber at an event must execute this exact checklist:

### 2.1 Verification & Paperwork
1. **Verify Age & Identity**: Inspect a valid **government-issued photo ID** confirming the applicant is a natural person **at least 18 years old**. Do not photocopy or photograph the ID.
2. **Collect Signed Subscriber Agreement**: Have the applicant review, initial (Indemnification, No Expectation of Privacy, Age Requirements), check all boxes, and sign the physical Subscriber Agreement and acknowledge the [Terms of Service](TERMS_OF_SERVICE.md). Countersign and date as NOC Representative.
3. **Record Duplicate Carbon-Paper Enrollment Form**: Using **duplicate carbon paper** (top copy for the subscriber, carbon copy for NOC records), legibly record:
   - **Contact Information**:
     - Full legal name
     - Physical mailing address
     - Email address (for the status-updates mailing list and outage/abuse notices only)
     - Telephone number
   - **Technical Information**:
     - Preferred username / DNS subdomain (`<user>.user.i.retrocomp.network`)
     - **44-character base64 WireGuard public key** (from the subscriber's `http://rcn-endpoint.local/` printout)
     - **44-character base64 ML-KEM-1024 SHA-256 commitment** (`ML-KEM-1024 Fingerprint` from the same printout — Option A PQ hardening)
     - **Randomly generated 20-word recovery passphrase** (generated offline by the NOC representative for future PhreakNet voice authentication)

### 2.2 Physical Records Security ("Retrocomp Networks' Pact")
- **Zero Digital PII Storage**: Never enter the subscriber's legal name, street address, phone number, or 20-word passphrase into any database, spreadsheet, cloud drive, or ticketing system.
  - *Sole digital exception*: The subscriber's **email address** is added to the status/outage announcement mailing list (and used solely for outage, abuse, or disconnection notices), and the chosen **username** is used for internal DNS zone configuration.
- **Safe-Deposit-Box Storage**: File the carbon copy in the physical NOC subscriber folder and transfer it to the Foundation's bank **safe-deposit box** upon returning from the event.
- **Destruction on Termination**: Upon voluntary termination or permanent disconnection, retrieve the paper record, **physically shred** it, and remove the email address from the mailing list.

### 2.3 Post-Event Provisioning & Welcome Letter
1. Select the next available unique non-zero `node-id` and unused management IP in **`10.253.0.0/16`**.
2. Run `rcn-noc enroll` with both `--wg-pubkey-b64` and `--mlkem-sha256-b64` (Section 3.2).
3. Configure the subscriber's internal DNS subdomain (`<user>.user.i.retrocomp.network`).
4. Mail a **physical postal welcome letter** to the verified mailing address containing:
   - Assigned Endpoint management IP (`10.253.x.x`)
   - Assigned DNS zone (`<user>.user.i.retrocomp.network`)
   - Confirmation copy of the subscriber's **20-word voice recovery passphrase** and the PhreakNet NOC support number.

---

## 3. `rcn-noc` CLI Administration Runbooks

The `rcn-noc` binary (`coord/cmd/rcn-noc`) operates directly on the persistent SQLite WAL coordination database (`/var/lib/rcn/coord.db`) and `CRYPTO_SUITE_VERSION_V1` hybrid signing key file (`/etc/rcn/coord-v1.key`).

> **Important Operational Note:** `rcn-noc` opens SQLite directly (`--db`) and writes a new signed epoch. When modifying a live `coord` server, stop `rcn-coord.service` briefly during offline CLI maintenance—or ensure the daemon reloads/restarts immediately afterward—so `coord`'s in-memory `WatchKeyTable` broadcaster fans out the updated epoch immediately.

### 3.1 Generate Coordination Authority Signing Key (`gen-key`)

Generates a fresh `CRYPTO_SUITE_VERSION_V1` hybrid keypair (**ECDSA-P384 + ML-DSA-65**), writing the private key (`0600`) and optional pinned public key bundle (`0644`) for embedding in `rcn-os` and `relay`:

```bash
rcn-noc gen-key \
  --key-file /etc/rcn/coord-v1.key \
  --pub-out /etc/rcn/coord-v1.pub.json \
  --key-id coord-v1
# Pass --force only when intentionally overwriting an existing key file.
```

### 3.2 Enroll a Human-Vetted Subscriber (`enroll`)

Enrolls a new Endpoint with its 44-character WireGuard public key, optional Option A 44-character ML-KEM-1024 SHA-256 commitment, management IP (`10.253.0.0/16`), and preferred fallback relay region:

```bash
rcn-noc enroll \
  --db /var/lib/rcn/coord.db \
  --key-file /etc/rcn/coord-v1.key \
  --lease-ttl 24h \
  --node-id 42 \
  --wg-pubkey-b64 "AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA=" \
  --mlkem-sha256-b64 "BBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBB=" \
  --mgmt-ip 10.253.0.42 \
  --relay-region sjc
# Optional repeatable --underlay host:port flags if the Endpoint has a static public IP.
# Output: enrolled node 42 (mgmt=10.253.0.42, epoch=17)
```

### 3.3 Record Option A ML-KEM Commitment Retroactively (`set-mlkem-commit`)

If a legacy subscriber was enrolled before providing an ML-KEM-1024 fingerprint (and has not yet registered a full ML-KEM public key), record their in-person commitment:

```bash
rcn-noc set-mlkem-commit \
  --db /var/lib/rcn/coord.db \
  --key-file /etc/rcn/coord-v1.key \
  --node-id 42 \
  --mlkem-sha256-b64 "BBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBB="
# Output: set mlkem commitment for node 42 (sha256=BBBB..., epoch=18)
```

### 3.4 Manually Allocate or Release a Client IP (`allocate` / `release`)

Subscribers normally request and release `10.128.0.0/10` client IPs themselves via `IPAllocation` gRPC. NOC operators can intervene manually when needed:

```bash
# Allocate the next lowest available IP in 10.128.0.0/10:
rcn-noc allocate \
  --db /var/lib/rcn/coord.db \
  --key-file /etc/rcn/coord-v1.key \
  --node-id 42

# Or allocate a specific client IP in 10.128.0.0/10:
rcn-noc allocate \
  --db /var/lib/rcn/coord.db \
  --key-file /etc/rcn/coord-v1.key \
  --node-id 42 \
  --ip 10.128.0.10

# Release a specific client IP from a node:
rcn-noc release \
  --db /var/lib/rcn/coord.db \
  --key-file /etc/rcn/coord-v1.key \
  --node-id 42 \
  --ip 10.128.0.10
```

### 3.5 Revoke a Subscriber (`revoke`)

Permanently blacklists the node's WireGuard public key in `revoked_keys`, removes the peer from the active `KeyTable`, cascades deletion of all child `10.128.0.0/10` client IP allocations, and increments the signed epoch:

```bash
rcn-noc revoke \
  --db /var/lib/rcn/coord.db \
  --key-file /etc/rcn/coord-v1.key \
  --node-id 42
# Output: revoked node 42 (epoch=19)
```

### 3.6 Inspect Active Peers & Revocation Log (`list-peers` / `list-revoked`)

```bash
rcn-noc list-peers \
  --db /var/lib/rcn/coord.db \
  --key-file /etc/rcn/coord-v1.key
# Output: node=42 mgmt=10.253.0.42 wg_pubkey=... client_ips=[10.128.0.10] underlays=[...] region="sjc"

rcn-noc list-revoked \
  --db /var/lib/rcn/coord.db \
  --key-file /etc/rcn/coord-v1.key
# Output: wg_pubkey=... epoch=19 revoked_at=2026-05-01T18:42:10Z
```

---

## 4. Infrastructure Deployment & Maintenance (`coord` and `relay`)

The legacy 6-VM BIRD `core-*` and `ingress-*` topology is retired. Production infrastructure consists of two minimal Vultr VMs managed declaratively in `infrastructure/terraform/`:

| VM | Terraform Resource | Plan / OS | Firewall Group & Exposed Ports |
| :--- | :--- | :--- | :--- |
| **`coord-sjc`** | `vultr_instance.coord_sjc` + reserved IPv4/IPv6 | `vc2-1c-1gb` / Debian 13 (`os_id = 2625`) | `vultr_firewall_group.coord`: `9443/tcp` (gRPC TLS), `3478/udp` (STUN), `51820/udp` (WG mgmt), `53/tcp+udp` (DNS), `22/tcp` (**strictly `var.admin_cidr` IPv4 only**) |
| **`relay-sjc`** | `vultr_instance.relay_sjc` + reserved IPv4/IPv6 | `vc2-1c-1gb` / Debian 13 (`os_id = 2625`) | `vultr_firewall_group.relay`: `51820/udp` (blind relay), `3478/udp` (STUN), `22/tcp` (**strictly `var.admin_cidr` IPv4 only**) |

### 4.1 Provisioning with Terraform (Vultr)

`var.admin_cidr` is validated to require a strict IPv4 CIDR block so SSH (`22/tcp`) is never exposed to `0.0.0.0/0`:

```bash
cd infrastructure/terraform
export TF_VAR_VULTR_API_KEY="<vultr-api-key>"
export TF_VAR_admin_cidr="<operator-static-ip>/32"

terraform init
terraform fmt -check
terraform validate
terraform plan
terraform apply
```

Record the Terraform outputs (`coord_sjc_ipv4`, `coord_sjc_ipv6`, `relay_sjc_ipv4`, `relay_sjc_ipv6`) and update public DNS A/AAAA records for `coord.retrocomp.network` and `relay-sjc.retrocomp.network`.

### 4.2 Binary Deployment & Systemd Services

`cloud-config/coord.yaml` and `cloud-config/relay.yaml` create the unprivileged `rcn:rcn` system account, configure UFW rules, tune UDP socket buffers (`16 MiB` on `relay-sjc`), and install hardened systemd units (`NoNewPrivileges=true`, `ProtectSystem=strict`, `ProtectHome=true`, `PrivateTmp=true`):

- **`coord-sjc` (`/etc/systemd/system/rcn-coord.service`)**:
  - Install binary to `/usr/local/bin/coord` (`0755`) and `rcn-noc` to `/usr/local/bin/rcn-noc` (`0755`).
  - Data directory `/var/lib/rcn` (`rcn:rcn`, `0750`); secret key directory `/etc/rcn` (`rcn:rcn`, `0700`).
  - Production flags:
    ```bash
    /usr/local/bin/coord \
      --db-path /var/lib/rcn/coord.db \
      --key-file /etc/rcn/coord-v1.key \
      --pub-out /etc/rcn/coord-v1.pub.json \
      --listen :9443 \
      --stun-listen :3478 \
      --lease-ttl 24h \
      --max-ips-per-node 16 \
      --tls-cert /etc/rcn/tls/coord.crt \
      --tls-key /etc/rcn/tls/coord.key \
      --tls-client-ca /etc/rcn/tls/client-ca.crt \
      --auth-mode wg-ip-or-mtls
    ```
- **`relay-sjc` (`/etc/systemd/system/rcn-relay.service`)**:
  - Install binary to `/usr/local/bin/rcn-relay` (`0755`) and copy the **public** pinned key bundle `/etc/rcn/coord-v1.pub.json` (`0644`, never copy the private `.key` file to a relay!).
  - Production flags (with public-key-only allowlist sync enabled):
    ```bash
    /usr/local/bin/rcn-relay \
      --listen :51820 \
      --stun-listen :3478 \
      --coord-addr coord.retrocomp.network:9443 \
      --coord-pub-file /etc/rcn/coord-v1.pub.json
    ```

### 4.3 TLS / mTLS Certificate Rotation

`coord` enforces **TLS 1.3** (`auth.NewServerTLSConfig`). Rotate server certificates (`coord.crt` / `coord.key`) at least 14 days before expiration:
1. Issue a new ECDSA P-384 server certificate with SANs `coord.retrocomp.network` and `10.254.254.254`.
2. Atomically replace `/etc/rcn/tls/coord.crt` (`0644`) and `/etc/rcn/tls/coord.key` (`0600`, `rcn:rcn`).
3. Restart `rcn-coord.service` (`systemctl restart rcn-coord.service`). Already-synced WireGuard P2P data-plane tunnels are unaffected during the ~1s restart.
4. For mTLS client CA rotation, append both the retiring and new CA certificates to `/etc/rcn/tls/client-ca.crt` during the overlap window before removing the retiring CA.

### 4.4 SQLite WAL Backups & Signing Key Backup

Because `coord.db` runs in `WAL` mode, **never** back it up with a plain `cp` while `coord` is running (doing so risks copying an inconsistent `-wal`/`-shm` snapshot). Use SQLite's online backup API:

```bash
# Daily encrypted backup cron (run as rcn or root):
TS=$(date -u +%Y%m%dT%H%M%SZ)
sqlite3 /var/lib/rcn/coord.db ".backup '/var/backups/rcn/coord-${TS}.db'"
sqlite3 "/var/backups/rcn/coord-${TS}.db" "PRAGMA integrity_check;"
# Encrypt with operator age/GPG key before transferring offsite:
age -r "<noc-backup-pubkey>" -o "/var/backups/rcn/coord-${TS}.db.age" "/var/backups/rcn/coord-${TS}.db"
shred -u "/var/backups/rcn/coord-${TS}.db"
```

**Signing Key Backup (`/etc/rcn/coord-v1.key`)**: Immediately after generating a new `CRYPTO_SUITE_VERSION_V1` key, store an offline encrypted copy (e.g., encrypted USB or paper backup) inside the Foundation's **safe-deposit box**. Never commit `/etc/rcn/coord-v1.key` to Git or object storage in plaintext.

---

## 5. Monitoring & Alerting Runbook

### 5.1 Endpoint Prometheus `/metrics` Contract

Every RCN Endpoint exposes OpenMetrics/Prometheus gauges (`text/plain; version=0.0.4; charset=utf-8`) on its management IP (`http://10.253.x.x/metrics`), implemented in `endpoint/controllers/metrics.go`:

| Metric | Type | Meaning | Healthy Target |
| :--- | :--- | :--- | :--- |
| `rcn_up` | `gauge` | Endpoint daemon liveness (`1` = up) | `1` |
| `rcn_sync_epoch` | `gauge` | Highest verified `KeyTable` epoch applied | Within `<= 1` of `coord` head epoch |
| `rcn_peer_count` | `gauge` | Active remote WireGuard peers programmed | `N_enrolled - 1` |
| `rcn_pq_psk_peers` | `gauge` | Active remote peers with negotiated ML-KEM-1024 `PresharedKey` | Matches peers with registered ML-KEM keys |
| `rcn_lease_expired` | `gauge` | Fail-closed lease state (`1` = expired, `0` = valid) | `0` |
| `rcn_coord_connected` | `gauge` | Live `WatchKeyTable` gRPC stream state (`1` = connected, `0` = disconnected) | `1` |
| `rcn_nat_mapping_count` | `gauge` | Configured 1:1 `nftables` NAT mappings | Matches subscriber's active retro hosts |

### 5.2 Core Infrastructure (`coord` & `relay`) Health Checks

Monitor `coord-sjc` and `relay-sjc` continuously:
- **Process & Unit Health**: `systemctl is-active rcn-coord.service` / `rcn-relay.service`, plus `journalctl -u rcn-coord -f` checking for `"refreshed key table lease"` every 12 hours (`leaseTTL / 2`).
- **STUN Probe**: Send periodic RFC 5389 Binding Requests to `coord.retrocomp.network:3478` and `relay-sjc.retrocomp.network:3478` and assert valid XOR-MAPPED-ADDRESS responses.
- **Relay Counters**: On clean shutdown (and periodic health checks), inspect `relay` logs for unexpected spikes in `dropped_unauthorized`, `dropped_malformed`, or `dropped_peer_limit`.
- **Disk & SQLite Health**: Alert if `/var/lib/rcn` exceeds 80% disk usage or if `coord.db-wal` grows abnormally (indicating a stuck reader preventing checkpointing).

### 5.3 Recommended Prometheus Alerting Rules

| Alert Name | Condition | Severity | Action |
| :--- | :--- | :--- | :--- |
| `RCNCoordDown` | `coord` gRPC `:9443` unreachable for `> 2m` | **Critical** | Immediate NOC page; peers remain live on cached tunnels up to remaining `24h` lease, so restore well before `12h` |
| `RCNLeaseRefreshStalled` | No `rcn_sync_epoch` advance across mesh for `> 14h` | **Critical** | Inspect `rcn-coord` lease refresher logs and disk space; if `24h` expires, the entire mesh fails closed |
| `RCNEndpointLeaseExpired` | `rcn_lease_expired == 1` for `> 5m` | **Warning** | Endpoint failed closed; check connectivity to `coord:9443` or Pi NTP clock skew |
| `RCNPQPSKCoverageDrop` | `rcn_pq_psk_peers < rcn_peer_count` for `> 15m` (among PQ-registered peers) | **Warning** | Check UDP `51821` reachability or `pqdaemon` logs |
| `RCNEndpointUnreachable30d` | `rcn_up` scrape failing continuously for `30d` | **Info / Policy** | Trigger Section 6.2 Neglect Playbook |

---

## 6. Incident Response Playbooks

### 6.1 Abuse Playbook (Zero-Strike Immediate Revocation)

Triggered by: DoS/packet flood, unauthorized scanning/exploitation, AI/LLM agent access (e.g., OpenClaw), subletting/proxy resale, copyright/legal abuse, or falsified ID.

1. **Immediate Containment (Target: < 5 minutes)**:
   ```bash
   rcn-noc revoke --db /var/lib/rcn/coord.db --key-file /etc/rcn/coord-v1.key --node-id <NODE_ID>
   systemctl restart rcn-coord.service
   ```
   - Connected Endpoints receive the new signed epoch via `WatchKeyTable` within seconds and immediately remove the revoked peer and zero its ML-KEM PSK.
   - Even any temporarily partitioned Endpoint is mathematically guaranteed to reject the revoked key within `<= 24h` (`bounded_revocation_under_partition`).
   - All child `10.128.0.0/10` client IPs are released automatically.
2. **Verify Propagation**:
   - Confirm key appears in `rcn-noc list-revoked` and is absent from `rcn-noc list-peers`.
   - Confirm healthy Endpoints advance `rcn_sync_epoch` past the revocation epoch.
3. **Notification Cascade** (using physical paper record from the safe-deposit box):
   - **Step 1 — Phone Call**: Call the subscriber's recorded phone number to explain the disconnection.
   - **Step 2 — Email**: Send written notice to the subscriber's email address.
   - **Step 3 — Postal Mail**: Send physical disconnection notice to the recorded mailing address.
4. **Disposition**:
   - *Falsified ID*: Permanent ban; **no appeals process**; shred physical record and unsubscribe email.
   - *Other ToS Violation*: NOC may grant reprieve only after verified remediation (requiring a brand-new key enrollment; revoked keys can never be reused). On permanent termination, physically shred the carbon-paper record and remove the email from the mailing list.

### 6.2 Neglect Playbook (30-Day Inactivity & PhreakNet Reinstatement)

Triggered when an Endpoint fails to respond to health checks / pings for **30 consecutive days**:

1. **Remove Inactive Peer & Release Client IPs**:
   - Revoke the inactive Endpoint via `rcn-noc revoke --node-id <NODE_ID>` (this frees active mesh slots and immediately releases all child `10.128.0.0/10` client IPs rather than letting them linger up to 596 days).
   - Retain the subscriber's physical paper folder in the safe-deposit box in suspended/grace status (do **not** shred unless the subscriber requests permanent termination).
   - Notify the subscriber via email that their Endpoint was suspended for 30-day inactivity.
2. **Voice Reinstatement via PhreakNet**:
   - The subscriber calls the RCN NOC over **PhreakNet** (or designated NOC voice line).
   - Retrieve the subscriber's paper record and verify **their pre-arranged 20-word recovery passphrase** verbally. Never ask for any computer password.
   - Instruct the subscriber to reset/regenerate a fresh WireGuard keypair and ML-KEM-1024 keypair on their Endpoint (old revoked keys are permanently rejected by `ever_keys` / `revoked_keys`).
   - Enroll the fresh public keys under a new `node-id` (re-using their previous management IP if desired) via `rcn-noc enroll` and confirm live sync.

### 6.3 Emergency Key Rotation Playbooks

#### A. Subscriber Endpoint Key Compromise
- **Self-Service (Non-Compromised Routine Rotation)**: An authenticated Endpoint calls `Coordination.RotateKey(new_wg_public_key)`, which atomically replaces its key and blacklists the old key in a single epoch.
- **Compromised Endpoint (Stolen Pi / SD Card)**: Immediately execute `rcn-noc revoke --node-id <NODE_ID>`. Re-enroll the subscriber on fresh hardware only after PhreakNet 20-word passphrase verification or in-person re-verification.

#### B. Coordination Authority Key Rollover (`CRYPTO_SUITE_VERSION_V1`)
Because `keytable.Verifier` supports multiple pinned `key_id` entries simultaneously, planned authority key rollover is zero-downtime:
1. Generate a new keypair with a distinct key ID:
   ```bash
   rcn-noc gen-key --key-file /etc/rcn/coord-v2027.key --pub-out /etc/rcn/coord-v2027.pub.json --key-id coord-v2027
   ```
2. Ship an OTA `rcn-os` update (and update `relay` bundles) pinning **both** `coord-v1` and `coord-v2027` in the trusted verifier keyset.
3. Once all active Endpoints have upgraded, switch `rcn-coord.service` to `--key-file /etc/rcn/coord-v2027.key` and restart.
4. In a subsequent release, remove the retired `coord-v1` public key from the trust bundle.
5. **Emergency Compromise of `/etc/rcn/coord-v1.key`**: Immediately take `coord` offline, generate a new authority keypair (`coord-emerg-YYYYMMDD`)—or retrieve the offline safe-deposit-box recovery key (`coord-recovery-v1`, Section 8.4)—distribute a newly signed emergency `rcn-os` image / trust bundle containing **only** the new key, and instruct subscribers to verify the out-of-band SHA-256 fingerprints published via the subscriber mailing list and website before updating.

---

## 7. Blind Relay Horizontal Scaling Plan

Because RCN's blind encrypted UDP relay (`rcn-relay`) holds **zero subscriber private keys**, performs **zero WireGuard decryption**, and routes opaque UDP frames solely by WireGuard static public key (`relay/protocol.go`), scaling relay capacity never expands the cryptographic trust boundary. This runbook defines concrete NOC alert thresholds and a four-stage horizontal scaling playbook so the team scales proactively across `50 → 100 → 500 → 1,000+` nodes (see [Quantitative Capacity & Bandwidth Model](CAPACITY_AND_BANDWIDTH_MODEL.md) for the underlying measurements and sensitivity sweeps).

### 7.1 Capacity Alert Thresholds (Yellow / Orange / Red)

Monitor every active relay VM continuously via Prometheus/node metrics, `relay.Server.Stats()`, `relay.Server.ActivePeers()`, and `relay.KeyTableFilter` health probes:

| Signal / Metric | **Yellow (Plan / Watch)** | **Orange (Scale Now)** | **Red (Critical Page / Mitigate)** | Primary NOC Action |
| :--- | :--- | :--- | :--- | :--- |
| **Sustained 5-min Relay Egress** | `> 2.5 Mbps` (approaching 1 TB/mo = `3.09 Mbps` steady) | `> 10 Mbps` (Stage 1 trigger) | `> 50 Mbps` on a single relay (Stage 2 trigger) or `> 120 kpps` (`150 kpps` single-vCPU ceiling) | Yellow: verify $f_{\text{sym}}$ and top talkers. Orange: execute Stage 1 regional sharding. Red: execute Stage 2 sub-region sharding / SKU upgrade & rate guardrails. |
| **Monthly Transfer Forecast** (% of Vultr VM quota) | `>= 60%` of VM monthly transfer quota (Stage 1 trigger on `vc2-1c-1gb` 1 TB/mo) | `>= 80%` of VM monthly transfer quota | `>= 95%` of VM monthly transfer quota (imminent overage / throttling) | Provision regional sibling relay (Stage 1) or upgrade relay VM bandwidth SKU (Stage 2) before end of billing cycle. |
| **`ActivePeers`** (`relay.Server.ActivePeers()`) | `>= 50` peers or `>= 50%` of `--max-peers` | `>= 150` peers or `>= 75%` of `--max-peers` | `>= 90%` of `--max-peers` or any `DroppedPeerLimit > 0` | Raise `--max-peers` if CPU/egress headroom exists; otherwise shard subscribers across regional relays. |
| **`DroppedUnauthorized` Spike** (`relay.Stats.DroppedUnauthorized`) | `> 10 / min` sustained for `10m` | `> 100 / min` sustained for `5m` | `> 1,000 / min` or sustained flood | Check `rcn-noc list-revoked` (recently revoked peer retrying?), confirm `KeyTableFilter` epoch matches `coord` head, and run Section 6.1 abuse triage / firewall rate-limiting if external scan or abuse. |
| **`KeyTableFilter.LeaseExpired`** | — *(must always be `false`)* | — *(must always be `false`)* | **`true` (Immediate Critical Page)** | Relay has failed closed and is dropping **all** forwarded traffic. Check connectivity to `--coord-addr`, `coord` lease refresher health, and host NTP clock skew immediately. |
| **Symmetric-NAT Share ($f_{\text{sym}}$)** | `> 20%` of active endpoints | `> 30%` of active endpoints | `> 40%` of active endpoints | Relay load scales nonlinearly ($p_{\text{either}} = 1 - (1 - f_{\text{sym}})^2$ vs. $p_{\text{both}} = f_{\text{sym}}^2$). Audit STUN reachability (`:3478`), hole-punching health, and accelerate Stage 3 IPv6-first underlay priority. |

### 7.2 4-Stage Horizontal Scaling Playbook

#### Stage 0 ($N < 50$): Single Regional Relay (`relay-sjc`)
- **Topology**: Single Vultr `vc2-1c-1gb` (`relay-sjc`, 1 vCPU, 1 GiB RAM, 1–2 TB/mo included egress) serving `relay-sjc.retrocomp.network` (`51820/udp` blind relay, `3478/udp` embedded STUN).
- **Operational Posture**: Standard Section 4.2 deployment with `--coord-addr coord.retrocomp.network:9443 --coord-pub-file /etc/rcn/coord-v1.pub.json`. No regional sharding required; monitor Section 7.1 thresholds weekly.

#### Stage 1 ($N = 50\text{--}150$, or sustained egress $> 10\text{ Mbps}$, or $> 60\%$ monthly transfer quota): Multi-Region Home-Relay Sharding (`us-west`, `us-east`, `eu-central`)
- **Home-Region Routing Model (Zero Cross-Relay Trunking)**:
  - Each enrolled Endpoint is assigned a nearest home region in `PeerRecord.relay_region` (propagated via signed `KeyTable` / `LocatorLWWMap` in `coord/store` and `pkg/crdt`): `us-west` (San Jose / `sjc`), `us-east` (Newark / `ewr`), or `eu-central` (Frankfurt / `fra`).
  - Every symmetric-NAT Endpoint sends `MsgTypeRegister` and `MsgTypeKeepalive` (40 B `RCNR v1` frames) to its own home relay (`<home-region>.relay.retrocomp.network:51820`).
  - When Peer A must transmit a relayed packet (`MsgTypeForward`) to Peer B, Peer A looks up **Peer B's** `PeerRecord.relay_region` and sends the encrypted `RCNR` frame directly to **Peer B's home relay**, which looks up Peer B's registered UDP `IP:port` and forwards the opaque payload verbatim.
  - **Key Architectural Invariant**: **Zero cross-relay trunking is required.** Relays never communicate with each other, hold zero shared session state, and remain completely independent, zero-private-key forwarders.
- **Step-by-Step Terraform + DNS Rollout Checklist**:
  1. **Instances (`infrastructure/terraform/instances.tf`)**: Add `vultr_instance.relay_ewr` (`region = "ewr"`) and `vultr_instance.relay_fra` (`region = "fra"`), mirroring `vultr_instance.relay_sjc` (`plan = "vc2-1c-1gb"`, Debian 13 `os_id = 2625`, `cloud-config/relay.yaml`, attached to `vultr_firewall_group.relay`).
  2. **Reserved IPs & Outputs (`infrastructure/terraform/ips.tf`)**: Allocate dedicated `vultr_reserved_ip` IPv4 and IPv6 resources (`relay_ewr_v4`, `relay_ewr_v6`, `relay_fra_v4`, `relay_fra_v6`) and export their addresses as Terraform outputs.
  3. **Firewall Verification (`infrastructure/terraform/firewall.tf`)**: Confirm all regional relays share `vultr_firewall_group.relay` exposing only `51820/udp` (blind relay), `3478/udp` (STUN), and `22/tcp` (**strictly `var.admin_cidr` IPv4 only**).
  4. **Apply Infrastructure**:
     ```bash
     cd infrastructure/terraform
     terraform fmt -check
     terraform validate
     terraform plan
     terraform apply
     ```
  5. **Provision Public DNS**: Publish dual-stack `A` and `AAAA` records (low TTL `300s` for agile drain/failover) for:
     - `us-west.relay.retrocomp.network` → `relay_sjc_ipv4` / `relay_sjc_ipv6`
     - `us-east.relay.retrocomp.network` → `relay_ewr_ipv4` / `relay_ewr_ipv6`
     - `eu-central.relay.retrocomp.network` → `relay_fra_ipv4` / `relay_fra_ipv6`
     Keep `relay-sjc.retrocomp.network` pointing to `relay-sjc` for backward compatibility.
  6. **Deploy & Verify Each Regional Relay**:
     - Install `/usr/local/bin/rcn-relay` (`0755`) and copy **only** the public key bundle `/etc/rcn/coord-v1.pub.json` (`0644`; **never** copy `/etc/rcn/coord-v1.key`).
     - Start `rcn-relay.service` (`systemctl enable --now rcn-relay.service`) and confirm `systemctl is-active rcn-relay.service`.
     - Verify `KeyTableFilter` sync: confirm logs/health report `Epoch() == <coord head epoch>`, `LeaseExpired() == false`, and `ActiveCount() == <N_enrolled>`.
     - Verify RFC 5389 STUN Binding Response on `<region>.relay.retrocomp.network:3478` (both IPv4 and IPv6).
     - Begin assigning new and nearby existing subscribers to `--relay-region us-east` or `--relay-region eu-central`.

#### Stage 2 ($N = 150\text{--}500$, or single-region egress $> 50\text{ Mbps}$): Sub-Region Sharding, Rate Guardrails & SKU Upgrades
- **Sub-Region Sharding**: Split hot regions into numbered shards (`us-west-1`, `us-west-2`, `us-east-1`, `us-east-2`, `eu-central-1`, `eu-central-2`) with matching `<sub-region>.relay.retrocomp.network` DNS records and balanced `PeerRecord.relay_region` assignment. Because `PeerRecord.relay_region` is an opaque region string, sub-region sharding requires zero protocol changes.
- **Per-Sender PPS / BPS Rate Guardrails**: Enforce per-sender WireGuard-public-key token buckets on `MsgTypeForward` so a single symmetric-NAT peer running a heavy retro ISO/FTP transfer (`250 KB/s+`) cannot saturate a relay's NIC, UDP socket buffer, or monthly quota and starve interactive Telnet/BBS/IRC peers sharing the same shard.
- **Relay VM & Bandwidth SKU Upgrades**: Upgrade hot regional relays from `vc2-1c-1gb` (1 vCPU, 1 TB/mo) to higher-egress Vultr instances (e.g., `vc2-2c-4gb` / `vhf` plans with 3–5+ TB/mo included transfer or unmetered regional peers), increase `--max-peers` headroom, and tune kernel UDP buffers (`net.core.rmem_max` / `net.core.wmem_max` from `16 MiB` to `32 MiB`) in `cloud-config/relay.yaml`.

#### Stage 3 ($N > 500$): IPv6-First Direct Underlay Priority
- **Root-Cause Elimination of CGNAT**: The largest multiplier on relay cost is residential IPv4 CGNAT / symmetric NAT ($f_{\text{sym}} \approx 20\%$). Many residential ISPs that deploy IPv4 CGNAT simultaneously hand out globally routable, NAT-free IPv6 `/56` or `/64` prefixes.
- **Implementation & Rollout**:
  - Enable dual-stack IPv6 + IPv4 probing in `endpoint/traversal.STUNRefresher` so Endpoints discover and publish both global IPv6 and reflexive IPv4 `host:port` entries in `PeerRecord.underlay_endpoints`.
  - Configure `endpoint/wireguard` peer endpoint selection to attempt direct IPv6 underlay handshakes first before falling back to IPv4 hole punching or `RCNR` blind relay.
- **Quantitative Impact**: Cuts effective symmetric-NAT fallback share $f_{\text{sym}}$ from `~20%` toward **`< 5%`**, shrinking conservative relay fallback ($1 - (1 - f_{\text{sym}})^2$) from `36%` to `< 9.75%` (and sym-to-sym $f_{\text{sym}}^2$ from `4%` to `0.25%`)—reducing aggregate relay egress and cloud transfer cost by **4×–10×** with zero loss of end-to-end encryption.

### 7.3 Emergency Relay Drain & Failover Procedure

Use this procedure when a regional relay suffers packet loss, impending quota exhaustion, host maintenance, or suspected host compromise:

1. **Select & Verify Healthy Target Relay**: Identify a sibling relay (`<target-region>.relay.retrocomp.network`) with `< 60%` monthly transfer forecast, `< 50%` `--max-peers` utilization, `systemctl is-active rcn-relay.service`, and `KeyTableFilter.LeaseExpired() == false`.
2. **Redirect Traffic (DNS + Home-Region Update)**:
   - *Immediate regional failover (fastest)*: Update `<draining-region>.relay.retrocomp.network` `A`/`AAAA` DNS records (`TTL <= 300s`) to the target relay's reserved IPv4/IPv6 addresses so returning `MsgTypeRegister`/`MsgTypeKeepalive` and `MsgTypeForward` lookups converge onto the healthy host automatically.
   - *Planned capacity rebalance*: Reassign affected peers' `PeerRecord.relay_region` to `<target-region>` (propagated through `coord` / `LocatorLWWMap`).
3. **Monitor Drain to Zero**: Keep `rcn-relay.service` running on the draining host during planned maintenance (stop immediately instead if host compromise is suspected) and watch `ActivePeers` decay to `0` as Endpoints re-register every `30s` on the target relay and stale mappings expire after `--peer-ttl`.
4. **Stop & Capture Final Telemetry**:
   ```bash
   systemctl stop rcn-relay.service
   journalctl -u rcn-relay -n 100 --no-pager
   ```
   Record final shutdown `relay.Stats` counters (`ForwardedPackets`, `ForwardedBytes`, `DroppedUnauthorized`, `DroppedMalformed`, `DroppedPeerLimit`) in the incident log before rebuilding or destroying the VM.
5. **Zero Data-Plane Key Exposure Guarantee**: Because `relay` VMs store **only** `/etc/rcn/coord-v1.pub.json` (public verification keys) and hold zero subscriber WireGuard private keys, zero ML-KEM-1024 seeds, and zero `coord` signing keys, an emergency relay drain or even a total host compromise **does not require rotating any subscriber keys or the `coord` authority key**.

---

## 8. Coordinator Rollouts, Upgrades & Multi-Axis Versioning Plan

Coordinator (`coord`) upgrades touch the single source of truth for signed `KeyTable` epochs, `10.128.0.0/10` IP allocations, and revocation state. Because `coord` never transits subscriber data-plane traffic and Endpoints cache verified `KeyTable`s for `LEASE_TTL = 24h`, properly executed upgrades are **invisible to active retrocomputing sessions**—provided every invariant below is respected.

### 8.1 Pre-Release Verification Gate

No `coord` (or `rcn-noc` / `relay` / `endpoint`) release tag may be cut or deployed to production until **all four** verification gates pass cleanly on the exact release commit:

| Gate | Command | Mandatory Pass Criterion |
| :--- | :--- | :--- |
| **1. Machine-Checked Formal Proofs** | `cd formal && make verify` | **79/79** Rocq 9.3.0 theorems verified with **zero axioms** (`Closed under the global context`). |
| **2. Race-Detected Test Suites** | `bazel test --@rules_go//go/config:race //...` | **28/28** Bazel Go test suites pass with zero data races or goroutine leaks. |
| **3. AFL++ Persistent Fuzz Smoke** | Run all harnesses in `fuzz/afl/` (`fuzz-validate`, `fuzz-verify`, `fuzz-keyfile`) | **3/3** AFL++ harnesses pass smoke corpus runs with zero crashes (`SIGABRT`) or hangs. |
| **4. Scale, Herd & Failure Simulation** | `bazel test --@rules_go//go/config:race --nocache_test_results //testing/mockmesh:mockmesh_test` | All `testing/mockmesh` failure-injection, Raft failover, anti-thundering-herd, and 1,000-node scale tests pass (`TestScale1000PeersCompactDeltaSyncAndOnDemandMLKEM`, `TestThunderingHerdReconnectStorm`, `TestDebouncedWGSyncConfUnder200PeerPSKStorm`, `TestPQDaemonStaggeredRotationAntiHerd`). |

### 8.2 Single-Node `coord` Upgrade & Rollback Runbook ($N < 50$)

#### Forward Upgrade Procedure
1. **Pre-Flight Online SQLite Backup**: Capture and verify a consistent WAL backup before touching any binary (never use `cp` on a live WAL database):
   ```bash
   TS=$(date -u +%Y%m%dT%H%M%SZ)
   sqlite3 /var/lib/rcn/coord.db ".backup '/var/backups/rcn/coord-pre-upgrade-${TS}.db'"
   sqlite3 "/var/backups/rcn/coord-pre-upgrade-${TS}.db" "PRAGMA integrity_check;"
   # Record current head epoch for rollback reference:
   sqlite3 "/var/backups/rcn/coord-pre-upgrade-${TS}.db" "SELECT value FROM meta WHERE key='epoch';"
   ```
2. **Stage & Atomically Swap Binaries**:
   ```bash
   install -m 0755 -o root -g root ./coord /usr/local/bin/coord.new
   install -m 0755 -o root -g root ./rcn-noc /usr/local/bin/rcn-noc.new
   mv -f /usr/local/bin/coord.new /usr/local/bin/coord
   mv -f /usr/local/bin/rcn-noc.new /usr/local/bin/rcn-noc
   systemctl restart rcn-coord.service
   ```
3. **Why Endpoints Ride Out the Restart Seamlessly**:
   - The systemd restart takes **~2–5 seconds**. Active direct P2P WireGuard tunnels are unaffected because `coord` is absent from the data plane and Endpoints continue operating seamlessly within their `24h` `LEASE_TTL` (`formal/CoordFailure.v`: `coord_outage_p2p_survives_within_lease`).
   - Upon `coord` returning, Endpoints reconnect smoothly via `FullJitterBackoff` (preventing a thundering herd) and catch up via **`~3.5 KiB`** (`3,604 B`) signed compact `KeyTableDelta` streams instead of pulling full snapshots.
4. **Post-Upgrade Smoke Checks**:
   - Confirm `systemctl is-active rcn-coord.service` and inspect `journalctl -u rcn-coord -n 50 --no-pager` for clean startup and zero TLS/SQLite errors.
   - Verify RFC 5389 STUN Binding Response on `coord.retrocomp.network:3478`.
   - Verify Prometheus `/metrics` across canary Endpoints: `rcn_coord_connected == 1`, `rcn_lease_expired == 0`, and `rcn_sync_epoch` matching `coord` head epoch.

#### Rollback Procedure & Critical Stale-Backup Warning

> **CRITICAL ROLLBACK WARNING — Stale-Backup Epoch Lockout (`formal/CoordFailure.v`):**
> Endpoints persist their highest verified epoch (`syncer.last_seen_epoch`) in `/data/user/endpoint.db` and reject any `SignedKeyTable` with `epoch <= last_seen_epoch` as a replay attack. As formally proved in `formal/CoordFailure.v` (**`stale_backup_blocks_sync`**), restoring a pre-upgrade SQLite backup whose `epoch` is behind the live fleet's `last_seen_epoch` will silently lock out every Endpoint from syncing until its `24h` `LEASE_TTL` expires—triggering a **mesh-wide fail-closed outage**.

- **Binary-Only Rollback (No DB Restore Needed)**: Because SQLite migrations are forward-only and N-1 compatible (Section 8.4), rolling back only `/usr/local/bin/coord` against the **live** `/var/lib/rcn/coord.db` preserves the monotonic epoch and requires no epoch bump.
- **Database Backup Restore Rollback (`epoch_bump_unblocks_sync`)**: Whenever you must restore `/var/lib/rcn/coord.db` from a pre-upgrade (or older) SQLite backup, you **MUST** advance the restored database epoch strictly above the live fleet maximum (`formal/CoordFailure.v`: **`epoch_bump_unblocks_sync`**) **before** restarting `rcn-coord.service`:
  1. Determine `<fleet_max>` = the highest `rcn_sync_epoch` observed across Prometheus `/metrics` (or `coord` logs prior to failure).
  2. Stop `rcn-coord.service`, restore the verified backup to `/var/lib/rcn/coord.db` (removing any stale `-wal`/`-shm` sidecars from the failed DB), and run:
     ```bash
     rcn-noc bump-epoch \
       --db /var/lib/rcn/coord.db \
       --key-file /etc/rcn/coord-v1.key \
       --to <fleet_max + 1000>
     # Output: bumped epoch to <fleet_max + 1000>
     ```
  3. Start `rcn-coord.service` and confirm Endpoints immediately resume syncing and advancing `rcn_sync_epoch`.

### 8.3 Multi-Node `go.etcd.io/raft/v3` HA Cluster Rolling Upgrade Runbook (3 or 5 Nodes, Zero Downtime)

When operating `coord` in high-availability Raft mode (`--raft-id`, `--raft-listen`, `--raft-peers`, `--raft-wal-path /var/lib/rcn/raft.db`), perform rolling upgrades with **zero control-plane downtime**:

1. **Pre-Flight Quorum & Dual-Database Backup Check**:
   - Verify full cluster health: `3/3` (or `5/5`) replicas online, exactly one `RoleLeader`, and every follower caught up to `LeaderCommit` (`LastApplied == CommitIndex` in `raft.Status`). **Abort** if any replica is already down (restarting a second node in a 3-node cluster loses quorum).
   - Take verified online SQLite `.backup` snapshots of **both** the state-machine `SQLiteStore` (`/var/lib/rcn/coord.db`) and the Raft WAL database (`/var/lib/rcn/raft.db`) on every replica:
     ```bash
     TS=$(date -u +%Y%m%dT%H%M%SZ)
     sqlite3 /var/lib/rcn/coord.db ".backup '/var/backups/rcn/coord-${TS}.db'"
     sqlite3 /var/lib/rcn/raft.db  ".backup '/var/backups/rcn/raft-${TS}.db'"
     sqlite3 "/var/backups/rcn/coord-${TS}.db" "PRAGMA integrity_check;"
     sqlite3 "/var/backups/rcn/raft-${TS}.db"  "PRAGMA integrity_check;"
     ```
2. **Step 1 — Upgrade Followers One at a Time**:
   - Pick a non-leader replica (`RoleFollower`), atomically swap `/usr/local/bin/coord` and `/usr/local/bin/rcn-noc`, and run `systemctl restart rcn-coord.service`.
   - Wait until the restarted follower rejoins the Raft cluster, catches up to `LeaderCommit` (`LastApplied == CommitIndex`), and passes local gRPC/STUN health checks before moving to the next follower.
   - Repeat sequentially until **all** followers run the new release.
3. **Step 2 — Controlled Leader Step-Down / Failover**:
   - With all followers upgraded and caught up to `LeaderCommit`, trigger controlled leader step-down / failover (cleanly stop `rcn-coord.service` on the old leader).
   - `go.etcd.io/raft/v3` elects an upgraded follower as the new `RoleLeader` in **`< 500 ms`**. Connected Endpoints and relays reconnect using full-jitter backoff and catch up seamlessly via `~3.5 KiB` signed compact deltas.
   - Verify the newly elected leader commits a no-op / health mutation and serves `WatchKeyTableUpdates` cleanly.
4. **Step 3 — Upgrade Former Leader Last**:
   - Atomically swap `/usr/local/bin/coord` and `/usr/local/bin/rcn-noc` on the former leader and start `rcn-coord.service`.
   - Verify full `3/3` (or `5/5`) quorum, identical `Term` and `CommitIndex`/`LastApplied` across all replicas, and healthy post-upgrade smoke checks (gRPC, STUN, lease refresh logs, and Endpoint `/metrics`).

> **Mandatory Two-Phase Raft Command Rule (`coord/raft/raftstore.go`):**
> Whenever a code change introduces a new `raftCommand` type (`raftCommandKind`, e.g., adding a new replicated mutation alongside `enroll_node`, `revoke_node`, or `bump_epoch`), it **MUST** be shipped across two separate releases:
> - **Release N**: Add `execCommand` apply support for the new `raftCommandKind` on all replicas, **without proposing** it yet. Roll Release N out to 100% of cluster nodes.
> - **Release N+1**: Enable proposing the new `raftCommandKind` on the leader.
>
> Violating this rule allows an upgraded N leader to replicate a command that N-1 followers cannot decode or apply mid-rollout, risking divergent state machines or stalled quorum application.

### 8.4 4-Axis Versioning Policy (WireGuard-Style Immutable Suites)

RCN rejects ad-hoc runtime negotiation in favor of strict, WireGuard-style versioned contracts across four independent axes:

#### Axis 1 — Cryptographic Suite Versioning (`CryptoSuiteVersion`: `V1` → `V2`) — 4-Phase Anti-Downgrade Cutover
`SignedKeyTable.suite_version` is cryptographically bound to `KeyTable.suite_version` and checked against each verifier's `min_suite_version` floor (`pkg/keytable/crypto.go`). Upgrading from `CRYPTO_SUITE_VERSION_V1` (ECDSA-P384 + ML-DSA-65) to a future `CRYPTO_SUITE_VERSION_V2` (e.g., adding `SLH-DSA-SHA2-128s`) executes in four strict phases:
1. **Phase 1 (Dual-Verify OTA, `min_suite_version = V1`)**: Ship an `endpoint` (`rcn-os`) and `relay` update supporting **both** `V1` and `V2` verification while keeping `min_suite_version = V1`. Monitor `/metrics` until **100% of active enrolled Endpoints** (and all regional relays) have upgraded.
2. **Phase 2 (NOC Canary Validation)**: Validate `V2` signing, verification latency (on Raspberry Pi 3 / Zero 2 W hardware), wire size, and fail-closed tamper rejection on NOC canary Pi Endpoints.
3. **Phase 3 (Coordinator Flip to `V2`)**: Flip `coord`'s active signing suite to `CRYPTO_SUITE_VERSION_V2`, confirm all active Endpoints and relays advance `rcn_sync_epoch` under `V2`, and verify zero `rcn_lease_expired == 1` alerts.
4. **Phase 4 (Anti-Downgrade Lock-In, `min_suite_version = V2`)**: Ship the next `endpoint` + `relay` OTA raising `min_suite_version = CRYPTO_SUITE_VERSION_V2`, permanently closing downgrade attacks back to `V1`.

#### Axis 2 — Signing Key Rotation (`key_id` Overlap + Safe-Deposit-Box `coord-recovery-v1`)
- **Planned Cadence (Annual or Incident-Driven)**: Because `keytable.Verifier` accepts multiple pinned `PublicKeyV1` entries keyed by `key_id`, routine rotation is zero-downtime: generate a fresh key (`rcn-noc gen-key --key-id coord-vYYYY`), ship trust bundles pinning **both** retiring and new `PublicKeyV1` entries, verify 100% active fleet uptake, switch `coord --key-file` to the new key, and drop the retiring `key_id` in the following release (full commands in Section 6.3B).
- **Offline Safe-Deposit-Box Recovery Key (`coord-recovery-v1`)**: Maintain a pre-generated offline recovery authority keypair (`coord-recovery-v1`) sealed inside the Foundation's bank **safe-deposit box** alongside subscriber paper records—never mounted on `coord-sjc` or any internet-connected host. If the live signing key (`/etc/rcn/coord-v1.key`) is ever compromised or irrevocably lost:
  1. Immediately halt compromised `coord` instances.
  2. Retrieve `coord-recovery-v1` from the safe-deposit box on an air-gapped NOC signing workstation.
  3. Sign an emergency trust-bundle / `rcn-os` release pinning the fresh replacement authority key (revoking the compromised `key_id`), publish the release SHA-256 fingerprints out-of-band via the subscriber mailing list and website, and apply `rcn-noc bump-epoch` if restoring `coord.db` from backup.

#### Axis 3 — Wire & Protobuf Versioning (`coord.proto`, `RCNP v1`, `RCNR v1`)
- **Protobuf (`librcn-api/coord.proto`, `services.proto`, `common.proto`)**:
  - **Strictly additive-only**: Never reuse retired field numbers, never change field wire types, and always declare removed field numbers and names with `reserved`.
  - New RPCs (such as `WatchKeyTableUpdates` delta streaming alongside legacy `WatchKeyTable`) must preserve N-1 fallback support until 100% of the active fleet has upgraded.
- **Fixed-Header UDP Protocols (`RCNP v1` in `endpoint/pqdaemon`, `RCNR v1` in `relay`)**:
  - Both datagram protocols validate a fixed 1-byte `ProtocolVersion` (`1`) fail-closed (`pqdaemon.ProtocolVersion`, `relay.ProtocolVersion`).
  - Any breaking wire bump (`ProtocolVersion` `1 → 2`) MUST ship receivers accepting both `v1` and `v2` across **at least one full fleet OTA cycle** (100% active fleet coverage) before senders switch default emission to `v2`, and only retire `v1` parsing in a subsequent cycle.

#### Axis 4 — SQLite Schema Versioning (`coord.db`, `raft.db`, `endpoint.db`)
- **Forward-Only, Idempotent Migrations**:
  - `coord.db` (`coord/store/sqlite.go`) and `raft.db` (`coord/raft/sqlite_wal.go`) use idempotent `CREATE TABLE IF NOT EXISTS` and guarded additive `ALTER TABLE ... ADD COLUMN` statements with sensible defaults; `endpoint.db` (`endpoint/db/migrations/`) uses strictly sequential, forward-only numbered SQL migrations (`0000_base.sql`, `0001_settings.sql`, ...).
  - **Rolling N / N-1 Raft Compatibility**: Never drop, rename, or tighten constraints on an existing column or table in the same release that stops reading it. An N-1 `coord` binary must remain able to read and apply committed Raft entries against a database opened by Release N so rolling upgrades and binary-only rollbacks never corrupt state.

### 8.5 Rollout & Cryptographic Cutover Flow

```mermaid
flowchart TD
  subgraph RaftUpgrade["3-Node Raft HA Rolling Upgrade (Zero Downtime)"]
    R0["Pre-Flight: 3/3 Quorum Healthy + SQLite .backup (coord.db & raft.db)"]
    R1["Step 1a: Upgrade Follower 2 & Wait for LastApplied == LeaderCommit"]
    R2["Step 1b: Upgrade Follower 3 & Wait for LastApplied == LeaderCommit"]
    R3["Step 2: Leader 1 Step-Down (Raft Elects Upgraded Leader in < 500 ms)"]
    R4["Step 3: Upgrade Former Leader 1 Last & Verify 3/3 Quorum + /metrics"]
    R0 --> R1 --> R2 --> R3 --> R4
  end

  subgraph SuiteRollout["4-Phase CryptoSuiteVersion Cutover (V1 to V2)"]
    S1["Phase 1: Ship Endpoint & Relay OTA (Verify V1+V2, min_suite_version = V1)"]
    S2["Phase 2: Verify 100% Active Fleet Uptake + NOC Pi Canary Test on V2"]
    S3["Phase 3: Flip coord Active Signing Suite from V1 to V2"]
    S4["Phase 4: Ship Next OTA Raising min_suite_version = V2 (Closes Downgrades)"]
    S1 --> S2 --> S3 --> S4
  end

  R4 -.->|"Two-Phase Raft Command Rule: Release N Applies, Release N+1 Proposes"| S1
```
