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
5. **Emergency Compromise of `/etc/rcn/coord-v1.key`**: Immediately take `coord` offline, generate a new authority keypair (`coord-emerg-YYYYMMDD`), distribute a newly signed emergency `rcn-os` image / trust bundle containing **only** the new key, and instruct subscribers to verify the out-of-band SHA-256 fingerprints published via the subscriber mailing list and website before updating.
