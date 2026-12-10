# Retrocomp Network (RCN) — NOC Operations Manual (v2)

**Status:** Production Runbook (v2 Distributed Public-Key Network — Kubernetes / Vultr VKE)  
**Organization:** Retrocomp Networks Foundation, Inc.  
**On-Call Quick Reference:** [2 AM On-Call NOC Playbooks (`NOC_PLAYBOOKS.md`)](NOC_PLAYBOOKS.md)  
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
     - **44-character base64 WireGuard public key** (from the subscriber's `http://rcn.local/` printout)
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

> **2 AM On-Call Checklists:** For copy-paste, step-by-step Trigger → Pre-Flight → Exact Commands → Verification → Rollback procedures, see **[NOC_PLAYBOOKS.md](NOC_PLAYBOOKS.md)** (Playbooks 1–12).

The `rcn-noc` binary (`coord/cmd/rcn-noc`) is baked into the `coord` container image and operates directly on the persistent SQLite WAL coordination database (`/var/lib/rcn/coord.db`, mounted from `PersistentVolumeClaim/rcn-data-coord-<ordinal>`) and the `CRYPTO_SUITE_VERSION_V1` hybrid signing key (`/etc/rcn/keys/coord-v1.key`, mounted read-only from `Secret/rcn-coord-signing-key`) inside the `rcn` Kubernetes namespace.

> **Important Operational Note (Kubernetes `StatefulSet/coord`):** Read-only commands (`list-peers`, `list-revoked`) may run via `kubectl exec` against any ready `coord-0..2` pod. For state-mutating CLI commands (`enroll`, `revoke`, `set-mlkem-commit`, `set-username`, `allocate`, `release`), target the active Raft leader pod (`<leader>`, e.g., `coord-0`) and ensure `WatchKeyTable` fans out the newly signed epoch. For offline database recovery (`bump-epoch` after restoring a stale SQLite snapshot), quiesce `StatefulSet/coord` (`kubectl scale statefulset/coord -n rcn --replicas=0`) and follow [NOC_PLAYBOOKS.md — Playbook 6](NOC_PLAYBOOKS.md#playbook-6-coordinator-rollback--stale-backup-bump-epoch-recovery).

### 3.1 Generate Coordination Authority Signing Key (`gen-key`)

Generates a fresh `CRYPTO_SUITE_VERSION_V1` hybrid keypair (**ECDSA-P384 + ML-DSA-65**) on a trusted NOC workstation, writing the private key (`0600`) for loading into `Secret/rcn-coord-signing-key` and the pinned public key bundle (`0644`) for `ConfigMap/rcn-coord-pub`, `relay`, and `rcn-os`:

```bash
rcn-noc gen-key \
  --key-file ./coord-v1.key \
  --pub-out ./coord-v1.pub.json \
  --key-id coord-v1
# Pass --force only when intentionally overwriting an existing key file.
```

### 3.2 Enroll a Human-Vetted Subscriber (`enroll`)

Enrolls a new Endpoint with its 44-character WireGuard public key, optional Option A 44-character ML-KEM-1024 SHA-256 commitment, management IP (`10.253.0.0/16`), preferred fallback relay region, and optional DNS username label (see [Playbook 1](NOC_PLAYBOOKS.md#playbook-1-in-person-subscriber-onboarding--enrollment)):

```bash
kubectl exec -n rcn coord-0 -- rcn-noc enroll \
  --db /var/lib/rcn/coord.db \
  --key-file /etc/rcn/keys/coord-v1.key \
  --lease-ttl 24h \
  --node-id 42 \
  --wg-pubkey-b64 "AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA=" \
  --mlkem-sha256-b64 "BBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBB=" \
  --mgmt-ip 10.253.0.42 \
  --relay-region us-west \
  --username alice
# Optional repeatable --underlay host:port flags if the Endpoint has a static public IP.
# Output: enrolled node 42 (mgmt=10.253.0.42, epoch=17)
```

### 3.3 Record Option A ML-KEM Commitment Retroactively (`set-mlkem-commit`)

If a legacy subscriber was enrolled before providing an ML-KEM-1024 fingerprint (and has not yet registered a full ML-KEM public key), record their in-person commitment:

```bash
kubectl exec -n rcn coord-0 -- rcn-noc set-mlkem-commit \
  --db /var/lib/rcn/coord.db \
  --key-file /etc/rcn/keys/coord-v1.key \
  --node-id 42 \
  --mlkem-sha256-b64 "BBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBB="
# Output: set mlkem commitment for node 42 (sha256=BBBB..., epoch=18)
```

### 3.4 Manually Allocate or Release a Client IP (`allocate` / `release`)

Subscribers normally request and release `10.128.0.0/10` client IPs themselves via `IPAllocation` gRPC. NOC operators can intervene manually when needed:

```bash
# Allocate the next lowest available IP in 10.128.0.0/10:
kubectl exec -n rcn coord-0 -- rcn-noc allocate \
  --db /var/lib/rcn/coord.db \
  --key-file /etc/rcn/keys/coord-v1.key \
  --node-id 42

# Or allocate a specific client IP in 10.128.0.0/10:
kubectl exec -n rcn coord-0 -- rcn-noc allocate \
  --db /var/lib/rcn/coord.db \
  --key-file /etc/rcn/keys/coord-v1.key \
  --node-id 42 \
  --ip 10.128.0.10

# Release a specific client IP from a node:
kubectl exec -n rcn coord-0 -- rcn-noc release \
  --db /var/lib/rcn/coord.db \
  --key-file /etc/rcn/keys/coord-v1.key \
  --node-id 42 \
  --ip 10.128.0.10
```

### 3.5 Revoke a Subscriber (`revoke`)

Permanently blacklists the node's WireGuard public key in `revoked_keys`, removes the peer from the active `KeyTable`, emits a signed `crdt.RevocationCertificate` (`RevocationGSet`), cascades deletion of all child `10.128.0.0/10` client IP allocations, strips its DNS delegation, and increments the signed epoch (see [Playbook 2](NOC_PLAYBOOKS.md#playbook-2-zero-strike-abuse-emergency-revocation)):

```bash
kubectl exec -n rcn coord-0 -- rcn-noc revoke \
  --db /var/lib/rcn/coord.db \
  --key-file /etc/rcn/keys/coord-v1.key \
  --node-id 42
# Output: revoked node 42 (epoch=19)
```

### 3.6 Inspect Active Peers & Revocation Log (`list-peers` / `list-revoked`)

```bash
kubectl exec -n rcn coord-0 -- rcn-noc list-peers \
  --db /var/lib/rcn/coord.db \
  --key-file /etc/rcn/keys/coord-v1.key
# Output: node=42 mgmt=10.253.0.42 wg_pubkey=... client_ips=[10.128.0.10] underlays=[...] region="us-west" username="alice"

kubectl exec -n rcn coord-0 -- rcn-noc list-revoked \
  --db /var/lib/rcn/coord.db \
  --key-file /etc/rcn/keys/coord-v1.key
# Output: wg_pubkey=... epoch=19 revoked_at=2026-05-01T18:42:10Z
```

### 3.7 Online SQLite Backup & Integrity Verification (`backup` / `verify-db`)

`rcn-noc backup` and `rcn-noc verify-db` operate natively on live SQLite WAL databases inside pods running with `readOnlyRootFilesystem: true`, requiring zero `sqlite3` CLI and no `/tmp` mount. `backup` stages a consistent `VACUUM INTO` copy inside a `0700` directory next to `--db-path` (with `PRAGMA temp_store = MEMORY;`), verifies `PRAGMA integrity_check;`, streams to stdout when `--out -` is specified (or atomically renames to `--out <path>`), and cleans up the staging directory automatically:

```bash
# Verify live SQLite integrity (prints "integrity=ok epoch=<N>" for coord.db and "integrity=ok" for raft.db):
kubectl exec -n rcn coord-0 -- rcn-noc verify-db --db-path /var/lib/rcn/coord.db
kubectl exec -n rcn coord-0 -- rcn-noc verify-db --db-path /var/lib/rcn/raft.db

# Stream verified online backups directly to the operator workstation:
kubectl exec -n rcn coord-0 -- rcn-noc backup --db-path /var/lib/rcn/coord.db --out - > coord-backup.db
kubectl exec -n rcn coord-0 -- rcn-noc backup --db-path /var/lib/rcn/raft.db  --out - > raft-backup.db
```

### 3.8 TLS / mTLS CA & Certificate Provisioning (`gen-ca` / `issue-cert`)

On production Kubernetes (VKE), coordinator gRPC (`:9443`) and inter-node Raft (`:9444`) server/peer certificates are provisioned and auto-rotated automatically in-cluster by `infrastructure/k8s/cert-manager.yaml` (`Issuer/rcn-raft-selfsigned` → `Certificate/rcn-raft-ca` / `Secret/rcn-raft-ca-keypair` → `Issuer/rcn-raft-ca`) and `csi.cert-manager.io` ephemeral per-pod tmpfs mounts at `/etc/rcn/tls/{tls.crt,tls.key,ca.crt}` (`URI:spiffe://retrocomp.network/coord/${POD_NAME}` → Raft `NodeID = ordinal + 1`, 7-day `168h` lifetime hot-reloaded in-process by `coord/auth` with zero pod TLS private keys stored in Kubernetes `Secret`s).

`rcn-noc gen-ca` and `rcn-noc issue-cert --role node` remain the offline NOC workflow for bootstrapping the **isolated subscriber endpoint mTLS client CA** (`ConfigMap/rcn-coord-client-ca`, mounted read-only at `/etc/rcn/client-ca/ca.crt` on `coord`) and minting per-subscriber Endpoint client certificates (`--auth-mode mtls`, `URI:spiffe://retrocomp.network/node/<node_id>`). Keeping the offline endpoint client CA strictly separate from the in-cluster `cert-manager` Raft/server CA ensures a compromised endpoint certificate can never authenticate to Raft `:9444`. `rcn-noc issue-cert --role coord` remains available for **standalone / non-Kubernetes deployments** without `cert-manager`:

```bash
# 1. Generate the isolated offline endpoint mTLS client CA (run once on an offline NOC workstation;
#    load public client-ca.crt into ConfigMap/rcn-coord-client-ca at /etc/rcn/client-ca/ca.crt):
rcn-noc gen-ca \
  --common-name "Retrocomp Network Endpoint Client CA" \
  --valid-days 3650 \
  --cert-out ./client-ca.crt \
  --key-out ./client-ca.key

# 2. Issue a subscriber Endpoint mTLS client certificate (embeds URI:spiffe://retrocomp.network/node/<node_id>):
rcn-noc issue-cert \
  --ca-cert ./client-ca.crt \
  --ca-key ./client-ca.key \
  --role node \
  --id 42 \
  --valid-days 365 \
  --cert-out ./node-42.crt \
  --key-out ./node-42.key

# 3. Standalone / non-Kubernetes deployments only (when cert-manager CSI is not used):
#    generate a separate offline Raft/server CA and per-coordinator certificates
#    (id = ordinal + 1; embeds URI:spiffe://retrocomp.network/coord/<id>):
rcn-noc gen-ca \
  --common-name "Retrocomp Network Coord Raft CA" \
  --valid-days 3650 \
  --cert-out ./raft-ca.crt \
  --key-out ./raft-ca.key

rcn-noc issue-cert \
  --ca-cert ./raft-ca.crt \
  --ca-key ./raft-ca.key \
  --role coord \
  --id 1 \
  --dns-names coord.retrocomp.network,coord-0.coord-headless.rcn.svc.cluster.local,coord-public.rcn.svc.cluster.local \
  --ip-addrs 10.254.254.254 \
  --valid-days 365 \
  --cert-out ./coord-0.crt \
  --key-out ./coord-0.key
```

---

## 4. Infrastructure Deployment & Maintenance (Kubernetes / Vultr VKE)

The legacy 6-VM BIRD `core-*`/`ingress-*` topology and single-host Debian/systemd units are retired. Production infrastructure runs on **Vultr Kubernetes Engine (VKE)** provisioned declaratively via Terraform (`infrastructure/terraform/`) and Kubernetes manifests (`infrastructure/k8s/`) in namespace **`rcn`**:

| Workload | Kubernetes Resource | Storage / Secrets | Exposed Ports & Services |
| :--- | :--- | :--- | :--- |
| **Coordination Cluster (`coord`)** | `StatefulSet/coord` (`replicas: 3` → `coord-0`, `coord-1`, `coord-2`, `podManagementPolicy: Parallel`, `updateStrategy.type: RollingUpdate`), `PodDisruptionBudget/coord-pdb` (`minAvailable: 2`), `podAntiAffinity` across VKE worker nodes; `cert-manager.yaml` (`Issuer/rcn-raft-selfsigned`, `Certificate/rcn-raft-ca` → `Secret/rcn-raft-ca-keypair`, `Issuer/rcn-raft-ca`) | Per-pod `PersistentVolumeClaim` (`rcn-data-coord-0..2`) at `/var/lib/rcn` (`coord.db`, `raft.db`); sole `Secret` mounted on `coord`: `Secret/rcn-coord-signing-key` (`/etc/rcn/keys/coord-v1.key`); ephemeral per-pod `csi.cert-manager.io` tmpfs volume at `/etc/rcn/tls/{tls.crt,tls.key,ca.crt}` (`spiffe://retrocomp.network/coord/${POD_NAME}`, 7-day `168h` auto-rotated & hot-reloaded in-process by `coord/auth`, zero pod TLS keys in etcd); `ConfigMap/rcn-coord-client-ca` (`/etc/rcn/client-ca/ca.crt`, public offline endpoint mTLS client CA) | `Service/coord-headless` (`clusterIP: None`, `9444/tcp` Raft mTLS); `Service/coord-public` (`LoadBalancer`, `externalTrafficPolicy: Local`): `9443/tcp` (gRPC mTLS), `3478/udp` (STUN); `Service/coord-internal` (`ClusterIP`): `53/udp` → `5353/udp` (in-cluster internal DNS only), `9090/tcp` (in-cluster Prometheus `/metrics`, restricted to `monitoring` / `rcn` via `NetworkPolicy`). `coord` does **not** expose `51820/udp`. |
| **Blind Relay (`relay-us-west`)** | `Deployment/relay-us-west` (stateless; scaled regionally via `Deployment/relay-us-east`, `Deployment/relay-eu`) | `ConfigMap/rcn-coord-pub` (`/etc/rcn/coord-v1.pub.json`) and `ConfigMap/rcn-coord-tls-ca` (`/etc/rcn-tls/ca.crt`, public `rcn-raft-ca` CA copied from `Secret/rcn-raft-ca-keypair`; **public material only**, zero `Secret`s, zero CSI volumes, zero PVCs, zero private keys) | `Service/relay-us-west` (`LoadBalancer`, `externalTrafficPolicy: Local`): `51820/udp` (blind `RCNR` relay), `3478/udp` (embedded STUN); `Service/relay-metrics` (`ClusterIP`): `9090/tcp` (in-cluster Prometheus `/metrics`, restricted to `monitoring` / `rcn` via `NetworkPolicy`) |

### 4.1 Provisioning VKE & Workloads (Terraform + `kubectl`)

Cluster control plane, worker node pools, and Vultr firewalls are provisioned in `infrastructure/terraform/`, while Kubernetes workloads live in `infrastructure/k8s/`:

```bash
cd infrastructure/terraform
export TF_VAR_VULTR_API_KEY="<vultr-api-key>"

terraform init
terraform fmt -check
terraform validate
terraform plan
terraform apply

# Fetch kubeconfig for the VKE cluster, install cert-manager + cert-manager-csi-driver,
# and bootstrap the namespace, in-cluster Raft/server CA, signing key Secret, and public ConfigMaps
# (mint coord-v1.key, coord-v1.pub.json, and offline client-ca.crt per Sections 3.1 & 3.8):
helm repo add jetstack https://charts.jetstack.io --force-update
helm upgrade --install cert-manager jetstack/cert-manager \
  --namespace cert-manager --create-namespace \
  --set crds.enabled=true
helm upgrade --install cert-manager-csi-driver jetstack/cert-manager-csi-driver \
  --namespace cert-manager --wait

kubectl apply -f ../k8s/namespace.yaml
kubectl apply -f ../k8s/cert-manager.yaml
kubectl -n rcn wait --for=condition=Ready certificate/rcn-raft-ca --timeout=120s

# Copy ONLY the public rcn-raft-ca CA certificate from Secret/rcn-raft-ca-keypair into
# ConfigMap/rcn-coord-tls-ca (for blind relays and subscriber endpoints):
kubectl -n rcn get secret rcn-raft-ca-keypair -o jsonpath='{.data.ca\.crt}' \
  | base64 -d > ./raft-ca.crt
kubectl create configmap rcn-coord-tls-ca -n rcn \
  --from-file=ca.crt=./raft-ca.crt

# Sole Secret mounted on coord (CRYPTO_SUITE_VERSION_V1 hybrid authority signing key):
kubectl create secret generic rcn-coord-signing-key -n rcn \
  --from-file=coord-v1.key=./coord-v1.key

# Public-only ConfigMaps for offline endpoint mTLS client CA and pinned relay signing pubkey:
kubectl create configmap rcn-coord-client-ca -n rcn \
  --from-file=ca.crt=./client-ca.crt
kubectl create configmap rcn-coord-pub -n rcn \
  --from-file=coord-v1.pub.json=./coord-v1.pub.json

kubectl apply -k ../k8s/
kubectl get statefulset,deploy,pods,pdb,svc,pvc -n rcn
```

Record the external `LoadBalancer` IPs from `kubectl get svc -n rcn` (`coord-public` and `relay-us-west`) and update public DNS `A`/`AAAA` records for `coord.retrocomp.network` and `us-west.relay.retrocomp.network` (keeping `relay-sjc.retrocomp.network` as an alias if needed).

### 4.2 Kubernetes Workload Flags (`StatefulSet/coord` & `Deployment/relay-us-west`)

Both container images run as an unprivileged non-root UID (`10001:10001`, `readOnlyRootFilesystem: true`, `allowPrivilegeEscalation: false`, dropped Linux capabilities) with explicit liveness/readiness probes and `PodDisruptionBudget/coord-pdb` (`minAvailable: 2`):

- **`StatefulSet/coord` (`coord-0`, `coord-1`, `coord-2`)**:
  - Container image (`infrastructure/containers/Containerfile.coord`) embeds `/usr/local/bin/coord`, `/usr/local/bin/rcn-noc`, and `/usr/local/bin/coord-entrypoint.sh`.
  - Setting `RAFT_ID_FROM_HOSTNAME="true"` maps pod ordinal deterministically to `--raft-id` (`coord-0` → `1`, `coord-1` → `2`, `coord-2` → `3`) over `Service/coord-headless`. Each replica mounts an ephemeral per-pod `csi.cert-manager.io` tmpfs volume at `/etc/rcn/tls/{tls.crt,tls.key,ca.crt}` carrying `URI:spiffe://retrocomp.network/coord/${POD_NAME}` (mapped by `coord/auth` to Raft `NodeID = ordinal + 1`), alongside `Secret/rcn-coord-signing-key` (`/etc/rcn/keys/coord-v1.key`, the sole `Secret` mounted on `coord`) and `ConfigMap/rcn-coord-client-ca` (`/etc/rcn/client-ca/ca.crt`).
  - Production flags (`infrastructure/k8s/coord-statefulset.yaml`):
    ```bash
    /usr/local/bin/coord \
      --listen :9443 \
      --stun-listen :3478 \
      --dns-listen :5353 \
      --metrics-listen :9090 \
      --db-path /var/lib/rcn/coord.db \
      --raft-wal-path /var/lib/rcn/raft.db \
      --key-file /etc/rcn/keys/coord-v1.key \
      --tls-cert /etc/rcn/tls/tls.crt \
      --tls-key /etc/rcn/tls/tls.key \
      --tls-client-ca /etc/rcn/client-ca/ca.crt \
      --raft-tls-ca /etc/rcn/tls/ca.crt \
      --auth-mode mtls \
      --compact-broadcast \
      --raft-listen :9444 \
      --raft-peers 1=https://coord-0.coord-headless.rcn.svc.cluster.local:9444,2=https://coord-1.coord-headless.rcn.svc.cluster.local:9444,3=https://coord-2.coord-headless.rcn.svc.cluster.local:9444
    ```
  - **VKE `10.253.0.0/16` WireGuard Overlay Gateway Prerequisite (`--enable-reaper`):** `--enable-reaper` is **intentionally omitted by default** in `infrastructure/k8s/coord-statefulset.yaml`. Because `coord/reaper` evaluates subscriber liveness by scraping `http://10.253.x.y/metrics` over the RCN WireGuard overlay (`10.253.0.0/16`) — and VKE pods do not have a WireGuard overlay interface (nor does `Service/coord-public` expose `51820/udp`) — enabling `--enable-reaper` before deploying a WireGuard overlay gateway that routes `10.253.0.0/16` between the VKE pod network and the RCN mesh causes **every metrics scrape to fail** and triggers mass 30-day neglect revocations. Do not add `--enable-reaper` until a WireGuard overlay gateway routing `10.253.0.0/16` from VKE pods is deployed and verified end-to-end (see also [infrastructure/k8s/README.md](../infrastructure/k8s/README.md)).
- **`Deployment/relay-us-west`**:
  - Container image (`infrastructure/containers/Containerfile.relay`) runs `/usr/local/bin/relay` and mounts **only** public ConfigMaps: `ConfigMap/rcn-coord-pub` at `/etc/rcn/coord-v1.pub.json` and `ConfigMap/rcn-coord-tls-ca` at `/etc/rcn-tls/ca.crt` (public `rcn-raft-ca` CA copied from `Secret/rcn-raft-ca-keypair`; **zero** `Secret`s, **zero** CSI volumes — **never** mount `Secret/rcn-coord-signing-key` on a relay pod!).
  - Production flags (`infrastructure/k8s/relay-deployment.yaml`, with public-key-only allowlist sync enabled):
    ```bash
    /usr/local/bin/relay \
      --listen :51820 \
      --stun-listen :3478 \
      --metrics-listen :9090 \
      --coord-addr coord-public.rcn.svc.cluster.local:9443 \
      --coord-pub-file /etc/rcn/coord-v1.pub.json \
      --coord-tls-ca /etc/rcn-tls/ca.crt \
      --coord-tls-server-name coord.retrocomp.network
    ```

### 4.3 TLS / mTLS Certificate Rotation (`csi.cert-manager.io` Zero-Downtime Hot-Reload)

`coord` enforces **TLS 1.3** (`coord/auth`: `NewServerTLSConfig` / `NewClientTLSConfig`) for both client gRPC (`:9443`) and inter-node Raft peer transport (`:9444`), and transparently hot-reloads on-disk certificate/key pairs in-process (`GetCertificate` / `GetClientCertificate`) whenever `/etc/rcn/tls/tls.crt` or `/etc/rcn/tls/tls.key` changes on disk (falling back to the last known-good keypair across any transient rotation window):

1. **Coordinator Per-Pod Leaf Certificates (Fully Automatic, Zero Restarts):**
   - `infrastructure/k8s/cert-manager.yaml` provisions the in-cluster ECDSA P-384 Raft & server CA chain (`Issuer/rcn-raft-selfsigned` → `Certificate/rcn-raft-ca` stored in `Secret/rcn-raft-ca-keypair` → `Issuer/rcn-raft-ca`).
   - Each `coord` replica mounts an ephemeral node-memory (`tmpfs`) `csi.cert-manager.io` volume at `/etc/rcn/tls/{tls.crt,tls.key,ca.crt}` carrying `URI:spiffe://retrocomp.network/coord/${POD_NAME}` (mapped by `coord/auth` to Raft `NodeID = ordinal + 1`), `DNS:coord.retrocomp.network`, `DNS:${POD_NAME}.coord-headless.rcn.svc.cluster.local`, `DNS:coord-public.rcn.svc.cluster.local`, and `IP:10.254.254.254`.
   - `cert-manager-csi-driver` automatically rotates each pod's 7-day (`168h`) ECDSA P-384 leaf certificate in tmpfs before expiry, and `coord/auth` hot-reloads the rotated keypair in-process with **zero downtime and zero pod restarts**. No coordinator TLS private keys are ever persisted to Kubernetes `Secret`s in etcd.
   - Verify issuer/CA health and live rotation status anytime:
     ```bash
     kubectl -n rcn get issuer,certificate,certificaterequest
     kubectl -n rcn describe certificate rcn-raft-ca
     ```
2. **Offline Endpoint mTLS Client CA Rotation (`ConfigMap/rcn-coord-client-ca`):**
   - Subscriber Endpoint client certificates (`URI:spiffe://retrocomp.network/node/<node_id>`, minted offline with `rcn-noc issue-cert --role node` per Section 3.8) are verified against `ConfigMap/rcn-coord-client-ca` (`/etc/rcn/client-ca/ca.crt`).
   - During a planned client CA rollover, concatenate both the retiring and new offline `client-ca.crt` PEM blocks into `ConfigMap/rcn-coord-client-ca` and perform a zero-downtime rolling restart of `StatefulSet/coord` (`kubectl rollout restart statefulset/coord -n rcn`, protected by `PodDisruptionBudget/coord-pdb` `minAvailable: 2`). Once all Endpoints carry leaf certs signed by the new CA, prune the retiring CA from `ConfigMap/rcn-coord-client-ca` and roll `StatefulSet/coord` again.
3. **In-Cluster Raft / Server CA Rotation (`Certificate/rcn-raft-ca` → `ConfigMap/rcn-coord-tls-ca`):**
   - `Certificate/rcn-raft-ca` has a 10-year lifetime (`duration: 87600h`, `renewBefore: 720h`, `rotationPolicy: Never`). If rotating the `rcn-raft-ca` root keypair, publish a concatenated bundle of both the retiring and new public `ca.crt` into `ConfigMap/rcn-coord-tls-ca` (for blind relays at `/etc/rcn-tls/ca.crt` and subscriber endpoints) and roll `Deployment/relay-*` before cutting `Issuer/rcn-raft-ca` over to the new keypair; remove the retiring CA once all relays and Endpoints trust the new root.
4. **Standalone / Non-Kubernetes Deployments (`rcn-noc issue-cert --role coord`):**
   - On non-Kubernetes hosts where `coord` uses offline certificates issued with `rcn-noc issue-cert --role coord` (Section 3.8), atomically replacing the `--tls-cert` and `--tls-key` files on disk is likewise picked up automatically by `coord/auth` on the next TLS handshake without restarting `coord`.

### 4.4 Online SQLite & Raft WAL Backups & Signing Key Backup

Because `coord.db` and `raft.db` run in SQLite `WAL` mode, **never** back them up with raw file copies while `coord` is running (doing so risks inconsistent `-wal`/`-shm` snapshots). Because `coord` pods run with `readOnlyRootFilesystem: true`, zero `sqlite3` CLI, and no `/tmp` volume, always use native `rcn-noc verify-db` and `rcn-noc backup --out -` via `kubectl exec` across `coord-0`, `coord-1`, and `coord-2`, encrypt off-cluster with `age`, and shred plaintext copies. See the complete copy-paste script in **[NOC_PLAYBOOKS.md — Playbook 11](NOC_PLAYBOOKS.md#playbook-11-online-sqlite--raft-wal-backup--integrity-check)**.

**Signing Key Backup (`Secret/rcn-coord-signing-key`):** Immediately after generating a new `CRYPTO_SUITE_VERSION_V1` key, store an offline encrypted copy (encrypted USB or paper backup) inside the Foundation's **safe-deposit box** alongside the cold recovery key (`coord-recovery-v1`). Never commit private key files to Git or unencrypted object storage.

---

## 5. Monitoring & Alerting Runbook

### 5.1 Endpoint Prometheus `/metrics` Contract

Every RCN Endpoint exposes OpenMetrics/Prometheus gauges and counters (`text/plain; version=0.0.4; charset=utf-8`) on its management IP (`http://10.253.x.x/metrics`), implemented in `endpoint/controllers/metrics.go`:

| Metric | Type | Meaning | Healthy Target |
| :--- | :--- | :--- | :--- |
| `rcn_up` | `gauge` | Endpoint daemon liveness (`1` = up) | `1` |
| `rcn_sync_epoch` | `gauge` | Highest verified `KeyTable` epoch applied | Within `<= 1` of `coord` head epoch |
| `rcn_peer_count` | `gauge` | Active remote WireGuard peers programmed | `N_enrolled - 1` |
| `rcn_pq_psk_peers` | `gauge` | Active remote peers with negotiated ML-KEM-1024 `PresharedKey` | Matches `rcn_pq_registered_peers` |
| `rcn_pq_registered_peers` | `gauge` | Active authorized remote peers in verified `KeyTable` with a non-empty `mlkem_pubkey_sha256` commitment | Matches peers enrolled with Option A ML-KEM commitments (`<= rcn_peer_count`) |
| `rcn_lease_expired` | `gauge` | Fail-closed lease state (`1` = expired, `0` = valid) | `0` |
| `rcn_coord_connected` | `gauge` | Live `WatchKeyTable` gRPC stream state (`1` = connected, `0` = disconnected) | `1` |
| `rcn_nat_mapping_count` | `gauge` | Configured 1:1 `nftables` NAT mappings | Matches subscriber's active retro hosts |
| `rcn_stun_discoveries` | `counter` | Completed STUN underlay discoveries | Monotonically increasing when NAT refreshes |
| `rcn_relay_connected` | `gauge` | Blind UDP relay fallback connection state (`1` = connected, `0` = disconnected) | `1` (for symmetric-NAT endpoints) |
| `rcn_relayed_packets_total` | `counter` | Opaque packets sent and received via blind relay | Non-zero only for symmetric-NAT traffic |
| `rcn_allocation_pings_ok{ip="<overlay_ip>"}` | `counter` | Successful local LAN ping probes per allocated `10.128.0.0/10` client overlay IP | `>= 50%` of `rcn_allocation_pings_total` for active retro hosts |
| `rcn_allocation_pings_total{ip="<overlay_ip>"}` | `counter` | Total local LAN ping probes attempted per allocated `10.128.0.0/10` client overlay IP | Monotonically increasing while client IP is allocated |
| `rcn_allocation_rx_packets{ip="<overlay_ip>"}` | `counter` | Inbound overlay packets observed per allocated `10.128.0.0/10` client overlay IP | `>= 1` per TTL window for active retro hosts |

### 5.2 Coordinator & Relay Metrics & Core Infrastructure Health Checks

Both `coord` and `relay` expose internal OpenMetrics/Prometheus `/metrics` HTTP endpoints via `--metrics-listen :9090`. Port `9090/tcp` is never exposed on public `LoadBalancer` services; access is restricted strictly to in-cluster scrapes from the `monitoring` and `rcn` namespaces via Kubernetes `NetworkPolicy`.

#### Coordinator Metrics (`Service/coord-internal:9090`)

| Metric | Type | Meaning | Healthy Target |
| :--- | :--- | :--- | :--- |
| `rcn_coord_up` | `gauge` | Coordinator process liveness (`1` = up) | `1` on all 3 replicas (`sum(rcn_coord_up) >= 2`) |
| `rcn_coord_epoch` | `gauge` | Current signed `KeyTable` head epoch | Monotonically increasing; matching across replicas |
| `rcn_coord_lease_expires_unix` | `gauge` | Unix timestamp (seconds) when the current `KeyTable` lease expires | Renewed every `12h` (`leaseTTL / 2`), remaining `>= 36000s` (`10h`) |
| `rcn_coord_peers_total` | `gauge` | Active enrolled peers in the current `KeyTable` | Matches `rcn-noc list-peers` count |
| `rcn_coord_raft_enabled` | `gauge` | Whether `go.etcd.io/raft/v3` consensus is enabled (`1` = enabled, `0` = standalone) | `1` in 3-node HA production |
| `rcn_coord_raft_is_leader` | `gauge` | Whether this replica currently holds Raft leadership (`1` = leader, `0` = follower) | `sum(rcn_coord_raft_is_leader) == 1` across cluster |
| `rcn_coord_raft_term` | `gauge` | Current Raft election term | Stable (infrequent leadership changes) |
| `rcn_coord_raft_last_applied` | `gauge` | Highest Raft log index applied to local `coord.db` | Matching across all 3 replicas |
| `rcn_coord_full_syncs_served_total` | `counter` | Total full `SignedKeyTable` snapshots served to subscribers and relays | Expected on initial bootstrap or stale reconnects |
| `rcn_coord_deltas_served_total` | `counter` | Total compact signed `KeyTableDelta` updates served | Primary steady-state sync path |
| `rcn_coord_full_sync_backpressure_drops_total` | `counter` | Full-sync requests dropped by concurrency/backpressure guardrails | `0` (investigate reconnect storm if increasing) |

#### Blind Relay Metrics (`Service/relay-metrics:9090`)

| Metric | Type | Meaning | Healthy Target |
| :--- | :--- | :--- | :--- |
| `rcn_relay_up` | `gauge` | Blind UDP relay process liveness (`1` = up) | `1` |
| `rcn_relay_active_peers` | `gauge` | Currently registered active peers on this relay | `< 75%` of `--max-peers` (Section 7.1) |
| `rcn_relay_keytable_epoch` | `gauge` | Highest verified `KeyTable` epoch applied by `KeyTableFilter` | Within `<= 1` of `rcn_coord_epoch` |
| `rcn_relay_lease_expired` | `gauge` | Fail-closed `KeyTableFilter` lease state (`1` = expired, `0` = valid) | `0` |
| `rcn_relay_registered_packets_total` | `counter` | Total `RCNR` registration/keepalive packets accepted | Steady `~1 / 30s` per registered symmetric-NAT peer |
| `rcn_relay_forwarded_packets_total` | `counter` | Total opaque encrypted packets forwarded (`MsgTypeForward`) | Within single-vCPU ceiling (`< 120 kpps`) |
| `rcn_relay_forwarded_bytes_total` | `counter` | Total opaque encrypted payload bytes forwarded | Within Section 7.1 egress and monthly transfer budgets |
| `rcn_relay_dropped_malformed_total` | `counter` | Packets dropped due to invalid `RCNR` header or framing | Low / background internet noise only |
| `rcn_relay_dropped_unauthorized_total` | `counter` | Packets dropped by `KeyTableFilter` allowlist check (revoked or unknown key) | Low; watch for spikes (Section 7.1) |
| `rcn_relay_dropped_unknown_dest_total` | `counter` | Forward packets dropped because destination peer has no active registration | Low / transient during peer reconnects |
| `rcn_relay_dropped_peer_limit_total` | `counter` | Registrations rejected because `--max-peers` capacity cap was reached | `0` (Red alert trigger in Section 7.1) |
| `rcn_relay_dropped_rate_limited_total` | `counter` | Packets dropped by per-sender PPS/BPS rate-limit guardrails | `0` in normal operation; investigate heavy talker or abuse if spiking |

#### Additional Core Infrastructure Health Checks

Monitor the `rcn` namespace continuously alongside Prometheus (see also [NOC_PLAYBOOKS.md — Playbook 12](NOC_PLAYBOOKS.md#playbook-12-endpoint-diagnostics--emergency-troubleshooting)):
- **Pod, Quorum & PDB Health**: `kubectl get statefulset,deploy,pods,pdb -n rcn` (confirm `3/3` `coord` replicas `Ready`, `PodDisruptionBudget/coord-pdb` `ALLOWED DISRUPTIONS: 1`, and `relay-us-west` `Ready`), plus `kubectl logs -n rcn -l app.kubernetes.io/name=coord --tail=50` checking for `"refreshed key table lease"` every 12 hours (`leaseTTL / 2`).
- **STUN Probe**: Send periodic RFC 5389 Binding Requests to `coord.retrocomp.network:3478` and `us-west.relay.retrocomp.network:3478` and assert valid XOR-MAPPED-ADDRESS responses.
- **Relay Counters**: Alert on unexpected spikes in `rcn_relay_dropped_unauthorized_total`, `rcn_relay_dropped_malformed_total`, `rcn_relay_dropped_peer_limit_total`, or `rcn_relay_dropped_rate_limited_total` (and verify `kubectl logs -n rcn -l app.kubernetes.io/name=relay` for shutdown telemetry).
- **PVC & SQLite Health**: Alert if any `rcn-data-coord-{0,1,2}` PVC (`/var/lib/rcn`) exceeds 80% disk usage or if `coord.db-wal` / `raft.db-wal` grows abnormally (indicating a stuck reader preventing checkpointing).

### 5.3 Prometheus Alerting Rules

The following PromQL alerting rules are codified in `infrastructure/k8s/monitoring.yaml` (`ConfigMap/rcn-prometheus-config`):

| Alert Name | PromQL Expression | `for` | Severity | Action |
| :--- | :--- | :--- | :--- | :--- |
| `RCNCoordDown` | `absent(rcn_coord_up == 1) or sum(rcn_coord_up) < 2` | `2m` | **Critical** | Immediate NOC page; Raft quorum requires at least 2 of 3 `coord` replicas. Peers remain live on cached tunnels up to remaining `24h` lease, so restore well before `12h`. |
| `RCNCoordNoLeader` | `sum(rcn_coord_raft_is_leader) != 1` | `2m` | **Critical** | Immediate NOC page; inspect `StatefulSet/coord` Raft quorum, `:9444` mTLS certificates, and `coord` logs—mutations and lease refreshes cannot commit without a single leader. |
| `RCNLeaseRefreshStalled` | `max(rcn_coord_lease_expires_unix) > 0 and (max(rcn_coord_lease_expires_unix) - time()) < 36000` | `15m` | **Critical** | Less than `10h` (`36000s`) remaining on the `24h` lease (refresh normally runs every `12h`); inspect leader lease refresher logs and PVC disk space before the entire mesh fails closed. |
| `RCNRelayLeaseExpired` | `rcn_relay_lease_expired == 1` | `1m` | **Critical** | Blind relay failed closed and is dropping all forwarded traffic; check connectivity to `--coord-addr`, `coord` lease refresher health, and VKE node NTP clock skew. |
| `RCNEndpointLeaseExpired` | `rcn_lease_expired == 1` | `5m` | **Warning** | Endpoint failed closed; check connectivity to `coord:9443` or Pi NTP clock skew. |
| `RCNPQPSKCoverageDrop` | `rcn_pq_registered_peers > 0 and rcn_pq_psk_peers < rcn_pq_registered_peers` | `15m` | **Warning** | Fewer negotiated ML-KEM-1024 PSKs than PQ-registered peers; check UDP `51821` reachability or `pqdaemon` logs. |
| `RCNEndpointUnreachable30d` | `up{job="rcn-endpoints"} == 0` | `672h` | **Info / Policy** | Endpoint scrape failing continuously for 28+ days (`672h`); prepare and execute Section 6.2 Neglect Playbook at 30 consecutive days. |

---

## 6. Incident Response Playbooks

> **Fast-Reference Checklists:** Full 2 AM step-by-step checklists (Trigger → Pre-Flight → Exact Commands → Verification → Rollback) for all incident scenarios live in **[NOC_PLAYBOOKS.md](NOC_PLAYBOOKS.md)** (Playbooks 2, 3, 4, 7, 8, and 12).

### 6.1 Abuse Playbook (Zero-Strike Immediate Revocation)

Triggered by: DoS/packet flood, unauthorized scanning/exploitation, AI/LLM agent access (e.g., OpenClaw), subletting/proxy resale, copyright/legal abuse, or falsified ID. (Full checklist: [NOC_PLAYBOOKS.md — Playbook 2](NOC_PLAYBOOKS.md#playbook-2-zero-strike-abuse-emergency-revocation).)

1. **Immediate Containment (Target: `< 5 minutes`)**:
   ```bash
   kubectl exec -n rcn <leader> -- rcn-noc revoke \
     --db /var/lib/rcn/coord.db \
     --key-file /etc/rcn/keys/coord-v1.key \
     --node-id <NODE_ID>
   ```
   - Connected Endpoints receive the new signed epoch and `RevocationGSet` (`crdt.RevocationCertificate`) via `WatchKeyTable` within seconds and immediately remove the revoked peer and zero its ML-KEM PSK.
   - Even any temporarily partitioned Endpoint is mathematically guaranteed to reject the revoked key within `<= 24h` (`bounded_revocation_under_partition`).
   - All child `10.128.0.0/10` client IPs are released automatically (`ON DELETE CASCADE`) and its DNS delegation is stripped by `coord/dnsync`.
2. **Verify Propagation**:
   - Confirm key appears in `rcn-noc list-revoked` and is absent from `rcn-noc list-peers`.
   - Confirm healthy Endpoints advance `rcn_sync_epoch` past the revocation epoch and `Deployment/relay-us-west` (and regional siblings) enforce `DroppedUnauthorized`.
3. **Notification Cascade** (using physical paper record from the safe-deposit box):
   - **Step 1 — Phone Call**: Call the subscriber's recorded phone number to explain the disconnection.
   - **Step 2 — Email**: Send written notice to the subscriber's email address.
   - **Step 3 — Postal Mail**: Send physical disconnection notice to the recorded mailing address.
4. **Disposition**:
   - *Falsified ID*: Permanent ban; **no appeals process**; shred physical record and unsubscribe email.
   - *Other ToS Violation*: NOC may grant reprieve only after verified remediation (requiring a brand-new key enrollment; revoked keys can never be reused). On permanent termination, physically shred the carbon-paper record and remove the email from the mailing list.

### 6.2 Neglect Playbook (30-Day Inactivity & PhreakNet Reinstatement)

Triggered when an Endpoint fails to respond to health checks / pings for **30 consecutive days** (full checklist: [NOC_PLAYBOOKS.md — Playbook 3](NOC_PLAYBOOKS.md#playbook-3-30-day-neglect-suspension--phreaknet-reinstatement)):

1. **Remove Inactive Peer & Release Client IPs**:
   - Verify automated `coord/reaper` revocation (when `--enable-reaper` is enabled after deploying the VKE `10.253.0.0/16` WireGuard overlay gateway per Section 4.2) or run `kubectl exec -n rcn <leader> -- rcn-noc revoke --db /var/lib/rcn/coord.db --key-file /etc/rcn/keys/coord-v1.key --node-id <NODE_ID>` manually to free active mesh slots and immediately release all child `10.128.0.0/10` client IPs rather than letting them linger up to 596 days.
   - Retain the subscriber's physical paper folder in the safe-deposit box in suspended/grace status (do **not** shred unless the subscriber requests permanent termination).
   - Notify the subscriber via email that their Endpoint was suspended for 30-day inactivity.
2. **Voice Reinstatement via PhreakNet**:
   - The subscriber calls the RCN NOC over **PhreakNet** (or designated NOC voice line).
   - Retrieve the subscriber's paper record and verify **their pre-arranged 20-word recovery passphrase** verbally. Never ask for any computer password.
   - Instruct the subscriber to reset/regenerate a fresh WireGuard keypair and ML-KEM-1024 keypair on their Endpoint (old revoked keys are permanently rejected by `ever_keys` / `revoked_keys`).
   - Enroll the fresh public keys under a new `node-id` (re-using their previous management IP and `--username` if desired) via `kubectl exec -n rcn <leader> -- rcn-noc enroll` and confirm live sync.

### 6.3 Emergency Key Rotation Playbooks

#### A. Subscriber Endpoint Key Compromise
- **Self-Service (Non-Compromised Routine Rotation)**: An authenticated Endpoint calls `Coordination.RotateKey(new_wg_public_key)`, which atomically replaces its key and blacklists the old key in a single epoch.
- **Compromised Endpoint (Stolen Pi / SD Card)**: Immediately execute `kubectl exec -n rcn <leader> -- rcn-noc revoke --node-id <NODE_ID>`. Re-enroll the subscriber on fresh hardware only after PhreakNet 20-word passphrase verification or in-person re-verification (full checklist: [NOC_PLAYBOOKS.md — Playbook 4](NOC_PLAYBOOKS.md#playbook-4-lost--stolen-raspberry-pi-sd-card-replacement)).

#### B. Coordination Authority Key Rollover (`CRYPTO_SUITE_VERSION_V1`)
Because `keytable.Verifier` supports multiple pinned `key_id` entries simultaneously, planned authority key rollover is zero-downtime (full checklist: [NOC_PLAYBOOKS.md — Playbook 8](NOC_PLAYBOOKS.md#playbook-8-signing-key-rotation-key_id-overlap--safe-deposit-box-recovery-key)):
1. Generate a new keypair with a distinct key ID on a trusted NOC workstation:
   ```bash
   rcn-noc gen-key --key-file ./coord-v2027.key --pub-out ./coord-v2027.pub.json --key-id coord-v2027
   ```
2. Ship an OTA `rcn-os` update (and update `ConfigMap/rcn-coord-pub` + restart `Deployment/relay-*`) pinning **both** `coord-v1` and `coord-v2027` in the trusted verifier keyset.
3. Once all active Endpoints have upgraded, update `Secret/rcn-coord-signing-key` with `coord-v2027.key` and roll `StatefulSet/coord` (`kubectl rollout restart statefulset/coord -n rcn`).
4. In a subsequent release, remove the retired `coord-v1` public key from the trust bundle and `ConfigMap/rcn-coord-pub`.
5. **Emergency Compromise of `Secret/rcn-coord-signing-key`**: Immediately scale `StatefulSet/coord` to `0`, retrieve the offline safe-deposit-box recovery key (`coord-recovery-v1`, Section 8.4), load it into a clean cluster's `Secret/rcn-coord-signing-key`, distribute a newly signed emergency `rcn-os` image / trust bundle retiring the compromised key, and publish out-of-band SHA-256 fingerprints via the subscriber mailing list and website before updating.

---

## 7. Blind Relay Horizontal Scaling Plan

Because RCN's blind encrypted UDP relay (`/usr/local/bin/relay`) holds **zero subscriber private keys**, performs **zero WireGuard decryption**, and routes opaque UDP frames solely by WireGuard static public key (`relay/protocol.go`), scaling relay capacity never expands the cryptographic trust boundary. This runbook defines concrete NOC alert thresholds and a four-stage Kubernetes horizontal scaling playbook so the team scales proactively across `50 → 100 → 500 → 1,000+` nodes (see [Quantitative Capacity & Bandwidth Model](CAPACITY_AND_BANDWIDTH_MODEL.md) for the underlying measurements and [NOC_PLAYBOOKS.md — Playbook 10](NOC_PLAYBOOKS.md#playbook-10-blind-relay-regional-scale-out--emergency-drain) for the 2 AM on-call checklist).

### 7.1 Capacity Alert Thresholds (Yellow / Orange / Red)

Monitor every active relay `Deployment` continuously via Prometheus (`Service/relay-metrics:9090` `/metrics`, Section 5.2), `kubectl top pods -n rcn -l app.kubernetes.io/name=relay`, `relay.Server.Stats()`, `relay.Server.ActivePeers()`, and `relay.KeyTableFilter` health probes:

| Signal / Metric | **Yellow (Plan / Watch)** | **Orange (Scale Now)** | **Red (Critical Page / Mitigate)** | Primary NOC Action |
| :--- | :--- | :--- | :--- | :--- |
| **Sustained 5-min Relay Egress** (`rcn_relay_forwarded_bytes_total`, `rcn_relay_forwarded_packets_total`) | `> 2.5 Mbps` (approaching 1 TB/mo = `3.09 Mbps` steady) | `> 10 Mbps` (Stage 1 trigger) | `> 50 Mbps` on a single relay (Stage 2 trigger) or `> 120 kpps` (`150 kpps` single-vCPU ceiling) | Yellow: verify `f_sym` and top talkers. Orange: execute Stage 1 regional sharding. Red: execute Stage 2 sub-region sharding / VKE node-pool SKU upgrade & rate guardrails. |
| **Monthly Transfer Forecast** (% of VKE node-pool quota) | `>= 60%` of node-pool monthly transfer quota (Stage 1 trigger on 1–2 TB/mo node plan) | `>= 80%` of monthly transfer quota | `>= 95%` of monthly transfer quota (imminent overage / throttling) | Deploy regional sibling relay `Deployment` (Stage 1) or upgrade VKE worker node-pool bandwidth SKU (Stage 2) before end of billing cycle. |
| **`rcn_relay_active_peers`** (`relay.Server.ActivePeers()`) | `>= 50` peers or `>= 50%` of `--max-peers` | `>= 150` peers or `>= 75%` of `--max-peers` | `>= 90%` of `--max-peers` or any `rcn_relay_dropped_peer_limit_total` increase (`DroppedPeerLimit > 0`) | Raise `--max-peers` if CPU/egress headroom exists; otherwise shard subscribers across regional relay Deployments. |
| **`rcn_relay_dropped_unauthorized_total` Spike** (`relay.Stats.DroppedUnauthorized`) | `> 10 / min` sustained for `10m` | `> 100 / min` sustained for `5m` | `> 1,000 / min` or sustained flood | Check `rcn-noc list-revoked` (recently revoked peer retrying?), confirm `rcn_relay_keytable_epoch` matches `rcn_coord_epoch`, and run Section 6.1 abuse triage / network policy rate-limiting if external scan or abuse. |
| **`rcn_relay_lease_expired`** (`KeyTableFilter.LeaseExpired`) | — *(must always be `0` / `false`)* | — *(must always be `0` / `false`)* | **`1` / `true` (`RCNRelayLeaseExpired`, Immediate Critical Page)** | Relay has failed closed and is dropping **all** forwarded traffic. Check connectivity to `--coord-addr`, `StatefulSet/coord` lease refresher health, and VKE node NTP clock skew immediately. |
| **Symmetric-NAT Share (`f_sym`)** | `> 20%` of active endpoints | `> 30%` of active endpoints | `> 40%` of active endpoints | Relay load scales nonlinearly (`p_either = 1 - (1 - f_sym)^2` vs. `p_both = f_sym^2`). Audit STUN reachability (`:3478`), hole-punching health, and accelerate Stage 3 IPv6-first underlay priority. |

### 7.2 4-Stage Horizontal Scaling Playbook

#### Stage 0 (N < 50): Single Regional Relay (`Deployment/relay-us-west`)
- **Topology**: Single stateless `Deployment/relay-us-west` + `Service/relay-us-west` (`type: LoadBalancer`, `externalTrafficPolicy: Local`) on Vultr VKE (`sjc` / `us-west`) serving `us-west.relay.retrocomp.network` (with `relay-sjc.retrocomp.network` alias; `51820/udp` blind relay, `3478/udp` embedded STUN).
- **Operational Posture**: Standard Section 4.2 deployment mounting only `ConfigMap/rcn-coord-pub` (`/etc/rcn/coord-v1.pub.json`) and `ConfigMap/rcn-coord-tls-ca` (`/etc/rcn-tls/ca.crt`) with `--coord-addr coord-public.rcn.svc.cluster.local:9443`. No regional sharding required; monitor Section 7.1 thresholds weekly.

#### Stage 1 (N = 50–150, or sustained egress > 10 Mbps, or > 60% monthly transfer quota): Multi-Region Home-Relay Sharding (`us-west`, `us-east`, `eu-central`)
- **Home-Region Routing Model (Zero Cross-Relay Trunking)**:
  - Each enrolled Endpoint is assigned a nearest home region in `PeerRecord.relay_region` (propagated via signed `KeyTable` / `LocatorLWWMap` in `coord/store` and `pkg/crdt`): `us-west` (San Jose / `sjc`), `us-east` (Newark / `ewr`), or `eu-central` (Frankfurt / `fra`).
  - Every symmetric-NAT Endpoint sends `MsgTypeRegister` and `MsgTypeKeepalive` (40 B `RCNR v1` frames) to its own home relay (`<home-region>.relay.retrocomp.network:51820`).
  - When Peer A must transmit a relayed packet (`MsgTypeForward`) to Peer B, Peer A looks up **Peer B's** `PeerRecord.relay_region` and sends the encrypted `RCNR` frame directly to **Peer B's home relay**, which looks up Peer B's registered UDP `IP:port` and forwards the opaque payload verbatim.
  - **Key Architectural Invariant**: **Zero cross-relay trunking is required.** Relays never communicate with each other, hold zero shared session state, and remain completely independent, zero-private-key forwarders.
- **Step-by-Step Kubernetes + DNS Rollout Checklist**:
  1. **Regional VKE Clusters / Manifests (`infrastructure/terraform/` & `infrastructure/k8s/`)**: Provision regional relay `Deployment` + `LoadBalancer` `Service` manifests (`Deployment/relay-us-east` in `ewr` and `Deployment/relay-eu` in `fra`), each with `externalTrafficPolicy: Local`, `51820/udp` (blind relay), `3478/udp` (STUN), and **only** public ConfigMaps mounted (`ConfigMap/rcn-coord-pub` at `/etc/rcn/coord-v1.pub.json` and `ConfigMap/rcn-coord-tls-ca` at `/etc/rcn-tls/ca.crt`, copied from `Secret/rcn-raft-ca-keypair`; zero PVCs, zero `Secret`s, zero CSI volumes).
  2. **Apply Infrastructure & Workloads**:
     ```bash
     kubectl apply -f infrastructure/k8s/relay-us-east.yaml
     kubectl apply -f infrastructure/k8s/relay-eu.yaml
     kubectl rollout status deployment/relay-us-east -n rcn --timeout=3m
     kubectl rollout status deployment/relay-eu -n rcn --timeout=3m
     kubectl get svc -n rcn -l app.kubernetes.io/name=relay -o wide
     ```
  3. **Provision Public DNS**: Publish dual-stack `A` and `AAAA` records (low TTL `300s` for agile drain/failover) pointing to each regional `LoadBalancer` external IP:
     - `us-west.relay.retrocomp.network` → `Service/relay-us-west`
     - `us-east.relay.retrocomp.network` → `Service/relay-us-east`
     - `eu-central.relay.retrocomp.network` → `Service/relay-eu`
     Keep `relay-sjc.retrocomp.network` pointing to `Service/relay-us-west` for backward compatibility.
  4. **Verify Each Regional Relay**:
     - Confirm pod readiness (`kubectl get pods -n rcn -l app.kubernetes.io/name=relay`) and logs (`kubectl logs -n rcn -l app.kubernetes.io/name=relay --tail=50`) report `KeyTableFilter` sync (`Epoch() == <coord head epoch>`, `LeaseExpired() == false`, `ActiveCount() == <N_enrolled>`).
     - Verify RFC 5389 STUN Binding Response on `<region>.relay.retrocomp.network:3478` (both IPv4 and IPv6).
     - Begin assigning new and nearby existing subscribers to `--relay-region us-east` or `--relay-region eu-central`.

#### Stage 2 (N = 150–500, or single-region egress > 50 Mbps): Sub-Region Sharding, Rate Guardrails & Node-Pool Upgrades
- **Sub-Region Sharding**: Split hot regions into numbered shard Deployments (`relay-us-west-1`, `relay-us-west-2`, `relay-us-east-1`, `relay-us-east-2`, `relay-eu-1`, `relay-eu-2`) with matching `<sub-region>.relay.retrocomp.network` DNS records and balanced `PeerRecord.relay_region` assignment. Because `PeerRecord.relay_region` is an opaque region string, sub-region sharding requires zero protocol changes.
- **Per-Sender PPS / BPS Rate Guardrails**: Enforce per-sender WireGuard-public-key token buckets on `MsgTypeForward` so a single symmetric-NAT peer running a heavy retro ISO/FTP transfer (`250 KB/s+`) cannot saturate a relay pod's NIC, UDP socket buffer, or monthly quota and starve interactive Telnet/BBS/IRC peers sharing the same shard.
- **VKE Worker Node-Pool & Bandwidth SKU Upgrades**: Scale hot regional relay node pools to higher-egress Vultr VKE plans (3–5+ TB/mo included transfer per node), increase `--max-peers` headroom, and tune pod/node kernel UDP buffers (`net.core.rmem_max` / `net.core.wmem_max` from `16 MiB` to `32 MiB`) via DaemonSet / node sysctl configuration.

#### Stage 3 (N > 500): IPv6-First Direct Underlay Priority
- **Root-Cause Elimination of CGNAT**: The largest multiplier on relay cost is residential IPv4 CGNAT / symmetric NAT (`f_sym ≈ 20%`). Many residential ISPs that deploy IPv4 CGNAT simultaneously hand out globally routable, NAT-free IPv6 `/56` or `/64` prefixes.
- **Implementation & Rollout**:
  - Enable dual-stack IPv6 + IPv4 probing in `endpoint/traversal.STUNRefresher` so Endpoints discover and publish both global IPv6 and reflexive IPv4 `host:port` entries in `PeerRecord.underlay_endpoints`.
  - Configure `endpoint/wireguard` peer endpoint selection to attempt direct IPv6 underlay handshakes first before falling back to IPv4 hole punching or `RCNR` blind relay.
- **Quantitative Impact**: Cuts effective symmetric-NAT fallback share `f_sym` from `~20%` toward **`< 5%`**, shrinking conservative relay fallback (`1 - (1 - f_sym)^2`) from `36%` to `< 9.75%` (and sym-to-sym `f_sym^2` from `4%` to `0.25%`)—reducing aggregate relay egress and cloud transfer cost by **4×–10×** with zero loss of end-to-end encryption.

### 7.3 Emergency Relay Drain & Failover Procedure

Use this procedure when a regional relay suffers packet loss, impending quota exhaustion, VKE node maintenance, or suspected node compromise (full 2 AM checklist: [NOC_PLAYBOOKS.md — Playbook 10](NOC_PLAYBOOKS.md#playbook-10-blind-relay-regional-scale-out--emergency-drain)):

1. **Select & Verify Healthy Target Relay**: Identify a sibling relay (`<target-region>.relay.retrocomp.network`) with `< 60%` monthly transfer forecast, `< 50%` `--max-peers` utilization, healthy `Deployment/relay-<target-region>` pods, and `KeyTableFilter.LeaseExpired() == false`.
2. **Redirect Traffic (DNS + Home-Region Update)**:
   - *Immediate regional failover (fastest)*: Update `<draining-region>.relay.retrocomp.network` `A`/`AAAA` DNS records (`TTL <= 300s`) to the target `Service/relay-<target-region>` external `LoadBalancer` IP so returning `MsgTypeRegister`/`MsgTypeKeepalive` and `MsgTypeForward` lookups converge onto the healthy cluster automatically.
   - *Planned capacity rebalance*: Reassign affected peers' `PeerRecord.relay_region` to `<target-region>` (propagated through `coord` / `LocatorLWWMap`).
3. **Monitor Drain to Zero**: Keep `Deployment/relay-<draining-region>` running during planned maintenance (scale to `0` immediately instead if node compromise is suspected) and watch `ActivePeers` decay to `0` as Endpoints re-register every `30s` on the target relay and stale mappings expire after `--peer-ttl`.
4. **Capture Final Telemetry & Scale to Zero**:
   ```bash
   kubectl logs -n rcn deployment/relay-<draining-region> --tail=100
   kubectl scale deployment/relay-<draining-region> -n rcn --replicas=0
   ```
   Record final shutdown `relay.Stats` / `/metrics` counters (`rcn_relay_forwarded_packets_total`, `rcn_relay_forwarded_bytes_total`, `rcn_relay_dropped_unauthorized_total`, `rcn_relay_dropped_malformed_total`, `rcn_relay_dropped_peer_limit_total`, `rcn_relay_dropped_rate_limited_total`) in the incident log before rebuilding or cordoning the worker node.
5. **Zero Data-Plane Key Exposure Guarantee**: Because `relay` pods mount **only** public ConfigMaps (`ConfigMap/rcn-coord-pub` at `/etc/rcn/coord-v1.pub.json` and `ConfigMap/rcn-coord-tls-ca` at `/etc/rcn-tls/ca.crt`) with zero Kubernetes `Secret`s, zero CSI volumes, zero subscriber WireGuard private keys, zero ML-KEM-1024 seeds, and zero `coord` signing keys, an emergency relay drain or even a total node compromise **does not require rotating any subscriber keys or the `coord` authority key**.

---

## 8. Coordinator Rollouts, Upgrades & Multi-Axis Versioning Plan

Coordinator (`coord`) upgrades touch the single source of truth for signed `KeyTable` epochs, `10.128.0.0/10` IP allocations, and revocation state. Because `coord` never transits subscriber data-plane traffic and Endpoints cache verified `KeyTable`s for `LEASE_TTL = 24h`, properly executed upgrades are **invisible to active retrocomputing sessions**—provided every invariant below is respected.

### 8.1 Pre-Release Verification Gate

No `coord` (or `rcn-noc` / `relay` / `endpoint`) release tag may be cut or deployed to production until `.github/workflows/ci.yml` is green and **all five** verification gates pass cleanly on the exact release commit:

| Gate | Command | Mandatory Pass Criterion |
| :--- | :--- | :--- |
| **1. Machine-Checked Formal Proofs** | `cd formal && make verify` | **79/79** Rocq 9.3.0 theorems verified with **zero axioms** (`Closed under the global context`). |
| **2. Race-Detected Test Suites** | `bazel test --@rules_go//go/config:race //...` | **28/28** Bazel Go test suites pass with zero data races or goroutine leaks. |
| **3. AFL++ Persistent Fuzz Smoke** | Run all harnesses in `fuzz/afl/` (`fuzz-validate`, `fuzz-verify`, `fuzz-keyfile`) | **3/3** AFL++ harnesses pass smoke corpus runs with zero crashes (`SIGABRT`) or hangs. |
| **4. Scale, Herd & Failure Simulation** | `bazel test --@rules_go//go/config:race --nocache_test_results //testing/mockmesh:mockmesh_test` | All `testing/mockmesh` failure-injection, Raft failover, anti-thundering-herd, and 1,000-node scale tests pass (`TestScale1000PeersCompactDeltaSyncAndOnDemandMLKEM`, `TestThunderingHerdReconnectStorm`, `TestDebouncedWGSyncConfUnder200PeerPSKStorm`, `TestPQDaemonStaggeredRotationAntiHerd`). |
| **5. CUE Kubernetes Policy & Schema Check** | `./infrastructure/k8s/cue/validate.sh` | All raw manifests and `kubectl kustomize` output pass `rcn_k8s.cue` (semver `:vX.Y.Z` image pinning, Pod Security `restricted`, odd Raft quorum + `coord-pdb` `minAvailable >= 2`, blind-relay zero-Secret isolation), and all negative policy fixtures in `testdata/` are rejected. |

### 8.2 Kubernetes `StatefulSet/coord` Upgrade & Rollback Runbook (3-Node `go.etcd.io/raft/v3` HA, Zero Downtime)

> **2 AM On-Call Checklists:** See **[NOC_PLAYBOOKS.md — Playbook 5](NOC_PLAYBOOKS.md#playbook-5-3-node-goetcdioraftv3-coordinator-rolling-upgrade-zero-downtime)** (rolling upgrade) and **[Playbook 6](NOC_PLAYBOOKS.md#playbook-6-coordinator-rollback--stale-backup-bump-epoch-recovery)** (stale-backup `bump-epoch` recovery).

Production `coord` runs as a 3-replica Kubernetes `StatefulSet/coord` (`coord-0`, `coord-1`, `coord-2` in namespace `rcn`) backed by per-pod `PersistentVolumeClaim`s (`rcn-data-coord-0..2`), `Service/coord-headless`, and `PodDisruptionBudget/coord-pdb` (`minAvailable: 2`). Rolling upgrades achieve **zero control-plane downtime**:

#### Forward Rolling Upgrade Procedure
1. **Pre-Flight Quorum, PDB & Dual-Database Backup Check**:
   - Confirm `3/3` `coord` pods are `Ready`, `PodDisruptionBudget/coord-pdb` reports `minAvailable: 2`, there is exactly one `RoleLeader`, and every follower is caught up (`LastApplied == CommitIndex`). **Abort** if any replica is already down (restarting a second pod in a 3-node cluster loses quorum).
   - Take verified online snapshots of **both** `/var/lib/rcn/coord.db` and `/var/lib/rcn/raft.db` across `coord-0`, `coord-1`, and `coord-2` using native `rcn-noc verify-db` and `rcn-noc backup --out -` via `kubectl exec` (works under `readOnlyRootFilesystem: true` with zero `sqlite3` CLI and no `/tmp` mount; exact loop in [Playbook 11](NOC_PLAYBOOKS.md#playbook-11-online-sqlite--raft-wal-backup--integrity-check)), recording the current head epoch from `coord-0`.
2. **Execute Rolling Update (`podManagementPolicy: Parallel`, `updateStrategy.type: RollingUpdate`)**:
   ```bash
   # Always pin a semver release tag (:v0.1.0, :v0.2.0, :vX.Y.Z — never :latest or a raw commit SHA):
   kubectl set image statefulset/coord -n rcn coord="ghcr.io/retrocompnet/coord:v0.2.0"
   kubectl rollout status statefulset/coord -n rcn --timeout=5m
   ```
   - `podManagementPolicy: Parallel` allows all 3 replicas to start concurrently on initial bootstrap to form Raft quorum, while `updateStrategy.type: RollingUpdate` still rolls `coord-2` → `coord-1` → `coord-0` sequentially, waiting for readiness probes (`:9443` ready) before proceeding to the next pod.
   - When the active leader pod terminates, `go.etcd.io/raft/v3` elects an already-upgraded follower as the new `RoleLeader` in **`< 500 ms`**.
   - Active direct P2P WireGuard tunnels are unaffected because `coord` is absent from the data plane (`formal/CoordFailure.v`: `coord_outage_p2p_survives_within_lease`), and Endpoints reconnect smoothly via `FullJitterBackoff` catching up via **`~3.5 KiB`** (`3,604 B`) signed compact `KeyTableDelta` streams.
3. **Post-Upgrade Smoke Checks**:
   - Confirm `kubectl get pods -n rcn -l app.kubernetes.io/name=coord` shows `3/3` `Running` and `Ready` on `:v0.2.0` (your target `:vX.Y.Z` release tag) and inspect `kubectl logs -n rcn -l app.kubernetes.io/name=coord --tail=50` for clean quorum and zero TLS/SQLite errors.
   - Verify RFC 5389 STUN Binding Response on `coord.retrocomp.network:3478`.
   - Verify Prometheus `/metrics` across canary Endpoints: `rcn_coord_connected == 1`, `rcn_lease_expired == 0`, and `rcn_sync_epoch` matching `coord` head epoch.

#### Rollback Procedure & Critical Stale-Backup Warning

> **CRITICAL ROLLBACK WARNING — Stale-Backup Epoch Lockout (`formal/CoordFailure.v`):**
> Endpoints persist their highest verified epoch (`syncer.last_seen_epoch`) in `/data/user/endpoint.db` and reject any `SignedKeyTable` with `epoch <= last_seen_epoch` as a replay attack. As formally proved in `formal/CoordFailure.v` (**`stale_backup_blocks_sync`**), restoring a pre-upgrade SQLite backup whose `epoch` is behind the live fleet's `last_seen_epoch` will silently lock out every Endpoint from syncing until its `24h` `LEASE_TTL` expires—triggering a **mesh-wide fail-closed outage**.

- **Image-Only Rollback (No PVC Restore Needed)**: Because SQLite migrations are forward-only and N-1 compatible (Section 8.4), rolling back the `StatefulSet` container image against the **live** PVCs preserves the monotonic epoch and requires no epoch bump:
  ```bash
  kubectl rollout undo statefulset/coord -n rcn
  kubectl rollout status statefulset/coord -n rcn --timeout=5m
  ```
- **PVC / SQLite Backup Restore Rollback (`epoch_bump_unblocks_sync`)**: Whenever you must restore `/var/lib/rcn/coord.db` from a pre-upgrade (or older) SQLite backup, you **MUST** advance the restored database epoch strictly above the live fleet maximum (`formal/CoordFailure.v`: **`epoch_bump_unblocks_sync`**) **before** scaling `StatefulSet/coord` back up (complete recovery pod manifest in [NOC_PLAYBOOKS.md — Playbook 6](NOC_PLAYBOOKS.md#playbook-6-coordinator-rollback--stale-backup-bump-epoch-recovery)):
  1. Determine `<fleet_max>` = the highest `rcn_sync_epoch` observed across Prometheus `/metrics` (or `coord` logs prior to failure).
  2. Scale `StatefulSet/coord` to `0` (`kubectl scale statefulset/coord -n rcn --replicas=0`), mount `rcn-data-coord-0` in a temporary recovery pod, restore the verified backup (removing stale `-wal`/`-shm` sidecars and old `raft.db*`), re-apply any revocations executed since the backup, and run:
     ```bash
     kubectl exec -n rcn coord-recovery -- rcn-noc bump-epoch \
       --db /var/lib/rcn/coord.db \
       --key-file /etc/rcn/keys/coord-v1.key \
       --lease-ttl 24h \
       --to <fleet_max + 1000>
     # Output: bumped epoch to <fleet_max + 1000>
     ```
  3. Stream the bumped snapshot out via `rcn-noc backup --db-path /var/lib/rcn/coord.db --out -`, copy it identically onto `rcn-data-coord-1` and `rcn-data-coord-2` (with clean Raft WALs), scale `StatefulSet/coord` back to `3`, and confirm Endpoints immediately resume syncing and advancing `rcn_sync_epoch`.

### 8.3 Mandatory Two-Phase Raft Command Rule (`coord/raft/raftstore.go`)

> **Mandatory Two-Phase Raft Command Rule (`coord/raft/raftstore.go`):**
> Whenever a code change introduces a new `raftCommand` type (`raftCommandKind`, e.g., adding a new replicated mutation alongside `enroll_node`, `revoke_node`, or `bump_epoch`), it **MUST** be shipped across two separate releases:
> - **Release N**: Add `execCommand` apply support for the new `raftCommandKind` on all replicas, **without proposing** it yet. Roll Release N out to 100% of `StatefulSet/coord` pods.
> - **Release N+1**: Enable proposing the new `raftCommandKind` on the leader.
>
> Violating this rule allows an upgraded N leader to replicate a command that N-1 followers cannot decode or apply mid-rollout, risking divergent state machines or stalled quorum application.

*(For single-node development/staging clusters running with `--raft-id=0`, the same `kubectl set image` + online `.backup` + `bump-epoch` rules apply without Raft WAL backups.)*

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
- **Offline Safe-Deposit-Box Recovery Key (`coord-recovery-v1`)**: Maintain a pre-generated offline recovery authority keypair (`coord-recovery-v1`) sealed inside the Foundation's bank **safe-deposit box** alongside subscriber paper records—never mounted in `Secret/rcn-coord-signing-key` or on any internet-connected cluster. If the live signing key (`Secret/rcn-coord-signing-key`) is ever compromised or irrevocably lost:
  1. Immediately halt compromised `coord` pods (`kubectl scale statefulset/coord -n rcn --replicas=0`).
  2. Retrieve `coord-recovery-v1` from the safe-deposit box on an air-gapped NOC signing workstation (see [NOC_PLAYBOOKS.md — Playbook 8](NOC_PLAYBOOKS.md#playbook-8-signing-key-rotation-key_id-overlap--safe-deposit-box-recovery-key)).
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

### 8.5 Cutting, Signing, and Publishing an `rcn-os` Release

Every production `rcn-os` image release follows a single canonical **GitHub Actions Tag-Driven Release** pipeline with **offline signing and draft-first publication**. The `CRYPTO_SUITE_VERSION_V1` authority private key (`coord-v1.key`) never touches GitHub Actions or any CI runner, and Endpoints polling `/releases/latest` never observe an unsigned release.

> **Pre-Flight Requirement:** Before cutting a release tag (`vX.Y.Z`), ensure `retrocompnet` root `main` pins the exact target `endpoint`, `librcn-api`, and `rcn-os` submodule commits and confirm all five verification gates in **Section 8.1** pass cleanly on that commit.

#### 1. Canonical Tag-Driven Release Pipeline (GitHub Actions Draft Release)

1. **Pin Target Submodules & Verify Section 8.1 Gates:** Confirm `retrocompnet` root `main` pins the exact target commits of `endpoint`, `librcn-api`, and `rcn-os`, and that all five verification gates in Section 8.1 pass cleanly.
2. **Tag and Push `retrocompnet` Root First:** Create and push the annotated semver tag on the root monorepo *before* tagging `rcn-os` (CI verifies this matching tag exists in `retrocompnet/retrocompnet`):
   ```bash
   git tag -a v0.1.0 -m "Release v0.1.0"
   git push origin v0.1.0
   ```
3. **Tag and Push `rcn-os` with the Identical Tag:** Push the identical `vX.Y.Z` tag to `retrocompnet/rcn-os` to trigger the release workflow:
   ```bash
   git -C rcn-os tag -a v0.1.0 -m "rcn-os v0.1.0"
   git -C rcn-os push origin v0.1.0
   ```
4. **Automated CI Build & Draft Release (`rcn-os/.github/workflows/build.yaml`):**
   - Verifies the matching `vX.Y.Z` tag exists in `retrocompnet/retrocompnet`.
   - Checks out `retrocompnet@vX.Y.Z` with all submodules over HTTPS (`.gitmodules`) and overlays the tagged `rcn-os` tree.
   - Sets up Go `1.27.4`, Bazelisk (pinned via root `.bazelversion` = `9.3.3`), and QEMU `arm64` user-mode emulation.
   - Invokes `./build_image.sh` as the single build entrypoint—automatically cross-compiling `//endpoint:endpoint` for `linux/arm64` via Bazel (no manual `ENDPOINT_AARCH64_URL` required) and building the Alpine 3.24 images via `ghcr.io/raspi-alpine/builder` (`rcn_os.env`) to emit all 4 release artifacts:
     - `rcn_os.img.gz` + `rcn_os.img.gz.sha256` — full SD card image for initial Pi provisioning.
     - `rcn_os_update.img.gz` + `rcn_os_update.img.gz.sha256` — compressed ext4 A/B rootfs update image (must stay within `MaxArtifactBytes = 256 MiB` compressed and `DefaultMaxRootfsBytes = 512 MiB` decompressed).
   - Verifies both `.sha256` checksums and enforces the `256 MiB` `MaxArtifactBytes` guard on `rcn_os_update.img.gz`.
   - Records exact provenance SHAs (`retrocompnet`, `endpoint`, `librcn-api`, `rcn-os`) and `sha384sum rcn_os_update.img.gz` in the draft release notes, and publishes a **draft** GitHub Release (`draft: true`) on `retrocompnet/rcn-os`. Because the release is a draft, `/releases/latest` does not expose it until signed and published in Step 2.

#### 2. Offline `CRYPTO_SUITE_VERSION_V1` Signing, Local Verification & Atomic Publication

1. **Download Draft Assets & Cross-Check Digests:** On the offline NOC signing workstation, download `rcn_os_update.img.gz` and `rcn_os_update.img.gz.sha256` from the draft release, verify `sha256sum -c`, and cross-check `sha384sum` against the draft release notes:
   ```bash
   gh release download v0.1.0 --repo retrocompnet/rcn-os --pattern 'rcn_os_update.img.gz*'
   sha256sum -c rcn_os_update.img.gz.sha256
   sha384sum rcn_os_update.img.gz
   ```
2. **Sign Offline with Air-Gapped V1 Authority Key (`rcn-noc sign-ota`):** Produces `release-manifest.json` signed with both ECDSA-P384-SHA384 and ML-DSA-65 under domain separation context `"rcn-ota-v1"`:
   ```bash
   rcn-noc sign-ota \
     --key-file /secure/offline/coord-v1.key \
     --version v0.1.0 \
     --artifact rcn_os_update.img.gz \
     --out release-manifest.json
   ```
3. **Verify Locally Before Publishing (`rcn-noc verify-ota`):** Confirm the manifest and artifact pass strict verification against the pinned public key bundle:
   ```bash
   rcn-noc verify-ota \
     --pub-file coord-v1.pub.json \
     --manifest release-manifest.json \
     --artifact rcn_os_update.img.gz
   ```
4. **Attach Manifest & Publish Atomically (`gh release`):** Upload `release-manifest.json` to the draft release first, then flip `--draft=false` so `/releases/latest` goes live atomically with the signed manifest already attached:
   ```bash
   gh release upload v0.1.0 release-manifest.json --repo retrocompnet/rcn-os
   gh release edit v0.1.0 --draft=false --repo retrocompnet/rcn-os
   ```

#### 3. Local Development & Hardware Testing Only (`./rcn-os/build_image.sh`)

Running `./rcn-os/build_image.sh` locally is for **local development and Raspberry Pi hardware testing only**—never for cutting production releases. It invokes the exact same entrypoint script that GitHub Actions executes (cross-compiling `//endpoint:endpoint` for `linux/arm64` via Bazelisk pinned to `.bazelversion` = `9.3.3` and running `ghcr.io/raspi-alpine/builder` via Podman or Docker):

```bash
# Local development & hardware testing only (not for production releases):
# Optionally stage a test authority public key at rcn-os/coord-v1.pub.json first.
RCN_OS_VERSION=v0.1.0-dev ./rcn-os/build_image.sh
```

#### 4. Endpoint Signed A/B OTA Consumption, Canary Verification & Automatic Rollback

- **Polling & Pre-Download Cryptographic Verification:** `endpoint` polls `--update-url` (default `https://api.github.com/repos/retrocompnet/rcn-os/releases/latest`) every `--ota-check-interval` (`1h`) **only** when a V1 public key is configured via `--ota-pub-file` (falling back to `--coord-pub-file`). On each check, the updater:
  1. Downloads and strictly parses `release-manifest.json` (`<= 64 KiB`).
  2. Verifies **both** ECDSA-P384 and ML-DSA-65 signatures over domain `"rcn-ota-v1"` **before** downloading any artifact bytes.
  3. Compares `manifest.version` against `/etc/rcn/version` (`--ota-os-version-file`) and skips already-installed versions.
  4. Selects the exact release asset matching `manifest.artifact_name` (`--ota-artifact-name`, default `rcn_os_update.img.gz`), streams it with a hard `256 MiB` (`MaxArtifactBytes`) cap, and verifies exact `size_bytes` and SHA-384 digest.
- **Staging vs. Automated A/B Rootfs Flash (`/etc/conf.d/endpoint`):**
  - Default (`OTA_AUTO_APPLY="false"`): atomically stages the verified image at `/data/user/ota-staging/endpoint.staged` without modifying partitions.
  - Live A/B flashing (`OTA_AUTO_APPLY="true"` → `--ota-auto-apply`): decompresses and streams the ext4 rootfs (`<= 512 MiB`, `DefaultMaxRootfsBytes`) strictly to the inactive A/B rootfs partition (`/dev/mmcblk0p2` or `/dev/mmcblk0p3`), performs a full read-back SHA-384 verification from the flashed partition, atomically flips `/uboot/uboot.dat` (`BootCounter=0`, `ActiveSlot=<inactive>`), and optionally triggers `/sbin/reboot` when `OTA_AUTO_REBOOT="true"` (`--ota-auto-reboot`).
- **Boot Confirmation & Automatic Rollback:** On reboot into the newly flashed slot, U-Boot increments `BootCounter` (`0 → 1`). After `/usr/bin/endpoint` finishes startup checks and binds its HTTP listener with `CONFIRM_BOOT="true"` (`--confirm-boot`, `--uboot-dat /uboot/uboot.dat`), it resets `BootCounter` (`1 → 0`) to confirm the boot healthy. If the new image fails to boot cleanly twice (`BootCounter >= 2`), U-Boot automatically rolls `ActiveSlot` back to the previous known-good rootfs slot.
- **Canary & Rollback Checks:** Watch a NOC canary Raspberry Pi before broad rollout:
  - Inspect `/var/log/endpoint.log` for `"OTA A/B update applied"` and boot-confirmation success.
  - After reboot, confirm `cat /etc/rcn/version` matches `vX.Y.Z` and `curl -sS http://10.253.x.y/metrics` reports `rcn_up 1`, `rcn_coord_connected 1`, and `rcn_lease_expired 0`.
  - If a release regresses, immediately mark the GitHub Release back to draft or cut a fixed higher semver patch tag (`vX.Y.(Z+1)`) through the same tag-driven CI + offline signing workflow so Endpoints advance forward cleanly.

#### 5. `key_id` Overlap Rotation Note During OTA

During a planned authority key rollover (Section 6.3B / Section 8.4 Axis 2 / [Playbook 8](NOC_PLAYBOOKS.md#playbook-8-signing-key-rotation-key_id-overlap--safe-deposit-box-recovery-key)), the **overlap `rcn-os` release** that bakes the new `coord-v2027` public key alongside `coord-v1` **must** still be signed (`rcn-noc sign-ota`) using the **currently pinned** `coord-v1.key` so live Endpoints can verify and install it. Only after 100% of active Endpoints have upgraded to an `rcn-os` image pinning `coord-v2027` (or a dedicated `--ota-pub-file` trust bundle) may subsequent OTA releases be signed with `coord-v2027.key`. For emergency compromise recovery, sign the replacement `rcn-os` release with the pre-pinned offline safe-deposit-box recovery key (`coord-recovery-v1.key`).

### 8.6 Multi-Arch Container Image CI & GHCR Release Workflow

Control-plane and blind-relay container images are verified and published through two GitHub Actions workflows in the root `retrocompnet` repository:

- **Continuous Integration (`.github/workflows/ci.yml`):** Runs on pull requests, pushes to `main`, and as a reusable gate (`workflow_call`) with three jobs:
  - `go-bazel`: enforces `gofmt`, builds `//...`, cross-compiles `//endpoint:endpoint` for `linux/arm64`, and runs `bazel test --@rules_go//go/config:race --test_output=errors //...`.
  - `formal-rocq`: verifies `formal` proofs under `rocq/rocq-prover:9.3.0` (`make verify`) with zero axioms.
  - `policy-and-lint`: runs `cue fmt --check`, `./infrastructure/k8s/cue/validate.sh`, `actionlint`, and `shellcheck`.
- **Tag-Driven Multi-Arch GHCR Release (`.github/workflows/release-images.yml`):** Triggered when an annotated semver release tag (`v*.*.*`, e.g., `v0.1.0`) is pushed to `retrocompnet` (or manually via `workflow_dispatch` as a dry-run build):
  1. Runs `.github/workflows/ci.yml` as a blocking `verify` job before building release images.
  2. Cross-compiles statically linked, version-stamped binaries via Bazel (`--stamp --workspace_status_command=tools/workspace_status.sh --@rules_go//go/config:pure`) for both `linux/amd64` and `linux/arm64` into `stage/dist/{amd64,arm64}/{coord,rcn-noc,relay}` plus `stage/coord-entrypoint.sh`.
  3. Builds and pushes multi-arch OCI manifest lists (`linux/amd64,linux/arm64`) to GitHub Container Registry using `infrastructure/containers/Containerfile.coord` and `infrastructure/containers/Containerfile.relay` with strictly semver-pinned tags (`latest=false`, matching `infrastructure/k8s/cue/rcn_k8s.cue`):
     - `ghcr.io/retrocompnet/coord:vX.Y.Z` (embeds `/usr/local/bin/coord`, `/usr/local/bin/rcn-noc`, and `/usr/local/bin/coord-entrypoint.sh`)
     - `ghcr.io/retrocompnet/relay:vX.Y.Z` (embeds `/usr/local/bin/relay`)
  4. Signs each published image digest with Sigstore Cosign (`cosign sign --yes`).

For local multi-arch or single-arch container builds, see [infrastructure/k8s/README.md](../infrastructure/k8s/README.md).

### 8.7 Rollout & Cryptographic Cutover Flow

```mermaid
flowchart TD
  subgraph RaftUpgrade["3-Node Raft HA Rolling Upgrade on VKE (StatefulSet/coord, Zero Downtime)"]
    R0["Pre-Flight: 3/3 Quorum + PDB minAvailable: 2 + rcn-noc backup & verify-db (coord.db & raft.db)"]
    R1["Step 1: kubectl set image Rolls coord-2 (Wait Ready + LastApplied == CommitIndex)"]
    R2["Step 2: Roll coord-1 (Wait Ready + LastApplied == CommitIndex)"]
    R3["Step 3: Roll coord-0 (Leader Failover in < 500 ms to Upgraded Replica)"]
    R4["Verify: 3/3 Ready, Quorum Healthy, STUN :3478 & Canary /metrics"]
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
