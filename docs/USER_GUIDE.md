# Retrocomp Network (RCN) — Subscriber User Guide (v2)

**Welcome to `retrocomp.network`!**  
You are joining a human-vetted, encrypted "pocket internet" connecting an array of gloriously old, slow vintage computers across the globe. This guide walks you from unboxing a Raspberry Pi to getting your VAX, Amiga, Windows 98 PC, Classic Mac, or serial-attached 8-bit system online safely.

---

## 1. Hardware Requirements

To run an RCN Endpoint appliance (`rcn-os`), you need:

- **Raspberry Pi (64-bit `aarch64` required)**:
  - **Recommended:** Raspberry Pi 3 Model B/B+, Raspberry Pi 4 Model B, or Raspberry Pi 5 with **wired Ethernet (`eth0`)**.
  - **Supported (Wi-Fi):** Raspberry Pi Zero 2 W (64-bit `aarch64`; requires USB-Ethernet adapter or Wi-Fi setup). *Note: 32-bit-only original Pi 1 / Pi Zero W are not supported by the `aarch64` image.*
- **microSD Card**: 8 GB or larger, Class 10 / A1 recommended. (`rcn-os` runs with an immutable read-only ext4 root filesystem and RAM-backed `/var/log` on `tmpfs` to maximize SD card longevity.)
- **Power Supply**: Dedicated 5V USB power supply matched to your Pi model.
- **Ethernet Cable**: Strongly recommended for stable P2P WireGuard latency and zero-config first-boot access.

---

## 2. Downloading & Flashing Alpine `rcn-os`

`rcn-os` is a minimal, immutable **Alpine Linux (`aarch64`)** appliance image built with `ghcr.io/raspi-alpine/builder`. All runtime logs write to RAM (`tmpfs`), while only your WireGuard keys, ML-KEM-1024 seed, settings, and 1:1 NAT table are persisted to `/data/user/endpoint.db`.

### Option A: Download Official Release Image
1. Download the latest `rcn_os-<version>-aarch64.img.gz` image along with its `release-manifest.json` and `.sha384` checksum file from the official downloads page at **`https://retrocomp.network/#downloads`** or directly from GitHub Releases at **`https://github.com/retrocompnet/rcn-os/releases`**.
2. Verify the image checksum before flashing:
   ```bash
   sha384sum -c rcn_os-*.img.gz.sha384
   ```

### Option B: Build Locally from Source
If you prefer to build your own image from this repository:
```bash
# 1. Cross-compile the endpoint binary for linux/arm64:
CGO_ENABLED=0 GOOS=linux GOARCH=arm64 go build -o rcn-os/endpoint ./endpoint

# 2. Build the Alpine Linux Raspberry Pi image via Docker:
cd rcn-os && ./build_image.sh
```

### Flashing the microSD Card
1. Insert your microSD card into your computer.
2. Flash the image using **Balena Etcher** or **Raspberry Pi Imager** ("Use custom image")—or on Linux/macOS with `dd`:
   ```bash
   gzip -dc rcn_os-*.img.gz | sudo dd of=/dev/sdX bs=4M status=progress conv=fsync
   ```
3. Safely eject the microSD card and insert it into your Raspberry Pi.

---

## 3. First-Boot Setup & Preparing for Your In-Person NOC Meeting

1. Plug an **Ethernet cable** from your LAN into the Raspberry Pi, then connect **USB power**.
2. Wait ~30–60 seconds for Alpine `rcn-os` to boot and start the `endpoint` OpenRC service and Avahi mDNS.
3. On a modern computer on the same LAN, open a web browser and go to:
   - **`http://rcn.local/`** (if your OS does not resolve mDNS `.local` hostnames, check your router's DHCP lease table for the Pi's LAN IP address and open `http://<pi-lan-ip>/`).
4. On first boot, the Endpoint automatically generates and saves two cryptographic keypairs in `/data/user/endpoint.db` and displays **both** 44-character fingerprints on the dashboard:
   - **Public Key** (44-character base64 WireGuard Curve25519 public key)
   - **ML-KEM-1024 Fingerprint** (44-character base64 `SHA-256` commitment of your 1,568-byte post-quantum ML-KEM-1024 public key)
5. **Print out** the Network Setup Information web page (or carefully copy **both** 44-character strings verbatim).

> **Why Two Keys?** The WireGuard key authenticates your P2P tunnels today; the ML-KEM-1024 Fingerprint lets the NOC commit your post-quantum key in person on paper so your Endpoint can automatically negotiate quantum-resistant WireGuard `PresharedKey` rotations with every peer once online!

### What to Bring to Your In-Person NOC Meeting
Bring the following to a Retrocomp Networks NOC representative (at a VCF or local retrocomputing event):
- Your **valid government-issued photo ID** (must be age 18+).
- Your printed **Network Setup Information** containing **both** the 44-character WireGuard Public Key and the 44-character ML-KEM-1024 Fingerprint.
- Your desired **username / DNS subdomain** (e.g., `jtgans` → `jtgans.user.i.retrocomp.network`).
- Your contact details (mailing address, email, phone) to sign the physical Subscriber Agreement on duplicate carbon paper.

After the event, the NOC will enroll your keys and send you a **physical postal welcome letter** containing:
1. Your assigned Endpoint **management IP** (in **`10.253.0.0/16`**, e.g., `10.253.0.42`).
2. Your delegated **DNS zone** (e.g., `<user>.user.i.retrocomp.network`).
3. Your unique **20-word voice recovery passphrase** (keep this paper letter in a safe place—never share it online!).

---

## 4. Completing Activation

With your physical welcome letter in hand:

1. Open **`http://rcn.local/settings`** in your browser.
2. Enter your assigned **Management IP** (`10.253.x.x`) and **DNS Zone** (`<user>.user.i.retrocomp.network`) from the welcome letter, and save.
   - *(Power-user CLI equivalent via the Endpoint JSON API:)*
     ```bash
     curl -s -X POST http://rcn.local/api/v1/settings \
       -H 'Content-Type: application/json' \
       -d '{"mgmt_ip":"10.253.0.42","dns_zone":"alice.user.i.retrocomp.network","lan_mode":"dhcp"}'
     ```
3. Return to the dashboard (`http://rcn.local/`) or inspect **`http://rcn.local/api/v1/status`** to confirm live activation:
   ```json
   {
     "FirstTimeSetup": false,
     "PublicKey": "AAAA...=",
     "mlkem_fingerprint": "BBBB...=",
     "sync_epoch": 142,
     "peer_count": 24,
     "pq_psk_peers": 24,
     "lease_expired": false,
     "lease_expires_at_unix": 1778000000,
     "coord_connected": true
   }
   ```
   Verify that:
   - `coord_connected` is **`true`**
   - `lease_expired` is **`false`**
   - `sync_epoch` is non-zero and `peer_count` lists active peers
   - `pq_psk_peers` climbs as your Endpoint completes automatic ML-KEM-1024 PSK handshakes (`pqdaemon`, UDP `51821`) with remote peers!

---

## 5. Connecting Your Retro Computers

Your Endpoint's `10.253.x.x` address is for **Endpoint management only** and does not route retro client traffic. Every vintage host—including client-only machines like a Windows 98 PC or DOS box—needs its own overlay IP from **`10.128.0.0/10`** mapped 1:1 to a static IP on your local LAN.

### Step 1: Give Your Vintage Computer a Static LAN IP & Route
Configure your retro computer (VAX, Amiga, Classic Mac, Windows 95/98, DOS/mTCP, Sun SPARC, etc.) with:
- A **static local LAN IP** (e.g., `192.168.1.35`, outside your home router's DHCP pool).
- **Default Gateway** set to your Raspberry Pi Endpoint's LAN IP (or add static routes on your home router/vintage host for `10.128.0.0/10`, `10.253.0.0/16`, and `10.254.0.0/16` via the Pi's LAN IP).
- **DNS Server** set to **`10.254.254.253`** (or your Endpoint's LAN IP if running local caching DNS).

### Step 2: Request a Client Overlay IP (`10.128.0.0/10`) & Map 1:1 NAT
1. Open **`http://rcn.local/ip`**.
2. Request a new dynamic client overlay IP (allocated from **`10.128.0.0/10`**, e.g., `10.128.0.15`, up to your quota of 16 IPs).
3. Map that overlay client IP 1:1 to your retro computer's static LAN IP (e.g., `10.128.0.15 ↔ 192.168.1.35`).
   - *(Power-user CLI equivalent via `/api/v1/nat`, which atomically updates kernel `nftables` table `rcn_nat` and persists to SQLite:)*
     ```bash
     curl -s -X POST http://rcn.local/api/v1/nat \
       -H 'Content-Type: application/json' \
       -d '[{"overlay_client_ip":"10.128.0.15","local_lan_ip":"192.168.1.35"}]'
     ```

> **How IP Lifetimes (TTLs) Work:** Client overlay IPs are leased rather than permanent. Every new IP starts in a **2-day** TTL bucket. While your vintage machine exchanges at least 1 packet and responds to at least 50% of daily pings from your Endpoint, its TTL automatically grows through **`2 → 7 → 20 → 54 → 148 → 365` days**. Make sure your vintage machine answers ICMP echo (`ping`)!

> **Vintage Protocol Tip (FTP / IRC):** 1:1 NAT handles Telnet, Gopher, HTTP/1.0, NNTP, SMTP, SSH, and **Passive FTP (`PASV`)** seamlessly. If an older FTP client defaults to Active mode (`PORT`), switch it to Passive mode (`PASV`) so it does not advertise its private LAN IP inside the FTP control stream.

### Step 3: Add Hostnames on `/dns`
1. Open **`http://rcn.local/dns`** to view your delegated zone (`<user>.user.i.retrocomp.network`) and the fixed internal service addresses (`10.254.254.253` DNS, `10.254.254.254` RPC).
2. Add `A` records mapping each vintage host name to its `10.128.x.x` client IP (for example, `vax1.alice.user.i.retrocomp.network → 10.128.0.15`).
3. With search domains `$USER.user.i.retrocomp.network`, `user.i.retrocomp.network` and `ndots:2`, you can reach other subscribers' machines using short names like `telnet crystaldragon.jtgans`!

### Step 4: Serial-Only Vintage Computers (TCPSER)
Have a Commodore 64, Apple II, Atari 800, TRS-80, Kaypro, or VT100 with only an RS-232 / TTL serial port and no Ethernet card?
1. Connect a USB-to-RS232 (or level-shifted TTL) adapter from your vintage machine to your Raspberry Pi Endpoint (or a dedicated local bridge host with a mapped `10.128.x.x` IP).
2. Run **TCPSER** to emulate a Hayes-compatible AT modem bridging the serial port to TCP/Telnet over RCN:
   - Outbound: dial any RCN BBS using `ATDTbbs.friend.user.i.retrocomp.network:23` (or its `10.128.x.x` IP).
   - Inbound: expose a vintage BBS running on your 8-bit system by binding TCPSER's listen port (e.g., TCP `6400` or `23`) to your mapped `10.128.x.x` overlay IP.

> **Security Reminder:** Vintage protocols inside RCN (Telnet, FTP, IRC, BBS logins) are **unencrypted plaintext**. Never reuse real-world passwords or send private/sensitive data over RCN.

---

## 6. Troubleshooting & NOC Support

### Lease Expired (`lease_expired: true` on `/api/v1/status`)
RCN Endpoints enforce a **fail-closed 24-hour key-table lease** to guarantee revoked keys are ejected promptly. If `lease_expired` becomes `true`, all remote peers are paused until a fresh signed `KeyTable` is fetched:
- **Check Internet / Firewall**: Ensure outbound TCP `9443` to `coord.retrocomp.network` is not blocked by your ISP or router.
- **Check Raspberry Pi Clock (NTP)**: Raspberry Pis lack a battery-backed hardware RTC. If the Pi's clock is wildly ahead or behind after a power outage, signature lease validation will fail. Ensure outbound UDP `123` (NTP) is permitted so `chronyd`/`ntpd` syncs UTC time on boot, then wait ~30 seconds for `WatchKeyTable` to reconnect.

### Cannot Reach a Peer Directly (Symmetric NAT / CGNAT)
If your ISP uses Carrier-Grade NAT (CGNAT) or a symmetric NAT router, direct UDP hole punching (`DirectP2P`) may fail between two symmetric-NAT peers:
- Verify outbound **UDP `3478`** (STUN) and **UDP `51820`** (WireGuard / blind relay) are allowed by your router.
- Your Endpoint automatically falls back to your regional **Blind Encrypted WireGuard Relay** (`relay-sjc.retrocomp.network:51820`). Your traffic remains end-to-end encrypted with WireGuard + ML-KEM-1024 PSK; the relay cannot decrypt your packets.

### PQ PSK Count Lower Than Peer Count (`pq_psk_peers < peer_count`)
- Ensure **UDP `51821`** is reachable for live peer-to-peer ML-KEM-1024 PSK rotation (`pqdaemon`).
- Note that legacy peers that have not yet enrolled an Option A ML-KEM commitment still communicate over classical WireGuard until upgraded.

### Endpoint Offline for > 30 Days (Neglect Suspension)
If your Raspberry Pi has been powered off or unreachable for **30 consecutive days**, the NOC automatically removes your Endpoint's key from the active mesh and releases its `10.128.0.0/10` client IPs:
1. Locate your physical welcome letter containing your **20-word recovery passphrase**.
2. Contact the Retrocomp Networks NOC over **PhreakNet** (voice line listed on your welcome letter).
3. Authenticate verbally with your **20-word passphrase** (the NOC will *never* ask for a computer password).
4. Generate a fresh Endpoint keypair as directed by the NOC operator to be re-enrolled.

### General Questions & Contact
- Email: **`contact@retrocomp.network`**
- Never email your 20-word passphrase or private keys—only use the passphrase over voice with a NOC operator.
