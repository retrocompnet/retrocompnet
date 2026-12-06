# Retrocomp Network (RCN) — Terms of Service & Acceptable Use Policy

**Effective Version:** v2.0  
**Operator:** Retrocomp Networks Foundation, Inc. ("Retrocomp Networks", "RCN", or "the Operator")  
**Network:** `retrocomp.network` ("the Network" or "RCN")  
**Contact:** `contact@retrocomp.network`  
**Harmonization:** This document completes page 14 of `design.pdf` and incorporates and governs alongside the signed physical **Subscriber Agreement** (including *Retrocomp Networks' Pact with You*).

By enrolling an Endpoint, signing the Subscriber Agreement, or connecting any device to the Network, you ("Subscriber" or "you") agree to be bound by these Terms of Service and Acceptable Use Policy ("ToS").

---

## 1. Eligibility & Human-Only Membership

1. **Natural Persons Only (Age 18+)**: Access to the Network is restricted exclusively to natural human beings who are at least **eighteen (18) years of age** and of sound mind.
2. **Mandatory In-Person Verification**: Every Subscriber must complete in-person enrollment with an authorized Retrocomp Networks NOC representative and present a valid **government-issued photo identification** to verify identity and age. There are no public or automated signup APIs.
3. **Minors Under Supervision**: Subscribers may not, through intentional action or inaction, permit minors under 18 years of age to participate on the Network without direct, close parental or legal-guardian supervision.
4. **Strict Prohibition of Bots & Autonomous AI/LLM Agents**:
   - You **must not** grant, bridge, proxy, or otherwise expose access to the Network—intentionally or unintentionally—to any autonomous software agent, bot, crawler, automated scanner, or AI/LLM agent (including, without limitation, OpenClaw or similar autonomous agent frameworks).
   - Obtaining credentials on behalf of, or "renting" your human identity to, any AI agent, bot operator, or unvetted third party is strictly prohibited and constitutes immediate grounds for permanent ban.
5. **No Subletting, Resale, or Proxy Bridging**: Your Endpoint credentials, management IP (`10.253.0.0/16`), client overlay IPs (`10.128.0.0/10`), and DNS subdomain (`<user>.user.i.retrocomp.network`) are strictly personal and non-transferable. You may not sublet, resell, share credentials with unvetted persons, or operate open proxies, exit nodes, or VPN gateways bridging unvetted third parties onto RCN.
6. **Accurate Contact Information**: You must keep Retrocomp Networks apprised of any changes to your legal name, mailing address, telephone number, or email address as soon as reasonably possible.

---

## 2. Acceptable Use & Prohibited Conduct

### 2.1 Permitted Use
The Network exists solely for **non-commercial, hobbyist, preservation, educational, and experimental retrocomputing purposes**—such as hosting and accessing vintage BBSes, Telnet/Gopher/HTTP/FTP/IRC/NNTP services, DECnet/TCP-IP experiments, vintage multiplayer games, and archival file transfers between enthusiasts' hardware.

### 2.2 Prohibited Conduct
You agree **not** to use the Network, or permit any device behind your Endpoint to be used, for any of the following (a non-exhaustive list):

1. **Commercial Use**: Operating any commercial service, paid hosting, advertising, cryptocurrency mining, or for-profit business over the Network.
2. **Denial of Service & Network Disruption**: Launching denial-of-service (DoS/DDoS) attacks, packet floods, amplification/reflection attacks, routing loops, or traffic patterns intended to overwhelm or degrade the Network, the coordination server, blind relays, or other Subscribers' vintage equipment.
3. **Unauthorized Access & Scanning**: Conducting unauthorized port scans, vulnerability sweeps, brute-force attacks, packet spoofing, or exploitation against any peer Endpoint, vintage host, or RCN infrastructure.
4. **Circumvention of Security & Management Controls**: Attempting to bypass, disable, tamper with, or forge `CRYPTO_SUITE_VERSION_V1` key-table verification, monotonic epoch checks, fail-closed lease expiration, Option A ML-KEM-1024 commitments, per-subscriber IP quotas, or `/metrics` health reporting.
5. **Unlawful Activity & Copyright Infringement**: Violating any applicable local, state, federal, or international law, including copyright, intellectual property, computer fraud, or contraband laws.
6. **Interference with Other Subscribers**: Reducing, restricting, blocking, impersonating, or harassing other Subscribers or interfering with their enjoyment of the Network.

---

## 3. No Expectation of Privacy & Operational Telemetry

1. **Underlay Encryption vs. Plaintext Vintage Protocols**:
   - While RCN encrypts overlay transit across the public internet using WireGuard (`X25519` + pairwise `ML-KEM-1024` post-quantum `PresharedKey` rotation)—including when traversing optional blind encrypted relays—**the vintage protocols carried inside the overlay (such as Telnet, FTP, HTTP/1.0, Gopher, IRC, POP3, and BBS doors) transmit usernames, passwords, and payloads in the clear**.
   - **You have NO expectation of privacy with respect to data transmitted over the Network.** Never transmit sensitive personal, financial, medical, or confidential material, and never reuse passwords from modern accounts on any vintage machine connected to RCN.
2. **Operational Monitoring**:
   - In accordance with the Subscriber Agreement, Retrocomp Networks collects minimal operational telemetry (such as Endpoint `/metrics` health gauges, sync epochs, peer/PSK counts, and abuse/traffic indicators) solely as needed to maintain, secure, and administer the Network.
   - Retrocomp Networks agrees to inspect traffic or operational logs only as necessary to maintain, troubleshoot, and protect the Network from abuse.
3. **Retrocomp Networks' Pact with You (Handling of Subscriber PII)**:
   - Your physical contact information (full name, mailing address, phone number, and 20-word recovery passphrase) is recorded on **physical paper** and stored securely in a **bank safe-deposit box**—**never stored digitally**, except that your **email address** is stored to send Network status updates, outage alerts, abuse notices, or disconnection notices, and your chosen **username** is used for internal DNS zone administration.
   - Retrocomp Networks will **never spam you** and will **never sell or share your contact information** (except where compelled by valid legal process).
   - Retrocomp Networks will **never ask you for any system password**. For voice support or account reinstatement over PhreakNet, NOC operators will verify your identity exclusively using your pre-arranged **20-word physical recovery passphrase**.

---

## 4. IP Allocations, Lease Semantics & 30-Day Neglect Policy

1. **No Property Rights in IP Addresses or Subdomains**: All assigned management IPs (`10.253.0.0/16`), dynamically allocated client overlay IPs (`10.128.0.0/10`), and delegated DNS subdomains (`<user>.user.i.retrocomp.network`) remain the property of Retrocomp Networks Foundation, Inc. and are provided solely as revocable leases.
2. **Per-Subscriber Quotas & Exponential TTL Reclamation**:
   - Dynamic client overlay IPs are subject to a per-subscriber allocation quota (default 16 addresses; higher allocations require NOC approval) and an exponential TTL lifecycle (`2 → 7 → 20 → 54 → 148 → 365` days) governed by periodic traffic and ping health checks.
   - Idle or unreachable client IPs demote automatically and are reclaimed back into the `10.128.0.0/10` pool once they fall below the 2-day bucket.
3. **30-Day Neglect Policy & Reinstatement**:
   - If an Endpoint remains unreachable (fails to respond to health checks / pings) for **thirty (30) consecutive days**, the NOC may remove the Endpoint's key from the active mesh and immediately release all associated `10.128.0.0/10` client overlay IPs.
   - To reinstate a neglect-suspended Endpoint, the Subscriber must contact the Retrocomp Networks NOC via **PhreakNet** (or designated NOC voice line), authenticate verbally using their **20-word recovery passphrase**, and enroll a newly generated Endpoint keypair.

---

## 5. Zero-Strike Enforcement, Termination & Data Destruction

1. **Privilege, Not a Right**: Participation on RCN is a privilege, not a right. Retrocomp Networks reserves the right to suspend or terminate access to the Network immediately, without prior notice and without oversight, for any violation of these ToS, the Subscriber Agreement, or any conduct threatening the stability or safety of the Network.
2. **Zero-Strike Blacklisting**: Violations of Section 1 or Section 2 trigger **immediate revocation** of your Endpoint's WireGuard public key (propagating immediately to connected peers and enforced network-wide within the 24-hour fail-closed key-table lease window) and immediate release of all allocated client IPs.
3. **Falsified Identity — No Appeals**: If identity or age verification information provided during onboarding is found to have been falsified, access will be permanently terminated without notice and **with no appeals process**.
4. **Notification Cascade**: Following an abuse disconnection, a NOC administrator will notify the Subscriber using their recorded contact details in the following order: **(1) telephone call**, **(2) email**, and **(3) physical postal mail**, stating the reason for disconnection and whether reprieve may be considered.
5. **Voluntary Termination & Paper Shredding**:
   - You may terminate your subscription at any time by notifying the NOC (via PhreakNet with your 20-word passphrase or via `contact@retrocomp.network`).
   - Upon voluntary termination or permanent disconnection, Retrocomp Networks will **physically shred** the sole paper copy of your contact information from the safe-deposit box and remove your email address from the subscriber mailing list.
   - *Cryptographic Integrity Exception*: For security against replay and key-reuse attacks, your retired WireGuard public key bytes remain permanently recorded in the anonymous append-only cryptographic revocation ledger (`revoked_keys` / `ever_keys`), which contains no personal identifying information.

---

## 6. Disclaimers, Indemnification & Limitation of Liability

1. **"AS IS" Service**: The Network, `rcn-os`, Endpoint software, coordination servers, DNS, and blind relays are provided on an **"AS IS"** and **"AS AVAILABLE"** basis without warranties of any kind, express or implied, including uptime, fitness for a particular purpose, or protection against compromise of vintage operating systems.
2. **Indemnification**: As affirmed in your signed Subscriber Agreement, you understand that the Network interconnects disparate private networks and vintage systems across the internet and that failures or security incidents can occur. You agree to **indemnify, defend, and hold harmless** Retrocomp Networks Foundation, Inc., its officers, directors, and volunteer NOC operators from and against any claims, damages, liabilities, or data loss arising out of or connected with your use of the Network or any breach of these ToS.
3. **Limitation of Liability**: To the maximum extent permitted by law, Retrocomp Networks Foundation, Inc. and its volunteers shall not be liable for any indirect, incidental, special, consequential, or punitive damages, or any loss of data, vintage hardware, software, or connectivity arising from use of—or inability to use—the Network.

---

## 7. Amendments & Severability

1. **Amendments**: Retrocomp Networks Foundation, Inc. may update these Terms of Service from time to time to reflect operational, technical, or legal requirements. Material changes will be announced via the subscriber status mailing list at least fourteen (14) days prior to taking effect (except urgent security updates, which may take effect immediately). Continued use of the Network after the effective date constitutes acceptance of the revised ToS.
2. **Severability**: If any provision of these ToS is held invalid or unenforceable, the remaining provisions shall remain in full force and effect.
