# Cryptographic Timestamp Proof — paper_j1-j2-heisenberg-neel-lro (v4)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_j1-j2-heisenberg-neel-lro (v4)`
- **Proof Package Generated:** `2026-12-24 03:42:24 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `7036511b1582245c33e5aec00b01cb60dc4c47fd90e525d84baa2fa8107396a3`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-24 03:42:18 UTC** (signed by DigiCert, serial `0xB8E469CE30FE7B136DB1B7B9E6ABA8C2`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-24 03:42 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `j1_j2_heisenberg_neel_lro_v4.pdf` | 619,381 | `8eeb6a28288c131202712b34516835689799b4ce3306d64f2a7dae9ce4510000` |
| `j1_j2_heisenberg_neel_lro_v4.tex` | 99,250 | `c997e01002ce1bf753806faa39d93ee985ba31ef63a7112cae83c114f739ba10` |
| `j1_j2_heisenberg_neel_lro_v4_source.zip` | 33,814 | `e7d2dba26ebc8faea2907fcd1a212b7989b4bbcd31ff9fe7bcc0c8985a06abf7` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `7036511b1582245c33e5aec00b01cb60dc4c47fd90e525d84baa2fa8107396a3`) at **`2026-12-24 03:42:18 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `j1_j2_heisenberg_neel_lro_v4.pdf.tsr` certifies `j1_j2_heisenberg_neel_lro_v4.pdf` (SHA-256 `8eeb6a28288c131202712b34516835689799b4ce3306d64f2a7dae9ce4510000`) at **`2026-12-24 03:42:18 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `7036511b1582245c33e5aec00b01cb60dc4c47fd90e525d84baa2fa8107396a3`) — **Pending Bitcoin confirmation — submitted 2026-12-24 03:42 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `j1_j2_heisenberg_neel_lro_v4.pdf.ots` certifies `j1_j2_heisenberg_neel_lro_v4.pdf` (SHA-256 `8eeb6a28288c131202712b34516835689799b4ce3306d64f2a7dae9ce4510000`) — **Pending Bitcoin confirmation — submitted 2026-12-24 03:42 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25586773
- **GitHub:** https://github.com/david44hello/paper_j1-j2-heisenberg-neel-lro/tree/v4
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25586773`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_j1-j2-heisenberg-neel-lro/tree/v4`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_j1-j2-heisenberg-neel-lro`): `unavailable` (Best-effort ping did not complete within 6s (URLError: <urlopen error timed out>))

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `j1_j2_heisenberg_neel_lro_v4.pdf` and `j1_j2_heisenberg_neel_lro_v4.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
