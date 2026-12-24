# Cryptographic Timestamp Proof — paper_unique_ground_state_1d_spectral_gap (v5)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_unique_ground_state_1d_spectral_gap (v5)`
- **Proof Package Generated:** `2026-12-24 01:40:23 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `e550d14f285c1e4d4b457541e78b6ac5e1a85069716e279d80d696723f7e5864`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-24 01:40:17 UTC** (signed by DigiCert, serial `0xFFF166F3587D272149C00B40F252988C`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-24 01:40 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `unique_ground_state_1d_spectral_gap_v5.pdf` | 697,473 | `85faf18e581b436e9c0cb1a33f22d9ea23c69c0970720a67e96e7329daf6e9e2` |
| `unique_ground_state_1d_spectral_gap_v5.tex` | 112,285 | `c498baed2427162ee0cbac03bacf71892d04ef9ab2d7db24c6b26d97b34c5407` |
| `unique_ground_state_1d_spectral_gap_v5_source.zip` | 37,565 | `6a57b7c5fa57d462850cac2b2b038700e8ccf92f10b3ea01f4270c1f683fbb5f` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `e550d14f285c1e4d4b457541e78b6ac5e1a85069716e279d80d696723f7e5864`) at **`2026-12-24 01:40:17 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `unique_ground_state_1d_spectral_gap_v5.pdf.tsr` certifies `unique_ground_state_1d_spectral_gap_v5.pdf` (SHA-256 `85faf18e581b436e9c0cb1a33f22d9ea23c69c0970720a67e96e7329daf6e9e2`) at **`2026-12-24 01:40:17 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `e550d14f285c1e4d4b457541e78b6ac5e1a85069716e279d80d696723f7e5864`) — **Pending Bitcoin confirmation — submitted 2026-12-24 01:40 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `unique_ground_state_1d_spectral_gap_v5.pdf.ots` certifies `unique_ground_state_1d_spectral_gap_v5.pdf` (SHA-256 `85faf18e581b436e9c0cb1a33f22d9ea23c69c0970720a67e96e7329daf6e9e2`) — **Pending Bitcoin confirmation — submitted 2026-12-24 01:40 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25582074
- **GitHub:** https://github.com/david44hello/paper_unique_ground_state_1d_spectral_gap/tree/v5
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25582074`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_unique_ground_state_1d_spectral_gap/tree/v5`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_unique_ground_state_1d_spectral_gap`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_unique_ground_state_1d_spectral_gap (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `unique_ground_state_1d_spectral_gap_v5.pdf` and `unique_ground_state_1d_spectral_gap_v5.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
