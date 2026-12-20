# Cryptographic Timestamp Proof — paper_unique_ground_state_1d_spectral_gap (v1)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_unique_ground_state_1d_spectral_gap (v1)`
- **Proof Package Generated:** `2026-12-20 21:43:12 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `9ee6edcaa73e0e0e5b15fe12c4d853aaa069c8de1ad75e4b4c5225e33a8e8970`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-20 21:43:09 UTC** (signed by DigiCert, serial `0xE46FDA955D68935448B4D27383968065`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-20 21:43 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `unique_ground_state_1d_spectral_gap_v1.pdf` | 537,570 | `ccd43428d118bcaa21195e0c98e95812a4b72317bccb42ad43e4445d0429640a` |
| `unique_ground_state_1d_spectral_gap.tex` | 65,142 | `836cfc41924ad05e71a6c1fa9457f4dd5deca77f485eabc3da416b0de18b51a8` |
| `unique_ground_state_1d_spectral_gap_v1_source.zip` | 24,588 | `638578db96ed552098e449a6537c218f439886897e18d8324f10840839cc6bc3` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `9ee6edcaa73e0e0e5b15fe12c4d853aaa069c8de1ad75e4b4c5225e33a8e8970`) at **`2026-12-20 21:43:09 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `unique_ground_state_1d_spectral_gap_v1.pdf.tsr` certifies `unique_ground_state_1d_spectral_gap_v1.pdf` (SHA-256 `ccd43428d118bcaa21195e0c98e95812a4b72317bccb42ad43e4445d0429640a`) at **`2026-12-20 21:43:09 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `9ee6edcaa73e0e0e5b15fe12c4d853aaa069c8de1ad75e4b4c5225e33a8e8970`) — **Pending Bitcoin confirmation — submitted 2026-12-20 21:43 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `unique_ground_state_1d_spectral_gap_v1.pdf.ots` certifies `unique_ground_state_1d_spectral_gap_v1.pdf` (SHA-256 `ccd43428d118bcaa21195e0c98e95812a4b72317bccb42ad43e4445d0429640a`) — **Pending Bitcoin confirmation — submitted 2026-12-20 21:43 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25464409
- **GitHub:** https://github.com/david44hello/paper_unique_ground_state_1d_spectral_gap/tree/v1
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25464409`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Wayback Machine** (`https://github.com/david44hello/paper_unique_ground_state_1d_spectral_gap/tree/v1`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Software Heritage** (`https://github.com/david44hello/paper_unique_ground_state_1d_spectral_gap`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_unique_ground_state_1d_spectral_gap (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `unique_ground_state_1d_spectral_gap_v1.pdf` and `unique_ground_state_1d_spectral_gap_v1.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
