# A Unique Ground State Makes the 1D Quantum Spectral Gap Computable

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v5` (2026-12-24)  
**Permanent record:** https://mathpreprints.org/VLEDT.ULBUP  
**Preprint (Zenodo, v5):** https://doi.org/10.5281/zenodo.25582074  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25464408  
**Hexagon Math:** https://hexagonmath.org/2612.05411

## Abstract

We prove that the spectral gap of an infinite quantum spin chain is computable if the chain has exactly one ground state. For a translation-invariant chain of finite range with computable interaction, we compute this gap, the bulk gap, to any accuracy, with no promise that it is positive. Xu et al. gave convergent upper bounds for every chain and proved that no algorithm gives convergent lower bounds for every chain. We supply convergent lower bounds under uniqueness, through finite certificates that exist if and only if the ground state is unique and the gap is positive. We also prove that under uniqueness the gaps of periodic rings converge to the bulk gap, with a computable ring size for each accuracy. For the spin-one Heisenberg antiferromagnet, OpenAI proved a uniform gap on even rings. We prove that the infinite chain has only one ground state, translation invariant or not, and that odd rings have the same limiting gap.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_unique_ground_state_1d_spectral_gap/tree/v5/lean (checked with lake comparator using nanoda 0.4.32; registered on Palomar at https://palomar-registry.org/entry?id=PALOMAR-2026-12-24-000016&version=1 ). 20 of 35 checked statements are proved unconditionally (Theorem 3.1 for zero gap, the spectrum of K in Theorem 3.1, Theorem 4.1, the remarks of Section 1 on the gap of [15] and on the Ising chain, the spin rotations of Section 8, and 14 small lemmas that the definitions need), and 15 (seven statements for Theorem 1.1 with the lower bounds of Section 6, Proposition 2.1, Theorem 3.1 for positive gap, Proposition 5.1, Theorem 5.2, the promise problem of Section 6, two statements for Theorem 7.1, and the results of Section 8 on the spin-one chain) are proved from four cited theorems passed as theorem inputs (not formalized in Lean, and not custom Lean axioms): [13, Corollary 3.2 with Proposition 4.3], [7, Supplement, Theorems V.1 and VI.1] (where the Li–Zou input includes the linear bound on the sum of the largest gate lengths in each layer, derived in Appendix D from their construction, alongside the circuit constant from their proof of Theorem V.1), the decision procedure of [11], and, for Section 8 only, [10, Theorem 1.1]. In Lean the gap is the infimum (1) throughout, and K is the self-adjoint operator with KXΩ = [H, X]Ω for local X. That this operator generates the time evolution, and that for zero gap its spectrum on the complement of Ω begins at zero, is not stated in Lean.

## Contents

- `paper/unique_ground_state_1d_spectral_gap_v5.pdf`: the paper (v5, 25 pages).
- `paper/unique_ground_state_1d_spectral_gap_v5.tex`: its LaTeX source.
- `lean/`: the Lean 4 formalization.
- `SHA256SUMS`: checksums of the files.

Earlier versions remain available at their tags.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- The Lean 4 files and the documentation of this repository: Copyright (C) Dave Goel 2026–now. Apache License, Version 2.0.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_unique_ground_state_1d_spectral_gap/tree/main/timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_unique_ground_state_1d_spectral_gap/tree/main/timestamps/v1/SHA256SUMS.txt) (3 files: PDF, source archive) | RFC 3161 (DigiCert): `2026-12-20 21:43:09 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #980988** (`2026-12-20 23:05:57 UTC`)
- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_unique_ground_state_1d_spectral_gap/tree/main/timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](https://github.com/david44hello/paper_unique_ground_state_1d_spectral_gap/tree/main/timestamps/v2/SHA256SUMS.txt) (69 files: PDF, source archive, lean/, comparator/) | RFC 3161 (DigiCert): `2026-12-21 10:26:50 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981054** (`2026-12-21 11:26:44 UTC`)
- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_unique_ground_state_1d_spectral_gap/tree/main/timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](https://github.com/david44hello/paper_unique_ground_state_1d_spectral_gap/tree/main/timestamps/v3/SHA256SUMS.txt) (69 files: PDF, TeX source, source archive, lean/, comparator/) | RFC 3161 (DigiCert): `2026-12-22 06:48:08 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981148** (`2026-12-22 08:45:20 UTC`)
- **`v4`** — [`timestamps/v4/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_unique_ground_state_1d_spectral_gap/tree/main/timestamps/v4/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v4/SHA256SUMS.txt`](https://github.com/david44hello/paper_unique_ground_state_1d_spectral_gap/tree/main/timestamps/v4/SHA256SUMS.txt) (69 files: PDF, TeX source, source archive, lean/, comparator/) | RFC 3161 (DigiCert): `2026-12-22 09:50:21 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981157** (`2026-12-22 10:09:50 UTC`)
- **`v5`** — [`timestamps/v5/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_unique_ground_state_1d_spectral_gap/tree/main/timestamps/v5/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v5/SHA256SUMS.txt`](https://github.com/david44hello/paper_unique_ground_state_1d_spectral_gap/tree/main/timestamps/v5/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-24 01:40:17 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981375** (`2026-12-24 01:48:52 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
