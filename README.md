# A Unique Ground State Makes the 1D Quantum Spectral Gap Computable

**Author:** Dave Goel ([ORCID: 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Release:** `v2` (December 21, 2026 — Zenodo draft reserved 2026-12-21, 10:11 UTC; adds Lean 4 formalization, mathematics unchanged since `v1`; first version December 20, 2026, 21:43 UTC)  
**Preprint:** [Zenodo (`v2`): 10.5281/zenodo.25483499](https://doi.org/10.5281/zenodo.25483499) · [Latest version (Zenodo): 10.5281/zenodo.25464408](https://doi.org/10.5281/zenodo.25464408)  
**GitHub release tag:** [`v2`](https://github.com/david44hello/paper_unique_ground_state_1d_spectral_gap/tree/v2) · **Cryptographic timestamp proofs:** [`timestamps/` on `main`](https://github.com/david44hello/paper_unique_ground_state_1d_spectral_gap/tree/main/timestamps)

[Read the `v2` paper](unique_ground_state_1d_spectral_gap_v2.pdf) · [`v2` LaTeX source](unique_ground_state_1d_spectral_gap_v2.tex)

## Abstract

We give a convergent hierarchy of finite certificates for spectral gap lower bounds in every translation-invariant finite-range quantum spin chain with a unique infinite-volume ground state. From computable interaction matrices one can compute the bulk gap to any prescribed accuracy, without a positive gap promise or a description of the ground state. Without any promise the certificates recognize exactly the chains with a unique gapped ground state on the line. These are precisely the chains with a simple ground level and a uniform gap on all sufficiently large periodic rings. Under uniqueness the ring gaps converge to the bulk gap with a computable size threshold uniform over on-site symmetry twists. At positive gap we also prove convergence of the excitation spectra on bounded energy scales. The uniqueness hypothesis distinguishes this result from the undecidability of the general bulk spectral gap. The proof reconnects an infinite line and a ring and constructs locally verifiable energy inequalities on two copies. For the spin-one Heisenberg antiferromagnet we obtain unrestricted ground-state uniqueness and convergence to the same positive gap on even and odd rings. These results are verified in Lean.

## Lean 4 Verification Scope

These results are verified in Lean 4 (`v4.35.0`, Mathlib `v4.35.0`) given the stated hypotheses, checked with `lake comparator` using `nanoda 0.4.32` ([`lean/`](https://github.com/david44hello/paper_unique_ground_state_1d_spectral_gap/tree/v2/lean), `17` compared statements):
- **4 of 17** checked statements are proved unconditionally (Theorem 3.1 zero-gap uniform convergence, Theorem 4.1 effective perturbation stability, Section 5 periodic circuit doubling, and Section 1 Xu et al. contrast and non-vacuity).
- **13 of 17** checked statements (Theorem 1.1 equivalence, Theorem 1.1 threshold certificate equivalence, Theorem 1.1 semidecision, Theorem 1.1 gap computation, Section 6 promise decision, Proposition 2.1, Theorem 3.1 positive-gap convergence, Proposition 5.1, Theorem 5.2, Theorem 7.1 effective size threshold, Section 8 spin-one Heisenberg antiferromagnet, and Application Targets 1–2 discharging the background bundle and uniform RCF realization) are proved from explicit named hypotheses passed as theorem inputs rather than custom Lean axioms, specializing cited results of Li–Zou, Ukai, Watrous, Matsui, Ogata–Tasaki, Nachtergaele–Sims and Nachtergaele–Sims–Young, Pillet, Spiegel et al., Tarski–Seidenberg, and OpenAI Theorem 1.1 (with Section 3 proving the direct Ukai overlap bound and reconnecting directly from the Matsui split representation).

See [`lean/README.md`](lean/README.md), [`lean/CLAIM_MAP.tsv`](lean/CLAIM_MAP.tsv), and [`comparator/README.md`](comparator/README.md) for verification instructions and theorem-by-theorem cross-references.

## Contents

- `unique_ground_state_1d_spectral_gap_v2.pdf` — Preprint PDF (`v2`, 16 pages; MD5 `a617d7c9e3606cdcbdf16936ab388812`)
- `unique_ground_state_1d_spectral_gap_v2.tex` — Complete standalone LaTeX source (`v2`; MD5 `5d3187a56f776651145de2495f40cb96`)
- `lean/` — Lean 4 (`v4.35.0`) formalization (`17` compared statements: `4` unconditional + `13` from explicit named theorem inputs)
- `comparator/` — Sandboxed `lake comparator` challenge (`Challenge.lean`), configuration (`comparator.json`), and guide (`nanoda 0.4.32`)
- `SHA256SUMS` — SHA-256 checksums for the `v2` release files (excluding `timestamps/`)

## License

- Manuscript (`unique_ground_state_1d_spectral_gap_v2.pdf`, `unique_ground_state_1d_spectral_gap_v2.tex`, and earlier `v1` manuscript files): Copyright (C) Dave Goel 2026–present. All rights reserved.
- Lean 4 formalization companion, comparator configuration, and repository documentation (`lean/`, `comparator/`, and root documentation): Copyright (C) Dave Goel 2026–present. Licensed under the Apache License, Version 2.0; see [`LICENSE`](LICENSE).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](timestamps/v1/SHA256SUMS.txt) (3 files: PDF, source archive) | RFC 3161 (DigiCert): `2026-12-20 21:43:09 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #980988** (`2026-12-20 23:05:57 UTC`)
- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](timestamps/v2/SHA256SUMS.txt) (69 files: PDF, source archive, lean/, comparator/) | RFC 3161 (DigiCert): `2026-12-21 10:26:50 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981054** (`2026-12-21 11:26:44 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
