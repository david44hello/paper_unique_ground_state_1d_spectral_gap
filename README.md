# A Unique Ground State Makes the 1D Quantum Spectral Gap Computable

**Author:** Dave Goel ([ORCID: 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))
**Release:** `v4` (December 22, 2026, 09:50 UTC). Footnote 2 corrected to name the steps argued in this paper that Lean does not check; problem lists named in Section 1. Theorems, proofs, and Lean 4 code unchanged. First version December 20, 2026, 21:43 UTC.
**Preprint:** [Zenodo (`v4`): 10.5281/zenodo.25520790](https://doi.org/10.5281/zenodo.25520790) · [Latest version (Zenodo): 10.5281/zenodo.25464408](https://doi.org/10.5281/zenodo.25464408) · [MathPreprints: VLEDT.ULBUP](https://mathpreprints.org/VLEDT.ULBUP) · [Hexagon: 2612.05411](https://hexagonmath.org/2612.05411)
**GitHub release tag:** [`v4`](https://github.com/david44hello/paper_unique_ground_state_1d_spectral_gap/tree/v4) · **Cryptographic timestamp proofs:** [`timestamps/` on `main`](https://github.com/david44hello/paper_unique_ground_state_1d_spectral_gap/tree/main/timestamps)

[Read the `v4` paper](unique_ground_state_1d_spectral_gap_v4.pdf) · [`v4` LaTeX source](unique_ground_state_1d_spectral_gap_v4.tex)

## Abstract

We prove that the spectral gap of an infinite quantum spin chain is computable if the chain has exactly one ground state. For a translation-invariant chain of finite range with computable interaction, we compute this gap, the bulk gap, to any accuracy, with no promise that it is positive. Xu et al. gave convergent upper bounds for every chain and proved that no algorithm gives convergent lower bounds for every chain. We supply convergent lower bounds under uniqueness, through finite certificates that exist if and only if the ground state is unique and the gap is positive. We also prove that under uniqueness the gaps of periodic rings converge to the bulk gap, with a computable ring size for each accuracy. For the spin-one Heisenberg antiferromagnet, OpenAI proved a uniform gap on even rings. We prove that the infinite chain has only one ground state, translation invariant or not, and that odd rings have the same limiting gap.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_unique_ground_state_1d_spectral_gap/tree/v4/lean (checked with `lake comparator` using `nanoda` 0.4.32). 4 of 17 checked statements are proved unconditionally (Theorem 3.1 for zero gap, Theorem 4.1, the Section 5 identity between the first spacings of a ring and of its blocked double, and the Section 1 comparison with the gap of Xu and coauthors, with two example chains), and 13 (four statements for Theorem 1.1 covering the equivalence, the threshold, semidecidability, and computation of the gap, the Section 6 promise decision, Proposition 2.1, Theorem 3.1 for positive gap, Proposition 5.1, Theorem 5.2, Theorem 7.1, the Section 8 results on the spin-one chain, and two statements that derive inputs of the others) are proved from explicit hypotheses, namely direct inputs for the main statements (the coordinates of Li–Zou with the limit state ω of Section 2, its gap and defect bound, and the step that a ground state with finitely many expected defects equals ω, the truncated and rounded circuits of Li–Zou with the window estimates of Section 5, the factorization of Ukai with the entropy comparison of Lemma B.2, the Section 3 comparison of rings with the line, a decision procedure for real closed fields (Tarski–Seidenberg) with the correctness of the searches in Sections 6 and 7, and the OpenAI theorem on even rings for the spin-one chain) and, for the two deriving statements, narrower inputs from Li–Zou (including the block width chosen in Section 5), Ukai, and Matsui, computability of the decision procedure, standard theorems (exponential clustering, subadditivity and data processing for quantum entropy, uniqueness of cyclic representations, the spectral characterization of ground states, the Kaplansky density theorem, norm completeness of normal states, Stone's theorem, the spectral theorem, and existence of infinite-volume dynamics), and steps argued in this paper (the limit state, its subsequence, simple vacuum, and irreducible representation in Section 2 and Appendix A, the reversed circuits with their length bounds in Appendix D, irreducibility, translation invariance, and the factorization of distant correlations in Lemma B.1, the conditions for Ukai's theorem and on-site symmetries on half-chains in Lemma B.2, the local core in Lemma B.3, perturbed dynamics in Lemma B.4, and the insertion of a ring in Lemma B.7), all passed as theorem inputs (not formalized in Lean, and not custom Lean axioms).

## Contents

- `unique_ground_state_1d_spectral_gap_v4.pdf` — Preprint PDF (`v4`, 25 pages; MD5 `00388cf485225237407347e27414a419`)
- `unique_ground_state_1d_spectral_gap_v4.tex` — Complete standalone LaTeX source (`v4`; MD5 `ab7a787347bec553672a8dc33aac443e`)
- `lean/` — Lean 4 (`v4.35.0`) formalization (`17` compared statements: `4` unconditional, `13` from explicit theorem inputs)
- `comparator/` — Sandboxed `lake comparator` challenge (`Challenge.lean`), configuration (`comparator.json`), and guide (`nanoda 0.4.32`)
- `SHA256SUMS` — SHA-256 checksums for the `v4` release files (excluding `timestamps/`)

See [`lean/README.md`](lean/README.md) and [`comparator/README.md`](comparator/README.md) for instructions and statement cross-references.

## License

- Manuscript (`unique_ground_state_1d_spectral_gap_v4.pdf`, `unique_ground_state_1d_spectral_gap_v4.tex`, and earlier `v1`, `v2`, and `v3` manuscript files): Copyright (C) Dave Goel 2026–present. All rights reserved.
- Lean 4 formalization companion, comparator configuration, and repository documentation (`lean/`, `comparator/`, and root documentation): Copyright (C) Dave Goel 2026–present. Licensed under the Apache License, Version 2.0; see [`LICENSE`](LICENSE).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_unique_ground_state_1d_spectral_gap/tree/main/timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_unique_ground_state_1d_spectral_gap/tree/main/timestamps/v1/SHA256SUMS.txt) (3 files: PDF, source archive) | RFC 3161 (DigiCert): `2026-12-20 21:43:09 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #980988** (`2026-12-20 23:05:57 UTC`)
- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_unique_ground_state_1d_spectral_gap/tree/main/timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](https://github.com/david44hello/paper_unique_ground_state_1d_spectral_gap/tree/main/timestamps/v2/SHA256SUMS.txt) (69 files: PDF, source archive, lean/, comparator/) | RFC 3161 (DigiCert): `2026-12-21 10:26:50 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981054** (`2026-12-21 11:26:44 UTC`)
- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_unique_ground_state_1d_spectral_gap/tree/main/timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](https://github.com/david44hello/paper_unique_ground_state_1d_spectral_gap/tree/main/timestamps/v3/SHA256SUMS.txt) (69 files: PDF, TeX source, source archive, lean/, comparator/) | RFC 3161 (DigiCert): `2026-12-22 06:48:08 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981148** (`2026-12-22 08:45:20 UTC`)
- **`v4`** — [`timestamps/v4/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_unique_ground_state_1d_spectral_gap/tree/main/timestamps/v4/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v4/SHA256SUMS.txt`](https://github.com/david44hello/paper_unique_ground_state_1d_spectral_gap/tree/main/timestamps/v4/SHA256SUMS.txt) (69 files: PDF, TeX source, source archive, lean/, comparator/) | RFC 3161 (DigiCert): `2026-12-22 09:50:21 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981157** (`2026-12-22 10:09:50 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
