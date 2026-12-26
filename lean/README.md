<!-- LIVE-LINKS-START -->
**Checked by three separate proof checkers: Lean 4, nanoda and con-ron. Statements compared with Comparator. Registered on Palomar: [PALOMAR-2026-12-24-000016](https://palomar-registry.org/entry?id=PALOMAR-2026-12-24-000016&version=1).**

All main theorems of the paper are proved, given four cited theorems from the literature and one short step of this paper's own proof (the linear bound on the sum of the largest gate lengths in each layer, derived in Appendix D from Li–Zou's construction and included in `LiZouTheorem`; inputs listed below; zero custom Lean axioms).

| Check | What it tells the reader | Result |
|---|---|---|
| Lean 4 | every step of the proofs is correct | passed |
| nanoda and con-ron | two other proof checkers, written independently, agree with Lean | passed |
| Comparator | the theorems that are proved are exactly the ones we state | passed |
| Palomar | a public registry of Lean proofs, which ran these checks again | registered December 24, 2026 |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_unique_ground_state_1d_spectral_gap/
<!-- LIVE-LINKS-END -->

# Lean 4 formalization: A Unique Ground State Makes the 1D Quantum Spectral Gap Computable

Theorem numbers as in version 4 of the paper.

This folder proves all theorems of the paper, given four cited results listed below (with the Li–Zou input including the linear bound on the sum of the largest gate lengths in each layer, derived in Appendix D from their construction): Theorems 1.1, 3.1, 4.1, 5.2 and 7.1, Propositions 2.1 and 5.1, the promise problem of Section 6, the results on the spin-one Heisenberg chain in Section 8, and the two remarks of Section 1 on the gap of Xu et al. and on the Ising chain. The paper's link is on the front page of this repository.

- **What is assumed.** Lean assumes four cited results as visible hypotheses (not declared as axioms). The Li–Zou input (`LiZouTheorem`) includes the linear bound on the sum of the largest gate lengths in each layer, derived in Appendix D from their construction, together with the circuit constant from the proof of their Theorem V.1 (see [WHAT_TO_READ.md](WHAT_TO_READ.md)):

  | Hypothesis | Source |
  |---|---|
  | `UkaiTheorem` | A. Ukai, J. Math. Phys. 66 (2025), 081902, arXiv:2407.12324v1, Corollary 3.2 with Proposition 4.3: bounded entropies in a pure gapped ground state |
  | `LiZouTheorem` | K. Li and L. Zou, preprint arXiv:2611.06528v1, Supplement, Theorems V.1 and VI.1: the unitaries that turn doubled ring ground states into product states, and their finite circuits (including the linear bound on the sum of the largest gate lengths in each layer, derived in Appendix D from their construction) |
  | `TarskiTheorem` | A. Tarski, 1951: a computable function decides first-order sentences about real numbers |
  | `OpenAITheorem` | OpenAI, preprint of September 24, 2026, Theorem 1.1: the gap of the spin-one chain on even rings. Only Section 8 uses it |

- **What is proved.** Every remaining step beyond those four inputs (including the Appendix D gate-length sum bundled in `LiZouTheorem`), with Lean's three standard axioms only. Theorem 4.1, Theorem 3.1 for gap zero, the identification of the spectrum in Theorem 3.1 and the remarks of Section 1 have no hypothesis of this kind. The claim map says for each theorem which ones it has.
- **"Computable" is Mathlib's notion.** The procedures are computable functions (`Computable`, `Partrec`), fixed before the chain. They get the entries of the interaction as rational boxes of any precision, or as a program that prints these boxes.
- **The objects are the real ones.** States of the infinite chain are compatible families of states on all finite windows, and no translation invariance is asked. The gap is the infimum of equation (1) of the paper. If there is exactly one ground state, its Hamiltonian is a self-adjoint operator on the space of its cyclic representation, and it is proved that it exists and what its spectrum is.
- **Not formalized:** the comparison with the literature, the figures, the open questions of Section 9 and the time evolution. The lemmas of the appendices are not stated one by one. Where a proof takes another way, they are not needed.

Start with [WHAT_TO_READ.md](WHAT_TO_READ.md). `CLAIM_MAP.tsv` lists the results with their Lean theorems. The one file with open proofs is `RegistryChallenge.lean`. It states the theorems for an independent check with `lake comparator`.

## How to verify

Install Lean 4 with `elan` and run, in this folder:

```bash
./scripts/check.sh
lake comparator --config comparator.json
```

The script scans the sources, builds the library, the challenge and the solution, and compares the axiom reports with `AUDIT.md`. It ends with `PASS Build, source scan and mapped declaration audit.` The comparator checks that the library proves exactly the statements of `RegistryChallenge.lean`. It ends with `Your solution is okay!`

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `../LICENSE`.
