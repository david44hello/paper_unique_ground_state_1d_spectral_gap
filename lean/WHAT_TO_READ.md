# What to read

The proofs are checked by Lean. What a reader has to judge is whether the definitions and the statements say what the paper says. `RegistryChallenge.lean` holds both in one file that imports Mathlib only, with open proofs. `lake comparator` checks that the library proves exactly these statements.

## The definitions

They are in `UniqueGroundState1DSpectralGap/Paper/Definitions.lean`, in this order. Numbers in parentheses are the equations of the paper.

1. **Chains and rings.** A chain is a number `d ≥ 2` of levels, a range `r ≥ 1` and a self-adjoint matrix `p` on `r` sites. An on-site symmetry `g` is any unitary matrix of one site that preserves `p`. `ringHamiltonian` is the ring of `n` sites with the twist `g` at the bond between the last and the first site. `ringGap` is the difference of its two lowest eigenvalues, counted with multiplicity.
2. **States of the infinite line and their gap.** A state gives a positive normalized functional on every finite window, compatible with larger windows. A ground state has `ω(X* [H, X]) ≥ 0` for all local `X`. `HasUniqueGroundState` compares with all states, translation invariant or not. `bulkGap` is the infimum (1).
3. **The Hamiltonian of a ground state in its cyclic representation,** as a self-adjoint operator with a domain, its spectrum, and the meaning of "gapped" in the theorem of Ukai.
4. **Rings with a product vacuum,** the setting of Theorem 4.1, with the constant (5).
5. **The certificates** of Section 5: a periodic circuit with algebraic entries, the block length `b`, the edge matrix `a`, the matrices `a'`, `z`, `V_*`, `j`, and the two tests (10) and (11) on a window of `m` blocks.
6. **Programs.** A name of the interaction is a table of rational boxes for every precision. `tablesRead` is all that a procedure has seen at stage `t`. Then the codes of rational numbers, boxes and tables, and first-order sentences about real numbers.
7. **The spin-one Heisenberg chain and the Ising chain.**
8. **The theorems of others:** `TarskiTheorem`, `UkaiTheorem`, `LiZouTheorem` with its two parts `IsDisentangler` and `HasTruncatedCircuits`, and `OpenAITheorem`.

## The theorems

All are in `UniqueGroundState1DSpectralGap/Paper/Statements.lean`.

| Paper | Lean | Theorems of others used |
|---|---|---|
| Theorem 1.1, conditions (1) to (4) | `theorem_1_1_equivalence` | Ukai, Li and Zou |
| Theorem 1.1, a certificate at `h` | `theorem_1_1_certificate` | Ukai, Li and Zou |
| Theorem 1.1, certificates are semidecidable | `theorem_1_1_semidecidable` | Tarski |
| Section 1, recognition in finite time | `theorem_1_1_recognition` | Ukai, Li and Zou, Tarski |
| Abstract and Section 6, lower bounds | `theorem_1_1_lower_bounds` | Ukai, Li and Zou, Tarski |
| Theorem 1.1, the gap is computable | `theorem_1_1_gap`, `theorem_1_1_gap_program` | Ukai, Li and Zou, Tarski |
| Theorem 1.1, the threshold, and Theorem 7.1 | `theorem_7_1`, `theorem_7_1_program` | Ukai, Li and Zou, Tarski |
| Proposition 2.1 | `proposition_2_1` | Li and Zou |
| Theorem 3.1 | `theorem_3_1_positive_gap` | Ukai |
| Theorem 3.1 for gap zero | `theorem_3_1_zero_gap` | none |
| The operator `K` of Theorem 3.1 | `theorem_3_1_spectrum` | none |
| Theorem 4.1 | `theorem_4_1` | none |
| Proposition 5.1 | `proposition_5_1` | Li and Zou |
| Theorem 5.2 | `theorem_5_2` | Ukai, Li and Zou |
| Section 6, the promise problem | `section_6_promise` | Ukai, Li and Zou, Tarski |
| Section 8 | `section_8_heisenberg` | all four |
| Section 8, spin rotations | `section_8_rotations` | none |
| Section 1, Xu et al. and Ising | `section_1_xu`, `section_1_ising` | none |

## How the proofs go

Lean proves the printed statements. In several places it takes a shorter way than version 4 of the paper.

- **Proposition 2.1** (`Uniqueness/`). The proof stays on finite rings. A ground state of the line, restricted to a long interval, is paired with the ground vector of the ring and moved with the unitary of Li and Zou. The energy bound leaves few defects in some shell around the centre. Replacing the inside of the shell by the vacuum shows that the state is close to the vacuum near the centre. So two ground states agree on every window. The normal states and the vacuum representation of Appendix A in version 4 are not needed. The case `b > 1` follows by taking `b` sites as one.
- **Theorem 3.1** (`Joining/`, `Generator/`). Polynomials in the commutator with `H`, which approximate a cut-off of the energy with an exponential weight, show that the ground state is pure and that the local vectors are a core of `K`. The bounded entropies of Ukai give a local operator that swaps two copies at a cut with small error. It joins a ring and the line, as in Section 3 of version 4 of the paper.
- **Theorem 4.1** (`Proofs/Sec4_*`) follows the paper: a filter function, bounds for the spread of local operators, and a differential inequality along the path `G + s V`.
- **Section 5** (`Proofs/Sec5_*`, `Threshold/Circuits.lean`). Soundness adds the window inequality over all translates of the window. Completeness takes the circuits of Li and Zou at a large scale and rounds their entries to algebraic numbers.
- **Sections 6 and 7** (`Proofs/RCF_*`, `Proofs/Sec6_*`, `Proofs/Sec7_*`, `Threshold/`). Each test is written as a sentence about real numbers, and the codes of these sentences are computable functions of the tables. The lower test of Section 7 compares two long rings with each other, where version 4 of the paper compares a ring with the line.
- **Section 8** combines Proposition 2.1 for `b = 2` with Theorems 3.1, 1.1 and 7.1.

## Points where Lean says it differently

- **"liminf > 0"** in conditions (2) and (3) of Theorem 1.1 is written as: there is a number `δ > 0` such that all long rings have a first spacing of at least `δ`.
- **The Hamiltonian `K`.** Version 4 of the paper defines it by the time evolution, `e^{itK} X Ω = τ_t(X) Ω`. Lean defines it as a self-adjoint operator with `K X Ω = [H, X] Ω`. For the only ground state of a chain the local vectors are a core (`local_vectors_core` in `Generator/Main.lean`), so there is only one such operator. The time evolution is not formalized.
- **The gap in Theorem 3.1.** The paper takes the bottom of the spectrum of `K` on the vectors orthogonal to `Ω`. Lean uses the infimum (1) in all theorems. For `γ > 0`, part (d) of `theorem_3_1_positive_gap` and `hamiltonian_gap` in `Generator/Main.lean` connect the two. If the infimum (1) is `0`, the bottom of that spectrum is `0` too, because `ω(X* [H, X])` is the value of the quadratic form of `K` at `X Ω`. This short step is not stated in Lean.
- **The edge matrix `a`** of Section 5. Version 4 of the paper gives each conjugated term to the pair of blocks in which its support starts after the circuit. `computedEdgeMatrix` takes the `b` terms that start at the sites `S, …, S + b - 1`, where `S` is the sum of the longest gates. The two matrices can differ, but the sum of the translates over a ring is the same.
- **Short rings.** A term of the interaction needs `r` sites. On a ring of fewer sites the Hamiltonian is only a convention. The theorems speak about long rings.
- **Theorem of Li and Zou.** `IsDisentangler` and `HasTruncatedCircuits` hold for the same unitaries. Two numbers in `HasTruncatedCircuits` are not in the text of their Theorem V.1. The width `486 s` of the strip at the seam is in Step 2 of its proof. The bound for each gate and for the sum of the longest gates of the layers is not written there as such. It follows from the gate lengths in Step 1 with Lemmas V.3 and V.4, because the scales double.
- **Theorem of OpenAI.** Their gap is the distance to the next different energy, with a simple ground level. Together this is the first spacing with multiplicity.
- **Theorem of Tarski.** If a formula has free variables, the value `0` is put in for them.
- **Theorem 1.1** has its last part, the threshold for the convergence of the gaps of rings, in `theorem_7_1`.
