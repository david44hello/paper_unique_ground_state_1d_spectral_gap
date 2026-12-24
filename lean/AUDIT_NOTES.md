# Notes on the audit

- `AUDIT.md` is written by `python3 scripts/audit.py --markdown` from Lean's own axiom reports. Every theorem of `CLAIM_MAP.tsv` depends on `propext`, `Classical.choice` and `Quot.sound` only.
- **The theorems of others are hypotheses.** An axiom report does not show them. `CLAIM_MAP.tsv` says for every theorem which ones it has.
- **Values that Lean fills in.** In Lean a division by zero is 0, and so is the infimum of an empty set of real numbers. The table says for the main places why this does not change a meaning.

| Value | Where | Why it is a real value |
|---|---|---|
| `bulkGap` | all theorems about the line | The set in the infimum is not empty, because `d ≥ 2`: `bulkGap_set_nonempty` in `Proofs/GapSet.lean`. For a ground state it is bounded from below by 0: `bulkGap_set_bddBelow`. |
| `xuSupGap` | `section_1_xu` | With exactly one ground state the set has one element. |
| `ringGroundEnergy`, `ringSecondEnergy` | all theorems about rings | The matrix has at least two rows, so both indices exist. |
| `ringHamiltonian` for `n < r` | none | The theorems speak about long rings. Every bound for "all `n ≥ N₀`" can be raised above `r`. |
| `Metric.infDist` | `theorem_3_1_positive_gap` | Both spectra contain 0, so they are not empty. |
| `vnEntropy` | `UkaiTheorem` | `0 log 0` is 0, as usual. |
| Fractions | `theorem_1_1_gap`, `theorem_1_1_lower_bounds` and others | The theorems say that the denominators are positive. |
| `C(M, h)`, `h/g`, `2M/m` | Theorem 4.1, certificates | `h`, `g` and `m` are positive there. |

- **Not formalized:** the comparison with the literature, the figures, Section 9 and the time evolution. The lemmas of the appendices are not stated one by one. Where a proof takes another way, they are not needed.
