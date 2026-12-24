# Kernel axiom audit

Lean reported dependencies for 35 distinct declarations in 35 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 0.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `UniqueGroundState1DSpectralGap.ProductFrameRing.H_isHermitian` | 30 | `Classical.choice`, `Quot.sound`, `propext` |
| `UniqueGroundState1DSpectralGap.block_dim_pos` | 33 | `propext` |
| `UniqueGroundState1DSpectralGap.card_sites_sub_one_lt` | 29 | `Classical.choice`, `Quot.sound`, `propext` |
| `UniqueGroundState1DSpectralGap.card_sites_sub_two_lt` | 28 | `Classical.choice`, `Quot.sound`, `propext` |
| `UniqueGroundState1DSpectralGap.classicalIsingP_isHermitian` | 36 | `Classical.choice`, `Quot.sound`, `propext` |
| `UniqueGroundState1DSpectralGap.meetingHam_bound` | 27 | `propext` |
| `UniqueGroundState1DSpectralGap.one_le_card_ringConfig` | 25 | `Classical.choice`, `Quot.sound`, `propext` |
| `UniqueGroundState1DSpectralGap.one_preserves` | 23 | `Classical.choice`, `Quot.sound`, `propext` |
| `UniqueGroundState1DSpectralGap.proposition_2_1` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `UniqueGroundState1DSpectralGap.proposition_5_1` | 14 | `Classical.choice`, `Quot.sound`, `propext` |
| `UniqueGroundState1DSpectralGap.ringHamiltonian_isHermitian` | 24 | `Classical.choice`, `Quot.sound`, `propext` |
| `UniqueGroundState1DSpectralGap.section_1_ising` | 22 | `Classical.choice`, `Quot.sound`, `propext` |
| `UniqueGroundState1DSpectralGap.section_1_xu` | 21 | `Classical.choice`, `Quot.sound`, `propext` |
| `UniqueGroundState1DSpectralGap.section_6_promise` | 16 | `Classical.choice`, `Quot.sound`, `propext` |
| `UniqueGroundState1DSpectralGap.section_8_heisenberg` | 19 | `Classical.choice`, `Quot.sound`, `propext` |
| `UniqueGroundState1DSpectralGap.section_8_rotations` | 20 | `Classical.choice`, `Quot.sound`, `propext` |
| `UniqueGroundState1DSpectralGap.spinOneHeisenbergP_isHermitian` | 35 | `Classical.choice`, `Quot.sound`, `propext` |
| `UniqueGroundState1DSpectralGap.stateDensityMatrix_isHermitian` | 26 | `Classical.choice`, `Quot.sound`, `propext` |
| `UniqueGroundState1DSpectralGap.theorem_1_1_certificate` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `UniqueGroundState1DSpectralGap.theorem_1_1_equivalence` | 2 | `Classical.choice`, `Quot.sound`, `propext` |
| `UniqueGroundState1DSpectralGap.theorem_1_1_gap` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
| `UniqueGroundState1DSpectralGap.theorem_1_1_gap_program` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `UniqueGroundState1DSpectralGap.theorem_1_1_lower_bounds` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
| `UniqueGroundState1DSpectralGap.theorem_1_1_recognition` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
| `UniqueGroundState1DSpectralGap.theorem_1_1_semidecidable` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
| `UniqueGroundState1DSpectralGap.theorem_3_1_positive_gap` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `UniqueGroundState1DSpectralGap.theorem_3_1_spectrum` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
| `UniqueGroundState1DSpectralGap.theorem_3_1_zero_gap` | 11 | `Classical.choice`, `Quot.sound`, `propext` |
| `UniqueGroundState1DSpectralGap.theorem_4_1` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
| `UniqueGroundState1DSpectralGap.theorem_5_2` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `UniqueGroundState1DSpectralGap.theorem_7_1` | 17 | `Classical.choice`, `Quot.sound`, `propext` |
| `UniqueGroundState1DSpectralGap.theorem_7_1_program` | 18 | `Classical.choice`, `Quot.sound`, `propext` |
| `UniqueGroundState1DSpectralGap.three_mul_b_pos` | 34 | `Classical.choice`, `Quot.sound`, `propext` |
| `UniqueGroundState1DSpectralGap.window_edge_bound` | 31 | `propext` |
| `UniqueGroundState1DSpectralGap.window_right_bound` | 32 | `propext` |
