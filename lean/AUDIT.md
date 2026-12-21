# Kernel axiom audit

Lean reported dependencies for 17 distinct declarations in 17 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 0.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `UniqueGroundState1DSpectralGap.app_1_chain_background_inputs` | 17 | `Classical.choice`, `Quot.sound`, `propext` |
| `UniqueGroundState1DSpectralGap.app_2_effective_uniform_rcf_realization` | 18 | `Classical.choice`, `Quot.sound`, `propext` |
| `UniqueGroundState1DSpectralGap.prop_2_1_periodic_to_uniqueness` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
| `UniqueGroundState1DSpectralGap.prop_5_1_certificate_soundness` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
| `UniqueGroundState1DSpectralGap.sec_1_xu_contrast_and_nonvacuity` | 16 | `Classical.choice`, `Quot.sound`, `propext` |
| `UniqueGroundState1DSpectralGap.sec_6_promise_decision` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
| `UniqueGroundState1DSpectralGap.thm_1_1_certificate_iff` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `UniqueGroundState1DSpectralGap.thm_1_1_equivalence` | 2 | `Classical.choice`, `Quot.sound`, `propext` |
| `UniqueGroundState1DSpectralGap.thm_1_1_gap_computable` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
| `UniqueGroundState1DSpectralGap.thm_1_1_semidecidable` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
| `UniqueGroundState1DSpectralGap.thm_3_1_twisted_ring_convergence_pos` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `UniqueGroundState1DSpectralGap.thm_3_1_twisted_ring_convergence_zero` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `UniqueGroundState1DSpectralGap.thm_4_1_effective_perturbation_stability` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `UniqueGroundState1DSpectralGap.thm_5_0_circuit_ring_gap` | 11 | `Classical.choice`, `Quot.sound`, `propext` |
| `UniqueGroundState1DSpectralGap.thm_5_2_certificate_completeness` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
| `UniqueGroundState1DSpectralGap.thm_7_1_effective_size_threshold` | 14 | `Classical.choice`, `Quot.sound`, `propext` |
| `UniqueGroundState1DSpectralGap.thm_8_1_spin_one_heisenberg` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
