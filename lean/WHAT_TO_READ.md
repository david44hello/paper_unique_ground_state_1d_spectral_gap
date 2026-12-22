# What to Read

This guide summarizes the Lean 4 (`v4.35.0`) formalization of *A Unique Ground State Makes the 1D Quantum Spectral Gap Computable* (Sections 1–8 and Applications 1–2).

## Repository Layout

- **`UniqueGroundState1DSpectralGap/Defs/SpinChain.lean`** (frozen): Concrete spin-chain specification (`SpinChainSpec`), finite twisted ring Hamiltonians (`ringHamiltonian`, `ringGap`, `ringUntwistedGap`, `ringShiftedSpectrum`), infinite-line states (`InfiniteLineState`, `IsGroundState`, `HasUniqueGroundState`, `bulkGap`, `gnsSpectrum`, `intervalOverlap`, `blockEntropy`), and concrete models (`spinOneHeisenberg`, `classicalIsingFerromagnet`, `trivialGappedChain`).
- **`UniqueGroundState1DSpectralGap/Defs/CertificatesAndAlgorithms.lean`** (frozen): Purely finite Section 5 certificates (`PeriodicCircuit`, `WindowCertificate`, `HasFiniteCertificate`), Section 4 effective spectral-flow rings (`ProductFrameRing`, `flowConstC`), computable entry names (`EntryName`, `NamesInteraction`), and the single uniform algorithm suite (`buildUniformAlgorithms`) fixed before quantifying over `spec` and `name`.
- **`UniqueGroundState1DSpectralGap/Defs/CitedInputs.lean`** (frozen): Concrete finite-dimensional local-state, UCP-Choi, and two-window definitions (`SatisfiesEq14`, `AdmissibleEta`, `AdmissibleNu`, `twoWindowCrossDiff`, `twoWindowZ`, `UnroundedPeriodicCircuit`), together with the theorem-level background interfaces (`LiZouDisentanglingInput`, `UkaiFactorizationInput`, `ReconnectionBridgeInput`, `UniformRCFRealization`, `OpenAISpinOneEvenRingInput`, `ChainBackgroundInputs`).
- **`UniqueGroundState1DSpectralGap/Defs/ExternalInputs.lean`** (definitions-only, zero `Proofs/` imports): Narrowed input interfaces (`ExternalPhysicsInputs` for Application Target 1; `Sec7ExternalInputs` for Application Target 2). Despite the file name, they contain more than cited external results: they include steps argued in the paper and not formalized here, listed below.
- **`UniqueGroundState1DSpectralGap/Paper/Statements.lean`** & **`comparator/Challenge.lean`**: All 17 mapped paper theorems and applications (`4 PROVED` unconditional pure Mathlib + `13 PROVED GIVEN` conditional on explicit named inputs). `Paper/Statements.lean` (and the entire `lean/` library) has `0` `sorry`s, and all 17 declarations depend only on `[propext, Classical.choice, Quot.sound]`; `comparator/Challenge.lean` intentionally keeps 17 open `sorry` target declarations for independent comparator checking.
- **`UniqueGroundState1DSpectralGap/Proofs/`**: All pure-Mathlib paper deductions across Sections 1–8 and RCF encoders (`App1_Background.lean`, `App2_RCFRealization.lean`, `Sec2_*`, `Sec3_*`, `Sec4_*`, `Sec5_*`, `Sec7_*`, `RCF_*`, `Sec8_Heisenberg.lean`, `NonVacuity.lean`).

## Scope Summary (`CLAIM_MAP.tsv`)

- **4 Unconditional (`PROVED`, zero external inputs):**
  - `thm_3_1_twisted_ring_convergence_zero` (Section 3 gapless uniform convergence via Eq. (14) diagonal compactness),
  - `thm_4_1_effective_perturbation_stability` (Section 4 dimension-independent spectral-flow stability with exact constant `C(M, h)`),
  - `thm_5_0_circuit_ring_gap` (Section 5 finite periodic circuit conjugation & doubling spacing equality),
  - `sec_1_xu_contrast_and_nonvacuity` (Section 1 Xu et al. contrast, ferromagnetic Ising counterexample, and trivial gapped chain non-vacuity).
- **13 Conditional (`PROVED GIVEN`, explicit named inputs: cited results, standard theorems, and steps argued in the paper):**
  - The 11 main paper theorems (`thm_1_1_*`, `sec_6_promise_decision`, `prop_2_1_periodic_to_uniqueness`, `thm_3_1_twisted_ring_convergence_pos`, `prop_5_1_certificate_soundness`, `thm_5_2_certificate_completeness`, `thm_7_1_effective_size_threshold`, `thm_8_1_spin_one_heisenberg`), and
  - The 2 application targets (`app_1_chain_background_inputs`, `app_2_effective_uniform_rcf_realization`), which discharge `Nonempty (ChainBackgroundInputs spec)` and `∃ enc, IsComputableRCFEncoders enc ∧ UniformRCFRealization enc rcf` (all 4 encoders `IsComputableRCFEncoders canonicalRCFEncoders` are Turing-computable unconditionally, and 5 of 7 semantic fields of `UniformRCFRealization` hold given a correct `RCFDecider` with zero physics hypotheses) from the narrowed interfaces in `Defs/ExternalInputs.lean`.

## Steps Argued in the Paper and Not Formalized Here (`Defs/ExternalInputs.lean`)

These hypotheses are proved in the text of the paper. Lean takes them as inputs and does not check them. The numbers are those of `v3` and `v4` of the paper.

| Lean structure | Step of the paper | Where the paper argues it |
|---|---|---|
| `LiZouSec2ExternalInput` | the limit state has a simple vacuum and an irreducible representation, and one diagonal subsequence serves all tests | Section 2 and Appendix A |
| `LiZouSec5ExternalInput` | the dyadic circuits are reversed, with their period and length bounds | Section 5, Appendix D |
| `UkaiAndQITExternalInput` | correlations of distant intervals factorize, the state is translation invariant, and the product of the two marginals is normal with a decay function that fits Ukai's theorem | Lemmas B.1 and B.2 |
| `MatsuiTwoCopyFiniteVolData` | the representation of two lines is irreducible, a unitary exchanges their right halves, local vectors form a graph core, and the perturbed generator on two copies has the stated dynamics | Section 3, Lemmas B.1 to B.4 |
| `MatsuiRingInsertionConstructiveData` | a unitary inserts a ring into the line and removes the twist, and the generator of the line with the inserted ring has the stated dynamics | Lemmas B.2, B.4, and B.7 |
| `MatsuiSharedConstructiveFiniteVolInput` and `Sec7ExternalInputs`, which contain the two structures above | the representation of one line is irreducible. In the first one also: the spectrum defined through local vectors controls the Hamiltonian on its whole domain | Section 3, Lemmas B.1 and B.3 |

## Sources & Technical Notes (`Defs/ExternalInputs.lean`)

The names of the files `CitedInputs.lean` and `ExternalInputs.lean` and the comments in them describe these inputs too narrowly. The list above is the accurate one. The sources below are the results on which the inputs build.

1. **Section 2 (`LiZouSec2ExternalInput`):**
   - *Sources:* Li–Zou `arXiv:2611.06528v1` Eqs. (88)–(90), (156); Bratteli–Robinson I Thm. 2.3.16 & II Prop. 5.3.19 (cf. `arXiv:2610.24154` Lemma A.8 p. 36); Kaplansky density & Reed–Simon I Thm. VIII.5; Spiegel et al. `arXiv:2112.13315` Prop. 1.3, Def. 1.4, Thm. 1.5 pp. 7–9 (state-norm completeness of normal states, countable `ℕ` ensemble index); Nachtergaele–Sims Thm. 7.1 (7.3) p. 40 (cyclic GNS equivalence).
   - *Common subsequence & fixed-test preparation notes:* Along one simultaneous diagonal subsequence `φ k` for both conjugation directions `(α_seq, β_seq)` (using integer radii, centered box sizes, and finite matrix-unit bases so linearity covers all complex finite-box tests `X`), `Sec2_NormalityBridge` derives pointwise norm limits `α_seq → α`, `β_seq → β` on the Banach algebra `E_dbl` via `Sec2_Line.cauchy_of_exponential_locality`, derives both two-sided inverses `α ∘ β = id` and `β ∘ α = id` (hence surjectivity of `α`), derives the limiting vacuum-state equality `⟨Ω_vac, π_vac(α y) Ω_vac⟩ = ⟨Ω_dbl, π_dbl y Ω_dbl⟩` from the fixed-test doubled-ring preparation limit `hvac_prep_lim` (prepared with the same `T_seq`, where eventual simplicity makes all translations of `vSeq` share identical local densities so `hmarg` at arbitrary offsets gives block-centered convergence), and derives moving-test convergence `θ_seq k (β_seq k Q) → θ(β Q)` and the finite-box `4 √(tail r)` vacuum-replacement bound extended by norm density to every quasi-local observable.
2. **Section 5 (`LiZouSec5ExternalInput`):**
   - *Sources:* Li–Zou `arXiv:2611.06528v1` pp. 38, 43, 46, 48–52, 55–56, Thms. V.1 & VI.1, Eqs. (88)–(90), (156) (`448s`-periodic bulk + `486s` two-sided seam strip, `b = q * 448s` with `q ≥ 2`, strictly clearing the seam strip).
3. **Section 3 Ukai & QIT (`UkaiAndQITExternalInput`):**
   - *Sources:* Ukai `arXiv:2407.12324v1` Thm. 3.1 p. 7 & Eq. (13) p. 20 (with `ℓ > spec.r` and `(ℓ + 1)^4` prefactor absorbed in pure Mathlib); Watrous *The Theory of Quantum Information* Ch. 5 Thm. 5.24, Eqs. (5.109)–(5.110), Thm. 5.35; Nachtergaele–Sims Thm. 8.3 pp. 51–52 Eqs. (8.45)–(8.48).
4. **Sections 3 & 7 Matsui Split, GNS & Finite-Volume Dynamics (`MatsuiSharedConstructiveFiniteVolInput`, `Sec7ExternalInputs`):**
   - *Sources:* Matsui `arXiv:1109.5778v1` Cor. 1.6 p. 5 & §2 (2.1)–(2.3); Ogata–Tasaki `arXiv:1808.08740` p. 5 Thm. 3.3 (10)–(12) (spatial one-site insertion `|i⟩ ⊗ v ↦ s_i v` iterated `n` times for `hU_site`), combined with Nachtergaele–Sims Cor. 7.2 (7.20) p. 42 (global symmetry implementer) and Jones *Von Neumann Algebras* (2010) Ex. 11.1.5 p. 68 (innerness on `B(K)` for the half-factor implementer of `A ↦ g† A g` from `n - 2m`); Nachtergaele–Sims prose after (7.32), p. 44 after (7.38) (bounded Schur on pure GNS), & Thm. 5.3 p. 30 (5.32) (thermodynamic limit of finite-volume Heisenberg dynamics); Pillet *Quantum Dynamical Systems* §4.8 pp. 61–62 (45)–(48) (bounded self-adjoint local perturbation in any implementing representation); FAU `rep14.pdf` p. 117 Def. 6.2.1 & Thm. 6.2.5 / Scrinzi Lecture 3 p. 2 Thm. 1(2) Eq. (3) (Stone's theorem orbit-differentiability characterization); Nachtergaele–Sims–Young *Quasi-Locality Bounds II*, `arXiv:2010.15337`, pp. 61–62, Eqs. (7.5)–(7.6) and following sentence (GNS local core `hcore` and Weyl identification of `gnsSpectrum` with operator spectrum for `hK_spec_dist`, combined with Reed–Simon I Thm. VIII.5).
   - *Shared `gns`, §3 scope, & derived dynamics:* `Sec3_Sew` proves the direct Ukai overlap lower bound from Ukai Theorem 3.1, and `App1_Background` / `Sec3_ReconnectionBridge` uses the Matsui split representation directly (rather than formalizing the separate passage from positive overlap to quasi-equivalence). The Section 3 spectral estimate and all ring insertions there use one line representation; Section 7 can reuse that representation and requires no spectral-distance input. All 8 bond/cut identities, both `hS_dyn` and `hU_dyn`, domain transport (`hS_dom`, `hU_dom`), generator shifts (`c_shift`, `b`, `hconj`, `hU_gen`, `c_shift = 0`), and reverse Eq. (14) marginals (`AdmissibleEta η_rev`) are derived in pure Mathlib.
5. **Effective Real-Closed-Field Decision (`RCFDecider`, `IsComputableRCFDecider`, `Defs/CertificatesAndAlgorithms.lean`):**
   - *Source:* Tarski–Seidenberg effective decision procedure for first-order formulas over the real closed field `ℝ` on rational formula codes (with free variables evaluated at `0`, `Defs/CertificatesAndAlgorithms.lean` lines 539–543 and 587–588).
6. **Section 8 Spin-1 Heisenberg Even-Ring Gap (`OpenAISpinOneEvenRingInput`, `Defs/CitedInputs.lean`):**
   - *Source:* OpenAI, *The periodic spin-one Haldane gap*, preprint (24 September 2026), Theorem 1.1: on every untwisted even ring of length `2L ≥ 2304`, `spinOneHeisenberg` has a simple ground level and first spacing strictly exceeding `(log 20) / 784` (`Defs/CitedInputs.lean` lines 448–454).

## Verification Commands

From `lean/`:
- `bash scripts/check.sh` (verifies `FROZEN_STATEMENTS_SHA256SUMS`, runs `audit.py --scan`, `lake --no-cache build`, and `audit.py` against `AUDIT.md`).
- `lake env lean PrintAxioms.lean` (verifies all 17 declarations depend only on `[propext, Classical.choice, Quot.sound]`).
- For independent comparator checking (standard, `--paranoid`, and standalone NanoDa `0.4.32` via `external_kernels`), stage `UniqueGroundState1DSpectralGap.lean`, `UniqueGroundState1DSpectralGap/`, `lean-toolchain`, and `lake-manifest.json` from `lean/` together with `Challenge.lean`, `comparator.json`, and `lakefile.toml` from `comparator/` into a fresh directory as documented in [`../comparator/README.md`](../comparator/README.md).

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `../LICENSE`.
