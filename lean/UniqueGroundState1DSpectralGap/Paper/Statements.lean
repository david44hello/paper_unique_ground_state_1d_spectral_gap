-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import UniqueGroundState1DSpectralGap.Paper.Definitions
import UniqueGroundState1DSpectralGap.Threshold.Heisenberg
import UniqueGroundState1DSpectralGap.Proofs.GapSet
import UniqueGroundState1DSpectralGap.Proofs.NonVacuity

/-! # The theorems of the paper

Four theorems of others enter, and only as the hypotheses `ukai`, `liZou`, `tarski` and `openAI`. Their exact statements stand at the
end of `Paper/Definitions.lean`. A theorem without such a hypothesis uses no outside result.

A procedure is one computable function, fixed before the chain. At stage `t` it gets `d`, `r`, the tables of rational boxes for the
entries of the interaction with the precisions `2⁰, …, 2⁻ᵗ` (`tablesRead`), and the code of the tolerance. The value `none` means that
it has not finished at this stage. In the theorems with `_program` the entries are given by a program that prints the tables. -/

@[expose] public section

namespace UniqueGroundState1DSpectralGap

open scoped BigOperators Matrix ComplexOrder
open Filter Topology

/-- **Theorem 1.1, the equivalence.** For every chain these are equivalent:
(1) there is exactly one ground state on the line, and its gap is positive,
(2) the rings without a twist of all large lengths have first spacings above one positive number,
(3) for some `b ≥ 1` the rings without a twist of all large lengths `b n` have first spacings above one positive number,
(4) there is a certificate at some positive rational number. -/
theorem theorem_1_1_equivalence (ukai : UkaiTheorem) (liZou : LiZouTheorem) (spec : SpinChainSpec) :
    let cond1 : Prop := ∃ ω : InfiniteLineState spec.d, IsGroundState spec ω ∧ HasUniqueGroundState spec ∧ 0 < bulkGap spec ω
    let cond2 : Prop := ∃ δ : ℝ, 0 < δ ∧ ∃ N₀ : ℕ, ∀ (n : ℕ) (hn : 1 ≤ n), N₀ ≤ n → δ ≤ ringUntwistedGap spec n hn
    let cond3 : Prop := ∃ b : ℕ, 1 ≤ b ∧ ∃ δ : ℝ, 0 < δ ∧ ∃ N₀ : ℕ, ∀ (n : ℕ) (hn : 1 ≤ b * n), N₀ ≤ n →
      δ ≤ ringUntwistedGap spec (b * n) hn
    let cond4 : Prop := ∃ h : ℚ, 0 < h ∧ HasFiniteCertificate spec h
    (cond1 ↔ cond2) ∧ (cond2 ↔ cond3) ∧ (cond3 ↔ cond4) :=
  thm_1_1_equivalence_of_cited liZou spec ⟨ukai spec⟩

/-- **Theorem 1.1, the certificate at `h`.** For a positive rational number `h` there is a certificate at `h` if and only if there is
exactly one ground state on the line and its gap is larger than `h`. -/
theorem theorem_1_1_certificate (ukai : UkaiTheorem) (liZou : LiZouTheorem) (spec : SpinChainSpec) (h : ℚ) (hh : 0 < h) :
    HasFiniteCertificate spec h ↔
      ∃ ω : InfiniteLineState spec.d, IsGroundState spec ω ∧ HasUniqueGroundState spec ∧ (h : ℝ) < bulkGap spec ω :=
  certificate_iff_of_cited liZou spec ⟨ukai spec⟩ h hh

/-- **Theorem 1.1, the existence of a certificate is semidecidable.** One computable procedure for all chains accepts at some stage if and
only if the chain has a certificate at some positive rational number. -/
theorem theorem_1_1_semidecidable (tarski : TarskiTheorem) :
    ∃ step : (ℕ × ℕ) × List (List ℕ) → Bool, Computable step ∧
      ∀ (spec : SpinChainSpec) (name : EntryName spec.d spec.r), NamesInteraction spec name →
        ((∃ t : ℕ, step ((spec.d, spec.r), tablesRead name t) = true) ↔ ∃ h : ℚ, 0 < h ∧ HasFiniteCertificate spec h) :=
  thm_1_1_certificate_semidecidable tarski

/-- **Theorem 1.1, recognition.** One computable procedure for all chains accepts at some stage if and only if there is exactly one ground
state on the line and its gap is positive. Nothing is promised about the chain. -/
theorem theorem_1_1_recognition (ukai : UkaiTheorem) (liZou : LiZouTheorem) (tarski : TarskiTheorem) :
    ∃ step : (ℕ × ℕ) × List (List ℕ) → Bool, Computable step ∧
      ∀ (spec : SpinChainSpec) (name : EntryName spec.d spec.r), NamesInteraction spec name →
        ((∃ t : ℕ, step ((spec.d, spec.r), tablesRead name t) = true) ↔
          ∃ ω : InfiniteLineState spec.d, IsGroundState spec ω ∧ HasUniqueGroundState spec ∧ 0 < bulkGap spec ω) :=
  thm_1_1_recognition_computable tarski liZou fun spec => ⟨ukai spec⟩

/-- **Convergent lower bounds (Section 6).** One computable function for all chains gives a fraction at every stage. The fractions never
decrease. They converge to the gap `γ` if there is exactly one ground state, also for `γ = 0`. Otherwise all of them are `0`. -/
theorem theorem_1_1_lower_bounds (ukai : UkaiTheorem) (liZou : LiZouTheorem) (tarski : TarskiTheorem) :
    ∃ step : (ℕ × ℕ) × List (List ℕ) → ℕ × ℕ, Computable step ∧ (∀ a, 0 < (step a).2) ∧
      ∀ (spec : SpinChainSpec) (name : EntryName spec.d spec.r), NamesInteraction spec name →
        let bound : ℕ → ℝ := fun t =>
          ((step ((spec.d, spec.r), tablesRead name t)).1 : ℝ) / ((step ((spec.d, spec.r), tablesRead name t)).2 : ℝ)
        Monotone bound ∧
        (∀ ω : InfiniteLineState spec.d, IsGroundState spec ω → HasUniqueGroundState spec →
          Tendsto bound atTop (nhds (bulkGap spec ω))) ∧
        (¬ HasUniqueGroundState spec → ∀ t : ℕ, bound t = 0) :=
  thm_1_1_lower_bounds_computable tarski liZou fun spec => ⟨ukai spec⟩

/-- **Theorem 1.1, the gap is computable.** One computable procedure for all chains: if there is exactly one ground state, it stops for
every rational `δ > 0`, and each fraction that it returns is within `δ` of the gap `γ`. The case `γ = 0` is included. -/
theorem theorem_1_1_gap (ukai : UkaiTheorem) (liZou : LiZouTheorem) (tarski : TarskiTheorem) :
    ∃ step : ((ℕ × ℕ) × List (List ℕ)) × ℕ → Option (ℕ × ℕ), Computable step ∧
      ∀ (spec : SpinChainSpec) (name : EntryName spec.d spec.r), NamesInteraction spec name →
        ∀ (ω : InfiniteLineState spec.d), IsGroundState spec ω → HasUniqueGroundState spec → ∀ (δ : ℚ), 0 < δ →
          (∃ (t : ℕ) (q : ℕ × ℕ), step (((spec.d, spec.r), tablesRead name t), codeRat δ) = some q) ∧
          ∀ (t : ℕ) (q : ℕ × ℕ), step (((spec.d, spec.r), tablesRead name t), codeRat δ) = some q →
            0 < q.2 ∧ |(q.1 : ℝ) / (q.2 : ℝ) - bulkGap spec ω| < (δ : ℝ) :=
  thm_1_1_gap_computable tarski liZou fun spec => ⟨ukai spec⟩

/-- **Theorem 1.1, the gap of a chain with computable entries.** One partial recursive function takes `d`, `r`, a program for the entries
and a rational `δ > 0`. If there is exactly one ground state, it returns a fraction within `δ` of the gap. -/
theorem theorem_1_1_gap_program (ukai : UkaiTheorem) (liZou : LiZouTheorem) (tarski : TarskiTheorem) :
    ∃ F : ((ℕ × ℕ) × Nat.Partrec.Code) × ℕ →. ℕ × ℕ, Partrec F ∧
      ∀ (spec : SpinChainSpec) (name : EntryName spec.d spec.r), NamesInteraction spec name →
        ∀ c : Nat.Partrec.Code, (∀ m, c.eval m = Part.some (Encodable.encode (codeBoxTable spec.d spec.r (name.box m)))) →
        ∀ (ω : InfiniteLineState spec.d), IsGroundState spec ω → HasUniqueGroundState spec → ∀ (δ : ℚ), 0 < δ →
          ∃ q : ℕ × ℕ, F (((spec.d, spec.r), c), codeRat δ) = Part.some q ∧
            0 < q.2 ∧ |(q.1 : ℝ) / (q.2 : ℝ) - bulkGap spec ω| < (δ : ℝ) :=
  thm_1_1_gap_program tarski liZou fun spec => ⟨ukai spec⟩

/-- **Proposition 2.1.** If for some `b ≥ 1` the rings without a twist of all large lengths `b n` have a first spacing of at least `δ > 0`,
there is exactly one ground state on the line, and its gap is at least `δ`. The proof uses only the first part of `liZou`, the disentangler. -/
theorem proposition_2_1 (liZou : LiZouTheorem) (spec : SpinChainSpec) (b : ℕ) (hb : 1 ≤ b) (δ : ℝ) (hδ : 0 < δ)
    (hring : ∃ N₀ : ℕ, ∀ (n : ℕ) (hn : 1 ≤ b * n), N₀ ≤ n → δ ≤ ringUntwistedGap spec (b * n) hn) :
    ∃ ω : InfiniteLineState spec.d, IsGroundState spec ω ∧ HasUniqueGroundState spec ∧ δ ≤ bulkGap spec ω :=
  prop_2_1_periodic_to_uniqueness_of_cited liZou spec b hb δ hδ hring

/-- **Theorem 3.1, positive gap.** Let `ω` be the only ground state on the line, with a gap `γ > 0`. Then, uniformly in the twist `g`,
(a) the first spacings `γ_{n,g}` converge to `γ`,
(b) the ground level of every long ring is simple, also for odd length,
(c) the distance functions of the spectra of `H_{n,g} - E_{n,g}` converge on every bounded interval to the distance function of the
spectrum of the line. Moreover
(d) `γ` is the lowest point of the spectrum of the line above `0`. -/
theorem theorem_3_1_positive_gap (ukai : UkaiTheorem) (spec : SpinChainSpec) (ω : InfiniteLineState spec.d)
    (hω : IsGroundState spec ω) (huniq : HasUniqueGroundState spec) (hpos : 0 < bulkGap spec ω) :
    (∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ (n : ℕ) (hn : 1 ≤ n), N₀ ≤ n →
      ∀ g : OnSiteSymmetry spec, |ringGap spec n hn g - bulkGap spec ω| < ε) ∧
    (∃ N₀ : ℕ, ∀ (n : ℕ) (hn : 1 ≤ n), N₀ ≤ n → ∀ g : OnSiteSymmetry spec, 0 < ringGap spec n hn g) ∧
    (∀ R : ℝ, ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ (n : ℕ) (hn : 1 ≤ n), N₀ ≤ n →
      ∀ g : OnSiteSymmetry spec, ∀ x ∈ Set.Icc (-R) R,
        |Metric.infDist x (ringShiftedSpectrum spec n hn g) - Metric.infDist x (gnsSpectrum spec ω)| < ε) ∧
    IsLeast (gnsSpectrum spec ω \ {0}) (bulkGap spec ω) :=
  thm_3_1_twisted_ring_convergence spec ⟨ukai spec⟩ ω hω huniq hpos

/-- **Theorem 3.1, gap zero.** If `ω` is the only ground state on the line and its gap is `0`, the first spacings `γ_{n,g}` converge to `0`,
uniformly in the twist `g`. -/
theorem theorem_3_1_zero_gap (spec : SpinChainSpec) (ω : InfiniteLineState spec.d) (hω : IsGroundState spec ω)
    (huniq : HasUniqueGroundState spec) (hzero : bulkGap spec ω = 0) :
    ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ (n : ℕ) (hn : 1 ≤ n), N₀ ≤ n →
      ∀ g : OnSiteSymmetry spec, |ringGap spec n hn g| < ε :=
  thm_3_1_twisted_ring_convergence_zero_proof spec ω hω huniq hzero

/-- **The spectrum in Theorem 3.1.** Let `ω` be the only ground state on the line. It has a cyclic representation, in every cyclic
representation there is a Hamiltonian, that is a self-adjoint operator `T` with `T X Ω = [H, X] Ω` for all local `X`, and the spectrum of
every such operator is `gnsSpectrum`. -/
theorem theorem_3_1_spectrum (spec : SpinChainSpec) (ω : InfiniteLineState spec.d) (hω : IsGroundState spec ω)
    (huniq : HasUniqueGroundState spec) :
    Nonempty (LineRepresentation ω) ∧ ∀ R : LineRepresentation ω, (∃ T : R.H →ₗ.[ℂ] R.H, IsHamiltonian spec R T) ∧
      ∀ T : R.H →ₗ.[ℂ] R.H, IsHamiltonian spec R T → opSpectrum T = (fun lam : ℝ => (lam : ℂ)) '' gnsSpectrum spec ω :=
  ⟨exists_lineRepresentation ω, fun R => ⟨exists_hamiltonian spec ω hω huniq R, opSpectrum_hamiltonian spec ω hω huniq R⟩⟩

/-- **Theorem 4.1.** If `G Ω = 0`, `G ≥ k N`, `G ≥ g (1 - P)`, `0 < h < g` and `ε C(M, h) < min (1, k (1 - h/g))`, then for `0 ≤ s ≤ 1`
the lowest eigenvalue of `G + s V` is simple, and the next one is higher by at least `g (1 - s ε C(M, h) / k)`, which is more than `h`. -/
theorem theorem_4_1 (P : ProductFrameRing) (hB : P.SatisfiesBounds) (h : ℝ) (hh : 0 < h) (hhg : h < P.g)
    (hsmall : P.ε * flowConstC P.M h < min 1 (P.k * (1 - h / P.g))) :
    ∀ s ∈ Set.Icc (0 : ℝ) 1,
      h < P.g * (1 - s * P.ε * flowConstC P.M h / P.k) ∧ P.g * (1 - s * P.ε * flowConstC P.M h / P.k) ≤ P.gap s ∧ 0 < P.gap s :=
  thm_4_1_effective_perturbation_stability_proof P hB h hh hhg hsmall

/-- **Proposition 5.1 (soundness).** If there is a certificate at `h`, there is exactly one ground state on the line, and its gap is larger
than `h`. -/
theorem proposition_5_1 (liZou : LiZouTheorem) (spec : SpinChainSpec) (h : ℚ) (hcert : HasFiniteCertificate spec h) :
    ∃ ω : InfiniteLineState spec.d, IsGroundState spec ω ∧ HasUniqueGroundState spec ∧ (h : ℝ) < bulkGap spec ω :=
  prop_5_1_of_cited liZou spec h hcert

/-- **Theorem 5.2 (completeness).** If there is exactly one ground state on the line and its gap is `γ`, there is a certificate at every
rational number `h` with `0 < h < γ`. -/
theorem theorem_5_2 (ukai : UkaiTheorem) (liZou : LiZouTheorem) (spec : SpinChainSpec) (ω : InfiniteLineState spec.d)
    (hω : IsGroundState spec ω) (huniq : HasUniqueGroundState spec) (h : ℚ) (hh : 0 < h) (hlt : (h : ℝ) < bulkGap spec ω) :
    HasFiniteCertificate spec h :=
  thm_5_2_certificate_completeness liZou spec ⟨ukai spec⟩ ω hω huniq h hh hlt

/-- **Section 6, the decision under a promise.** One computable procedure for all chains and all rational `h > 0`: if there is exactly one
ground state and either `γ = 0` or `γ ≥ h`, it stops, and its answer is `true` for `γ ≥ h` and `false` for `γ = 0`. -/
theorem section_6_promise (ukai : UkaiTheorem) (liZou : LiZouTheorem) (tarski : TarskiTheorem) :
    ∃ step : ((ℕ × ℕ) × List (List ℕ)) × ℕ → Option Bool, Computable step ∧
      ∀ (spec : SpinChainSpec) (name : EntryName spec.d spec.r), NamesInteraction spec name →
        ∀ (ω : InfiniteLineState spec.d), IsGroundState spec ω → HasUniqueGroundState spec →
          ∀ (h : ℚ), 0 < h → (bulkGap spec ω = 0 ∨ (h : ℝ) ≤ bulkGap spec ω) →
            (∃ (t : ℕ) (b : Bool), step (((spec.d, spec.r), tablesRead name t), codeRat h) = some b) ∧
            ∀ (t : ℕ) (b : Bool), step (((spec.d, spec.r), tablesRead name t), codeRat h) = some b →
              (b = true ↔ (h : ℝ) ≤ bulkGap spec ω) ∧ (b = false ↔ bulkGap spec ω = 0) :=
  sec_6_promise_decision_computable tarski liZou fun spec => ⟨ukai spec⟩

/-- **Theorem 7.1.** One computable procedure for all chains: if there is exactly one ground state, it stops for every rational `δ > 0`,
and for each number `n₀` that it returns, `|γ_{n,g} - γ| < δ` on all rings of `n ≥ n₀` sites and for all twists `g`. The case `γ = 0` is
included, and the procedure is told nothing about the symmetries. -/
theorem theorem_7_1 (ukai : UkaiTheorem) (liZou : LiZouTheorem) (tarski : TarskiTheorem) :
    ∃ step : ((ℕ × ℕ) × List (List ℕ)) × ℕ → Option ℕ, Computable step ∧
      ∀ (spec : SpinChainSpec) (name : EntryName spec.d spec.r), NamesInteraction spec name →
        ∀ (ω : InfiniteLineState spec.d), IsGroundState spec ω → HasUniqueGroundState spec → ∀ (δ : ℚ), 0 < δ →
          (∃ t n₀ : ℕ, step (((spec.d, spec.r), tablesRead name t), codeRat δ) = some n₀) ∧
          ∀ t n₀ : ℕ, step (((spec.d, spec.r), tablesRead name t), codeRat δ) = some n₀ →
            ∀ (n : ℕ) (hn : 1 ≤ n), n₀ ≤ n → ∀ g : OnSiteSymmetry spec, |ringGap spec n hn g - bulkGap spec ω| < (δ : ℝ) :=
  thm_7_1_computable tarski liZou fun spec => ⟨ukai spec⟩

/-- **Theorem 7.1 for a chain with computable entries.** One partial recursive function takes `d`, `r`, a program for the entries and a
rational `δ > 0`. If there is exactly one ground state, it returns a number `n₀` as in `theorem_7_1`. -/
theorem theorem_7_1_program (ukai : UkaiTheorem) (liZou : LiZouTheorem) (tarski : TarskiTheorem) :
    ∃ F : ((ℕ × ℕ) × Nat.Partrec.Code) × ℕ →. ℕ, Partrec F ∧
      ∀ (spec : SpinChainSpec) (name : EntryName spec.d spec.r), NamesInteraction spec name →
        ∀ c : Nat.Partrec.Code, (∀ m, c.eval m = Part.some (Encodable.encode (codeBoxTable spec.d spec.r (name.box m)))) →
        ∀ (ω : InfiniteLineState spec.d), IsGroundState spec ω → HasUniqueGroundState spec → ∀ (δ : ℚ), 0 < δ →
          ∃ n₀ : ℕ, F (((spec.d, spec.r), c), codeRat δ) = Part.some n₀ ∧
            ∀ (n : ℕ) (hn : 1 ≤ n), n₀ ≤ n → ∀ g : OnSiteSymmetry spec, |ringGap spec n hn g - bulkGap spec ω| < (δ : ℝ) :=
  thm_7_1_program tarski liZou fun spec => ⟨ukai spec⟩

/-- **Section 8, the spin-one Heisenberg antiferromagnet.** There is exactly one ground state on the line among all states. Its gap `γ` is at
least `(log 20) / 784`. The first spacings of the rings converge to `γ`, uniformly in the twist, and the ground level of every long ring is
simple, also for odd length. One program computes `γ` to any rational accuracy `δ > 0`, and another one a length from which on all
first spacings are within `δ` of `γ`. -/
theorem section_8_heisenberg (ukai : UkaiTheorem) (liZou : LiZouTheorem) (tarski : TarskiTheorem) (openAI : OpenAITheorem) :
    ∃ ω : InfiniteLineState spinOneHeisenberg.d,
      IsGroundState spinOneHeisenberg ω ∧ HasUniqueGroundState spinOneHeisenberg ∧
      Real.log 20 / 784 ≤ bulkGap spinOneHeisenberg ω ∧
      (∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ (n : ℕ) (hn : 1 ≤ n), N₀ ≤ n → ∀ g : OnSiteSymmetry spinOneHeisenberg,
        |ringGap spinOneHeisenberg n hn g - bulkGap spinOneHeisenberg ω| < ε) ∧
      (∃ N₀ : ℕ, ∀ (n : ℕ) (hn : 1 ≤ n), N₀ ≤ n → ∀ g : OnSiteSymmetry spinOneHeisenberg, 0 < ringGap spinOneHeisenberg n hn g) ∧
      (∃ F : ℕ →. ℕ × ℕ, Partrec F ∧ ∀ δ : ℚ, 0 < δ → ∃ q : ℕ × ℕ, F (codeRat δ) = Part.some q ∧
        0 < q.2 ∧ |(q.1 : ℝ) / (q.2 : ℝ) - bulkGap spinOneHeisenberg ω| < (δ : ℝ)) ∧
      (∃ F : ℕ →. ℕ, Partrec F ∧ ∀ δ : ℚ, 0 < δ → ∃ n₀ : ℕ, F (codeRat δ) = Part.some n₀ ∧
        ∀ (n : ℕ) (hn : 1 ≤ n), n₀ ≤ n → ∀ g : OnSiteSymmetry spinOneHeisenberg,
          |ringGap spinOneHeisenberg n hn g - bulkGap spinOneHeisenberg ω| < (δ : ℝ)) :=
  thm_8_1_spin_one_heisenberg_of_cited openAI tarski liZou fun spec => ⟨ukai spec⟩

/-- **Section 8, the spin matrices.** They satisfy `(S^x)² + (S^y)² + (S^z)² = 2`, and every spin rotation is an on-site symmetry of the
Heisenberg chain. So the twists in `section_8_heisenberg` contain all spin rotations. -/
theorem section_8_rotations :
    spinOneSx * spinOneSx + spinOneSy * spinOneSy + spinOneSz * spinOneSz = (2 : ℂ) • 1 ∧
    ∀ U : Matrix (Fin 3) (Fin 3) ℂ, IsSpinOneRotation U → ∃ g : OnSiteSymmetry spinOneHeisenberg, g.U = U :=
  ⟨spinOne_casimir_eq_two, spinOne_rotation_preserves_heisenberg⟩

/-- **Section 1, the gap of Xu et al.** If there is exactly one ground state, their bulk gap is `γ`. -/
theorem section_1_xu (spec : SpinChainSpec) (ω : InfiniteLineState spec.d) (hω : IsGroundState spec ω)
    (huniq : HasUniqueGroundState spec) : xuSupGap spec = bulkGap spec ω :=
  xuSupGap_eq_bulkGap_of_unique spec ω hω huniq

/-- **Section 1, the Ising chain.** The classical ferromagnetic Ising chain has two different uniform ground states with positive gaps, but
the first spacing of every ring of `n ≥ 2` sites is `0`. -/
theorem section_1_ising :
    (∃ ω₀ ω₁ : InfiniteLineState 2, ω₀ ≠ ω₁ ∧ (∀ a a' m X, ω₀.eval a m X = ω₀.eval a' m X ∧ ω₁.eval a m X = ω₁.eval a' m X) ∧
      IsGroundState classicalIsingFerromagnet ω₀ ∧ IsGroundState classicalIsingFerromagnet ω₁ ∧
      0 < bulkGap classicalIsingFerromagnet ω₀ ∧ 0 < bulkGap classicalIsingFerromagnet ω₁) ∧
    ∀ (n : ℕ) (hn : 2 ≤ n), ringUntwistedGap classicalIsingFerromagnet n (Nat.le_trans (Nat.le_succ 1) hn) = 0 := by
  obtain ⟨ω₀, ω₁, hne, hu, h₀, h₁, hg₀, hg₁⟩ := classicalIsing_two_distinct_gapped_groundStates
  exact ⟨⟨ω₀, ω₁, hne, hu, h₀, h₁, two_pos.trans_le hg₀, two_pos.trans_le hg₁⟩, classicalIsing_ringUntwistedGap_zero⟩

end UniqueGroundState1DSpectralGap
