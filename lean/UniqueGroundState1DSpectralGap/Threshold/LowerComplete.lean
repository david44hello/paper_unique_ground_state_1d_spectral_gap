-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import UniqueGroundState1DSpectralGap.Generator.Theorem31
public import UniqueGroundState1DSpectralGap.Joining.JoinOperator
public import UniqueGroundState1DSpectralGap.Joining.Purity
public import UniqueGroundState1DSpectralGap.Proofs.Sec7_ThresholdLowerComplete

@[expose] public section

namespace UniqueGroundState1DSpectralGap

open scoped BigOperators Matrix ComplexOrder

/-! # Completeness of the lower test
`exists_lower_witness` gives the three strict inequalities from a joining operator of small accuracy.
`threshold_lower_complete` proves that the lower test accepts at some stage under the entropy bound.
It assumes a unique ground state on the infinite line and 0 < l < q < γ.
-/

/-- A joining operator of small accuracy gives the three strict inequalities of the lower test. -/
theorem exists_lower_witness (spec : SpinChainSpec) (ukai : UkaiEntropyBound spec)
    (ω : InfiniteLineState spec.d) (hω : IsGroundState spec ω) (huniq : HasUniqueGroundState spec)
    (hgap : 0 < bulkGap spec ω) {a c e : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hc : 1 < c) (he : 0 < e) :
    ∃ (k : ℕ) (X : TwoCopyObs spec.d (2 * k + 1)),
      a ^ 2 < (twoCopyEval (prodDensity ω (k + spec.r)) ((joinX spec k X)ᴴ * joinX spec k X)).re ∧
      (twoCopyEval (prodDensity ω (k + spec.r)) ((joinX spec k X)ᴴ * joinX spec k X)).re < c ^ 2 ∧
      (twoCopyEval (prodDensity ω (k + spec.r)) ((joinZ spec k X)ᴴ * joinZ spec k X)).re < e ^ 2 := by
  have h₁ : 0 < 1 - a ^ 2 := by nlinarith
  have h₂ : 0 < c ^ 2 - 1 := by nlinarith
  have h₃ : 0 < e ^ 2 := by positivity
  obtain ⟨k, X, hX, hZ⟩ := exists_joinOperator spec (ukai.toInput huniq) ω hω huniq hgap
    (min (1 - a ^ 2) (min (c ^ 2 - 1) (e ^ 2))) (lt_min h₁ (lt_min h₂ h₃))
  have m₁ := min_le_left (1 - a ^ 2) (min (c ^ 2 - 1) (e ^ 2))
  have m₂ := (min_le_right (1 - a ^ 2) (min (c ^ 2 - 1) (e ^ 2))).trans (min_le_left _ _)
  have m₃ := (min_le_right (1 - a ^ 2) (min (c ^ 2 - 1) (e ^ 2))).trans (min_le_right _ _)
  obtain ⟨hlo, hup⟩ := abs_lt.mp hX
  exact ⟨k, X, by linarith, by linarith, by linarith⟩

/-- **Completeness of the lower test.** If the infinite line has a unique ground state with `0 < l < q < γ`, the lower test accepts
at some stage. -/
theorem threshold_lower_complete (rcf : RCFDecider) (spec : SpinChainSpec) (ukai : UkaiEntropyBound spec)
    (name : EntryName spec.d spec.r) (hname : NamesInteraction spec name)
    (ω : InfiniteLineState spec.d) (hω : IsGroundState spec ω) (huniq : HasUniqueGroundState spec)
    (l q : ℚ) (hl : 0 < l) (hlq : l < q) (hq : (q : ℝ) < bulkGap spec ω) :
    ∃ s m₂ : ℕ,
      (buildUniformAlgorithms canonicalRCFEncoders rcf).thresholdLowerTest spec.d spec.r (name.box s) l q s = some m₂ := by
  have hlR : (0 : ℝ) < (l : ℝ) := by exact_mod_cast hl
  have hqR : (l : ℝ) < (q : ℝ) := by exact_mod_cast hlq
  have hgap : 0 < bulkGap spec ω := by linarith
  obtain ⟨ha0, ha1, hc, he, -⟩ := tlParam_bounds hl hlq
  obtain ⟨k, X, hX⟩ := exists_lower_witness spec ukai ω hω huniq hgap ha0 ha1 hc he
  obtain ⟨s, m₂, φ, hcode, hdec⟩ :=
    canonical_threshold_lower_complete_of_sewing_witness rcf spec name hname ω hω huniq
      (pure_of_unique_gapped spec ω hω huniq hgap) l q hl hlq k X hX
  refine ⟨s, m₂, ?_⟩
  unfold buildUniformAlgorithms canonicalRCFEncoders
  dsimp only
  rw [hcode]
  simp [hdec]

end UniqueGroundState1DSpectralGap
