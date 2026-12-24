-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import UniqueGroundState1DSpectralGap.Proofs.Sec3_UkaiMeasurement

@[expose] public section

namespace UniqueGroundState1DSpectralGap

open scoped BigOperators Matrix ComplexOrder

/-! # The gap is an infimum over a nonempty set

Every state of the chain has a local matrix with positive variance, because a site has at least two levels. So the infimum in `bulkGap`
is never the infimum of the empty set. For a ground state the set has the lower bound `0`. -/

/-- On every site there is a matrix with positive variance. -/
theorem exists_localVariance_pos {d : ℕ} (hd : 2 ≤ d) (ω : InfiniteLineState d) (a : ℤ) :
    ∃ X : LocalObs d 1, 0 < localVariance ω a 1 X := by
  set ρ := stateDensityMatrix ω a 1
  have hρ := stateDensityMatrix_isDensityMatrix ω a 1
  have hdiag : ∀ σ, 0 ≤ (ρ σ σ).re := fun σ => (Complex.le_def.mp (hρ.1.diag_nonneg (i := σ))).1
  have hsum : ∑ σ, (ρ σ σ).re = 1 := by
    have h := congrArg Complex.re hρ.2
    simpa [Matrix.trace] using h
  obtain ⟨σ, hσ⟩ : ∃ σ, 0 < (ρ σ σ).re := by
    by_contra h
    push Not at h
    have := Finset.sum_nonpos fun σ (_ : σ ∈ Finset.univ) => h σ
    linarith
  have : Nontrivial (Fin d) := Fin.nontrivial_iff_two_le.mpr hd
  obtain ⟨τ, hτ⟩ := exists_ne σ
  have hle : (ρ τ τ).re + (ρ σ σ).re ≤ 1 := by
    rw [← hsum, ← Finset.sum_pair (f := fun σ => (ρ σ σ).re) hτ]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ => hdiag i
  have hval : ∀ A : LocalObs d 1, Matrix.trace (ρ * A) = ω.eval a 1 A := fun A => densityEval_stateDensityMatrix ω a 1 A
  have h1 : (Matrix.single τ σ (1 : ℂ))ᴴ * Matrix.single τ σ 1 = Matrix.single σ σ 1 := by simp [Matrix.conjTranspose_single]
  have h2 : (Matrix.single τ τ (1 : ℂ))ᴴ * Matrix.single τ σ 1 = Matrix.single τ σ 1 := by simp [Matrix.conjTranspose_single]
  have h3 : (Matrix.single τ τ (1 : ℂ))ᴴ * Matrix.single τ τ 1 = Matrix.single τ τ 1 := by simp [Matrix.conjTranspose_single]
  have hcs := state_cauchy_schwarz hρ.1 (Matrix.single τ τ (1 : ℂ)) (Matrix.single τ σ 1)
  unfold stateSemiNorm at hcs
  rw [h1, h2, h3, hval, hval, hval] at hcs
  change _ ≤ Real.sqrt (ρ τ τ).re * Real.sqrt (ρ σ σ).re at hcs
  refine ⟨Matrix.single τ σ 1, ?_⟩
  unfold localVariance
  rw [h1]
  change 0 < (ρ σ σ).re - _
  have hsq : ‖ω.eval a 1 (Matrix.single τ σ 1)‖ ^ 2 ≤ (ρ τ τ).re * (ρ σ σ).re := by
    calc ‖ω.eval a 1 (Matrix.single τ σ 1)‖ ^ 2 ≤ (Real.sqrt (ρ τ τ).re * Real.sqrt (ρ σ σ).re) ^ 2 := by gcongr
      _ = (ρ τ τ).re * (ρ σ σ).re := by rw [mul_pow, Real.sq_sqrt (hdiag τ), Real.sq_sqrt (hdiag σ)]
  nlinarith

/-- The set in the definition of `bulkGap` is not empty. -/
theorem bulkGap_set_nonempty (spec : SpinChainSpec) (ω : InfiniteLineState spec.d) :
    { v : ℝ | ∃ (a : ℤ) (m : ℕ) (X : LocalObs spec.d m),
      0 < localVariance ω a m X ∧ v = (localEnergy spec ω a m X).re / localVariance ω a m X }.Nonempty := by
  obtain ⟨X, hX⟩ := exists_localVariance_pos spec.hd ω 0
  exact ⟨_, 0, 1, X, hX, rfl⟩

/-- For a ground state the set in the definition of `bulkGap` is bounded from below, by `0`. -/
theorem bulkGap_set_bddBelow (spec : SpinChainSpec) (ω : InfiniteLineState spec.d) (hω : IsGroundState spec ω) :
    BddBelow { v : ℝ | ∃ (a : ℤ) (m : ℕ) (X : LocalObs spec.d m),
      0 < localVariance ω a m X ∧ v = (localEnergy spec ω a m X).re / localVariance ω a m X } := by
  refine ⟨0, ?_⟩
  rintro _ ⟨a, m, X, hX, rfl⟩
  exact div_nonneg (hω a m X).2 hX.le

end UniqueGroundState1DSpectralGap
