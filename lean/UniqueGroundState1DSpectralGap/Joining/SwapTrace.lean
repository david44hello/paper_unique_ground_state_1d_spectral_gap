-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import UniqueGroundState1DSpectralGap.Joining.Defs
public import UniqueGroundState1DSpectralGap.Proofs.Sec7_ThresholdLowerComplete
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic

@[expose] public section

namespace UniqueGroundState1DSpectralGap

open scoped BigOperators Matrix ComplexOrder Kronecker
open Filter Topology

/-! # The expectation of the swap -/

namespace Swaptrace

/-! ### Purity and entropy -/

/-- The trace of the square of a Hermitian matrix is the sum of the squares of its eigenvalues. -/
theorem trace_mul_self {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    Matrix.trace (A * A) = ((∑ i : Fin (Fintype.card ι), hA.eigenvalues₀ i * hA.eigenvalues₀ i : ℝ) : ℂ) := by
  have h1 : Matrix.trace (A * A) = ∑ i, ((hA.eigenvalues i * hA.eigenvalues i : ℝ) : ℂ) := by
    conv_lhs => rw [hA.spectral_theorem, Unitary.conjStarAlgAut_apply]
    have hU : (star (hA.eigenvectorUnitary : Matrix ι ι ℂ)) * (hA.eigenvectorUnitary : Matrix ι ι ℂ) = 1 :=
      Unitary.coe_star_mul_self _
    set U : Matrix ι ι ℂ := (hA.eigenvectorUnitary : Matrix ι ι ℂ)
    set D : Matrix ι ι ℂ := Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues) with hD
    have h2 : U * D * star U * (U * D * star U) = U * (D * D) * star U := by
      calc U * D * star U * (U * D * star U) = U * D * (star U * U) * D * star U := by simp only [Matrix.mul_assoc]
        _ = U * (D * D) * star U := by rw [hU, Matrix.mul_one, Matrix.mul_assoc U D D]
    refine (congrArg Matrix.trace h2).trans ?_
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU, Matrix.one_mul, hD, Matrix.diagonal_mul_diagonal,
      Matrix.trace_diagonal]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp
  rw [h1, ← Complex.ofReal_sum]
  congr 1
  exact Equiv.sum_comp (Fintype.equivOfCardEq (Fintype.card_fin _)).symm
    fun i => hA.eigenvalues₀ i * hA.eigenvalues₀ i

/-- For nonnegative weights of sum one, `∑ lam² ≥ exp (∑ lam log lam)`. -/
theorem exp_sum_le_sum_sq {ι : Type*} [Fintype ι] (lam : ι → ℝ) (h0 : ∀ i, 0 ≤ lam i) (h1 : ∑ i, lam i = 1) :
    Real.exp (∑ i, lam i * Real.log (lam i)) ≤ ∑ i, lam i * lam i := by
  have h := convexOn_exp.map_sum_le (t := Finset.univ) (w := lam) (p := fun i => Real.log (lam i))
    (fun i _ => h0 i) h1 (fun _ _ => Set.mem_univ _)
  simp only [smul_eq_mul] at h
  refine h.trans (Finset.sum_le_sum fun i _ => ?_)
  rcases (h0 i).eq_or_lt with hi | hi
  · rw [← hi, zero_mul, zero_mul]
  · rw [Real.exp_log hi]

/-- The trace of the square of the density matrix of a window is real and at least `exp (-S)`. -/
theorem purity_ge {d : ℕ} (ω : InfiniteLineState d) (a : ℤ) (m : ℕ) :
    (Matrix.trace (stateDensityMatrix ω a m * stateDensityMatrix ω a m)).im = 0 ∧
      Real.exp (-vnEntropy (stateDensityMatrix ω a m) (stateDensityMatrix_isHermitian ω a m)) ≤
        (Matrix.trace (stateDensityMatrix ω a m * stateDensityMatrix ω a m)).re := by
  have hH := stateDensityMatrix_isHermitian ω a m
  have hdens := stateDensityMatrix_isDensityMatrix ω a m
  let e : (Fin m → Fin d) ≃ Fin (Fintype.card (Fin m → Fin d)) :=
    (Fintype.equivOfCardEq (Fintype.card_fin _)).symm
  have h0 : ∀ i, 0 ≤ hH.eigenvalues₀ i := by
    intro i
    have h := hdens.1.eigenvalues_nonneg (e.symm i)
    have heq : hH.eigenvalues (e.symm i) = hH.eigenvalues₀ i := by
      change hH.eigenvalues₀ (e (e.symm i)) = hH.eigenvalues₀ i
      rw [e.apply_symm_apply]
    rw [← heq]
    exact h
  have h1 : ∑ i, hH.eigenvalues₀ i = 1 := by
    have h := hH.trace_eq_sum_eigenvalues
    rw [hdens.2] at h
    have h2 : ((1 : ℝ) : ℂ) = ((∑ i, hH.eigenvalues i : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum, Complex.ofReal_one]
      exact h
    rw [Complex.ofReal_inj.mp h2]
    exact (Equiv.sum_comp e fun i => hH.eigenvalues₀ i).symm
  rw [trace_mul_self hH]
  refine ⟨Complex.ofReal_im _, ?_⟩
  rw [Complex.ofReal_re]
  unfold vnEntropy
  rw [neg_neg]
  exact exp_sum_le_sum_sq _ h0 h1

/-! ### The swap and the partial trace -/

variable {d K : ℕ}

/-- The sites of the window outside its right half. -/
abbrev Left (K : ℕ) : Type := { k : Fin (2 * K + 1) // k.val < K ∨ K + (K + 1) ≤ k.val }

/-- The configuration with the values `c` on the right half and `x` on the other sites. -/
def lift (c : Fin (K + 1) → Fin d) (x : Left K → Fin d) : Fin (2 * K + 1) → Fin d := fun k =>
  if hk : K ≤ k.val ∧ k.val < K + (K + 1) then c ⟨k.val - K, by omega⟩ else x ⟨k, by omega⟩

/-- A configuration of the window as a pair. -/
def split : (Fin (K + 1) → Fin d) × (Left K → Fin d) ≃ (Fin (2 * K + 1) → Fin d) where
  toFun p := lift p.1 p.2
  invFun σ := (fun j => σ ⟨K + j.val, by omega⟩, fun k => σ k.val)
  left_inv := by
    rintro ⟨c, x⟩
    refine Prod.ext (funext fun j => ?_) (funext fun k => ?_)
    · have hj : K ≤ K + j.val ∧ K + j.val < K + (K + 1) := by omega
      simp [lift, hj]
    · have hk : ¬ (K ≤ k.val.val ∧ k.val.val < K + (K + 1)) := by have := k.2; omega
      simp only [lift, dif_neg hk]
  right_inv := by
    intro σ
    funext k
    by_cases hk : K ≤ k.val ∧ k.val < K + (K + 1)
    · simp only [lift, dif_pos hk]
      congr 1
      exact Fin.ext (by dsimp only; omega)
    · simp only [lift, dif_neg hk]

theorem swap_lift (c c' : Fin (K + 1) → Fin d) (x x' : Left K → Fin d) :
    localSwapRightConfig (lift c x, lift c' x') = (lift c' x, lift c x') := by
  unfold localSwapRightConfig
  refine Prod.ext (funext fun k => ?_) (funext fun k => ?_) <;>
  · have := k.isLt
    by_cases hk : k.val < K
    · have hn : ¬ (K ≤ k.val ∧ k.val < K + (K + 1)) := by omega
      simp only [lift, hk, if_true, dif_neg hn]
    · have hn : K ≤ k.val ∧ k.val < K + (K + 1) := by omega
      simp only [lift, hk, if_false, dif_pos hn]

/-- The expectation of the swap is the trace of the square of the reduced matrix. -/
theorem swap_eval (ρ : LocalObs d (2 * K + 1)) :
    twoCopyEval (tensorTwoCopy ρ ρ) (localSwapRightHalf d K) =
      Matrix.trace (restrictSubinterval K (by omega : K + (K + 1) ≤ 2 * K + 1) ρ *
        restrictSubinterval K (by omega : K + (K + 1) ≤ 2 * K + 1) ρ) := by
  have h1 : twoCopyEval (tensorTwoCopy ρ ρ) (localSwapRightHalf d K) =
      ∑ τ, tensorTwoCopy ρ ρ (localSwapRightConfig τ) τ := by
    unfold twoCopyEval Matrix.trace
    simp only [Matrix.diag_apply, Matrix.mul_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [Finset.sum_eq_single (localSwapRightConfig τ)]
    · simp [localSwapRightHalf]
    · intro σ _ hσ
      simp [localSwapRightHalf, Ne.symm hσ]
    · intro h
      exact absurd (Finset.mem_univ _) h
  have hR : ∀ c c', restrictSubinterval K (by omega : K + (K + 1) ≤ 2 * K + 1) ρ c c' = ∑ x : Left K → Fin d, ρ (lift c x) (lift c' x) :=
    fun c c' => rfl
  rw [h1, Fintype.sum_prod_type]
  rw [← Equiv.sum_comp (split (d := d) (K := K))]
  simp_rw [← Equiv.sum_comp (split (d := d) (K := K)) (fun b => tensorTwoCopy ρ ρ (localSwapRightConfig (_, b)) (_, b))]
  unfold Matrix.trace
  simp only [Matrix.diag_apply, Matrix.mul_apply, hR, Fintype.sum_prod_type]
  have h2 : ∀ (c : Fin (K + 1) → Fin d) (x : Left K → Fin d) (c' : Fin (K + 1) → Fin d) (x' : Left K → Fin d),
      tensorTwoCopy ρ ρ (localSwapRightConfig (split (c, x), split (c', x'))) (split (c, x), split (c', x')) =
        ρ (lift c' x) (lift c x) * ρ (lift c x') (lift c' x') := by
    intro c x c' x'
    change tensorTwoCopy ρ ρ (localSwapRightConfig (lift c x, lift c' x')) (lift c x, lift c' x') = _
    rw [swap_lift]
    rfl
  simp only [h2]
  symm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Left K → Fin d)))]
  refine Finset.sum_congr rfl fun c' _ => ?_
  rw [Finset.sum_mul_sum]

end Swaptrace

/-- The expectation of the swap of the sites `0, …, K` in `ω ⊗ ω` is the purity of the density matrix of these sites, and it is
at least `exp (-S)` with the entropy `S` of the same sites. -/
theorem swap_expectation (d : ℕ) (ω : InfiniteLineState d) (K : ℕ) :
    (twoCopyEval (prodDensity ω K) (localSwapRightHalf d K)).im = 0 ∧
      Real.exp (-vnEntropy (stateDensityMatrix ω 0 (K + 1)) (stateDensityMatrix_isHermitian ω 0 (K + 1))) ≤
        (twoCopyEval (prodDensity ω K) (localSwapRightHalf d K)).re := by
  unfold prodDensity
  rw [Swaptrace.swap_eval, restrictSubinterval_stateDensityMatrix, neg_add_cancel]
  exact Swaptrace.purity_ge ω 0 (K + 1)

end UniqueGroundState1DSpectralGap
