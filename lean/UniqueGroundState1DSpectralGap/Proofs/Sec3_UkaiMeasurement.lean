-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import UniqueGroundState1DSpectralGap.Proofs.Eq14_Compactness
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

namespace UniqueGroundState1DSpectralGap

open scoped BigOperators Matrix ComplexOrder

/-!
This file proves trace positivity and state seminorm inequalities for positive semidefinite matrices.
The main results are `trace_posSemidef_mul_nonneg`, `state_cauchy_schwarz`,
and `stateSemiNorm_mul_le_of_contraction`.
-/

/-!
The next result shows that the trace of a product of positive semidefinite matrices is real and nonnegative.
-/

/-! ### Part 2: State Seminorm `‖X‖_ρ = √(Tr(ρ Xᴴ X))`, Cauchy–Schwarz & Ukai Effect Bounds -/

private theorem trace_posSemidef_mul_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ A : Matrix ι ι ℂ} (hρ : ρ.PosSemidef) (hA : A.PosSemidef) :
    (Matrix.trace (ρ * A)).im = 0 ∧ 0 ≤ (Matrix.trace (ρ * A)).re := by
  let hH := hρ.isHermitian
  let U := (hH.eigenvectorUnitary : Matrix ι ι ℂ)
  have hst : ρ = U * Matrix.diagonal (fun k => ((hH.eigenvalues k : ℝ) : ℂ)) * Uᴴ := by
    simpa [U, Unitary.conjStarAlgAut_apply, Function.comp_def, Matrix.star_eq_conjTranspose]
      using hH.spectral_theorem
  have htr : Matrix.trace (ρ * A) =
      ∑ k, ((hH.eigenvalues k : ℝ) : ℂ) * (star (fun σ => U σ k) ⬝ᵥ (A *ᵥ (fun σ => U σ k))) := by
    conv_lhs => rw [hst]
    rw [Matrix.mul_assoc, Matrix.trace_mul_cycle]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.diagonal_apply,
      Matrix.conjTranspose_apply, dotProduct, Matrix.mulVec, Pi.star_apply]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [Finset.sum_eq_single k]
    · simp only [↓reduceIte, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun σ _ => Finset.sum_congr rfl (fun τ _ => by ring))
    · intro j _ hjk; simp [hjk]
    · intro h; exact absurd (Finset.mem_univ k) h
  rw [htr, Complex.im_sum, Complex.re_sum]
  have hterm : ∀ k, (((hH.eigenvalues k : ℝ) : ℂ) *
      (star (fun σ => U σ k) ⬝ᵥ (A *ᵥ (fun σ => U σ k)))).im = 0 ∧
      0 ≤ (((hH.eigenvalues k : ℝ) : ℂ) *
      (star (fun σ => U σ k) ⬝ᵥ (A *ᵥ (fun σ => U σ k)))).re := by
    intro k
    have hq := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hA).2 (fun σ => U σ k)
    rw [Complex.le_def] at hq
    rw [Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, ← hq.2]
    exact ⟨by simp, by simp; exact mul_nonneg (hρ.eigenvalues_nonneg k) hq.1⟩
  exact ⟨Finset.sum_eq_zero (fun k _ => (hterm k).1), Finset.sum_nonneg (fun k _ => (hterm k).2)⟩

/-- Raw expression `√(Tr(ρ Xᴴ X).re)` (defines a state seminorm when `ρ.PosSemidef`,
as required by `state_cauchy_schwarz`). -/
noncomputable def stateSemiNorm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ X : Matrix ι ι ℂ) : ℝ :=
  Real.sqrt (Matrix.trace (ρ * (Xᴴ * X))).re

/-- Cauchy–Schwarz inequality for `Tr(ρ Xᴴ Y)` with any `PosSemidef` matrix `ρ`. -/
theorem state_cauchy_schwarz {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ : Matrix ι ι ℂ} (hρ : ρ.PosSemidef) (X Y : Matrix ι ι ℂ) :
    ‖Matrix.trace (ρ * (Xᴴ * Y))‖ ≤ stateSemiNorm ρ X * stateSemiNorm ρ Y := by
  let a : ℝ := (Matrix.trace (ρ * (Xᴴ * X))).re
  let b : ℝ := (Matrix.trace (ρ * (Yᴴ * Y))).re
  have ha : 0 ≤ a := (trace_posSemidef_mul_nonneg hρ (Matrix.posSemidef_conjTranspose_mul_self X)).2
  have hb : 0 ≤ b := (trace_posSemidef_mul_nonneg hρ (Matrix.posSemidef_conjTranspose_mul_self Y)).2
  let c : ℂ := Matrix.trace (ρ * (Xᴴ * Y))
  have hsym : Matrix.trace (ρ * (Yᴴ * X)) = star c := by
    dsimp only [c]
    have htr : Matrix.trace (ρ * (Xᴴ * Y)) = star (Matrix.trace ((ρ * (Xᴴ * Y))ᴴ)) := by
      simp only [Matrix.trace, Matrix.diag, Matrix.conjTranspose_apply, star_sum, star_star]
    rw [htr, star_star, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, hρ.isHermitian.eq, Matrix.trace_mul_comm]
  by_cases hc : c = 0
  · change ‖c‖ ≤ stateSemiNorm ρ X * stateSemiNorm ρ Y
    rw [hc, norm_zero]
    exact mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  · let v : ℂ := c / (‖c‖ : ℂ)
    have hne : (‖c‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hc)
    have hv_mul : star v * c = (‖c‖ : ℂ) := by
      dsimp only [v]
      rw [star_div₀, Complex.star_def, Complex.conj_ofReal, div_mul_eq_mul_div,
        Complex.conj_mul', ← Complex.ofReal_pow]
      push_cast; field_simp [hne]
    have hv_sq : star v * v = 1 := by
      dsimp only [v]
      rw [star_div₀, Complex.star_def, Complex.conj_ofReal, div_mul_div_comm,
        Complex.conj_mul', ← Complex.ofReal_pow]
      push_cast; field_simp [hne]
    have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * a - 2 * t * ‖c‖ + b := by
      intro t
      let Z : Matrix ι ι ℂ := ((t : ℂ) * v) • X - Y
      have hZ_nn := (trace_posSemidef_mul_nonneg hρ (Matrix.posSemidef_conjTranspose_mul_self Z)).2
      have hZ_exp : Matrix.trace (ρ * (Zᴴ * Z)) =
          ((t ^ 2 : ℝ) : ℂ) * Matrix.trace (ρ * (Xᴴ * X)) -
          ((2 * t * ‖c‖ : ℝ) : ℂ) + Matrix.trace (ρ * (Yᴴ * Y)) := by
        have hmul : Zᴴ * Z =
            ((t ^ 2 : ℝ) : ℂ) • (Xᴴ * X) - ((t : ℂ) * star v) • (Xᴴ * Y) -
            ((t : ℂ) * v) • (Yᴴ * X) + Yᴴ * Y := by
          dsimp only [Z]
          rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.sub_mul, Matrix.mul_sub,
            Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
            smul_smul, star_mul, Complex.star_def, Complex.conj_ofReal]
          have hcoef : (starRingEnd ℂ) v * (t : ℂ) * ((t : ℂ) * v) = ((t ^ 2 : ℝ) : ℂ) := by
            have : (starRingEnd ℂ) v * (t : ℂ) * ((t : ℂ) * v) = (t : ℂ) * (t : ℂ) * (star v * v) := by
              rw [Complex.star_def]; ring
            rw [this, hv_sq, mul_one, Complex.ofReal_pow, sq]
          have h1 : (starRingEnd ℂ) v * (t : ℂ) = (t : ℂ) * (starRingEnd ℂ) v := by ring
          rw [hcoef, h1]
          abel
        rw [hmul, Matrix.mul_add, Matrix.mul_sub, Matrix.mul_sub, Matrix.trace_add, Matrix.trace_sub,
          Matrix.trace_sub, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_smul,
          Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
        change ((t ^ 2 : ℝ) : ℂ) * Matrix.trace (ρ * (Xᴴ * X)) -
            (t : ℂ) * star v * c - (t : ℂ) * v * Matrix.trace (ρ * (Yᴴ * X)) +
            Matrix.trace (ρ * (Yᴴ * Y)) = _
        rw [hsym]
        have h2 : (t : ℂ) * star v * c = (t : ℂ) * (‖c‖ : ℂ) := by rw [mul_assoc, hv_mul]
        have h3 : (t : ℂ) * v * star c = (t : ℂ) * (‖c‖ : ℂ) := by
          have : v * star c = star (star v * c) := by simp [mul_comm]
          rw [mul_assoc, this, hv_mul, Complex.star_def, Complex.conj_ofReal]
        rw [h2, h3]; push_cast; ring
      rw [hZ_exp] at hZ_nn
      simp only [Complex.add_re, Complex.sub_re, Complex.re_ofReal_mul, Complex.ofReal_re] at hZ_nn
      exact hZ_nn
    have hsq_le : ‖c‖ ^ 2 ≤ a * b := by
      rcases eq_or_lt_of_le ha with ha0 | ha_pos
      · exfalso
        have hcn : 0 < ‖c‖ := norm_pos_iff.mpr hc
        have h1 := hquad ((b + 1) / (2 * ‖c‖))
        rw [← ha0, mul_zero, zero_sub] at h1
        have heq : 2 * ((b + 1) / (2 * ‖c‖)) * ‖c‖ = b + 1 := by field_simp [ne_of_gt hcn]
        linarith
      · have h1 := hquad (‖c‖ / a)
        have heq : (‖c‖ / a) ^ 2 * a - 2 * (‖c‖ / a) * ‖c‖ = -(‖c‖ ^ 2 / a) := by
          field_simp [ne_of_gt ha_pos]; ring
        rw [heq] at h1
        have h2 : ‖c‖ ^ 2 / a ≤ b := by linarith
        linarith [(div_le_iff₀ ha_pos).mp h2]
    have hprod : (stateSemiNorm ρ X * stateSemiNorm ρ Y) ^ 2 = a * b := by
      unfold stateSemiNorm
      rw [mul_pow, Real.sq_sqrt ha, Real.sq_sqrt hb]
    exact le_of_sq_le_sq (by linarith) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

/-- Contraction monotonicity for `stateSemiNorm` when `ρ.PosSemidef`: if `Bᴴ * B ≤ 1`, then `‖B * X‖_ρ ≤ ‖X‖_ρ`. -/
theorem stateSemiNorm_mul_le_of_contraction {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ B : Matrix ι ι ℂ} (hρ : ρ.PosSemidef) (hB : ((1 : Matrix ι ι ℂ) - Bᴴ * B).PosSemidef)
    (X : Matrix ι ι ℂ) :
    stateSemiNorm ρ (B * X) ≤ stateSemiNorm ρ X := by
  have hdiff : (Xᴴ * X - (B * X)ᴴ * (B * X)).PosSemidef := by
    have heq : Xᴴ * X - (B * X)ᴴ * (B * X) = Xᴴ * (1 - Bᴴ * B) * X := by
      rw [Matrix.conjTranspose_mul]
      noncomm_ring
    rw [heq]
    exact hB.conjTranspose_mul_mul_same X
  have hnn := (trace_posSemidef_mul_nonneg hρ hdiff).2
  rw [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re] at hnn
  exact Real.sqrt_le_sqrt (by linarith)

-- End of the namespace.

end UniqueGroundState1DSpectralGap
