-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import UniqueGroundState1DSpectralGap.Joining.SiteMap
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

@[expose] public section

namespace UniqueGroundState1DSpectralGap

open scoped BigOperators Matrix ComplexOrder Kronecker
open Filter Topology

/-! # A polynomial cut in the spectrum -/

namespace Spectralcut

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℂ}

/-- The coefficient of a vector with respect to an eigenvector of `A`. -/
noncomputable def coef (hA : A.IsHermitian) (i : ι) (w : ι → ℂ) : ℂ :=
  inner ℂ (hA.eigenvectorBasis i) (WithLp.toLp 2 w)

theorem coef_add (hA : A.IsHermitian) (i : ι) (w w' : ι → ℂ) : coef hA i (w + w') = coef hA i w + coef hA i w' :=
  inner_add_right _ _ _

theorem coef_sub (hA : A.IsHermitian) (i : ι) (w w' : ι → ℂ) : coef hA i (w - w') = coef hA i w - coef hA i w' :=
  inner_sub_right _ _ _

theorem coef_smul (hA : A.IsHermitian) (i : ι) (c : ℂ) (w : ι → ℂ) : coef hA i (c • w) = c * coef hA i w :=
  inner_smul_right _ _ _

theorem coef_mulVec (hA : A.IsHermitian) (i : ι) (w : ι → ℂ) : coef hA i (A *ᵥ w) = (hA.eigenvalues i : ℂ) * coef hA i w := by
  have h := hA.mulVec_eigenvectorBasis i
  have h2 : star (WithLp.ofLp (hA.eigenvectorBasis i)) ᵥ* A = star (A *ᵥ WithLp.ofLp (hA.eigenvectorBasis i)) := by
    rw [Matrix.star_mulVec, hA.eq]
  unfold coef
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm, dotProduct_comm (WithLp.ofLp (WithLp.toLp 2 w))]
  simp only
  rw [Matrix.dotProduct_mulVec, h2, h, star_smul, smul_dotProduct]
  simp

theorem coef_aeval (hA : A.IsHermitian) (M : Matrix ι ι ℂ) (m : ι → ℝ)
    (hM : ∀ i w, coef hA i (M *ᵥ w) = (m i : ℂ) * coef hA i w) (P : Polynomial ℝ) (i : ι) (w : ι → ℂ) :
    coef hA i (Polynomial.aeval M P *ᵥ w) = ((P.eval (m i) : ℝ) : ℂ) * coef hA i w := by
  induction P using Polynomial.induction_on generalizing w with
  | C a =>
    rw [Polynomial.aeval_C, Polynomial.eval_C, Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec, Matrix.one_mulVec,
      show a • w = (a : ℂ) • w from (Complex.coe_smul a w).symm, coef_smul]
  | add p q hp hq =>
    rw [map_add, Matrix.add_mulVec, coef_add, hp, hq, Polynomial.eval_add, Complex.ofReal_add, add_mul]
  | monomial n a ih =>
    rw [pow_succ, ← mul_assoc, map_mul, Polynomial.aeval_X, ← Matrix.mulVec_mulVec, ih, hM]
    simp only [Polynomial.eval_mul, Polynomial.eval_X, Complex.ofReal_mul]
    ring

theorem coef_pow (hA : A.IsHermitian) (j : ℕ) (i : ι) (w : ι → ℂ) :
    coef hA i (A ^ j *ᵥ w) = ((hA.eigenvalues i ^ j : ℝ) : ℂ) * coef hA i w := by
  have h := coef_aeval hA A hA.eigenvalues (coef_mulVec hA) (Polynomial.X ^ j) i w
  simpa using h

theorem vecNorm_sq_eq_sum_coef (hA : A.IsHermitian) (w : ι → ℂ) : vecNorm w ^ 2 = ∑ i, ‖coef hA i w‖ ^ 2 :=
  (hA.eigenvectorBasis.sum_sq_norm_inner_right (WithLp.toLp 2 w)).symm

theorem energy_eq_sum_coef (hA : A.IsHermitian) (w : ι → ℂ) :
    (star w ⬝ᵥ (A *ᵥ w)).re = ∑ i, hA.eigenvalues i * ‖coef hA i w‖ ^ 2 := by
  have h1 : star w ⬝ᵥ (A *ᵥ w) = inner ℂ (WithLp.toLp 2 w : EuclideanSpace ℂ ι) (WithLp.toLp 2 (A *ᵥ w)) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  rw [h1, ← hA.eigenvectorBasis.sum_inner_mul_inner, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h2 := coef_mulVec hA i w
  unfold coef at h2 ⊢
  rw [h2, ← inner_conj_symm (WithLp.toLp 2 w) (hA.eigenvectorBasis i), mul_left_comm, Complex.conj_mul', Complex.re_ofReal_mul]
  norm_cast

/-- The exponential moment of the spectral weights. -/
theorem sum_exp_mul_coef_le (hA : A.PosSemidef) (v : ι → ℂ) (C c a : ℝ) (hC : 0 ≤ C) (hc : 0 ≤ c) (ha : 0 < a)
    (hac : 8 * a * c ≤ 1) (hv : ∀ j : ℕ, vecNorm (A ^ j *ᵥ v) ≤ C * c ^ j * (j.factorial : ℝ)) :
    ∑ i, Real.exp (4 * a * hA.1.eigenvalues i) * ‖coef hA.1 i v‖ ^ 2 ≤ 4 * C ^ 2 := by
  set m := hA.1.eigenvalues with hm
  have h1 : HasSum (fun j : ℕ => ∑ i, 2 * ((4 * a * m i) ^ (2 * j) / ((2 * j).factorial : ℝ)) * ‖coef hA.1 i v‖ ^ 2)
      (∑ i, 2 * Real.cosh (4 * a * m i) * ‖coef hA.1 i v‖ ^ 2) :=
    hasSum_sum fun i _ => ((Real.hasSum_cosh (4 * a * m i)).mul_left 2).mul_right _
  have h2 : HasSum (fun j : ℕ => 2 * C ^ 2 * (1 / 4 : ℝ) ^ j) (2 * C ^ 2 * (1 - 1 / 4)⁻¹) :=
    (hasSum_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hterm : ∀ j : ℕ, ∑ i, 2 * ((4 * a * m i) ^ (2 * j) / ((2 * j).factorial : ℝ)) * ‖coef hA.1 i v‖ ^ 2 ≤
      2 * C ^ 2 * (1 / 4 : ℝ) ^ j := by
    intro j
    have h3 : ∑ i, 2 * ((4 * a * m i) ^ (2 * j) / ((2 * j).factorial : ℝ)) * ‖coef hA.1 i v‖ ^ 2 =
        2 * (4 * a) ^ (2 * j) / ((2 * j).factorial : ℝ) * vecNorm (A ^ j *ᵥ v) ^ 2 := by
      rw [vecNorm_sq_eq_sum_coef hA.1, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have h8 : ‖coef hA.1 i (A ^ j *ᵥ v)‖ ^ 2 = m i ^ (2 * j) * ‖coef hA.1 i v‖ ^ 2 := by
        rw [coef_pow, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, ← pow_mul, mul_comm j 2]
      rw [h8, mul_pow (4 * a) (m i)]
      ring
    have hfac : ((j.factorial : ℝ)) ^ 2 ≤ ((2 * j).factorial : ℝ) := by
      have := Nat.le_of_dvd (Nat.factorial_pos _) (Nat.factorial_mul_factorial_dvd_factorial_add j j)
      rw [← two_mul] at this
      calc ((j.factorial : ℝ)) ^ 2 = ((j.factorial * j.factorial : ℕ) : ℝ) := by push_cast; ring
        _ ≤ _ := by exact_mod_cast this
    have h4 : vecNorm (A ^ j *ᵥ v) ^ 2 ≤ (C * c ^ j * (j.factorial : ℝ)) ^ 2 := by
      have : 0 ≤ vecNorm (A ^ j *ᵥ v) := norm_nonneg _
      gcongr
      exact hv j
    have hpos : (0 : ℝ) < ((2 * j).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
    have h5 : (4 * a * c) ^ (2 * j) ≤ (1 / 4 : ℝ) ^ j := by
      have : (4 * a * c) ≤ 1 / 2 := by linarith
      calc (4 * a * c) ^ (2 * j) ≤ (1 / 2 : ℝ) ^ (2 * j) := by gcongr
        _ = (1 / 4 : ℝ) ^ j := by rw [pow_mul]; norm_num
    rw [h3]
    calc 2 * (4 * a) ^ (2 * j) / ((2 * j).factorial : ℝ) * vecNorm (A ^ j *ᵥ v) ^ 2
        ≤ 2 * (4 * a) ^ (2 * j) / ((2 * j).factorial : ℝ) * (C * c ^ j * (j.factorial : ℝ)) ^ 2 := by gcongr
      _ = 2 * C ^ 2 * (4 * a * c) ^ (2 * j) * (((j.factorial : ℝ)) ^ 2 / ((2 * j).factorial : ℝ)) := by
          have h9 : (C * c ^ j * (j.factorial : ℝ)) ^ 2 = C ^ 2 * c ^ (2 * j) * (j.factorial : ℝ) ^ 2 := by ring
          rw [h9, mul_pow (4 * a) c]
          ring
      _ ≤ 2 * C ^ 2 * (4 * a * c) ^ (2 * j) * 1 := by
          gcongr
          exact (div_le_one hpos).mpr hfac
      _ ≤ 2 * C ^ 2 * (1 / 4 : ℝ) ^ j := by rw [mul_one]; gcongr
  have h6 := hasSum_le hterm h1 h2
  have h7 : ∑ i, Real.exp (4 * a * m i) * ‖coef hA.1 i v‖ ^ 2 ≤ ∑ i, 2 * Real.cosh (4 * a * m i) * ‖coef hA.1 i v‖ ^ 2 := by
    refine Finset.sum_le_sum fun i _ => ?_
    have : Real.exp (4 * a * m i) ≤ 2 * Real.cosh (4 * a * m i) := by
      rw [Real.cosh_eq]
      linarith [Real.exp_pos (-(4 * a * m i))]
    gcongr
  refine h7.trans (h6.trans ?_)
  nlinarith [sq_nonneg C]

end Spectralcut

open Spectralcut in
/-- Let `A` be positive and let the vectors `A^j v` grow at most like `C c^j j!`. A polynomial `P` that approximates, with the weight `exp (a |t|)`, a function
that is `0` on the negative axis and `1` from `g / 2` on, almost kills `v` when it is applied to `-A`, and it removes from `v` the part of high energy
when it is applied to `A`. -/
theorem spectral_cut {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) (hA : A.PosSemidef) (v : ι → ℂ)
    (C c a e g : ℝ) (hC : 0 ≤ C) (hc : 0 ≤ c) (ha : 0 < a) (hac : 8 * a * c ≤ 1) (he : 0 ≤ e) (hg : 0 ≤ g)
    (hv : ∀ j : ℕ, vecNorm (A ^ j *ᵥ v) ≤ C * c ^ j * (j.factorial : ℝ))
    (F : ℝ → ℝ) (hF₀ : ∀ t ≤ 0, F t = 0) (hF₁ : ∀ t, g / 2 ≤ t → F t = 1)
    (P : Polynomial ℝ) (hP : ∀ t, |F t - P.eval t| ≤ e * Real.exp (a * |t|)) :
    vecNorm (Polynomial.aeval (-A) P *ᵥ v) ≤ 2 * C * e ∧
      let u := v - Polynomial.aeval A P *ᵥ v
      (star u ⬝ᵥ (A *ᵥ u)).re ≤ g / 2 * vecNorm u ^ 2 + 2 * C ^ 2 * e ^ 2 / a := by
  have hS := sum_exp_mul_coef_le hA v C c a hC hc ha hac hv
  have hm : ∀ i, 0 ≤ hA.1.eigenvalues i := hA.eigenvalues_nonneg
  constructor
  · have hneg : ∀ i w, coef hA.1 i ((-A) *ᵥ w) = ((-hA.1.eigenvalues i : ℝ) : ℂ) * coef hA.1 i w := by
      intro i w
      rw [Matrix.neg_mulVec, ← neg_one_smul ℂ (A *ᵥ w), coef_smul, coef_mulVec]
      push_cast
      ring
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp ?_
    change vecNorm _ ^ 2 ≤ _
    rw [vecNorm_sq_eq_sum_coef hA.1]
    calc ∑ i, ‖coef hA.1 i (Polynomial.aeval (-A) P *ᵥ v)‖ ^ 2
        ≤ ∑ i, e ^ 2 * (Real.exp (4 * a * hA.1.eigenvalues i) * ‖coef hA.1 i v‖ ^ 2) := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [coef_aeval hA.1 (-A) (fun i => -hA.1.eigenvalues i) hneg, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs]
          have h1 := hP (-hA.1.eigenvalues i)
          rw [hF₀ _ (by linarith [hm i]), zero_sub, abs_neg, abs_neg, abs_of_nonneg (hm i)] at h1
          have h2 : |P.eval (-hA.1.eigenvalues i)| ^ 2 ≤ e ^ 2 * Real.exp (4 * a * hA.1.eigenvalues i) := by
            calc |P.eval (-hA.1.eigenvalues i)| ^ 2 ≤ (e * Real.exp (a * hA.1.eigenvalues i)) ^ 2 := by gcongr
              _ = e ^ 2 * Real.exp (2 * (a * hA.1.eigenvalues i)) := by rw [mul_pow, ← Real.exp_nat_mul]; norm_num
              _ ≤ e ^ 2 * Real.exp (4 * a * hA.1.eigenvalues i) :=
                mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [mul_nonneg ha.le (hm i)])) (sq_nonneg e)
          calc _ ≤ (e ^ 2 * Real.exp (4 * a * hA.1.eigenvalues i)) * ‖coef hA.1 i v‖ ^ 2 := by gcongr
            _ = _ := by ring
      _ = e ^ 2 * ∑ i, Real.exp (4 * a * hA.1.eigenvalues i) * ‖coef hA.1 i v‖ ^ 2 := by rw [Finset.mul_sum]
      _ ≤ e ^ 2 * (4 * C ^ 2) := by gcongr
      _ = (2 * C * e) ^ 2 := by ring
  · intro u
    rw [energy_eq_sum_coef hA.1, vecNorm_sq_eq_sum_coef hA.1, Finset.mul_sum]
    have hu : ∀ i, coef hA.1 i u = ((1 - P.eval (hA.1.eigenvalues i) : ℝ) : ℂ) * coef hA.1 i v := by
      intro i
      rw [coef_sub, coef_aeval hA.1 A hA.1.eigenvalues (coef_mulVec hA.1)]
      push_cast
      ring
    have hterm : ∀ i, hA.1.eigenvalues i * ‖coef hA.1 i u‖ ^ 2 ≤
        g / 2 * ‖coef hA.1 i u‖ ^ 2 + e ^ 2 / (2 * a) * (Real.exp (4 * a * hA.1.eigenvalues i) * ‖coef hA.1 i v‖ ^ 2) := by
      intro i
      rcases le_total (hA.1.eigenvalues i) (g / 2) with h | h
      · have h1 : 0 ≤ e ^ 2 / (2 * a) * (Real.exp (4 * a * hA.1.eigenvalues i) * ‖coef hA.1 i v‖ ^ 2) := by positivity
        have h2 : hA.1.eigenvalues i * ‖coef hA.1 i u‖ ^ 2 ≤ g / 2 * ‖coef hA.1 i u‖ ^ 2 := by gcongr
        linarith
      · have h1 := hP (hA.1.eigenvalues i)
        rw [hF₁ _ h, abs_of_nonneg (hm i)] at h1
        have h2 : ‖coef hA.1 i u‖ ^ 2 ≤ e ^ 2 * Real.exp (2 * (a * hA.1.eigenvalues i)) * ‖coef hA.1 i v‖ ^ 2 := by
          rw [hu, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs]
          have h3 : |1 - P.eval (hA.1.eigenvalues i)| ^ 2 ≤ e ^ 2 * Real.exp (2 * (a * hA.1.eigenvalues i)) := by
            calc |1 - P.eval (hA.1.eigenvalues i)| ^ 2 ≤ (e * Real.exp (a * hA.1.eigenvalues i)) ^ 2 := by gcongr
              _ = e ^ 2 * Real.exp (2 * (a * hA.1.eigenvalues i)) := by rw [mul_pow, ← Real.exp_nat_mul]; norm_num
          gcongr
        have h4 : 2 * a * hA.1.eigenvalues i ≤ Real.exp (2 * (a * hA.1.eigenvalues i)) := by
          have := Real.add_one_le_exp (2 * (a * hA.1.eigenvalues i))
          linarith
        have h5 : hA.1.eigenvalues i ≤ 1 / (2 * a) * Real.exp (2 * (a * hA.1.eigenvalues i)) := by
          rw [one_div, inv_mul_eq_div, le_div_iff₀ (by positivity)]
          linarith
        have h6 : Real.exp (4 * a * hA.1.eigenvalues i) =
            Real.exp (2 * (a * hA.1.eigenvalues i)) * Real.exp (2 * (a * hA.1.eigenvalues i)) := by
          rw [← Real.exp_add]; congr 1; ring
        have h7 : 0 ≤ g / 2 * ‖coef hA.1 i u‖ ^ 2 := by positivity
        calc hA.1.eigenvalues i * ‖coef hA.1 i u‖ ^ 2
            ≤ (1 / (2 * a) * Real.exp (2 * (a * hA.1.eigenvalues i))) *
                (e ^ 2 * Real.exp (2 * (a * hA.1.eigenvalues i)) * ‖coef hA.1 i v‖ ^ 2) :=
              mul_le_mul h5 h2 (by positivity) (by positivity)
          _ = e ^ 2 / (2 * a) * (Real.exp (4 * a * hA.1.eigenvalues i) * ‖coef hA.1 i v‖ ^ 2) := by rw [h6]; ring
          _ ≤ _ := le_add_of_nonneg_left h7
    refine (Finset.sum_le_sum fun i _ => hterm i).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum _ _ (e ^ 2 / (2 * a))]
    have h8 : e ^ 2 / (2 * a) * ∑ i, Real.exp (4 * a * hA.1.eigenvalues i) * ‖coef hA.1 i v‖ ^ 2 ≤ 2 * C ^ 2 * e ^ 2 / a := by
      calc _ ≤ e ^ 2 / (2 * a) * (4 * C ^ 2) := by gcongr
        _ = 2 * C ^ 2 * e ^ 2 / a := by field_simp; ring
    linarith

end UniqueGroundState1DSpectralGap
