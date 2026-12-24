-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import UniqueGroundState1DSpectralGap.Proofs.Sec4_Filter
public import UniqueGroundState1DSpectralGap.Proofs.Sec4_LiebRobinson
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

@[expose] public section

namespace UniqueGroundState1DSpectralGap

open scoped BigOperators Matrix ComplexOrder Matrix.Norms.L2Operator
open Filter Topology MeasureTheory

/-! ## Section 4 (Part 4b): Matrix filter operators `F_s(A)`, `D_s(A)`, Eq. (8), and `[F_s(A), P_s] = 0`

Builds on `Sec4_LiebRobinson` (Eq. (7) + spectral `heisenbergEvol`) and `Sec4_Filter`
(`filterW`, `filterPrimW`, `filter_moment_bound`, `filterW_fourier_zero_of_abs_ge`, `filter_ibp_exp`).
For `h > 0`:
1. `filterOp h hH A` (`F_H(A)`) and `filterDerivOp h hH A` (`D_H(A)`): additivity, finite sums,
   preservation of Hermiticity, and action on scalar multiples of the identity (both operators),
   plus Lipschitz continuity in `H` for `filterDerivOp`.
2. `filterOp_and_deriv_bounds`: given `h > 0`, `M ≥ 0`, `3 ≤ L`, positive site dimensions, a
   Hamiltonian equal to a real scalar shift plus Hermitian nearest-neighbor edge terms of norm
   `≤ M + 1`, and `A` supported on edge `x`, bounds `opNorm` and `L_{7,x}` by `opNorm A * flowConstB M h`.
3. `filterOp_eq_add_comm`: **Equation (8)** `F_H(A) = A + i [D_H(A), H]` for `h > 0`, directly from
   `filter_ibp_exp` in the eigenbasis of `H`.
4. `filterOp_comm_groundProj`: `[F_H(A), P₀] = 0` for `h > 0`, `2 ≤ Fintype.card ι`, and
   `h < e₁ - e₀`, directly from `filterW_fourier_zero_of_abs_ge`.
-/

/-- Filtered operator `F_H(A) = ∫ w(t) τ_t(A) dt`. -/
noncomputable def filterOp {ι : Type*} [Fintype ι] [DecidableEq ι]
    (h : ℝ) {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (A : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  ∫ t : ℝ, (filterW h t : ℂ) • heisenbergEvol hH t A

/-- Spectral-flow generator operator `D_H(A) = ∫ W(t) τ_t(A) dt`. -/
noncomputable def filterDerivOp {ι : Type*} [Fintype ι] [DecidableEq ι]
    (h : ℝ) {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (A : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  ∫ t : ℝ, (filterPrimW h t : ℂ) • heisenbergEvol hH t A

theorem continuous_heisenbergEvol {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (A : Matrix ι ι ℂ) :
    Continuous (fun t : ℝ => heisenbergEvol hH t A) := by
  have h1 : Continuous (heisenbergUnitary hH) :=
    continuous_iff_continuousAt.mpr (fun t => (hasDerivAt_heisenbergUnitary hH t).continuousAt)
  have h2 : Continuous (fun t => (heisenbergUnitary hH t)ᴴ) :=
    continuous_iff_continuousAt.mpr (fun t => (hasDerivAt_conjTranspose (hasDerivAt_heisenbergUnitary hH t)).continuousAt)
  exact (h1.fun_mul continuous_const).fun_mul h2

theorem integrable_real_smul_heisenbergEvol {ι : Type*} [Fintype ι] [DecidableEq ι]
    {φ : ℝ → ℝ} (hφ : Integrable φ) {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (A : Matrix ι ι ℂ) :
    Integrable (fun t : ℝ => (φ t : ℂ) • heisenbergEvol hH t A) := by
  refine (hφ.norm.mul_const (opNorm A)).mono' ?_ (Eventually.of_forall (fun t => ?_))
  · exact (Complex.continuous_ofReal.comp_aestronglyMeasurable hφ.aestronglyMeasurable).smul
      (continuous_heisenbergEvol hH A).aestronglyMeasurable
  · rw [l2_norm_eq_opNorm, opNorm_smul, Complex.norm_real, opNorm_heisenbergEvol hH t A]

theorem heisenbergEvol_isHermitian {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (t : ℝ) {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    (heisenbergEvol hH t A).IsHermitian := by
  unfold heisenbergEvol
  rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, hA.eq, Matrix.mul_assoc]

/-- Real-weighted Bochner integral of Hermitian matrices is Hermitian. -/
theorem integral_real_smul_isHermitian {ι : Type*} [Fintype ι] [DecidableEq ι]
    {w : ℝ → ℝ} {f : ℝ → Matrix ι ι ℂ}
    (hint : Integrable (fun t : ℝ => (w t : ℂ) • f t))
    (hherm : ∀ t : ℝ, (f t).IsHermitian) :
    (∫ t : ℝ, (w t : ℂ) • f t).IsHermitian := by
  ext i j
  have hentry : ∀ a b, (∫ t : ℝ, (w t : ℂ) • f t) a b = ∫ t : ℝ, (w t : ℂ) * f t a b := by
    intro a b
    let proj : Matrix ι ι ℂ →L[ℂ] ℂ :=
      ({ toFun := fun M => M a b
         map_add' := fun _ _ => rfl
         map_smul' := fun _ _ => rfl } : Matrix ι ι ℂ →ₗ[ℂ] ℂ).toContinuousLinearMap
    exact (proj.integral_comp_comm hint).symm
  change star ((∫ t : ℝ, (w t : ℂ) • f t) j i) = (∫ t : ℝ, (w t : ℂ) • f t) i j
  rw [hentry j i, hentry i j]
  have hstar : star (∫ t : ℝ, (w t : ℂ) * f t j i) = ∫ t : ℝ, star ((w t : ℂ) * f t j i) := by
    change Complex.conjCLE (∫ t : ℝ, (w t : ℂ) * f t j i) =
      ∫ t : ℝ, Complex.conjCLE ((w t : ℂ) * f t j i)
    exact (Complex.conjCLE.integral_comp_comm (fun t => (w t : ℂ) * f t j i)).symm
  rw [hstar]
  refine integral_congr_ae (Eventually.of_forall (fun t => ?_))
  dsimp only
  rw [star_mul']
  have hconj_w : star (w t : ℂ) = (w t : ℂ) := by simp [Complex.star_def]
  have hij : star (f t j i) = f t i j := by
    simpa [Matrix.conjTranspose_apply] using congrFun (congrFun (hherm t).eq i) j
  rw [hconj_w, hij, mul_comm]

theorem filterOp_isHermitian {ι : Type*} [Fintype ι] [DecidableEq ι]
    {h : ℝ} (hh : 0 < h) {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    (filterOp h hH A).IsHermitian :=
  integral_real_smul_isHermitian (integrable_real_smul_heisenbergEvol (filterW_integrable hh) hH A)
    (fun t => heisenbergEvol_isHermitian hH t hA)

theorem filterDerivOp_isHermitian {ι : Type*} [Fintype ι] [DecidableEq ι]
    {h : ℝ} (hh : 0 < h) {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    (filterDerivOp h hH A).IsHermitian :=
  integral_real_smul_isHermitian (integrable_real_smul_heisenbergEvol (filterPrimW_integrable hh) hH A)
    (fun t => heisenbergEvol_isHermitian hH t hA)

theorem filterOp_add {ι : Type*} [Fintype ι] [DecidableEq ι]
    {h : ℝ} (hh : 0 < h) {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (A B : Matrix ι ι ℂ) :
    filterOp h hH (A + B) = filterOp h hH A + filterOp h hH B := by
  unfold filterOp
  have hfn : (fun t : ℝ => (filterW h t : ℂ) • heisenbergEvol hH t (A + B)) =
      fun t => (filterW h t : ℂ) • heisenbergEvol hH t A + (filterW h t : ℂ) • heisenbergEvol hH t B := by
    ext t i j; simp [heisenbergEvol, Matrix.mul_add, Matrix.add_mul, mul_add]
  rw [hfn, integral_add (integrable_real_smul_heisenbergEvol (filterW_integrable hh) hH A)
    (integrable_real_smul_heisenbergEvol (filterW_integrable hh) hH B)]

theorem filterDerivOp_add {ι : Type*} [Fintype ι] [DecidableEq ι]
    {h : ℝ} (hh : 0 < h) {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (A B : Matrix ι ι ℂ) :
    filterDerivOp h hH (A + B) = filterDerivOp h hH A + filterDerivOp h hH B := by
  unfold filterDerivOp
  have hfn : (fun t : ℝ => (filterPrimW h t : ℂ) • heisenbergEvol hH t (A + B)) =
      fun t => (filterPrimW h t : ℂ) • heisenbergEvol hH t A + (filterPrimW h t : ℂ) • heisenbergEvol hH t B := by
    ext t i j; simp [heisenbergEvol, Matrix.mul_add, Matrix.add_mul, mul_add]
  rw [hfn, integral_add (integrable_real_smul_heisenbergEvol (filterPrimW_integrable hh) hH A)
    (integrable_real_smul_heisenbergEvol (filterPrimW_integrable hh) hH B)]

theorem filterOp_sum {ι α : Type*} [Fintype ι] [DecidableEq ι]
    {h : ℝ} (hh : 0 < h) {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
    (s : Finset α) (f : α → Matrix ι ι ℂ) :
    filterOp h hH (∑ a ∈ s, f a) = ∑ a ∈ s, filterOp h hH (f a) := by
  classical
  induction s using Finset.induction with
  | empty => simp [filterOp, heisenbergEvol]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, filterOp_add hh hH, ih]

theorem filterDerivOp_sum {ι α : Type*} [Fintype ι] [DecidableEq ι]
    {h : ℝ} (hh : 0 < h) {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
    (s : Finset α) (f : α → Matrix ι ι ℂ) :
    filterDerivOp h hH (∑ a ∈ s, f a) = ∑ a ∈ s, filterDerivOp h hH (f a) := by
  classical
  induction s using Finset.induction with
  | empty => simp [filterDerivOp, heisenbergEvol]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, filterDerivOp_add hh hH, ih]

theorem filterOp_scalar {ι : Type*} [Fintype ι] [DecidableEq ι]
    {h : ℝ} (hh : 0 < h) {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (c : ℂ) :
    filterOp h hH (c • (1 : Matrix ι ι ℂ)) = c • 1 := by
  unfold filterOp
  have hfn : (fun t : ℝ => (filterW h t : ℂ) • heisenbergEvol hH t (c • 1)) =
      fun t => (filterW h t : ℂ) • (c • (1 : Matrix ι ι ℂ)) := by
    funext t
    have hu := heisenbergUnitary_unitary hH t
    simp [heisenbergEvol, Matrix.mul_smul, Matrix.smul_mul, hu.1]
  rw [hfn, integral_smul_const, integral_complex_ofReal, filterW_integral_eq_one hh]
  simp

theorem filterDerivOp_scalar {ι : Type*} [Fintype ι] [DecidableEq ι]
    {h : ℝ} (hh : 0 < h) {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (c : ℂ) :
    filterDerivOp h hH (c • (1 : Matrix ι ι ℂ)) = 0 := by
  unfold filterDerivOp
  have hfn : (fun t : ℝ => (filterPrimW h t : ℂ) • heisenbergEvol hH t (c • 1)) =
      fun t => (filterPrimW h t : ℂ) • (c • (1 : Matrix ι ι ℂ)) := by
    funext t
    have hu := heisenbergUnitary_unitary hH t
    simp [heisenbergEvol, Matrix.mul_smul, Matrix.smul_mul, hu.1]
  rw [hfn, integral_smul_const, integral_complex_ofReal]
  have hodd : ∫ t : ℝ, filterPrimW h t = 0 := by
    have hneg : ∫ t : ℝ, filterPrimW h (-t) = ∫ t : ℝ, filterPrimW h t := by
      simpa using Measure.integral_comp_mul_left (g := filterPrimW h) (-1 : ℝ)
    have hae : (fun t : ℝ => filterPrimW h (-t)) =ᵐ[volume] fun t : ℝ => -filterPrimW h t := by
      filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with t ht
      exact filterPrimW_odd_ne_zero hh ht
    rw [integral_congr_ae hae, integral_neg] at hneg
    linarith
  rw [hodd]; simp

/-- Eigenbasis entry formula for `∫ (φ t : ℂ) • heisenbergEvol hH t A`. -/
theorem eigenbasis_entry_integral_heisenbergEvol {ι : Type*} [Fintype ι] [DecidableEq ι]
    {φ : ℝ → ℝ} (hφ : Integrable φ) {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (A : Matrix ι ι ℂ)
    (j k : ι) :
    let U : Matrix ι ι ℂ := (hH.eigenvectorUnitary : Matrix ι ι ℂ)
    (Uᴴ * (∫ t : ℝ, (φ t : ℂ) • heisenbergEvol hH t A) * U) j k =
      (∫ t : ℝ, Complex.exp (Complex.I * ((hH.eigenvalues j - hH.eigenvalues k : ℝ) : ℂ) * (t : ℂ)) *
        (φ t : ℂ)) * (Uᴴ * A * U) j k := by
  let U : Matrix ι ι ℂ := (hH.eigenvectorUnitary : Matrix ι ι ℂ)
  have hU2 : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.property
  let proj : Matrix ι ι ℂ →L[ℂ] ℂ :=
    ({ toFun := fun M => (Uᴴ * M * U) j k
       map_add' := fun X Y => by simp [Matrix.mul_add, Matrix.add_mul]
       map_smul' := fun c X => by rw [Matrix.mul_smul, Matrix.smul_mul]; rfl } :
      Matrix ι ι ℂ →ₗ[ℂ] ℂ).toContinuousLinearMap
  change proj (∫ t : ℝ, (φ t : ℂ) • heisenbergEvol hH t A) = _
  rw [← proj.integral_comp_comm (integrable_real_smul_heisenbergEvol hφ hH A), ← integral_mul_const]
  refine integral_congr_ae (Eventually.of_forall (fun t => ?_))
  change (Uᴴ * ((φ t : ℂ) • heisenbergEvol hH t A) * U) j k = _
  have hconj : Uᴴ * heisenbergEvol hH t A * U =
      Matrix.diagonal (fun a => Complex.exp (Complex.I * (t : ℂ) * (hH.eigenvalues a : ℂ))) *
      (Uᴴ * A * U) *
      Matrix.diagonal (fun a => Complex.exp (Complex.I * ((-t : ℝ) : ℂ) * (hH.eigenvalues a : ℂ))) := by
    unfold heisenbergEvol
    rw [heisenbergUnitary_conjTranspose hH t]
    unfold heisenbergUnitary
    let D1 := Matrix.diagonal (fun a => Complex.exp (Complex.I * (t : ℂ) * (hH.eigenvalues a : ℂ)))
    let D2 := Matrix.diagonal (fun a => Complex.exp (Complex.I * ((-t : ℝ) : ℂ) * (hH.eigenvalues a : ℂ)))
    change Uᴴ * (U * D1 * Uᴴ * A * (U * D2 * Uᴴ)) * U = D1 * (Uᴴ * A * U) * D2
    calc Uᴴ * (U * D1 * Uᴴ * A * (U * D2 * Uᴴ)) * U
        = (Uᴴ * U) * D1 * (Uᴴ * A * U) * D2 * (Uᴴ * U) := by simp only [Matrix.mul_assoc]
      _ = D1 * (Uᴴ * A * U) * D2 := by rw [hU2, Matrix.one_mul, Matrix.mul_one]
  rw [Matrix.mul_smul, Matrix.smul_mul, hconj]
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_diagonal, Matrix.diagonal_mul]
  have hexp : Complex.exp (Complex.I * (t : ℂ) * (hH.eigenvalues j : ℂ)) *
      Complex.exp (Complex.I * ((-t : ℝ) : ℂ) * (hH.eigenvalues k : ℂ)) =
      Complex.exp (Complex.I * ((hH.eigenvalues j - hH.eigenvalues k : ℝ) : ℂ) * (t : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  calc (φ t : ℂ) * (Complex.exp (Complex.I * (t : ℂ) * (hH.eigenvalues j : ℂ)) * (Uᴴ * A * U) j k *
          Complex.exp (Complex.I * ((-t : ℝ) : ℂ) * (hH.eigenvalues k : ℂ)))
      = (Complex.exp (Complex.I * (t : ℂ) * (hH.eigenvalues j : ℂ)) *
          Complex.exp (Complex.I * ((-t : ℝ) : ℂ) * (hH.eigenvalues k : ℂ))) *
          (φ t : ℂ) * (Uᴴ * A * U) j k := by ring
    _ = _ := by rw [hexp]

/-- **Equation (8) (Integration by parts):** for `0 < h`, `F_H(A) = A + i [D_H(A), H]`,
proved entrywise in the eigenbasis of `H` from `filter_ibp_exp`. -/
theorem filterOp_eq_add_comm {ι : Type*} [Fintype ι] [DecidableEq ι]
    {h : ℝ} (hh : 0 < h) {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (A : Matrix ι ι ℂ) :
    filterOp h hH A = A + Complex.I • (filterDerivOp h hH A * H - H * filterDerivOp h hH A) := by
  let U : Matrix ι ι ℂ := (hH.eigenvectorUnitary : Matrix ι ι ℂ)
  have hU1 : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hH.eigenvectorUnitary.property
  have hU2 : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.property
  have hH_conj : Uᴴ * H * U = Matrix.diagonal (fun a : ι => (hH.eigenvalues a : ℂ)) := by
    have hst : H = U * Matrix.diagonal (fun a : ι => (hH.eigenvalues a : ℂ)) * Uᴴ := by
      simpa [U, Unitary.conjStarAlgAut_apply, Function.comp_def, Matrix.star_eq_conjTranspose]
        using hH.spectral_theorem
    calc Uᴴ * H * U
        = (Uᴴ * U) * Matrix.diagonal (fun a : ι => (hH.eigenvalues a : ℂ)) * (Uᴴ * U) := by
            conv_lhs => rw [hst]
            simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal (fun a : ι => (hH.eigenvalues a : ℂ)) := by
            rw [hU2, Matrix.one_mul, Matrix.mul_one]
  -- Prove equality after conjugating both sides by `Uᴴ (...) U`.
  suffices hconj : Uᴴ * filterOp h hH A * U =
      Uᴴ * (A + Complex.I • (filterDerivOp h hH A * H - H * filterDerivOp h hH A)) * U by
    calc filterOp h hH A
        = U * (Uᴴ * filterOp h hH A * U) * Uᴴ := by
            calc filterOp h hH A = (U * Uᴴ) * filterOp h hH A * (U * Uᴴ) := by
                  rw [hU1, Matrix.one_mul, Matrix.mul_one]
              _ = _ := by simp only [Matrix.mul_assoc]
      _ = U * (Uᴴ * (A + Complex.I • (filterDerivOp h hH A * H - H * filterDerivOp h hH A)) * U) * Uᴴ := by
            rw [hconj]
      _ = (U * Uᴴ) * (A + Complex.I • (filterDerivOp h hH A * H - H * filterDerivOp h hH A)) * (U * Uᴴ) := by
            simp only [Matrix.mul_assoc]
      _ = A + Complex.I • (filterDerivOp h hH A * H - H * filterDerivOp h hH A) := by
            rw [hU1, Matrix.one_mul, Matrix.mul_one]
  -- Rewrite RHS conjugation in terms of `Dtilde = Uᴴ * D * U` and `Htilde = diagonal (eigenvalues)`.
  let Dtilde : Matrix ι ι ℂ := Uᴴ * filterDerivOp h hH A * U
  have hRHS_conj :
      Uᴴ * (A + Complex.I • (filterDerivOp h hH A * H - H * filterDerivOp h hH A)) * U =
      Uᴴ * A * U + Complex.I • (Dtilde * Matrix.diagonal (fun a => (hH.eigenvalues a : ℂ)) -
        Matrix.diagonal (fun a => (hH.eigenvalues a : ℂ)) * Dtilde) := by
    have hDH : Uᴴ * (filterDerivOp h hH A * H) * U =
        Dtilde * Matrix.diagonal (fun a => (hH.eigenvalues a : ℂ)) := by
      dsimp only [Dtilde]; rw [← hH_conj]
      calc Uᴴ * (filterDerivOp h hH A * H) * U
          = Uᴴ * filterDerivOp h hH A * (U * Uᴴ) * H * U := by
              rw [hU1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = _ := by simp only [Matrix.mul_assoc]
    have hHD : Uᴴ * (H * filterDerivOp h hH A) * U =
        Matrix.diagonal (fun a => (hH.eigenvalues a : ℂ)) * Dtilde := by
      dsimp only [Dtilde]; rw [← hH_conj]
      calc Uᴴ * (H * filterDerivOp h hH A) * U
          = Uᴴ * H * (U * Uᴴ) * filterDerivOp h hH A * U := by
              rw [hU1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = _ := by simp only [Matrix.mul_assoc]
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_sub, Matrix.sub_mul, hDH, hHD]
  rw [hRHS_conj]
  ext j k
  rw [filterOp, eigenbasis_entry_integral_heisenbergEvol (filterW_integrable hh) hH A j k]
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.mul_diagonal,
    Matrix.diagonal_mul, smul_eq_mul]
  have hD_jk := eigenbasis_entry_integral_heisenbergEvol (filterPrimW_integrable hh) hH A j k
  change Dtilde j k = _ at hD_jk
  rw [hD_jk, filter_ibp_exp hh (hH.eigenvalues j - hH.eigenvalues k)]
  push_cast
  ring

/-- Lipschitz bound in `H` for `filterDerivOp` (giving continuity of `flowGenerator`). -/
theorem opNorm_filterDerivOp_sub_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {h : ℝ} (hh : 0 < h) {H₁ H₂ : Matrix ι ι ℂ} (hH₁ : H₁.IsHermitian) (hH₂ : H₂.IsHermitian)
    (A : Matrix ι ι ℂ) :
    opNorm (filterDerivOp h hH₁ A - filterDerivOp h hH₂ A) ≤
      (2 * ∫ t : ℝ, |t| * |filterPrimW h t|) * opNorm (H₁ - H₂) * opNorm A := by
  unfold filterDerivOp
  rw [← integral_sub (integrable_real_smul_heisenbergEvol (filterPrimW_integrable hh) hH₁ A)
    (integrable_real_smul_heisenbergEvol (filterPrimW_integrable hh) hH₂ A), ← l2_norm_eq_opNorm]
  have hint_tW : Integrable (fun t : ℝ => |t| * |filterPrimW h t|) := by
    have hmom := (filter_moment_bound hh (by norm_num : (0 : ℝ) ≤ 1)).2.1
    refine hmom.mono' (continuous_abs.aestronglyMeasurable.mul (filterPrimW_aestronglyMeasurable hh).norm)
      (Eventually.of_forall (fun t => ?_))
    rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _))]
    have h1 : |t| ≤ (1 + 48 * 1 * |t|) ^ 8 := by
      have hge1 : 1 ≤ 1 + 48 * 1 * |t| := by linarith [abs_nonneg t]
      calc |t| ≤ 1 + 48 * 1 * |t| := by linarith [abs_nonneg t]
        _ = (1 + 48 * 1 * |t|) ^ 1 := (pow_one _).symm
        _ ≤ (1 + 48 * 1 * |t|) ^ 8 := pow_le_pow_right₀ hge1 (by omega)
    exact mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
  calc ‖∫ t : ℝ, ((filterPrimW h t : ℂ) • heisenbergEvol hH₁ t A -
          (filterPrimW h t : ℂ) • heisenbergEvol hH₂ t A)‖
      ≤ ∫ t : ℝ, ‖(filterPrimW h t : ℂ) • heisenbergEvol hH₁ t A -
          (filterPrimW h t : ℂ) • heisenbergEvol hH₂ t A‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ t : ℝ, (|t| * |filterPrimW h t|) * (2 * opNorm (H₁ - H₂) * opNorm A) := by
        refine integral_mono
          ((integrable_real_smul_heisenbergEvol (filterPrimW_integrable hh) hH₁ A).sub
            (integrable_real_smul_heisenbergEvol (filterPrimW_integrable hh) hH₂ A)).norm
          (hint_tW.mul_const _) (fun t => ?_)
        rw [← smul_sub, l2_norm_eq_opNorm, opNorm_smul, Complex.norm_real, Real.norm_eq_abs]
        have hlip := opNorm_heisenbergEvol_sub_le hH₁ hH₂ t A
        have hmul := mul_le_mul_of_nonneg_left hlip (abs_nonneg (filterPrimW h t))
        linarith
    _ = (2 * ∫ t : ℝ, |t| * |filterPrimW h t|) * opNorm (H₁ - H₂) * opNorm A := by
        rw [integral_mul_const]; ring

/-- Bounds on `opNorm` and `L_{7,x}` for both `filterOp` and `filterDerivOp`. -/
theorem filterOp_and_deriv_bounds {L : ℕ} (hL : 3 ≤ L) (D : Fin L → ℕ) (hD : ∀ x, 0 < D x)
    {h M : ℝ} (hh : 0 < h) (hM : 0 ≤ M)
    (c : ℝ)
    (K_edge : Fin L → Matrix ((y : Fin L) → Fin (D y)) ((y : Fin L) → Fin (D y)) ℂ)
    (hK_supp : ∀ z : Fin L, IsSupportedOn D {z, ringSite L (Nat.lt_of_lt_of_le (Nat.succ_pos 2) hL) z 1} (K_edge z))
    (hK_herm : ∀ z : Fin L, (K_edge z).IsHermitian)
    (hK_norm : ∀ z : Fin L, opNorm (K_edge z) ≤ M + 1)
    (hH_herm : ((c : ℂ) • (1 : Matrix ((y : Fin L) → Fin (D y)) ((y : Fin L) → Fin (D y)) ℂ) +
      ∑ z : Fin L, K_edge z).IsHermitian)
    (x : Fin L)
    (A : Matrix ((y : Fin L) → Fin (D y)) ((y : Fin L) → Fin (D y)) ℂ)
    (hA_supp : IsSupportedOn D {x, ringSite L (Nat.lt_of_lt_of_le (Nat.succ_pos 2) hL) x 1} A) :
    opNorm (filterOp h hH_herm A) ≤ opNorm A * flowConstB M h ∧
    opNorm (filterDerivOp h hH_herm A) ≤ opNorm A * flowConstB M h ∧
    (∑ y : Fin L, ((1 + (ringDist L x y : ℝ)) ^ 7) * siteCommNorm D y (filterOp h hH_herm A) ≤
      opNorm A * flowConstB M h) ∧
    (∑ y : Fin L, ((1 + (ringDist L x y : ℝ)) ^ 7) * siteCommNorm D y (filterDerivOp h hH_herm A) ≤
      opNorm A * flowConstB M h) := by
  have hJ : 0 ≤ M + 1 := by linarith
  rcases filter_moment_bound hh hJ with ⟨hmom_w, hmom_W, hmom_le⟩
  have hmom_int : Integrable (fun t : ℝ => (1 + 48 * (M + 1) * |t|) ^ 8 * (filterW h t + |filterPrimW h t|)) := by
    have heq : (fun t : ℝ => (1 + 48 * (M + 1) * |t|) ^ 8 * (filterW h t + |filterPrimW h t|)) =
        fun t => (1 + 48 * (M + 1) * |t|) ^ 8 * filterW h t + (1 + 48 * (M + 1) * |t|) ^ 8 * |filterPrimW h t| := by
      ext t; ring
    rw [heq]; exact hmom_w.add hmom_W
  have hB_eq : flowConstB M h = (10 : ℝ) ^ 12 * (1 + 24 / h) * (1 + 1152 * (M + 1) / h) ^ 8 := rfl
  have hge1 : ∀ t : ℝ, 1 ≤ (1 + 48 * (M + 1) * |t|) ^ 8 := fun t =>
    one_le_pow₀ (by linarith [mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 48) hJ) (abs_nonneg t)])
  have hnorm_w : opNorm (filterOp h hH_herm A) ≤ opNorm A * flowConstB M h := by
    unfold filterOp
    rw [← l2_norm_eq_opNorm]
    have hpt : (fun t : ℝ => ‖(filterW h t : ℂ) • heisenbergEvol hH_herm t A‖) =
        fun t => filterW h t * opNorm A := by
      funext t
      rw [l2_norm_eq_opNorm, opNorm_smul, Complex.norm_real,
        Real.norm_of_nonneg (filterW_nonneg hh t), opNorm_heisenbergEvol hH_herm t A]
    calc ‖∫ t : ℝ, (filterW h t : ℂ) • heisenbergEvol hH_herm t A‖
        ≤ ∫ t : ℝ, ‖(filterW h t : ℂ) • heisenbergEvol hH_herm t A‖ := norm_integral_le_integral_norm _
      _ = ∫ t : ℝ, filterW h t * opNorm A := by rw [hpt]
      _ = opNorm A := by rw [integral_mul_const, filterW_integral_eq_one hh, one_mul]
      _ ≤ opNorm A * flowConstB M h := by
          have hB1 : 1 ≤ flowConstB M h := by
            unfold flowConstB
            have h1 : 1 ≤ 1 + 24 / h := by linarith [div_pos (by norm_num : (0 : ℝ) < 24) hh]
            have h2 : 1 ≤ (1 + 1152 * (M + 1) / h) ^ 8 :=
              one_le_pow₀ (by linarith [div_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1152) hJ) (le_of_lt hh)])
            nlinarith
          have hmul := mul_le_mul_of_nonneg_left hB1 (opNorm_nonneg A)
          linarith
  have hnorm_W : opNorm (filterDerivOp h hH_herm A) ≤ opNorm A * flowConstB M h := by
    unfold filterDerivOp
    rw [← l2_norm_eq_opNorm]
    have hW_le_mom : ∫ t : ℝ, |filterPrimW h t| ≤ (10 : ℝ) ^ 4 * (1 + 24 / h) * (1 + 1152 * (M + 1) / h) ^ 8 := by
      refine le_trans (integral_mono (filterPrimW_integrable hh).norm hmom_int (fun t => ?_)) hmom_le
      have h1 := hge1 t
      have hnn := filterW_nonneg hh t
      change |filterPrimW h t| ≤ _
      nlinarith [abs_nonneg (filterPrimW h t)]
    have hpt : (fun t : ℝ => ‖(filterPrimW h t : ℂ) • heisenbergEvol hH_herm t A‖) =
        fun t => |filterPrimW h t| * opNorm A := by
      funext t
      rw [l2_norm_eq_opNorm, opNorm_smul, Complex.norm_real, Real.norm_eq_abs,
        opNorm_heisenbergEvol hH_herm t A]
    calc ‖∫ t : ℝ, (filterPrimW h t : ℂ) • heisenbergEvol hH_herm t A‖
        ≤ ∫ t : ℝ, ‖(filterPrimW h t : ℂ) • heisenbergEvol hH_herm t A‖ := norm_integral_le_integral_norm _
      _ = (∫ t : ℝ, |filterPrimW h t|) * opNorm A := by rw [hpt, integral_mul_const]
      _ ≤ ((10 : ℝ) ^ 4 * (1 + 24 / h) * (1 + 1152 * (M + 1) / h) ^ 8) * opNorm A :=
          mul_le_mul_of_nonneg_right hW_le_mom (opNorm_nonneg A)
      _ ≤ opNorm A * flowConstB M h := by
          rw [hB_eq]
          have hpos : 0 ≤ (1 + 24 / h) * (1 + 1152 * (M + 1) / h) ^ 8 := by positivity
          have hnn := opNorm_nonneg A
          nlinarith
  have hsite_int : ∀ (φ : ℝ → ℝ) (y : Fin L),
      Integrable (fun t : ℝ => (φ t : ℂ) • heisenbergEvol hH_herm t A) →
      Integrable (fun t : ℝ => |φ t| * siteCommNorm D y (heisenbergEvol hH_herm t A)) →
      siteCommNorm D y (∫ t : ℝ, (φ t : ℂ) • heisenbergEvol hH_herm t A) ≤
        ∫ t : ℝ, |φ t| * siteCommNorm D y (heisenbergEvol hH_herm t A) := by
    intro φ y hφ_int hφc_int
    unfold siteCommNorm
    apply csSup_le
    · exact ⟨_, 1, by simp, by simp, rfl⟩
    · rintro r ⟨u, hu1, hu2, rfl⟩
      let U_y := embedSiteGeneral D y u
      let commCLM : Matrix _ _ ℂ →L[ℂ] Matrix _ _ ℂ :=
        ({ toFun := fun X => X * U_y - U_y * X
           map_add' := fun X Y => by rw [Matrix.add_mul, Matrix.mul_add]; abel
           map_smul' := fun c X => by rw [Matrix.smul_mul, Matrix.mul_smul, ← smul_sub]; rfl } :
          Matrix _ _ ℂ →ₗ[ℂ] Matrix _ _ ℂ).toContinuousLinearMap
      have hcomm_eq :
          (∫ t : ℝ, (φ t : ℂ) • heisenbergEvol hH_herm t A) * U_y -
          U_y * (∫ t : ℝ, (φ t : ℂ) • heisenbergEvol hH_herm t A) =
          ∫ t : ℝ, (φ t : ℂ) • (heisenbergEvol hH_herm t A * U_y - U_y * heisenbergEvol hH_herm t A) := by
        change commCLM (∫ t : ℝ, (φ t : ℂ) • heisenbergEvol hH_herm t A) = _
        rw [← commCLM.integral_comp_comm hφ_int]
        refine integral_congr_ae (Eventually.of_forall (fun t => ?_))
        change ((φ t : ℂ) • heisenbergEvol hH_herm t A) * U_y -
          U_y * ((φ t : ℂ) • heisenbergEvol hH_herm t A) = _
        rw [Matrix.smul_mul, Matrix.mul_smul, ← smul_sub]
      rw [hcomm_eq, ← l2_norm_eq_opNorm]
      refine le_trans (norm_integral_le_integral_norm _) ?_
      refine integral_mono ?_ hφc_int (fun t => ?_)
      · have hc := commCLM.integrable_comp hφ_int
        have heq : (fun t : ℝ => commCLM ((φ t : ℂ) • heisenbergEvol hH_herm t A)) =
            fun t => (φ t : ℂ) • (heisenbergEvol hH_herm t A * U_y - U_y * heisenbergEvol hH_herm t A) := by
          funext t
          change ((φ t : ℂ) • heisenbergEvol hH_herm t A) * U_y -
            U_y * ((φ t : ℂ) • heisenbergEvol hH_herm t A) = _
          rw [Matrix.smul_mul, Matrix.mul_smul, ← smul_sub]
        rw [heq] at hc
        exact hc.norm
      · rw [l2_norm_eq_opNorm, opNorm_smul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (le_siteCommNorm D y _ hu1 hu2) (abs_nonneg _)
  have hL7_both : ∀ (φ : ℝ → ℝ),
      Integrable (fun t : ℝ => (φ t : ℂ) • heisenbergEvol hH_herm t A) →
      (∀ t, |φ t| ≤ filterW h t + |filterPrimW h t|) →
      AEStronglyMeasurable φ volume →
      ∑ y : Fin L, ((1 + (ringDist L x y : ℝ)) ^ 7) *
        siteCommNorm D y (∫ t : ℝ, (φ t : ℂ) • heisenbergEvol hH_herm t A) ≤
        opNorm A * flowConstB M h := by
    intro φ hφ_int hφ_le hφ_meas
    have hsite_int_y : ∀ y : Fin L,
        Integrable (fun t : ℝ => |φ t| * siteCommNorm D y (heisenbergEvol hH_herm t A)) := by
      intro y
      have hcont_c : Continuous (fun t : ℝ => siteCommNorm D y (heisenbergEvol hH_herm t A)) :=
        continuousOn_univ.mp (continuousOn_siteCommNorm D y (continuous_heisenbergEvol hH_herm A).continuousOn)
      refine ((hmom_int.const_mul (2 * (10 : ℝ) ^ 7 * opNorm A))).mono'
        (hφ_meas.norm.mul hcont_c.aestronglyMeasurable) (Eventually.of_forall (fun t => ?_))
      rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (siteCommNorm_nonneg _ _ _))]
      have hLR := L7_heisenbergEvol_le hL D hD c K_edge hJ hK_supp hK_herm hK_norm hH_herm x A hA_supp t
      have hsingle : siteCommNorm D y (heisenbergEvol hH_herm t A) ≤
          ∑ z : Fin L, ((1 + (ringDist L x z : ℝ)) ^ 7) * siteCommNorm D z (heisenbergEvol hH_herm t A) := by
        have h1 : siteCommNorm D y (heisenbergEvol hH_herm t A) ≤
            ((1 + (ringDist L x y : ℝ)) ^ 7) * siteCommNorm D y (heisenbergEvol hH_herm t A) := by
          have hp : (1 : ℝ) ≤ (1 + (ringDist L x y : ℝ)) ^ 7 :=
            one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) (ringDist L x y)])
          nlinarith [siteCommNorm_nonneg D y (heisenbergEvol hH_herm t A)]
        exact le_trans h1 (Finset.single_le_sum
          (f := fun z => ((1 + (ringDist L x z : ℝ)) ^ 7) * siteCommNorm D z (heisenbergEvol hH_herm t A))
          (fun z _ => mul_nonneg (pow_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) (ringDist L x z)]) 7)
            (siteCommNorm_nonneg D z _)) (Finset.mem_univ y))
      have hc_le : siteCommNorm D y (heisenbergEvol hH_herm t A) ≤
          2 * (10 : ℝ) ^ 7 * (1 + 48 * (M + 1) * |t|) ^ 8 * opNorm A := le_trans hsingle hLR
      have hmul := mul_le_mul (hφ_le t) hc_le (siteCommNorm_nonneg _ _ _)
        (add_nonneg (filterW_nonneg hh t) (abs_nonneg _))
      linarith
    calc ∑ y : Fin L, ((1 + (ringDist L x y : ℝ)) ^ 7) *
          siteCommNorm D y (∫ t : ℝ, (φ t : ℂ) • heisenbergEvol hH_herm t A)
        ≤ ∑ y : Fin L, ((1 + (ringDist L x y : ℝ)) ^ 7) *
          ∫ t : ℝ, |φ t| * siteCommNorm D y (heisenbergEvol hH_herm t A) := by
            refine Finset.sum_le_sum (fun y _ => mul_le_mul_of_nonneg_left
              (hsite_int φ y hφ_int (hsite_int_y y)) (by positivity))
      _ = ∫ t : ℝ, ∑ y : Fin L, ((1 + (ringDist L x y : ℝ)) ^ 7) *
            (|φ t| * siteCommNorm D y (heisenbergEvol hH_herm t A)) := by
            simp_rw [← integral_const_mul]
            rw [← integral_finset_sum Finset.univ (fun y _ => (hsite_int_y y).const_mul _)]
      _ ≤ ∫ t : ℝ, (2 * (10 : ℝ) ^ 7 * opNorm A) *
            ((1 + 48 * (M + 1) * |t|) ^ 8 * (filterW h t + |filterPrimW h t|)) := by
            refine integral_mono
              (integrable_finset_sum Finset.univ (fun y _ => (hsite_int_y y).const_mul _))
              (hmom_int.const_mul _) (fun t => ?_)
            have hpull :
                ∑ y : Fin L, ((1 + (ringDist L x y : ℝ)) ^ 7) *
                  (|φ t| * siteCommNorm D y (heisenbergEvol hH_herm t A)) =
                |φ t| * ∑ y : Fin L, ((1 + (ringDist L x y : ℝ)) ^ 7) *
                  siteCommNorm D y (heisenbergEvol hH_herm t A) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun y _ => by ring)
            rw [hpull]
            have hLR := L7_heisenbergEvol_le hL D hD c K_edge hJ hK_supp hK_herm hK_norm hH_herm x A hA_supp t
            have hsum_nn : 0 ≤ ∑ y : Fin L, ((1 + (ringDist L x y : ℝ)) ^ 7) *
                siteCommNorm D y (heisenbergEvol hH_herm t A) :=
              Finset.sum_nonneg (fun y _ => mul_nonneg (by positivity) (siteCommNorm_nonneg D y _))
            have hmul := mul_le_mul (hφ_le t) hLR hsum_nn
              (add_nonneg (filterW_nonneg hh t) (abs_nonneg _))
            linarith
      _ = (2 * (10 : ℝ) ^ 7 * opNorm A) *
            ∫ t : ℝ, (1 + 48 * (M + 1) * |t|) ^ 8 * (filterW h t + |filterPrimW h t|) :=
            integral_const_mul _ _
      _ ≤ (2 * (10 : ℝ) ^ 7 * opNorm A) *
            ((10 : ℝ) ^ 4 * (1 + 24 / h) * (1 + 1152 * (M + 1) / h) ^ 8) :=
            mul_le_mul_of_nonneg_left hmom_le (mul_nonneg (by norm_num) (opNorm_nonneg A))
      _ ≤ opNorm A * flowConstB M h := by
            rw [hB_eq]
            have hpos : 0 ≤ (1 + 24 / h) * (1 + 1152 * (M + 1) / h) ^ 8 := by positivity
            have hnn := opNorm_nonneg A
            nlinarith
  refine ⟨hnorm_w, hnorm_W, ?_, ?_⟩
  · exact hL7_both (filterW h) (integrable_real_smul_heisenbergEvol (filterW_integrable hh) hH_herm A)
      (fun t => by rw [abs_of_nonneg (filterW_nonneg hh t)]; linarith [abs_nonneg (filterPrimW h t)])
      (filterW_continuous h).aestronglyMeasurable
  · exact hL7_both (filterPrimW h) (integrable_real_smul_heisenbergEvol (filterPrimW_integrable hh) hH_herm A)
      (fun t => by linarith [filterW_nonneg hh t])
      (filterPrimW_aestronglyMeasurable hh)

/-- Rank-1 ground-state projection `|v₀⟩⟨v₀|` of a Hermitian matrix `H`. -/
noncomputable def groundProj {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (hcard : 1 ≤ Fintype.card ι) : Matrix ι ι ℂ :=
  let v0 := sortedEigenvector hH ⟨Fintype.card ι - 1, Nat.sub_lt hcard Nat.zero_lt_one⟩
  fun σ τ => v0 σ * star (v0 τ)

/-- **Fourier commutation with the ground projection:**
for `0 < h`, `2 ≤ Fintype.card ι`, and `h < e₁ - e₀`, `filterOp h hH A` commutes with `groundProj hH`. -/
theorem filterOp_comm_groundProj {ι : Type*} [Fintype ι] [DecidableEq ι]
    {h : ℝ} (hh : 0 < h) {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
    (hcard : 2 ≤ Fintype.card ι)
    (hgap : h < hH.eigenvalues₀ ⟨Fintype.card ι - 2, by omega⟩ -
                hH.eigenvalues₀ ⟨Fintype.card ι - 1, by omega⟩)
    (A : Matrix ι ι ℂ) :
    filterOp h hH A * groundProj hH (le_trans (Nat.succ_le_succ (Nat.zero_le 1)) hcard) =
    groundProj hH (le_trans (Nat.succ_le_succ (Nat.zero_le 1)) hcard) * filterOp h hH A := by
  let U : Matrix ι ι ℂ := (hH.eigenvectorUnitary : Matrix ι ι ℂ)
  have hU1 : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hH.eigenvectorUnitary.property
  have hU2 : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.property
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))
  let k0 : Fin (Fintype.card ι) := ⟨Fintype.card ι - 1, by omega⟩
  let i0 : ι := e k0
  have hP0_conj : Uᴴ * groundProj hH (le_trans (Nat.succ_le_succ (Nat.zero_le 1)) hcard) * U =
      Matrix.single i0 i0 (1 : ℂ) := by
    ext j k
    simp only [Matrix.mul_apply, groundProj, sortedEigenvector, Matrix.single_apply, U]
    have hfactor :
        ∑ x : ι, (∑ y : ι, star (hH.eigenvectorUnitary y j) *
          (hH.eigenvectorBasis i0 y * star (hH.eigenvectorBasis i0 x))) * hH.eigenvectorUnitary x k =
        (∑ y : ι, star (hH.eigenvectorBasis j y) * hH.eigenvectorBasis i0 y) *
        (∑ x : ι, star (hH.eigenvectorBasis i0 x) * hH.eigenvectorBasis k x) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun y _ => ?_)
      simp only [Matrix.IsHermitian.eigenvectorUnitary_apply]
      ring
    change ∑ x : ι, (∑ y : ι, star (hH.eigenvectorUnitary y j) *
          (hH.eigenvectorBasis i0 y * star (hH.eigenvectorBasis i0 x))) * hH.eigenvectorUnitary x k = _
    rw [hfactor]
    have horth1 : ∑ y : ι, star (hH.eigenvectorBasis j y) * hH.eigenvectorBasis i0 y =
        if j = i0 then 1 else 0 := by
      have h1 := sortedEigenvector_orthonormal hH (e.symm j) k0
      have heq : (e.symm j = k0) ↔ (j = i0) := by
        constructor
        · intro h; rw [← e.apply_symm_apply j, h]
        · intro h; subst h; simp [i0]
      have hsimp : sortedEigenvector hH (e.symm j) = ⇑(hH.eigenvectorBasis j) := by
        unfold sortedEigenvector; change ⇑(hH.eigenvectorBasis (e (e.symm j))) = _; rw [e.apply_symm_apply]
      rw [hsimp] at h1
      simpa [sortedEigenvector, dotProduct, i0, heq] using h1
    have horth2 : ∑ x : ι, star (hH.eigenvectorBasis i0 x) * hH.eigenvectorBasis k x =
        if i0 = k then 1 else 0 := by
      have h1 := sortedEigenvector_orthonormal hH k0 (e.symm k)
      have heq : (k0 = e.symm k) ↔ (i0 = k) := by
        constructor
        · intro h; rw [← e.apply_symm_apply k, ← h]
        · intro h; subst h; simp [i0]
      have hsimp : sortedEigenvector hH (e.symm k) = ⇑(hH.eigenvectorBasis k) := by
        unfold sortedEigenvector; change ⇑(hH.eigenvectorBasis (e (e.symm k))) = _; rw [e.apply_symm_apply]
      rw [hsimp] at h1
      simpa [sortedEigenvector, dotProduct, i0, heq] using h1
    rw [horth1, horth2]
    by_cases h1 : i0 = j <;> by_cases h2 : i0 = k
    · subst h1 h2; simp
    · subst h1; simp [h2]
    · subst h2; simp [h1, Ne.symm h1]
    · simp [h1, h2, Ne.symm h1]
  let Ftilde : Matrix ι ι ℂ := Uᴴ * filterOp h hH A * U
  have hFtilde_comm : Ftilde * Matrix.single i0 i0 (1 : ℂ) = Matrix.single i0 i0 (1 : ℂ) * Ftilde := by
    ext j k
    simp only [Matrix.mul_apply, Matrix.single_apply]
    have hL : ∑ x : ι, Ftilde j x * (if i0 = x ∧ i0 = k then (1 : ℂ) else 0) =
        if k = i0 then Ftilde j i0 else 0 := by
      rw [Finset.sum_eq_single i0]
      · by_cases hk : k = i0 <;> simp [hk, eq_comm]
      · intro x _ hx; simp [Ne.symm hx]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    have hR : ∑ x : ι, (if i0 = j ∧ i0 = x then (1 : ℂ) else 0) * Ftilde x k =
        if j = i0 then Ftilde i0 k else 0 := by
      rw [Finset.sum_eq_single i0]
      · by_cases hj : j = i0 <;> simp [hj, eq_comm]
      · intro x _ hx; simp [Ne.symm hx]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    rw [hL, hR]
    have heig_i0 : hH.eigenvalues i0 = hH.eigenvalues₀ k0 := by
      unfold Matrix.IsHermitian.eigenvalues
      change hH.eigenvalues₀ (e.symm (e k0)) = hH.eigenvalues₀ k0
      rw [e.symm_apply_apply]
    by_cases hj : j = i0 <;> by_cases hk : k = i0
    · subst hj hk; simp
    · subst hj; simp only [hk, ↓reduceIte]
      symm
      change (Uᴴ * filterOp h hH A * U) i0 k = 0
      rw [filterOp, eigenbasis_entry_integral_heisenbergEvol (filterW_integrable hh) hH A i0 k]
      have hdiff : h / 2 ≤ |hH.eigenvalues i0 - hH.eigenvalues k| := by
        have hk_ne : e.symm k ≠ k0 := fun h => hk (by simpa [i0] using congrArg e h)
        have hk_le : e.symm k ≤ ⟨Fintype.card ι - 2, by omega⟩ := by
          change (e.symm k).val ≤ Fintype.card ι - 2
          have hne : (e.symm k).val ≠ Fintype.card ι - 1 := fun hv => hk_ne (Fin.ext hv)
          omega
        have heig_ge : hH.eigenvalues₀ ⟨Fintype.card ι - 2, by omega⟩ ≤ hH.eigenvalues k :=
          hH.eigenvalues₀_antitone hk_le
        rw [heig_i0, abs_sub_comm, abs_of_pos (by linarith)]
        linarith
      rw [filterW_fourier_zero_of_abs_ge hh hdiff, zero_mul]
    · subst hk; simp only [hj, ↓reduceIte]
      change (Uᴴ * filterOp h hH A * U) j i0 = 0
      rw [filterOp, eigenbasis_entry_integral_heisenbergEvol (filterW_integrable hh) hH A j i0]
      have hdiff : h / 2 ≤ |hH.eigenvalues j - hH.eigenvalues i0| := by
        have hj_ne : e.symm j ≠ k0 := fun h => hj (by simpa [i0] using congrArg e h)
        have hj_le : e.symm j ≤ ⟨Fintype.card ι - 2, by omega⟩ := by
          change (e.symm j).val ≤ Fintype.card ι - 2
          have hne : (e.symm j).val ≠ Fintype.card ι - 1 := fun hv => hj_ne (Fin.ext hv)
          omega
        have heig_ge : hH.eigenvalues₀ ⟨Fintype.card ι - 2, by omega⟩ ≤ hH.eigenvalues j :=
          hH.eigenvalues₀_antitone hj_le
        rw [heig_i0, abs_of_pos (by linarith)]
        linarith
      rw [filterW_fourier_zero_of_abs_ge hh hdiff, zero_mul]
    · simp [hj, hk]
  have h1 : U * (Ftilde * Matrix.single i0 i0 (1 : ℂ)) * Uᴴ =
      U * (Matrix.single i0 i0 (1 : ℂ) * Ftilde) * Uᴴ := by rw [hFtilde_comm]
  rw [← hP0_conj] at h1
  dsimp only [Ftilde] at h1
  calc filterOp h hH A * groundProj hH (le_trans (Nat.succ_le_succ (Nat.zero_le 1)) hcard)
      = (U * Uᴴ) * filterOp h hH A * (U * Uᴴ) * groundProj hH _ * (U * Uᴴ) := by
          rw [hU1, Matrix.one_mul, Matrix.mul_one, Matrix.mul_one]
    _ = U * (Uᴴ * filterOp h hH A * U * (Uᴴ * groundProj hH _ * U)) * Uᴴ := by
          simp only [Matrix.mul_assoc]
    _ = U * ((Uᴴ * groundProj hH _ * U) * (Uᴴ * filterOp h hH A * U)) * Uᴴ := h1
    _ = (U * Uᴴ) * groundProj hH _ * (U * Uᴴ) * filterOp h hH A * (U * Uᴴ) := by
          simp only [Matrix.mul_assoc]
    _ = groundProj hH _ * filterOp h hH A := by
          rw [hU1, Matrix.one_mul, Matrix.mul_one, Matrix.mul_one]

end UniqueGroundState1DSpectralGap
