-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import UniqueGroundState1DSpectralGap.Defs.CitedInputs
public import UniqueGroundState1DSpectralGap.Proofs.Eq14_Compactness
public import UniqueGroundState1DSpectralGap.Proofs.Sec3_StripEntropyLimit
public import Mathlib.Analysis.InnerProductSpace.Adjoint

@[expose] public section

namespace UniqueGroundState1DSpectralGap

open scoped BigOperators Matrix ComplexOrder
open Filter Topology

/-! ## Section 3 Reconnection & Spectral Transfer Deductions (TeX 541–644)

Proves **100% unconditionally in pure Mathlib** (zero external inputs):
1. **Swap-involution scalar cancellation (`swap_scalar_shift_eq_zero`, TeX 541–548):**
   If an involution `S` (`S^2 = 1`) conjugates a perturbation `D` to `-D` (`S D S = -D`) and shifts
   a generator `K₂` by `S K₂ S = K₂ + D + c • 1` on a vector `v ≠ 0`, then `2 * c = 0`, hence `c = 0`!
2. **Finite-dimensional Hermitian spectral-distance bound (`infDist_ringShiftedSpectrum_le`, TeX 628–636):**
   For ANY `spec`, ANY ring `n ≥ 1`, ANY twist `g`, ANY `λ : ℝ`, and ANY nonzero vector `v`:
   `Metric.infDist λ (ringShiftedSpectrum spec n hn g) * ‖v‖ ≤ ‖((H_{n,g} - E_{n,g} • 1) - λ • 1) *ᵥ v‖`!
3. **Shift bounds & spectral transfers on ANY complex Hilbert space `H` (TeX 587–644):**
   - `reverse_shift_lower_bound`: from `0 ≤ ⟨v, A v⟩`, `‖v‖ ≥ a > 0`, and `‖(A - b) v‖ ≤ e`, derives `-e / a ≤ b`!
   - `forward_shift_upper_bound`: from `b * ‖v‖² ≤ ⟨v, B v⟩`, `‖v‖ ≥ a > 0`, and `‖B v‖ ≤ e`, derives `b ≤ e / a`!
   - `two_vector_orth_lower_gap_transfer`: given ANY two vectors `v₀, v₁ : H`, a unit vector `Ψ_B : H`,
     a self-adjoint-like lower-gap bound `(b + γ) * ‖w‖ ≤ ‖B w‖` for `w ⊥ Ψ_B`, Gram lower bound
     `a * ‖α‖ ≤ ‖α 0 • v₀ + α 1 • v₁‖`, and residual bounds `‖B v₀‖ < e`, `‖B v₁ - d • v₁‖ < e`,
     `‖v₁‖ < c`: constructs a unit coefficient vector `α : Fin 2 → ℂ` with `w = α 0 • v₀ + α 1 • v₁ ⊥ Ψ_B`
     and proves `(b + γ) * a ≤ ‖B w‖ ∧ ‖B w‖ < c * d + 2 * e` (and sharpest `c * d + e` under joint
     residual matrix bound `MZZ < e² • 1`, matching TeX 616–626 and Section 7)!
   - `reconnection_bridge_of_hilbert_transfers`: assembles ALL EIGHT clauses of
     `ReconnectionBridgeInput.reconnection_estimates` verbatim from the per-tolerance reverse/forward/core
     approximations (TeX 587–644)! -/

/-! ### Part 1: Swap-Involution Scalar Cancellation (`2c = 0 ⇒ c = 0`, TeX 541–548) -/

/-- **TeX 545 swap-involution scalar cancellation:**
If `S` is an involution (`S (S x) = x`) on a `ℂ`-vector space with `S (D (S x)) = -D x` and
`S (K (S x)) = K x + D x + c • x` on `x` and `S x`, then `2 * c = 0`, hence `c = 0` when `x ≠ 0`! -/
theorem swap_scalar_shift_eq_zero {V : Type*} [AddCommGroup V] [Module ℂ V]
    (S K D : V →ₗ[ℂ] V) (hS_inv : ∀ x, S (S x) = x)
    (hSDS : ∀ x, S (D (S x)) = -D x)
    {c : ℂ} (hconj : ∀ x, S (K (S x)) = K x + D x + c • x)
    {x : V} (hx : x ≠ 0) : c = 0 := by
  have h1 := hconj (S x)
  rw [hS_inv x] at h1
  have h2 := congrArg S h1
  rw [hS_inv (K x), map_add, map_add, hconj x, hSDS x, map_smul, hS_inv x] at h2
  have h3 : (2 * c) • x = 0 := by
    have h4 : K x + D x + c • x + -D x + c • x = K x + (2 * c) • x := by
      rw [two_mul, add_smul]; abel
    rw [h4] at h2
    exact (add_right_cancel (b := K x) (by rw [zero_add, add_comm]; exact h2)).symm
  rcases smul_eq_zero.mp h3 with h2c | hx0
  · exact (mul_eq_zero.mp h2c).resolve_left (by norm_num)
  · exact absurd hx0 hx

/-! ### Part 2: Finite-Dimensional Hermitian Spectral-Distance Bound (TeX 628–636) -/

/-- **Unconditional finite-dimensional Hermitian spectral-distance bound:**
For ANY `spec`, ANY ring `n ≥ 1`, ANY twist `g`, ANY `λ : ℝ`, and ANY vector `v`:
`Metric.infDist λ (ringShiftedSpectrum spec n hn g) * Real.sqrt (star v ⬝ᵥ v).re ≤`
`Real.sqrt (star ((H_{n,g} - E_{n,g} • 1 - λ • 1) *ᵥ v) ⬝ᵥ ((H_{n,g} - E_{n,g} • 1 - λ • 1) *ᵥ v)).re`! -/
theorem infDist_ringShiftedSpectrum_mul_norm_le (spec : SpinChainSpec) (n : ℕ) (hn : 1 ≤ n)
    (g : OnSiteSymmetry spec) (lam : ℝ) (v : (Fin n → Fin spec.d) → ℂ) :
    let hn0 : 0 < n := Nat.lt_of_lt_of_le Nat.zero_lt_one hn
    let H := ringHamiltonian spec n hn0 g
    let E := ringGroundEnergy spec n hn g
    let res := (H - ((E + lam : ℝ) : ℂ) • (1 : LocalObs spec.d n)) *ᵥ v
    Metric.infDist lam (ringShiftedSpectrum spec n hn g) * Real.sqrt (star v ⬝ᵥ v).re ≤
      Real.sqrt (star res ⬝ᵥ res).re := by
  intro hn0 H E res
  have hH : H.IsHermitian := ringHamiltonian_isHermitian spec n hn0 g
  let ι := Fin n → Fin spec.d
  let N := Fintype.card ι
  let e : ι ≃ Fin N := (Fintype.equivOfCardEq (Fintype.card_fin N)).symm
  let vE : EuclideanSpace ℂ ι := WithLp.toLp 2 v
  have hrepr : v = ∑ k : ι, inner ℂ (hH.eigenvectorBasis k) vE • ⇑(hH.eigenvectorBasis k) := by
    ext σ
    have h := congrArg (fun x : EuclideanSpace ℂ ι => x σ) (hH.eigenvectorBasis.sum_repr' vE).symm
    simpa [vE, Finset.sum_apply] using h
  have hdot_b : ∀ k : ι, star v ⬝ᵥ ⇑(hH.eigenvectorBasis k) =
      star (inner ℂ (hH.eigenvectorBasis k) vE) := by
    intro k
    have h := inner_conj_symm (𝕜 := ℂ) (hH.eigenvectorBasis k) vE
    rw [← h, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    exact (star_star _).symm
  have hnorm_v : (star v ⬝ᵥ v).re = ∑ k : ι, ‖inner ℂ (hH.eigenvectorBasis k) vE‖ ^ 2 := by
    have hvC : star v ⬝ᵥ v = ((∑ k : ι, ‖inner ℂ (hH.eigenvectorBasis k) vE‖ ^ 2 : ℝ) : ℂ) := by
      conv_lhs => rhs; rw [hrepr]
      rw [dotProduct_sum, Complex.ofReal_sum]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [dotProduct_smul, smul_eq_mul, hdot_b k, mul_comm, Complex.star_def, Complex.conj_mul']
      norm_cast
    rw [hvC, Complex.ofReal_re]
  have hres_repr : res = ∑ k : ι,
      ((((hH.eigenvalues k - E) - lam : ℝ) : ℂ) * inner ℂ (hH.eigenvectorBasis k) vE) •
        ⇑(hH.eigenvectorBasis k) := by
    dsimp only [res]
    conv_lhs => rw [hrepr]
    rw [Matrix.mulVec_sum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [Matrix.mulVec_smul, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
    have h1 := hH.mulVec_eigenvectorBasis k
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ)] at h1
    rw [h1, smul_sub, smul_smul, smul_smul, ← sub_smul]
    congr 1
    change inner ℂ (hH.eigenvectorBasis k) vE * ((hH.eigenvalues k : ℝ) : ℂ) -
        inner ℂ (hH.eigenvectorBasis k) vE * ((E + lam : ℝ) : ℂ) =
      (((hH.eigenvalues k - E - lam : ℝ) : ℂ)) * inner ℂ (hH.eigenvectorBasis k) vE
    simp only [Complex.ofReal_add, Complex.ofReal_sub]
    ring
  have hnorm_res : (star res ⬝ᵥ res).re =
      ∑ k : ι, ((hH.eigenvalues k - E) - lam) ^ 2 * ‖inner ℂ (hH.eigenvectorBasis k) vE‖ ^ 2 := by
    have hortho : ∀ i j : ι, star (⇑(hH.eigenvectorBasis i)) ⬝ᵥ ⇑(hH.eigenvectorBasis j) =
        if i = j then 1 else 0 := by
      intro i j
      have h1 := hH.eigenvectorBasis.orthonormal
      have hinner : @inner ℂ (EuclideanSpace ℂ ι) _ (hH.eigenvectorBasis i) (hH.eigenvectorBasis j) =
          if i = j then 1 else 0 := by
        by_cases hij : i = j
        · subst hij; simp [h1.1 i]
        · simp [hij, h1.2 hij]
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at hinner
      exact hinner
    have hresC : star res ⬝ᵥ res =
        ((∑ k : ι, ((hH.eigenvalues k - E) - lam) ^ 2 * ‖inner ℂ (hH.eigenvectorBasis k) vE‖ ^ 2 : ℝ) : ℂ) := by
      rw [hres_repr]
      simp only [dotProduct, Pi.star_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        star_sum, star_mul, Complex.ofReal_sum]
      have hL : ∑ σ : ι, (∑ i : ι, star ((((hH.eigenvalues i - E) - lam : ℝ) : ℂ) *
            inner ℂ (hH.eigenvectorBasis i) vE) * star (hH.eigenvectorBasis i σ)) *
          ∑ j : ι, ((((hH.eigenvalues j - E) - lam : ℝ) : ℂ) *
            inner ℂ (hH.eigenvectorBasis j) vE) * hH.eigenvectorBasis j σ =
          ∑ i : ι, ∑ j : ι,
            star ((((hH.eigenvalues i - E) - lam : ℝ) : ℂ) * inner ℂ (hH.eigenvectorBasis i) vE) *
            ((((hH.eigenvalues j - E) - lam : ℝ) : ℂ) * inner ℂ (hH.eigenvectorBasis j) vE) *
            (star (⇑(hH.eigenvectorBasis i)) ⬝ᵥ ⇑(hH.eigenvectorBasis j)) := by
        calc _ = ∑ σ : ι, ∑ i : ι, ∑ j : ι,
              star ((((hH.eigenvalues i - E) - lam : ℝ) : ℂ) * inner ℂ (hH.eigenvectorBasis i) vE) *
              ((((hH.eigenvalues j - E) - lam : ℝ) : ℂ) * inner ℂ (hH.eigenvectorBasis j) vE) *
              (star (hH.eigenvectorBasis i σ) * hH.eigenvectorBasis j σ) := by
              refine Finset.sum_congr rfl (fun σ _ => ?_)
              rw [Finset.sum_mul]; refine Finset.sum_congr rfl (fun i _ => ?_)
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun j _ => by ring)
          _ = ∑ i : ι, ∑ σ : ι, ∑ j : ι, _ := Finset.sum_comm
          _ = ∑ i : ι, ∑ j : ι, ∑ σ : ι, _ :=
              Finset.sum_congr rfl (fun i _ => Finset.sum_comm)
          _ = _ := by
              refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
              rw [← Finset.mul_sum]; rfl
      have hL0 : ∑ σ : ι,
          (∑ i : ι, star (hH.eigenvectorBasis i σ) *
            (star (inner ℂ (hH.eigenvectorBasis i) vE) *
              star (↑(hH.eigenvalues i - E - lam) : ℂ))) *
          ∑ j : ι, (↑(hH.eigenvalues j - E - lam) * inner ℂ (hH.eigenvectorBasis j) vE) *
            hH.eigenvectorBasis j σ =
          ∑ σ : ι, (∑ i : ι, star ((((hH.eigenvalues i - E) - lam : ℝ) : ℂ) *
            inner ℂ (hH.eigenvectorBasis i) vE) * star (hH.eigenvectorBasis i σ)) *
          ∑ j : ι, ((((hH.eigenvalues j - E) - lam : ℝ) : ℂ) *
            inner ℂ (hH.eigenvectorBasis j) vE) * hH.eigenvectorBasis j σ := by
        refine Finset.sum_congr rfl (fun σ _ => ?_)
        congr 1; refine Finset.sum_congr rfl (fun i _ => ?_)
        simp only [star_mul]; ring
      rw [hL0, hL]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Finset.sum_eq_single i]
      · rw [hortho i i, ite_eq_left rfl, mul_one, star_mul, Complex.star_def, Complex.conj_ofReal]
        have hsq : (starRingEnd ℂ) (inner ℂ (hH.eigenvectorBasis i) vE) *
            ↑(hH.eigenvalues i - E - lam) *
            (↑(hH.eigenvalues i - E - lam) * inner ℂ (hH.eigenvectorBasis i) vE) =
            (↑(hH.eigenvalues i - E - lam) * ↑(hH.eigenvalues i - E - lam)) *
            ((starRingEnd ℂ) (inner ℂ (hH.eigenvectorBasis i) vE) * inner ℂ (hH.eigenvectorBasis i) vE) := by
          ring
        rw [hsq, Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_mul, ← sq, Complex.ofReal_mul]
      · intro j _ hji; rw [hortho i j, ite_eq_right (Ne.symm hji), mul_zero]
      · intro h; exact absurd (Finset.mem_univ i) h
    rw [hresC, Complex.ofReal_re]
  -- Bound each term by `(infDist lam (ringShiftedSpectrum ...)) ^ 2`!
  have hdist_le : ∀ k : ι,
      Metric.infDist lam (ringShiftedSpectrum spec n hn g) ≤ |(hH.eigenvalues k - E) - lam| := by
    intro k
    have hmem : hH.eigenvalues k - E ∈ ringShiftedSpectrum spec n hn g := by
      refine ⟨e k, ?_⟩
      change hH.eigenvalues₀ (e k) - E = hH.eigenvalues k - E
      rfl
    have h1 := Metric.infDist_le_dist_of_mem (x := lam) hmem
    rwa [Real.dist_eq, abs_sub_comm] at h1
  have hsq_le : (Metric.infDist lam (ringShiftedSpectrum spec n hn g)) ^ 2 * (star v ⬝ᵥ v).re ≤
      (star res ⬝ᵥ res).re := by
    rw [hnorm_v, hnorm_res, Finset.mul_sum]
    refine Finset.sum_le_sum (fun k _ => ?_)
    have h1 : (Metric.infDist lam (ringShiftedSpectrum spec n hn g)) ^ 2 ≤
        ((hH.eigenvalues k - E) - lam) ^ 2 := by
      have h := pow_le_pow_left₀ Metric.infDist_nonneg (hdist_le k) 2
      rwa [sq_abs] at h
    exact mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
  have hv_nn : 0 ≤ (star v ⬝ᵥ v).re := by rw [hnorm_v]; exact Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hres_nn : 0 ≤ (star res ⬝ᵥ res).re := by
    rw [hnorm_res]; exact Finset.sum_nonneg (fun _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))
  have hsq : (Metric.infDist lam (ringShiftedSpectrum spec n hn g) * Real.sqrt (star v ⬝ᵥ v).re) ^ 2 ≤
      (Real.sqrt (star res ⬝ᵥ res).re) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hv_nn, Real.sq_sqrt hres_nn]
    exact hsq_le
  exact le_of_sq_le_sq hsq (Real.sqrt_nonneg _)

/-! ### Part 3: Reverse/Forward Shift Bounds & Two-Vector Orthogonal Lower-Gap Transfer (TeX 587–644) -/

/-- **TeX 599–603 reverse shift lower bound (`-e / a ≤ b`):**
If `0 ≤ (inner ℂ v Av).re`, `a ≤ ‖v‖` (`0 < a`), and `‖Av - (b : ℂ) • v‖ ≤ e`, then `-e / a ≤ b`! -/
theorem reverse_shift_lower_bound {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {v Av : H} {a b e : ℝ} (ha : 0 < a) (hv : a ≤ ‖v‖)
    (hA_nn : 0 ≤ (@inner ℂ H _ v Av).re)
    (hres : ‖Av - (b : ℂ) • v‖ ≤ e) :
    -e / a ≤ b := by
  have hv_pos : 0 < ‖v‖ := lt_of_lt_of_le ha hv
  have h1 : (-b) * ‖v‖ ^ 2 ≤ (@inner ℂ H _ v (Av - (b : ℂ) • v)).re := by
    rw [inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, Complex.sub_re]
    simp only [Complex.coe_algebraMap, ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
    linarith
  have h2 : (@inner ℂ H _ v (Av - (b : ℂ) • v)).re ≤ ‖v‖ * ‖Av - (b : ℂ) • v‖ :=
    le_trans (le_trans (le_abs_self _) (Complex.abs_re_le_norm _)) (norm_inner_le_norm _ _)
  have h3 : (-b) * ‖v‖ ^ 2 ≤ ‖v‖ * e :=
    le_trans (le_trans h1 h2) (mul_le_mul_of_nonneg_left hres (norm_nonneg _))
  have h4 : (-b) * ‖v‖ ≤ e := by nlinarith
  have h5 : -b ≤ e / ‖v‖ := (le_div_iff₀ hv_pos).mpr h4
  have h6 : e / ‖v‖ ≤ e / a := by
    have he_nn : 0 ≤ e := le_trans (norm_nonneg _) hres
    exact div_le_div_of_nonneg_left he_nn ha hv
  rw [neg_div]; linarith

/-- **TeX 605–612 forward shift upper bound (`b ≤ e / a`):**
If `b * ‖v‖² ≤ (inner ℂ v Bv).re`, `a ≤ ‖v‖` (`0 < a`), and `‖Bv‖ ≤ e`, then `b ≤ e / a`! -/
theorem forward_shift_upper_bound {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {v Bv : H} {a b e : ℝ} (ha : 0 < a) (hv : a ≤ ‖v‖)
    (hB_ge : b * ‖v‖ ^ 2 ≤ (@inner ℂ H _ v Bv).re)
    (hres : ‖Bv‖ ≤ e) :
    b ≤ e / a := by
  have hv_pos : 0 < ‖v‖ := lt_of_lt_of_le ha hv
  have h1 : (@inner ℂ H _ v Bv).re ≤ ‖v‖ * ‖Bv‖ :=
    le_trans (le_trans (le_abs_self _) (Complex.abs_re_le_norm _)) (norm_inner_le_norm _ _)
  have h2 : b * ‖v‖ ^ 2 ≤ ‖v‖ * e :=
    le_trans (le_trans hB_ge h1) (mul_le_mul_of_nonneg_left hres (norm_nonneg _))
  have h3 : b * ‖v‖ ≤ e := by nlinarith
  have h4 : b ≤ e / ‖v‖ := (le_div_iff₀ hv_pos).mpr h3
  have h5 : e / ‖v‖ ≤ e / a := by
    have he_nn : 0 ≤ e := le_trans (norm_nonneg _) hres
    exact div_le_div_of_nonneg_left he_nn ha hv
  linarith

/-- **TeX 616–626 two-vector orthogonal linear-combination existence:**
For ANY two vectors `v₀, v₁` and ANY vector `Ψ` in a complex inner product space `H`, there exists
a unit coefficient vector `α : Fin 2 → ℂ` (`‖α 0‖² + ‖α 1‖² = 1`) such that
`inner ℂ Ψ (α 0 • v₀ + α 1 • v₁) = 0`! -/
theorem exists_unit_coeffs_orthogonal {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (Ψ v₀ v₁ : H) :
    ∃ α : Fin 2 → ℂ, ‖α 0‖ ^ 2 + ‖α 1‖ ^ 2 = 1 ∧
      @inner ℂ H _ Ψ (α 0 • v₀ + α 1 • v₁) = 0 := by
  let c₀ : ℂ := @inner ℂ H _ Ψ v₀
  let c₁ : ℂ := @inner ℂ H _ Ψ v₁
  by_cases h0 : c₀ = 0 ∧ c₁ = 0
  · refine ⟨![1, 0], by simp, ?_⟩
    simp [c₀, h0.1]
  · let r : ℝ := Real.sqrt (‖c₀‖ ^ 2 + ‖c₁‖ ^ 2)
    have hr_pos : 0 < r := by
      apply Real.sqrt_pos.mpr
      by_contra hle; push Not at hle
      have hsq0 : ‖c₀‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖c₀‖, sq_nonneg ‖c₁‖]
      have hsq1 : ‖c₁‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖c₀‖, sq_nonneg ‖c₁‖]
      exact h0 ⟨norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0), norm_eq_zero.mp (sq_eq_zero_iff.mp hsq1)⟩
    have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hr_pos)
    refine ⟨![c₁ / (r : ℂ), -c₀ / (r : ℂ)], ?_, ?_⟩
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, norm_div, norm_neg,
        Complex.norm_real, Real.norm_of_nonneg (le_of_lt hr_pos)]
      have hr2 : r ^ 2 = ‖c₀‖ ^ 2 + ‖c₁‖ ^ 2 := Real.sq_sqrt (by positivity)
      rw [div_pow, div_pow, ← add_div, add_comm, ← hr2, div_self (ne_of_gt (sq_pos_of_pos hr_pos))]
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
        inner_add_right, inner_smul_right]
      change (c₁ / (r : ℂ)) * c₀ + (-c₀ / (r : ℂ)) * c₁ = 0
      field_simp [hr_ne]; ring

/-- **TeX 616–626 two-vector orthogonal lower-gap transfer (`(b + γ) * a ≤ c * d + 2 * e`):**
Given `v₀, v₁, Bv₀, Bv₁, Ψ : H` with Gram lower bound `a * √(‖α 0‖² + ‖α 1‖²) ≤ ‖α 0 • v₀ + α 1 • v₁‖`,
second-vector upper bound `‖v₁‖ ≤ c`, residuals `‖Bv₀‖ ≤ e` and `‖Bv₁ - d • v₁‖ ≤ e` (`0 ≤ d`),
and lower-gap bound `(b + γ) * ‖w‖ ≤ ‖Bw‖` for `w ⊥ Ψ`:
proves `(b + γ) * a ≤ c * d + 2 * e`! -/
theorem two_vector_orth_lower_gap_transfer {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (Ψ v₀ v₁ Bv₀ Bv₁ : H) {a c d e b γ : ℝ}
    (hd : 0 ≤ d) (_he : 0 ≤ e)
    (hGram_lo : ∀ α : Fin 2 → ℂ, a * Real.sqrt (‖α 0‖ ^ 2 + ‖α 1‖ ^ 2) ≤ ‖α 0 • v₀ + α 1 • v₁‖)
    (hv₁_le : ‖v₁‖ ≤ c)
    (hres₀ : ‖Bv₀‖ ≤ e)
    (hres₁ : ‖Bv₁ - (d : ℂ) • v₁‖ ≤ e)
    (hgap_orth : ∀ α : Fin 2 → ℂ,
      @inner ℂ H _ Ψ (α 0 • v₀ + α 1 • v₁) = 0 →
      (b + γ) * ‖α 0 • v₀ + α 1 • v₁‖ ≤ ‖α 0 • Bv₀ + α 1 • Bv₁‖)
    (hbg_nn : 0 ≤ b + γ) :
    (b + γ) * a ≤ c * d + 2 * e := by
  obtain ⟨α, hα_unit, hα_orth⟩ := exists_unit_coeffs_orthogonal Ψ v₀ v₁
  have hw_lo : a ≤ ‖α 0 • v₀ + α 1 • v₁‖ := by
    have h := hGram_lo α
    rwa [hα_unit, Real.sqrt_one, mul_one] at h
  have hα0_le : ‖α 0‖ ≤ 1 := by
    have hsq : ‖α 0‖ ^ 2 ≤ 1 ^ 2 := by nlinarith [sq_nonneg ‖α 1‖]
    exact le_of_sq_le_sq hsq zero_le_one
  have hα1_le : ‖α 1‖ ≤ 1 := by
    have hsq : ‖α 1‖ ^ 2 ≤ 1 ^ 2 := by nlinarith [sq_nonneg ‖α 0‖]
    exact le_of_sq_le_sq hsq zero_le_one
  have hBw_le : ‖α 0 • Bv₀ + α 1 • Bv₁‖ ≤ c * d + 2 * e := by
    have hsplit : α 0 • Bv₀ + α 1 • Bv₁ =
        (α 1 * (d : ℂ)) • v₁ + (α 0 • Bv₀ + α 1 • (Bv₁ - (d : ℂ) • v₁)) := by
      rw [smul_sub, mul_smul]; abel
    rw [hsplit]
    have h1 : ‖(α 1 * (d : ℂ)) • v₁‖ ≤ c * d := by
      rw [norm_smul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hd]
      have hαd : ‖α 1‖ * d ≤ 1 * d := mul_le_mul_of_nonneg_right hα1_le hd
      have h2 : (‖α 1‖ * d) * ‖v₁‖ ≤ (1 * d) * c :=
        mul_le_mul hαd hv₁_le (norm_nonneg _) (by positivity)
      linarith
    have h2 : ‖α 0 • Bv₀‖ ≤ e := by
      rw [norm_smul]
      exact le_trans (mul_le_mul hα0_le hres₀ (norm_nonneg _) zero_le_one) (by linarith)
    have h3 : ‖α 1 • (Bv₁ - (d : ℂ) • v₁)‖ ≤ e := by
      rw [norm_smul]
      exact le_trans (mul_le_mul hα1_le hres₁ (norm_nonneg _) zero_le_one) (by linarith)
    calc ‖(α 1 * (d : ℂ)) • v₁ + (α 0 • Bv₀ + α 1 • (Bv₁ - (d : ℂ) • v₁))‖
        ≤ ‖(α 1 * (d : ℂ)) • v₁‖ + ‖α 0 • Bv₀ + α 1 • (Bv₁ - (d : ℂ) • v₁)‖ := norm_add_le _ _
      _ ≤ ‖(α 1 * (d : ℂ)) • v₁‖ + (‖α 0 • Bv₀‖ + ‖α 1 • (Bv₁ - (d : ℂ) • v₁)‖) :=
          add_le_add le_rfl (norm_add_le _ _)
      _ ≤ c * d + (e + e) := add_le_add h1 (add_le_add h2 h3)
      _ = c * d + 2 * e := by ring
  exact le_trans (mul_le_mul_of_nonneg_left hw_lo hbg_nn) (le_trans (hgap_orth α hα_orth) hBw_le)

/-! ### Part 4: Unconditional `gnsSpectrum` Properties & Full Assembly into `ReconnectionBridgeInput` (TeX 587–644) -/

/-- **Unconditional pure-Mathlib `gnsSpectrum` basic properties:**
For ANY infinite-line ground state `ω`:
1. `0 ∈ gnsSpectrum spec ω` (witnessed by `X = 1` on `m = 0`),
2. `IsClosed (gnsSpectrum spec ω)` (triangle inequality for the local state seminorm),
3. `∀ lam ∈ gnsSpectrum spec ω, 0 ≤ lam` (direct algebraic expansion using `IsGroundState spec ω`). -/
theorem gnsSpectrum_properties_unconditional (spec : SpinChainSpec)
    (ω : InfiniteLineState spec.d) (hω : IsGroundState spec ω) :
    0 ∈ gnsSpectrum spec ω ∧ IsClosed (gnsSpectrum spec ω) ∧
      ∀ lam ∈ gnsSpectrum spec ω, 0 ≤ lam := by
  have hzero : 0 ∈ gnsSpectrum spec ω := by
    intro ε hε
    refine ⟨0, 0, 1, ?_, ?_⟩
    · rw [Matrix.conjTranspose_one, Matrix.one_mul, ω.map_one]; norm_num
    · rw [Matrix.conjTranspose_one, Matrix.one_mul, ω.map_one, Complex.one_re, mul_one]
      have hcomm0 : localCommutator spec 0 1 = 0 := by
        unfold localCommutator meetingHam
        simp
      have hres0 : localResidualSq spec ω 0 0 0 1 = 0 := by
        unfold localResidualSq
        rw [hcomm0]
        simp only [Complex.ofReal_zero, zero_smul, sub_zero, Matrix.conjTranspose_zero,
          Matrix.zero_mul]
        have h0 := ω.map_smul (0 - ↑(spec.r - 1)) ((spec.r - 1) + 0 + (spec.r - 1)) 0 0
        simpa using h0
      rw [hres0, Complex.zero_re]
      positivity
  have hclosed : IsClosed (gnsSpectrum spec ω) := by
    rw [← closure_subset_iff_isClosed]
    intro x hx ε hε
    obtain ⟨y, hy_mem, hy_dist⟩ := Metric.mem_closure_iff.mp hx (ε / 2) (half_pos hε)
    obtain ⟨a, m, X, hX_pos, hres_y⟩ := hy_mem (ε / 2) (half_pos hε)
    refine ⟨a, m, X, hX_pos, ?_⟩
    let a' : ℤ := a - ↑(spec.r - 1)
    let len : ℕ := (spec.r - 1) + m + (spec.r - 1)
    let ρ := stateDensityMatrix ω a' len
    have hρ_psd : ρ.PosSemidef := (stateDensityMatrix_isDensityMatrix ω a' len).1
    let Xe := shiftEmbed (spec.r - 1) m (spec.r - 1) X
    let C := localCommutator spec m X
    let Ry := C - (y : ℂ) • Xe
    let Rx := C - (x : ℂ) • Xe
    have hRx_eq : Rx = Ry + ((y - x : ℝ) : ℂ) • Xe := by
      dsimp only [Rx, Ry]
      rw [Complex.ofReal_sub, sub_smul]
      abel
    have heval_eq : ∀ Z : LocalObs spec.d len, ω.eval a' len Z = densityEval ρ Z := fun Z =>
      (densityEval_stateDensityMatrix ω a' len Z).symm
    have hXe_norm : (ω.eval a' len (Xeᴴ * Xe)).re = (ω.eval a m (Xᴴ * X)).re := by
      have hmul : Xeᴴ * Xe = shiftEmbed (spec.r - 1) m (spec.r - 1) (Xᴴ * X) := by
        dsimp only [Xe]
        rw [shiftEmbed_conjTranspose, shiftEmbed_mul]
      rw [hmul, ω.map_shiftEmbed]
    have hnorm_sq : ∀ Z : LocalObs spec.d len,
        0 ≤ (densityEval ρ (Zᴴ * Z)).re := fun Z =>
      (densityEval_pos hρ_psd Z).2
    -- Cauchy–Schwarz for `ρ`: `|(ρ(Aᴴ B)).re| ≤ √(ρ(Aᴴ A).re) * √(ρ(Bᴴ B).re)`
    have htri : Real.sqrt (densityEval ρ (Rxᴴ * Rx)).re ≤
        Real.sqrt (densityEval ρ (Ryᴴ * Ry)).re +
          |y - x| * Real.sqrt (densityEval ρ (Xeᴴ * Xe)).re := by
      have hexp : densityEval ρ (Rxᴴ * Rx) =
          densityEval ρ (Ryᴴ * Ry) +
            ((y - x : ℝ) : ℂ) * densityEval ρ (Ryᴴ * Xe) +
            ((y - x : ℝ) : ℂ) * densityEval ρ (Xeᴴ * Ry) +
            (((y - x) ^ 2 : ℝ) : ℂ) * densityEval ρ (Xeᴴ * Xe) := by
        rw [hRx_eq, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Complex.star_def,
          Complex.conj_ofReal, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
          Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
          densityEval_add, densityEval_add, densityEval_add, densityEval_smul, densityEval_smul,
          densityEval_smul, Complex.ofReal_pow, sq]
        ring
      have hconj : densityEval ρ (Xeᴴ * Ry) = star (densityEval ρ (Ryᴴ * Xe)) := by
        have h1 := densityEval_conjTranspose hρ_psd.isHermitian (Ryᴴ * Xe)
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose] at h1
        exact h1
      have hcs_sq : (densityEval ρ (Ryᴴ * Xe)).re ^ 2 ≤
          (densityEval ρ (Ryᴴ * Ry)).re * (densityEval ρ (Xeᴴ * Xe)).re := by
        by_cases hB : (densityEval ρ (Xeᴴ * Xe)).re = 0
        · by_contra hgt
          push Not at hgt
          have hne : (densityEval ρ (Ryᴴ * Xe)).re ≠ 0 := by
            intro h0; rw [h0, zero_pow (by norm_num), hB, mul_zero] at hgt; linarith
          let t : ℝ := -((densityEval ρ (Ryᴴ * Ry)).re + 1) / (2 * (densityEval ρ (Ryᴴ * Xe)).re)
          have hnn := hnorm_sq (Ry + (t : ℂ) • Xe)
          have hquad : densityEval ρ ((Ry + (t : ℂ) • Xe)ᴴ * (Ry + (t : ℂ) • Xe)) =
              densityEval ρ (Ryᴴ * Ry) + (t : ℂ) * densityEval ρ (Ryᴴ * Xe) +
              (t : ℂ) * star (densityEval ρ (Ryᴴ * Xe)) + ((t ^ 2 : ℝ) : ℂ) * densityEval ρ (Xeᴴ * Xe) := by
            rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Complex.star_def,
              Complex.conj_ofReal, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
              Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
              densityEval_add, densityEval_add, densityEval_add, densityEval_smul, densityEval_smul,
              densityEval_smul, hconj, Complex.ofReal_pow, sq, Complex.star_def]
            ring
          rw [hquad] at hnn
          simp only [Complex.add_re, Complex.re_ofReal_mul, Complex.star_def, Complex.conj_re] at hnn
          rw [hB, mul_zero, add_zero] at hnn
          have ht2 : t * (densityEval ρ (Ryᴴ * Xe)).re + t * (densityEval ρ (Ryᴴ * Xe)).re =
              -((densityEval ρ (Ryᴴ * Ry)).re + 1) := by
            dsimp only [t]; field_simp [hne]; ring
          linarith
        · have hB_pos : 0 < (densityEval ρ (Xeᴴ * Xe)).re := lt_of_le_of_ne (hnorm_sq Xe) (Ne.symm hB)
          let t : ℝ := -(densityEval ρ (Ryᴴ * Xe)).re / (densityEval ρ (Xeᴴ * Xe)).re
          have hnn := hnorm_sq (Ry + (t : ℂ) • Xe)
          have hquad : densityEval ρ ((Ry + (t : ℂ) • Xe)ᴴ * (Ry + (t : ℂ) • Xe)) =
              densityEval ρ (Ryᴴ * Ry) + (t : ℂ) * densityEval ρ (Ryᴴ * Xe) +
              (t : ℂ) * star (densityEval ρ (Ryᴴ * Xe)) + ((t ^ 2 : ℝ) : ℂ) * densityEval ρ (Xeᴴ * Xe) := by
            rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Complex.star_def,
              Complex.conj_ofReal, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
              Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
              densityEval_add, densityEval_add, densityEval_add, densityEval_smul, densityEval_smul,
              densityEval_smul, hconj, Complex.ofReal_pow, sq, Complex.star_def]
            ring
          rw [hquad] at hnn
          simp only [Complex.add_re, Complex.re_ofReal_mul, Complex.star_def, Complex.conj_re] at hnn
          have hmul := mul_nonneg hnn (le_of_lt hB_pos)
          have hsimp : ((densityEval ρ (Ryᴴ * Ry)).re + t * (densityEval ρ (Ryᴴ * Xe)).re +
              t * (densityEval ρ (Ryᴴ * Xe)).re + t ^ 2 * (densityEval ρ (Xeᴴ * Xe)).re) *
              (densityEval ρ (Xeᴴ * Xe)).re =
              (densityEval ρ (Ryᴴ * Ry)).re * (densityEval ρ (Xeᴴ * Xe)).re -
                (densityEval ρ (Ryᴴ * Xe)).re ^ 2 := by
            dsimp only [t]; field_simp [ne_of_gt hB_pos]; ring
          linarith
      have hcs : |(densityEval ρ (Ryᴴ * Xe)).re| ≤
          Real.sqrt (densityEval ρ (Ryᴴ * Ry)).re * Real.sqrt (densityEval ρ (Xeᴴ * Xe)).re := by
        rw [← Real.sqrt_mul (hnorm_sq Ry), ← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt hcs_sq
      have hre : (densityEval ρ (Rxᴴ * Rx)).re ≤
          (Real.sqrt (densityEval ρ (Ryᴴ * Ry)).re +
            |y - x| * Real.sqrt (densityEval ρ (Xeᴴ * Xe)).re) ^ 2 := by
        rw [hexp, hconj]
        simp only [Complex.add_re, Complex.re_ofReal_mul, Complex.star_def, Complex.conj_re]
        have hcross : (y - x) * (densityEval ρ (Ryᴴ * Xe)).re ≤
            |y - x| * (Real.sqrt (densityEval ρ (Ryᴴ * Ry)).re * Real.sqrt (densityEval ρ (Xeᴴ * Xe)).re) := by
          calc (y - x) * (densityEval ρ (Ryᴴ * Xe)).re
              ≤ |(y - x) * (densityEval ρ (Ryᴴ * Xe)).re| := le_abs_self _
            _ = |y - x| * |(densityEval ρ (Ryᴴ * Xe)).re| := abs_mul _ _
            _ ≤ |y - x| * (Real.sqrt (densityEval ρ (Ryᴴ * Ry)).re * Real.sqrt (densityEval ρ (Xeᴴ * Xe)).re) :=
                mul_le_mul_of_nonneg_left hcs (abs_nonneg _)
        have hsq1 : (Real.sqrt (densityEval ρ (Ryᴴ * Ry)).re) ^ 2 = (densityEval ρ (Ryᴴ * Ry)).re :=
          Real.sq_sqrt (hnorm_sq Ry)
        have hsq2 : (Real.sqrt (densityEval ρ (Xeᴴ * Xe)).re) ^ 2 = (densityEval ρ (Xeᴴ * Xe)).re :=
          Real.sq_sqrt (hnorm_sq Xe)
        have habs_sq : |y - x| ^ 2 = (y - x) ^ 2 := sq_abs (y - x)
        nlinarith
      have hrhs_nn : 0 ≤ Real.sqrt (densityEval ρ (Ryᴴ * Ry)).re +
          |y - x| * Real.sqrt (densityEval ρ (Xeᴴ * Xe)).re := by positivity
      calc Real.sqrt (densityEval ρ (Rxᴴ * Rx)).re
          ≤ Real.sqrt ((Real.sqrt (densityEval ρ (Ryᴴ * Ry)).re +
              |y - x| * Real.sqrt (densityEval ρ (Xeᴴ * Xe)).re) ^ 2) := Real.sqrt_le_sqrt hre
        _ = Real.sqrt (densityEval ρ (Ryᴴ * Ry)).re +
              |y - x| * Real.sqrt (densityEval ρ (Xeᴴ * Xe)).re := Real.sqrt_sq hrhs_nn
    have hRy_lt : Real.sqrt (densityEval ρ (Ryᴴ * Ry)).re <
        (ε / 2) * Real.sqrt (densityEval ρ (Xeᴴ * Xe)).re := by
      have h1 : (densityEval ρ (Ryᴴ * Ry)).re < (ε / 2) ^ 2 * (densityEval ρ (Xeᴴ * Xe)).re := by
        rw [← heval_eq, ← heval_eq, hXe_norm]
        exact hres_y
      have h2 := Real.sqrt_lt_sqrt (hnorm_sq Ry) h1
      rwa [Real.sqrt_mul (sq_nonneg (ε / 2)), Real.sqrt_sq (le_of_lt (half_pos hε))] at h2
    have hdist_lt : |y - x| < ε / 2 := by
      rw [Real.dist_eq, abs_sub_comm] at hy_dist
      exact hy_dist
    have hXe_sqrt_pos : 0 < Real.sqrt (densityEval ρ (Xeᴴ * Xe)).re := by
      rw [← heval_eq, hXe_norm]; exact Real.sqrt_pos.mpr hX_pos
    have hRx_lt : Real.sqrt (densityEval ρ (Rxᴴ * Rx)).re <
        ε * Real.sqrt (densityEval ρ (Xeᴴ * Xe)).re := by
      have h2 : |y - x| * Real.sqrt (densityEval ρ (Xeᴴ * Xe)).re <
          (ε / 2) * Real.sqrt (densityEval ρ (Xeᴴ * Xe)).re :=
        mul_lt_mul_of_pos_right hdist_lt hXe_sqrt_pos
      linarith
    have hRx_sq : (densityEval ρ (Rxᴴ * Rx)).re < ε ^ 2 * (densityEval ρ (Xeᴴ * Xe)).re := by
      have h1 : (Real.sqrt (densityEval ρ (Rxᴴ * Rx)).re) ^ 2 <
          (ε * Real.sqrt (densityEval ρ (Xeᴴ * Xe)).re) ^ 2 :=
        pow_lt_pow_left₀ hRx_lt (Real.sqrt_nonneg _) (by norm_num)
      rw [Real.sq_sqrt (hnorm_sq Rx), mul_pow, Real.sq_sqrt (hnorm_sq Xe)] at h1
      exact h1
    change (ω.eval a' len (Rxᴴ * Rx)).re < ε ^ 2 * (ω.eval a m (Xᴴ * X)).re
    rw [heval_eq, ← hXe_norm, heval_eq]
    exact hRx_sq
  have hnonneg : ∀ lam ∈ gnsSpectrum spec ω, 0 ≤ lam := by
    intro lam hlam
    by_contra hneg
    push Not at hneg
    have hε : 0 < -lam / 2 := by linarith
    obtain ⟨a, m, X, hX_pos, hres_lt⟩ := hlam (-lam / 2) hε
    let a' : ℤ := a - ↑(spec.r - 1)
    let len : ℕ := (spec.r - 1) + m + (spec.r - 1)
    let Xe := shiftEmbed (spec.r - 1) m (spec.r - 1) X
    let C := localCommutator spec m X
    have hXe_norm : (ω.eval a' len (Xeᴴ * Xe)).re = (ω.eval a m (Xᴴ * X)).re := by
      have hmul : Xeᴴ * Xe = shiftEmbed (spec.r - 1) m (spec.r - 1) (Xᴴ * X) := by
        dsimp only [Xe]; rw [shiftEmbed_conjTranspose, shiftEmbed_mul]
      rw [hmul, ω.map_shiftEmbed]
    have hexp : localResidualSq spec ω a m lam X =
        ω.eval a' len (Cᴴ * C) - (lam : ℂ) * ω.eval a' len (Cᴴ * Xe) -
        (lam : ℂ) * ω.eval a' len (Xeᴴ * C) + ((lam ^ 2 : ℝ) : ℂ) * ω.eval a' len (Xeᴴ * Xe) := by
      unfold localResidualSq
      change ω.eval a' len ((C - (lam : ℂ) • Xe)ᴴ * (C - (lam : ℂ) • Xe)) = _
      have halg : (C - (lam : ℂ) • Xe)ᴴ * (C - (lam : ℂ) • Xe) =
          Cᴴ * C + (-(lam : ℂ)) • (Cᴴ * Xe) + (-(lam : ℂ)) • (Xeᴴ * C) +
            ((lam ^ 2 : ℝ) : ℂ) • (Xeᴴ * Xe) := by
        rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Complex.star_def,
          Complex.conj_ofReal, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
          Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
          Complex.ofReal_pow, sq]
        simp only [neg_smul]
        abel
      rw [halg, ω.map_add, ω.map_add, ω.map_add, ω.map_smul, ω.map_smul, ω.map_smul]
      ring
    have hconj : ω.eval a' len (Cᴴ * Xe) = star (ω.eval a' len (Xeᴴ * C)) := by
      have h1 := ω.map_conjTranspose a' len (Xeᴴ * C)
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose] at h1
      exact h1
    have hC_nn : 0 ≤ (ω.eval a' len (Cᴴ * C)).re := (ω.map_pos a' len C).2
    have hE_nn : 0 ≤ (ω.eval a' len (Xeᴴ * C)).re := (hω a m X).2
    have hre : lam ^ 2 * (ω.eval a m (Xᴴ * X)).re ≤ (localResidualSq spec ω a m lam X).re := by
      rw [hexp, hconj]
      simp only [Complex.add_re, Complex.sub_re, Complex.re_ofReal_mul, Complex.star_def,
        Complex.conj_re]
      rw [hXe_norm]
      nlinarith
    nlinarith
  exact ⟨hzero, hclosed, hnonneg⟩

/-- Disjoint-support commutation on an `n`-site ring (self-contained copy avoiding private import). -/
private theorem embedOnRing_comm_disj_rec {d r n : ℕ} (hn0 : 0 < n) (x : Fin n)
    (T : LocalObs d r) (lo hi : ℕ) (_hhi : hi ≤ n) (B : LocalObs d n)
    (hB_supp : ∀ σ τ : Fin n → Fin d,
      (¬ ∀ k : Fin n, (k.val < lo ∨ hi ≤ k.val) → σ k = τ k) → B σ τ = 0)
    (hB_indep : ∀ σ₁ τ₁ σ₂ τ₂ : Fin n → Fin d,
      (∀ k : Fin n, lo ≤ k.val → k.val < hi → σ₁ k = σ₂ k ∧ τ₁ k = τ₂ k) →
      (∀ k : Fin n, (k.val < lo ∨ hi ≤ k.val) → σ₁ k = τ₁ k) →
      (∀ k : Fin n, (k.val < lo ∨ hi ≤ k.val) → σ₂ k = τ₂ k) →
      B σ₁ τ₁ = B σ₂ τ₂)
    (hdisj : ∀ j : Fin r, (ringSite n hn0 x j.val).val < lo ∨ hi ≤ (ringSite n hn0 x j.val).val) :
    embedOnRing hn0 x T * B = B * embedOnRing hn0 x T := by
  ext σ τ
  simp only [Matrix.mul_apply]
  let inT (k : Fin n) : Prop := ∃ j : Fin r, ringSite n hn0 x j.val = k
  let inB (k : Fin n) : Prop := lo ≤ k.val ∧ k.val < hi
  have hdisj' : ∀ k : Fin n, inT k → ¬ inB k := by
    rintro k ⟨j, rfl⟩ ⟨h1, h2⟩; rcases hdisj j with h | h <;> omega
  by_cases hout : ∀ k : Fin n, ¬ inT k → ¬ inB k → σ k = τ k
  · let ρ₁ : Fin n → Fin d := fun k => if lo ≤ k.val ∧ k.val < hi then σ k else τ k
    let ρ₂ : Fin n → Fin d := fun k => if lo ≤ k.val ∧ k.val < hi then τ k else σ k
    have hLHS : ∑ ρ : Fin n → Fin d, embedOnRing hn0 x T σ ρ * B ρ τ =
        embedOnRing hn0 x T σ ρ₁ * B ρ₁ τ := by
      refine Finset.sum_eq_single ρ₁ ?_ (fun h => absurd (Finset.mem_univ ρ₁) h)
      intro ρ _ hne
      by_cases hT : ∀ k : Fin n, (∀ j : Fin r, ringSite n hn0 x j.val ≠ k) → σ k = ρ k
      · by_cases hB : ∀ k : Fin n, (k.val < lo ∨ hi ≤ k.val) → ρ k = τ k
        · exfalso; apply hne; funext k
          by_cases hk : lo ≤ k.val ∧ k.val < hi
          · dsimp only [ρ₁]; rw [ite_eq_left hk]
            exact (hT k (fun j heq => hdisj' k ⟨j, heq⟩ hk)).symm
          · dsimp only [ρ₁]; rw [ite_eq_right hk]; exact hB k (by omega)
        · rw [hB_supp ρ τ hB, mul_zero]
      · simp [embedOnRing, hT]
    have hRHS : ∑ ρ : Fin n → Fin d, B σ ρ * embedOnRing hn0 x T ρ τ =
        B σ ρ₂ * embedOnRing hn0 x T ρ₂ τ := by
      refine Finset.sum_eq_single ρ₂ ?_ (fun h => absurd (Finset.mem_univ ρ₂) h)
      intro ρ _ hne
      by_cases hB : ∀ k : Fin n, (k.val < lo ∨ hi ≤ k.val) → σ k = ρ k
      · by_cases hT : ∀ k : Fin n, (∀ j : Fin r, ringSite n hn0 x j.val ≠ k) → ρ k = τ k
        · exfalso; apply hne; funext k
          by_cases hk : lo ≤ k.val ∧ k.val < hi
          · dsimp only [ρ₂]; rw [ite_eq_left hk]
            exact hT k (fun j heq => hdisj' k ⟨j, heq⟩ hk)
          · dsimp only [ρ₂]; rw [ite_eq_right hk]; exact (hB k (by omega)).symm
        · simp [embedOnRing, hT]
      · rw [hB_supp σ ρ hB, zero_mul]
    rw [hLHS, hRHS, mul_comm]
    congr 1
    · exact hB_indep ρ₁ τ σ ρ₂
        (fun k h1 h2 => ⟨by dsimp only [ρ₁]; rw [ite_eq_left ⟨h1, h2⟩],
          by dsimp only [ρ₂]; rw [ite_eq_left ⟨h1, h2⟩]⟩)
        (fun k hk => by dsimp only [ρ₁]; rw [ite_eq_right (by omega)])
        (fun k hk => by dsimp only [ρ₂]; rw [ite_eq_right (by omega)])
    · have hT1 : ∀ k : Fin n, (∀ j : Fin r, ringSite n hn0 x j.val ≠ k) → σ k = ρ₁ k := by
        intro k hnotT; dsimp only [ρ₁]; split_ifs with hk
        · rfl
        · exact hout k (fun ⟨j, hj⟩ => hnotT j hj) hk
      have hT2 : ∀ k : Fin n, (∀ j : Fin r, ringSite n hn0 x j.val ≠ k) → ρ₂ k = τ k := by
        intro k hnotT; dsimp only [ρ₂]; split_ifs with hk
        · rfl
        · exact hout k (fun ⟨j, hj⟩ => hnotT j hj) hk
      unfold embedOnRing; rw [ite_eq_left hT1, ite_eq_left hT2]
      congr 1
      · funext j; dsimp only [ρ₂]; rw [ite_eq_right (hdisj' _ ⟨j, rfl⟩)]
      · funext j; dsimp only [ρ₁]; rw [ite_eq_right (hdisj' _ ⟨j, rfl⟩)]
  · push Not at hout
    obtain ⟨k₀, hnotT, hnotB, hne⟩ := hout
    have hL0 : ∑ ρ : Fin n → Fin d, embedOnRing hn0 x T σ ρ * B ρ τ = 0 := by
      refine Finset.sum_eq_zero (fun ρ _ => ?_)
      by_cases hT : ∀ k : Fin n, (∀ j : Fin r, ringSite n hn0 x j.val ≠ k) → σ k = ρ k
      · have hB : ¬ ∀ k : Fin n, (k.val < lo ∨ hi ≤ k.val) → ρ k = τ k := by
          intro h
          exact hne ((hT k₀ (fun j hj => hnotT ⟨j, hj⟩)).trans (h k₀ (by dsimp only [inB] at hnotB; omega)))
        rw [hB_supp ρ τ hB, mul_zero]
      · simp [embedOnRing, hT]
    have hR0 : ∑ ρ : Fin n → Fin d, B σ ρ * embedOnRing hn0 x T ρ τ = 0 := by
      refine Finset.sum_eq_zero (fun ρ _ => ?_)
      by_cases hB : ∀ k : Fin n, (k.val < lo ∨ hi ≤ k.val) → σ k = ρ k
      · have hT : ¬ ∀ k : Fin n, (∀ j : Fin r, ringSite n hn0 x j.val ≠ k) → ρ k = τ k := by
          intro h
          exact hne ((hB k₀ (by dsimp only [inB] at hnotB; omega)).trans (h k₀ (fun j hj => hnotT ⟨j, hj⟩)))
        simp [embedOnRing, hT]
      · rw [hB_supp σ ρ hB, zero_mul]
    rw [hL0, hR0]

/-- **Exact Ring Commutator Away from Twist Cut:**
For any `X : LocalObs spec.d m₀` embedded at `[off + (r - 1), off + (r - 1) + m₀)` inside
`[off, off + len₀)` (`spec.r ≤ off`, `off + len₀ + spec.r ≤ n`), the commutator with ANY
twisted ring Hamiltonian `ringHamiltonian spec n hn0 g` equals `embedRingWindow off _ (localCommutator spec m₀ X)`! -/
theorem embedRingWindow_localCommutator (spec : SpinChainSpec) (m₀ off n : ℕ)
    (hn0 : 0 < n) (hoff_lo : spec.r ≤ off)
    (hoff_hi : off + ((spec.r - 1) + m₀ + (spec.r - 1)) + spec.r ≤ n)
    (g : OnSiteSymmetry spec) (X : LocalObs spec.d m₀) :
    let len₀ := (spec.r - 1) + m₀ + (spec.r - 1)
    let hbound : off + len₀ ≤ n := by omega
    let XR := embedRingWindow off hbound (shiftEmbed (spec.r - 1) m₀ (spec.r - 1) X)
    ringHamiltonian spec n hn0 g * XR - XR * ringHamiltonian spec n hn0 g =
      embedRingWindow off hbound (localCommutator spec m₀ X) := by
  intro len₀ hbound XR
  cases m₀ with
  | zero =>
    have hcomm0 : localCommutator spec 0 X = 0 := by unfold localCommutator meetingHam; simp
    rw [hcomm0]
    have hXR_scalar : XR = X (fun j => Fin.elim0 j) (fun j => Fin.elim0 j) • (1 : LocalObs spec.d n) := by
      ext σ τ
      simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      dsimp only [XR]
      unfold embedRingWindow shiftEmbed
      by_cases hστ : σ = τ
      · subst hστ
        simp only [↓reduceIte, implies_true, mul_one]
        congr 1 <;> (funext j; exact Fin.elim0 j)
      · simp only [hστ, ↓reduceIte, mul_zero]
        by_cases h1 : ∀ k : Fin n, (k.val < off ∨ off + len₀ ≤ k.val) → σ k = τ k
        · rw [ite_eq_left h1]
          have h2 : ¬ ∀ k : Fin len₀, (k.val < spec.r - 1 ∨ spec.r - 1 + 0 ≤ k.val) →
              σ ⟨off + k.val, by have := k.isLt; omega⟩ = τ ⟨off + k.val, by have := k.isLt; omega⟩ := by
            intro h2; apply hστ; funext k
            by_cases hk : off ≤ k.val ∧ k.val < off + len₀
            · have hk' := h2 ⟨k.val - off, by omega⟩ (by omega)
              have hidx : (⟨off + (k.val - off), by have := k.isLt; omega⟩ : Fin n) = k :=
                Fin.ext (Nat.add_sub_of_le hk.1)
              simpa [hidx] using hk'
            · exact h1 k (by omega)
          rw [ite_eq_right h2]
        · rw [ite_eq_right h1]
    have hzero : embedRingWindow off hbound (0 : LocalObs spec.d len₀) = 0 := by
      ext σ τ; simp [embedRingWindow]
    rw [hzero, hXR_scalar, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul, sub_self]
  | succ m' =>
    unfold ringHamiltonian localCommutator meetingHam
    rw [embedRingWindow_sub, embedRingWindow_mul, embedRingWindow_mul, embedRingWindow_sum]
    rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib,
      Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    let loJ : ℕ := off + (spec.r - 1)
    let hiJ : ℕ := off + (spec.r - 1) + (m' + 1)
    let active : Finset (Fin n) :=
      (Finset.univ : Finset (Fin (m' + spec.r))).map
        ⟨fun j => ⟨off + j.val, by have := j.isLt; have := spec.hr; omega⟩,
         fun j₁ j₂ h => Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega)⟩
    have hzero_out : ∀ x : Fin n, x ∉ active →
        embedOnRing hn0 x (twistTerm spec n x g) * XR -
        XR * embedOnRing hn0 x (twistTerm spec n x g) = 0 := by
      intro x hx
      refine sub_eq_zero.mpr (embedOnRing_comm_disj_rec hn0 x _ loJ hiJ (by omega) XR ?_ ?_ ?_)
      · intro σ τ hnot
        unfold XR embedRingWindow shiftEmbed
        by_cases hI : ∀ k : Fin n, (k.val < off ∨ off + len₀ ≤ k.val) → σ k = τ k
        · rw [ite_eq_left hI]
          have hJ : ¬ ∀ k : Fin len₀,
              (k.val < spec.r - 1 ∨ spec.r - 1 + (m' + 1) ≤ k.val) →
              σ ⟨off + k.val, by have := k.isLt; omega⟩ = τ ⟨off + k.val, by have := k.isLt; omega⟩ := by
            intro hJ; apply hnot; intro k hk
            by_cases hmid : off ≤ k.val ∧ k.val < off + len₀
            · have h2 := hJ ⟨k.val - off, by omega⟩ (by dsimp only [loJ, hiJ] at hk ⊢; omega)
              have hidx : (⟨off + (k.val - off), by have := k.isLt; omega⟩ : Fin n) = k :=
                Fin.ext (Nat.add_sub_of_le hmid.1)
              simpa [hidx] using h2
            · exact hI k (by omega)
          rw [ite_eq_right hJ]
        · rw [ite_eq_right hI]
      · intro σ₁ τ₁ σ₂ τ₂ hJ h1 h2
        have hI1 : ∀ k : Fin n, (k.val < off ∨ off + len₀ ≤ k.val) → σ₁ k = τ₁ k :=
          fun k hk => h1 k (by dsimp only [loJ, hiJ]; omega)
        have hI2 : ∀ k : Fin n, (k.val < off ∨ off + len₀ ≤ k.val) → σ₂ k = τ₂ k :=
          fun k hk => h2 k (by dsimp only [loJ, hiJ]; omega)
        have hS1 : ∀ k : Fin len₀,
            (k.val < spec.r - 1 ∨ spec.r - 1 + (m' + 1) ≤ k.val) →
            σ₁ ⟨off + k.val, by have := k.isLt; omega⟩ = τ₁ ⟨off + k.val, by have := k.isLt; omega⟩ :=
          fun k hk => h1 ⟨off + k.val, by have := k.isLt; omega⟩ (by dsimp only [loJ, hiJ]; omega)
        have hS2 : ∀ k : Fin len₀,
            (k.val < spec.r - 1 ∨ spec.r - 1 + (m' + 1) ≤ k.val) →
            σ₂ ⟨off + k.val, by have := k.isLt; omega⟩ = τ₂ ⟨off + k.val, by have := k.isLt; omega⟩ :=
          fun k hk => h2 ⟨off + k.val, by have := k.isLt; omega⟩ (by dsimp only [loJ, hiJ]; omega)
        unfold XR embedRingWindow shiftEmbed
        rw [ite_eq_left hI1, ite_eq_left hI2, ite_eq_left hS1, ite_eq_left hS2]
        congr 1
        · funext j; exact (hJ ⟨off + (spec.r - 1 + j.val), by have := j.isLt; omega⟩
            (by dsimp only [loJ]; omega) (by dsimp only [hiJ]; have := j.isLt; omega)).1
        · funext j; exact (hJ ⟨off + (spec.r - 1 + j.val), by have := j.isLt; omega⟩
            (by dsimp only [loJ]; omega) (by dsimp only [hiJ]; have := j.isLt; omega)).2
      · intro j
        by_contra hmem
        push Not at hmem
        have hj := j.isLt; have hxlt := x.isLt; have hr := spec.hr
        have hnowrap : x.val + j.val < n := by
          by_contra hge; push Not at hge
          have hmod : (x.val + j.val) % n = x.val + j.val - n :=
            (Nat.mod_eq_sub_mod hge).trans (Nat.mod_eq_of_lt (by omega))
          simp only [ringSite, hmod] at hmem
          dsimp only [loJ] at hmem; omega
        have hmod : (x.val + j.val) % n = x.val + j.val := Nat.mod_eq_of_lt hnowrap
        simp only [ringSite, hmod] at hmem
        dsimp only [loJ, hiJ] at hmem
        apply hx; rw [Finset.mem_map]
        refine ⟨⟨x.val - off, by omega⟩, Finset.mem_univ _, Fin.ext (by change off + (x.val - off) = x.val; omega)⟩
    rw [← Finset.sum_subset (Finset.subset_univ active) (fun x _ hx => hzero_out x hx), Finset.sum_map]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    let xj : Fin n := ⟨off + j.val, by have := j.isLt; have := spec.hr; omega⟩
    have hterm : embedOnRing hn0 xj (twistTerm spec n xj g) =
        embedRingWindow off hbound (embedSubinterval j.val (meetingHam_bound spec.hr j) spec.p) := by
      have htwist1 : twistUnitary spec.r n xj g.U = 1 := by
        ext σ τ; unfold twistUnitary
        have hlt : ∀ k : Fin spec.r, ¬ (n ≤ xj.val + k.val) := by
          intro k; have := k.isLt; have := j.isLt; have := spec.hr; dsimp only [xj]; omega
        simp only [hlt, ↓reduceIte]
        by_cases hστ : σ = τ
        · subst hστ; simp
        · rw [Matrix.one_apply_ne hστ]
          obtain ⟨k, hk⟩ := Function.ne_iff.mp hστ
          exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hk])
      have htw : twistTerm spec n xj g = spec.p := by unfold twistTerm; rw [htwist1]; simp
      rw [htw]
      ext σ τ
      unfold embedOnRing embedRingWindow embedSubinterval
      have hj := j.isLt; have hr := spec.hr
      have hsite : ∀ k : Fin spec.r, ringSite n hn0 xj k.val =
          ⟨off + (j.val + k.val), by have := k.isLt; omega⟩ := fun k => by
        apply Fin.ext; dsimp only [ringSite, xj]
        have hlt : off + j.val + k.val < n := by have := k.isLt; omega
        rw [Nat.mod_eq_of_lt hlt, Nat.add_assoc]
      have hcond : (∀ k : Fin n, (∀ i : Fin spec.r, ringSite n hn0 xj i.val ≠ k) → σ k = τ k) ↔
          ((∀ k : Fin n, (k.val < off ∨ off + len₀ ≤ k.val) → σ k = τ k) ∧
           (∀ k : Fin len₀, (k.val < j.val ∨ j.val + spec.r ≤ k.val) →
              σ ⟨off + k.val, by have := k.isLt; omega⟩ = τ ⟨off + k.val, by have := k.isLt; omega⟩)) := by
        constructor
        · intro h
          refine ⟨fun k hk => h k (fun i hi => by rw [hsite i] at hi; have := congrArg Fin.val hi; dsimp only at this; have := i.isLt; omega),
            fun k hk => h ⟨off + k.val, by have := k.isLt; omega⟩ (fun i hi => by rw [hsite i] at hi; have := congrArg Fin.val hi; dsimp only at this; have := i.isLt; omega)⟩
        · rintro ⟨h1, h2⟩ k hk
          by_cases hmid : off ≤ k.val ∧ k.val < off + len₀
          · have hnot : k.val - off < j.val ∨ j.val + spec.r ≤ k.val - off := by
              by_contra hc; push Not at hc
              have hlt : k.val - off - j.val < spec.r := by omega
              apply hk ⟨k.val - off - j.val, hlt⟩
              rw [hsite]; apply Fin.ext; dsimp only; omega
            have h3 := h2 ⟨k.val - off, by omega⟩ hnot
            have hidx : (⟨off + (k.val - off), by have := k.isLt; omega⟩ : Fin n) = k :=
              Fin.ext (Nat.add_sub_of_le hmid.1)
            simpa [hidx] using h3
          · exact h1 k (by omega)
      by_cases hL : ∀ k : Fin n, (∀ i : Fin spec.r, ringSite n hn0 xj i.val ≠ k) → σ k = τ k
      · obtain ⟨h1, h2⟩ := hcond.mp hL
        rw [ite_eq_left hL, ite_eq_left h1, ite_eq_left h2]
        congr 1 <;> (funext i; rw [hsite i])
      · rw [ite_eq_right hL]
        by_cases h1 : ∀ k : Fin n, (k.val < off ∨ off + len₀ ≤ k.val) → σ k = τ k
        · have h2 : ¬ ∀ k : Fin len₀, (k.val < j.val ∨ j.val + spec.r ≤ k.val) →
              σ ⟨off + k.val, by have := k.isLt; omega⟩ = τ ⟨off + k.val, by have := k.isLt; omega⟩ :=
            fun h2 => hL (hcond.mpr ⟨h1, h2⟩)
          rw [ite_eq_left h1, ite_eq_right h2]
        · rw [ite_eq_right h1]
    change embedOnRing hn0 xj (twistTerm spec n xj g) * XR -
        XR * embedOnRing hn0 xj (twistTerm spec n xj g) = _
    rw [hterm]

/-- Compatibility of `embedRingWindow` with `embedSubinterval`. -/
private theorem embedRingWindow_embedSubinterval_rec {d len₁ len₂ n : ℕ}
    (off₁ off₂ : ℕ) (h₁ : off₁ + len₁ ≤ n) (h₂ : off₂ + len₂ ≤ len₁) (A : LocalObs d len₂) :
    embedRingWindow off₁ h₁ (embedSubinterval off₂ h₂ A) =
      embedRingWindow (off₁ + off₂) (by omega) A := by
  ext σ τ
  unfold embedRingWindow embedSubinterval
  by_cases hL : ∀ k : Fin n, (k.val < off₁ ∨ off₁ + len₁ ≤ k.val) → σ k = τ k
  · by_cases hM : ∀ k : Fin len₁, (k.val < off₂ ∨ off₂ + len₂ ≤ k.val) →
        σ ⟨off₁ + k.val, by have := k.isLt; omega⟩ = τ ⟨off₁ + k.val, by have := k.isLt; omega⟩
    · have hR : ∀ k : Fin n, (k.val < off₁ + off₂ ∨ off₁ + off₂ + len₂ ≤ k.val) → σ k = τ k := by
        intro k hk
        by_cases hmid : off₁ ≤ k.val ∧ k.val < off₁ + len₁
        · have h2 := hM ⟨k.val - off₁, by omega⟩ (by dsimp only; omega)
          have hidx : (⟨off₁ + (k.val - off₁), by have := k.isLt; omega⟩ : Fin n) = k :=
            Fin.ext (Nat.add_sub_of_le hmid.1)
          simpa [hidx] using h2
        · exact hL k (by omega)
      rw [ite_eq_left hL, ite_eq_left hM, ite_eq_left hR]
      congr 1 <;> (funext i; apply congrArg; apply Fin.ext; dsimp only; omega)
    · have hR : ¬ ∀ k : Fin n, (k.val < off₁ + off₂ ∨ off₁ + off₂ + len₂ ≤ k.val) → σ k = τ k := by
        intro hR; apply hM; intro k hk
        exact hR ⟨off₁ + k.val, by have := k.isLt; omega⟩ (by dsimp only; omega)
      rw [ite_eq_left hL, ite_eq_right hM, ite_eq_right hR]
  · have hR : ¬ ∀ k : Fin n, (k.val < off₁ + off₂ ∨ off₁ + off₂ + len₂ ≤ k.val) → σ k = τ k := by
      intro hR; apply hL; intro k hk; exact hR k (by omega)
    rw [ite_eq_right hL, ite_eq_right hR]

/-- **Unconditional Opposite Spectral Inclusion (`gnsSpectrum_subset_ringShiftedSpectrum_unconditional`):**
Under `IsGroundState spec ω` and `HasUniqueGroundState spec`, for EVERY `lam ∈ gnsSpectrum spec ω`
and EVERY `ε > 0`, there exists `N₀` such that for ALL `n ≥ N₀` and ALL symmetry twists `g`,
`Metric.infDist lam (ringShiftedSpectrum spec n hn g) < ε` — **100% pure Mathlib, zero external inputs!** -/
theorem gnsSpectrum_subset_ringShiftedSpectrum_unconditional (spec : SpinChainSpec)
    (ω : InfiniteLineState spec.d) (hω : IsGroundState spec ω) (huniq : HasUniqueGroundState spec)
    (lam : ℝ) (hlam : lam ∈ gnsSpectrum spec ω) (ε : ℝ) (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ (n : ℕ) (hn : 1 ≤ n), N₀ ≤ n → ∀ g : OnSiteSymmetry spec,
      Metric.infDist lam (ringShiftedSpectrum spec n hn g) < ε := by
  obtain ⟨a, m₀, X, hX_pos, hres_lt⟩ := hlam (ε / 2) (half_pos hε)
  let len₀ := (spec.r - 1) + m₀ + (spec.r - 1)
  let m := max spec.r (m₀ + spec.r)
  have hrm : spec.r ≤ m := le_max_left _ _
  have hlen₀_le : len₀ ≤ m + (2 * m + 1) + m := by
    have : m₀ + spec.r ≤ m := le_max_right _ _
    have := spec.hr
    dsimp only [len₀]; omega
  let Xe := shiftEmbed (spec.r - 1) m₀ (spec.r - 1) X
  let R := localCommutator spec m₀ X - (lam : ℂ) • Xe
  let A_X : LocalObs spec.d (m + (2 * m + 1) + m) := embedSubinterval 0 (by omega) (Xeᴴ * Xe)
  let A_R : LocalObs spec.d (m + (2 * m + 1) + m) := embedSubinterval 0 (by omega) (Rᴴ * R)
  let ρ_target := stateDensityMatrix ω (-(2 * (m : ℤ))) (m + (2 * m + 1) + m)
  -- Translation invariance identifies expectations of `A_X, A_R` in `ρ_target` with `ω(Xᴴ X)` and `localResidualSq`!
  have hti := unique_groundState_translationInvariant spec ω hω huniq
  have hrest_gen : ∀ {L : ℕ} (hL : 0 + len₀ ≤ L),
      restrictSubinterval 0 hL (stateDensityMatrix ω (-(2 * (m : ℤ))) L) =
        stateDensityMatrix ω (-(2 * (m : ℤ))) len₀ := by
    intro L hL
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, L = 0 + len₀ + k := ⟨L - len₀, by omega⟩
    ext σ τ
    have hsingle : ∀ (α : LocalObs spec.d len₀),
        densityEval α (Matrix.single τ σ (1 : ℂ)) = α σ τ := fun α => by
      unfold densityEval Matrix.trace
      simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.single_apply]
      rw [Finset.sum_eq_single σ]
      · rw [Finset.sum_eq_single τ]
        · simp
        · intro x _ hx; simp [hx.symm]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro x _ hx; exact Finset.sum_eq_zero (fun _ _ => by simp [hx.symm])
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [← hsingle (restrictSubinterval 0 hL (stateDensityMatrix ω (-(2 * (m : ℤ))) (0 + len₀ + k))),
      densityEval_restrictSubinterval, densityEval_stateDensityMatrix]
    have h2 := ω.map_shiftEmbed (-(2 * (m : ℤ))) 0 len₀ k (Matrix.single τ σ 1)
    simp only [Nat.cast_zero, sub_zero] at h2
    have hsh := shiftEmbed_eq_embedSubinterval (d := spec.d) (l := 0) (m := len₀) (r := k) (Matrix.single τ σ 1)
    change ω.eval (-(2 * (m : ℤ))) (0 + len₀ + k) (embedSubinterval 0 hL (Matrix.single τ σ 1)) =
      ω.eval (-(2 * (m : ℤ))) len₀ (Matrix.single τ σ 1)
    rw [← hsh, h2]
  have hrest : restrictSubinterval 0 (by omega : 0 + len₀ ≤ m + (2 * m + 1) + m) ρ_target =
      stateDensityMatrix ω (-(2 * (m : ℤ))) len₀ := hrest_gen (by omega)
  have htarget_X : (densityEval ρ_target A_X).re = (ω.eval a m₀ (Xᴴ * X)).re := by
    have h1 := densityEval_restrictSubinterval 0 (by omega : 0 + len₀ ≤ m + (2 * m + 1) + m) ρ_target (Xeᴴ * Xe)
    rw [← h1, hrest, hti (-(2 * (m : ℤ))) (a - ↑(spec.r - 1)) len₀, densityEval_stateDensityMatrix]
    have hmul : Xeᴴ * Xe = shiftEmbed (spec.r - 1) m₀ (spec.r - 1) (Xᴴ * X) := by
      dsimp only [Xe]; rw [shiftEmbed_conjTranspose, shiftEmbed_mul]
    rw [hmul, ω.map_shiftEmbed]
  have htarget_R : (densityEval ρ_target A_R).re = (localResidualSq spec ω a m₀ lam X).re := by
    have h1 := densityEval_restrictSubinterval 0 (by omega : 0 + len₀ ≤ m + (2 * m + 1) + m) ρ_target (Rᴴ * R)
    rw [← h1, hrest, hti (-(2 * (m : ℤ))) (a - ↑(spec.r - 1)) len₀, densityEval_stateDensityMatrix]
    rfl
  -- Open neighborhood `U` of `ρ_target` where `0 < (densityEval β A_X).re` and `(densityEval β A_R).re < ε^2 * (densityEval β A_X).re`!
  let U : Set (LocalObs spec.d (m + (2 * m + 1) + m)) :=
    { β | 0 < (densityEval β A_X).re ∧ (densityEval β A_R).re < ε ^ 2 * (densityEval β A_X).re }
  have hcont : Continuous (fun β : LocalObs spec.d (m + (2 * m + 1) + m) =>
      ((densityEval β A_X).re, (densityEval β A_R).re)) := by
    have hc : ∀ M : LocalObs spec.d (m + (2 * m + 1) + m),
        Continuous (fun β : LocalObs spec.d (m + (2 * m + 1) + m) => (densityEval β M).re) := fun M => by
      unfold densityEval Matrix.trace
      refine Complex.continuous_re.comp (continuous_finsetSum _ (fun i _ => ?_))
      simp only [Matrix.diag_apply, Matrix.mul_apply]
      exact continuous_finsetSum _ (fun j _ =>
        Continuous.mul (continuous_apply j |>.comp (continuous_apply i)) continuous_const)
    exact (hc A_X).prodMk (hc A_R)
  have hopen : IsOpen U := by
    have h1 : IsOpen { p : ℝ × ℝ | 0 < p.1 ∧ p.2 < ε ^ 2 * p.1 } :=
      (isOpen_lt continuous_const continuous_fst).inter
        (isOpen_lt continuous_snd (continuous_const.mul continuous_fst))
    exact h1.preimage hcont
  have hmem_target : ρ_target ∈ U := by
    refine ⟨htarget_X ▸ hX_pos, ?_⟩
    rw [htarget_X, htarget_R]
    have hε2 : (ε / 2) ^ 2 < ε ^ 2 := by nlinarith
    nlinarith
  -- Show by contradiction (via `diagonal_compactness_eq14_with_subseq`) that for all large `n` and all `g`,
  -- the centered ring ground-state marginal lies in `U`!
  have hring_near : ∃ N₀ : ℕ, 4 * m + 2 * spec.r + 1 ≤ N₀ ∧
      ∀ (n : ℕ) (hn : 1 ≤ n), N₀ ≤ n → ∀ (_hsize_n : 4 * m + 2 * spec.r + 1 ≤ n) (g : OnSiteSymmetry spec),
        let m_n := (n - 2 * spec.r - 1) / 4
        ∃ v₀ : (Fin n → Fin spec.d) → ℂ,
          star v₀ ⬝ᵥ v₀ = 1 ∧
          ringHamiltonian spec n (Nat.lt_of_lt_of_le Nat.zero_lt_one hn) g *ᵥ v₀ =
            (ringGroundEnergy spec n hn g : ℂ) • v₀ ∧
          restrictSubinterval (2 * m_n - 2 * m)
            (by dsimp only [m_n]; omega : (2 * m_n - 2 * m) + (m + (2 * m + 1) + m) ≤ m_n + (2 * m_n + 1) + m_n)
            (vectorRingMarginal spec.r (by dsimp only [m_n]; omega : spec.r + (m_n + (2 * m_n + 1) + m_n) ≤ n) v₀) ∈ U := by
    by_contra hno
    push Not at hno
    have hex : ∀ k : ℕ, ∃ (n : ℕ) (hn : 1 ≤ n) (g : OnSiteSymmetry spec)
        (hsize_n : 4 * m + 2 * spec.r + 1 ≤ n),
        4 * (k + m) + 2 * spec.r + 1 ≤ n ∧
        ∀ v₀ : (Fin n → Fin spec.d) → ℂ,
          star v₀ ⬝ᵥ v₀ = 1 →
          ringHamiltonian spec n (Nat.lt_of_lt_of_le Nat.zero_lt_one hn) g *ᵥ v₀ =
            (ringGroundEnergy spec n hn g : ℂ) • v₀ →
          let m_n := (n - 2 * spec.r - 1) / 4
          restrictSubinterval (2 * m_n - 2 * m)
            (by dsimp only [m_n]; omega : (2 * m_n - 2 * m) + (m + (2 * m + 1) + m) ≤ m_n + (2 * m_n + 1) + m_n)
            (vectorRingMarginal spec.r (by dsimp only [m_n]; omega : spec.r + (m_n + (2 * m_n + 1) + m_n) ≤ n) v₀) ∉ U := by
      intro k
      obtain ⟨n, hn, hnge, hsize_n, g, hg⟩ := hno (4 * (k + m) + 2 * spec.r + 1) (by omega)
      dsimp only at hg
      push Not at hg
      exact ⟨n, hn, g, hsize_n, hnge, hg⟩
    choose nSeq hnSeq gSeq hsizeSeq hnge hbad using hex
    let mSeq : ℕ → ℕ := fun k => (nSeq k - 2 * spec.r - 1) / 4
    have hm_ge : ∀ k, spec.r ≤ mSeq k := fun k => by
      have := hsizeSeq k; dsimp only [mSeq]; omega
    have hm_top : Tendsto mSeq atTop atTop := by
      rw [tendsto_atTop_atTop]
      intro b; refine ⟨b, fun k hk => ?_⟩
      have := hnge k; dsimp only [mSeq]; omega
    have hwit : ∀ k, ∃ v₀ : (Fin (nSeq k) → Fin spec.d) → ℂ,
        star v₀ ⬝ᵥ v₀ = 1 ∧
        ringHamiltonian spec (nSeq k) (Nat.lt_of_lt_of_le Nat.zero_lt_one (hnSeq k)) (gSeq k) *ᵥ v₀ =
          (ringGroundEnergy spec (nSeq k) (hnSeq k) (gSeq k) : ℂ) • v₀ ∧
        IsDensityMatrix (vectorRingMarginal spec.r (by have := hsizeSeq k; show spec.r + ((nSeq k - 2 * spec.r - 1) / 4 + (2 * ((nSeq k - 2 * spec.r - 1) / 4) + 1) + (nSeq k - 2 * spec.r - 1) / 4) ≤ nSeq k; omega) v₀) ∧
        SatisfiesEq14 spec.d spec.r (mSeq k) spec.hr (hm_ge k) spec.p
          (vectorRingMarginal spec.r (by have := hsizeSeq k; show spec.r + ((nSeq k - 2 * spec.r - 1) / 4 + (2 * ((nSeq k - 2 * spec.r - 1) / 4) + 1) + (nSeq k - 2 * spec.r - 1) / 4) ≤ nSeq k; omega) v₀) 0 := fun k =>
      ring_marginal_satisfies_eq14_witness spec (mSeq k) (hm_ge k) (nSeq k) (hnSeq k)
        (by have := hsizeSeq k; show (nSeq k - 2 * spec.r - 1) / 4 + (2 * ((nSeq k - 2 * spec.r - 1) / 4) + 1) + (nSeq k - 2 * spec.r - 1) / 4 + 2 * spec.r ≤ nSeq k; omega)
        (gSeq k) 0 (ringGap_nonneg spec (nSeq k) (hnSeq k) (gSeq k))
    choose vSeq hv_unit hv_eig hv_dens hv_eq14 using hwit
    obtain ⟨ω₀, φ, _, hω₀_gs, _, hsub⟩ :=
      diagonal_compactness_eq14_with_subseq spec 0 le_rfl mSeq hm_ge hm_top
        (fun _ => spec.p) tendsto_const_nhds
        (fun k => vectorRingMarginal spec.r _ (vSeq k)) hv_dens hv_eq14
    have hω₀_eq : ω₀ = ω := by
      rcases huniq with ⟨ω₁, _, h1⟩
      exact (h1 ω₀ hω₀_gs).trans (h1 ω hω).symm
    subst hω₀_eq
    obtain ⟨k₀, hm_shift, _, hlim⟩ := hsub m hrm
    obtain ⟨k, hk⟩ := Filter.eventually_atTop.mp (hlim.eventually (hopen.mem_nhds hmem_target))
    exact hbad (φ (k + k₀)) (vSeq (φ (k + k₀))) (hv_unit _) (hv_eig _) (hk k le_rfl)
  obtain ⟨N₀, hN₀_min, hN₀⟩ := hring_near
  refine ⟨N₀, fun n hn hNn g => ?_⟩
  let m_n := (n - 2 * spec.r - 1) / 4
  have hm_le : m ≤ m_n := by dsimp only [m_n]; omega
  obtain ⟨v₀, hv₀_unit, hv₀_eig, hβ_in⟩ := hN₀ n hn hNn (le_trans hN₀_min hNn) g
  let off : ℕ := spec.r + (2 * m_n - 2 * m)
  have hoff_lo : spec.r ≤ off := by omega
  have hoff_hi : off + len₀ + spec.r ≤ n := by dsimp only [off, m_n]; omega
  have hbound₀ : off + len₀ ≤ n := by omega
  have hboundI : spec.r + (m_n + (2 * m_n + 1) + m_n) ≤ n := by dsimp only [m_n]; omega
  have hsubI : (2 * m_n - 2 * m) + (m + (2 * m + 1) + m) ≤ m_n + (2 * m_n + 1) + m_n := by omega
  let β := restrictSubinterval (2 * m_n - 2 * m) hsubI (vectorRingMarginal spec.r hboundI v₀)
  let hn0 : 0 < n := Nat.lt_of_lt_of_le Nat.zero_lt_one hn
  let XR := embedRingWindow off hbound₀ Xe
  let v := XR *ᵥ v₀
  have hnorm_v_sq : (star v ⬝ᵥ v).re = (densityEval β A_X).re := by
    have h1 : star v ⬝ᵥ v = star v₀ ⬝ᵥ ((XRᴴ * XR) *ᵥ v₀) := by
      dsimp only [v]
      simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Pi.star_apply, star_sum, star_mul]
      calc ∑ k, (∑ i, star (v₀ i) * star (XR k i)) * ∑ j, XR k j * v₀ j
          = ∑ k, ∑ i, ∑ j, star (v₀ i) * (star (XR k i) * XR k j) * v₀ j := by
            refine Finset.sum_congr rfl (fun k _ => ?_)
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl (fun i _ => ?_)
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun j _ => by ring)
        _ = ∑ i, ∑ k, ∑ j, star (v₀ i) * (star (XR k i) * XR k j) * v₀ j := Finset.sum_comm
        _ = ∑ i, ∑ j, ∑ k, star (v₀ i) * (star (XR k i) * XR k j) * v₀ j :=
            Finset.sum_congr rfl (fun i _ => Finset.sum_comm)
        _ = ∑ i, star (v₀ i) * ∑ j, (∑ k, star (XR k i) * XR k j) * v₀ j := by
            refine Finset.sum_congr rfl (fun i _ => ?_)
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun j _ => ?_)
            rw [Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl (fun k _ => by ring)
    have h2 : XRᴴ * XR = embedRingWindow off hbound₀ (Xeᴴ * Xe) := by
      dsimp only [XR]; rw [embedRingWindow_conjTranspose, embedRingWindow_mul]
    have h3 : densityEval β A_X = star v₀ ⬝ᵥ (embedRingWindow off hbound₀ (Xeᴴ * Xe) *ᵥ v₀) := by
      dsimp only [β, A_X]
      rw [densityEval_restrictSubinterval, densityEval_vectorRingMarginal,
        embedRingWindow_embedSubinterval_rec, embedRingWindow_embedSubinterval_rec]
      congr 2
    rw [h1, h2, h3]
  have hres_eq : (ringHamiltonian spec n hn0 g - ((ringGroundEnergy spec n hn g + lam : ℝ) : ℂ) •
      (1 : LocalObs spec.d n)) *ᵥ v = embedRingWindow off hbound₀ R *ᵥ v₀ := by
    have hcomm := embedRingWindow_localCommutator spec m₀ off n hn0 hoff_lo hoff_hi g X
    have hsub : (ringHamiltonian spec n hn0 g - ((ringGroundEnergy spec n hn g + lam : ℝ) : ℂ) • 1) *ᵥ (XR *ᵥ v₀) =
        ((ringHamiltonian spec n hn0 g * XR - XR * ringHamiltonian spec n hn0 g) - (lam : ℂ) • XR) *ᵥ v₀ := by
      rw [Matrix.sub_mulVec, Matrix.sub_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec,
        Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.mulVec_mulVec,
        ← Matrix.mulVec_mulVec (M := XR) (N := ringHamiltonian spec n hn0 g) (v := v₀), hv₀_eig,
        Matrix.mulVec_smul, Complex.ofReal_add, add_smul]
      abel
    rw [hsub, hcomm]
    have hR : embedRingWindow off hbound₀ R =
        embedRingWindow off hbound₀ (localCommutator spec m₀ X) - (lam : ℂ) • XR := by
      dsimp only [R, XR]
      rw [embedRingWindow_sub]
      congr 1
      ext σ τ
      simp only [embedRingWindow, Matrix.smul_apply, smul_eq_mul]
      split_ifs <;> simp
    rw [hR]
  have hnorm_res_sq :
      (star ((ringHamiltonian spec n hn0 g - ((ringGroundEnergy spec n hn g + lam : ℝ) : ℂ) •
        (1 : LocalObs spec.d n)) *ᵥ v) ⬝ᵥ
      ((ringHamiltonian spec n hn0 g - ((ringGroundEnergy spec n hn g + lam : ℝ) : ℂ) •
        (1 : LocalObs spec.d n)) *ᵥ v)).re = (densityEval β A_R).re := by
    rw [hres_eq]
    set RR := embedRingWindow off hbound₀ R
    have h1 : star (RR *ᵥ v₀) ⬝ᵥ (RR *ᵥ v₀) = star v₀ ⬝ᵥ ((RRᴴ * RR) *ᵥ v₀) := by
      simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Pi.star_apply, star_sum, star_mul]
      calc ∑ k, (∑ i, star (v₀ i) * star (RR k i)) * ∑ j, RR k j * v₀ j
          = ∑ k, ∑ i, ∑ j, star (v₀ i) * (star (RR k i) * RR k j) * v₀ j := by
            refine Finset.sum_congr rfl (fun k _ => ?_)
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl (fun i _ => ?_)
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun j _ => by ring)
        _ = ∑ i, ∑ k, ∑ j, star (v₀ i) * (star (RR k i) * RR k j) * v₀ j := Finset.sum_comm
        _ = ∑ i, ∑ j, ∑ k, star (v₀ i) * (star (RR k i) * RR k j) * v₀ j :=
            Finset.sum_congr rfl (fun i _ => Finset.sum_comm)
        _ = ∑ i, star (v₀ i) * ∑ j, (∑ k, star (RR k i) * RR k j) * v₀ j := by
            refine Finset.sum_congr rfl (fun i _ => ?_)
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun j _ => ?_)
            rw [Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl (fun k _ => by ring)
    have h2 : RRᴴ * RR = embedRingWindow off hbound₀ (Rᴴ * R) := by
      dsimp only [RR]; rw [embedRingWindow_conjTranspose, embedRingWindow_mul]
    have h3 : densityEval β A_R = star v₀ ⬝ᵥ (embedRingWindow off hbound₀ (Rᴴ * R) *ᵥ v₀) := by
      dsimp only [β, A_R]
      rw [densityEval_restrictSubinterval, densityEval_vectorRingMarginal,
        embedRingWindow_embedSubinterval_rec, embedRingWindow_embedSubinterval_rec]
      congr 2
    rw [h1, h2, h3]
  have hdist := infDist_ringShiftedSpectrum_mul_norm_le spec n hn g lam v
  have hv_pos : 0 < Real.sqrt (star v ⬝ᵥ v).re := by
    rw [hnorm_v_sq]; exact Real.sqrt_pos.mpr hβ_in.1
  have hres_lt' : Real.sqrt (star ((ringHamiltonian spec n hn0 g -
      ((ringGroundEnergy spec n hn g + lam : ℝ) : ℂ) • (1 : LocalObs spec.d n)) *ᵥ v) ⬝ᵥ
      ((ringHamiltonian spec n hn0 g -
      ((ringGroundEnergy spec n hn g + lam : ℝ) : ℂ) • (1 : LocalObs spec.d n)) *ᵥ v)).re <
      ε * Real.sqrt (star v ⬝ᵥ v).re := by
    rw [hnorm_res_sq, hnorm_v_sq]
    have hR_nn : 0 ≤ (densityEval β A_R).re := by
      have hβ_dens : IsDensityMatrix β :=
        restrictSubinterval_isDensityMatrix _ _ (vectorRingMarginal_isDensityMatrix _ _ hv₀_unit)
      have hA_eq : A_R = (embedSubinterval 0 (by omega) R)ᴴ * embedSubinterval 0 (by omega) R := by
        dsimp only [A_R]; rw [embedSubinterval_conjTranspose, embedSubinterval_mul]
      rw [hA_eq]; exact (densityEval_pos hβ_dens.1 _).2
    have h1 := Real.sqrt_lt_sqrt hR_nn hβ_in.2
    rwa [Real.sqrt_mul (sq_nonneg ε), Real.sqrt_sq (le_of_lt hε)] at h1
  exact (mul_lt_mul_iff_left₀ hv_pos).mp (lt_of_le_of_lt hdist hres_lt')

/-- **Full Section 3 Reconnection Assembly (`reconnection_estimates_of_per_eps_transfers`):**
From ONLY the 4 genuine forward/reverse sewn-junction transfers (`-ε ≤ b`, `b ≤ ε`,
`b + γ ≤ γ_{n,g} + ε`, and forward spectral inclusion `infDist λ (gnsSpectrum) < ε`),
together with our **100% unconditional pure-Mathlib** theorems (`ringGap_upper_unconditional`,
`gnsSpectrum_properties_unconditional`, and `gnsSpectrum_subset_ringShiftedSpectrum_unconditional`),
proves ALL EIGHT clauses of `ReconnectionBridgeInput.reconnection_estimates` verbatim! -/
theorem reconnection_estimates_of_per_eps_transfers (spec : SpinChainSpec)
    (ω : InfiniteLineState spec.d) (hω : IsGroundState spec ω) (huniq : HasUniqueGroundState spec)
    (hgap_pos : 0 < bulkGap spec ω)
    (b_shift : (n : ℕ) → (hn : 1 ≤ n) → OnSiteSymmetry spec → ℝ)
    (hb_lo : ∀ ε > 0, ∃ N₀, ∀ n (hn : 1 ≤ n), N₀ ≤ n → ∀ g : OnSiteSymmetry spec, -ε ≤ b_shift n hn g)
    (hb_hi : ∀ ε > 0, ∃ N₀, ∀ n (hn : 1 ≤ n), N₀ ≤ n → ∀ g : OnSiteSymmetry spec, b_shift n hn g ≤ ε)
    (hgap_lo : ∀ ε > 0, ∃ N₀, ∀ n (hn : 1 ≤ n), N₀ ≤ n → ∀ g : OnSiteSymmetry spec,
      b_shift n hn g + bulkGap spec ω ≤ ringGap spec n hn g + ε)
    (hfwd_spec : ∀ R > 0, ∀ ε > 0, ∃ N₀, ∀ n (hn : 1 ≤ n), N₀ ≤ n → ∀ g : OnSiteSymmetry spec,
      ∀ lam ∈ ringShiftedSpectrum spec n hn g, lam ≤ R →
        Metric.infDist lam (gnsSpectrum spec ω) < ε) :
    ∃ (c_shift : ℝ) (b : (n : ℕ) → (hn : 1 ≤ n) → OnSiteSymmetry spec → ℝ),
      c_shift = -c_shift ∧
      (∀ ε > 0, ∃ N₀, ∀ n (hn : 1 ≤ n), N₀ ≤ n → ∀ g : OnSiteSymmetry spec, c_shift - ε ≤ b n hn g) ∧
      (∀ ε > 0, ∃ N₀, ∀ n (hn : 1 ≤ n), N₀ ≤ n → ∀ g : OnSiteSymmetry spec, b n hn g ≤ c_shift + ε) ∧
      (∀ ε > 0, ∃ N₀, ∀ n (hn : 1 ≤ n), N₀ ≤ n → ∀ g : OnSiteSymmetry spec,
        b n hn g + bulkGap spec ω ≤ ringGap spec n hn g + ε) ∧
      (∀ ε > 0, ∃ N₀, ∀ n (hn : 1 ≤ n), N₀ ≤ n → ∀ g : OnSiteSymmetry spec,
        ringGap spec n hn g ≤ bulkGap spec ω + ε) ∧
      (∀ R > 0, ∀ ε > 0, ∃ N₀, ∀ n (hn : 1 ≤ n), N₀ ≤ n → ∀ g : OnSiteSymmetry spec,
        ∀ lam ∈ ringShiftedSpectrum spec n hn g, lam ≤ R →
          Metric.infDist lam (gnsSpectrum spec ω) < ε) ∧
      (∀ lam ∈ gnsSpectrum spec ω, ∀ ε > 0, ∃ N₀, ∀ n (hn : 1 ≤ n), N₀ ≤ n →
        ∀ g : OnSiteSymmetry spec,
          Metric.infDist lam (ringShiftedSpectrum spec n hn g) < ε) ∧
      (0 ∈ gnsSpectrum spec ω ∧ IsClosed (gnsSpectrum spec ω) ∧
        ∀ lam ∈ gnsSpectrum spec ω, 0 ≤ lam) := by
  have hgap_up : ∀ ε > 0, ∃ N₀, ∀ n (hn : 1 ≤ n), N₀ ≤ n → ∀ g : OnSiteSymmetry spec,
      ringGap spec n hn g ≤ bulkGap spec ω + ε := by
    intro ε hε
    obtain ⟨N₀, hN₀⟩ := ringGap_upper_unconditional spec ω hω huniq (bulkGap spec ω + ε)
      (by linarith) (by linarith)
    exact ⟨N₀, fun n hn hNn g => le_of_lt (hN₀ n hn hNn g)⟩
  refine ⟨0, b_shift, by ring, fun ε hε => by simpa using hb_lo ε hε,
    fun ε hε => by simpa using hb_hi ε hε, hgap_lo, hgap_up, hfwd_spec,
    fun lam hlam ε hε => gnsSpectrum_subset_ringShiftedSpectrum_unconditional spec ω hω huniq lam hlam ε hε,
    gnsSpectrum_properties_unconditional spec ω hω⟩

/-- **Full Section 3 Reconnection Assembly Directly from Sewn-Junction Operator Bounds (TeX 587–644):**
Derives ALL EIGHT clauses of `ReconnectionBridgeInput.reconnection_estimates` directly from a
SINGLE sewn-junction family `(b, H_rev, A_op, H_fwd, B_op, Ψ_B)` per `(n, g)` (`n ≥ N₀`) using:
- `reverse_shift_lower_bound` (`-e/a ≤ b`),
- `forward_shift_upper_bound` (`b ≤ e/a`),
- `two_vector_orth_lower_gap_transfer` (`(b + γ) a ≤ c γ_{n,g} + 2e`) + `ringGap_upper_unconditional`,
- `Metric.infDist` triangle inequality (`infDist λ S ≤ infDist (λ - b) S + |b|`),
- `gnsSpectrum_subset_ringShiftedSpectrum_unconditional`,
- `gnsSpectrum_properties_unconditional`! -/
theorem reconnection_estimates_of_sewn_junction (spec : SpinChainSpec)
    (ω : InfiniteLineState spec.d) (hω : IsGroundState spec ω) (huniq : HasUniqueGroundState spec)
    (hgap_pos : 0 < bulkGap spec ω)
    (b_shift : (n : ℕ) → (hn : 1 ≤ n) → OnSiteSymmetry spec → ℝ)
    -- Per-tolerance `(a, c, e)` sewn-junction vectors & operator bounds for all `n ≥ N₀` and all `g`:
    (hsewn_gap : ∀ (a c e : ℝ), 0 < a → a < 1 → 1 < c → 0 < e →
      ∃ N₀ : ℕ, ∀ (n : ℕ) (hn : 1 ≤ n), N₀ ≤ n → ∀ g : OnSiteSymmetry spec,
        -- Reverse junction (`A ≥ 0`, `a ≤ ‖v_rev‖`, `‖A v_rev - b v_rev‖ ≤ e`)
        (∃ (H_rev : Type) (_ : NormedAddCommGroup H_rev) (_ : InnerProductSpace ℂ H_rev)
            (v_rev Av_rev : H_rev),
          a ≤ ‖v_rev‖ ∧ 0 ≤ (@inner ℂ H_rev _ v_rev Av_rev).re ∧
          ‖Av_rev - (b_shift n hn g : ℂ) • v_rev‖ ≤ e) ∧
        -- Forward junction (`B ≥ b`, `B|_{Ψ⊥} ≥ b + γ`, two-column Gram + residuals)
        (∃ (H_fwd : Type) (_ : NormedAddCommGroup H_fwd) (_ : InnerProductSpace ℂ H_fwd)
            (Ψ v₀ v₁ Bv₀ Bv₁ : H_fwd),
          (a ≤ ‖v₀‖ ∧ b_shift n hn g * ‖v₀‖ ^ 2 ≤ (@inner ℂ H_fwd _ v₀ Bv₀).re ∧ ‖Bv₀‖ ≤ e) ∧
          (∀ α : Fin 2 → ℂ, a * Real.sqrt (‖α 0‖ ^ 2 + ‖α 1‖ ^ 2) ≤ ‖α 0 • v₀ + α 1 • v₁‖) ∧
          ‖v₁‖ ≤ c ∧
          ‖Bv₁ - (ringGap spec n hn g : ℂ) • v₁‖ ≤ e ∧
          (∀ α : Fin 2 → ℂ, @inner ℂ H_fwd _ Ψ (α 0 • v₀ + α 1 • v₁) = 0 →
            (b_shift n hn g + bulkGap spec ω) * ‖α 0 • v₀ + α 1 • v₁‖ ≤ ‖α 0 • Bv₀ + α 1 • Bv₁‖)))
    -- Forward spectral transfer on `[0, R]` via self-adjoint `B = K + b • 1`:
    (hsewn_spec : ∀ (R a e : ℝ), 0 < R → 0 < a → 0 < e →
      ∃ N₀ : ℕ, ∀ (n : ℕ) (hn : 1 ≤ n), N₀ ≤ n → ∀ g : OnSiteSymmetry spec,
        ∀ lam ∈ ringShiftedSpectrum spec n hn g, lam ≤ R →
          ∃ (H_fwd : Type) (_ : NormedAddCommGroup H_fwd) (_ : InnerProductSpace ℂ H_fwd)
              (v Bv : H_fwd),
            a ≤ ‖v‖ ∧
            ‖Bv - (lam : ℂ) • v‖ ≤ e ∧
            Metric.infDist (lam - b_shift n hn g) (gnsSpectrum spec ω) * ‖v‖ ≤
              ‖Bv - (lam : ℂ) • v‖) :
    ∃ (c_shift : ℝ) (b : (n : ℕ) → (hn : 1 ≤ n) → OnSiteSymmetry spec → ℝ),
      c_shift = -c_shift ∧
      (∀ ε > 0, ∃ N₀, ∀ n (hn : 1 ≤ n), N₀ ≤ n → ∀ g : OnSiteSymmetry spec, c_shift - ε ≤ b n hn g) ∧
      (∀ ε > 0, ∃ N₀, ∀ n (hn : 1 ≤ n), N₀ ≤ n → ∀ g : OnSiteSymmetry spec, b n hn g ≤ c_shift + ε) ∧
      (∀ ε > 0, ∃ N₀, ∀ n (hn : 1 ≤ n), N₀ ≤ n → ∀ g : OnSiteSymmetry spec,
        b n hn g + bulkGap spec ω ≤ ringGap spec n hn g + ε) ∧
      (∀ ε > 0, ∃ N₀, ∀ n (hn : 1 ≤ n), N₀ ≤ n → ∀ g : OnSiteSymmetry spec,
        ringGap spec n hn g ≤ bulkGap spec ω + ε) ∧
      (∀ R > 0, ∀ ε > 0, ∃ N₀, ∀ n (hn : 1 ≤ n), N₀ ≤ n → ∀ g : OnSiteSymmetry spec,
        ∀ lam ∈ ringShiftedSpectrum spec n hn g, lam ≤ R →
          Metric.infDist lam (gnsSpectrum spec ω) < ε) ∧
      (∀ lam ∈ gnsSpectrum spec ω, ∀ ε > 0, ∃ N₀, ∀ n (hn : 1 ≤ n), N₀ ≤ n →
        ∀ g : OnSiteSymmetry spec,
          Metric.infDist lam (ringShiftedSpectrum spec n hn g) < ε) ∧
      (0 ∈ gnsSpectrum spec ω ∧ IsClosed (gnsSpectrum spec ω) ∧
        ∀ lam ∈ gnsSpectrum spec ω, 0 ≤ lam) := by
  have hb_lo : ∀ ε > 0, ∃ N₀, ∀ n (hn : 1 ≤ n), N₀ ≤ n → ∀ g : OnSiteSymmetry spec, -ε ≤ b_shift n hn g := by
    intro ε hε
    obtain ⟨N₀, hN₀⟩ := hsewn_gap (1 / 2) 2 (ε / 2) (by norm_num) (by norm_num) (by norm_num) (half_pos hε)
    refine ⟨N₀, fun n hn hNn g => ?_⟩
    obtain ⟨⟨H_rev, hNG, hIP, v_rev, Av_rev, hv, hAnn, hres⟩, _⟩ := hN₀ n hn hNn g
    let _ := hNG; let _ := hIP
    have h := reverse_shift_lower_bound (by norm_num : (0 : ℝ) < 1 / 2) hv hAnn hres
    have heq : -(ε / 2) / (1 / 2 : ℝ) = -ε := by ring
    linarith
  have hb_hi : ∀ ε > 0, ∃ N₀, ∀ n (hn : 1 ≤ n), N₀ ≤ n → ∀ g : OnSiteSymmetry spec, b_shift n hn g ≤ ε := by
    intro ε hε
    obtain ⟨N₀, hN₀⟩ := hsewn_gap (1 / 2) 2 (ε / 2) (by norm_num) (by norm_num) (by norm_num) (half_pos hε)
    refine ⟨N₀, fun n hn hNn g => ?_⟩
    obtain ⟨_, ⟨H_fwd, hNG, hIP, Ψ, v₀, v₁, Bv₀, Bv₁, ⟨hv0, hBge, hres0⟩, _⟩⟩ := hN₀ n hn hNn g
    let _ := hNG; let _ := hIP
    have h := forward_shift_upper_bound (by norm_num : (0 : ℝ) < 1 / 2) hv0 hBge hres0
    have heq : (ε / 2) / (1 / 2 : ℝ) = ε := by ring
    linarith
  have hgap_lo : ∀ ε > 0, ∃ N₀, ∀ n (hn : 1 ≤ n), N₀ ≤ n → ∀ g : OnSiteSymmetry spec,
      b_shift n hn g + bulkGap spec ω ≤ ringGap spec n hn g + ε := by
    intro ε hε
    let M : ℝ := bulkGap spec ω + 2
    have hM_pos : 0 < M := by dsimp only [M]; linarith
    let δ : ℝ := min (1 / 2) (ε / (6 * M))
    have hδ_pos : 0 < δ := lt_min (by norm_num) (div_pos hε (by positivity))
    have hδ_le_half : δ ≤ 1 / 2 := min_le_left _ _
    have hδ_le_eps : δ ≤ ε / (6 * M) := min_le_right _ _
    let a : ℝ := 1 - δ
    let c : ℝ := 1 + δ
    let e : ℝ := ε / 6
    have ha_pos : 0 < a := by dsimp only [a]; linarith
    have ha_lt1 : a < 1 := by dsimp only [a]; linarith
    have hc_gt1 : 1 < c := by dsimp only [c]; linarith
    have he_pos : 0 < e := by dsimp only [e]; linarith
    obtain ⟨N₁, hN₁⟩ := hsewn_gap a c e ha_pos ha_lt1 hc_gt1 he_pos
    obtain ⟨N₂, hN₂⟩ := hb_lo (bulkGap spec ω / 2) (half_pos hgap_pos)
    obtain ⟨N₃, hN₃⟩ := hb_hi 1 zero_lt_one
    obtain ⟨N₄, hN₄⟩ := ringGap_upper_unconditional spec ω hω huniq (bulkGap spec ω + 1)
      (by linarith) (by linarith)
    refine ⟨max (max N₁ N₂) (max N₃ N₄), fun n hn hNn g => ?_⟩
    have hn1 : N₁ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hNn
    have hn2 : N₂ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hNn
    have hn3 : N₃ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hNn
    have hn4 : N₄ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hNn
    obtain ⟨_, ⟨H_fwd, hNG, hIP, Ψ, v₀, v₁, Bv₀, Bv₁, ⟨_, _, hres0⟩, hGram, hv1, hres1, hgap_orth⟩⟩ :=
      hN₁ n hn hn1 g
    let _ := hNG; let _ := hIP
    have hb_ge := hN₂ n hn hn2 g
    have hb_le := hN₃ n hn hn3 g
    have hγ_lt := hN₄ n hn hn4 g
    have hbg_nn : 0 ≤ b_shift n hn g + bulkGap spec ω := by linarith
    have hbg_le_M : b_shift n hn g + bulkGap spec ω ≤ M := by dsimp only [M]; linarith
    have hγ_nn : 0 ≤ ringGap spec n hn g := ringGap_nonneg spec n hn g
    have hγ_le_M : ringGap spec n hn g ≤ M := by dsimp only [M]; linarith
    have htr := two_vector_orth_lower_gap_transfer Ψ v₀ v₁ Bv₀ Bv₁ hγ_nn (le_of_lt he_pos)
      hGram hv1 hres0 hres1 hgap_orth hbg_nn
    have hδM : δ * M ≤ ε / 6 := by
      have h1 := mul_le_mul_of_nonneg_right hδ_le_eps (le_of_lt hM_pos)
      have heq : ε / (6 * M) * M = ε / 6 := by field_simp [ne_of_gt hM_pos]
      linarith
    have h1 : δ * (b_shift n hn g + bulkGap spec ω) ≤ δ * M :=
      mul_le_mul_of_nonneg_left hbg_le_M (le_of_lt hδ_pos)
    have h2 : δ * ringGap spec n hn g ≤ δ * M :=
      mul_le_mul_of_nonneg_left hγ_le_M (le_of_lt hδ_pos)
    dsimp only [a, c, e] at htr
    nlinarith
  have hfwd_spec : ∀ R > 0, ∀ ε > 0, ∃ N₀, ∀ n (hn : 1 ≤ n), N₀ ≤ n → ∀ g : OnSiteSymmetry spec,
      ∀ lam ∈ ringShiftedSpectrum spec n hn g, lam ≤ R →
        Metric.infDist lam (gnsSpectrum spec ω) < ε := by
    intro R hR ε hε
    obtain ⟨N₁, hN₁⟩ := hsewn_spec R (1 / 2) (ε / 6) hR (by norm_num) (by linarith)
    obtain ⟨N₂, hN₂⟩ := hb_lo (ε / 3) (by linarith)
    obtain ⟨N₃, hN₃⟩ := hb_hi (ε / 3) (by linarith)
    refine ⟨max N₁ (max N₂ N₃), fun n hn hNn g lam hlam hlamR => ?_⟩
    have hn1 : N₁ ≤ n := le_trans (le_max_left _ _) hNn
    have hn2 : N₂ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hNn
    have hn3 : N₃ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hNn
    obtain ⟨H_fwd, hNG, hIP, v, Bv, hv, hres, hdist⟩ := hN₁ n hn hn1 g lam hlam hlamR
    let _ := hNG; let _ := hIP
    have hv_pos : 0 < ‖v‖ := lt_of_lt_of_le (by norm_num) hv
    have hinf_le : Metric.infDist (lam - b_shift n hn g) (gnsSpectrum spec ω) ≤ ε / 3 := by
      have h1 : Metric.infDist (lam - b_shift n hn g) (gnsSpectrum spec ω) * (1 / 2 : ℝ) ≤ ε / 6 :=
        le_trans (mul_le_mul_of_nonneg_left hv Metric.infDist_nonneg) (le_trans hdist hres)
      linarith
    have hb_abs : |b_shift n hn g| ≤ ε / 3 :=
      abs_le.mpr ⟨hN₂ n hn hn2 g, hN₃ n hn hn3 g⟩
    have htri : Metric.infDist lam (gnsSpectrum spec ω) ≤
        Metric.infDist (lam - b_shift n hn g) (gnsSpectrum spec ω) + dist lam (lam - b_shift n hn g) :=
      Metric.infDist_le_infDist_add_dist
    have hdist_b : dist lam (lam - b_shift n hn g) = |b_shift n hn g| := by
      rw [Real.dist_eq]; ring_nf
    linarith
  exact reconnection_estimates_of_per_eps_transfers spec ω hω huniq hgap_pos b_shift
    hb_lo hb_hi hgap_lo hfwd_spec

end UniqueGroundState1DSpectralGap
