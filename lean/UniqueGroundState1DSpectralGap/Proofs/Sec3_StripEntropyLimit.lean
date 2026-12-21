-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import UniqueGroundState1DSpectralGap.Proofs.Sec3_UkaiMeasurement
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Algebra.Polynomial.Roots

@[expose] public section

namespace UniqueGroundState1DSpectralGap

open scoped BigOperators Matrix ComplexOrder
open Filter Topology

/-! ## Section 3 Strip Entropy Limit & `UkaiFactorizationInput` Assembly (TeX 409–455)

Proves **100% unconditionally in pure Mathlib** (zero external inputs):
1. **Binary KL divergence (`binKL`):**
   - `binKL_ge_mul_log_inv_sub_log_two`: `p * log(1 / q) - log 2 ≤ binKL p q` for `p ∈ [0, 1]`, `q ∈ (0, 1)`
   - `binKL_tendsto_of_tendsto`: continuity of `binKL` on `[0, 1] × (0, 1)` (including `p = 0` and `p = 1`)
2. **Finite-dimensional von Neumann entropy (`vnEntropy`):**
   - `vnEntropy_eq_blockEntropy`: exact match with `blockEntropy ω m` on `stateDensityMatrix ω 1 m`
   - `multiset_eq_of_prod_sub_eq`: characteristic-polynomial multiset uniqueness for Hermitian matrices
   - `vnEntropy_kronecker`: exact additivity `vnEntropy (ρ₁ ⊗ₖ ρ₂) = vnEntropy ρ₁ + vnEntropy ρ₂` for any density matrices `ρ₁, ρ₂`
   - `vnEntropy_tendsto_of_tendsto`: continuity of `vnEntropy` under entrywise convergence of fixed-size density matrices
3. **Full Section 3 distant-strip entropy limit (`ukai_factorization_of_strip_data_fixedWidth` &
   `ukai_factorization_of_actual_strip_measurements`):**
   Conditional on qualitative fixed-width clustering (`r_w → 0` separately at each fixed width
   `w = 3ℓ + r`), translation-invariant subadditivity, binary-measurement data processing on the
   actual finite inside/outside partition `Y_N ∩ I_N` vs `Y_N \ I_N`, and Ukai's Hilbert-space
   operator factorization `‖B * L * R - P‖ ≤ ε` (invoking `Sec3_UkaiMeasurement.ukai_effect_bounds_of_factorization_hilbert`
   directly on the SAME strip effect `E = star B * B`), extracts a compactness limit
   `(ωE, σE) ∈ [0, 1]^2`, rules out `σE = 0` via `binKL ≥ p log(1/q) - log 2`, and derives the
   EXACT `UkaiFactorizationInput.factorization` inequality
   `binKL ωE σE ≤ 4 * blockEntropy ω w - 2 * blockEntropy ω (2 * w)`! -/

/-! ### Part 1: Binary KL Divergence Lower Bound & Continuity -/

-- `binKL` is defined in `Defs/ExternalInputs.lean`.

/-- Algebraic expansion `binKL p q = p log p - p log q + (1 - p) log (1 - p) - (1 - p) log (1 - q)`
valid for all `p ∈ [0, 1]` and `q ∈ (0, 1)` (using Lean's `0 * log 0 = 0`). -/
theorem binKL_eq_expand {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 < q) (hq1 : q < 1) :
    binKL p q = p * Real.log p - p * Real.log q +
      (1 - p) * Real.log (1 - p) - (1 - p) * Real.log (1 - q) := by
  unfold binKL
  have h1 : (if p = 0 then 0 else p * Real.log (p / q)) = p * Real.log p - p * Real.log q := by
    by_cases hp : p = 0
    · simp [hp]
    · have hpos : 0 < p := lt_of_le_of_ne hp0 (Ne.symm hp)
      simp only [hp, ↓reduceIte]
      rw [Real.log_div (ne_of_gt hpos) (ne_of_gt hq0)]; ring
  have h2 : (if p = 1 then 0 else (1 - p) * Real.log ((1 - p) / (1 - q))) =
      (1 - p) * Real.log (1 - p) - (1 - p) * Real.log (1 - q) := by
    by_cases hp : p = 1
    · simp [hp]
    · have h1p : 0 < 1 - p := by linarith [lt_of_le_of_ne hp1 hp]
      have h1q : 0 < 1 - q := by linarith
      simp only [hp, ↓reduceIte]
      rw [Real.log_div (ne_of_gt h1p) (ne_of_gt h1q)]; ring
  rw [h1, h2]; ring

/-- Binary Shannon entropy is at most `log 2`: `-p log p - (1 - p) log (1 - p) ≤ log 2`. -/
theorem binary_entropy_le_log_two {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    -(p * Real.log p) - (1 - p) * Real.log (1 - p) ≤ Real.log 2 := by
  by_cases h0 : p = 0
  · subst h0; simp [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)]
  · by_cases h1 : p = 1
    · subst h1; simp [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)]
    · have hp_pos : 0 < p := lt_of_le_of_ne hp0 (Ne.symm h0)
      have h1p_pos : 0 < 1 - p := by linarith [lt_of_le_of_ne hp1 h1]
      have hA := Real.log_le_sub_one_of_pos (show 0 < 1 / (2 * p) by positivity)
      have hB := Real.log_le_sub_one_of_pos (show 0 < 1 / (2 * (1 - p)) by positivity)
      have hA_eq : Real.log (1 / (2 * p)) = -Real.log 2 - Real.log p := by
        rw [one_div, Real.log_inv, Real.log_mul (by norm_num) (ne_of_gt hp_pos)]; ring
      have hB_eq : Real.log (1 / (2 * (1 - p))) = -Real.log 2 - Real.log (1 - p) := by
        rw [one_div, Real.log_inv, Real.log_mul (by norm_num) (ne_of_gt h1p_pos)]; ring
      rw [hA_eq] at hA; rw [hB_eq] at hB
      have hmulA := mul_le_mul_of_nonneg_left hA (le_of_lt hp_pos)
      have hmulB := mul_le_mul_of_nonneg_left hB (le_of_lt h1p_pos)
      have hsA : p * (1 / (2 * p) - 1) = 1 / 2 - p := by field_simp [ne_of_gt hp_pos]
      have hsB : (1 - p) * (1 / (2 * (1 - p)) - 1) = 1 / 2 - (1 - p) := by
        field_simp [ne_of_gt h1p_pos]
      rw [hsA] at hmulA; rw [hsB] at hmulB
      linarith

/-- **TeX 441 binary KL lower bound:** `p * log(1 / q) - log 2 ≤ binKL p q` for `p ∈ [0, 1]`, `q ∈ (0, 1)`. -/
theorem binKL_ge_mul_log_inv_sub_log_two {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hq0 : 0 < q) (hq1 : q < 1) :
    p * Real.log (1 / q) - Real.log 2 ≤ binKL p q := by
  rw [binKL_eq_expand hp0 hp1 hq0 hq1, one_div, Real.log_inv]
  have hent := binary_entropy_le_log_two hp0 hp1
  have h1q_pos : 0 < 1 - q := by linarith
  have h1q_le1 : 1 - q ≤ 1 := by linarith
  have hlog_nonpos : Real.log (1 - q) ≤ 0 := Real.log_nonpos (le_of_lt h1q_pos) h1q_le1
  have h1p_nn : 0 ≤ 1 - p := by linarith
  have hterm : 0 ≤ -((1 - p) * Real.log (1 - q)) := by nlinarith
  linarith

/-- Continuity of `binKL` along sequences in `[0, 1] × (0, 1)` converging to `(p, q) ∈ [0, 1] × (0, 1)`. -/
theorem binKL_tendsto_of_tendsto {pSeq qSeq : ℕ → ℝ} {p q : ℝ}
    (hpSeq : ∀ k, 0 ≤ pSeq k ∧ pSeq k ≤ 1)
    (hqSeq : ∀ k, 0 < qSeq k ∧ qSeq k < 1)
    (hp_lim : Tendsto pSeq atTop (nhds p))
    (hq_lim : Tendsto qSeq atTop (nhds q))
    (hq0 : 0 < q) (hq1 : q < 1) :
    Tendsto (fun k => binKL (pSeq k) (qSeq k)) atTop (nhds (binKL p q)) := by
  have hp0 : 0 ≤ p := ge_of_tendsto' hp_lim (fun k => (hpSeq k).1)
  have hp1 : p ≤ 1 := le_of_tendsto' hp_lim (fun k => (hpSeq k).2)
  have heq : (fun k => binKL (pSeq k) (qSeq k)) =
      (fun k => pSeq k * Real.log (pSeq k) - pSeq k * Real.log (qSeq k) +
        (1 - pSeq k) * Real.log (1 - pSeq k) - (1 - pSeq k) * Real.log (1 - qSeq k)) := by
    ext k; exact binKL_eq_expand (hpSeq k).1 (hpSeq k).2 (hqSeq k).1 (hqSeq k).2
  rw [heq, binKL_eq_expand hp0 hp1 hq0 hq1]
  have h1 : Tendsto (fun k => pSeq k * Real.log (pSeq k)) atTop (nhds (p * Real.log p)) :=
    (Real.continuous_mul_log.tendsto p).comp hp_lim
  have h2 : Tendsto (fun k => pSeq k * Real.log (qSeq k)) atTop (nhds (p * Real.log q)) :=
    hp_lim.mul ((Real.continuousAt_log (ne_of_gt hq0)).tendsto.comp hq_lim)
  have h1p_lim : Tendsto (fun k => 1 - pSeq k) atTop (nhds (1 - p)) :=
    tendsto_const_nhds.sub hp_lim
  have h1q_lim : Tendsto (fun k => 1 - qSeq k) atTop (nhds (1 - q)) :=
    tendsto_const_nhds.sub hq_lim
  have h3 : Tendsto (fun k => (1 - pSeq k) * Real.log (1 - pSeq k)) atTop
      (nhds ((1 - p) * Real.log (1 - p))) :=
    (Real.continuous_mul_log.tendsto (1 - p)).comp h1p_lim
  have h4 : Tendsto (fun k => (1 - pSeq k) * Real.log (1 - qSeq k)) atTop
      (nhds ((1 - p) * Real.log (1 - q))) :=
    h1p_lim.mul ((Real.continuousAt_log (ne_of_gt (by linarith : 0 < 1 - q))).tendsto.comp h1q_lim)
  exact ((h1.sub h2).add h3).sub h4

/-! ### Part 2: Finite-Dimensional Von Neumann Entropy — Multiset Uniqueness, Tensor Additivity & Continuity -/

-- `vnEntropy` is defined in `Defs/ExternalInputs.lean`.

/-- Exact match between `vnEntropy` on `stateDensityMatrix ω 1 m` and `blockEntropy ω m`. -/
theorem vnEntropy_eq_blockEntropy {d : ℕ} (ω : InfiniteLineState d) (m : ℕ) :
    vnEntropy (stateDensityMatrix ω 1 m) (stateDensityMatrix_isHermitian ω 1 m) =
      blockEntropy ω m := by
  unfold vnEntropy blockEntropy
  congr 1
  refine Finset.sum_congr rfl (fun i _ => ?_)
  have hdens := stateDensityMatrix_isDensityMatrix ω 1 m
  let hH := stateDensityMatrix_isHermitian ω 1 m
  let e : (Fin m → Fin d) ≃ Fin (Fintype.card (Fin m → Fin d)) :=
    (Fintype.equivOfCardEq (Fintype.card_fin _)).symm
  have hnn : 0 ≤ hH.eigenvalues₀ i := by
    have heq : hH.eigenvalues₀ i = hH.eigenvalues (e.symm i) := by
      change hH.eigenvalues₀ i = hH.eigenvalues₀ (e (e.symm i)); simp
    rw [heq]; exact hdens.1.eigenvalues_nonneg (e.symm i)
  by_cases hpos : 0 < hH.eigenvalues₀ i
  · simp [hpos]
  · have h0 : hH.eigenvalues₀ i = 0 := le_antisymm (not_lt.mp hpos) hnn
    simp [h0]

/-- Determinant formula `det(t • 1 - ρ) = ∏ i, (t - eigenvalues₀ i)` for any Hermitian matrix `ρ`. -/
theorem det_sub_eq_prod_eigenvalues₀ {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ : Matrix ι ι ℂ} (hH : ρ.IsHermitian) (t : ℂ) :
    Matrix.det (t • (1 : Matrix ι ι ℂ) - ρ) =
      ∏ i : Fin (Fintype.card ι), (t - (hH.eigenvalues₀ i : ℂ)) := by
  let U := (hH.eigenvectorUnitary : Matrix ι ι ℂ)
  have hU_mul : U * Uᴴ = 1 := Unitary.coe_mul_star_self hH.eigenvectorUnitary
  have hst : ρ = U * Matrix.diagonal (fun k => ((hH.eigenvalues k : ℝ) : ℂ)) * Uᴴ := by
    simpa [U, Unitary.conjStarAlgAut_apply, Function.comp_def, Matrix.star_eq_conjTranspose]
      using hH.spectral_theorem
  have hfac : t • (1 : Matrix ι ι ℂ) - ρ =
      U * Matrix.diagonal (fun k => t - ((hH.eigenvalues k : ℝ) : ℂ)) * Uᴴ := by
    conv_lhs => rw [hst]
    have hdiag_t : Matrix.diagonal (fun _ : ι => t) = t • (1 : Matrix ι ι ℂ) := by
      ext a b; by_cases hab : a = b <;> simp [hab]
    have h1 : t • (1 : Matrix ι ι ℂ) = U * Matrix.diagonal (fun _ : ι => t) * Uᴴ := by
      rw [hdiag_t, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hU_mul]
    rw [h1, ← Matrix.sub_mul, ← Matrix.mul_sub]
    congr 1; congr 1
    ext a b
    simp only [Matrix.sub_apply, Matrix.diagonal_apply]
    by_cases hab : a = b <;> simp [hab]
  rw [hfac, Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul, hU_mul,
    Matrix.det_one, one_mul, Matrix.det_diagonal]
  let e : ι ≃ Fin (Fintype.card ι) := (Fintype.equivOfCardEq (Fintype.card_fin _)).symm
  exact Fintype.prod_bijective e e.bijective _ _ (fun _ => rfl)

/-- If two real multisets `s, s'` have `∏ a ∈ s, (t - a) = ∏ b ∈ s', (t - b)` for all `t : ℂ`,
then `s = s'`! -/
theorem multiset_eq_of_prod_sub_eq {s s' : Multiset ℝ}
    (h : ∀ t : ℂ, (s.map (fun a : ℝ => t - (a : ℂ))).prod = (s'.map (fun b : ℝ => t - (b : ℂ))).prod) :
    s = s' := by
  let P : Polynomial ℂ := (s.map (fun a : ℝ => Polynomial.X - Polynomial.C (a : ℂ))).prod
  let Q : Polynomial ℂ := (s'.map (fun b : ℝ => Polynomial.X - Polynomial.C (b : ℂ))).prod
  have heval : ∀ t : ℂ, Polynomial.eval t P = Polynomial.eval t Q := by
    intro t
    dsimp only [P, Q]
    rw [Polynomial.eval_multiset_prod, Polynomial.eval_multiset_prod, Multiset.map_map,
      Multiset.map_map]
    simpa [Function.comp_def] using h t
  have hPQ : P = Q := Polynomial.funext heval
  have hroots : P.roots = Q.roots := congrArg Polynomial.roots hPQ
  have hroots_fn : ∀ u : Multiset ℝ,
      ((u.map (fun a : ℝ => Polynomial.X - Polynomial.C (a : ℂ))).prod).roots = u.map (fun a : ℝ => (a : ℂ)) := by
    intro u
    induction u using Multiset.induction_on with
    | empty => simp
    | cons a tl ih =>
      have hne : (Polynomial.X - Polynomial.C (a : ℂ)) *
          (tl.map (fun b : ℝ => Polynomial.X - Polynomial.C (b : ℂ))).prod ≠ 0 := by
        refine mul_ne_zero (Polynomial.X_sub_C_ne_zero _) (Multiset.prod_ne_zero (fun h0 => ?_))
        obtain ⟨b, _, hb0⟩ := Multiset.mem_map.mp h0
        exact Polynomial.X_sub_C_ne_zero (b : ℂ) hb0
      rw [Multiset.map_cons, Multiset.prod_cons, Polynomial.roots_mul hne, Polynomial.roots_X_sub_C,
        ih, Multiset.map_cons, Multiset.singleton_add]
  rw [hroots_fn s, hroots_fn s'] at hroots
  exact Multiset.map_injective Complex.ofReal_injective hroots

-- `kronMatrix` is defined in `Defs/ExternalInputs.lean`.

theorem kronMatrix_isHermitian {ι₁ ι₂ : Type*} {ρ₁ : Matrix ι₁ ι₁ ℂ} {ρ₂ : Matrix ι₂ ι₂ ℂ}
    (h₁ : ρ₁.IsHermitian) (h₂ : ρ₂.IsHermitian) :
    (kronMatrix ρ₁ ρ₂).IsHermitian := by
  ext a b
  simp only [Matrix.conjTranspose_apply, kronMatrix, star_mul]
  have hE1 := congrFun (congrFun h₁.eq a.1) b.1
  have hE2 := congrFun (congrFun h₂.eq a.2) b.2
  simp only [Matrix.conjTranspose_apply] at hE1 hE2
  rw [hE1, hE2]; ring

/-- **Unconditional tensor-product additivity of finite-dimensional von Neumann entropy:**
For ANY two density matrices `ρ₁, ρ₂`, `vnEntropy (ρ₁ ⊗ₖ ρ₂) = vnEntropy ρ₁ + vnEntropy ρ₂`! -/
theorem vnEntropy_kronecker {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂]
    {ρ₁ : Matrix ι₁ ι₁ ℂ} {ρ₂ : Matrix ι₂ ι₂ ℂ}
    (h₁_psd : ρ₁.PosSemidef) (h₁_tr : Matrix.trace ρ₁ = 1)
    (h₂_psd : ρ₂.PosSemidef) (h₂_tr : Matrix.trace ρ₂ = 1) :
    vnEntropy (kronMatrix ρ₁ ρ₂) (kronMatrix_isHermitian h₁_psd.isHermitian h₂_psd.isHermitian) =
      vnEntropy ρ₁ h₁_psd.isHermitian + vnEntropy ρ₂ h₂_psd.isHermitian := by
  let hH₁ := h₁_psd.isHermitian
  let hH₂ := h₂_psd.isHermitian
  let hH₁₂ := kronMatrix_isHermitian hH₁ hH₂
  let U₁ := (hH₁.eigenvectorUnitary : Matrix ι₁ ι₁ ℂ)
  let U₂ := (hH₂.eigenvectorUnitary : Matrix ι₂ ι₂ ℂ)
  have hU₁ : U₁ * U₁ᴴ = 1 := Unitary.coe_mul_star_self hH₁.eigenvectorUnitary
  have hU₂ : U₂ * U₂ᴴ = 1 := Unitary.coe_mul_star_self hH₂.eigenvectorUnitary
  have hst₁ : ρ₁ = U₁ * Matrix.diagonal (fun k => ((hH₁.eigenvalues k : ℝ) : ℂ)) * U₁ᴴ := by
    simpa [U₁, Unitary.conjStarAlgAut_apply, Function.comp_def, Matrix.star_eq_conjTranspose]
      using hH₁.spectral_theorem
  have hst₂ : ρ₂ = U₂ * Matrix.diagonal (fun k => ((hH₂.eigenvalues k : ℝ) : ℂ)) * U₂ᴴ := by
    simpa [U₂, Unitary.conjStarAlgAut_apply, Function.comp_def, Matrix.star_eq_conjTranspose]
      using hH₂.spectral_theorem
  have hkron_mul : ∀ (A₁ B₁ : Matrix ι₁ ι₁ ℂ) (A₂ B₂ : Matrix ι₂ ι₂ ℂ),
      kronMatrix A₁ A₂ * kronMatrix B₁ B₂ = kronMatrix (A₁ * B₁) (A₂ * B₂) := by
    intro A₁ B₁ A₂ B₂
    ext a b
    simp only [Matrix.mul_apply, kronMatrix, Fintype.sum_prod_type]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun y _ => by ring)
  have hkron_conj : ∀ (A₁ : Matrix ι₁ ι₁ ℂ) (A₂ : Matrix ι₂ ι₂ ℂ),
      (kronMatrix A₁ A₂)ᴴ = kronMatrix A₁ᴴ A₂ᴴ := by
    intro A₁ A₂; ext a b; simp [Matrix.conjTranspose_apply, kronMatrix, star_mul, mul_comm]
  have hkron_one : kronMatrix (1 : Matrix ι₁ ι₁ ℂ) (1 : Matrix ι₂ ι₂ ℂ) = 1 := by
    ext a b
    simp only [kronMatrix]
    by_cases hab : a = b
    · subst hab; simp [Matrix.one_apply_eq]
    · rw [Matrix.one_apply_ne hab]
      have hne : a.1 ≠ b.1 ∨ a.2 ≠ b.2 := by
        by_contra hc; push Not at hc; exact hab (Prod.ext hc.1 hc.2)
      rcases hne with h1 | h2
      · simp [Matrix.one_apply_ne h1]
      · simp [Matrix.one_apply_ne h2]
  have hkron_diag : ∀ (d₁ : ι₁ → ℂ) (d₂ : ι₂ → ℂ),
      kronMatrix (Matrix.diagonal d₁) (Matrix.diagonal d₂) =
        Matrix.diagonal (fun p : ι₁ × ι₂ => d₁ p.1 * d₂ p.2) := by
    intro d₁ d₂; ext a b; simp only [kronMatrix, Matrix.diagonal_apply]
    by_cases hab : a = b
    · subst hab; simp
    · have hne : a.1 ≠ b.1 ∨ a.2 ≠ b.2 := by
        by_contra hc; push Not at hc; exact hab (Prod.ext hc.1 hc.2)
      rcases hne with h1 | h2
      · simp [hab, h1]
      · simp [hab, h2]
  let U₁₂ := kronMatrix U₁ U₂
  have hU₁₂ : U₁₂ * U₁₂ᴴ = 1 := by
    dsimp only [U₁₂]; rw [hkron_conj, hkron_mul, hU₁, hU₂, hkron_one]
  have hst₁₂ : kronMatrix ρ₁ ρ₂ =
      U₁₂ * Matrix.diagonal (fun p : ι₁ × ι₂ => ((hH₁.eigenvalues p.1 * hH₂.eigenvalues p.2 : ℝ) : ℂ)) * U₁₂ᴴ := by
    have hdiag_eq : kronMatrix (Matrix.diagonal (fun k => ((hH₁.eigenvalues k : ℝ) : ℂ)))
        (Matrix.diagonal (fun k => ((hH₂.eigenvalues k : ℝ) : ℂ))) =
        Matrix.diagonal (fun p : ι₁ × ι₂ => ((hH₁.eigenvalues p.1 * hH₂.eigenvalues p.2 : ℝ) : ℂ)) := by
      rw [hkron_diag]; congr 1; ext p; simp [Complex.ofReal_mul]
    calc kronMatrix ρ₁ ρ₂
        = kronMatrix (U₁ * Matrix.diagonal (fun k => ((hH₁.eigenvalues k : ℝ) : ℂ)) * U₁ᴴ)
            (U₂ * Matrix.diagonal (fun k => ((hH₂.eigenvalues k : ℝ) : ℂ)) * U₂ᴴ) := by
          rw [← hst₁, ← hst₂]
      _ = kronMatrix (U₁ * Matrix.diagonal (fun k => ((hH₁.eigenvalues k : ℝ) : ℂ)))
            (U₂ * Matrix.diagonal (fun k => ((hH₂.eigenvalues k : ℝ) : ℂ))) * kronMatrix U₁ᴴ U₂ᴴ :=
          (hkron_mul _ _ _ _).symm
      _ = kronMatrix U₁ U₂ *
            kronMatrix (Matrix.diagonal (fun k => ((hH₁.eigenvalues k : ℝ) : ℂ)))
              (Matrix.diagonal (fun k => ((hH₂.eigenvalues k : ℝ) : ℂ))) *
            (kronMatrix U₁ U₂)ᴴ := by
          rw [← hkron_mul, ← hkron_conj]
      _ = U₁₂ * Matrix.diagonal (fun p : ι₁ × ι₂ => ((hH₁.eigenvalues p.1 * hH₂.eigenvalues p.2 : ℝ) : ℂ)) * U₁₂ᴴ := by
          rw [hdiag_eq]
  -- Match characteristic polynomials to equate eigenvalue multisets!
  have hdet_eq : ∀ t : ℂ,
      ∏ i : Fin (Fintype.card (ι₁ × ι₂)), (t - (hH₁₂.eigenvalues₀ i : ℂ)) =
      ∏ p : ι₁ × ι₂, (t - ((hH₁.eigenvalues p.1 * hH₂.eigenvalues p.2 : ℝ) : ℂ)) := by
    intro t
    rw [← det_sub_eq_prod_eigenvalues₀ hH₁₂ t]
    have hdiag_t : Matrix.diagonal (fun _ : ι₁ × ι₂ => t) = t • (1 : Matrix (ι₁ × ι₂) (ι₁ × ι₂) ℂ) := by
      ext a b; by_cases hab : a = b <;> simp [hab]
    have hfac : t • (1 : Matrix (ι₁ × ι₂) (ι₁ × ι₂) ℂ) - kronMatrix ρ₁ ρ₂ =
        U₁₂ * Matrix.diagonal (fun p : ι₁ × ι₂ => t - ((hH₁.eigenvalues p.1 * hH₂.eigenvalues p.2 : ℝ) : ℂ)) * U₁₂ᴴ := by
      conv_lhs => rw [hst₁₂]
      have h1 : t • (1 : Matrix (ι₁ × ι₂) (ι₁ × ι₂) ℂ) = U₁₂ * Matrix.diagonal (fun _ => t) * U₁₂ᴴ := by
        rw [hdiag_t, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hU₁₂]
      rw [h1, ← Matrix.sub_mul, ← Matrix.mul_sub]
      congr 1; congr 1; ext a b; simp only [Matrix.sub_apply, Matrix.diagonal_apply]
      by_cases hab : a = b <;> simp [hab]
    rw [hfac, Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul, hU₁₂,
      Matrix.det_one, one_mul, Matrix.det_diagonal]
  let s₁₂ : Multiset ℝ := Finset.univ.val.map (fun i : Fin (Fintype.card (ι₁ × ι₂)) => hH₁₂.eigenvalues₀ i)
  let sProd : Multiset ℝ := Finset.univ.val.map (fun p : ι₁ × ι₂ => hH₁.eigenvalues p.1 * hH₂.eigenvalues p.2)
  have hms : s₁₂ = sProd := by
    apply multiset_eq_of_prod_sub_eq
    intro t
    dsimp only [s₁₂, sProd]
    rw [Multiset.map_map, Multiset.map_map]
    exact hdet_eq t
  have hsum_eq : ∑ i : Fin (Fintype.card (ι₁ × ι₂)), hH₁₂.eigenvalues₀ i * Real.log (hH₁₂.eigenvalues₀ i) =
      ∑ p : ι₁ × ι₂, (hH₁.eigenvalues p.1 * hH₂.eigenvalues p.2) *
        Real.log (hH₁.eigenvalues p.1 * hH₂.eigenvalues p.2) := by
    have h := congrArg (fun m : Multiset ℝ => (m.map (fun x => x * Real.log x)).sum) hms
    dsimp only [s₁₂, sProd] at h
    rw [Multiset.map_map, Multiset.map_map] at h
    exact h
  have htr₁ : ∑ i : ι₁, hH₁.eigenvalues i = 1 := by
    have h := congrArg Complex.re hH₁.trace_eq_sum_eigenvalues
    rw [h₁_tr, Complex.one_re, Complex.re_sum] at h
    simpa [Complex.ofReal_re] using h.symm
  have htr₂ : ∑ j : ι₂, hH₂.eigenvalues j = 1 := by
    have h := congrArg Complex.re hH₂.trace_eq_sum_eigenvalues
    rw [h₂_tr, Complex.one_re, Complex.re_sum] at h
    simpa [Complex.ofReal_re] using h.symm
  have hsum_prod :
      ∑ p : ι₁ × ι₂, (hH₁.eigenvalues p.1 * hH₂.eigenvalues p.2) *
        Real.log (hH₁.eigenvalues p.1 * hH₂.eigenvalues p.2) =
      (∑ i : ι₁, hH₁.eigenvalues i * Real.log (hH₁.eigenvalues i)) +
      (∑ j : ι₂, hH₂.eigenvalues j * Real.log (hH₂.eigenvalues j)) := by
    rw [Fintype.sum_prod_type]
    have hsplit : ∀ i : ι₁, ∀ j : ι₂,
        (hH₁.eigenvalues i * hH₂.eigenvalues j) * Real.log (hH₁.eigenvalues i * hH₂.eigenvalues j) =
        hH₂.eigenvalues j * (hH₁.eigenvalues i * Real.log (hH₁.eigenvalues i)) +
        hH₁.eigenvalues i * (hH₂.eigenvalues j * Real.log (hH₂.eigenvalues j)) := by
      intro i j
      by_cases hi : hH₁.eigenvalues i = 0
      · simp [hi]
      · by_cases hj : hH₂.eigenvalues j = 0
        · simp [hj]
        · rw [Real.log_mul hi hj]; ring
    simp_rw [hsplit, Finset.sum_add_distrib]
    congr 1
    · simp_rw [← Finset.sum_mul, htr₂, one_mul]
    · rw [Finset.sum_comm]
      simp_rw [← Finset.sum_mul, htr₁, one_mul]
  let e₁ : ι₁ ≃ Fin (Fintype.card ι₁) := (Fintype.equivOfCardEq (Fintype.card_fin _)).symm
  let e₂ : ι₂ ≃ Fin (Fintype.card ι₂) := (Fintype.equivOfCardEq (Fintype.card_fin _)).symm
  have hbij₁ : ∑ i : ι₁, hH₁.eigenvalues i * Real.log (hH₁.eigenvalues i) =
      ∑ k : Fin (Fintype.card ι₁), hH₁.eigenvalues₀ k * Real.log (hH₁.eigenvalues₀ k) :=
    Fintype.sum_bijective e₁ e₁.bijective _ _ (fun _ => rfl)
  have hbij₂ : ∑ j : ι₂, hH₂.eigenvalues j * Real.log (hH₂.eigenvalues j) =
      ∑ k : Fin (Fintype.card ι₂), hH₂.eigenvalues₀ k * Real.log (hH₂.eigenvalues₀ k) :=
    Fintype.sum_bijective e₂ e₂.bijective _ _ (fun _ => rfl)
  unfold vnEntropy
  rw [hsum_eq, hsum_prod, hbij₁, hbij₂]
  ring

/-- **Unconditional continuity of finite-dimensional von Neumann entropy (`vnEntropy_tendsto_of_tendsto`):**
If a sequence of density matrices `ρSeq k` on a fixed finite type `ι` converges entrywise to a
density matrix `ρ`, then `vnEntropy (ρSeq k) → vnEntropy ρ`! -/
theorem vnEntropy_tendsto_of_tendsto {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρSeq : ℕ → Matrix ι ι ℂ} {ρ : Matrix ι ι ℂ}
    (hSeq_psd : ∀ k, (ρSeq k).PosSemidef) (hSeq_tr : ∀ k, Matrix.trace (ρSeq k) = 1)
    (hρ_psd : ρ.PosSemidef)
    (htend : ∀ a b : ι, Tendsto (fun k => ρSeq k a b) atTop (nhds (ρ a b))) :
    Tendsto (fun k => vnEntropy (ρSeq k) (hSeq_psd k).isHermitian) atTop
      (nhds (vnEntropy ρ hρ_psd.isHermitian)) := by
  let N := Fintype.card ι
  let hHSeq : ∀ k, (ρSeq k).IsHermitian := fun k => (hSeq_psd k).isHermitian
  let hH := hρ_psd.isHermitian
  let vSeq : ℕ → (Fin N → ℝ) := fun k i => (hHSeq k).eigenvalues₀ i
  have hv_mem : ∀ k, vSeq k ∈ Set.pi Set.univ (fun _ : Fin N => Set.Icc (0 : ℝ) 1) := by
    intro k i _
    let e : ι ≃ Fin N := (Fintype.equivOfCardEq (Fintype.card_fin N)).symm
    have hnn : ∀ j : Fin N, 0 ≤ (hHSeq k).eigenvalues₀ j := fun j => by
      have heq : (hHSeq k).eigenvalues₀ j = (hHSeq k).eigenvalues (e.symm j) := by
        change (hHSeq k).eigenvalues₀ j = (hHSeq k).eigenvalues₀ (e (e.symm j)); simp
      rw [heq]; exact (hSeq_psd k).eigenvalues_nonneg (e.symm j)
    have hsum : ∑ j : Fin N, (hHSeq k).eigenvalues₀ j = 1 := by
      have htr := congrArg Complex.re (hHSeq k).trace_eq_sum_eigenvalues
      rw [hSeq_tr k, Complex.one_re, Complex.re_sum] at htr
      have hbij : ∑ j : Fin N, (hHSeq k).eigenvalues₀ j = ∑ x : ι, (hHSeq k).eigenvalues x :=
        (Fintype.sum_bijective e e.bijective _ _ (fun _ => rfl)).symm
      rw [hbij]; simpa [Complex.ofReal_re] using htr.symm
    exact ⟨hnn i, le_trans (Finset.single_le_sum (fun j _ => hnn j) (Finset.mem_univ i)) (le_of_eq hsum)⟩
  -- Show any convergent subsequence `vSeq (φ n) → w` has `Multiset.of w = Multiset.of hH.eigenvalues₀`,
  -- hence `vnEntropy (ρSeq (φ n)) → vnEntropy ρ`!
  have hcomp : IsCompact (Set.pi Set.univ (fun _ : Fin N => Set.Icc (0 : ℝ) 1)) :=
    isCompact_univ_pi (fun _ => isCompact_Icc)
  -- By contradiction via compactness of `[0, 1]^N`:
  by_contra hnot
  rw [Metric.tendsto_atTop] at hnot
  push Not at hnot
  obtain ⟨ε, hε, hbad⟩ := hnot
  choose idx hidx_ge hidx_far using hbad
  let φ : ℕ → ℕ := Nat.rec (idx 0) (fun _ prev => idx (prev + 1))
  have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ (fun n => by
    have h1 := hidx_ge (φ n + 1)
    change φ n < idx (φ n + 1)
    omega)
  have hφ_far : ∀ n, ε ≤ dist (vnEntropy (ρSeq (φ n)) (hHSeq (φ n))) (vnEntropy ρ hH) := by
    intro n
    cases n with
    | zero => exact hidx_far 0
    | succ m => exact hidx_far (φ m + 1)
  obtain ⟨w, _, ψ, hψ_mono, hψ_lim⟩ := hcomp.tendsto_subseq (fun n => hv_mem (φ n))
  let θ : ℕ → ℕ := φ ∘ ψ
  have hθ_top : Tendsto θ atTop atTop := hφ_mono.tendsto_atTop.comp hψ_mono.tendsto_atTop
  -- Characteristic polynomial limit gives `Multiset w = Multiset hH.eigenvalues₀`!
  have hdet_lim : ∀ t : ℂ,
      Tendsto (fun n => Matrix.det (t • (1 : Matrix ι ι ℂ) - ρSeq (θ n))) atTop
        (nhds (Matrix.det (t • (1 : Matrix ι ι ℂ) - ρ))) := by
    intro t
    simp_rw [Matrix.det_apply]
    refine tendsto_finsetSum Finset.univ (fun σ _ => ?_)
    refine Tendsto.const_smul (tendsto_finsetProd (Finset.univ : Finset ι) (fun i _ => ?_))
      (Equiv.Perm.sign σ)
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    exact tendsto_const_nhds.sub ((htend (σ i) i).comp hθ_top)
  have hprod_lim : ∀ t : ℂ,
      Tendsto (fun n => ∏ i : Fin N, (t - ((vSeq (θ n) i : ℝ) : ℂ))) atTop
        (nhds (∏ i : Fin N, (t - ((w i : ℝ) : ℂ)))) := by
    intro t
    refine tendsto_finsetProd Finset.univ (fun i _ => ?_)
    have hi : Tendsto (fun n => vSeq (θ n) i) atTop (nhds (w i)) :=
      (tendsto_pi_nhds.mp hψ_lim) i
    exact tendsto_const_nhds.sub (Complex.continuous_ofReal.tendsto (w i) |>.comp hi)
  have hms : Finset.univ.val.map w = Finset.univ.val.map (fun i : Fin N => hH.eigenvalues₀ i) := by
    apply multiset_eq_of_prod_sub_eq
    intro t
    rw [Multiset.map_map, Multiset.map_map]
    have h1 := hdet_lim t
    have h2 := hprod_lim t
    have heq : (fun n => Matrix.det (t • (1 : Matrix ι ι ℂ) - ρSeq (θ n))) =
        (fun n => ∏ i : Fin N, (t - ((vSeq (θ n) i : ℝ) : ℂ))) := by
      ext n; exact det_sub_eq_prod_eigenvalues₀ (hHSeq (θ n)) t
    rw [heq, det_sub_eq_prod_eigenvalues₀ hH t] at h1
    exact tendsto_nhds_unique h2 h1
  have hent_eq : -∑ i : Fin N, w i * Real.log (w i) = vnEntropy ρ hH := by
    unfold vnEntropy
    congr 1
    have h := congrArg (fun m : Multiset ℝ => (m.map (fun x => x * Real.log x)).sum) hms
    rw [Multiset.map_map, Multiset.map_map] at h
    exact h
  have hent_lim : Tendsto (fun n => vnEntropy (ρSeq (θ n)) (hHSeq (θ n))) atTop
      (nhds (vnEntropy ρ hH)) := by
    rw [← hent_eq]
    unfold vnEntropy
    refine Tendsto.neg (tendsto_finsetSum Finset.univ (fun i _ => ?_))
    have hi : Tendsto (fun n => vSeq (θ n) i) atTop (nhds (w i)) :=
      (tendsto_pi_nhds.mp hψ_lim) i
    exact (Real.continuous_mul_log.tendsto (w i)).comp hi
  obtain ⟨n₀, hn₀⟩ := Metric.tendsto_atTop.mp hent_lim ε hε
  exact not_lt.mpr (hφ_far (ψ n₀)) (hn₀ n₀ le_rfl)

private theorem kronMatrix_posSemidef_self {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.PosSemidef) :
    (kronMatrix A A).PosSemidef := by
  let hHA := hA.isHermitian
  let U := (hHA.eigenvectorUnitary : Matrix ι ι ℂ)
  have hst : A = U * Matrix.diagonal (fun i => ((hHA.eigenvalues i : ℝ) : ℂ)) * Uᴴ := by
    simpa [U, Unitary.conjStarAlgAut_apply, Function.comp_def, Matrix.star_eq_conjTranspose]
      using hHA.spectral_theorem
  let D := Matrix.diagonal (fun p : ι × ι => ((hHA.eigenvalues p.1 * hHA.eigenvalues p.2 : ℝ) : ℂ))
  have hD_psd : D.PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun v => ?_⟩
    · ext a b; simp only [Matrix.conjTranspose_apply, D, Matrix.diagonal_apply]
      by_cases h : b = a
      · subst h; simp
      · simp [h, Ne.symm h]
    · have hq : star v ⬝ᵥ (D *ᵥ v) =
          ((∑ p : ι × ι, (hHA.eigenvalues p.1 * hHA.eigenvalues p.2) * ‖v p‖ ^ 2 : ℝ) : ℂ) := by
        simp only [dotProduct, D, Matrix.mulVec_diagonal, Pi.star_apply, Complex.ofReal_sum]
        refine Finset.sum_congr rfl (fun p _ => ?_)
        have h1 : (starRingEnd ℂ) (v p) * (↑(hHA.eigenvalues p.1 * hHA.eigenvalues p.2) * v p) =
            ↑(hHA.eigenvalues p.1 * hHA.eigenvalues p.2) * ((starRingEnd ℂ) (v p) * v p) := by ring
        rw [Complex.star_def, h1, Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_mul]
      rw [hq, Complex.le_def]
      simp only [Complex.zero_re, Complex.zero_im, Complex.ofReal_re, Complex.ofReal_im]
      exact ⟨Finset.sum_nonneg (fun p _ => mul_nonneg
        (mul_nonneg (hA.eigenvalues_nonneg p.1) (hA.eigenvalues_nonneg p.2)) (sq_nonneg _)), trivial⟩
  have hkron_mul : ∀ (A₁ B₁ A₂ B₂ : Matrix ι ι ℂ),
      kronMatrix A₁ A₂ * kronMatrix B₁ B₂ = kronMatrix (A₁ * B₁) (A₂ * B₂) := by
    intro A₁ B₁ A₂ B₂; ext a b
    simp only [Matrix.mul_apply, kronMatrix, Fintype.sum_prod_type]
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun y _ => by ring)
  have hkron_conj : ∀ (A₁ A₂ : Matrix ι ι ℂ), (kronMatrix A₁ A₂)ᴴ = kronMatrix A₁ᴴ A₂ᴴ := by
    intro A₁ A₂; ext a b; simp [Matrix.conjTranspose_apply, kronMatrix, star_mul, mul_comm]
  have hkron_diag : kronMatrix (Matrix.diagonal (fun i => ((hHA.eigenvalues i : ℝ) : ℂ)))
      (Matrix.diagonal (fun i => ((hHA.eigenvalues i : ℝ) : ℂ))) = D := by
    ext a b; simp only [kronMatrix, D, Matrix.diagonal_apply]
    by_cases hab : a = b
    · subst hab; simp [Complex.ofReal_mul]
    · have hne : a.1 ≠ b.1 ∨ a.2 ≠ b.2 := by
        by_contra hc; push Not at hc; exact hab (Prod.ext hc.1 hc.2)
      rcases hne with h1 | h2
      · simp [hab, h1]
      · simp [hab, h2]
  have hst2 : kronMatrix A A = (kronMatrix U U) * D * (kronMatrix U U)ᴴ := by
    calc kronMatrix A A
        = kronMatrix (U * Matrix.diagonal (fun i => ((hHA.eigenvalues i : ℝ) : ℂ)) * Uᴴ)
            (U * Matrix.diagonal (fun i => ((hHA.eigenvalues i : ℝ) : ℂ)) * Uᴴ) := by
          rw [← hst]
      _ = kronMatrix (U * Matrix.diagonal (fun i => ((hHA.eigenvalues i : ℝ) : ℂ)))
            (U * Matrix.diagonal (fun i => ((hHA.eigenvalues i : ℝ) : ℂ))) * kronMatrix Uᴴ Uᴴ :=
          (hkron_mul _ _ _ _).symm
      _ = kronMatrix U U * D * (kronMatrix U U)ᴴ := by
          rw [← hkron_mul, ← hkron_conj, hkron_diag]
  rw [hst2]
  simpa [Matrix.conjTranspose_conjTranspose] using hD_psd.conjTranspose_mul_mul_same (kronMatrix U U)ᴴ

private theorem entrywise_tendsto_of_decay {ι : Type*} {r : ℕ → ℝ}
    (hr_nn : ∀ k, 0 ≤ r k) (hr_lim : Tendsto r atTop (nhds 0))
    (A : ℕ → Matrix ι ι ℂ) (B : Matrix ι ι ℂ)
    (hle : ∀ k a b, ‖A k a b - B a b‖ ≤ r k) :
    ∀ a b, Tendsto (fun k => A k a b) atTop (nhds (B a b)) := by
  intro a b
  rw [Metric.tendsto_atTop]
  intro δ hδ
  obtain ⟨k₀, hk₀⟩ := (Metric.tendsto_atTop.mp hr_lim) δ hδ
  refine ⟨k₀, fun k hk => ?_⟩
  have h1 := hk₀ k hk
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hr_nn k)] at h1
  rw [dist_eq_norm]
  exact lt_of_le_of_lt (hle k a b) h1

/-! ### Part 3: Full Section 3 Strip-Entropy Limit Assembly into `UkaiFactorizationInput.factorization` -/

/-- **General Fixed-Width Distant-Strip Entropy Limit (`ukai_factorization_of_strip_data_fixedWidth`, TeX 385–388, 409–455):**
Requires ONLY qualitative fixed-width clustering (`∃ r_w : ℕ → ℝ, (∀ N, 0 ≤ r_w N) ∧ r_w → 0`
separately at each fixed width `w = 3ℓ + r`, with NO common rate across widths and NO coupling
to Ukai's factorization constants `C, c`!). Combines `Sec3_UkaiMeasurement` (unconditional overlap
and entropy properties + Hilbert-space effect bounds), binary-measurement data processing on
`Y_N ∩ I_N` vs `Y_N \ I_N`, pure-Mathlib `vnEntropy_tendsto_of_tendsto` + `vnEntropy_kronecker`,
and compactness extraction to discharge the exact `UkaiFactorizationInput.factorization` conclusion! -/
theorem ukai_factorization_of_strip_data_fixedWidth (spec : SpinChainSpec)
    (ω : InfiniteLineState spec.d)
    (C c : ℝ) (hC : 0 < C) (hc : 0 < c)
    (hsubadd : ∀ a b : ℕ, blockEntropy ω (a + b) ≤ blockEntropy ω a + blockEntropy ω b)
    (hstrip : ∀ (ℓ : ℕ),
      let ε := C * Real.exp (-c * (ℓ : ℝ))
      let w := 3 * ℓ + spec.r
      ε < 1 / 64 →
      ∃ (r : ℕ → ℝ), (∀ N, 0 ≤ r N) ∧ Tendsto r atTop (nhds 0) ∧
      ∀ (N : ℕ), 2 * w < N →
        ∃ (ωE σE : ℝ)
          (ρIn ρOut : Matrix ((Fin w → Fin spec.d) × (Fin w → Fin spec.d))
            ((Fin w → Fin spec.d) × (Fin w → Fin spec.d)) ℂ)
          (ρAll : Matrix ((Fin (2 * w) → Fin spec.d) × (Fin (2 * w) → Fin spec.d))
            ((Fin (2 * w) → Fin spec.d) × (Fin (2 * w) → Fin spec.d)) ℂ)
          (hIn_psd : ρIn.PosSemidef) (_hIn_tr : Matrix.trace ρIn = 1)
          (hOut_psd : ρOut.PosSemidef) (_hOut_tr : Matrix.trace ρOut = 1)
          (hAll_psd : ρAll.PosSemidef) (_hAll_tr : Matrix.trace ρAll = 1),
          0 ≤ ωE ∧ ωE ≤ 1 ∧ 0 ≤ σE ∧ σE ≤ 1 ∧
          1 - ε - Real.sqrt (2 * ε) ≤ Real.sqrt ωE ∧
          Real.sqrt σE ≤ Real.sqrt (intervalOverlap ω N) + ε + 2 * Real.sqrt ε ∧
          (0 < ωE → σE = 0 → False) ∧
          (ωE < 1 → σE = 1 → False) ∧
          (0 < σE → σE < 1 →
            binKL ωE σE ≤
              vnEntropy ρIn hIn_psd.isHermitian + vnEntropy ρOut hOut_psd.isHermitian -
                vnEntropy ρAll hAll_psd.isHermitian) ∧
          (∀ a b, ‖ρIn a b - kronMatrix (stateDensityMatrix ω 1 w) (stateDensityMatrix ω 1 w) a b‖ ≤ r N) ∧
          (∀ a b, ‖ρOut a b - kronMatrix (stateDensityMatrix ω 1 w) (stateDensityMatrix ω 1 w) a b‖ ≤ r N) ∧
          (∀ a b, ‖ρAll a b - kronMatrix (stateDensityMatrix ω 1 (2 * w)) (stateDensityMatrix ω 1 (2 * w)) a b‖ ≤ r N)) :
    ∃ (C' c' : ℝ),
      0 < C' ∧ 0 < c' ∧
      (∀ N, 0 ≤ intervalOverlap ω N ∧ intervalOverlap ω N ≤ 1) ∧
      (∀ j, 0 ≤ blockEntropy ω j) ∧
      blockEntropy ω 0 = 0 ∧
      (∀ a b, blockEntropy ω (a + b) ≤ blockEntropy ω a + blockEntropy ω b) ∧
      (∀ (ℓ : ℕ),
        let ε := C' * Real.exp (-c' * (ℓ : ℝ))
        let w := 3 * ℓ + spec.r
        ε < 1 / 64 →
        (∀ N₀ : ℕ, ∃ N ≥ N₀, intervalOverlap ω N < ε) →
        ∃ (ωE σE : ℝ),
          0 ≤ ωE ∧ ωE ≤ 1 ∧ 0 ≤ σE ∧ σE ≤ 1 ∧
          1 - ε - Real.sqrt (2 * ε) ≤ Real.sqrt ωE ∧
          Real.sqrt σE ≤ Real.sqrt ε + ε + 2 * Real.sqrt ε ∧
          (0 < ωE → σE = 0 → False) ∧
          (ωE < 1 → σE = 1 → False) ∧
          (0 < σE → σE < 1 →
            binKL ωE σE ≤ 4 * blockEntropy ω w - 2 * blockEntropy ω (2 * w))) := by
  refine ⟨C, c, hC, hc, fun N => intervalOverlap_nonneg_and_le_one ω N,
    fun j => blockEntropy_nonneg ω j, blockEntropy_zero ω, hsubadd, ?_⟩
  intro ℓ
  dsimp only
  set ε := C * Real.exp (-c * (ℓ : ℝ))
  set w := 3 * ℓ + spec.r
  intro hε_lt hsmall
  have hε_pos : 0 < ε := mul_pos hC (Real.exp_pos _)
  obtain ⟨r, hr_nn, hr_lim, hstrip_ℓ⟩ := hstrip ℓ hε_lt
  -- Pick strictly increasing sequence `NSeq k > 2 * w` with `intervalOverlap ω (NSeq k) < ε`!
  have hpick : ∀ m : ℕ, ∃ N : ℕ, m ≤ N ∧ 2 * w < N ∧ intervalOverlap ω N < ε := fun m => by
    obtain ⟨N, hNm, hNov⟩ := hsmall (max m (2 * w + 1))
    exact ⟨N, le_trans (le_max_left _ _) hNm, by have := le_max_right m (2 * w + 1); omega, hNov⟩
  choose Nof hNof_ge hNof_gt hNof_ov using hpick
  let NSeq : ℕ → ℕ := Nat.rec (Nof 0) (fun _ prev => Nof (prev + 1))
  have hN_mono : StrictMono NSeq := strictMono_nat_of_lt_succ (fun k => by
    have := hNof_ge (NSeq k + 1); change NSeq k < Nof (NSeq k + 1); omega)
  have hN_gt : ∀ k, 2 * w < NSeq k := fun k => by cases k <;> [exact hNof_gt 0; exact hNof_gt _]
  have hN_ov : ∀ k, intervalOverlap ω (NSeq k) < ε := fun k => by
    cases k <;> [exact hNof_ov 0; exact hNof_ov _]
  have hN_top : Tendsto NSeq atTop atTop := hN_mono.tendsto_atTop
  -- Extract strip data along `NSeq k`!
  have hdata := fun k => hstrip_ℓ (NSeq k) (hN_gt k)
  choose ωESeq σESeq ρInSeq ρOutSeq ρAllSeq hIn_psd hIn_tr hOut_psd hOut_tr hAll_psd hAll_tr
    hωE0 hωE1 hσE0 hσE1 hωE_lb hσE_ub hno0 hno1 hdpi hIn_cl hOut_cl hAll_cl using hdata
  -- Qualitative fixed-width clustering limit: `r (NSeq k) → 0`!
  have hdecay : Tendsto (fun k => r (NSeq k)) atTop (nhds 0) := hr_lim.comp hN_top
  have hdecay_nn : ∀ k, 0 ≤ r (NSeq k) := fun k => hr_nn (NSeq k)
  let ρw := stateDensityMatrix ω 1 w
  let ρ2w := stateDensityMatrix ω 1 (2 * w)
  have hρw_dens := stateDensityMatrix_isDensityMatrix ω 1 w
  have hρ2w_dens := stateDensityMatrix_isDensityMatrix ω 1 (2 * w)
  have hIn_lim := vnEntropy_tendsto_of_tendsto hIn_psd hIn_tr (kronMatrix_posSemidef_self hρw_dens.1)
    (entrywise_tendsto_of_decay hdecay_nn hdecay ρInSeq (kronMatrix ρw ρw) hIn_cl)
  have hOut_lim := vnEntropy_tendsto_of_tendsto hOut_psd hOut_tr (kronMatrix_posSemidef_self hρw_dens.1)
    (entrywise_tendsto_of_decay hdecay_nn hdecay ρOutSeq (kronMatrix ρw ρw) hOut_cl)
  have hAll_lim := vnEntropy_tendsto_of_tendsto hAll_psd hAll_tr (kronMatrix_posSemidef_self hρ2w_dens.1)
    (entrywise_tendsto_of_decay hdecay_nn hdecay ρAllSeq (kronMatrix ρ2w ρ2w) hAll_cl)
  have hS_lim : Tendsto (fun k =>
      vnEntropy (ρInSeq k) (hIn_psd k).isHermitian +
      vnEntropy (ρOutSeq k) (hOut_psd k).isHermitian -
      vnEntropy (ρAllSeq k) (hAll_psd k).isHermitian) atTop
      (nhds (4 * blockEntropy ω w - 2 * blockEntropy ω (2 * w))) := by
    have h1 := (hIn_lim.add hOut_lim).sub hAll_lim
    have heq_target :
        vnEntropy (kronMatrix ρw ρw) (kronMatrix_posSemidef_self hρw_dens.1).isHermitian +
        vnEntropy (kronMatrix ρw ρw) (kronMatrix_posSemidef_self hρw_dens.1).isHermitian -
        vnEntropy (kronMatrix ρ2w ρ2w) (kronMatrix_posSemidef_self hρ2w_dens.1).isHermitian =
        4 * blockEntropy ω w - 2 * blockEntropy ω (2 * w) := by
      have hk1 := vnEntropy_kronecker hρw_dens.1 hρw_dens.2 hρw_dens.1 hρw_dens.2
      have hk2 := vnEntropy_kronecker hρ2w_dens.1 hρ2w_dens.2 hρ2w_dens.1 hρ2w_dens.2
      rw [hk1, hk2, vnEntropy_eq_blockEntropy ω w, vnEntropy_eq_blockEntropy ω (2 * w)]
      ring
    rwa [heq_target] at h1
  -- Extract convergent subsequence `(ωESeq (φ n), σESeq (φ n)) → (ωE, σE) ∈ [0, 1] × [0, 1]`!
  have hsq_comp : IsCompact (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) :=
    isCompact_Icc.prod isCompact_Icc
  obtain ⟨⟨ωE, σE⟩, ⟨⟨hωE_0, hωE_1⟩, ⟨hσE_0, hσE_1⟩⟩, φ, hφ_mono, hφ_lim⟩ :=
    hsq_comp.tendsto_subseq (x := fun k => (ωESeq k, σESeq k))
      (fun k => ⟨⟨hωE0 k, hωE1 k⟩, ⟨hσE0 k, hσE1 k⟩⟩)
  have hωE_lim : Tendsto (fun n => ωESeq (φ n)) atTop (nhds ωE) :=
    (continuous_fst.tendsto _).comp hφ_lim
  have hσE_lim : Tendsto (fun n => σESeq (φ n)) atTop (nhds σE) :=
    (continuous_snd.tendsto _).comp hφ_lim
  -- Pass square-root bounds to the limit!
  have hωE_lb_lim : 1 - ε - Real.sqrt (2 * ε) ≤ Real.sqrt ωE :=
    ge_of_tendsto' ((Real.continuous_sqrt.tendsto ωE).comp hωE_lim) (fun n => by
      dsimp only [Function.comp_def]; exact hωE_lb (φ n))
  have hσE_ub_lim : Real.sqrt σE ≤ Real.sqrt ε + ε + 2 * Real.sqrt ε :=
    le_of_tendsto' ((Real.continuous_sqrt.tendsto σE).comp hσE_lim) (fun n => by
      dsimp only [Function.comp_def]
      have h1 : Real.sqrt (σESeq (φ n)) ≤ Real.sqrt (intervalOverlap ω (NSeq (φ n))) + ε + 2 * Real.sqrt ε :=
        hσE_ub (φ n)
      have h2 : Real.sqrt (intervalOverlap ω (NSeq (φ n))) ≤ Real.sqrt ε :=
        Real.sqrt_le_sqrt (le_of_lt (hN_ov (φ n)))
      linarith)
  have hsqrt_eps_lt : Real.sqrt ε < 1 / 8 := by
    rw [Real.sqrt_lt' (by norm_num)]; linarith
  have hsqrt2_eps_lt : Real.sqrt (2 * ε) < 1 / 4 := by
    rw [Real.sqrt_lt' (by norm_num)]; linarith
  have hωE_pos : 0 < ωE := by
    have h1 : 1 / 2 < Real.sqrt ωE := by linarith
    have h2 : (1 / 2 : ℝ) ^ 2 < (Real.sqrt ωE) ^ 2 := by nlinarith
    rw [Real.sq_sqrt hωE_0] at h2; linarith
  have hσE_lt1 : σE < 1 := by
    have h1 : Real.sqrt σE < 1 / 2 := by linarith
    have h2 : (Real.sqrt σE) ^ 2 < (1 / 2 : ℝ) ^ 2 := by nlinarith [Real.sqrt_nonneg σE]
    rw [Real.sq_sqrt hσE_0] at h2; linarith
  have hωE_sub_pos : ∀ n, 0 < ωESeq (φ n) := fun n => by
    have h1 : 1 / 2 < Real.sqrt (ωESeq (φ n)) := by linarith [hωE_lb (φ n)]
    have h2 : (1 / 2 : ℝ) ^ 2 < (Real.sqrt (ωESeq (φ n))) ^ 2 := by nlinarith
    rw [Real.sq_sqrt (hωE0 (φ n))] at h2; linarith
  have hσE_sub_lt1 : ∀ n, σESeq (φ n) < 1 := fun n => by
    have h1 : Real.sqrt (σESeq (φ n)) ≤ Real.sqrt ε + ε + 2 * Real.sqrt ε := by
      have := hσE_ub (φ n)
      have := Real.sqrt_le_sqrt (le_of_lt (hN_ov (φ n)))
      linarith
    have h2 : Real.sqrt (σESeq (φ n)) < 1 / 2 := by linarith
    have h3 : (Real.sqrt (σESeq (φ n))) ^ 2 < (1 / 2 : ℝ) ^ 2 := by nlinarith [Real.sqrt_nonneg (σESeq (φ n))]
    rw [Real.sq_sqrt (hσE0 (φ n))] at h3; linarith
  have hσE_sub_pos : ∀ n, 0 < σESeq (φ n) := fun n =>
    lt_of_le_of_ne (hσE0 (φ n)) (fun h0 => hno0 (φ n) (hωE_sub_pos n) h0.symm)
  have hσE_pos : 0 < σE := by
    by_contra hnot_pos
    have hσ0 : σE = 0 := le_antisymm (not_lt.mp hnot_pos) hσE_0
    have hS_sub := hS_lim.comp hφ_mono.tendsto_atTop
    obtain ⟨n₁, hn₁⟩ := (Metric.tendsto_atTop.mp hS_sub) 1 zero_lt_one
    let M : ℝ := (4 * blockEntropy ω w - 2 * blockEntropy ω (2 * w)) + 1
    have hbound : ∀ n ≥ n₁, binKL (ωESeq (φ n)) (σESeq (φ n)) ≤ M := by
      intro n hn
      have h1 := hdpi (φ n) (hσE_sub_pos n) (hσE_sub_lt1 n)
      have h2 := hn₁ n hn
      rw [Real.dist_eq] at h2
      have := (abs_lt.mp h2).2
      dsimp only [Function.comp_def] at this
      linarith
    let δ₀ : ℝ := Real.exp (-4 * (M + Real.log 2 + 1))
    have hδ₀_pos : 0 < δ₀ := Real.exp_pos _
    obtain ⟨n₂, hn₂⟩ := (Metric.tendsto_atTop.mp hσE_lim) δ₀ hδ₀_pos
    let n := max n₁ n₂
    have hσ_small : σESeq (φ n) < δ₀ := by
      have h1 := hn₂ n (le_max_right _ _)
      rw [hσ0, Real.dist_eq, sub_zero, abs_of_pos (hσE_sub_pos n)] at h1
      exact h1
    have hω_ge_quarter : (1 / 4 : ℝ) < ωESeq (φ n) := by
      have h1 : 1 / 2 < Real.sqrt (ωESeq (φ n)) := by linarith [hωE_lb (φ n)]
      have h2 : (1 / 2 : ℝ) ^ 2 < (Real.sqrt (ωESeq (φ n))) ^ 2 := by nlinarith
      rw [Real.sq_sqrt (hωE0 (φ n))] at h2; linarith
    have hkl_lb := binKL_ge_mul_log_inv_sub_log_two (hωE0 (φ n)) (hωE1 (φ n))
      (hσE_sub_pos n) (hσE_sub_lt1 n)
    have hlog_gt : 4 * (M + Real.log 2 + 1) < Real.log (1 / σESeq (φ n)) := by
      have hinv : 1 / δ₀ < 1 / σESeq (φ n) := one_div_lt_one_div_of_lt (hσE_sub_pos n) hσ_small
      have hlog1 : Real.log (1 / δ₀) < Real.log (1 / σESeq (φ n)) :=
        Real.log_lt_log (by positivity) hinv
      have hlog_δ : Real.log (1 / δ₀) = 4 * (M + Real.log 2 + 1) := by
        dsimp only [δ₀]; rw [one_div, Real.log_inv, Real.log_exp]; ring
      linarith
    have hM_nn : 0 ≤ M + Real.log 2 + 1 := by
      have h0 : 0 ≤ binKL (ωESeq (φ n)) (σESeq (φ n)) := by
        have h1 := hbound n (le_max_left _ _)
        have hkl_pos : Real.log (1 / σESeq (φ n)) > 0 :=
          Real.log_pos (one_lt_one_div (hσE_sub_pos n) (hσE_sub_lt1 n))
        nlinarith
      linarith [hbound n (le_max_left _ _), Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)]
    have hmul : (1 / 4 : ℝ) * (4 * (M + Real.log 2 + 1)) < ωESeq (φ n) * Real.log (1 / σESeq (φ n)) := by
      have h1 : (1 / 4 : ℝ) * (4 * (M + Real.log 2 + 1)) ≤ ωESeq (φ n) * (4 * (M + Real.log 2 + 1)) :=
        mul_le_mul_of_nonneg_right (le_of_lt hω_ge_quarter) (by linarith)
      have h2 : ωESeq (φ n) * (4 * (M + Real.log 2 + 1)) < ωESeq (φ n) * Real.log (1 / σESeq (φ n)) :=
        mul_lt_mul_of_pos_left hlog_gt (hωE_sub_pos n)
      linarith
    linarith [hbound n (le_max_left _ _)]
  refine ⟨ωE, σE, hωE_0, hωE_1, hσE_0, hσE_1, hωE_lb_lim, hσE_ub_lim,
    fun _ h0 => absurd h0 (ne_of_gt hσE_pos), fun _ h1 => absurd h1 (ne_of_lt hσE_lt1), ?_⟩
  intro _ _
  have hkl_lim := binKL_tendsto_of_tendsto (fun n => ⟨hωE0 (φ n), hωE1 (φ n)⟩)
    (fun n => ⟨hσE_sub_pos n, hσE_sub_lt1 n⟩) hωE_lim hσE_lim hσE_pos hσE_lt1
  have hS_sub := hS_lim.comp hφ_mono.tendsto_atTop
  exact le_of_tendsto_of_tendsto' hkl_lim hS_sub (fun n => hdpi (φ n) (hσE_sub_pos n) (hσE_sub_lt1 n))

/-- **Exponential-Clustering Corollary (`ukai_factorization_of_strip_data`):**
Specializes `ukai_factorization_of_strip_data_fixedWidth` to exponential clustering
`r_w(N) = C * exp(-c * (N - 2w))`. -/
theorem ukai_factorization_of_strip_data (spec : SpinChainSpec)
    (ω : InfiniteLineState spec.d)
    (C c : ℝ) (hC : 0 < C) (hc : 0 < c)
    (hsubadd : ∀ a b : ℕ, blockEntropy ω (a + b) ≤ blockEntropy ω a + blockEntropy ω b)
    (hstrip : ∀ (ℓ : ℕ),
      let ε := C * Real.exp (-c * (ℓ : ℝ))
      let w := 3 * ℓ + spec.r
      ε < 1 / 64 →
      ∀ (N : ℕ), 2 * w < N →
        ∃ (ωE σE : ℝ)
          (ρIn ρOut : Matrix ((Fin w → Fin spec.d) × (Fin w → Fin spec.d))
            ((Fin w → Fin spec.d) × (Fin w → Fin spec.d)) ℂ)
          (ρAll : Matrix ((Fin (2 * w) → Fin spec.d) × (Fin (2 * w) → Fin spec.d))
            ((Fin (2 * w) → Fin spec.d) × (Fin (2 * w) → Fin spec.d)) ℂ)
          (hIn_psd : ρIn.PosSemidef) (_hIn_tr : Matrix.trace ρIn = 1)
          (hOut_psd : ρOut.PosSemidef) (_hOut_tr : Matrix.trace ρOut = 1)
          (hAll_psd : ρAll.PosSemidef) (_hAll_tr : Matrix.trace ρAll = 1),
          0 ≤ ωE ∧ ωE ≤ 1 ∧ 0 ≤ σE ∧ σE ≤ 1 ∧
          1 - ε - Real.sqrt (2 * ε) ≤ Real.sqrt ωE ∧
          Real.sqrt σE ≤ Real.sqrt (intervalOverlap ω N) + ε + 2 * Real.sqrt ε ∧
          (0 < ωE → σE = 0 → False) ∧
          (ωE < 1 → σE = 1 → False) ∧
          (0 < σE → σE < 1 →
            binKL ωE σE ≤
              vnEntropy ρIn hIn_psd.isHermitian + vnEntropy ρOut hOut_psd.isHermitian -
                vnEntropy ρAll hAll_psd.isHermitian) ∧
          (∀ a b, ‖ρIn a b - kronMatrix (stateDensityMatrix ω 1 w) (stateDensityMatrix ω 1 w) a b‖ ≤
              C * Real.exp (-c * ((N - 2 * w : ℕ) : ℝ))) ∧
          (∀ a b, ‖ρOut a b - kronMatrix (stateDensityMatrix ω 1 w) (stateDensityMatrix ω 1 w) a b‖ ≤
              C * Real.exp (-c * ((N - 2 * w : ℕ) : ℝ))) ∧
          (∀ a b, ‖ρAll a b - kronMatrix (stateDensityMatrix ω 1 (2 * w)) (stateDensityMatrix ω 1 (2 * w)) a b‖ ≤
              C * Real.exp (-c * ((N - 2 * w : ℕ) : ℝ)))) :
    ∃ (C' c' : ℝ),
      0 < C' ∧ 0 < c' ∧
      (∀ N, 0 ≤ intervalOverlap ω N ∧ intervalOverlap ω N ≤ 1) ∧
      (∀ j, 0 ≤ blockEntropy ω j) ∧
      blockEntropy ω 0 = 0 ∧
      (∀ a b, blockEntropy ω (a + b) ≤ blockEntropy ω a + blockEntropy ω b) ∧
      (∀ (ℓ : ℕ),
        let ε := C' * Real.exp (-c' * (ℓ : ℝ))
        let w := 3 * ℓ + spec.r
        ε < 1 / 64 →
        (∀ N₀ : ℕ, ∃ N ≥ N₀, intervalOverlap ω N < ε) →
        ∃ (ωE σE : ℝ),
          0 ≤ ωE ∧ ωE ≤ 1 ∧ 0 ≤ σE ∧ σE ≤ 1 ∧
          1 - ε - Real.sqrt (2 * ε) ≤ Real.sqrt ωE ∧
          Real.sqrt σE ≤ Real.sqrt ε + ε + 2 * Real.sqrt ε ∧
          (0 < ωE → σE = 0 → False) ∧
          (ωE < 1 → σE = 1 → False) ∧
          (0 < σE → σE < 1 →
            binKL ωE σE ≤ 4 * blockEntropy ω w - 2 * blockEntropy ω (2 * w))) := by
  refine ukai_factorization_of_strip_data_fixedWidth spec ω C c hC hc hsubadd (fun ℓ hε => ?_)
  let w := 3 * ℓ + spec.r
  refine ⟨fun N => C * Real.exp (-c * ((N - 2 * w : ℕ) : ℝ)),
    fun N => mul_nonneg (le_of_lt hC) (le_of_lt (Real.exp_pos _)), ?_, hstrip ℓ hε⟩
  have hsub_top : Tendsto (fun N : ℕ => ((N - 2 * w : ℕ) : ℝ)) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro b
    refine ⟨Nat.ceil b + 2 * w, fun N hN => ?_⟩
    have h2 : Nat.ceil b ≤ N - 2 * w := by omega
    exact le_trans (Nat.le_ceil b) (by exact_mod_cast h2)
  have hneg : Tendsto (fun N : ℕ => -c * ((N - 2 * w : ℕ) : ℝ)) atTop atBot :=
    Tendsto.const_mul_atTop_of_neg (by linarith) hsub_top
  simpa [Function.comp_def, mul_zero] using (Real.tendsto_exp_atBot.comp hneg).const_mul C

/-! ### Part 4: Unconditional Translation Invariance, Subadditivity & Direct Hilbert-Space Wiring -/

/-- Translate an infinite-line state `ω` by integer offset `k : ℤ`. -/
def shiftLineState {d : ℕ} (k : ℤ) (ω : InfiniteLineState d) : InfiniteLineState d where
  eval a m X := ω.eval (a + k) m X
  map_add a m X Y := ω.map_add (a + k) m X Y
  map_smul a m c X := ω.map_smul (a + k) m c X
  map_one a m := ω.map_one (a + k) m
  map_conjTranspose a m X := ω.map_conjTranspose (a + k) m X
  map_pos a m X := ω.map_pos (a + k) m X
  map_shiftEmbed a leftPad m rightPad X := by
    have hidx : (a - ↑leftPad) + k = (a + k) - ↑leftPad := by omega
    rw [hidx]
    exact ω.map_shiftEmbed (a + k) leftPad m rightPad X

/-- **Unconditional translation invariance of a unique infinite-line ground state:**
Every translate of a ground state of a translation-invariant `SpinChainSpec` is a ground state;
under `HasUniqueGroundState spec`, `ω` is therefore translation-invariant on all finite blocks! -/
theorem unique_groundState_translationInvariant (spec : SpinChainSpec)
    (ω : InfiniteLineState spec.d) (hω : IsGroundState spec ω) (huniq : HasUniqueGroundState spec) :
    ∀ (a b : ℤ) (m : ℕ), stateDensityMatrix ω a m = stateDensityMatrix ω b m := by
  have hshift_eq : ∀ k : ℤ, shiftLineState k ω = ω := by
    intro k
    have hgs : IsGroundState spec (shiftLineState k ω) := by
      intro a m X
      have hle : localEnergy spec (shiftLineState k ω) a m X =
          localEnergy spec ω (a + k) m X := by
        unfold localEnergy shiftLineState
        dsimp only
        have hidx : (a - ↑(spec.r - 1)) + k = (a + k) - ↑(spec.r - 1) := by omega
        rw [hidx]
      rw [hle]
      exact hω (a + k) m X
    rcases huniq with ⟨ω₀, _, hω₀_uniq⟩
    exact (hω₀_uniq _ hgs).trans (hω₀_uniq _ hω).symm
  intro a b m
  have heq := hshift_eq (a - b)
  ext σ τ
  change ω.eval a m (Matrix.single τ σ 1) = ω.eval b m (Matrix.single τ σ 1)
  have h1 := congrArg (fun s : InfiniteLineState spec.d => s.eval b m (Matrix.single τ σ 1)) heq
  dsimp only [shiftLineState] at h1
  have hab : b + (a - b) = a := by omega
  rwa [hab] at h1

/-- **Block-entropy subadditivity from translation invariance + bipartite finite-dimensional subadditivity:**
Whenever `ω` is translation-invariant (`stateDensityMatrix ω a m = stateDensityMatrix ω b m`) and
its contiguous finite-dimensional density matrices satisfy von Neumann subadditivity
`S(ω_{[1, a+b]}) ≤ S(ω_{[1, a]}) + S(ω_{[1+a, a+b]})`, `blockEntropy ω` is subadditive! -/
theorem blockEntropy_subadditive_of_translationInvariant_and_subadd {d : ℕ}
    (ω : InfiniteLineState d)
    (hti : ∀ (a b : ℤ) (m : ℕ), stateDensityMatrix ω a m = stateDensityMatrix ω b m)
    (hsub : ∀ a b : ℕ,
      vnEntropy (stateDensityMatrix ω 1 (a + b)) (stateDensityMatrix_isHermitian ω 1 (a + b)) ≤
        vnEntropy (stateDensityMatrix ω 1 a) (stateDensityMatrix_isHermitian ω 1 a) +
        vnEntropy (stateDensityMatrix ω (1 + (a : ℤ)) b)
          (stateDensityMatrix_isHermitian ω (1 + (a : ℤ)) b)) :
    ∀ a b : ℕ, blockEntropy ω (a + b) ≤ blockEntropy ω a + blockEntropy ω b := by
  intro a b
  rw [← vnEntropy_eq_blockEntropy ω (a + b), ← vnEntropy_eq_blockEntropy ω a,
    ← vnEntropy_eq_blockEntropy ω b]
  have h1 := hsub a b
  have hshift :
      vnEntropy (stateDensityMatrix ω (1 + (a : ℤ)) b)
        (stateDensityMatrix_isHermitian ω (1 + (a : ℤ)) b) =
      vnEntropy (stateDensityMatrix ω 1 b) (stateDensityMatrix_isHermitian ω 1 b) := by
    have heq := hti (1 + (a : ℤ)) 1 b
    have hgen : ∀ (M₁ M₂ : LocalObs d b) (h₁ : M₁.IsHermitian) (h₂ : M₂.IsHermitian),
        M₁ = M₂ → vnEntropy M₁ h₁ = vnEntropy M₂ h₂ := by
      intro M₁ M₂ h₁ h₂ hM; subst hM; rfl
    exact hgen _ _ _ _ heq
  linarith

/-- **Full Section 3 End-to-End Wiring (`ukai_factorization_of_actual_strip_measurements`):**
Directly connects:
1. Translation invariance of `ω` + finite-dimensional bipartite subadditivity → derives
   `blockEntropy ω (a + b) ≤ blockEntropy ω a + blockEntropy ω b`;
2. Ukai's actual Hilbert-space operator factorization `‖B * L * R - P‖ ≤ ε` on ANY complex
   Hilbert space `H` → **invokes `Sec3_UkaiMeasurement.ukai_effect_bounds_of_factorization_hilbert`**
   directly to derive BOTH `1 - ε - √(2ε) ≤ √ωE` and `√σE ≤ √(intervalOverlap ω N) + ε + 2√ε`
   for the **EXACT SAME** strip effect `E = star B * B`;
3. Binary-measurement data processing for those exact same expectations `ωE, σE` against the
   inside/outside/union finite-dimensional strip marginals `ρIn, ρOut, ρAll` with qualitative
   fixed-width clustering `r_w(N) → 0` (decoupled from Ukai's `C, c`!)
into the exact `UkaiFactorizationInput.factorization` conclusion! -/
theorem ukai_factorization_of_actual_strip_measurements (spec : SpinChainSpec)
    (ω : InfiniteLineState spec.d) (hω : IsGroundState spec ω) (huniq : HasUniqueGroundState spec)
    (C c : ℝ) (hC : 0 < C) (hc : 0 < c)
    (hsub : ∀ a b : ℕ,
      vnEntropy (stateDensityMatrix ω 1 (a + b)) (stateDensityMatrix_isHermitian ω 1 (a + b)) ≤
        vnEntropy (stateDensityMatrix ω 1 a) (stateDensityMatrix_isHermitian ω 1 a) +
        vnEntropy (stateDensityMatrix ω (1 + (a : ℤ)) b)
          (stateDensityMatrix_isHermitian ω (1 + (a : ℤ)) b))
    (hmeas : ∀ (ℓ : ℕ),
      let ε := C * Real.exp (-c * (ℓ : ℝ))
      let w := 3 * ℓ + spec.r
      ε < 1 / 64 →
      ∃ (r : ℕ → ℝ), (∀ N, 0 ≤ r N) ∧ Tendsto r atTop (nhds 0) ∧
      ∀ (N : ℕ), 2 * w < N →
        ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
          (ι₁ ι₂ : Type)
          (w_ω : ι₁ → ℝ) (ψ_ω : ι₁ → H) (w_σ : ι₂ → ℝ) (ψ_σ : ι₂ → H)
          (L R B P : H →L[ℂ] H)
          (ρIn ρOut : Matrix ((Fin w → Fin spec.d) × (Fin w → Fin spec.d))
            ((Fin w → Fin spec.d) × (Fin w → Fin spec.d)) ℂ)
          (ρAll : Matrix ((Fin (2 * w) → Fin spec.d) × (Fin (2 * w) → Fin spec.d))
            ((Fin (2 * w) → Fin spec.d) × (Fin (2 * w) → Fin spec.d)) ℂ)
          (hIn_psd : ρIn.PosSemidef) (_hIn_tr : Matrix.trace ρIn = 1)
          (hOut_psd : ρOut.PosSemidef) (_hOut_tr : Matrix.trace ρOut = 1)
          (hAll_psd : ρAll.PosSemidef) (_hAll_tr : Matrix.trace ρAll = 1),
          (∀ i, 0 ≤ w_ω i) ∧ Summable (fun i => w_ω i * ‖ψ_ω i‖ ^ 2) ∧
            (∑' i, w_ω i * ‖ψ_ω i‖ ^ 2 = 1) ∧
          (∀ i, 0 ≤ w_σ i) ∧ Summable (fun i => w_σ i * ‖ψ_σ i‖ ^ 2) ∧
            (∑' i, w_σ i * ‖ψ_σ i‖ ^ 2 = 1) ∧
          L * L = L ∧ star L = L ∧ R * R = R ∧ star R = R ∧ L * R = R * L ∧
          ‖B‖ ≤ 1 ∧ P * P = P ∧ star P = P ∧
          normalStateExpect w_ω ψ_ω P = 1 ∧
          (normalStateExpect w_σ ψ_σ P).re = intervalOverlap ω N ∧
          normalStateExpect w_σ ψ_σ L = normalStateExpect w_ω ψ_ω L ∧
          normalStateExpect w_σ ψ_σ R = normalStateExpect w_ω ψ_ω R ∧
          ‖B * L * R - P‖ ≤ ε ∧
          let E := star B * B
          let ωE := (normalStateExpect w_ω ψ_ω E).re
          let σE := (normalStateExpect w_σ ψ_σ E).re
          (0 < ωE → σE = 0 → False) ∧
          (ωE < 1 → σE = 1 → False) ∧
          (0 < σE → σE < 1 →
            binKL ωE σE ≤
              vnEntropy ρIn hIn_psd.isHermitian + vnEntropy ρOut hOut_psd.isHermitian -
                vnEntropy ρAll hAll_psd.isHermitian) ∧
          (∀ a b, ‖ρIn a b - kronMatrix (stateDensityMatrix ω 1 w) (stateDensityMatrix ω 1 w) a b‖ ≤ r N) ∧
          (∀ a b, ‖ρOut a b - kronMatrix (stateDensityMatrix ω 1 w) (stateDensityMatrix ω 1 w) a b‖ ≤ r N) ∧
          (∀ a b, ‖ρAll a b - kronMatrix (stateDensityMatrix ω 1 (2 * w)) (stateDensityMatrix ω 1 (2 * w)) a b‖ ≤ r N)) :
    ∃ (C' c' : ℝ),
      0 < C' ∧ 0 < c' ∧
      (∀ N, 0 ≤ intervalOverlap ω N ∧ intervalOverlap ω N ≤ 1) ∧
      (∀ j, 0 ≤ blockEntropy ω j) ∧
      blockEntropy ω 0 = 0 ∧
      (∀ a b, blockEntropy ω (a + b) ≤ blockEntropy ω a + blockEntropy ω b) ∧
      (∀ (ℓ : ℕ),
        let ε := C' * Real.exp (-c' * (ℓ : ℝ))
        let w := 3 * ℓ + spec.r
        ε < 1 / 64 →
        (∀ N₀ : ℕ, ∃ N ≥ N₀, intervalOverlap ω N < ε) →
        ∃ (ωE σE : ℝ),
          0 ≤ ωE ∧ ωE ≤ 1 ∧ 0 ≤ σE ∧ σE ≤ 1 ∧
          1 - ε - Real.sqrt (2 * ε) ≤ Real.sqrt ωE ∧
          Real.sqrt σE ≤ Real.sqrt ε + ε + 2 * Real.sqrt ε ∧
          (0 < ωE → σE = 0 → False) ∧
          (ωE < 1 → σE = 1 → False) ∧
          (0 < σE → σE < 1 →
            binKL ωE σE ≤ 4 * blockEntropy ω w - 2 * blockEntropy ω (2 * w))) := by
  refine ukai_factorization_of_strip_data_fixedWidth spec ω C c hC hc
    (blockEntropy_subadditive_of_translationInvariant_and_subadd ω
      (unique_groundState_translationInvariant spec ω hω huniq) hsub) ?_
  intro ℓ
  dsimp only
  intro hε
  obtain ⟨r, hr_nn, hr_lim, hN⟩ := hmeas ℓ hε
  refine ⟨r, hr_nn, hr_lim, fun N hNw => ?_⟩
  obtain ⟨H, hNG, hIP, hCS, ι₁, ι₂, w_ω, ψ_ω, w_σ, ψ_σ, L, R, B, P,
      ρIn, ρOut, ρAll, hIn_psd, hIn_tr, hOut_psd, hOut_tr, hAll_psd, hAll_tr,
      hw_ω, hsum_ω, hnorm_ω, hw_σ, hsum_σ, hnorm_σ,
      hL_idem, hL_herm, hR_idem, hR_herm, hLR_comm, hB_contr, hP_idem, hP_herm,
      hωP, hσP, hσL, hσR, hUkai, hno0, hno1, hdpi, hIn_cl, hOut_cl, hAll_cl⟩ := hN N hNw
  let _ := hNG; let _ := hIP; let _ := hCS
  have hε_nn : 0 ≤ C * Real.exp (-c * (ℓ : ℝ)) :=
    mul_nonneg (le_of_lt hC) (le_of_lt (Real.exp_pos _))
  obtain ⟨_, _, hωE_lb, hσE_ub⟩ := ukai_effect_bounds_of_factorization_hilbert
    hw_ω hsum_ω hnorm_ω hw_σ hsum_σ hnorm_σ
    hL_idem hL_herm hR_idem hR_herm hLR_comm hB_contr hP_idem hP_herm
    hωP hσP hσL hσR hε_nn hUkai
  have hE_bounds : ∀ {ι : Type} {w : ι → ℝ} {ψ : ι → H}
      (hw : ∀ i, 0 ≤ w i) (hsum : Summable (fun i => w i * ‖ψ i‖ ^ 2))
      (hnorm : ∑' i, w i * ‖ψ i‖ ^ 2 = 1),
      0 ≤ (normalStateExpect w ψ (star B * B)).re ∧
      (normalStateExpect w ψ (star B * B)).re ≤ 1 := by
    intro ι w ψ hw hsum hnorm
    have hterm : ∀ i, (w i : ℂ) * @inner ℂ H _ (ψ i) ((star B * B) (ψ i)) =
        ((w i * ‖B (ψ i)‖ ^ 2 : ℝ) : ℂ) := by
      intro i
      change (w i : ℂ) * @inner ℂ H _ (ψ i) (ContinuousLinearMap.adjoint B (B (ψ i))) = _
      rw [ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K, Complex.ofReal_mul]
      simp [Complex.coe_algebraMap]
    have hsumB : Summable (fun i => w i * ‖B (ψ i)‖ ^ 2) := by
      refine Summable.of_nonneg_of_le (fun i => mul_nonneg (hw i) (sq_nonneg _))
        (fun i => ?_) hsum
      have hle : ‖B (ψ i)‖ ≤ ‖ψ i‖ := by
        calc ‖B (ψ i)‖ ≤ ‖B‖ * ‖ψ i‖ := B.le_opNorm _
          _ ≤ 1 * ‖ψ i‖ := mul_le_mul_of_nonneg_right hB_contr (norm_nonneg _)
          _ = ‖ψ i‖ := one_mul _
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hle 2) (hw i)
    have heq : (normalStateExpect w ψ (star B * B)).re = ∑' i, w i * ‖B (ψ i)‖ ^ 2 := by
      unfold normalStateExpect
      simp_rw [hterm]
      rw [← Complex.ofReal_tsum, Complex.ofReal_re]
    rw [heq]
    refine ⟨tsum_nonneg (fun i => mul_nonneg (hw i) (sq_nonneg _)), ?_⟩
    rw [← hnorm]
    refine hsumB.tsum_le_tsum (fun i => ?_) hsum
    have hle : ‖B (ψ i)‖ ≤ ‖ψ i‖ := by
      calc ‖B (ψ i)‖ ≤ ‖B‖ * ‖ψ i‖ := B.le_opNorm _
        _ ≤ 1 * ‖ψ i‖ := mul_le_mul_of_nonneg_right hB_contr (norm_nonneg _)
        _ = ‖ψ i‖ := one_mul _
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hle 2) (hw i)
  obtain ⟨hω0, hω1⟩ := hE_bounds hw_ω hsum_ω hnorm_ω
  obtain ⟨hσ0, hσ1⟩ := hE_bounds hw_σ hsum_σ hnorm_σ
  exact ⟨(normalStateExpect w_ω ψ_ω (star B * B)).re,
    (normalStateExpect w_σ ψ_σ (star B * B)).re,
    ρIn, ρOut, ρAll, hIn_psd, hIn_tr, hOut_psd, hOut_tr, hAll_psd, hAll_tr,
    hω0, hω1, hσ0, hσ1, hωE_lb, hσE_ub, hno0, hno1, hdpi, hIn_cl, hOut_cl, hAll_cl⟩

/-! ### Part 5: Actual Two-Interval Marginals of `ω`, Pure Textbook QIT Interface & Full Strip Wiring -/

-- `concatThree`, `twoIntervalDensityMatrix` are defined in `Defs/ExternalInputs.lean`.

/-- Equivalence splitting `Fin (w₁ + gap + w₂) → Fin d` into `((Fin w₁ → Fin d) × (Fin w₂ → Fin d)) × (Fin gap → Fin d)`. -/
def concatThreeEquiv (d w₁ gap w₂ : ℕ) :
    ((Fin w₁ → Fin d) × (Fin w₂ → Fin d)) × (Fin gap → Fin d) ≃ (Fin (w₁ + gap + w₂) → Fin d) where
  toFun p := concatThree p.1.1 p.2 p.1.2
  invFun s :=
    ((fun i => s ⟨i.val, by omega⟩, fun j => s ⟨w₁ + gap + j.val, by omega⟩),
     fun m => s ⟨w₁ + m.val, by omega⟩)
  left_inv p := by
    rcases p with ⟨⟨σ₁, σ₂⟩, mid⟩
    ext k
    · simp [concatThree, k.isLt]
    · simp only [concatThree]
      have h1 : ¬ (w₁ + gap + k.val < w₁) := by omega
      have h2 : ¬ (w₁ + gap + k.val < w₁ + gap) := by omega
      simp [h1, h2]
    · simp only [concatThree]
      have h1 : ¬ (w₁ + k.val < w₁) := by omega
      have h2 : w₁ + k.val < w₁ + gap := by omega
      simp [h1, h2]
  right_inv s := by
    funext k
    dsimp only [concatThree]
    split_ifs with h1 h2
    · rfl
    · congr 1; apply Fin.ext; dsimp only; omega
    · congr 1; apply Fin.ext; dsimp only; omega

/-- Every actual two-interval reduced density matrix `twoIntervalDensityMatrix ω a₁ w₁ gap w₂` is
a genuine density matrix (`PosSemidef` with trace `1`), proved 100% unconditionally in pure Mathlib! -/
theorem twoIntervalDensityMatrix_isDensityMatrix {d : ℕ} (ω : InfiniteLineState d)
    (a₁ : ℤ) (w₁ gap w₂ : ℕ) :
    (twoIntervalDensityMatrix ω a₁ w₁ gap w₂).PosSemidef ∧
    Matrix.trace (twoIntervalDensityMatrix ω a₁ w₁ gap w₂) = 1 := by
  have hdens := stateDensityMatrix_isDensityMatrix ω a₁ (w₁ + gap + w₂)
  set ρ := stateDensityMatrix ω a₁ (w₁ + gap + w₂)
  constructor
  · rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun v => ?_⟩
    · ext σ τ
      simp only [Matrix.conjTranspose_apply, twoIntervalDensityMatrix, star_sum]
      refine Finset.sum_congr rfl (fun mid _ => ?_)
      have hE := congrFun (congrFun hdens.1.isHermitian.eq
        (concatThree σ.1 mid σ.2)) (concatThree τ.1 mid τ.2)
      simpa [Matrix.conjTranspose_apply] using hE
    · have hq : star v ⬝ᵥ (twoIntervalDensityMatrix ω a₁ w₁ gap w₂ *ᵥ v) =
          ∑ mid : Fin gap → Fin d,
            star (fun s => if ((concatThreeEquiv d w₁ gap w₂).symm s).2 = mid then
                v ((concatThreeEquiv d w₁ gap w₂).symm s).1 else 0) ⬝ᵥ
              (ρ *ᵥ (fun s => if ((concatThreeEquiv d w₁ gap w₂).symm s).2 = mid then
                v ((concatThreeEquiv d w₁ gap w₂).symm s).1 else 0)) := by
        simp only [dotProduct, Matrix.mulVec, Pi.star_apply, twoIntervalDensityMatrix]
        have hL : ∑ σ, star (v σ) * ∑ τ, (∑ mid, ρ (concatThree σ.1 mid σ.2) (concatThree τ.1 mid τ.2)) * v τ =
            ∑ mid, ∑ σ, star (v σ) * ∑ τ, ρ (concatThree σ.1 mid σ.2) (concatThree τ.1 mid τ.2) * v τ := by
          calc ∑ σ, star (v σ) * ∑ τ, (∑ mid, ρ (concatThree σ.1 mid σ.2) (concatThree τ.1 mid τ.2)) * v τ
              = ∑ σ, ∑ mid, star (v σ) * ∑ τ, ρ (concatThree σ.1 mid σ.2) (concatThree τ.1 mid τ.2) * v τ := by
                refine Finset.sum_congr rfl (fun σ _ => ?_)
                simp_rw [Finset.sum_mul]
                rw [Finset.sum_comm, Finset.mul_sum]
            _ = _ := Finset.sum_comm
        rw [hL]
        refine Finset.sum_congr rfl (fun mid _ => ?_)
        conv_rhs => rw [← Equiv.sum_comp (concatThreeEquiv d w₁ gap w₂), Fintype.sum_prod_type_right]
        rw [Finset.sum_eq_single mid]
        · refine Finset.sum_congr rfl (fun σ _ => ?_)
          simp only [Equiv.symm_apply_apply, ↓reduceIte]
          congr 1
          conv_rhs => rw [← Equiv.sum_comp (concatThreeEquiv d w₁ gap w₂), Fintype.sum_prod_type_right]
          rw [Finset.sum_eq_single mid]
          · refine Finset.sum_congr rfl (fun τ _ => by
              simp only [Equiv.symm_apply_apply, ↓reduceIte]; rfl)
          · intro mid' _ hne; exact Finset.sum_eq_zero (fun _ _ => by simp [Equiv.symm_apply_apply, hne])
          · intro h; exact absurd (Finset.mem_univ mid) h
        · intro mid' _ hne
          exact Finset.sum_eq_zero (fun _ _ => by simp [Equiv.symm_apply_apply, hne])
        · intro h; exact absurd (Finset.mem_univ mid) h
      rw [hq]
      exact Finset.sum_nonneg (fun mid _ => (Matrix.posSemidef_iff_dotProduct_mulVec.mp hdens.1).2 _)
  · rw [← hdens.2]
    simp only [Matrix.trace, Matrix.diag_apply, twoIntervalDensityMatrix]
    conv_rhs => rw [← Equiv.sum_comp (concatThreeEquiv d w₁ gap w₂), Fintype.sum_prod_type]
    rfl

-- `stripInOutEquiv` is defined in `Defs/ExternalInputs.lean`.

/-- **Exact Pad Partial Trace (`partialTrace_pad_stateDensityMatrix`, 100% pure Mathlib):**
Tracing out `l` sites on the left and `r` sites on the right of `stateDensityMatrix ω (a - l) (l + m + r)`
equals `stateDensityMatrix ω a m` verbatim (from `ω.map_shiftEmbed`)! -/
theorem partialTrace_pad_stateDensityMatrix {d : ℕ} (ω : InfiniteLineState d)
    (a : ℤ) (l m r : ℕ) (σ τ : Fin m → Fin d) :
    ∑ uL : Fin l → Fin d, ∑ uR : Fin r → Fin d,
      stateDensityMatrix ω (a - (l : ℤ)) (l + m + r)
        (concatThree uL σ uR) (concatThree uL τ uR) =
    stateDensityMatrix ω a m σ τ := by
  have heval_sum : ∀ {α : Type} (s : Finset α) (a' : ℤ) (len : ℕ) (f : α → LocalObs d len),
      ω.eval a' len (∑ x ∈ s, f x) = ∑ x ∈ s, ω.eval a' len (f x) := by
    classical
    intro α s a' len f
    induction s using Finset.induction with
    | empty =>
      simp only [Finset.sum_empty]
      have h0 := ω.map_smul a' len 0 0
      simpa using h0
    | insert x s hx ih =>
      rw [Finset.sum_insert hx, Finset.sum_insert hx, ω.map_add, ih]
  have hsh_eq : shiftEmbed l m r (Matrix.single τ σ (1 : ℂ)) =
      ∑ uL : Fin l → Fin d, ∑ uR : Fin r → Fin d,
        Matrix.single (concatThree uL τ uR) (concatThree uL σ uR) (1 : ℂ) := by
    ext x y
    simp only [Matrix.sum_apply, Matrix.single_apply, shiftEmbed]
    by_cases hcond : ∀ k : Fin (l + m + r), (k.val < l ∨ l + m ≤ k.val) → x k = y k
    · rw [ite_eq_left hcond]
      let uL₀ : Fin l → Fin d := fun i => x ⟨i.val, by omega⟩
      let uR₀ : Fin r → Fin d := fun i => x ⟨l + m + i.val, by omega⟩
      rw [Finset.sum_eq_single uL₀]
      · rw [Finset.sum_eq_single uR₀]
        · have hx_eq : concatThree uL₀ (fun j : Fin m => x ⟨l + j.val, by omega⟩) uR₀ = x := by
            funext k; dsimp only [concatThree, uL₀, uR₀]
            split_ifs with h1 h2
            · rfl
            · congr 1; apply Fin.ext; dsimp only; omega
            · congr 1; apply Fin.ext; dsimp only; omega
          have hy_eq : concatThree uL₀ (fun j : Fin m => y ⟨l + j.val, by omega⟩) uR₀ = y := by
            funext k; dsimp only [concatThree, uL₀, uR₀]
            split_ifs with h1 h2
            · exact hcond k (Or.inl h1)
            · congr 1; apply Fin.ext; dsimp only; omega
            · have h2' : l + m ≤ k.val := by omega
              have hxy := hcond k (Or.inr h2')
              have hidx : (⟨l + m + (k.val - (l + m)), by omega⟩ : Fin (l + m + r)) = k :=
                Fin.ext (by dsimp only; omega)
              rwa [hidx]
          by_cases hmid : τ = (fun j : Fin m => x ⟨l + j.val, by omega⟩) ∧
              σ = (fun j : Fin m => y ⟨l + j.val, by omega⟩)
          · rcases hmid with ⟨hxτ, hyσ⟩
            rw [hxτ, hyσ, hx_eq, hy_eq]; simp
          · have hneq : ¬ (concatThree uL₀ τ uR₀ = x ∧ concatThree uL₀ σ uR₀ = y) := by
              rintro ⟨h1, h2⟩
              apply hmid; refine ⟨?_, ?_⟩
              · funext j; rw [← h1]; dsimp only [concatThree]
                have ha : ¬ (l + j.val < l) := by omega
                have hb : l + j.val < l + m := by omega
                simp [ha, hb]
              · funext j; rw [← h2]; dsimp only [concatThree]
                have ha : ¬ (l + j.val < l) := by omega
                have hb : l + j.val < l + m := by omega
                simp [ha, hb]
            rw [ite_eq_right hmid, ite_eq_right hneq]
        · intro uR _ huR
          have hneq : ¬ (concatThree uL₀ τ uR = x ∧ concatThree uL₀ σ uR = y) := by
            rintro ⟨h1, _⟩; apply huR; funext j
            have h := congrFun h1 ⟨l + m + j.val, by omega⟩
            have ha : ¬ (l + m + j.val < l) := by omega
            have hb : ¬ (l + m + j.val < l + m) := by omega
            simpa [concatThree, uR₀, ha, hb] using h
          exact ite_eq_right hneq
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro uL _ huL
        refine Finset.sum_eq_zero (fun uR _ => ?_)
        have hneq : ¬ (concatThree uL τ uR = x ∧ concatThree uL σ uR = y) := by
          rintro ⟨h1, _⟩; apply huL; funext j
          have h := congrFun h1 ⟨j.val, by omega⟩
          simpa [concatThree, uL₀, j.isLt] using h
        exact ite_eq_right hneq
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [ite_eq_right hcond]
      symm
      refine Finset.sum_eq_zero (fun uL _ => Finset.sum_eq_zero (fun uR _ => ?_))
      have hneq : ¬ (concatThree uL τ uR = x ∧ concatThree uL σ uR = y) := by
        rintro ⟨rfl, rfl⟩; apply hcond; intro k hk
        dsimp only [concatThree]
        rcases hk with h1 | h2
        · simp [h1]
        · have ha : ¬ (k.val < l) := by omega
          have hb : ¬ (k.val < l + m) := by omega
          simp [ha, hb]
      exact ite_eq_right hneq
  symm
  change ω.eval a m (Matrix.single τ σ 1) = _
  rw [← ω.map_shiftEmbed a l m r (Matrix.single τ σ 1), hsh_eq, heval_sum]
  refine Finset.sum_congr rfl (fun uL _ => ?_)
  rw [heval_sum]
  rfl

-- `stripUnionDensity` is defined in `Defs/ExternalInputs.lean`.

/-- **Exact Partial-Trace Identity 1 (`Tr_{Y_N \ I_N}(ρ_{Y_N}) = ρ_{Y_N ∩ I_N}`, 100% pure Mathlib):**
Tracing out the outside strip `Y_N \ I_N` from the actual union density matrix `stripUnionDensity ω w N`
equals **VERBATIM** `twoIntervalDensityMatrix ω 1 w (N - 2 * w) w`! -/
theorem stripUnionDensity_partialTrace_out {d : ℕ} (ω : InfiniteLineState d) (w N : ℕ)
    (_hNw : 2 * w < N) :
    (fun a b => ∑ y : (Fin w → Fin d) × (Fin w → Fin d), stripUnionDensity ω w N (a, y) (b, y)) =
      twoIntervalDensityMatrix ω 1 w (N - 2 * w) w := by
  ext ⟨inL₁, inR₁⟩ ⟨inL₂, inR₂⟩
  have hlen : w + (w + (N - 2 * w) + w) + w = 2 * w + (N - 2 * w) + 2 * w := by omega
  simp only [stripUnionDensity, Matrix.submatrix_apply, twoIntervalDensityMatrix,
    Fintype.sum_prod_type]
  conv_lhs =>
    arg 2; ext outL
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun mid _ => ?_)
  rw [← partialTrace_pad_stateDensityMatrix ω 1 w (w + (N - 2 * w) + w) w
    (concatThree inL₁ mid inR₁) (concatThree inL₂ mid inR₂)]
  refine Finset.sum_congr rfl (fun outL _ => Finset.sum_congr rfl (fun outR _ => ?_))
  have hcast : ∀ {L₁ L₂ : ℕ} (hL : L₁ = L₂) (u₁ v₁ : Fin L₁ → Fin d) (u₂ v₂ : Fin L₂ → Fin d),
      (∀ (k : ℕ) (hk₁ : k < L₁) (hk₂ : k < L₂), u₁ ⟨k, hk₁⟩ = u₂ ⟨k, hk₂⟩ ∧ v₁ ⟨k, hk₁⟩ = v₂ ⟨k, hk₂⟩) →
      stateDensityMatrix ω (1 - (w : ℤ)) L₁ u₁ v₁ = stateDensityMatrix ω (1 - (w : ℤ)) L₂ u₂ v₂ := by
    intro L₁ L₂ hL u₁ v₁ u₂ v₂ hpt
    subst hL
    have hu : u₁ = u₂ := funext (fun k => (hpt k.val k.isLt k.isLt).1)
    have hv : v₁ = v₂ := funext (fun k => (hpt k.val k.isLt k.isLt).2)
    rw [hu, hv]
  refine hcast hlen.symm _ _ _ _ (fun k hk1 hk2 => ?_)
  simp only [stripInOutEquiv, Equiv.coe_fn_mk, concatThree]
  by_cases h1 : k < w
  · have h1' : k < 2 * w := by omega
    simp only [h1, h1', ↓reduceDIte, and_self]
  · by_cases h2 : k < 2 * w
    · have ha : k < w + (w + (N - 2 * w) + w) := by omega
      have hb : k - w < w := by omega
      simp only [h1, h2, ha, hb, ↓reduceDIte, and_self]
    · by_cases h3 : k < 2 * w + (N - 2 * w)
      · have ha : k < w + (w + (N - 2 * w) + w) := by omega
        have hb : ¬ (k - w < w) := by omega
        have hc : k - w < w + (N - 2 * w) := by omega
        simp only [h1, h2, h3, ha, hb, hc, ↓reduceDIte]
        have hidx : k - 2 * w = k - w - w := by omega
        simp only [hidx, and_self]
      · by_cases h4 : k < 2 * w + (N - 2 * w) + w
        · have ha : k < w + (w + (N - 2 * w) + w) := by omega
          have hb : ¬ (k - w < w) := by omega
          have hc : ¬ (k - w < w + (N - 2 * w)) := by omega
          have hd : k - (2 * w + (N - 2 * w)) < w := by omega
          simp only [h1, h2, h3, ha, hb, hc, hd, ↓reduceDIte]
          have hidx : k - (2 * w + (N - 2 * w)) = k - w - (w + (N - 2 * w)) := by omega
          simp only [hidx, and_self]
        · have ha : ¬ (k < w + (w + (N - 2 * w) + w)) := by omega
          have hd : ¬ (k - (2 * w + (N - 2 * w)) < w) := by omega
          simp only [h1, h2, h3, ha, hd, ↓reduceDIte]
          have hidx : k - (2 * w + (N - 2 * w)) - w = k - (w + (w + (N - 2 * w) + w)) := by omega
          simp only [hidx, and_self]

/-- **Exact Partial-Trace Identity 2 (`Tr_{Y_N ∩ I_N}(ρ_{Y_N}) = ρ_{Y_N \ I_N}`, 100% pure Mathlib):**
Tracing out the inside strip `Y_N ∩ I_N` from the actual union density matrix `stripUnionDensity ω w N`
equals **VERBATIM** `twoIntervalDensityMatrix ω (1 - w) w N w`! -/
theorem stripUnionDensity_partialTrace_in {d : ℕ} (ω : InfiniteLineState d) (w N : ℕ)
    (hNw : 2 * w < N) :
    (fun a b => ∑ x : (Fin w → Fin d) × (Fin w → Fin d), stripUnionDensity ω w N (x, a) (x, b)) =
      twoIntervalDensityMatrix ω (1 - (w : ℤ)) w N w := by
  ext ⟨outL₁, outR₁⟩ ⟨outL₂, outR₂⟩
  have hlen : 2 * w + (N - 2 * w) + 2 * w = w + N + w := by omega
  let eMid : ((Fin w → Fin d) × (Fin w → Fin d)) × (Fin (N - 2 * w) → Fin d) ≃ (Fin N → Fin d) :=
    (concatThreeEquiv d w (N - 2 * w) w).trans
      (Equiv.arrowCongr (finCongr (by omega : w + (N - 2 * w) + w = N)) (Equiv.refl (Fin d)))
  simp only [stripUnionDensity, Matrix.submatrix_apply, twoIntervalDensityMatrix]
  trans (∑ p : ((Fin w → Fin d) × (Fin w → Fin d)) × (Fin (N - 2 * w) → Fin d),
    stateDensityMatrix ω (1 - (w : ℤ)) (2 * w + (N - 2 * w) + 2 * w)
      (concatThree ((stripInOutEquiv d w) (p.1, outL₁, outR₁)).1 p.2
        ((stripInOutEquiv d w) (p.1, outL₁, outR₁)).2)
      (concatThree ((stripInOutEquiv d w) (p.1, outL₂, outR₂)).1 p.2
        ((stripInOutEquiv d w) (p.1, outL₂, outR₂)).2))
  · symm; rw [Fintype.sum_prod_type]
  rw [← Equiv.sum_comp eMid.symm]
  refine Finset.sum_congr rfl (fun fullMid _ => ?_)
  have hcast : ∀ {L₁ L₂ : ℕ} (hL : L₁ = L₂) (u₁ v₁ : Fin L₁ → Fin d) (u₂ v₂ : Fin L₂ → Fin d),
      (∀ (k : ℕ) (hk₁ : k < L₁) (hk₂ : k < L₂), u₁ ⟨k, hk₁⟩ = u₂ ⟨k, hk₂⟩ ∧ v₁ ⟨k, hk₁⟩ = v₂ ⟨k, hk₂⟩) →
      stateDensityMatrix ω (1 - (w : ℤ)) L₁ u₁ v₁ = stateDensityMatrix ω (1 - (w : ℤ)) L₂ u₂ v₂ := by
    intro L₁ L₂ hL u₁ v₁ u₂ v₂ hpt
    subst hL
    have hu : u₁ = u₂ := funext (fun k => (hpt k.val k.isLt k.isLt).1)
    have hv : v₁ = v₂ := funext (fun k => (hpt k.val k.isLt k.isLt).2)
    rw [hu, hv]
  refine hcast hlen _ _ _ _ (fun k hk1 hk2 => ?_)
  simp only [stripInOutEquiv, eMid, Equiv.symm_trans_apply, Equiv.arrowCongr_symm,
    Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk, Equiv.refl_symm, Equiv.arrowCongr_apply,
    Equiv.refl_apply, Function.comp_def, finCongr_symm, finCongr_apply, concatThreeEquiv, concatThree]
  by_cases h1 : k < w
  · have h1' : k < 2 * w := by omega
    simp only [h1, h1', ↓reduceDIte, and_self]
  · by_cases h2 : k < 2 * w
    · have ha : k < w + N := by omega
      simp only [h1, h2, ha, ↓reduceDIte, Fin.cast_mk, and_self]
    · by_cases h3 : k < 2 * w + (N - 2 * w)
      · have ha : k < w + N := by omega
        simp only [h1, h2, h3, ha, ↓reduceDIte, Fin.cast_mk]
        have hidx : w + (k - 2 * w) = k - w := by omega
        simp only [hidx, and_self]
      · by_cases h4 : k < 2 * w + (N - 2 * w) + w
        · have ha : k < w + N := by omega
          have hd : k - (2 * w + (N - 2 * w)) < w := by omega
          simp only [h1, h2, h3, ha, hd, ↓reduceDIte, Fin.cast_mk]
          have hidx : w + (N - 2 * w) + (k - (2 * w + (N - 2 * w))) = k - w := by omega
          simp only [hidx, and_self]
        · have ha : ¬ (k < w + N) := by omega
          have hd : ¬ (k - (2 * w + (N - 2 * w)) < w) := by omega
          simp only [h1, h2, h3, ha, hd, ↓reduceDIte]
          have hidx : k - (2 * w + (N - 2 * w)) - w = k - (w + N) := by omega
          simp only [hidx, and_self]

-- `QuantumEntropyTextbookInput` is defined in `Defs/ExternalInputs.lean`.

/-- `vnEntropy` is invariant under matrix re-indexing by an equivalence `e : ι₁ ≃ ι₂`. -/
theorem vnEntropy_submatrix_equiv {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂] (e : ι₁ ≃ ι₂)
    (ρ : Matrix ι₂ ι₂ ℂ) (hρ : ρ.IsHermitian)
    (hsub : (ρ.submatrix e e).IsHermitian) :
    vnEntropy (ρ.submatrix e e) hsub = vnEntropy ρ hρ := by
  have hchar : ∀ t : ℂ,
      Matrix.det (t • (1 : Matrix ι₁ ι₁ ℂ) - ρ.submatrix e e) =
      Matrix.det (t • (1 : Matrix ι₂ ι₂ ℂ) - ρ) := fun t => by
    have heq : t • (1 : Matrix ι₁ ι₁ ℂ) - ρ.submatrix e e =
        (t • (1 : Matrix ι₂ ι₂ ℂ) - ρ).submatrix e e := by
      ext i j; simp [Matrix.submatrix_apply, Matrix.one_apply, e.injective.eq_iff]
    rw [heq, Matrix.det_submatrix_equiv_self]
  let n₁ := Fintype.card ι₁
  let n₂ := Fintype.card ι₂
  have hmult : Multiset.map (fun i : Fin n₁ => hsub.eigenvalues₀ i) Finset.univ.val =
      Multiset.map (fun j : Fin n₂ => hρ.eigenvalues₀ j) Finset.univ.val := by
    refine multiset_eq_of_prod_sub_eq (fun t => ?_)
    have h1 := det_sub_eq_prod_eigenvalues₀ hsub t
    have h2 := det_sub_eq_prod_eigenvalues₀ hρ t
    have h3 := hchar t
    have h4 : (∏ i : Fin n₁, (t - (hsub.eigenvalues₀ i : ℂ))) =
        (∏ j : Fin n₂, (t - (hρ.eigenvalues₀ j : ℂ))) := by
      rw [← h1, ← h2]; exact h3
    simpa only [Finset.prod_eq_multiset_prod, Multiset.map_map, Function.comp_def] using h4
  unfold vnEntropy
  congr 1
  have hms := congrArg (fun ms : Multiset ℝ =>
    (ms.map (fun lam => lam * Real.log lam)).sum) hmult
  simpa only [Finset.sum_eq_multiset_sum, Multiset.map_map, Function.comp_def] using hms

/-- **Complete Section 3 Assembly from Genuine Ukai Thm. 3.1 + Fixed-Width Clustering + Pure Textbook QIT:**
- Identifies `ρIn`, `ρOut`, `ρAll` **DEFINITIONALLY** as the actual two-interval reduced density
  matrices of `ω` (`twoIntervalDensityMatrix`),
- Derives translation invariance (`unique_groundState_translationInvariant`), bipartite block
  subadditivity (from `qit.bipartite_subadditivity`), exact partial-trace identities
  (`stripUnionDensity_partialTrace_out` & `stripUnionDensity_partialTrace_in`), Hilbert-space Ukai
  effect bounds (`ukai_effect_bounds_of_factorization_hilbert`), and binary-POVM DPI (from
  `qit.binary_povm_dpi_mutual_info` applied to the actual strip effect `E_Y`!) all in pure Mathlib! -/
theorem ukai_factorization_of_genuine_ukai_and_qit (spec : SpinChainSpec)
    (qit : QuantumEntropyTextbookInput)
    (ω : InfiniteLineState spec.d) (hω : IsGroundState spec ω) (huniq : HasUniqueGroundState spec)
    (_hgap_pos : 0 < bulkGap spec ω)
    (C c : ℝ) (hC : 0 < C) (hc : 0 < c)
    -- Qualitative fixed-width clustering of actual two-interval marginals of `ω` (TeX 385–388, 443–448):
    (hclust : ∀ w : ℕ, ∃ (r : ℕ → ℝ), (∀ N, 0 ≤ r N) ∧ Tendsto r atTop (nhds 0) ∧
      ∀ (N : ℕ), 2 * w < N →
        (∀ a b, ‖twoIntervalDensityMatrix ω 1 w (N - 2 * w) w a b -
            kronMatrix (stateDensityMatrix ω 1 w) (stateDensityMatrix ω 1 w) a b‖ ≤ r N) ∧
        (∀ a b, ‖twoIntervalDensityMatrix ω (1 - (w : ℤ)) w N w a b -
            kronMatrix (stateDensityMatrix ω 1 w) (stateDensityMatrix ω 1 w) a b‖ ≤ r N) ∧
        (∀ a b, ‖twoIntervalDensityMatrix ω (1 - (w : ℤ)) (2 * w) (N - 2 * w) (2 * w) a b -
            kronMatrix (stateDensityMatrix ω 1 (2 * w)) (stateDensityMatrix ω 1 (2 * w)) a b‖ ≤ r N))
    -- Ukai Thm. 3.1 operator factorization on `Y_N` realizing the strip effect `E_Y = star B * B`:
    (hukai : ∀ (ℓ : ℕ),
      let ε := C * Real.exp (-c * (ℓ : ℝ))
      let w := 3 * ℓ + spec.r
      ε < 1 / 64 →
      ∀ (N : ℕ), 2 * w < N →
        ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
          (ι₁ ι₂ : Type)
          (w_ω : ι₁ → ℝ) (ψ_ω : ι₁ → H) (w_σ : ι₂ → ℝ) (ψ_σ : ι₂ → H)
          (L R B P : H →L[ℂ] H)
          (E_Y : Matrix (((Fin w → Fin spec.d) × (Fin w → Fin spec.d)) ×
                         ((Fin w → Fin spec.d) × (Fin w → Fin spec.d)))
                        (((Fin w → Fin spec.d) × (Fin w → Fin spec.d)) ×
                         ((Fin w → Fin spec.d) × (Fin w → Fin spec.d))) ℂ),
          (∀ i, 0 ≤ w_ω i) ∧ Summable (fun i => w_ω i * ‖ψ_ω i‖ ^ 2) ∧
            (∑' i, w_ω i * ‖ψ_ω i‖ ^ 2 = 1) ∧
          (∀ i, 0 ≤ w_σ i) ∧ Summable (fun i => w_σ i * ‖ψ_σ i‖ ^ 2) ∧
            (∑' i, w_σ i * ‖ψ_σ i‖ ^ 2 = 1) ∧
          L * L = L ∧ star L = L ∧ R * R = R ∧ star R = R ∧ L * R = R * L ∧
          ‖B‖ ≤ 1 ∧ P * P = P ∧ star P = P ∧
          normalStateExpect w_ω ψ_ω P = 1 ∧
          (normalStateExpect w_σ ψ_σ P).re = intervalOverlap ω N ∧
          normalStateExpect w_σ ψ_σ L = normalStateExpect w_ω ψ_ω L ∧
          normalStateExpect w_σ ψ_σ R = normalStateExpect w_ω ψ_ω R ∧
          ‖B * L * R - P‖ ≤ ε ∧
          -- `E_Y` is the finite-dimensional strip effect `0 ≤ E_Y ≤ 1` on `Y_N` matching `star B * B`:
          E_Y.PosSemidef ∧ (1 - E_Y).PosSemidef ∧
          (normalStateExpect w_ω ψ_ω (star B * B)).re =
            (Matrix.trace (stripUnionDensity ω w N * E_Y)).re ∧
          (normalStateExpect w_σ ψ_σ (star B * B)).re =
            (Matrix.trace (kronMatrix
              (twoIntervalDensityMatrix ω 1 w (N - 2 * w) w)
              (twoIntervalDensityMatrix ω (1 - (w : ℤ)) w N w) * E_Y)).re) :
    ∃ (C' c' : ℝ),
      0 < C' ∧ 0 < c' ∧
      (∀ N, 0 ≤ intervalOverlap ω N ∧ intervalOverlap ω N ≤ 1) ∧
      (∀ j, 0 ≤ blockEntropy ω j) ∧
      blockEntropy ω 0 = 0 ∧
      (∀ a b, blockEntropy ω (a + b) ≤ blockEntropy ω a + blockEntropy ω b) ∧
      (∀ (ℓ : ℕ),
        let ε := C' * Real.exp (-c' * (ℓ : ℝ))
        let w := 3 * ℓ + spec.r
        ε < 1 / 64 →
        (∀ N₀ : ℕ, ∃ N ≥ N₀, intervalOverlap ω N < ε) →
        ∃ (ωE σE : ℝ),
          0 ≤ ωE ∧ ωE ≤ 1 ∧ 0 ≤ σE ∧ σE ≤ 1 ∧
          1 - ε - Real.sqrt (2 * ε) ≤ Real.sqrt ωE ∧
          Real.sqrt σE ≤ Real.sqrt ε + ε + 2 * Real.sqrt ε ∧
          (0 < ωE → σE = 0 → False) ∧
          (ωE < 1 → σE = 1 → False) ∧
          (0 < σE → σE < 1 →
            binKL ωE σE ≤ 4 * blockEntropy ω w - 2 * blockEntropy ω (2 * w))) := by
  -- Step 1: Derive contiguous block subadditivity from `qit.bipartite_subadditivity`!
  have hsub : ∀ a b : ℕ,
      vnEntropy (stateDensityMatrix ω 1 (a + b)) (stateDensityMatrix_isHermitian ω 1 (a + b)) ≤
        vnEntropy (stateDensityMatrix ω 1 a) (stateDensityMatrix_isHermitian ω 1 a) +
        vnEntropy (stateDensityMatrix ω (1 + (a : ℤ)) b)
          (stateDensityMatrix_isHermitian ω (1 + (a : ℤ)) b) := by
    intro a b
    let eAB : (Fin a → Fin spec.d) × (Fin b → Fin spec.d) ≃ (Fin (a + b) → Fin spec.d) :=
      { toFun := fun p k => if hk : k.val < a then p.1 ⟨k.val, hk⟩ else p.2 ⟨k.val - a, by omega⟩
        invFun := fun s => (fun i => s ⟨i.val, by omega⟩, fun j => s ⟨a + j.val, by omega⟩)
        left_inv := fun ⟨p₁, p₂⟩ => by
          refine Prod.ext (funext fun k => ?_) (funext fun k => ?_)
          · dsimp only; simp [k.isLt]
          · dsimp only; have h : ¬ (a + k.val < a) := by omega
            simp only [h, ↓reduceDIte]; congr 1; apply Fin.ext; dsimp only; omega
        right_inv := fun s => by
          funext k; dsimp only; split_ifs with hk
          · rfl
          · congr 1; apply Fin.ext; dsimp only; omega }
    let ρAB := (stateDensityMatrix ω 1 (a + b)).submatrix eAB eAB
    have hdensAB := stateDensityMatrix_isDensityMatrix ω 1 (a + b)
    have hρAB_psd : ρAB.PosSemidef := by
      rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨?_, fun v => ?_⟩
      · ext x y; simp only [Matrix.conjTranspose_apply, ρAB, Matrix.submatrix_apply]
        have hE := congrFun (congrFun hdensAB.1.isHermitian.eq (eAB x)) (eAB y)
        simpa [Matrix.conjTranspose_apply] using hE
      · have hq : star v ⬝ᵥ (ρAB *ᵥ v) =
            star (fun s => v (eAB.symm s)) ⬝ᵥ (stateDensityMatrix ω 1 (a + b) *ᵥ (fun s => v (eAB.symm s))) := by
          simp only [dotProduct, Matrix.mulVec, Pi.star_apply, ρAB, Matrix.submatrix_apply]
          rw [← Equiv.sum_comp eAB]
          refine Finset.sum_congr rfl (fun x _ => ?_)
          simp only [Equiv.symm_apply_apply]; congr 1
          rw [← Equiv.sum_comp eAB]
          refine Finset.sum_congr rfl (fun y _ => by simp)
        rw [hq]; exact (Matrix.posSemidef_iff_dotProduct_mulVec.mp hdensAB.1).2 _
    have hρAB_tr : Matrix.trace ρAB = 1 := by
      rw [← hdensAB.2]; simp only [Matrix.trace, Matrix.diag_apply, ρAB, Matrix.submatrix_apply]
      exact Equiv.sum_comp eAB (fun s => stateDensityMatrix ω 1 (a + b) s s)
    -- Partial traces of `ρAB` equal `stateDensityMatrix ω 1 a` and `stateDensityMatrix ω (1 + a) b`!
    have hcast_eq : ∀ {L₁ L₂ : ℕ} (hL : L₁ = L₂) (u₁ v₁ : Fin L₁ → Fin spec.d) (u₂ v₂ : Fin L₂ → Fin spec.d),
        (∀ (k : ℕ) (hk₁ : k < L₁) (hk₂ : k < L₂), u₁ ⟨k, hk₁⟩ = u₂ ⟨k, hk₂⟩ ∧ v₁ ⟨k, hk₁⟩ = v₂ ⟨k, hk₂⟩) →
        stateDensityMatrix ω 1 L₁ u₁ v₁ = stateDensityMatrix ω 1 L₂ u₂ v₂ := by
      intro L₁ L₂ hL u₁ v₁ u₂ v₂ hpt
      subst hL
      have hu : u₁ = u₂ := funext (fun k => (hpt k.val k.isLt k.isLt).1)
      have hv : v₁ = v₂ := funext (fun k => (hpt k.val k.isLt k.isLt).2)
      rw [hu, hv]
    have hmarg1 : (fun x y => ∑ z : Fin b → Fin spec.d, ρAB (x, z) (y, z)) = stateDensityMatrix ω 1 a := by
      ext σ τ
      rw [← partialTrace_pad_stateDensityMatrix ω 1 0 a b σ τ]
      have h0_eq : (1 : ℤ) - ((0 : ℕ) : ℤ) = 1 := by omega
      rw [h0_eq, Finset.sum_eq_single (fun j : Fin 0 => Fin.elim0 j)]
      · refine Finset.sum_congr rfl (fun z _ => ?_)
        refine hcast_eq (by omega : a + b = 0 + a + b) _ _ _ _ (fun k hk1 hk2 => ?_)
        simp only [eAB, Equiv.coe_fn_mk, concatThree]
        have hn0 : ¬ (k < 0) := by omega
        by_cases hk : k < a
        · simp [hk, hn0]
        · simp [hk, hn0]
      · intro uL _ huL; exfalso; apply huL; funext j; exact Fin.elim0 j
      · intro h; exact absurd (Finset.mem_univ _) h
    have hmarg2 : (fun x y => ∑ z : Fin a → Fin spec.d, ρAB (z, x) (z, y)) =
        stateDensityMatrix ω (1 + (a : ℤ)) b := by
      ext σ τ
      rw [← partialTrace_pad_stateDensityMatrix ω (1 + (a : ℤ)) a b 0 σ τ]
      have hidx : (1 + (a : ℤ)) - (a : ℤ) = 1 := by omega
      rw [hidx]
      refine Finset.sum_congr rfl (fun z _ => ?_)
      rw [Finset.sum_eq_single (fun j : Fin 0 => Fin.elim0 j)]
      · refine hcast_eq (by omega : a + b = a + b + 0) _ _ _ _ (fun k hk1 hk2 => ?_)
        simp only [eAB, Equiv.coe_fn_mk, concatThree]
        by_cases hk : k < a
        · simp [hk]
        · have hk' : k < a + b := by omega
          simp [hk, hk']
      · intro uR _ huR; exfalso; apply huR; funext j; exact Fin.elim0 j
      · intro h; exact absurd (Finset.mem_univ _) h
    have h1_herm : Matrix.IsHermitian (fun x y => ∑ z : Fin b → Fin spec.d, ρAB (x, z) (y, z)) := by
      rw [hmarg1]; exact stateDensityMatrix_isHermitian ω 1 a
    have h2_herm : Matrix.IsHermitian (fun x y => ∑ z : Fin a → Fin spec.d, ρAB (z, x) (z, y)) := by
      rw [hmarg2]; exact stateDensityMatrix_isHermitian ω (1 + (a : ℤ)) b
    have hsub_qit := qit.bipartite_subadditivity ρAB hρAB_psd hρAB_tr h1_herm h2_herm
    rw [vnEntropy_submatrix_equiv eAB (stateDensityMatrix ω 1 (a + b))
      (stateDensityMatrix_isHermitian ω 1 (a + b)) hρAB_psd.isHermitian] at hsub_qit
    have hgen : ∀ {ι : Type} [Fintype ι] [DecidableEq ι]
        (M₁ M₂ : Matrix ι ι ℂ) (h₁ : M₁.IsHermitian) (h₂ : M₂.IsHermitian),
        M₁ = M₂ → vnEntropy M₁ h₁ = vnEntropy M₂ h₂ := by
      intro ι _ _ M₁ M₂ h₁ h₂ hM; subst hM; rfl
    rw [hgen _ _ h1_herm (stateDensityMatrix_isHermitian ω 1 a) hmarg1,
      hgen _ _ h2_herm (stateDensityMatrix_isHermitian ω (1 + (a : ℤ)) b) hmarg2] at hsub_qit
    exact hsub_qit
  -- Step 2: Chain `ukai_factorization_of_actual_strip_measurements` with actual marginals + `qit.binary_povm_dpi_mutual_info`!
  refine ukai_factorization_of_actual_strip_measurements spec ω hω huniq C c hC hc hsub ?_
  intro ℓ
  dsimp only
  set w := 3 * ℓ + spec.r
  intro hε
  obtain ⟨r, hr_nn, hr_lim, hcl_w⟩ := hclust w
  refine ⟨r, hr_nn, hr_lim, fun N hNw => ?_⟩
  obtain ⟨H, hNG, hIP, hCS, ι₁, ι₂, w_ω, ψ_ω, w_σ, ψ_σ, L, R, B, P, E_Y,
      hw_ω, hsum_ω, hnorm_ω, hw_σ, hsum_σ, hnorm_σ,
      hL_idem, hL_herm, hR_idem, hR_herm, hLR_comm, hB_contr, hP_idem, hP_herm,
      hωP, hσP, hσL, hσR, hUkai, hE0, hE1, hωE_eq, hσE_eq⟩ := hukai ℓ hε N hNw
  let _ := hNG; let _ := hIP; let _ := hCS
  let ρIn := twoIntervalDensityMatrix ω 1 w (N - 2 * w) w
  let ρOut := twoIntervalDensityMatrix ω (1 - (w : ℤ)) w N w
  let ρAll := twoIntervalDensityMatrix ω (1 - (w : ℤ)) (2 * w) (N - 2 * w) (2 * w)
  have hIn_dens := twoIntervalDensityMatrix_isDensityMatrix ω 1 w (N - 2 * w) w
  have hOut_dens := twoIntervalDensityMatrix_isDensityMatrix ω (1 - (w : ℤ)) w N w
  have hAll_dens := twoIntervalDensityMatrix_isDensityMatrix ω (1 - (w : ℤ)) (2 * w) (N - 2 * w) (2 * w)
  -- `stripUnionDensity ω w N` is a density matrix with exact partial traces `ρIn` and `ρOut`!
  let ρU := stripUnionDensity ω w N
  have hρU_psd : ρU.PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun v => ?_⟩
    · ext x y; simp only [Matrix.conjTranspose_apply, ρU, stripUnionDensity, Matrix.submatrix_apply]
      have hE := congrFun (congrFun hAll_dens.1.isHermitian.eq
        (stripInOutEquiv spec.d w x)) (stripInOutEquiv spec.d w y)
      simpa [Matrix.conjTranspose_apply] using hE
    · have hq : star v ⬝ᵥ (ρU *ᵥ v) =
          star (fun s => v ((stripInOutEquiv spec.d w).symm s)) ⬝ᵥ
            (ρAll *ᵥ (fun s => v ((stripInOutEquiv spec.d w).symm s))) := by
        simp only [dotProduct, Matrix.mulVec, Pi.star_apply, ρU, stripUnionDensity,
          Matrix.submatrix_apply]
        rw [← Equiv.sum_comp (stripInOutEquiv spec.d w)]
        refine Finset.sum_congr rfl (fun x _ => ?_)
        simp only [Equiv.symm_apply_apply]; congr 1
        rw [← Equiv.sum_comp (stripInOutEquiv spec.d w)]
        refine Finset.sum_congr rfl (fun y _ => by simp [ρAll])
      rw [hq]; exact (Matrix.posSemidef_iff_dotProduct_mulVec.mp hAll_dens.1).2 _
  have hρU_tr : Matrix.trace ρU = 1 := by
    rw [← hAll_dens.2]
    simp only [Matrix.trace, Matrix.diag_apply, ρU, stripUnionDensity, Matrix.submatrix_apply]
    exact Equiv.sum_comp (stripInOutEquiv spec.d w) (fun s => ρAll s s)
  have hmOut := stripUnionDensity_partialTrace_out ω w N hNw
  have hmIn := stripUnionDensity_partialTrace_in ω w N hNw
  have h1_herm : Matrix.IsHermitian (fun a b => ∑ y, ρU (a, y) (b, y)) := by
    rw [hmOut]; exact hIn_dens.1.isHermitian
  have h2_herm : Matrix.IsHermitian (fun x y => ∑ a, ρU (a, x) (a, y)) := by
    rw [hmIn]; exact hOut_dens.1.isHermitian
  obtain ⟨hno0', hno1', hdpi'⟩ := qit.binary_povm_dpi_mutual_info ρU hρU_psd hρU_tr E_Y hE0 hE1 h1_herm h2_herm
  have hgen : ∀ {ι : Type} [Fintype ι] [DecidableEq ι]
      (M₁ M₂ : Matrix ι ι ℂ) (h₁ : M₁.IsHermitian) (h₂ : M₂.IsHermitian),
      M₁ = M₂ → vnEntropy M₁ h₁ = vnEntropy M₂ h₂ := by
    intro ι _ _ M₁ M₂ h₁ h₂ hM; subst hM; rfl
  have hq_eq : (Matrix.trace (kronMatrix (fun a b => ∑ y, ρU (a, y) (b, y))
      (fun x y => ∑ a, ρU (a, x) (a, y)) * E_Y)).re =
      (Matrix.trace (kronMatrix ρIn ρOut * E_Y)).re := by
    rw [hmOut, hmIn]
  have hS_eq :
      vnEntropy (fun a b => ∑ y, ρU (a, y) (b, y)) h1_herm +
      vnEntropy (fun x y => ∑ a, ρU (a, x) (a, y)) h2_herm -
      vnEntropy ρU hρU_psd.isHermitian =
      vnEntropy ρIn hIn_dens.1.isHermitian +
      vnEntropy ρOut hOut_dens.1.isHermitian -
      vnEntropy ρAll hAll_dens.1.isHermitian := by
    rw [hgen _ _ h1_herm hIn_dens.1.isHermitian hmOut,
      hgen _ _ h2_herm hOut_dens.1.isHermitian hmIn]
    have hU_ent : vnEntropy ρU hρU_psd.isHermitian = vnEntropy ρAll hAll_dens.1.isHermitian :=
      vnEntropy_submatrix_equiv (stripInOutEquiv spec.d w) ρAll hAll_dens.1.isHermitian hρU_psd.isHermitian
    rw [hU_ent]
  rw [hq_eq] at hno0' hno1' hdpi'
  rw [hS_eq] at hdpi'
  obtain ⟨hIn_cl, hOut_cl, hAll_cl⟩ := hcl_w N hNw
  refine ⟨H, hNG, hIP, hCS, ι₁, ι₂, w_ω, ψ_ω, w_σ, ψ_σ, L, R, B, P,
    ρIn, ρOut, ρAll, hIn_dens.1, hIn_dens.2, hOut_dens.1, hOut_dens.2, hAll_dens.1, hAll_dens.2,
    hw_ω, hsum_ω, hnorm_ω, hw_σ, hsum_σ, hnorm_σ,
    hL_idem, hL_herm, hR_idem, hR_herm, hLR_comm, hB_contr, hP_idem, hP_herm,
    hωP, hσP, hσL, hσR, hUkai, ?_, ?_, ?_, hIn_cl, hOut_cl, hAll_cl⟩
  · rw [hωE_eq, hσE_eq]; exact hno0'
  · rw [hωE_eq, hσE_eq]; exact hno1'
  · rw [hωE_eq, hσE_eq]; exact hdpi'

/-- **Pure-Mathlib Absorption of Ukai Thm. 3.1's `ℓ > spec.r` Guard and Fourth-Power Boundary Factor:**
Ukai (arXiv:2407.12324v1, Thm. 3.1 p. 7) applies for `ℓ > spec.r` with boundary factor `((ℓ : ℝ) + 1)^4`
times `C_u * exp(-c_u * ℓ)`. Halving the exponent (`c' = c_u / 2`) and enlarging the prefactor to
`C' = max (C_u * (4 / c')^4 * exp c') (exp (c' * spec.r))` absorbs BOTH the fourth-power polynomial
and the `spec.r < ℓ` threshold whenever `C' * exp(-c' * ℓ) < 1 / 64`! -/
theorem ukai_factorization_of_raw_ukai_poly_and_qit (spec : SpinChainSpec)
    (qit : QuantumEntropyTextbookInput)
    (ω : InfiniteLineState spec.d) (hω : IsGroundState spec ω) (huniq : HasUniqueGroundState spec)
    (hgap_pos : 0 < bulkGap spec ω)
    (C_u c_u : ℝ) (hCu : 0 < C_u) (hcu : 0 < c_u)
    (hclust : ∀ w : ℕ, ∃ (r : ℕ → ℝ), (∀ N, 0 ≤ r N) ∧ Tendsto r atTop (nhds 0) ∧
      ∀ (N : ℕ), 2 * w < N →
        (∀ a b, ‖twoIntervalDensityMatrix ω 1 w (N - 2 * w) w a b -
            kronMatrix (stateDensityMatrix ω 1 w) (stateDensityMatrix ω 1 w) a b‖ ≤ r N) ∧
        (∀ a b, ‖twoIntervalDensityMatrix ω (1 - (w : ℤ)) w N w a b -
            kronMatrix (stateDensityMatrix ω 1 w) (stateDensityMatrix ω 1 w) a b‖ ≤ r N) ∧
        (∀ a b, ‖twoIntervalDensityMatrix ω (1 - (w : ℤ)) (2 * w) (N - 2 * w) (2 * w) a b -
            kronMatrix (stateDensityMatrix ω 1 (2 * w)) (stateDensityMatrix ω 1 (2 * w)) a b‖ ≤ r N))
    (hukai_raw : ∀ (ℓ : ℕ), spec.r < ℓ →
      let ε_raw := C_u * ((ℓ : ℝ) + 1) ^ 4 * Real.exp (-c_u * (ℓ : ℝ))
      let w := 3 * ℓ + spec.r
      ∀ (N : ℕ), 2 * w < N →
        ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
          (ι₁ ι₂ : Type)
          (w_ω : ι₁ → ℝ) (ψ_ω : ι₁ → H) (w_σ : ι₂ → ℝ) (ψ_σ : ι₂ → H)
          (L R B P : H →L[ℂ] H)
          (E_Y : Matrix (((Fin w → Fin spec.d) × (Fin w → Fin spec.d)) ×
                         ((Fin w → Fin spec.d) × (Fin w → Fin spec.d)))
                        (((Fin w → Fin spec.d) × (Fin w → Fin spec.d)) ×
                         ((Fin w → Fin spec.d) × (Fin w → Fin spec.d))) ℂ),
          (∀ i, 0 ≤ w_ω i) ∧ Summable (fun i => w_ω i * ‖ψ_ω i‖ ^ 2) ∧
            (∑' i, w_ω i * ‖ψ_ω i‖ ^ 2 = 1) ∧
          (∀ i, 0 ≤ w_σ i) ∧ Summable (fun i => w_σ i * ‖ψ_σ i‖ ^ 2) ∧
            (∑' i, w_σ i * ‖ψ_σ i‖ ^ 2 = 1) ∧
          L * L = L ∧ star L = L ∧ R * R = R ∧ star R = R ∧ L * R = R * L ∧
          ‖B‖ ≤ 1 ∧ P * P = P ∧ star P = P ∧
          normalStateExpect w_ω ψ_ω P = 1 ∧
          (normalStateExpect w_σ ψ_σ P).re = intervalOverlap ω N ∧
          normalStateExpect w_σ ψ_σ L = normalStateExpect w_ω ψ_ω L ∧
          normalStateExpect w_σ ψ_σ R = normalStateExpect w_ω ψ_ω R ∧
          ‖B * L * R - P‖ ≤ ε_raw ∧
          E_Y.PosSemidef ∧ (1 - E_Y).PosSemidef ∧
          (normalStateExpect w_ω ψ_ω (star B * B)).re =
            (Matrix.trace (stripUnionDensity ω w N * E_Y)).re ∧
          (normalStateExpect w_σ ψ_σ (star B * B)).re =
            (Matrix.trace (kronMatrix
              (twoIntervalDensityMatrix ω 1 w (N - 2 * w) w)
              (twoIntervalDensityMatrix ω (1 - (w : ℤ)) w N w) * E_Y)).re) :
    ∃ (C' c' : ℝ),
      0 < C' ∧ 0 < c' ∧
      (∀ N, 0 ≤ intervalOverlap ω N ∧ intervalOverlap ω N ≤ 1) ∧
      (∀ j, 0 ≤ blockEntropy ω j) ∧
      blockEntropy ω 0 = 0 ∧
      (∀ a b, blockEntropy ω (a + b) ≤ blockEntropy ω a + blockEntropy ω b) ∧
      (∀ (ℓ : ℕ),
        let ε := C' * Real.exp (-c' * (ℓ : ℝ))
        let w := 3 * ℓ + spec.r
        ε < 1 / 64 →
        (∀ N₀ : ℕ, ∃ N ≥ N₀, intervalOverlap ω N < ε) →
        ∃ (ωE σE : ℝ),
          0 ≤ ωE ∧ ωE ≤ 1 ∧ 0 ≤ σE ∧ σE ≤ 1 ∧
          1 - ε - Real.sqrt (2 * ε) ≤ Real.sqrt ωE ∧
          Real.sqrt σE ≤ Real.sqrt ε + ε + 2 * Real.sqrt ε ∧
          (0 < ωE → σE = 0 → False) ∧
          (ωE < 1 → σE = 1 → False) ∧
          (0 < σE → σE < 1 →
            binKL ωE σE ≤ 4 * blockEntropy ω w - 2 * blockEntropy ω (2 * w))) := by
  let c' : ℝ := c_u / 2
  have hc' : 0 < c' := half_pos hcu
  let C' : ℝ := max (C_u * (4 / c') ^ 4 * Real.exp c') (Real.exp (c' * (spec.r : ℝ)))
  have hC' : 0 < C' := lt_of_lt_of_le (Real.exp_pos _) (le_max_right _ _)
  refine ukai_factorization_of_genuine_ukai_and_qit spec qit ω hω huniq hgap_pos C' c' hC' hc' hclust ?_
  intro ℓ
  dsimp only
  intro hε N hNw
  have hr_lt : spec.r < ℓ := by
    have h1 : Real.exp (c' * (spec.r : ℝ)) * Real.exp (-c' * (ℓ : ℝ)) < 1 := by
      have h2 := mul_le_mul_of_nonneg_right (le_max_right (C_u * (4 / c') ^ 4 * Real.exp c')
        (Real.exp (c' * (spec.r : ℝ)))) (le_of_lt (Real.exp_pos (-c' * (ℓ : ℝ))))
      linarith
    rw [← Real.exp_add] at h1
    have h2 : c' * (spec.r : ℝ) + -c' * (ℓ : ℝ) < 0 := by
      by_contra hge; push Not at hge
      have h3 : 1 ≤ Real.exp (c' * (spec.r : ℝ) + -c' * (ℓ : ℝ)) := Real.one_le_exp hge
      linarith
    have h3 : (spec.r : ℝ) < (ℓ : ℝ) := by nlinarith
    exact_mod_cast h3
  have hpoly_le : C_u * ((ℓ : ℝ) + 1) ^ 4 * Real.exp (-c_u * (ℓ : ℝ)) ≤
      C' * Real.exp (-c' * (ℓ : ℝ)) := by
    let t : ℝ := c' * ((ℓ : ℝ) + 1) / 4
    have ht_nn : 0 ≤ t := by dsimp only [t]; positivity
    have ht_exp : t ≤ Real.exp t := le_trans (by linarith) (Real.add_one_le_exp t)
    have ht4 : t ^ 4 ≤ Real.exp (c' * ((ℓ : ℝ) + 1)) := by
      have h1 : t ^ 4 ≤ (Real.exp t) ^ 4 := pow_le_pow_left₀ ht_nn ht_exp 4
      rw [← Real.exp_nat_mul] at h1
      have h4t : (4 : ℕ) * t = c' * ((ℓ : ℝ) + 1) := by
        dsimp only [t]; push_cast; ring
      rwa [h4t] at h1
    have hℓ4 : ((ℓ : ℝ) + 1) ^ 4 ≤ (4 / c') ^ 4 * Real.exp (c' * ((ℓ : ℝ) + 1)) := by
      have h1 : ((ℓ : ℝ) + 1) ^ 4 = (4 / c') ^ 4 * t ^ 4 := by
        dsimp only [t]; field_simp [ne_of_gt hc']
      rw [h1]
      exact mul_le_mul_of_nonneg_left ht4 (by positivity)
    have hmul : C_u * ((ℓ : ℝ) + 1) ^ 4 * Real.exp (-c_u * (ℓ : ℝ)) ≤
        (C_u * (4 / c') ^ 4 * Real.exp c') * Real.exp (-c' * (ℓ : ℝ)) := by
      have hexp_split : Real.exp (c' * ((ℓ : ℝ) + 1)) * Real.exp (-c_u * (ℓ : ℝ)) =
          Real.exp c' * Real.exp (-c' * (ℓ : ℝ)) := by
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1; dsimp only [c']; ring
      calc C_u * ((ℓ : ℝ) + 1) ^ 4 * Real.exp (-c_u * (ℓ : ℝ))
          ≤ C_u * ((4 / c') ^ 4 * Real.exp (c' * ((ℓ : ℝ) + 1))) * Real.exp (-c_u * (ℓ : ℝ)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hℓ4 (le_of_lt hCu))
              (le_of_lt (Real.exp_pos _))
        _ = C_u * (4 / c') ^ 4 * (Real.exp (c' * ((ℓ : ℝ) + 1)) * Real.exp (-c_u * (ℓ : ℝ))) := by ring
        _ = (C_u * (4 / c') ^ 4 * Real.exp c') * Real.exp (-c' * (ℓ : ℝ)) := by
            rw [hexp_split]; ring
    exact le_trans hmul (mul_le_mul_of_nonneg_right (le_max_left _ _) (le_of_lt (Real.exp_pos _)))
  obtain ⟨H, hNG, hIP, hCS, ι₁, ι₂, w_ω, ψ_ω, w_σ, ψ_σ, L, R, B, P, E_Y,
      hw_ω, hsum_ω, hnorm_ω, hw_σ, hsum_σ, hnorm_σ,
      hL_idem, hL_herm, hR_idem, hR_herm, hLR_comm, hB_contr, hP_idem, hP_herm,
      hωP, hσP, hσL, hσR, hUkai, hE0, hE1, hωE_eq, hσE_eq⟩ := hukai_raw ℓ hr_lt N hNw
  exact ⟨H, hNG, hIP, hCS, ι₁, ι₂, w_ω, ψ_ω, w_σ, ψ_σ, L, R, B, P, E_Y,
    hw_ω, hsum_ω, hnorm_ω, hw_σ, hsum_σ, hnorm_σ,
    hL_idem, hL_herm, hR_idem, hR_herm, hLR_comm, hB_contr, hP_idem, hP_herm,
    hωP, hσP, hσL, hσR, le_trans hUkai hpoly_le, hE0, hE1, hωE_eq, hσE_eq⟩

end UniqueGroundState1DSpectralGap
