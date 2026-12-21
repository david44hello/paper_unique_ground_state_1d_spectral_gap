-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import UniqueGroundState1DSpectralGap.Proofs.Sec3_UkaiMeasurement

@[expose] public section

namespace UniqueGroundState1DSpectralGap

open scoped BigOperators Matrix ComplexOrder

/-! ## Section 2 Pure-Mathlib Deduction: Finite-Rank Vacuum-Tail Replacement (`4 √p_r` Bound, TeX 293–326)

Proves **100% unconditionally in pure Mathlib** (zero external inputs):
1. **Exact sharp pure-vector trace-distance bound (`pure_vec_trace_diff_le`):**
   For any two unit vectors `Ψ, Φ` with nonnegative real overlap `c = ⟨Φ, Ψ⟩ ∈ [0, 1]` and
   any contraction `Y` (`1 - Yᴴ * Y ≥ 0`):
   ```
     ‖⟨Ψ, Y Ψ⟩ - ⟨Φ, Y Φ⟩‖ ≤ 2 * Real.sqrt (1 - c^2)
   ```
   proved via the explicit 2-vector orthonormal decomposition `e_+, e_-`!
2. **Gentle vacuum-projection bound (`vacuum_projection_diff_le_two_sqrt`):**
   For any density matrix `η` on a bipartite space `ι₁ × ι₂` (`ι₁` = inner box `[-r, r]`,
   `ι₂` = outer shell) with outer vacuum `vac₂ : ι₂` and outer defect probability
   `p = Tr(η (1 - P_vac₂)).re < 1`:
   projecting the outer shell onto `|vac₂⟩` and normalizing produces a density matrix
   `η_proj = (1 / (1 - p)) • (P_vac₂ * η * P_vac₂)` satisfying
   ```
     ‖Tr(η X) - Tr(η_proj X)‖ ≤ 2 * Real.sqrt p
   ```
   for EVERY contraction `X` (`1 - Xᴴ * X ≥ 0`).
3. **Full Section 2 replacement bound (`vacuum_replacement_diff_le_four_sqrt`):**
   Replacing the outer shell by `|vac₂⟩⟨vac₂|` while retaining the exact inner marginal
   `η_inner` gives the replacement density matrix `η_rep = η_inner ⊗ |vac₂⟩⟨vac₂|` satisfying
   ```
     ‖Tr(η X) - Tr(η_rep X)‖ ≤ 4 * Real.sqrt p
   ```
   for EVERY contraction `X` (TeX lines 295–305)! -/

/-! ### Part 1: Exact Sharp Pure-Vector Contraction Difference Bound `2 √(1 - c²)` -/

private theorem contraction_quadForm_norm_le_one {κ : Type*} [Fintype κ] [DecidableEq κ]
    {Y : Matrix κ κ ℂ} (hY : ((1 : Matrix κ κ ℂ) - Yᴴ * Y).PosSemidef)
    {u : κ → ℂ} (hu : star u ⬝ᵥ u = 1) :
    ‖star u ⬝ᵥ (Y *ᵥ u)‖ ≤ 1 := by
  have hYu_sq : ∑ x : κ, ‖(Y *ᵥ u) x‖ ^ 2 ≤ 1 := by
    have hq := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hY).2 u
    rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.one_mulVec, hu, Complex.le_def] at hq
    have hYu : star u ⬝ᵥ ((Yᴴ * Y) *ᵥ u) = ((∑ x : κ, ‖(Y *ᵥ u) x‖ ^ 2 : ℝ) : ℂ) := by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.star_mulVec]
      simp only [dotProduct, Pi.star_apply, Complex.ofReal_sum]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow]
    rw [hYu] at hq
    simp only [Complex.zero_re, Complex.sub_re, Complex.one_re, Complex.ofReal_re] at hq
    linarith
  have hu_sq : ∑ x : κ, ‖u x‖ ^ 2 = 1 := by
    have hre := congrArg Complex.re hu
    simp only [dotProduct, Pi.star_apply, Complex.re_sum, Complex.one_re] at hre
    convert hre using 1
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  have h1 : ‖star u ⬝ᵥ (Y *ᵥ u)‖ ≤ ∑ x : κ, ‖u x‖ * ‖(Y *ᵥ u) x‖ := by
    calc ‖∑ x : κ, star (u x) * (Y *ᵥ u) x‖
        ≤ ∑ x : κ, ‖star (u x) * (Y *ᵥ u) x‖ := norm_sum_le _ _
      _ = ∑ x : κ, ‖u x‖ * ‖(Y *ᵥ u) x‖ := by
          refine Finset.sum_congr rfl (fun x _ => by rw [norm_mul, norm_star])
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset κ)
    (fun x => ‖u x‖) (fun x => ‖(Y *ᵥ u) x‖)
  rw [hu_sq, one_mul] at hCS
  have hsq : ‖star u ⬝ᵥ (Y *ᵥ u)‖ ^ 2 ≤ 1 ^ 2 := by
    have hpow : ‖star u ⬝ᵥ (Y *ᵥ u)‖ ^ 2 ≤ (∑ x : κ, ‖u x‖ * ‖(Y *ᵥ u) x‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h1 2
    linarith
  exact le_of_sq_le_sq hsq zero_le_one

/-- **Exact Sharp Pure-Vector Difference Bound:**
For any two unit vectors `Ψ, Φ : κ → ℂ` with real nonnegative overlap `c = ⟨Φ, Ψ⟩` (`0 ≤ c ≤ 1`)
and any contraction `Y` (`1 - Yᴴ * Y ≥ 0`):
`‖star Ψ ⬝ᵥ (Y *ᵥ Ψ) - star Φ ⬝ᵥ (Y *ᵥ Φ)‖ ≤ 2 * Real.sqrt (1 - c ^ 2)`. -/
theorem pure_vec_trace_diff_le {κ : Type*} [Fintype κ] [DecidableEq κ]
    {Ψ Φ : κ → ℂ} (hΨ : star Ψ ⬝ᵥ Ψ = 1) (hΦ : star Φ ⬝ᵥ Φ = 1)
    {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hov : star Φ ⬝ᵥ Ψ = (c : ℂ))
    {Y : Matrix κ κ ℂ} (hY : ((1 : Matrix κ κ ℂ) - Yᴴ * Y).PosSemidef) :
    ‖star Ψ ⬝ᵥ (Y *ᵥ Ψ) - star Φ ⬝ᵥ (Y *ᵥ Φ)‖ ≤ 2 * Real.sqrt (1 - c ^ 2) := by
  let s : ℝ := Real.sqrt (1 - c ^ 2)
  have hs_nn : 0 ≤ s := Real.sqrt_nonneg _
  have hcs_sq : c ^ 2 + s ^ 2 = 1 := by
    dsimp only [s]; rw [Real.sq_sqrt (by nlinarith)]; ring
  have hs_le1 : s ≤ 1 := by
    have hsq : s ^ 2 ≤ 1 ^ 2 := by nlinarith [sq_nonneg c]
    exact le_of_sq_le_sq hsq zero_le_one
  rcases eq_or_lt_of_le hs_nn with hs0 | hs_pos
  · -- `s = 0 ⟹ c = 1 ⟹ Ψ = Φ`!
    have hc_eq1 : c = 1 := by nlinarith [sq_nonneg (c - 1)]
    have hdiff_zero : star (Ψ - Φ) ⬝ᵥ (Ψ - Φ) = 0 := by
      have hrev : star Ψ ⬝ᵥ Φ = (c : ℂ) := by
        have h : star Ψ ⬝ᵥ Φ = star (star Φ ⬝ᵥ Ψ) := by
          simp only [dotProduct, star_sum, star_mul, Pi.star_apply, star_star]
        rw [h, hov, Complex.star_def, Complex.conj_ofReal]
      rw [star_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, hΨ, hΦ, hov, hrev, hc_eq1]
      norm_num
    have hΨΦ : Ψ = Φ := by
      funext x
      have hsum : ∑ y : κ, ‖(Ψ - Φ) y‖ ^ 2 = 0 := by
        have hre := congrArg Complex.re hdiff_zero
        simp only [dotProduct, Pi.star_apply, Complex.re_sum, Complex.zero_re] at hre
        convert hre using 1
        refine Finset.sum_congr rfl (fun y _ => ?_)
        rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
      have hle := Finset.single_le_sum (f := fun y => ‖(Ψ - Φ) y‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ x)
      have h0 : ‖(Ψ - Φ) x‖ ^ 2 = 0 := le_antisymm (hsum ▸ hle) (sq_nonneg _)
      exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h0))
    rw [hΨΦ, sub_self, norm_zero]
    positivity
  · -- `s > 0`: orthogonal complement `Φ⊥ := s⁻¹ • (Ψ - c • Φ)` and explicit eigenvectors `e_+, e_-`!
    let Φp : κ → ℂ := ((s⁻¹ : ℝ) : ℂ) • (Ψ - (c : ℂ) • Φ)
    have hΦ_Φp : star Φ ⬝ᵥ Φp = 0 := by
      dsimp only [Φp]
      rw [dotProduct_smul, dotProduct_sub, dotProduct_smul, hov, hΦ, smul_eq_mul, smul_eq_mul, mul_one, sub_self, mul_zero]
    have hΦp_Φ : star Φp ⬝ᵥ Φ = 0 := by
      have h : star Φp ⬝ᵥ Φ = star (star Φ ⬝ᵥ Φp) := by
        simp only [dotProduct, star_sum, star_mul, Pi.star_apply, star_star]
      rw [h, hΦ_Φp, star_zero]
    have hΦp_unit : star Φp ⬝ᵥ Φp = 1 := by
      dsimp only [Φp]
      have hrev : star Ψ ⬝ᵥ Φ = (c : ℂ) := by
        have h : star Ψ ⬝ᵥ Φ = star (star Φ ⬝ᵥ Ψ) := by
          simp only [dotProduct, star_sum, star_mul, Pi.star_apply, star_star]
        rw [h, hov, Complex.star_def, Complex.conj_ofReal]
      rw [star_smul, smul_dotProduct, dotProduct_smul, star_sub, star_smul,
        sub_dotProduct, dotProduct_sub, dotProduct_sub, smul_dotProduct, dotProduct_smul,
        smul_dotProduct, dotProduct_smul, hΨ, hΦ, hov, hrev]
      simp only [smul_eq_mul, Complex.star_def, map_inv₀, Complex.conj_ofReal, Complex.ofReal_inv]
      have hsC : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hs_pos)
      have hsqC : (c : ℂ) ^ 2 + (s : ℂ) ^ 2 = 1 := by exact_mod_cast hcs_sq
      calc (s : ℂ)⁻¹ * ((s : ℂ)⁻¹ * (1 - (c : ℂ) * (c : ℂ) - ((c : ℂ) * (c : ℂ) - (c : ℂ) * ((c : ℂ) * 1))))
          = (1 - (c : ℂ) ^ 2) / (s : ℂ) ^ 2 := by field_simp [hsC]; ring
        _ = (s : ℂ) ^ 2 / (s : ℂ) ^ 2 := by rw [show (1 : ℂ) - (c : ℂ) ^ 2 = (s : ℂ) ^ 2 by linear_combination -hsqC]
        _ = 1 := div_self (pow_ne_zero 2 hsC)
    have hΨ_eq : Ψ = (c : ℂ) • Φ + (s : ℂ) • Φp := by
      dsimp only [Φp]
      rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ (ne_of_gt hs_pos), Complex.ofReal_one, one_smul]
      abel
    let α : ℝ := Real.sqrt ((1 - s) / 2)
    let β : ℝ := Real.sqrt ((1 + s) / 2)
    have hα_sq : α ^ 2 = (1 - s) / 2 := Real.sq_sqrt (by linarith)
    have hβ_sq : β ^ 2 = (1 + s) / 2 := Real.sq_sqrt (by linarith)
    have hαβ : 2 * α * β = c := by
      have hsq : (2 * α * β) ^ 2 = c ^ 2 := by
        calc (2 * α * β) ^ 2 = 4 * α ^ 2 * β ^ 2 := by ring
          _ = 4 * ((1 - s) / 2) * ((1 + s) / 2) := by rw [hα_sq, hβ_sq]
          _ = 1 - s ^ 2 := by ring
          _ = c ^ 2 := by linarith
      have hnn : 0 ≤ 2 * α * β := by positivity
      exact le_antisymm (le_of_sq_le_sq (by linarith) hc0) (le_of_sq_le_sq (by linarith) hnn)
    have hlin_unit : ∀ (x y : ℝ), x ^ 2 + y ^ 2 = 1 →
        star ((x : ℂ) • Φ + (y : ℂ) • Φp) ⬝ᵥ ((x : ℂ) • Φ + (y : ℂ) • Φp) = 1 := by
      intro x y hxy
      rw [star_add, add_dotProduct, dotProduct_add, dotProduct_add,
        star_smul, star_smul, smul_dotProduct, smul_dotProduct, smul_dotProduct, smul_dotProduct]
      have hd1 : star Φ ⬝ᵥ ((x : ℂ) • Φ) = (x : ℂ) := by rw [dotProduct_smul, hΦ, smul_eq_mul, mul_one]
      have hd2 : star Φ ⬝ᵥ ((y : ℂ) • Φp) = 0 := by rw [dotProduct_smul, hΦ_Φp, smul_zero]
      have hd3 : star Φp ⬝ᵥ ((x : ℂ) • Φ) = 0 := by rw [dotProduct_smul, hΦp_Φ, smul_zero]
      have hd4 : star Φp ⬝ᵥ ((y : ℂ) • Φp) = (y : ℂ) := by rw [dotProduct_smul, hΦp_unit, smul_eq_mul, mul_one]
      rw [hd1, hd2, hd3, hd4]
      simp only [smul_eq_mul, mul_zero, add_zero, zero_add, Complex.star_def, Complex.conj_ofReal]
      have hC : (x : ℂ) ^ 2 + (y : ℂ) ^ 2 = 1 := by exact_mod_cast hxy
      linear_combination hC
    let ep : κ → ℂ := (α : ℂ) • Φ + (β : ℂ) • Φp
    let em : κ → ℂ := (β : ℂ) • Φ - (α : ℂ) • Φp
    have hep_unit : star ep ⬝ᵥ ep = 1 := hlin_unit α β (by linarith)
    have hem_unit : star em ⬝ᵥ em = 1 := by
      have hem_eq : em = (β : ℂ) • Φ + ((-α : ℝ) : ℂ) • Φp := by
        dsimp only [em]; rw [Complex.ofReal_neg, neg_smul, sub_eq_add_neg]
      rw [hem_eq]
      exact hlin_unit β (-α) (by nlinarith)
    -- Key algebraic identity: `⟨Ψ, Y Ψ⟩ - ⟨Φ, Y Φ⟩ = s * (⟨e_+, Y e_+⟩ - ⟨e_-, Y e_-⟩)`!
    have hkey : star Ψ ⬝ᵥ (Y *ᵥ Ψ) - star Φ ⬝ᵥ (Y *ᵥ Φ) =
        (s : ℂ) * (star ep ⬝ᵥ (Y *ᵥ ep) - star em ⬝ᵥ (Y *ᵥ em)) := by
      conv_lhs => rw [hΨ_eq]
      dsimp only [ep, em]
      simp only [Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul,
        star_add, star_sub, star_smul, add_dotProduct, sub_dotProduct, dotProduct_add, dotProduct_sub,
        smul_dotProduct, dotProduct_smul, smul_eq_mul, Complex.star_def, Complex.conj_ofReal]
      have hαC : (α : ℂ) ^ 2 = ((1 - s) / 2 : ℂ) := by exact_mod_cast hα_sq
      have hβC : (β : ℂ) ^ 2 = ((1 + s) / 2 : ℂ) := by exact_mod_cast hβ_sq
      have hαβC : 2 * (α : ℂ) * (β : ℂ) = (c : ℂ) := by exact_mod_cast hαβ
      have hcsC : (c : ℂ) ^ 2 + (s : ℂ) ^ 2 = 1 := by exact_mod_cast hcs_sq
      set A00 := star Φ ⬝ᵥ (Y *ᵥ Φ)
      set A01 := star Φ ⬝ᵥ (Y *ᵥ Φp)
      set A10 := star Φp ⬝ᵥ (Y *ᵥ Φ)
      set A11 := star Φp ⬝ᵥ (Y *ᵥ Φp)
      linear_combination A00 * hcsC + A00 * (s : ℂ) * (hβC - hαC) + A11 * (s : ℂ) * (hαC - hβC) -
        (A01 + A10) * (s : ℂ) * hαβC
    rw [hkey, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs_nn]
    have h1 := contraction_quadForm_norm_le_one hY hep_unit
    have h2 := contraction_quadForm_norm_le_one hY hem_unit
    have htri : ‖star ep ⬝ᵥ (Y *ᵥ ep) - star em ⬝ᵥ (Y *ᵥ em)‖ ≤ 2 := by
      calc ‖star ep ⬝ᵥ (Y *ᵥ ep) - star em ⬝ᵥ (Y *ᵥ em)‖
          ≤ ‖star ep ⬝ᵥ (Y *ᵥ ep)‖ + ‖star em ⬝ᵥ (Y *ᵥ em)‖ := norm_sub_le _ _
        _ ≤ 1 + 1 := add_le_add h1 h2
        _ = 2 := by norm_num
    nlinarith

/-! ### Part 2: Gentle Vacuum Projection (`2 √p`) & Marginal Replacement (`4 √p`) -/

-- `outerVacProj`, `innerMarginal`, `vacReplacementState` are defined in `Defs/ExternalInputs.lean`.

/-- **Section 2 Gentle Vacuum-Projection Bound (`2 √p`, TeX 297–300, 100% pure Mathlib):**
Given any density matrix `η` on `ι₁ × ι₂` with outer defect probability
`p := (Tr(η * (1 - outerVacProj vac₂))).re < 1`, the normalized vacuum-projected density matrix
`η_proj := ((1 - p)⁻¹ : ℂ) • (outerVacProj vac₂ * η * outerVacProj vac₂)` satisfies
`‖Tr(η X) - Tr(η_proj X)‖ ≤ 2 * Real.sqrt p` for EVERY contraction `X` (`1 - Xᴴ * X ≥ 0`)! -/
theorem vacuum_projection_diff_le_two_sqrt {ι₁ ι₂ : Type*}
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    (vac₂ : ι₂) {η : Matrix (ι₁ × ι₂) (ι₁ × ι₂) ℂ}
    (hη_psd : η.PosSemidef) (hη_tr : Matrix.trace η = 1)
    (hp_lt : (Matrix.trace (η * (1 - outerVacProj vac₂))).re < 1) :
    let P := outerVacProj (ι₁ := ι₁) vac₂
    let p : ℝ := (Matrix.trace (η * (1 - P))).re
    let η_proj : Matrix (ι₁ × ι₂) (ι₁ × ι₂) ℂ := (((1 - p)⁻¹ : ℝ) : ℂ) • (P * η * P)
    (0 ≤ p) ∧
    (η_proj.PosSemidef ∧ Matrix.trace η_proj = 1) ∧
    (∀ X : Matrix (ι₁ × ι₂) (ι₁ × ι₂) ℂ, ((1 : Matrix (ι₁ × ι₂) (ι₁ × ι₂) ℂ) - Xᴴ * X).PosSemidef →
      ‖Matrix.trace (η * X) - Matrix.trace (η_proj * X)‖ ≤ 2 * Real.sqrt p) := by
  intro P p η_proj
  have hP_herm : Pᴴ = P := by
    ext a b; simp only [Matrix.conjTranspose_apply, P, outerVacProj]
    split_ifs with h1 h2 h2
    · simp
    · exact absurd ⟨h1.1.symm, h1.1 ▸ h1.2⟩ h2
    · exact absurd ⟨h2.1.symm, h2.1 ▸ h2.2⟩ h1
    · simp
  have hP_idem : P * P = P := by
    ext a b; simp only [Matrix.mul_apply, P, outerVacProj]
    by_cases ha : a = b ∧ a.2 = vac₂
    · rw [if_pos ha, Finset.sum_eq_single a]
      · rw [if_pos ⟨rfl, ha.2⟩, if_pos ha, mul_one]
      · intro c _ hc; simp [hc.symm]
      · intro h; exact absurd (Finset.mem_univ a) h
    · rw [if_neg ha]
      refine Finset.sum_eq_zero (fun c _ => ?_)
      by_cases h1 : a = c ∧ a.2 = vac₂
      · have h2 : ¬ (c = b ∧ c.2 = vac₂) := fun hc => ha ⟨h1.1.trans hc.1, h1.2⟩
        simp [h1, h2]
      · simp [h1]
  have h1P_psd : (1 - P).PosSemidef := by
    have heq : 1 - P = (1 - P)ᴴ * (1 - P) := by
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hP_herm]
      calc 1 - P = 1 - P - P + P := by abel
        _ = 1 - P - P + P * P := by rw [hP_idem]
        _ = (1 - P) * (1 - P) := by noncomm_ring
    rw [heq]; exact Matrix.posSemidef_conjTranspose_mul_self _
  have hp_nn : 0 ≤ p := by
    have h := (Matrix.posSemidef_iff_dotProduct_mulVec.mp h1P_psd)
    -- Use `state_cauchy_schwarz` / spectral decomposition of `η`!
    let hH := hη_psd.isHermitian
    let U := (hH.eigenvectorUnitary : Matrix (ι₁ × ι₂) (ι₁ × ι₂) ℂ)
    have hst : η = U * Matrix.diagonal (fun k => ((hH.eigenvalues k : ℝ) : ℂ)) * Uᴴ := by
      simpa [U, Unitary.conjStarAlgAut_apply, Function.comp_def, Matrix.star_eq_conjTranspose]
        using hH.spectral_theorem
    have htr : Matrix.trace (η * (1 - P)) =
        ∑ k, ((hH.eigenvalues k : ℝ) : ℂ) * (star (fun σ => U σ k) ⬝ᵥ ((1 - P) *ᵥ (fun σ => U σ k))) := by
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
      · intro h'; exact absurd (Finset.mem_univ k) h'
    dsimp only [p]; rw [htr, Complex.re_sum]
    refine Finset.sum_nonneg (fun k _ => ?_)
    have hq := h.2 (fun σ => U σ k)
    rw [Complex.le_def] at hq
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    exact mul_nonneg (hη_psd.eigenvalues_nonneg k) hq.1
  have h1p_pos : 0 < 1 - p := by linarith
  -- Spectral purification of `η` on `κ := (ι₁ × ι₂) × (ι₁ × ι₂)`!
  let hH := hη_psd.isHermitian
  let U := (hH.eigenvectorUnitary : Matrix (ι₁ × ι₂) (ι₁ × ι₂) ℂ)
  have hst : η = U * Matrix.diagonal (fun k => ((hH.eigenvalues k : ℝ) : ℂ)) * Uᴴ := by
    simpa [U, Unitary.conjStarAlgAut_apply, Function.comp_def, Matrix.star_eq_conjTranspose]
      using hH.spectral_theorem
  let Ψ : ((ι₁ × ι₂) × (ι₁ × ι₂)) → ℂ := fun q =>
    ((Real.sqrt (hH.eigenvalues q.2) : ℝ) : ℂ) * U q.1 q.2
  have htr_eq_Ψ : ∀ M : Matrix (ι₁ × ι₂) (ι₁ × ι₂) ℂ,
      Matrix.trace (η * M) = star Ψ ⬝ᵥ ((fun a b => if a.2 = b.2 then M a.1 b.1 else 0) *ᵥ Ψ) := by
    intro M
    have hL : Matrix.trace (η * M) =
        ∑ k : ι₁ × ι₂, ∑ y : ι₁ × ι₂, ∑ x : ι₁ × ι₂,
          ((hH.eigenvalues k : ℝ) : ℂ) * (star (U x k) * (M x y * U y k)) := by
      conv_lhs => rw [hst]
      rw [Matrix.mul_assoc, Matrix.trace_mul_cycle]
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.diagonal_apply,
        Matrix.conjTranspose_apply]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [Finset.sum_eq_single k]
      · simp only [↓reduceIte, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun y _ => Finset.sum_congr rfl (fun x _ => by ring))
      · intro j _ hjk; simp [hjk]
      · intro h; exact absurd (Finset.mem_univ k) h
    rw [hL]; symm
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Ψ]
    rw [Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    have hinner : ∀ x : ι₁ × ι₂,
        star (((Real.sqrt (hH.eigenvalues k) : ℝ) : ℂ) * U x k) *
          ∑ q : (ι₁ × ι₂) × (ι₁ × ι₂),
            (if k = q.2 then M x q.1 else 0) * (((Real.sqrt (hH.eigenvalues q.2) : ℝ) : ℂ) * U q.1 q.2) =
        ∑ y : ι₁ × ι₂,
          ((hH.eigenvalues k : ℝ) : ℂ) * (star (U x k) * (M x y * U y k)) := by
      intro x
      rw [Fintype.sum_prod_type_right, Finset.sum_eq_single k]
      · simp only [↓reduceIte, Finset.mul_sum, star_mul, Complex.star_def, Complex.conj_ofReal]
        refine Finset.sum_congr rfl (fun y _ => ?_)
        have hsq : ((Real.sqrt (hH.eigenvalues k) : ℝ) : ℂ) * ((Real.sqrt (hH.eigenvalues k) : ℝ) : ℂ) =
            ((hH.eigenvalues k : ℝ) : ℂ) := by
          rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hη_psd.eigenvalues_nonneg k)]
        calc (starRingEnd ℂ) (U x k) * ((Real.sqrt (hH.eigenvalues k) : ℝ) : ℂ) *
              (M x y * (((Real.sqrt (hH.eigenvalues k) : ℝ) : ℂ) * U y k))
            = (((Real.sqrt (hH.eigenvalues k) : ℝ) : ℂ) * ((Real.sqrt (hH.eigenvalues k) : ℝ) : ℂ)) *
                ((starRingEnd ℂ) (U x k) * (M x y * U y k)) := by ring
          _ = _ := by rw [hsq]
      · intro k' _ hk'; exact Finset.sum_eq_zero (fun _ _ => by simp [Ne.symm hk'])
      · intro h; exact absurd (Finset.mem_univ k) h
    simp_rw [hinner]
    rw [Finset.sum_comm]
  have hΨ_unit : star Ψ ⬝ᵥ Ψ = 1 := by
    have h1 := htr_eq_Ψ 1
    rw [Matrix.mul_one, hη_tr] at h1
    have hI : (fun a b : (ι₁ × ι₂) × (ι₁ × ι₂) => if a.2 = b.2 then (1 : Matrix (ι₁ × ι₂) (ι₁ × ι₂) ℂ) a.1 b.1 else 0) =
        (1 : Matrix ((ι₁ × ι₂) × (ι₁ × ι₂)) ((ι₁ × ι₂) × (ι₁ × ι₂)) ℂ) := by
      ext a b; by_cases h : a = b
      · subst h; simp
      · symm; rw [Matrix.one_apply_ne h]; symm
        by_cases h2 : a.2 = b.2
        · have h1' : a.1 ≠ b.1 := fun heq => h (Prod.ext heq h2)
          simp [h2, Matrix.one_apply_ne h1']
        · simp [h2]
    change 1 = star Ψ ⬝ᵥ ((fun a b : (ι₁ × ι₂) × (ι₁ × ι₂) =>
        if a.2 = b.2 then (1 : Matrix (ι₁ × ι₂) (ι₁ × ι₂) ℂ) a.1 b.1 else 0) *ᵥ Ψ) at h1
    rw [hI, Matrix.one_mulVec] at h1
    exact h1.symm
  -- Check `η_proj` is a density matrix!
  have htr_ηP : Matrix.trace (η * P) = ((1 - p : ℝ) : ℂ) := by
    have h1 : Matrix.trace (η * (1 - P)) = 1 - Matrix.trace (η * P) := by
      rw [Matrix.mul_sub, Matrix.mul_one, Matrix.trace_sub, hη_tr]
    have him : (Matrix.trace (η * P)).im = 0 := by
      have hre : Matrix.trace (η * P) = star Ψ ⬝ᵥ ((fun a b => if a.2 = b.2 then P a.1 b.1 else 0) *ᵥ Ψ) := htr_eq_Ψ P
      have hdiag : (fun a b : (ι₁ × ι₂) × (ι₁ × ι₂) => if a.2 = b.2 then P a.1 b.1 else 0) *ᵥ Ψ =
          fun q => if q.1.2 = vac₂ then Ψ q else 0 := by
        funext q; simp only [Matrix.mulVec, dotProduct]
        rw [Finset.sum_eq_single q]
        · simp [P, outerVacProj]
        · intro r _ hr
          by_cases h2 : q.2 = r.2
          · have h1' : q.1 ≠ r.1 := fun h1 => hr (Prod.ext h1.symm h2.symm)
            simp [h2, P, outerVacProj, h1']
          · simp [h2]
        · intro h; exact absurd (Finset.mem_univ q) h
      rw [hre, hdiag, dotProduct, Complex.im_sum]
      refine Finset.sum_eq_zero (fun q _ => ?_)
      split_ifs
      · rw [Pi.star_apply, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_im]
      · simp
    apply Complex.ext
    · have hre := congrArg Complex.re h1
      simp only [Complex.sub_re, Complex.one_re] at hre
      have hp_eq : p = (Matrix.trace (η * (1 - P))).re := rfl
      rw [Complex.ofReal_re, hp_eq, hre]; ring
    · simpa using him
  have hηproj_dens : η_proj.PosSemidef ∧ Matrix.trace η_proj = 1 := by
    constructor
    · dsimp only [η_proj]
      have hPηP : (P * η * P).PosSemidef := by
        have : P * η * P = Pᴴ * η * P := by rw [hP_herm]
        rw [this]; exact hη_psd.conjTranspose_mul_mul_same P
      rw [Matrix.posSemidef_iff_dotProduct_mulVec] at hPηP ⊢
      refine ⟨?_, fun v => ?_⟩
      · rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hPηP.1.eq]
      · rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
        have hv := hPηP.2 v
        rw [Complex.le_def] at hv ⊢
        simp only [Complex.zero_re, Complex.zero_im, Complex.mul_re, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero, ← hv.2, mul_zero]
        exact ⟨mul_nonneg (inv_nonneg.mpr (le_of_lt h1p_pos)) hv.1, trivial⟩
    · dsimp only [η_proj]
      rw [Matrix.trace_smul, smul_eq_mul, Matrix.trace_mul_cycle, hP_idem, Matrix.trace_mul_comm,
        htr_ηP, ← Complex.ofReal_mul, inv_mul_cancel₀ (ne_of_gt h1p_pos), Complex.ofReal_one]
  refine ⟨hp_nn, hηproj_dens, fun X hX => ?_⟩
  -- Define the normalized projected purification vector `Φ`!
  let liftM (M : Matrix (ι₁ × ι₂) (ι₁ × ι₂) ℂ) : Matrix ((ι₁ × ι₂) × (ι₁ × ι₂)) ((ι₁ × ι₂) × (ι₁ × ι₂)) ℂ :=
    fun a b => if a.2 = b.2 then M a.1 b.1 else 0
  let Φ : ((ι₁ × ι₂) × (ι₁ × ι₂)) → ℂ := (((Real.sqrt (1 - p))⁻¹ : ℝ) : ℂ) • (liftM P *ᵥ Ψ)
  have hlift_mul : ∀ A B : Matrix (ι₁ × ι₂) (ι₁ × ι₂) ℂ, liftM (A * B) = liftM A * liftM B := by
    intro A B; ext a b
    rw [Matrix.mul_apply]; dsimp only [liftM]
    by_cases h2 : a.2 = b.2
    · rw [if_pos h2, Matrix.mul_apply]
      symm
      rw [Fintype.sum_prod_type_right, Finset.sum_eq_single a.2]
      · simp [h2]
      · intro k _ hk; exact Finset.sum_eq_zero (fun _ _ => by simp [Ne.symm hk])
      · intro h; exact absurd (Finset.mem_univ a.2) h
    · rw [if_neg h2]; symm; rw [Fintype.sum_prod_type_right]
      refine Finset.sum_eq_zero (fun k _ => Finset.sum_eq_zero (fun x _ => ?_))
      by_cases h1 : a.2 = k
      · have h3 : k ≠ b.2 := fun hk => h2 (h1.trans hk)
        simp [h1, h3]
      · simp [h1]
  have hlift_conj : ∀ A : Matrix (ι₁ × ι₂) (ι₁ × ι₂) ℂ, (liftM A)ᴴ = liftM Aᴴ := by
    intro A; ext a b; rw [Matrix.conjTranspose_apply]; dsimp only [liftM]
    by_cases h : a.2 = b.2
    · rw [if_pos h.symm, if_pos h, Matrix.conjTranspose_apply]
    · have h' : b.2 ≠ a.2 := Ne.symm h
      rw [if_neg h', if_neg h, star_zero]
  have htr_proj : ∀ M : Matrix (ι₁ × ι₂) (ι₁ × ι₂) ℂ,
      Matrix.trace (η_proj * M) = star Φ ⬝ᵥ (liftM M *ᵥ Φ) := by
    intro M
    dsimp only [η_proj, Φ]
    have htr_cyc : Matrix.trace (P * η * P * M) = Matrix.trace (η * (P * M * P)) := by
      calc Matrix.trace (P * η * P * M) = Matrix.trace (P * (η * (P * M))) := by simp only [Matrix.mul_assoc]
        _ = Matrix.trace ((η * (P * M)) * P) := Matrix.trace_mul_comm _ _
        _ = Matrix.trace (η * (P * M * P)) := by simp only [Matrix.mul_assoc]
    rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, htr_cyc, htr_eq_Ψ (P * M * P)]
    change (((1 - p)⁻¹ : ℝ) : ℂ) * (star Ψ ⬝ᵥ (liftM (P * M * P) *ᵥ Ψ)) = _
    rw [hlift_mul, hlift_mul,
      Matrix.mulVec_smul, star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      Complex.star_def, Complex.conj_ofReal]
    have hinv : (((Real.sqrt (1 - p))⁻¹ : ℝ) : ℂ) * (((Real.sqrt (1 - p))⁻¹ : ℝ) : ℂ) =
        (((1 - p)⁻¹ : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (le_of_lt h1p_pos)]
    have hdot : star (liftM P *ᵥ Ψ) ⬝ᵥ (liftM M *ᵥ (liftM P *ᵥ Ψ)) =
        star Ψ ⬝ᵥ ((liftM P * liftM M * liftM P) *ᵥ Ψ) := by
      rw [Matrix.star_mulVec, hlift_conj, hP_herm, ← Matrix.dotProduct_mulVec,
        Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    rw [hdot, ← mul_assoc, hinv]
  have hΦ_unit : star Φ ⬝ᵥ Φ = 1 := by
    have h := htr_proj 1
    rw [Matrix.mul_one, hηproj_dens.2] at h
    have hI : liftM (1 : Matrix (ι₁ × ι₂) (ι₁ × ι₂) ℂ) = 1 := by
      ext a b; by_cases heq : a = b
      · subst heq; simp [liftM]
      · rw [Matrix.one_apply_ne heq]; dsimp only [liftM]
        by_cases h2 : a.2 = b.2
        · have h1 : a.1 ≠ b.1 := fun h1 => heq (Prod.ext h1 h2)
          simp [h2, Matrix.one_apply_ne h1]
        · simp [h2]
    rw [hI, Matrix.one_mulVec] at h
    exact h.symm
  have hov : star Φ ⬝ᵥ Ψ = ((Real.sqrt (1 - p) : ℝ) : ℂ) := by
    dsimp only [Φ]
    rw [star_smul, smul_dotProduct, smul_eq_mul, Complex.star_def, Complex.conj_ofReal,
      Matrix.star_mulVec, hlift_conj, hP_herm, ← Matrix.dotProduct_mulVec, ← htr_eq_Ψ P, htr_ηP]
    have hne : (Real.sqrt (1 - p) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr h1p_pos))
    have hsq : ((1 - p : ℝ) : ℂ) = ((Real.sqrt (1 - p) : ℝ) : ℂ) * ((Real.sqrt (1 - p) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (le_of_lt h1p_pos)]
    rw [hsq, Complex.ofReal_inv]; field_simp [hne]
  have hliftX_contr : ((1 : Matrix ((ι₁ × ι₂) × (ι₁ × ι₂)) ((ι₁ × ι₂) × (ι₁ × ι₂)) ℂ) -
      (liftM X)ᴴ * liftM X).PosSemidef := by
    rw [hlift_conj, ← hlift_mul]
    have h1eq : (1 : Matrix ((ι₁ × ι₂) × (ι₁ × ι₂)) ((ι₁ × ι₂) × (ι₁ × ι₂)) ℂ) - liftM (Xᴴ * X) =
        liftM (1 - Xᴴ * X) := by
      ext a b; rw [Matrix.sub_apply]; dsimp only [liftM]
      by_cases h : a = b
      · subst h; simp
      · rw [Matrix.one_apply_ne h]
        by_cases h2 : a.2 = b.2
        · have h1 : a.1 ≠ b.1 := fun h1 => h (Prod.ext h1 h2)
          simp [h2, Matrix.one_apply_ne h1]
        · simp [h2]
    rw [h1eq]
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨by rw [Matrix.IsHermitian, hlift_conj, hX.isHermitian.eq], fun v => ?_⟩
    have hdot : star v ⬝ᵥ (liftM (1 - Xᴴ * X) *ᵥ v) =
        ∑ k : ι₁ × ι₂, star (fun x => v (x, k)) ⬝ᵥ ((1 - Xᴴ * X) *ᵥ (fun x => v (x, k))) := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, liftM]
      rw [Fintype.sum_prod_type_right]
      refine Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun x _ => ?_))
      congr 1
      rw [Fintype.sum_prod_type_right, Finset.sum_eq_single k]
      · simp
      · intro k' _ hk'; exact Finset.sum_eq_zero (fun _ _ => by simp [Ne.symm hk'])
      · intro h; exact absurd (Finset.mem_univ k) h
    rw [hdot]
    exact Finset.sum_nonneg (fun k _ => (Matrix.posSemidef_iff_dotProduct_mulVec.mp hX).2 _)
  rw [htr_eq_Ψ X, htr_proj X]
  have hres := pure_vec_trace_diff_le hΨ_unit hΦ_unit (Real.sqrt_nonneg _)
    (by rw [Real.sqrt_le_one]; linarith) hov hliftX_contr
  have hsq : 1 - (Real.sqrt (1 - p)) ^ 2 = p := by rw [Real.sq_sqrt (le_of_lt h1p_pos)]; ring
  rwa [hsq] at hres

/-- **Full Section 2 Finite-Rank Vacuum-Tail Replacement Bound (`4 √p`, TeX 295–305, 100% pure Mathlib):**
For any density matrix `η` on `ι₁ × ι₂` with outer defect probability `p = Tr(η (1 - P_vac₂)).re < 1`,
replacing the outer shell by `|vac₂⟩⟨vac₂|` while retaining the exact inner marginal `innerMarginal η`
changes the expectation of EVERY contraction `X` (`1 - Xᴴ * X ≥ 0`) by at most `4 * Real.sqrt p`! -/
theorem vacuum_replacement_diff_le_four_sqrt {ι₁ ι₂ : Type*}
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    (vac₂ : ι₂) {η : Matrix (ι₁ × ι₂) (ι₁ × ι₂) ℂ}
    (hη_psd : η.PosSemidef) (hη_tr : Matrix.trace η = 1)
    (hp_lt : (Matrix.trace (η * (1 - outerVacProj vac₂))).re < 1)
    (X : Matrix (ι₁ × ι₂) (ι₁ × ι₂) ℂ)
    (hX : ((1 : Matrix (ι₁ × ι₂) (ι₁ × ι₂) ℂ) - Xᴴ * X).PosSemidef) :
    ‖Matrix.trace (η * X) - Matrix.trace (vacReplacementState vac₂ η * X)‖ ≤
      4 * Real.sqrt (Matrix.trace (η * (1 - outerVacProj vac₂))).re := by
  obtain ⟨_hp_nn, _hproj_dens, hproj_diff⟩ :=
    vacuum_projection_diff_le_two_sqrt vac₂ hη_psd hη_tr hp_lt
  set P := outerVacProj (ι₁ := ι₁) vac₂
  set p := (Matrix.trace (η * (1 - P))).re
  set η_proj : Matrix (ι₁ × ι₂) (ι₁ × ι₂) ℂ := (((1 - p)⁻¹ : ℝ) : ℂ) • (P * η * P)
  -- Compress `X` to `X_vac : Matrix ι₁ ι₁ ℂ` on the vacuum slice `vac₂`, then lift to `X_ext = X_vac ⊗ 1`!
  let X_vac : Matrix ι₁ ι₁ ℂ := fun x y => X (x, vac₂) (y, vac₂)
  let X_ext : Matrix (ι₁ × ι₂) (ι₁ × ι₂) ℂ := fun a b => if a.2 = b.2 then X_vac a.1 b.1 else 0
  have hX_ext_contr : ((1 : Matrix (ι₁ × ι₂) (ι₁ × ι₂) ℂ) - X_extᴴ * X_ext).PosSemidef := by
    have hXvac_contr : ((1 : Matrix ι₁ ι₁ ℂ) - X_vacᴴ * X_vac).PosSemidef := by
      let f : ι₁ → ι₁ × ι₂ := fun x => (x, vac₂)
      have h1 : (1 - Xᴴ * X).PosSemidef := hX
      rw [Matrix.posSemidef_iff_dotProduct_mulVec] at h1 ⊢
      have hH : ((1 : Matrix ι₁ ι₁ ℂ) - X_vacᴴ * X_vac).IsHermitian := by
        rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
          Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      refine ⟨hH, fun v => ?_⟩
      let v_ext : ι₁ × ι₂ → ℂ := fun a => if a.2 = vac₂ then v a.1 else 0
      have hv_q := h1.2 v_ext
      have hv_norm : star v_ext ⬝ᵥ v_ext = star v ⬝ᵥ v := by
        simp only [dotProduct, Pi.star_apply, v_ext]
        rw [Fintype.sum_prod_type_right, Finset.sum_eq_single vac₂]
        · simp
        · intro z _ hz; exact Finset.sum_eq_zero (fun _ _ => by simp [hz])
        · intro h; exact absurd (Finset.mem_univ vac₂) h
      have hXv_ge : (star v ⬝ᵥ ((X_vacᴴ * X_vac) *ᵥ v)).re ≤ (star v_ext ⬝ᵥ ((Xᴴ * X) *ᵥ v_ext)).re := by
        have hL : star v ⬝ᵥ ((X_vacᴴ * X_vac) *ᵥ v) = ((∑ x : ι₁, ‖(X_vac *ᵥ v) x‖ ^ 2 : ℝ) : ℂ) := by
          rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.star_mulVec]
          simp only [dotProduct, Pi.star_apply, Complex.ofReal_sum]
          refine Finset.sum_congr rfl (fun x _ => by rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow])
        have hR : star v_ext ⬝ᵥ ((Xᴴ * X) *ᵥ v_ext) = ((∑ a : ι₁ × ι₂, ‖(X *ᵥ v_ext) a‖ ^ 2 : ℝ) : ℂ) := by
          rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.star_mulVec]
          simp only [dotProduct, Pi.star_apply, Complex.ofReal_sum]
          refine Finset.sum_congr rfl (fun a _ => by rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow])
        rw [hL, hR, Complex.ofReal_re, Complex.ofReal_re, Fintype.sum_prod_type_right]
        have hslice : ∀ x : ι₁, (X *ᵥ v_ext) (x, vac₂) = (X_vac *ᵥ v) x := by
          intro x; simp only [Matrix.mulVec, dotProduct, v_ext, X_vac]
          rw [Fintype.sum_prod_type_right, Finset.sum_eq_single vac₂]
          · simp
          · intro z _ hz; exact Finset.sum_eq_zero (fun _ _ => by simp [hz])
          · intro h; exact absurd (Finset.mem_univ vac₂) h
        calc ∑ x : ι₁, ‖(X_vac *ᵥ v) x‖ ^ 2
            = ∑ x : ι₁, ‖(X *ᵥ v_ext) (x, vac₂)‖ ^ 2 := Finset.sum_congr rfl (fun x _ => by rw [hslice x])
          _ ≤ ∑ z : ι₂, ∑ x : ι₁, ‖(X *ᵥ v_ext) (x, z)‖ ^ 2 :=
              Finset.single_le_sum (f := fun z => ∑ x : ι₁, ‖(X *ᵥ v_ext) (x, z)‖ ^ 2)
                (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (Finset.mem_univ vac₂)
      rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.one_mulVec, Complex.le_def] at hv_q ⊢
      have him_v : (star v ⬝ᵥ v).im = 0 := by
        simp only [dotProduct, Pi.star_apply, Complex.im_sum]
        exact Finset.sum_eq_zero (fun x _ => by rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_im])
      have him_Xv : (star v ⬝ᵥ ((X_vacᴴ * X_vac) *ᵥ v)).im = 0 := by
        rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.star_mulVec]
        simp only [dotProduct, Pi.star_apply, Complex.im_sum]
        exact Finset.sum_eq_zero (fun x _ => by rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_im])
      rw [hv_norm] at hv_q
      simp only [Complex.zero_re, Complex.zero_im, Complex.sub_re, Complex.sub_im, him_v, him_Xv, sub_self] at hv_q ⊢
      exact ⟨by linarith, trivial⟩
    -- Lift `1 - X_vacᴴ * X_vac ≥ 0` to `X_ext = X_vac ⊗ 1`!
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    let liftExt : Matrix (ι₁ × ι₂) (ι₁ × ι₂) ℂ :=
      fun a b => if a.2 = b.2 then ((1 : Matrix ι₁ ι₁ ℂ) - X_vacᴴ * X_vac) a.1 b.1 else 0
    have hXext_eq : (1 : Matrix (ι₁ × ι₂) (ι₁ × ι₂) ℂ) - X_extᴴ * X_ext = liftExt := by
      ext a b
      rw [Matrix.sub_apply, Matrix.mul_apply]; dsimp only [liftExt]
      by_cases h2 : a.2 = b.2
      · rw [if_pos h2, Matrix.sub_apply, Matrix.mul_apply]
        have h1eq : (1 : Matrix (ι₁ × ι₂) (ι₁ × ι₂) ℂ) a b = (1 : Matrix ι₁ ι₁ ℂ) a.1 b.1 := by
          by_cases h1 : a.1 = b.1
          · have hab : a = b := Prod.ext h1 h2
            rw [hab, Matrix.one_apply_eq, Matrix.one_apply_eq]
          · rw [Matrix.one_apply_ne (fun heq => h1 (congrArg Prod.fst heq)), Matrix.one_apply_ne h1]
        rw [h1eq]; congr 1
        rw [Fintype.sum_prod_type_right, Finset.sum_eq_single a.2]
        · refine Finset.sum_congr rfl (fun x _ => ?_)
          rw [Matrix.conjTranspose_apply, Matrix.conjTranspose_apply]
          dsimp only [X_ext]; rw [if_pos rfl, if_pos h2]
        · intro z _ hz
          refine Finset.sum_eq_zero (fun x _ => ?_)
          rw [Matrix.conjTranspose_apply]; dsimp only [X_ext]; rw [if_neg hz, star_zero, zero_mul]
        · intro h; exact absurd (Finset.mem_univ a.2) h
      · have hab : a ≠ b := fun heq => h2 (congrArg Prod.snd heq)
        rw [if_neg h2, Matrix.one_apply_ne hab, zero_sub, neg_eq_zero, Fintype.sum_prod_type_right]
        refine Finset.sum_eq_zero (fun z _ => Finset.sum_eq_zero (fun x _ => ?_))
        rw [Matrix.conjTranspose_apply]; dsimp only [X_ext]
        by_cases hz : z = a.2
        · subst hz; rw [if_pos rfl, if_neg h2, mul_zero]
        · rw [if_neg hz, star_zero, zero_mul]
    rw [hXext_eq]
    refine ⟨?_, fun v => ?_⟩
    · ext a b; rw [Matrix.conjTranspose_apply]; dsimp only [liftExt]
      by_cases h2 : a.2 = b.2
      · have hE := congrFun (congrFun hXvac_contr.isHermitian.eq a.1) b.1
        rw [if_pos h2.symm, if_pos h2]
        simpa [Matrix.conjTranspose_apply] using hE
      · rw [if_neg (Ne.symm h2), if_neg h2, star_zero]
    · have hdot : star v ⬝ᵥ (liftExt *ᵥ v) =
          ∑ z : ι₂, star (fun x => v (x, z)) ⬝ᵥ (((1 : Matrix ι₁ ι₁ ℂ) - X_vacᴴ * X_vac) *ᵥ (fun x => v (x, z))) := by
        simp only [dotProduct, Matrix.mulVec, Pi.star_apply, liftExt]
        rw [Fintype.sum_prod_type_right]
        refine Finset.sum_congr rfl (fun z _ => Finset.sum_congr rfl (fun x _ => ?_))
        congr 1
        rw [Fintype.sum_prod_type_right, Finset.sum_eq_single z]
        · simp
        · intro z' _ hz'; exact Finset.sum_eq_zero (fun _ _ => by simp [Ne.symm hz'])
        · intro h; exact absurd (Finset.mem_univ z) h
      rw [hdot]
      exact Finset.sum_nonneg (fun z _ => (Matrix.posSemidef_iff_dotProduct_mulVec.mp hXvac_contr).2 _)
  -- Key identity: `Tr(vacReplacementState vac₂ η * X) = Tr(η * X_ext)` and `Tr(η_proj * X) = Tr(η_proj * X_ext)`!
  have hrep_eq : Matrix.trace (vacReplacementState vac₂ η * X) = Matrix.trace (η * X_ext) := by
    have hL : Matrix.trace (vacReplacementState vac₂ η * X) =
        ∑ x : ι₁, ∑ y : ι₁, (∑ z : ι₂, η (x, z) (y, z)) * X (y, vac₂) (x, vac₂) := by
      unfold Matrix.trace Matrix.diag
      simp only [Matrix.mul_apply, vacReplacementState, innerMarginal]
      rw [Fintype.sum_prod_type_right, Finset.sum_eq_single vac₂]
      · refine Finset.sum_congr rfl (fun x _ => ?_)
        rw [Fintype.sum_prod_type_right, Finset.sum_eq_single vac₂]
        · simp
        · intro z _ hz; exact Finset.sum_eq_zero (fun y _ => by simp [hz])
        · intro h; exact absurd (Finset.mem_univ vac₂) h
      · intro z _ hz
        exact Finset.sum_eq_zero (fun x _ => Finset.sum_eq_zero (fun b _ => by simp [hz]))
      · intro h; exact absurd (Finset.mem_univ vac₂) h
    have hR : Matrix.trace (η * X_ext) =
        ∑ z : ι₂, ∑ x : ι₁, ∑ y : ι₁, η (x, z) (y, z) * X (y, vac₂) (x, vac₂) := by
      unfold Matrix.trace Matrix.diag
      rw [Fintype.sum_prod_type_right]
      refine Finset.sum_congr rfl (fun z _ => Finset.sum_congr rfl (fun x _ => ?_))
      rw [Matrix.mul_apply, Fintype.sum_prod_type_right, Finset.sum_eq_single z]
      · simp [X_ext, X_vac]
      · intro z' _ hz'; exact Finset.sum_eq_zero (fun y _ => by simp [X_ext, hz'])
      · intro h; exact absurd (Finset.mem_univ z) h
    rw [hL, hR]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun y _ => by rw [Finset.sum_mul])
  have hproj_eq : Matrix.trace (η_proj * X) = Matrix.trace (η_proj * X_ext) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    have hsupp : ∀ a b : ι₁ × ι₂, (a.2 ≠ vac₂ ∨ b.2 ≠ vac₂) → η_proj a b = 0 := by
      intro a b hne
      dsimp only [η_proj, P]
      simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, outerVacProj]
      rcases hne with ha | hb
      · rw [mul_eq_zero]; right
        refine Finset.sum_eq_zero (fun c _ => ?_)
        have h0 : ∑ d : ι₁ × ι₂, (if a = d ∧ a.2 = vac₂ then (1 : ℂ) else 0) * η d c = 0 :=
          Finset.sum_eq_zero (fun d _ => by simp [ha])
        rw [h0, zero_mul]
      · rw [mul_eq_zero]; right
        refine Finset.sum_eq_zero (fun c _ => ?_)
        by_cases hcb : c = b
        · subst hcb; simp [hb]
        · simp [hcb]
    refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
    by_cases h2 : a.2 = vac₂ ∧ b.2 = vac₂
    · rcases h2 with ⟨ha2, hb2⟩
      have ha_eq : (a.1, vac₂) = a := Prod.ext rfl ha2.symm
      have hb_eq : (b.1, vac₂) = b := Prod.ext rfl hb2.symm
      have hXeq : X b a = X_ext b a := by
        dsimp only [X_ext, X_vac]; rw [if_pos (hb2.trans ha2.symm), ha_eq, hb_eq]
      rw [hXeq]
    · have hne : a.2 ≠ vac₂ ∨ b.2 ≠ vac₂ := by
        by_contra hc; push Not at hc; exact h2 hc
      rw [hsupp a b hne, zero_mul, zero_mul]
  have h1 := hproj_diff X hX
  have h2 := hproj_diff X_ext hX_ext_contr
  rw [hrep_eq]
  calc ‖Matrix.trace (η * X) - Matrix.trace (η * X_ext)‖
      = ‖(Matrix.trace (η * X) - Matrix.trace (η_proj * X)) +
          (Matrix.trace (η_proj * X_ext) - Matrix.trace (η * X_ext))‖ := by
        rw [hproj_eq]; congr 1; ring
    _ ≤ ‖Matrix.trace (η * X) - Matrix.trace (η_proj * X)‖ +
        ‖Matrix.trace (η_proj * X_ext) - Matrix.trace (η * X_ext)‖ := norm_add_le _ _
    _ = ‖Matrix.trace (η * X) - Matrix.trace (η_proj * X)‖ +
        ‖Matrix.trace (η * X_ext) - Matrix.trace (η_proj * X_ext)‖ := by
        rw [norm_sub_rev (Matrix.trace (η_proj * X_ext))]
    _ ≤ 2 * Real.sqrt p + 2 * Real.sqrt p := add_le_add h1 h2
    _ = 4 * Real.sqrt p := by ring

end UniqueGroundState1DSpectralGap
