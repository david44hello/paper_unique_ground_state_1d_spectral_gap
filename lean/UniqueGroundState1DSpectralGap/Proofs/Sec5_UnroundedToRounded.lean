-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import UniqueGroundState1DSpectralGap.Proofs.Sec5_Rounding
public import UniqueGroundState1DSpectralGap.Proofs.Sec5_Window
public import UniqueGroundState1DSpectralGap.Defs.CitedInputs

@[expose] public section

namespace UniqueGroundState1DSpectralGap

open scoped BigOperators Matrix ComplexOrder
open Filter Topology

/-! ## Section 5 Pure-Mathlib Deductions: Eq. (13) Compression & Unrounded-to-Rounded Circuit Bounds

Proves **100% unconditionally in pure Mathlib** (zero external inputs):
1. **Per-term truncation → Eq. (13) compression (`eq13_compression_of_per_term_truncation`):**
   From Li–Zou's per-term truncation bound `‖T_L p_x^{dbl} T_L^* - V_{L,s} p_x^{dbl} V_{L,s}^*‖ ≤ C₁ e^{-c₁ s}`
   for all `x : Fin L`, charges BOTH centering errors (`≤ 2 C₁ e^{-c₁ s}` per term), sums over `L`
   terms, and compresses by the vacuum-padding isometry `J` onto the aligned `m`-block window to obtain
   `‖J^* K_L J - J^* (∑_x B_x^{centered}) J‖ ≤ 2 C₁ L e^{-c₁ s}` (TeX Eq. (13), lines 960–986).
2. **Eq. (13) → Vacuum residual & window-operator bounds (`unrounded_vac_and_window_bounds_of_eq13`):**
   From Eq. (13) (`‖K_win - W_m(a₀)‖ ≤ δ_s`, `K_win |0^m⟩ = 0`) and `Sec5_Rounding`'s
   `windowOp_shiftedEdge` + `residualVacVec_norm_sq_le_windowOp_vac`, proves:
   - `‖residualVacVec hD a₀‖² ≤ δ_s²`,
   - `‖W_m(j₀) - K_win‖ ≤ (m + 2) δ_s` (as `PosSemidef` matrix inequalities).
3. **Gram–Schmidt algebraic circuit rounding (`round_unrounded_circuit_of_eq13`):**
   Using `exists_algebraic_unitary_close` (`Sec5_Rounding.lean`) and continuity of finite gate
   products, `computedEdgeMatrix`, `vacuumFreeEdge`, `residualVacVec`, and `windowOp`, rounds ANY
   `UnroundedPeriodicCircuit spec` satisfying Eq. (13) to an ACTUAL algebraic `PeriodicCircuit spec`
   satisfying ALL FOUR conclusions of `LiZouDisentanglingInput.truncated_periodic_circuits` with
   arbitrary prescribed slack `t > 0`! -/

/-! ### Part 1: Entrywise-norm → `PosSemidef` bound, `PosSemidef` compression, and `≤` `vacPerturb` bound -/

private theorem hermitian_quadForm_im_zero' {ι : Type*} [Fintype ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (ψ : ι → ℂ) :
    (star ψ ⬝ᵥ (A *ᵥ ψ)).im = 0 := by
  have hstar : star (star ψ ⬝ᵥ (A *ᵥ ψ)) = star ψ ⬝ᵥ (A *ᵥ ψ) := by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_sum, star_mul, star_star, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
    have hE := congrFun (congrFun hA.eq i) j
    simp only [Matrix.conjTranspose_apply] at hE
    rw [hE]; ring
  exact Complex.conj_eq_iff_im.mp (by simpa [Complex.star_def] using hstar)

/-- Any Hermitian matrix `H` on a finite type `ι` with all entries `‖H σ τ‖ ≤ δ` satisfies
`((δ * card ι) • 1 ± H).PosSemidef`. -/
theorem posSemidef_of_entrywise_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) {δ : ℝ} (hδ : 0 ≤ δ)
    (hent : ∀ σ τ, ‖H σ τ‖ ≤ δ) :
    (((δ * (Fintype.card ι : ℝ) : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) - H).PosSemidef ∧
    (((δ * (Fintype.card ι : ℝ) : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) + H).PosSemidef := by
  let B : ℝ := δ * (Fintype.card ι : ℝ)
  have hquad : ∀ ψ : ι → ℂ, |(star ψ ⬝ᵥ (H *ᵥ ψ)).re| ≤ B * ∑ σ : ι, ‖ψ σ‖ ^ 2 := by
    intro ψ
    have h1 : |(star ψ ⬝ᵥ (H *ᵥ ψ)).re| ≤ ‖star ψ ⬝ᵥ (H *ᵥ ψ)‖ := Complex.abs_re_le_norm _
    have h2 : ‖star ψ ⬝ᵥ (H *ᵥ ψ)‖ ≤ ∑ σ : ι, ∑ τ : ι, ‖ψ σ‖ * δ * ‖ψ τ‖ := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
      calc ‖∑ σ : ι, ∑ τ : ι, star (ψ σ) * (H σ τ * ψ τ)‖
          ≤ ∑ σ : ι, ‖∑ τ : ι, star (ψ σ) * (H σ τ * ψ τ)‖ := norm_sum_le _ _
        _ ≤ ∑ σ : ι, ∑ τ : ι, ‖star (ψ σ) * (H σ τ * ψ τ)‖ :=
            Finset.sum_le_sum (fun σ _ => norm_sum_le _ _)
        _ ≤ ∑ σ : ι, ∑ τ : ι, ‖ψ σ‖ * δ * ‖ψ τ‖ := by
            refine Finset.sum_le_sum (fun σ _ => Finset.sum_le_sum (fun τ _ => ?_))
            rw [norm_mul, norm_mul, norm_star]
            have hle := hent σ τ
            have hmul : ‖H σ τ‖ * ‖ψ τ‖ ≤ δ * ‖ψ τ‖ := mul_le_mul_of_nonneg_right hle (norm_nonneg _)
            calc ‖ψ σ‖ * (‖H σ τ‖ * ‖ψ τ‖) ≤ ‖ψ σ‖ * (δ * ‖ψ τ‖) :=
                  mul_le_mul_of_nonneg_left hmul (norm_nonneg _)
              _ = ‖ψ σ‖ * δ * ‖ψ τ‖ := by ring
    have h3 : ∑ σ : ι, ∑ τ : ι, ‖ψ σ‖ * δ * ‖ψ τ‖ = δ * (∑ σ : ι, ‖ψ σ‖) ^ 2 := by
      rw [sq, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun σ _ => ?_)
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun τ _ => by ring)
    have hCS : (∑ σ : ι, ‖ψ σ‖) ^ 2 ≤ (Fintype.card ι : ℝ) * ∑ σ : ι, ‖ψ σ‖ ^ 2 := by
      have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι) (fun _ => (1 : ℝ)) (fun σ => ‖ψ σ‖)
      simpa using h
    have h4 : δ * (∑ σ : ι, ‖ψ σ‖) ^ 2 ≤ B * ∑ σ : ι, ‖ψ σ‖ ^ 2 := by
      dsimp only [B]
      calc δ * (∑ σ : ι, ‖ψ σ‖) ^ 2 ≤ δ * ((Fintype.card ι : ℝ) * ∑ σ : ι, ‖ψ σ‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hCS hδ
        _ = δ * (Fintype.card ι : ℝ) * ∑ σ : ι, ‖ψ σ‖ ^ 2 := by ring
    linarith
  have hnorm_dot : ∀ ψ : ι → ℂ,
      star ψ ⬝ᵥ ((((B : ℝ) : ℂ) • (1 : Matrix ι ι ℂ)) *ᵥ ψ) =
        ((B * ∑ σ : ι, ‖ψ σ‖ ^ 2 : ℝ) : ℂ) := by
    intro ψ
    rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
    conv_rhs => rw [Complex.ofReal_mul, Complex.ofReal_sum]
    congr 1
    simp only [dotProduct, Pi.star_apply]
    refine Finset.sum_congr rfl (fun σ _ => ?_)
    rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow]
  have h1H : ((B : ℂ) • (1 : Matrix ι ι ℂ)).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
      Complex.star_def, Complex.conj_ofReal]
  constructor
  · rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨h1H.sub hH, fun ψ => ?_⟩
    change 0 ≤ star ψ ⬝ᵥ ((((B : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) - H) *ᵥ ψ)
    rw [Matrix.sub_mulVec, dotProduct_sub, hnorm_dot, Complex.le_def]
    simp only [Complex.zero_re, Complex.zero_im, Complex.sub_re, Complex.sub_im,
      Complex.ofReal_re, Complex.ofReal_im, hermitian_quadForm_im_zero' hH ψ, sub_self]
    exact ⟨by linarith [(abs_le.mp (hquad ψ)).2], trivial⟩
  · rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨h1H.add hH, fun ψ => ?_⟩
    change 0 ≤ star ψ ⬝ᵥ ((((B : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) + H) *ᵥ ψ)
    rw [Matrix.add_mulVec, dotProduct_add, hnorm_dot, Complex.le_def]
    simp only [Complex.zero_re, Complex.zero_im, Complex.add_re, Complex.add_im,
      Complex.ofReal_re, Complex.ofReal_im, hermitian_quadForm_im_zero' hH ψ, add_zero]
    exact ⟨by linarith [(abs_le.mp (hquad ψ)).1], trivial⟩

/-- `PosSemidef` bound for `vacPerturb` under non-strict `∑ ‖z σ‖² ≤ δ²` (`0 ≤ δ`). -/
theorem vacPerturb_posSemidef_bounds_le {D : ℕ} (hD : 0 < D) {a : LocalObs D 2}
    (h00 : a (fun _ => ⟨0, hD⟩) (fun _ => ⟨0, hD⟩) = 0) {δ : ℝ} (hδ : 0 ≤ δ)
    (hz : ∑ σ : Fin 2 → Fin D, ‖residualVacVec hD a σ‖ ^ 2 ≤ δ ^ 2) :
    (((δ : ℂ) • (1 : LocalObs D 2) - vacPerturb hD a).PosSemidef ∧
     ((δ : ℂ) • (1 : LocalObs D 2) + vacPerturb hD a).PosSemidef) := by
  have hV_herm := vacPerturb_isHermitian hD a
  have h1H : ((δ : ℂ) • (1 : LocalObs D 2)).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
      Complex.star_def, Complex.conj_ofReal]
  have hstep : ∀ η : ℝ, 0 < η →
      ((((δ + η : ℝ) : ℂ) • (1 : LocalObs D 2) - vacPerturb hD a).PosSemidef ∧
       (((δ + η : ℝ) : ℂ) • (1 : LocalObs D 2) + vacPerturb hD a).PosSemidef) := fun η hη =>
    vacPerturb_posSemidef_bounds hD h00 (by linarith) (lt_of_le_of_lt hz (by nlinarith))
  have hnorm_dot : ∀ (r : ℝ) (ψ : (Fin 2 → Fin D) → ℂ),
      star ψ ⬝ᵥ (((r : ℂ) • (1 : LocalObs D 2)) *ᵥ ψ) =
        ((r * ∑ σ : Fin 2 → Fin D, ‖ψ σ‖ ^ 2 : ℝ) : ℂ) := by
    intro r ψ
    rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul,
      Complex.ofReal_mul, Complex.ofReal_sum]
    congr 1
    simp only [dotProduct, Pi.star_apply]
    refine Finset.sum_congr rfl (fun σ _ => ?_)
    rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow]
  constructor
  · rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨h1H.sub hV_herm, fun ψ => ?_⟩
    rw [Matrix.sub_mulVec, dotProduct_sub, hnorm_dot, Complex.le_def]
    simp only [Complex.zero_re, Complex.zero_im, Complex.sub_re, Complex.sub_im,
      Complex.ofReal_re, Complex.ofReal_im, hermitian_quadForm_im_zero' hV_herm ψ, sub_self]
    refine ⟨?_, trivial⟩
    have hnn : 0 ≤ ∑ σ : Fin 2 → Fin D, ‖ψ σ‖ ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    by_contra hlt; push Not at hlt
    let S := ∑ σ : Fin 2 → Fin D, ‖ψ σ‖ ^ 2
    have hS_pos : 0 < S := by
      by_contra hS0; push Not at hS0
      have hS_eq : S = 0 := le_antisymm hS0 hnn
      have hψ0 : ψ = 0 := by
        funext σ
        have hle := Finset.single_le_sum (f := fun x => ‖ψ x‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ σ)
        have h0 : ‖ψ σ‖ ^ 2 = 0 := le_antisymm (hS_eq ▸ hle) (sq_nonneg _)
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp h0)
      rw [hψ0] at hlt; simp at hlt
    let η := ((star ψ ⬝ᵥ (vacPerturb hD a *ᵥ ψ)).re - δ * S) / (2 * S)
    have hη_pos : 0 < η := div_pos (by linarith) (by positivity)
    have hη_psd := (Matrix.posSemidef_iff_dotProduct_mulVec.mp (hstep η hη_pos).1).2 ψ
    rw [Matrix.sub_mulVec, dotProduct_sub, hnorm_dot, Complex.le_def] at hη_psd
    simp only [Complex.zero_re, Complex.sub_re, Complex.ofReal_re] at hη_psd
    have hmul : η * S = ((star ψ ⬝ᵥ (vacPerturb hD a *ᵥ ψ)).re - δ * S) / 2 := by
      dsimp only [η]; field_simp [ne_of_gt hS_pos]
    dsimp only [S] at hmul; linarith
  · rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨h1H.add hV_herm, fun ψ => ?_⟩
    rw [Matrix.add_mulVec, dotProduct_add, hnorm_dot, Complex.le_def]
    simp only [Complex.zero_re, Complex.zero_im, Complex.add_re, Complex.add_im,
      Complex.ofReal_re, Complex.ofReal_im, hermitian_quadForm_im_zero' hV_herm ψ, add_zero]
    refine ⟨?_, trivial⟩
    have hnn : 0 ≤ ∑ σ : Fin 2 → Fin D, ‖ψ σ‖ ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    by_contra hlt; push Not at hlt
    let S := ∑ σ : Fin 2 → Fin D, ‖ψ σ‖ ^ 2
    have hS_pos : 0 < S := by
      by_contra hS0; push Not at hS0
      have hS_eq : S = 0 := le_antisymm hS0 hnn
      have hψ0 : ψ = 0 := by
        funext σ
        have hle := Finset.single_le_sum (f := fun x => ‖ψ x‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ σ)
        have h0 : ‖ψ σ‖ ^ 2 = 0 := le_antisymm (hS_eq ▸ hle) (sq_nonneg _)
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp h0)
      rw [hψ0] at hlt; simp at hlt
    let η := (-(star ψ ⬝ᵥ (vacPerturb hD a *ᵥ ψ)).re - δ * S) / (2 * S)
    have hη_pos : 0 < η := div_pos (by linarith) (by positivity)
    have hη_psd := (Matrix.posSemidef_iff_dotProduct_mulVec.mp (hstep η hη_pos).2).2 ψ
    rw [Matrix.add_mulVec, dotProduct_add, hnorm_dot, Complex.le_def] at hη_psd
    simp only [Complex.zero_re, Complex.add_re, Complex.ofReal_re] at hη_psd
    have hmul : η * S = (-(star ψ ⬝ᵥ (vacPerturb hD a *ᵥ ψ)).re - δ * S) / 2 := by
      dsimp only [η]; field_simp [ne_of_gt hS_pos]
    dsimp only [S] at hmul; linarith

/-- Principal submatrix compression preserves `PosSemidef`. -/
theorem submatrix_compress_posSemidef {α β : Type*} [Fintype α] [Fintype β]
    (f : α → β) {A : Matrix β β ℂ} (hA : A.PosSemidef) :
    (A.submatrix f f).PosSemidef :=
  hA.submatrix f

/-- Operator norm bound `‖A v‖² ≤ δ² ‖v‖²` from `(δ • 1 ± A).PosSemidef`! -/
theorem norm_sq_mulVec_le_of_posSemidef_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} {δ : ℝ} (hδ : 0 ≤ δ)
    (hup : ((δ : ℂ) • (1 : Matrix ι ι ℂ) - A).PosSemidef)
    (hlo : ((δ : ℂ) • (1 : Matrix ι ι ℂ) + A).PosSemidef)
    (v : ι → ℂ) :
    ∑ σ : ι, ‖(A *ᵥ v) σ‖ ^ 2 ≤ δ ^ 2 * ∑ σ : ι, ‖v σ‖ ^ 2 := by
  have h1H : ((δ : ℂ) • (1 : Matrix ι ι ℂ)).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
      Complex.star_def, Complex.conj_ofReal]
  have hA : A.IsHermitian := by
    have h := hlo.isHermitian.sub h1H
    have heq : ((δ : ℂ) • (1 : Matrix ι ι ℂ) + A) - (δ : ℂ) • 1 = A := by abel
    rwa [heq] at h
  -- Diagonalize `A`: every eigenvalue satisfies `|λ_j| ≤ δ`, so `‖A v‖² = ∑ λ_j² |c_j|² ≤ δ² ∑ |c_j|² = δ² ‖v‖²`!
  have heig_le : ∀ j : ι, |hA.eigenvalues j| ≤ δ := by
    intro j
    let u : ι → ℂ := ⇑(hA.eigenvectorBasis j)
    have hu_unit : star u ⬝ᵥ u = 1 := by
      have hnorm := hA.eigenvectorBasis.orthonormal.1 j
      have h1 := EuclideanSpace.inner_eq_star_dotProduct (hA.eigenvectorBasis j) (hA.eigenvectorBasis j)
      have h2 : inner ℂ (hA.eigenvectorBasis j) (hA.eigenvectorBasis j) = (1 : ℂ) := by
        rw [inner_self_eq_norm_sq_to_K, hnorm]; simp
      rw [h2, dotProduct_comm] at h1; exact h1.symm
    have hAu : A *ᵥ u = (hA.eigenvalues j : ℂ) • u := by
      simpa [u, RCLike.real_smul_eq_coe_smul] using hA.mulVec_eigenvectorBasis j
    have h1 := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hup).2 u
    have h2 := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hlo).2 u
    rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec, hAu,
      dotProduct_smul, dotProduct_smul, hu_unit, smul_eq_mul, smul_eq_mul, mul_one, mul_one, Complex.le_def] at h1
    rw [Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, Matrix.one_mulVec, hAu,
      dotProduct_smul, dotProduct_smul, hu_unit, smul_eq_mul, smul_eq_mul, mul_one, mul_one, Complex.le_def] at h2
    simp only [Complex.zero_re, Complex.sub_re, Complex.add_re, Complex.ofReal_re] at h1 h2
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  let vE : EuclideanSpace ℂ ι := WithLp.toLp 2 v
  have hrepr : v = ∑ j : ι, inner ℂ (hA.eigenvectorBasis j) vE • ⇑(hA.eigenvectorBasis j) := by
    ext σ
    have h := congrArg (fun x : EuclideanSpace ℂ ι => x σ) (hA.eigenvectorBasis.sum_repr' vE).symm
    simpa [vE, Finset.sum_apply] using h
  have hAv : A *ᵥ v = ∑ j : ι, ((hA.eigenvalues j : ℂ) * inner ℂ (hA.eigenvectorBasis j) vE) •
      ⇑(hA.eigenvectorBasis j) := by
    conv_lhs => rw [hrepr]
    rw [Matrix.mulVec_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    have h1 := hA.mulVec_eigenvectorBasis j
    rw [Matrix.mulVec_smul, h1, RCLike.real_smul_eq_coe_smul (K := ℂ), smul_smul, mul_comm]; rfl
  have hdot_ortho : ∀ j₁ j₂ : ι,
      star (⇑(hA.eigenvectorBasis j₁) : ι → ℂ) ⬝ᵥ ⇑(hA.eigenvectorBasis j₂) =
        if j₁ = j₂ then 1 else 0 := by
    intro j₁ j₂
    have h1 := EuclideanSpace.inner_eq_star_dotProduct (hA.eigenvectorBasis j₁) (hA.eigenvectorBasis j₂)
    have h2 : inner ℂ (hA.eigenvectorBasis j₁) (hA.eigenvectorBasis j₂) = if j₁ = j₂ then 1 else 0 := by
      by_cases h : j₁ = j₂
      · subst h; rw [if_pos rfl, inner_self_eq_norm_sq_to_K, hA.eigenvectorBasis.orthonormal.1 j₁]; simp
      · rw [if_neg h]; exact hA.eigenvectorBasis.orthonormal.2 h
    rw [h2, dotProduct_comm] at h1; exact h1.symm
  have hparseval : ∀ c : ι → ℂ,
      ∑ σ : ι, ‖(∑ j : ι, c j • (⇑(hA.eigenvectorBasis j) : ι → ℂ)) σ‖ ^ 2 =
        ∑ j : ι, ‖c j‖ ^ 2 := by
    intro c
    let w : ι → ℂ := ∑ j : ι, c j • (⇑(hA.eigenvectorBasis j) : ι → ℂ)
    have h1 : star w ⬝ᵥ w = ((∑ σ : ι, ‖w σ‖ ^ 2 : ℝ) : ℂ) := by
      simp only [dotProduct, Pi.star_apply, Complex.ofReal_sum]
      refine Finset.sum_congr rfl (fun σ _ => ?_)
      rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow]
    have h2 : star w ⬝ᵥ w = ((∑ j : ι, ‖c j‖ ^ 2 : ℝ) : ℂ) := by
      dsimp only [w]
      rw [star_sum, sum_dotProduct, Complex.ofReal_sum]
      refine Finset.sum_congr rfl (fun j₁ _ => ?_)
      rw [star_smul, smul_dotProduct, dotProduct_sum, Finset.sum_eq_single j₁]
      · rw [dotProduct_smul, hdot_ortho j₁ j₁, if_pos rfl, smul_eq_mul, smul_eq_mul, mul_one,
          Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow]
      · intro j₂ _ hj₂; rw [dotProduct_smul, hdot_ortho j₁ j₂, if_neg (Ne.symm hj₂), smul_eq_mul, mul_zero]
      · intro h; exact absurd (Finset.mem_univ j₁) h
    have hre := congrArg Complex.re (h1.symm.trans h2)
    simpa only [Complex.ofReal_re] using hre
  have hv_norm : ∑ σ : ι, ‖v σ‖ ^ 2 = ∑ j : ι, ‖inner ℂ (hA.eigenvectorBasis j) vE‖ ^ 2 := by
    conv_lhs => rw [hrepr]
    exact hparseval _
  have hAv_norm : ∑ σ : ι, ‖(A *ᵥ v) σ‖ ^ 2 =
      ∑ j : ι, hA.eigenvalues j ^ 2 * ‖inner ℂ (hA.eigenvectorBasis j) vE‖ ^ 2 := by
    rw [hAv, hparseval]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [hAv_norm, hv_norm, Finset.mul_sum]
  refine Finset.sum_le_sum (fun j _ => ?_)
  have hsq : hA.eigenvalues j ^ 2 ≤ δ ^ 2 := by
    have := heig_le j
    rw [← sq_abs (hA.eigenvalues j)]
    exact pow_le_pow_left₀ (abs_nonneg _) this 2
  exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)

/-! ### Part 2: Per-Term Truncation → Finite-Ring Eq. (13) Compression (TeX 960–986) -/

/-- **TeX Eq. (13) Finite-Ring Compression from Li–Zou Per-Term Truncation (100% pure Mathlib):**
Given `L` Hermitian exact conjugated terms `A x` (`T_L p_x^{dbl} T_L^*`) and `L` Hermitian
truncated terms `B x` (`V_{L,s} p_x^{dbl} V_{L,s}^*`) on any finite Hilbert space `ι` with
reference vacuum `vac : ι`, if each term satisfies the per-term Li–Zou (90) bound
`‖A x - B x‖ ≤ η` (as `PosSemidef` matrices `η • 1 ± (A x - B x) ≥ 0`), then:
1. Centering each term by its vacuum expectation costs at most `2 * η` per term (`‖(A x - ⟨vac, A x vac⟩) - (B x - ⟨vac, B x vac⟩)‖ ≤ 2 * η`);
2. Summing over all `L` terms and compressing by ANY embedding `J : α → ι` (e.g. padding an
   aligned `m`-block window by `|0⟩` outside) yields the exact Eq. (13) bound:
   ```
     ((2 * η * L) • 1 ± (K_win - W_trunc)).PosSemidef
   ```
   where `K_win = (∑ x, (A x - A x vac vac • 1)).submatrix J J` and
   `W_trunc = (∑ x, (B x - B x vac vac • 1)).submatrix J J`! -/
theorem eq13_compression_of_per_term_truncation {ι α : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype α] [DecidableEq α] (L : ℕ) (vac : ι) (J : α → ι) (hJ_inj : Function.Injective J)
    (A B : Fin L → Matrix ι ι ℂ) {η : ℝ} (hη : 0 ≤ η)
    (hper : ∀ x : Fin L,
      ((η : ℂ) • (1 : Matrix ι ι ℂ) - (A x - B x)).PosSemidef ∧
      ((η : ℂ) • (1 : Matrix ι ι ℂ) + (A x - B x)).PosSemidef) :
    let K_L : Matrix ι ι ℂ := ∑ x : Fin L, (A x - A x vac vac • (1 : Matrix ι ι ℂ))
    let B_L : Matrix ι ι ℂ := ∑ x : Fin L, (B x - B x vac vac • (1 : Matrix ι ι ℂ))
    let K_win : Matrix α α ℂ := K_L.submatrix J J
    let W_trunc : Matrix α α ℂ := B_L.submatrix J J
    (((2 * η * (L : ℝ) : ℝ) : ℂ) • (1 : Matrix α α ℂ) - (K_win - W_trunc)).PosSemidef ∧
    (((2 * η * (L : ℝ) : ℝ) : ℂ) • (1 : Matrix α α ℂ) + (K_win - W_trunc)).PosSemidef := by
  intro K_L B_L K_win W_trunc
  have hterm : ∀ x : Fin L,
      let D := (A x - A x vac vac • (1 : Matrix ι ι ℂ)) - (B x - B x vac vac • (1 : Matrix ι ι ℂ))
      (((2 * η : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) - D).PosSemidef ∧
      (((2 * η : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) + D).PosSemidef := by
    intro x D
    have h1 := (hper x).1
    have h2 := (hper x).2
    let e_vac : ι → ℂ := Pi.single vac 1
    have hv_dot : star e_vac ⬝ᵥ e_vac = 1 := by simp [e_vac, dotProduct, Pi.single_apply]
    have hv_mat : ∀ M : Matrix ι ι ℂ, star e_vac ⬝ᵥ (M *ᵥ e_vac) = M vac vac := fun M => by
      simp [e_vac, dotProduct, Matrix.mulVec, Pi.single_apply]
    have hq1 := (Matrix.posSemidef_iff_dotProduct_mulVec.mp h1).2 e_vac
    have hq2 := (Matrix.posSemidef_iff_dotProduct_mulVec.mp h2).2 e_vac
    rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul,
      hv_dot, hv_mat, smul_eq_mul, mul_one, Complex.le_def] at hq1
    rw [Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul,
      hv_dot, hv_mat, smul_eq_mul, mul_one, Complex.le_def] at hq2
    simp only [Complex.zero_re, Complex.zero_im, Complex.sub_re, Complex.sub_im,
      Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, zero_sub, zero_add] at hq1 hq2
    have hdiff_im : ((A x - B x) vac vac).im = 0 := by linarith [hq1.2, hq2.2]
    have hdiff_eq : (A x - B x) vac vac = (((A x - B x) vac vac).re : ℂ) := by
      apply Complex.ext
      · rfl
      · simpa using hdiff_im
    have hscal_psd : ∀ r : ℝ, 0 ≤ r → ((r : ℂ) • (1 : Matrix ι ι ℂ)).PosSemidef := by
      intro r hr
      rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨by rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
        Complex.star_def, Complex.conj_ofReal], fun v => ?_⟩
      rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
      have hv_sum : star v ⬝ᵥ v = ((∑ σ : ι, ‖v σ‖ ^ 2 : ℝ) : ℂ) := by
        simp only [dotProduct, Pi.star_apply, Complex.ofReal_sum]
        refine Finset.sum_congr rfl (fun σ _ => ?_)
        rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow]
      rw [hv_sum, ← Complex.ofReal_mul, Complex.le_def]
      exact ⟨mul_nonneg hr (Finset.sum_nonneg (fun _ _ => sq_nonneg _)), rfl⟩
    have hD_eq : D = (A x - B x) - ((A x - B x) vac vac) • (1 : Matrix ι ι ℂ) := by
      dsimp only [D]; rw [Matrix.sub_apply, sub_smul]; abel
    constructor
    · have hcomb : (((2 * η : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) - D) =
          ((η : ℂ) • 1 - (A x - B x)) + (((η + ((A x - B x) vac vac).re : ℝ) : ℂ) • 1) := by
        conv_lhs => rw [hD_eq, hdiff_eq]
        ext σ τ
        simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
          Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_add]; ring
      rw [hcomb]; exact h1.add (hscal_psd _ (by linarith [hq2.1]))
    · have hcomb : (((2 * η : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) + D) =
          ((η : ℂ) • 1 + (A x - B x)) + (((η - ((A x - B x) vac vac).re : ℝ) : ℂ) • 1) := by
        conv_lhs => rw [hD_eq, hdiff_eq]
        ext σ τ
        simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
          Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_sub]; ring
      rw [hcomb]; exact h2.add (hscal_psd _ (by linarith [hq1.1]))
  have hsum_psd : ∀ (s : Finset (Fin L)) (f : Fin L → Matrix ι ι ℂ),
      (∀ x ∈ s, (f x).PosSemidef) → (∑ x ∈ s, f x).PosSemidef := by
    intro s f hf; classical
    induction s using Finset.induction with
    | empty => simpa using Matrix.PosSemidef.zero
    | insert x s hx ih =>
      rw [Finset.sum_insert hx]
      exact (hf x (Finset.mem_insert_self x s)).add (ih (fun y hy => hf y (Finset.mem_insert_of_mem hy)))
  have hsub_one : (1 : Matrix ι ι ℂ).submatrix J J = (1 : Matrix α α ℂ) := by
    ext σ τ; simp [Matrix.submatrix_apply, Matrix.one_apply, hJ_inj.eq_iff]
  constructor
  · have hbig : (((2 * η * (L : ℝ) : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) - (K_L - B_L)).PosSemidef := by
      have heq : (((2 * η * (L : ℝ) : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) - (K_L - B_L)) =
          ∑ x : Fin L, (((2 * η : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) -
            ((A x - A x vac vac • 1) - (B x - B x vac vac • 1))) := by
        dsimp only [K_L, B_L]
        ext σ τ
        simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul,
          Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_natCast]
        ring
      rw [heq]; exact hsum_psd Finset.univ _ (fun x _ => (hterm x).1)
    have hcomp := hbig.submatrix J
    simpa [K_win, W_trunc, Matrix.submatrix_sub, Matrix.submatrix_smul, hsub_one] using hcomp
  · have hbig : (((2 * η * (L : ℝ) : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) + (K_L - B_L)).PosSemidef := by
      have heq : (((2 * η * (L : ℝ) : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) + (K_L - B_L)) =
          ∑ x : Fin L, (((2 * η : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) +
            ((A x - A x vac vac • 1) - (B x - B x vac vac • 1))) := by
        dsimp only [K_L, B_L]
        ext σ τ
        simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul,
          Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_natCast]
        ring
      rw [heq]; exact hsum_psd Finset.univ _ (fun x _ => (hterm x).2)
    have hcomp := hbig.submatrix J
    simpa [K_win, W_trunc, Matrix.submatrix_add, Matrix.submatrix_sub, Matrix.submatrix_smul, hsub_one] using hcomp

/-! ### Part 3: Unrounded Eq. (13) → `‖z₀‖ ≤ δ_s` and `‖W_m(j₀) - K_win‖ ≤ (m + 2) δ_s` -/

private theorem embedSubinterval_posSemidef_sec5 {d len r : ℕ} (off : ℕ) (hoff : off + r ≤ len)
    {A : LocalObs d r} (hA : A.PosSemidef) :
    (embedSubinterval off hoff A).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨by
    ext σ τ; simp only [Matrix.conjTranspose_apply, embedSubinterval]
    split_ifs with h1 h2 h2
    · have hE := congrFun (congrFun hA.isHermitian.eq
        (fun j => σ ⟨off + j.val, by have := j.isLt; omega⟩))
        (fun j => τ ⟨off + j.val, by have := j.isLt; omega⟩)
      simpa [Matrix.conjTranspose_apply] using hE
    · exact absurd (fun k hk => (h1 k hk).symm) h2
    · exact absurd (fun k hk => (h2 k hk).symm) h1
    · simp, fun ψ => ?_⟩
  let lift (env : { k : Fin len // k.val < off ∨ off + r ≤ k.val } → Fin d)
      (c : Fin r → Fin d) : Fin len → Fin d := fun k =>
    if hk : off ≤ k.val ∧ k.val < off + r then c ⟨k.val - off, by omega⟩
    else env ⟨k, by omega⟩
  let e : ({ k : Fin len // k.val < off ∨ off + r ≤ k.val } → Fin d) × (Fin r → Fin d) ≃
      (Fin len → Fin d) :=
    { toFun := fun p => lift p.1 p.2
      invFun := fun σ => (fun k => σ k.val, fun j => σ ⟨off + j.val, by have := j.isLt; omega⟩)
      left_inv := fun ⟨env, c⟩ => by
        apply Prod.ext
        · funext k; have hnot : ¬ (off ≤ k.val.val ∧ k.val.val < off + r) := by have := k.property; omega
          simp [lift, hnot]
        · funext j; have hc : off ≤ off + j.val ∧ off + j.val < off + r :=
            ⟨Nat.le_add_right _ _, Nat.add_lt_add_left j.isLt off⟩
          simp [lift, hc]
      right_inv := fun σ => by
        funext k; dsimp only [lift]; split_ifs with hk
        · congr 1; exact Fin.ext (Nat.add_sub_of_le hk.1)
        · rfl }
  have hdot : star ψ ⬝ᵥ (embedSubinterval off hoff A *ᵥ ψ) =
      ∑ env : { k : Fin len // k.val < off ∨ off + r ≤ k.val } → Fin d,
        star (fun c => ψ (lift env c)) ⬝ᵥ (A *ᵥ (fun c => ψ (lift env c))) := by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
    rw [← e.sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun env _ => Finset.sum_congr rfl (fun c₁ _ => ?_))
    rw [← e.sum_comp, Fintype.sum_prod_type, Finset.sum_eq_single env]
    · refine Finset.sum_congr rfl (fun c₂ _ => ?_)
      have hout : ∀ k : Fin len, (k.val < off ∨ off + r ≤ k.val) → lift env c₁ k = lift env c₂ k := by
        intro k hk; have hnot : ¬ (off ≤ k.val ∧ k.val < off + r) := by omega
        dsimp only [lift]; rw [dif_neg hnot, dif_neg hnot]
      have h1 : (fun j : Fin r => lift env c₁ ⟨off + j.val, by have := j.isLt; omega⟩) = c₁ := by
        funext j; have hc : off ≤ off + j.val ∧ off + j.val < off + r :=
          ⟨Nat.le_add_right _ _, Nat.add_lt_add_left j.isLt off⟩
        simp [lift, hc]
      have h2 : (fun j : Fin r => lift env c₂ ⟨off + j.val, by have := j.isLt; omega⟩) = c₂ := by
        funext j; have hc : off ≤ off + j.val ∧ off + j.val < off + r :=
          ⟨Nat.le_add_right _ _, Nat.add_lt_add_left j.isLt off⟩
        simp [lift, hc]
      change star (ψ (lift env c₁)) * (embedSubinterval off hoff A (lift env c₁) (lift env c₂) * ψ (lift env c₂)) = _
      unfold embedSubinterval
      rw [if_pos hout, h1, h2]
    · intro env' _ hne
      refine Finset.sum_eq_zero (fun c₂ _ => ?_)
      have hnot : ¬ ∀ k : Fin len, (k.val < off ∨ off + r ≤ k.val) → lift env c₁ k = lift env' c₂ k := by
        intro hall; apply hne; funext k
        have hk := hall k.val k.property
        have hnf : ¬ (off ≤ k.val.val ∧ k.val.val < off + r) := by have := k.property; omega
        simpa [lift, hnf] using hk.symm
      change star (ψ (lift env c₁)) * (embedSubinterval off hoff A (lift env c₁) (lift env' c₂) * ψ (lift env' c₂)) = 0
      unfold embedSubinterval; rw [if_neg hnot, zero_mul, mul_zero]
    · intro h; exact absurd (Finset.mem_univ env) h
  rw [hdot]
  exact Finset.sum_nonneg (fun env _ => (Matrix.posSemidef_iff_dotProduct_mulVec.mp hA).2 _)

private theorem embedSubinterval_one_sec5 {d len r : ℕ} (off : ℕ) (hoff : off + r ≤ len) :
    embedSubinterval off hoff (1 : LocalObs d r) = (1 : LocalObs d len) := by
  ext σ τ; unfold embedSubinterval
  by_cases hστ : σ = τ
  · subst hστ; simp
  · rw [Matrix.one_apply_ne hστ]
    split_ifs with hout
    · have ⟨k, hk⟩ : ∃ k, σ k ≠ τ k := Function.ne_iff.mp hστ
      have hkin : off ≤ k.val ∧ k.val < off + r := by
        by_contra hc; exact hk (hout k (by omega))
      have hne : (fun j : Fin r => σ ⟨off + j.val, by have := j.isLt; omega⟩) ≠
          (fun j : Fin r => τ ⟨off + j.val, by have := j.isLt; omega⟩) := by
        intro heq
        have hj := congrFun heq ⟨k.val - off, by omega⟩
        have hidx : (⟨off + (k.val - off), by have := k.isLt; omega⟩ : Fin len) = k :=
          Fin.ext (Nat.add_sub_of_le hkin.1)
        exact hk (by simpa [hidx] using hj)
      exact Matrix.one_apply_ne hne
    · rfl

/-- **Pure-Mathlib Section 5 Deduction ("Removing creation terms", TeX 988–1010):**
Given ANY edge matrix `a` with `a |00⟩⟨00| = 0`, any `m ≥ 2`, `δ_s ≥ 0`, and any window operator
`K_win` killing `|0^m⟩` such that `‖W_m(a) - K_win‖ ≤ δ_s` (as `PosSemidef` matrices):
1. `‖residualVacVec hD a‖² ≤ δ_s²`;
2. `‖W_m(vacuumFreeEdge hD a) - K_win‖ ≤ (m + 2) * δ_s` (as `PosSemidef` matrices)! -/
theorem unrounded_vac_and_window_bounds_of_eq13 {D : ℕ} (hD : 0 < D) (m : ℕ) (hm : 2 ≤ m)
    (a : LocalObs D 2) (h00 : a (fun _ => ⟨0, hD⟩) (fun _ => ⟨0, hD⟩) = 0)
    (K_win : LocalObs D m) (hK_vac : ∀ σ, K_win σ (fun _ => ⟨0, hD⟩) = 0)
    {δ_s : ℝ} (hδ : 0 ≤ δ_s)
    (hEq13_up : ((δ_s : ℂ) • (1 : LocalObs D m) - (windowOp hD m hm a - K_win)).PosSemidef)
    (hEq13_lo : ((δ_s : ℂ) • (1 : LocalObs D m) + (windowOp hD m hm a - K_win)).PosSemidef) :
    (∑ τ : Fin 2 → Fin D, ‖residualVacVec hD a τ‖ ^ 2 ≤ δ_s ^ 2) ∧
    ((((((m : ℝ) + 2) * δ_s : ℝ) : ℂ) • (1 : LocalObs D m) -
        (windowOp hD m hm (vacuumFreeEdge hD a) - K_win)).PosSemidef ∧
     (((((m : ℝ) + 2) * δ_s : ℝ) : ℂ) • (1 : LocalObs D m) +
        (windowOp hD m hm (vacuumFreeEdge hD a) - K_win)).PosSemidef) := by
  let vac : Fin m → Fin D := fun _ => ⟨0, hD⟩
  let eVac : (Fin m → Fin D) → ℂ := Pi.single vac 1
  have hmul_vac : ∀ σ, ((windowOp hD m hm a - K_win) *ᵥ eVac) σ = windowOp hD m hm a σ vac := by
    intro σ
    simp only [Matrix.mulVec, dotProduct, eVac, Pi.single_apply, Matrix.sub_apply]
    rw [Finset.sum_eq_single vac]
    · simp only [↓reduceIte, mul_one]; rw [hK_vac σ, sub_zero]
    · intro τ _ hτ; simp [hτ]
    · intro h; exact absurd (Finset.mem_univ vac) h
  have heVac_norm : ∑ σ : Fin m → Fin D, ‖eVac σ‖ ^ 2 = 1 := by
    rw [Finset.sum_eq_single vac]
    · simp [eVac]
    · intro σ _ hσ; simp [eVac, hσ]
    · intro h; exact absurd (Finset.mem_univ vac) h
  have hWvac_le : ∑ σ : Fin m → Fin D, ‖windowOp hD m hm a σ vac‖ ^ 2 ≤ δ_s ^ 2 := by
    have h := norm_sq_mulVec_le_of_posSemidef_bound hδ hEq13_up hEq13_lo eVac
    simpa [hmul_vac, heVac_norm] using h
  have hz_le : ∑ τ : Fin 2 → Fin D, ‖residualVacVec hD a τ‖ ^ 2 ≤ δ_s ^ 2 :=
    le_trans (residualVacVec_norm_sq_le_windowOp_vac hD m hm a h00) hWvac_le
  refine ⟨hz_le, ?_⟩
  -- Now bound `W_m(j) - K_win = (W_m(a) - K_win) - W_m(V_*)`!
  obtain ⟨hV_up, hV_lo⟩ := vacPerturb_posSemidef_bounds_le hD h00 hδ hz_le
  let fL : (Fin 1 → Fin D) → (Fin 2 → Fin D) := fun σ i => if i = 0 then ⟨0, hD⟩ else σ 0
  let fR : (Fin 1 → Fin D) → (Fin 2 → Fin D) := fun σ i => if i = 0 then σ 0 else ⟨0, hD⟩
  have hfL_inj : Function.Injective fL := fun σ₁ σ₂ h => by
    funext t; fin_cases t; simpa [fL] using congrFun h 1
  have hfR_inj : Function.Injective fR := fun σ₁ σ₂ h => by
    funext t; fin_cases t; simpa [fR] using congrFun h 0
  have hsub1_L : (1 : LocalObs D 2).submatrix fL fL = (1 : LocalObs D 1) := by
    ext σ τ; simp [Matrix.submatrix_apply, Matrix.one_apply, hfL_inj.eq_iff]
  have hsub1_R : (1 : LocalObs D 2).submatrix fR fR = (1 : LocalObs D 1) := by
    ext σ τ; simp [Matrix.submatrix_apply, Matrix.one_apply, hfR_inj.eq_iff]
  have hlV_up : ((δ_s : ℂ) • (1 : LocalObs D 1) - leftVacuumCompress hD (vacPerturb hD a)).PosSemidef := by
    have h := hV_up.submatrix fL
    convert h using 1
    ext σ τ
    rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.submatrix_apply,
      Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply]
    by_cases hστ : σ = τ
    · subst hστ; simp [leftVacuumCompress, fL]
    · have hne : fL σ ≠ fL τ := fun heq => hστ (hfL_inj heq)
      simp [hστ, hne, leftVacuumCompress, fL]
  have hlV_lo : ((δ_s : ℂ) • (1 : LocalObs D 1) + leftVacuumCompress hD (vacPerturb hD a)).PosSemidef := by
    have h := hV_lo.submatrix fL
    convert h using 1
    ext σ τ
    rw [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.submatrix_apply,
      Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply]
    by_cases hστ : σ = τ
    · subst hστ; simp [leftVacuumCompress, fL]
    · have hne : fL σ ≠ fL τ := fun heq => hστ (hfL_inj heq)
      simp [hστ, hne, leftVacuumCompress, fL]
  have hrV_up : ((δ_s : ℂ) • (1 : LocalObs D 1) - rightVacuumCompress hD (vacPerturb hD a)).PosSemidef := by
    have h := hV_up.submatrix fR
    convert h using 1
    ext σ τ
    rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.submatrix_apply,
      Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply]
    by_cases hστ : σ = τ
    · subst hστ; simp [rightVacuumCompress, fR]
    · have hne : fR σ ≠ fR τ := fun heq => hστ (hfR_inj heq)
      simp [hστ, hne, rightVacuumCompress, fR]
  have hrV_lo : ((δ_s : ℂ) • (1 : LocalObs D 1) + rightVacuumCompress hD (vacPerturb hD a)).PosSemidef := by
    have h := hV_lo.submatrix fR
    convert h using 1
    ext σ τ
    rw [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.submatrix_apply,
      Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply]
    by_cases hστ : σ = τ
    · subst hστ; simp [rightVacuumCompress, fR]
    · have hne : fR σ ≠ fR τ := fun heq => hστ (hfR_inj heq)
      simp [hστ, hne, rightVacuumCompress, fR]
  have hemb_sub : ∀ {r : ℕ} (off : ℕ) (hoff : off + r ≤ m) (A B : LocalObs D r),
      embedSubinterval off hoff (A - B) = embedSubinterval off hoff A - embedSubinterval off hoff B := by
    intro r off hoff A B; ext σ τ; simp only [embedSubinterval, Matrix.sub_apply]; split_ifs <;> simp
  have hemb_add : ∀ {r : ℕ} (off : ℕ) (hoff : off + r ≤ m) (A B : LocalObs D r),
      embedSubinterval off hoff (A + B) = embedSubinterval off hoff A + embedSubinterval off hoff B := by
    intro r off hoff A B; ext σ τ; simp only [embedSubinterval, Matrix.add_apply]; split_ifs <;> simp
  have hemb_smul : ∀ {r : ℕ} (off : ℕ) (hoff : off + r ≤ m) (c : ℂ) (A : LocalObs D r),
      embedSubinterval off hoff (c • A) = c • embedSubinterval off hoff A := by
    intro r off hoff c A; ext σ τ; simp only [embedSubinterval, Matrix.smul_apply, smul_eq_mul]; split_ifs <;> simp
  have hsum_psd : ∀ (s : Finset (Fin (m - 1))) (f : Fin (m - 1) → LocalObs D m),
      (∀ i ∈ s, (f i).PosSemidef) → (∑ i ∈ s, f i).PosSemidef := by
    intro s f hf; classical
    induction s using Finset.induction with
    | empty => simpa using Matrix.PosSemidef.zero
    | insert i s hi ih =>
      rw [Finset.sum_insert hi]
      exact (hf i (Finset.mem_insert_self i s)).add (ih (fun y hy => hf y (Finset.mem_insert_of_mem hy)))
  have hWj_eq : windowOp hD m hm (vacuumFreeEdge hD a) =
      windowOp hD m hm a - windowOp hD m hm (vacPerturb hD a) := by
    unfold vacuumFreeEdge
    rw [windowOp_sub, windowOp_shiftedEdge]
  have hWV_up : ((((m : ℝ) + 1) * δ_s : ℝ) : ℂ) • (1 : LocalObs D m) - windowOp hD m hm (vacPerturb hD a) =
      ((δ_s : ℂ) • 1 - embedSubinterval 0 (Nat.le_trans (Nat.le_succ 1) hm) (leftVacuumCompress hD (vacPerturb hD a))) +
      (∑ i : Fin (m - 1), ((δ_s : ℂ) • 1 - embedSubinterval i.val (window_edge_bound i) (vacPerturb hD a))) +
      ((δ_s : ℂ) • 1 - embedSubinterval (m - 1) (window_right_bound hm) (rightVacuumCompress hD (vacPerturb hD a))) := by
    unfold windowOp
    ext σ τ
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_natCast]
    have hm1 : ((m - 1 : ℕ) : ℂ) = (m : ℂ) - 1 := by
      have : (m - 1 : ℕ) + 1 = m := by omega
      have hC : (((m - 1 : ℕ) + 1 : ℕ) : ℂ) = (m : ℂ) := by exact_mod_cast this
      push_cast at hC; linear_combination hC
    rw [hm1]; ring
  have hWV_lo : ((((m : ℝ) + 1) * δ_s : ℝ) : ℂ) • (1 : LocalObs D m) + windowOp hD m hm (vacPerturb hD a) =
      ((δ_s : ℂ) • 1 + embedSubinterval 0 (Nat.le_trans (Nat.le_succ 1) hm) (leftVacuumCompress hD (vacPerturb hD a))) +
      (∑ i : Fin (m - 1), ((δ_s : ℂ) • 1 + embedSubinterval i.val (window_edge_bound i) (vacPerturb hD a))) +
      ((δ_s : ℂ) • 1 + embedSubinterval (m - 1) (window_right_bound hm) (rightVacuumCompress hD (vacPerturb hD a))) := by
    unfold windowOp
    ext σ τ
    simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_natCast]
    have hm1 : ((m - 1 : ℕ) : ℂ) = (m : ℂ) - 1 := by
      have : (m - 1 : ℕ) + 1 = m := by omega
      have hC : (((m - 1 : ℕ) + 1 : ℕ) : ℂ) = (m : ℂ) := by exact_mod_cast this
      push_cast at hC; linear_combination hC
    rw [hm1]; ring
  have hWV_up_psd : (((((m : ℝ) + 1) * δ_s : ℝ) : ℂ) • (1 : LocalObs D m) - windowOp hD m hm (vacPerturb hD a)).PosSemidef := by
    rw [hWV_up]
    refine Matrix.PosSemidef.add (Matrix.PosSemidef.add ?_ ?_) ?_
    · have h := embedSubinterval_posSemidef_sec5 0 (Nat.le_trans (Nat.le_succ 1) hm) hlV_up
      rwa [hemb_sub, hemb_smul, embedSubinterval_one_sec5] at h
    · refine hsum_psd Finset.univ _ (fun i _ => ?_)
      have h := embedSubinterval_posSemidef_sec5 i.val (window_edge_bound i) hV_up
      rwa [hemb_sub, hemb_smul, embedSubinterval_one_sec5] at h
    · have h := embedSubinterval_posSemidef_sec5 (m - 1) (window_right_bound hm) hrV_up
      rwa [hemb_sub, hemb_smul, embedSubinterval_one_sec5] at h
  have hWV_lo_psd : (((((m : ℝ) + 1) * δ_s : ℝ) : ℂ) • (1 : LocalObs D m) + windowOp hD m hm (vacPerturb hD a)).PosSemidef := by
    rw [hWV_lo]
    refine Matrix.PosSemidef.add (Matrix.PosSemidef.add ?_ ?_) ?_
    · have h := embedSubinterval_posSemidef_sec5 0 (Nat.le_trans (Nat.le_succ 1) hm) hlV_lo
      rwa [hemb_add, hemb_smul, embedSubinterval_one_sec5] at h
    · refine hsum_psd Finset.univ _ (fun i _ => ?_)
      have h := embedSubinterval_posSemidef_sec5 i.val (window_edge_bound i) hV_lo
      rwa [hemb_add, hemb_smul, embedSubinterval_one_sec5] at h
    · have h := embedSubinterval_posSemidef_sec5 (m - 1) (window_right_bound hm) hrV_lo
      rwa [hemb_add, hemb_smul, embedSubinterval_one_sec5] at h
  constructor
  · have hcomb : (((((m : ℝ) + 2) * δ_s : ℝ) : ℂ) • (1 : LocalObs D m) -
        (windowOp hD m hm (vacuumFreeEdge hD a) - K_win)) =
        ((δ_s : ℂ) • 1 - (windowOp hD m hm a - K_win)) +
        (((((m : ℝ) + 1) * δ_s : ℝ) : ℂ) • 1 + windowOp hD m hm (vacPerturb hD a)) := by
      rw [hWj_eq]; ext σ τ
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
        Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_ofNat, Complex.ofReal_one]; ring
    rw [hcomb]; exact hEq13_up.add hWV_lo_psd
  · have hcomb : (((((m : ℝ) + 2) * δ_s : ℝ) : ℂ) • (1 : LocalObs D m) +
        (windowOp hD m hm (vacuumFreeEdge hD a) - K_win)) =
        ((δ_s : ℂ) • 1 + (windowOp hD m hm a - K_win)) +
        (((((m : ℝ) + 1) * δ_s : ℝ) : ℂ) • 1 - windowOp hD m hm (vacPerturb hD a)) := by
      rw [hWj_eq]; ext σ τ
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
        Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_ofNat, Complex.ofReal_one]; ring
    rw [hcomb]; exact hEq13_lo.add hWV_up_psd

/-! ### Part 4: Gram–Schmidt Algebraic Rounding of Any `UnroundedPeriodicCircuit` -/

private theorem foldl_mul_right {α β : Type*} [Monoid α] (f : β → α) (L : List β) (init : α) :
    L.foldl (fun acc b => acc * f b) init = init * L.foldl (fun acc b => acc * f b) 1 := by
  induction L generalizing init with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, one_mul]
    rw [ih (init * f x), ih (f x), mul_assoc]

private theorem foldl_mul_left {α β : Type*} [Monoid α] (f : β → α) (L : List β) (init : α) :
    L.foldl (fun acc b => f b * acc) init = L.foldl (fun acc b => f b * acc) 1 * init := by
  induction L generalizing init with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, mul_one]
    rw [ih (f x * init), ih (f x), mul_assoc]

/-- Rounding a single `UnroundedPeriodicGate` to an `AlgebraicPeriodicGate` so that its
ring-embedded periodic product is within any `ε > 0` entrywise. -/
private theorem exists_alg_gate_prod_close {dDbl period n : ℕ} (hn : 0 < n)
    (g : UnroundedPeriodicGate dDbl period) {ε : ℝ} (hε : 0 < ε) :
    ∃ g_alg : AlgebraicPeriodicGate dDbl period,
      g_alg.start = g.start ∧ g_alg.len = g.len ∧
      ∀ σ τ : Fin n → Fin dDbl,
        ‖((List.range (n / period)).foldl (fun acc' q =>
            acc' * embedOnRing hn ⟨(q * period + g_alg.start) % n, Nat.mod_lt _ hn⟩ g_alg.U) 1) σ τ -
         ((List.range (n / period)).foldl (fun acc' q =>
            acc' * embedOnRing hn ⟨(q * period + g.start) % n, Nat.mod_lt _ hn⟩ g.U) 1) σ τ‖ < ε := by
  let F : LocalObs dDbl g.len → LocalObs dDbl n := fun U =>
    (List.range (n / period)).foldl (fun acc' q =>
      acc' * embedOnRing hn ⟨(q * period + g.start) % n, Nat.mod_lt _ hn⟩ U) 1
  have hF_cont : Continuous (fun (U : (Fin g.len → Fin dDbl) → (Fin g.len → Fin dDbl) → ℂ) =>
      (fun σ τ => F (Matrix.of U) σ τ)) := by
    have hstep : ∀ L : List ℕ,
        Continuous (fun (U : (Fin g.len → Fin dDbl) → (Fin g.len → Fin dDbl) → ℂ) =>
          (fun σ τ => (L.foldl (fun acc' q =>
            acc' * embedOnRing hn ⟨(q * period + g.start) % n, Nat.mod_lt _ hn⟩ (Matrix.of U)) 1) σ τ)) := by
      intro L
      induction L using List.reverseRecOn with
      | nil => exact continuous_pi (fun _ => continuous_pi (fun _ => continuous_const))
      | append_singleton L q ih =>
        have h_emb : Continuous (fun (U : (Fin g.len → Fin dDbl) → (Fin g.len → Fin dDbl) → ℂ) =>
            (fun σ τ => embedOnRing hn ⟨(q * period + g.start) % n, Nat.mod_lt _ hn⟩ (Matrix.of U) σ τ)) := by
          refine continuous_pi (fun σ => continuous_pi (fun τ => ?_))
          let P : Prop := ∀ k : Fin n, (∀ j : Fin g.len, ringSite n hn ⟨(q * period + g.start) % n, Nat.mod_lt _ hn⟩ j.val ≠ k) → σ k = τ k
          have heq : (fun (U : (Fin g.len → Fin dDbl) → (Fin g.len → Fin dDbl) → ℂ) =>
              embedOnRing hn ⟨(q * period + g.start) % n, Nat.mod_lt _ hn⟩ (Matrix.of U) σ τ) =
              if P then (fun U => U (fun j => σ (ringSite n hn ⟨(q * period + g.start) % n, Nat.mod_lt _ hn⟩ j.val))
                (fun j => τ (ringSite n hn ⟨(q * period + g.start) % n, Nat.mod_lt _ hn⟩ j.val)))
              else (fun _ => 0) := by
            funext U; dsimp only [embedOnRing, P]; split_ifs <;> rfl
          rw [heq]
          by_cases h : P
          · rw [if_pos h]
            exact (continuous_apply (fun j : Fin g.len => τ (ringSite n hn ⟨(q * period + g.start) % n, Nat.mod_lt _ hn⟩ j.val))).comp
              (continuous_apply (fun j : Fin g.len => σ (ringSite n hn ⟨(q * period + g.start) % n, Nat.mod_lt _ hn⟩ j.val)))
          · rw [if_neg h]; exact continuous_const
        have hmul_eq : ∀ (U : (Fin g.len → Fin dDbl) → (Fin g.len → Fin dDbl) → ℂ)
            (σ τ : Fin n → Fin dDbl),
            ((L ++ [q]).foldl (fun (acc' : LocalObs dDbl n) q' =>
              acc' * embedOnRing hn ⟨(q' * period + g.start) % n, Nat.mod_lt _ hn⟩ (Matrix.of U)) 1) σ τ =
            ∑ ρ : Fin n → Fin dDbl,
              ((L.foldl (fun (acc' : LocalObs dDbl n) q' =>
                acc' * embedOnRing hn ⟨(q' * period + g.start) % n, Nat.mod_lt _ hn⟩ (Matrix.of U)) 1) σ ρ) *
              embedOnRing hn ⟨(q * period + g.start) % n, Nat.mod_lt _ hn⟩ (Matrix.of U) ρ τ := by
          intro U σ τ; rw [List.foldl_append]; rfl
        refine continuous_pi (fun σ => continuous_pi (fun τ => ?_))
        simp_rw [hmul_eq]
        exact continuous_finset_sum _ (fun ρ _ =>
          ((continuous_apply ρ).comp ((continuous_apply σ).comp ih)).mul
          ((continuous_apply τ).comp ((continuous_apply ρ).comp h_emb)))
    exact hstep (List.range (n / period))
  have hev : ∀ᶠ (U : (Fin g.len → Fin dDbl) → (Fin g.len → Fin dDbl) → ℂ) in nhds (fun σ τ => g.U σ τ),
      dist (fun σ τ => F (Matrix.of U) σ τ) (fun σ τ => F g.U σ τ) < ε :=
    hF_cont.continuousAt.eventually (Metric.ball_mem_nhds _ hε)
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.eventually_nhds_iff.mp hev
  obtain ⟨U_alg, hU1, hU2, hUalg, hUclose⟩ :=
    exists_algebraic_unitary_close g.U g.hU_mul_conj g.hU_conj_mul hδ_pos
  have hdist : dist (fun σ τ => U_alg σ τ) (fun σ τ => g.U σ τ) < δ := by
    rw [dist_pi_lt_iff hδ_pos]; intro σ; rw [dist_pi_lt_iff hδ_pos]; intro τ
    rw [Complex.dist_eq]; exact hUclose σ τ
  have hFclose : dist (fun σ τ => F U_alg σ τ) (fun σ τ => F g.U σ τ) < ε := hδ_ball hdist
  refine ⟨{
    start := g.start
    len := g.len
    hLen := g.hLen
    hStart := g.hStart
    hLenLe := g.hLenLe
    U := U_alg
    hU_mul_conj := hU1
    hU_conj_mul := hU2
    hU_alg := hUalg
  }, rfl, rfl, fun σ τ => ?_⟩
  have h1 := dist_le_pi_dist (fun σ τ => F U_alg σ τ) (fun σ τ => F g.U σ τ) σ
  have h2 := dist_le_pi_dist (fun τ => F U_alg σ τ) (fun τ => F g.U σ τ) τ
  have h3 : dist (F U_alg σ τ) (F g.U σ τ) = ‖F U_alg σ τ - F g.U σ τ‖ := Complex.dist_eq _ _
  linarith

/-- Matrix product continuity bound (direct triangle-inequality proof): if `A'` is close to `A`
and `B'` is close to `B` entrywise, `A' * B'` is close to `A * B` entrywise. -/
private theorem mat_mul_close {ι : Type*} [Fintype ι] (A B : Matrix ι ι ℂ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ A' B' : Matrix ι ι ℂ,
      (∀ σ τ, ‖A' σ τ - A σ τ‖ < δ) → (∀ σ τ, ‖B' σ τ - B σ τ‖ < δ) →
      ∀ σ τ, ‖(A' * B') σ τ - (A * B) σ τ‖ < ε := by
  let M : ℝ := ∑ σ : ι, ∑ τ : ι, (‖A σ τ‖ + ‖B σ τ‖)
  have hM_nn : 0 ≤ M := Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => add_nonneg (norm_nonneg _) (norm_nonneg _)))
  have hA_le : ∀ σ τ, ‖A σ τ‖ ≤ M := fun σ τ =>
    le_trans (le_add_of_nonneg_right (norm_nonneg (B σ τ)))
      (le_trans (Finset.single_le_sum (fun _ _ => add_nonneg (norm_nonneg _) (norm_nonneg _)) (Finset.mem_univ τ))
        (Finset.single_le_sum (fun _ _ => Finset.sum_nonneg (fun _ _ => add_nonneg (norm_nonneg _) (norm_nonneg _))) (Finset.mem_univ σ)))
  have hB_le : ∀ σ τ, ‖B σ τ‖ ≤ M := fun σ τ =>
    le_trans (le_add_of_nonneg_left (norm_nonneg (A σ τ)))
      (le_trans (Finset.single_le_sum (fun _ _ => add_nonneg (norm_nonneg _) (norm_nonneg _)) (Finset.mem_univ τ))
        (Finset.single_le_sum (fun _ _ => Finset.sum_nonneg (fun _ _ => add_nonneg (norm_nonneg _) (norm_nonneg _))) (Finset.mem_univ σ)))
  let N : ℝ := (Fintype.card ι : ℝ) + 1
  have hN_pos : 0 < N := by dsimp only [N]; positivity
  let δ : ℝ := min 1 (ε / (N * (2 * M + 2)))
  have hδ_pos : 0 < δ := lt_min zero_lt_one (div_pos hε (mul_pos hN_pos (by linarith)))
  have hδ_le1 : δ ≤ 1 := min_le_left _ _
  have hδ_bound : δ * (2 * M + 1) < ε / N := by
    have h1 : δ ≤ ε / (N * (2 * M + 2)) := min_le_right _ _
    have h2 : δ * (2 * M + 2) ≤ ε / N := by
      have hpos : 0 < 2 * M + 2 := by linarith
      have h3 := mul_le_mul_of_nonneg_right h1 (le_of_lt hpos)
      have heq : ε / (N * (2 * M + 2)) * (2 * M + 2) = ε / N := by field_simp [ne_of_gt hN_pos, ne_of_gt hpos]
      linarith
    linarith
  refine ⟨δ, hδ_pos, fun A' B' hA' hB' σ τ => ?_⟩
  have hterm : ∀ ρ : ι, ‖A' σ ρ * B' ρ τ - A σ ρ * B ρ τ‖ ≤ δ * (2 * M + 1) := by
    intro ρ
    have hsplit : A' σ ρ * B' ρ τ - A σ ρ * B ρ τ =
        (A' σ ρ - A σ ρ) * B' ρ τ + A σ ρ * (B' ρ τ - B ρ τ) := by ring
    rw [hsplit]
    have hB'norm : ‖B' ρ τ‖ ≤ M + 1 := by
      have h1 : ‖B' ρ τ‖ = ‖(B' ρ τ - B ρ τ) + B ρ τ‖ := by congr 1; ring
      rw [h1]
      exact le_trans (norm_add_le _ _) (by linarith [hB' ρ τ, hB_le ρ τ])
    calc ‖(A' σ ρ - A σ ρ) * B' ρ τ + A σ ρ * (B' ρ τ - B ρ τ)‖
        ≤ ‖(A' σ ρ - A σ ρ) * B' ρ τ‖ + ‖A σ ρ * (B' ρ τ - B ρ τ)‖ := norm_add_le _ _
      _ = ‖A' σ ρ - A σ ρ‖ * ‖B' ρ τ‖ + ‖A σ ρ‖ * ‖B' ρ τ - B ρ τ‖ := by rw [norm_mul, norm_mul]
      _ ≤ δ * (M + 1) + M * δ := by
          gcongr
          · exact le_of_lt (hA' σ ρ)
          · exact hA_le σ ρ
          · exact le_of_lt (hB' ρ τ)
      _ = δ * (2 * M + 1) := by ring
  have hsum_eq : (A' * B') σ τ - (A * B) σ τ = ∑ ρ : ι, (A' σ ρ * B' ρ τ - A σ ρ * B ρ τ) := by
    simp only [Matrix.mul_apply, Finset.sum_sub_distrib]
  rw [hsum_eq]
  calc ‖∑ ρ : ι, (A' σ ρ * B' ρ τ - A σ ρ * B ρ τ)‖
      ≤ ∑ ρ : ι, ‖A' σ ρ * B' ρ τ - A σ ρ * B ρ τ‖ := norm_sum_le _ _
    _ ≤ ∑ _ρ : ι, (δ * (2 * M + 1)) := Finset.sum_le_sum (fun ρ _ => hterm ρ)
    _ = (Fintype.card ι : ℝ) * (δ * (2 * M + 1)) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ N * (δ * (2 * M + 1)) := by
        have hle : (Fintype.card ι : ℝ) ≤ N := by dsimp only [N]; linarith
        exact mul_le_mul_of_nonneg_right hle (by positivity)
    _ < N * (ε / N) := mul_lt_mul_of_pos_left hδ_bound hN_pos
    _ = ε := mul_div_cancel₀ ε (ne_of_gt hN_pos)

/-- Rounding an entire `UnroundedPeriodicGateLayer` to a `PeriodicGateLayer` with identical
`maxGateLen` and arbitrarily close `layerUnitaryOnRing`. -/
private theorem exists_alg_layer_close {dDbl period n : ℕ} (hn : 0 < n) (hP : 1 ≤ period)
    (layer : UnroundedPeriodicGateLayer dDbl period) {ε : ℝ} (hε : 0 < ε) :
    ∃ layer_alg : PeriodicGateLayer dDbl period,
      layer_alg.maxGateLen = layer.maxGateLen ∧
      ∀ σ τ : Fin n → Fin dDbl,
        ‖layerUnitaryOnRing hn hP layer_alg σ τ - unroundedLayerUnitaryOnRing hn hP layer σ τ‖ < ε := by
  suffices hlist : ∀ (gs : List (UnroundedPeriodicGate dDbl period))
      (hdisj : gs.Pairwise (fun g₁ g₂ =>
        ∀ (i : Fin g₁.len) (j : Fin g₂.len),
          (g₁.start + i.val) % period ≠ (g₂.start + j.val) % period))
      {ε' : ℝ}, 0 < ε' →
      ∃ gs_alg : List (AlgebraicPeriodicGate dDbl period),
        gs_alg.map (fun g => (g.start, g.len)) = gs.map (fun g => (g.start, g.len)) ∧
        gs_alg.Pairwise (fun g₁ g₂ =>
          ∀ (i : Fin g₁.len) (j : Fin g₂.len),
            (g₁.start + i.val) % period ≠ (g₂.start + j.val) % period) ∧
        ∀ σ τ : Fin n → Fin dDbl,
          ‖(gs_alg.foldl (fun acc g =>
              (List.range (n / period)).foldl (fun acc' q =>
                acc' * embedOnRing hn ⟨(q * period + g.start) % n, Nat.mod_lt _ hn⟩ g.U) acc) 1) σ τ -
           (gs.foldl (fun acc g =>
              (List.range (n / period)).foldl (fun acc' q =>
                acc' * embedOnRing hn ⟨(q * period + g.start) % n, Nat.mod_lt _ hn⟩ g.U) acc) 1) σ τ‖ < ε' by
    obtain ⟨gs_alg, hmap, hdisj_alg, hclose⟩ := hlist layer.gates layer.hDisjoint hε
    refine ⟨⟨gs_alg, hdisj_alg⟩, ?_, hclose⟩
    unfold PeriodicGateLayer.maxGateLen UnroundedPeriodicGateLayer.maxGateLen
    have hlen_eq : gs_alg.map (·.len) = layer.gates.map (·.len) := by
      have h := congrArg (List.map Prod.snd) hmap
      simpa [List.map_map, Function.comp_def] using h
    rw [hlen_eq]
  intro gs
  induction gs with
  | nil =>
    intro _ ε' hε'
    exact ⟨[], rfl, List.Pairwise.nil, fun σ τ => by simp [hε']⟩
  | cons g rest ih =>
    intro hdisj ε' hε'
    rw [List.pairwise_cons] at hdisj
    let F_g : LocalObs dDbl n := (List.range (n / period)).foldl (fun acc' q =>
      acc' * embedOnRing hn ⟨(q * period + g.start) % n, Nat.mod_lt _ hn⟩ g.U) 1
    let F_rest : LocalObs dDbl n := rest.foldl (fun acc g' =>
      (List.range (n / period)).foldl (fun acc' q =>
        acc' * embedOnRing hn ⟨(q * period + g'.start) % n, Nat.mod_lt _ hn⟩ g'.U) acc) 1
    obtain ⟨δ, hδ_pos, hmul⟩ := mat_mul_close F_g F_rest hε'
    obtain ⟨g_alg, hg_s, hg_l, hg_close⟩ := exists_alg_gate_prod_close hn g hδ_pos
    obtain ⟨rest_alg, hrest_map, hrest_disj, hrest_close⟩ := ih hdisj.2 hδ_pos
    have hpair : (g_alg :: rest_alg).Pairwise (fun g₁ g₂ =>
        ∀ (i : Fin g₁.len) (j : Fin g₂.len),
          (g₁.start + i.val) % period ≠ (g₂.start + j.val) % period) := by
      rw [List.pairwise_cons]
      refine ⟨fun g₂ hg₂ => ?_, hrest_disj⟩
      have hmem : (g₂.start, g₂.len) ∈ rest.map (fun g' => (g'.start, g'.len)) := by
        rw [← hrest_map]; exact List.mem_map_of_mem hg₂
      rw [List.mem_map] at hmem
      obtain ⟨g₂', hg₂'_mem, hg₂'_eq⟩ := hmem
      have hs2 : g₂.start = g₂'.start := (Prod.mk.inj hg₂'_eq).1.symm
      have hl2 : g₂.len = g₂'.len := (Prod.mk.inj hg₂'_eq).2.symm
      intro i j
      have horig := hdisj.1 g₂' hg₂'_mem ⟨i.val, by omega⟩ ⟨j.val, by omega⟩
      simpa [hg_s, hs2] using horig
    refine ⟨g_alg :: rest_alg, by simp [hg_s, hg_l, hrest_map], hpair, fun σ τ => ?_⟩
    -- Rewrite both folds as `F_g * F_rest` via `foldl_mul_right`!
    have hfold_eq : ∀ {G : Type} (step : G → LocalObs dDbl n) (init : LocalObs dDbl n) (L : List G),
        L.foldl (fun acc x => acc * step x) init = init * L.foldl (fun acc x => acc * step x) 1 :=
      fun step init L => foldl_mul_right step L init
    have hrew_alg : ((g_alg :: rest_alg).foldl (fun acc g' =>
        (List.range (n / period)).foldl (fun acc' q =>
          acc' * embedOnRing hn ⟨(q * period + g'.start) % n, Nat.mod_lt _ hn⟩ g'.U) acc) 1) =
        ((List.range (n / period)).foldl (fun acc' q =>
          acc' * embedOnRing hn ⟨(q * period + g_alg.start) % n, Nat.mod_lt _ hn⟩ g_alg.U) 1) *
        (rest_alg.foldl (fun acc g' =>
          (List.range (n / period)).foldl (fun acc' q =>
            acc' * embedOnRing hn ⟨(q * period + g'.start) % n, Nat.mod_lt _ hn⟩ g'.U) acc) 1) := by
      simp only [List.foldl_cons]
      have h1 : ∀ (L : List (AlgebraicPeriodicGate dDbl period)) (init : LocalObs dDbl n),
          L.foldl (fun acc g' => (List.range (n / period)).foldl (fun acc' q =>
            acc' * embedOnRing hn ⟨(q * period + g'.start) % n, Nat.mod_lt _ hn⟩ g'.U) acc) init =
          L.foldl (fun acc g' => acc * (List.range (n / period)).foldl (fun acc' q =>
            acc' * embedOnRing hn ⟨(q * period + g'.start) % n, Nat.mod_lt _ hn⟩ g'.U) 1) init := by
        intro L; induction L with
        | nil => intro init; rfl
        | cons x xs ihL =>
          intro init; simp only [List.foldl_cons]
          rw [foldl_mul_right (fun q => embedOnRing hn ⟨(q * period + x.start) % n, Nat.mod_lt _ hn⟩ x.U)]
          exact ihL _
      rw [h1, h1, hfold_eq]
    have hrew_orig : ((g :: rest).foldl (fun acc g' =>
        (List.range (n / period)).foldl (fun acc' q =>
          acc' * embedOnRing hn ⟨(q * period + g'.start) % n, Nat.mod_lt _ hn⟩ g'.U) acc) 1) =
        F_g * F_rest := by
      simp only [List.foldl_cons]
      have h1 : ∀ (L : List (UnroundedPeriodicGate dDbl period)) (init : LocalObs dDbl n),
          L.foldl (fun acc g' => (List.range (n / period)).foldl (fun acc' q =>
            acc' * embedOnRing hn ⟨(q * period + g'.start) % n, Nat.mod_lt _ hn⟩ g'.U) acc) init =
          L.foldl (fun acc g' => acc * (List.range (n / period)).foldl (fun acc' q =>
            acc' * embedOnRing hn ⟨(q * period + g'.start) % n, Nat.mod_lt _ hn⟩ g'.U) 1) init := by
        intro L; induction L with
        | nil => intro init; rfl
        | cons x xs ihL =>
          intro init; simp only [List.foldl_cons]
          rw [foldl_mul_right (fun q => embedOnRing hn ⟨(q * period + x.start) % n, Nat.mod_lt _ hn⟩ x.U)]
          exact ihL _
      rw [h1]; dsimp only [F_g, F_rest]; rw [h1, hfold_eq]
    rw [hrew_alg, hrew_orig]
    exact hmul _ _ hg_close hrest_close σ τ

/-- Rounding an entire `UnroundedPeriodicCircuit spec` to an algebraic `PeriodicCircuit spec`
with identical `period`, `b`, and `(layers.map maxGateLen).sum`, and arbitrarily close
`circuitUnitaryOnRing` on `3 * b` sites! -/
theorem exists_alg_circuit_close (spec : SpinChainSpec) (circ₀ : UnroundedPeriodicCircuit spec)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ circ : PeriodicCircuit spec,
      circ.period = circ₀.period ∧
      circ.b = circ₀.b ∧
      (circ.layers.map (·.maxGateLen)).sum = (circ₀.layers.map (·.maxGateLen)).sum ∧
      ∀ (h3b_c : 0 < 3 * circ.b) (h3b_0 : 0 < 3 * circ₀.b),
        ∀ σ τ : Fin (3 * circ₀.b) → Fin (spec.d * spec.d),
          ‖circuitUnitaryOnRing circ (3 * circ₀.b) h3b_0 σ τ -
           unroundedCircuitUnitaryOnRing circ₀ (3 * circ₀.b) h3b_0 σ τ‖ < ε := by
  let h3b : 0 < 3 * circ₀.b := three_mul_b_pos_unrounded circ₀
  suffices hls : ∀ (ls : List (UnroundedPeriodicGateLayer (spec.d * spec.d) circ₀.period)) {ε' : ℝ},
      0 < ε' →
      ∃ ls_alg : List (PeriodicGateLayer (spec.d * spec.d) circ₀.period),
        (ls_alg.map (·.maxGateLen)).sum = (ls.map (·.maxGateLen)).sum ∧
        ∀ σ τ : Fin (3 * circ₀.b) → Fin (spec.d * spec.d),
          ‖(ls_alg.foldl (fun acc layer =>
              layerUnitaryOnRing h3b circ₀.hPeriod layer * acc) 1) σ τ -
           (ls.foldl (fun acc layer =>
              unroundedLayerUnitaryOnRing h3b circ₀.hPeriod layer * acc) 1) σ τ‖ < ε' by
    obtain ⟨ls_alg, hsum_eq, hclose⟩ := hls circ₀.layers hε
    refine ⟨{
      period := circ₀.period
      hPeriod := circ₀.hPeriod
      layers := ls_alg
      b := circ₀.b
      hb_pos := circ₀.hb_pos
      hb_dvd := circ₀.hb_dvd
      hb_support := hsum_eq.symm ▸ circ₀.hb_support
    }, rfl, rfl, hsum_eq, fun _ _ σ τ => hclose σ τ⟩
  intro ls
  induction ls with
  | nil => intro ε' hε'; exact ⟨[], rfl, fun σ τ => by simp [hε']⟩
  | cons L rest ih =>
    intro ε' hε'
    let A := rest.foldl (fun acc layer => unroundedLayerUnitaryOnRing h3b circ₀.hPeriod layer * acc) 1
    let B := unroundedLayerUnitaryOnRing h3b circ₀.hPeriod L
    obtain ⟨δ, hδ_pos, hmul⟩ := mat_mul_close A B hε'
    obtain ⟨L_alg, hL_max, hL_close⟩ := exists_alg_layer_close h3b circ₀.hPeriod L hδ_pos
    obtain ⟨rest_alg, hrest_sum, hrest_close⟩ := ih hδ_pos
    refine ⟨L_alg :: rest_alg, by simp [hL_max, hrest_sum], fun σ τ => ?_⟩
    simp only [List.foldl_cons, Matrix.mul_one]
    rw [foldl_mul_left (fun layer => layerUnitaryOnRing h3b circ₀.hPeriod layer) rest_alg,
      foldl_mul_left (fun layer => unroundedLayerUnitaryOnRing h3b circ₀.hPeriod layer) rest]
    exact hmul _ _ hrest_close hL_close σ τ

/-- **Full Pure-Mathlib Unrounded-to-Rounded Section 5 Theorem (`round_unrounded_circuit_of_eq13`):**
Given ANY `UnroundedPeriodicCircuit spec` whose unrounded edge matrix `a₀` satisfies Eq. (13)
against a Hermitian window operator `K_win` (`K_win |0^m⟩ = 0`, `‖W_m(a₀) - K_win‖ ≤ δ_s`),
edge-norm bound `‖j₀‖ ≤ M₀`, and lower bound `K_win ≥ (1 - θ) g₁ R_m + θ κ N_m` on `ran R_m`:
for EVERY slack `t > 0`, Gram–Schmidt algebraic unitary rounding produces an ACTUAL algebraic
`PeriodicCircuit spec` satisfying ALL FOUR inequalities of
`LiZouDisentanglingInput.truncated_periodic_circuits`! -/
theorem round_unrounded_circuit_of_eq13 (spec : SpinChainSpec)
    (circ₀ : UnroundedPeriodicCircuit spec)
    (m : ℕ) (hm : 2 ≤ m)
    {M₀ δ_s g₁ κ t : ℝ} (hδ : 0 ≤ δ_s) (ht : 0 < t)
    (K_win : LocalObs ((spec.d * spec.d) ^ circ₀.b) m)
    (hK_vac : ∀ σ, K_win σ (fun _ => ⟨0, block_dim_pos (b := circ₀.b) spec.hd⟩) = 0)
    (hEq13_up : ((δ_s : ℂ) • (1 : LocalObs ((spec.d * spec.d) ^ circ₀.b) m) -
      (windowOp (block_dim_pos (b := circ₀.b) spec.hd) m hm (computedUnroundedEdgeMatrix spec circ₀) - K_win)).PosSemidef)
    (hEq13_lo : ((δ_s : ℂ) • (1 : LocalObs ((spec.d * spec.d) ^ circ₀.b) m) +
      (windowOp (block_dim_pos (b := circ₀.b) spec.hd) m hm (computedUnroundedEdgeMatrix spec circ₀) - K_win)).PosSemidef)
    (hj₀_up : ((M₀ : ℂ) • (1 : LocalObs ((spec.d * spec.d) ^ circ₀.b) 2) -
      vacuumFreeEdge (block_dim_pos (b := circ₀.b) spec.hd) (computedUnroundedEdgeMatrix spec circ₀)).PosSemidef)
    (hj₀_lo : ((M₀ : ℂ) • (1 : LocalObs ((spec.d * spec.d) ^ circ₀.b) 2) +
      vacuumFreeEdge (block_dim_pos (b := circ₀.b) spec.hd) (computedUnroundedEdgeMatrix spec circ₀)).PosSemidef)
    (hK_lower : ∀ (θ : ℝ), 0 < θ → θ < 1 →
      ∀ (ψ : (Fin m → Fin ((spec.d * spec.d) ^ circ₀.b)) → ℂ),
        ψ (fun _ => ⟨0, block_dim_pos (b := circ₀.b) spec.hd⟩) = 0 →
        ((1 - θ) * g₁) * (star ψ ⬝ᵥ (windowNonVacProj (block_dim_pos (b := circ₀.b) spec.hd) m *ᵥ ψ)).re +
        (θ * κ) * (star ψ ⬝ᵥ (windowDefectOp (block_dim_pos (b := circ₀.b) spec.hd) m *ᵥ ψ)).re ≤
        (star ψ ⬝ᵥ (K_win *ᵥ ψ)).re) :
    ∃ circ : PeriodicCircuit spec,
      let hD := block_dim_pos (b := circ.b) spec.hd
      let a := computedEdgeMatrix spec circ
      let j_op := vacuumFreeEdge hD a
      let z := residualVacVec hD a
      ((((M₀ + t) : ℝ) : ℂ) • (1 : LocalObs ((spec.d * spec.d) ^ circ.b) 2) - j_op).PosSemidef ∧
      ((((M₀ + t) : ℝ) : ℂ) • (1 : LocalObs ((spec.d * spec.d) ^ circ.b) 2) + j_op).PosSemidef ∧
      (∑ σ : Fin 2 → Fin ((spec.d * spec.d) ^ circ.b), ‖z σ‖ ^ 2 ≤ (δ_s + t) ^ 2) ∧
      (∀ (θ : ℝ), 0 < θ → θ < 1 →
        ∀ (ψ : (Fin m → Fin ((spec.d * spec.d) ^ circ.b)) → ℂ),
          ψ (fun _ => ⟨0, hD⟩) = 0 →
          (((1 - θ) * g₁ - ((m : ℝ) + 2) * δ_s - t) *
              (star ψ ⬝ᵥ (windowNonVacProj hD m *ᵥ ψ)).re +
            (θ * κ - t) *
              (star ψ ⬝ᵥ (windowDefectOp hD m *ᵥ ψ)).re) ≤
            (star ψ ⬝ᵥ (windowOp hD m hm j_op *ᵥ ψ)).re) := by
  let dDbl := spec.d * spec.d
  let D := dDbl ^ circ₀.b
  let hD : 0 < D := block_dim_pos (b := circ₀.b) spec.hd
  let h3b : 0 < 3 * circ₀.b := three_mul_b_pos_unrounded circ₀
  let S := (circ₀.layers.map (·.maxGateLen)).sum
  let a₀ := computedUnroundedEdgeMatrix spec circ₀
  have ha₀_00 : a₀ (fun _ => ⟨0, hD⟩) (fun _ => ⟨0, hD⟩) = 0 := by
    dsimp only [a₀, computedUnroundedEdgeMatrix]
    change _ - _ * (1 : ℂ) = 0; ring
  obtain ⟨hz₀_le, hWj₀_up, hWj₀_lo⟩ :=
    unrounded_vac_and_window_bounds_of_eq13 hD m hm a₀ ha₀_00 K_win hK_vac hδ hEq13_up hEq13_lo
  -- Define the continuous map from ring unitary `U` on `3 * circ₀.b` sites to `(j(U), z(U), W_m(j(U)))`!
  let padTo3b (σ : Fin 2 → Fin D) : Fin (3 * circ₀.b) → Fin dDbl :=
    fun k =>
      if hk : k.val < 2 * circ₀.b then blockedConfigEquiv dDbl circ₀.b 2 σ ⟨k.val, hk⟩
      else ⟨0, Nat.mul_pos (Nat.lt_of_lt_of_le (Nat.succ_pos 1) spec.hd)
        (Nat.lt_of_lt_of_le (Nat.succ_pos 1) spec.hd)⟩
  let edgeOfU (U : LocalObs dDbl (3 * circ₀.b)) : LocalObs D 2 :=
    let raw3b : LocalObs dDbl (3 * circ₀.b) :=
      ∑ x : Fin circ₀.b,
        let term := embedOnRing h3b ⟨(S + x.val) % (3 * circ₀.b), Nat.mod_lt _ h3b⟩
          (doubledInteraction spec)
        U * term * Uᴴ
    let rawEdge : LocalObs D 2 := fun σ τ => raw3b (padTo3b σ) (padTo3b τ)
    let e00 : ℂ := rawEdge (fun _ => ⟨0, hD⟩) (fun _ => ⟨0, hD⟩)
    rawEdge - e00 • (1 : LocalObs D 2)
  have hite_cont : ∀ {α : Type} [TopologicalSpace α] {P : Prop} [Decidable P]
      {f g : α → ℂ}, Continuous f → Continuous g → Continuous (fun x => if P then f x else g x) := by
    intro α _ P _ f g hf hg; by_cases h : P <;> simp [h, hf, hg]
  have hedge_cont : Continuous (fun (U : (Fin (3 * circ₀.b) → Fin dDbl) → (Fin (3 * circ₀.b) → Fin dDbl) → ℂ) =>
      (fun σ τ => edgeOfU (Matrix.of U) σ τ)) := by
    let raw3bFun (U : (Fin (3 * circ₀.b) → Fin dDbl) → (Fin (3 * circ₀.b) → Fin dDbl) → ℂ)
        (σ τ : Fin (3 * circ₀.b) → Fin dDbl) : ℂ :=
      ∑ x : Fin circ₀.b,
        (Matrix.of U *
          embedOnRing h3b ⟨(S + x.val) % (3 * circ₀.b), Nat.mod_lt _ h3b⟩ (doubledInteraction spec) *
          (Matrix.of U)ᴴ) σ τ
    have hraw3b_cont : Continuous raw3bFun := by
      refine continuous_pi (fun σ => continuous_pi (fun τ => ?_))
      dsimp only [raw3bFun]
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply]
      refine continuous_finset_sum _ (fun x _ => continuous_finset_sum _ (fun ρ₂ _ => ?_))
      exact (continuous_finset_sum _ (fun ρ₁ _ =>
        ((continuous_apply ρ₁).comp (continuous_apply σ)).mul continuous_const)).mul
        (continuous_star.comp ((continuous_apply ρ₂).comp (continuous_apply τ)))
    refine continuous_pi (fun σ => continuous_pi (fun τ => ?_))
    have heq : (fun (U : (Fin (3 * circ₀.b) → Fin dDbl) → (Fin (3 * circ₀.b) → Fin dDbl) → ℂ) =>
        edgeOfU (Matrix.of U) σ τ) =
        fun U => raw3bFun U (padTo3b σ) (padTo3b τ) -
          raw3bFun U (padTo3b (fun _ => ⟨0, hD⟩)) (padTo3b (fun _ => ⟨0, hD⟩)) * (1 : LocalObs D 2) σ τ := by
      funext U
      change (∑ x : Fin circ₀.b,
          Matrix.of U *
            embedOnRing h3b ⟨(S + x.val) % (3 * circ₀.b), Nat.mod_lt _ h3b⟩ (doubledInteraction spec) *
            (Matrix.of U)ᴴ) (padTo3b σ) (padTo3b τ) -
        (∑ x : Fin circ₀.b,
          Matrix.of U *
            embedOnRing h3b ⟨(S + x.val) % (3 * circ₀.b), Nat.mod_lt _ h3b⟩ (doubledInteraction spec) *
            (Matrix.of U)ᴴ) (padTo3b (fun _ => ⟨0, hD⟩)) (padTo3b (fun _ => ⟨0, hD⟩)) *
          (1 : LocalObs D 2) σ τ = _
      simp only [Matrix.sum_apply, raw3bFun]
    rw [heq]
    exact ((continuous_apply (padTo3b τ)).comp ((continuous_apply (padTo3b σ)).comp hraw3b_cont)).sub
      (((continuous_apply (padTo3b (fun _ => ⟨0, hD⟩))).comp
        ((continuous_apply (padTo3b (fun _ => ⟨0, hD⟩))).comp hraw3b_cont)).mul continuous_const)
  have hshift_cont : Continuous (fun (a : (Fin 2 → Fin D) → (Fin 2 → Fin D) → ℂ) =>
      (fun σ τ => shiftedEdge hD a σ τ)) := by
    let entryCont (x y : Fin 2 → Fin D) : Continuous (fun (a : (Fin 2 → Fin D) → (Fin 2 → Fin D) → ℂ) => a x y) :=
      (continuous_apply y).comp (continuous_apply x)
    have hcre : ∀ α : Fin D, Continuous (fun (a : (Fin 2 → Fin D) → (Fin 2 → Fin D) → ℂ) => creationLeft hD a α) := by
      intro α; unfold creationLeft
      exact hite_cont continuous_const (entryCont _ _)
    have hDu : ∀ σ τ : Fin 1 → Fin D,
        Continuous (fun (a : (Fin 2 → Fin D) → (Fin 2 → Fin D) → ℂ) => vacColOp hD (creationLeft hD a) σ τ) := by
      intro σ τ; unfold vacColOp
      exact ((hcre (σ 0)).mul continuous_const).add (continuous_const.mul (continuous_star.comp (hcre (τ 0))))
    refine continuous_pi (fun σ => continuous_pi (fun τ => ?_))
    unfold shiftedEdge
    have hL : Continuous (fun (a : (Fin 2 → Fin D) → (Fin 2 → Fin D) → ℂ) => leftBlockOp (vacColOp hD (creationLeft hD a)) σ τ) := by
      unfold leftBlockOp; exact hite_cont (hDu _ _) continuous_const
    have hR : Continuous (fun (a : (Fin 2 → Fin D) → (Fin 2 → Fin D) → ℂ) => rightBlockOp (vacColOp hD (creationLeft hD a)) σ τ) := by
      unfold rightBlockOp; exact hite_cont (hDu _ _) continuous_const
    exact ((entryCont σ τ).sub hL).add hR
  have hz_cont : Continuous (fun (a : (Fin 2 → Fin D) → (Fin 2 → Fin D) → ℂ) =>
      ∑ σ : Fin 2 → Fin D, ‖residualVacVec hD a σ‖ ^ 2) := by
    refine continuous_finset_sum _ (fun σ _ => ?_)
    exact (continuous_norm.comp ((continuous_apply (fun _ => ⟨0, hD⟩)).comp ((continuous_apply σ).comp hshift_cont))).pow 2
  have hj_cont : Continuous (fun (a : (Fin 2 → Fin D) → (Fin 2 → Fin D) → ℂ) =>
      (fun σ τ => vacuumFreeEdge hD a σ τ)) := by
    let z0 : Fin 2 → Fin D := fun _ => ⟨0, hD⟩
    refine continuous_pi (fun σ => continuous_pi (fun τ => ?_))
    unfold vacuumFreeEdge vacPerturb residualVacVec
    refine ((continuous_apply τ).comp ((continuous_apply σ).comp hshift_cont)).sub ?_
    have h1 : Continuous (fun (a : (Fin 2 → Fin D) → (Fin 2 → Fin D) → ℂ) =>
        shiftedEdge hD a σ z0 * (if τ = z0 then (1 : ℂ) else 0)) :=
      ((continuous_apply z0).comp ((continuous_apply σ).comp hshift_cont)).mul continuous_const
    have h2 : Continuous (fun (a : (Fin 2 → Fin D) → (Fin 2 → Fin D) → ℂ) =>
        (if σ = z0 then (1 : ℂ) else 0) * star (shiftedEdge hD a τ z0)) :=
      continuous_const.mul (continuous_star.comp ((continuous_apply z0).comp ((continuous_apply τ).comp hshift_cont)))
    exact h1.add h2
  have hW_cont : Continuous (fun (j : (Fin 2 → Fin D) → (Fin 2 → Fin D) → ℂ) =>
      (fun σ τ => windowOp hD m hm j σ τ)) := by
    let entryCont (x y : Fin 2 → Fin D) : Continuous (fun (j : (Fin 2 → Fin D) → (Fin 2 → Fin D) → ℂ) => j x y) :=
      (continuous_apply y).comp (continuous_apply x)
    refine continuous_pi (fun σ => continuous_pi (fun τ => ?_))
    unfold windowOp leftVacuumCompress rightVacuumCompress embedSubinterval
    have hL : Continuous (fun (j : (Fin 2 → Fin D) → (Fin 2 → Fin D) → ℂ) =>
        if ∀ k : Fin m, (k.val < 0 ∨ 0 + 1 ≤ k.val) → σ k = τ k then
          j (fun i => if i = 0 then ⟨0, hD⟩ else σ ⟨0 + (0 : Fin 1).val, by omega⟩)
            (fun i => if i = 0 then ⟨0, hD⟩ else τ ⟨0 + (0 : Fin 1).val, by omega⟩)
        else 0) := hite_cont (entryCont _ _) continuous_const
    have hM : Continuous (fun (j : (Fin 2 → Fin D) → (Fin 2 → Fin D) → ℂ) =>
        (∑ i : Fin (m - 1), (fun σ' τ' =>
          if ∀ k : Fin m, (k.val < i.val ∨ i.val + 2 ≤ k.val) → σ' k = τ' k then
            j (fun l => σ' ⟨i.val + l.val, by have := l.isLt; have := i.isLt; omega⟩)
              (fun l => τ' ⟨i.val + l.val, by have := l.isLt; have := i.isLt; omega⟩)
          else 0 : LocalObs D m)) σ τ) := by
      have heqM : (fun (j : (Fin 2 → Fin D) → (Fin 2 → Fin D) → ℂ) =>
          (∑ i : Fin (m - 1), (fun σ' τ' =>
            if ∀ k : Fin m, (k.val < i.val ∨ i.val + 2 ≤ k.val) → σ' k = τ' k then
              j (fun l => σ' ⟨i.val + l.val, by have := l.isLt; have := i.isLt; omega⟩)
                (fun l => τ' ⟨i.val + l.val, by have := l.isLt; have := i.isLt; omega⟩)
            else 0 : LocalObs D m)) σ τ) =
          fun j => ∑ i : Fin (m - 1),
            if ∀ k : Fin m, (k.val < i.val ∨ i.val + 2 ≤ k.val) → σ k = τ k then
              j (fun l => σ ⟨i.val + l.val, by have := l.isLt; have := i.isLt; omega⟩)
                (fun l => τ ⟨i.val + l.val, by have := l.isLt; have := i.isLt; omega⟩)
            else 0 := by
        funext j; exact Matrix.sum_apply σ τ _ _
      rw [heqM]
      exact continuous_finset_sum _ (fun i _ => hite_cont (entryCont _ _) continuous_const)
    have hR : Continuous (fun (j : (Fin 2 → Fin D) → (Fin 2 → Fin D) → ℂ) =>
        if ∀ k : Fin m, (k.val < m - 1 ∨ m - 1 + 1 ≤ k.val) → σ k = τ k then
          j (fun i => if i = 0 then σ ⟨m - 1 + (0 : Fin 1).val, by omega⟩ else ⟨0, hD⟩)
            (fun i => if i = 0 then τ ⟨m - 1 + (0 : Fin 1).val, by omega⟩ else ⟨0, hD⟩)
        else 0) := hite_cont (entryCont _ _) continuous_const
    exact (hL.add hM).add hR
  -- Compose with `edgeOfU` at `U₀ := unroundedCircuitUnitaryOnRing circ₀ (3 * circ₀.b) h3b`!
  let U₀ := unroundedCircuitUnitaryOnRing circ₀ (3 * circ₀.b) h3b
  have hedge_U₀ : edgeOfU U₀ = a₀ := rfl
  let N2 : ℝ := (Fintype.card (Fin 2 → Fin D) : ℝ)
  let Nm : ℝ := (Fintype.card (Fin m → Fin D) : ℝ)
  have hN2_pos : 0 < N2 := by
    dsimp only [N2]; rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]; positivity
  have hNm_pos : 0 < Nm := by
    dsimp only [Nm]; rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]; positivity
  have hev_j : ∀ᶠ (U : (Fin (3 * circ₀.b) → Fin dDbl) → (Fin (3 * circ₀.b) → Fin dDbl) → ℂ)
      in nhds (fun σ τ => U₀ σ τ),
      dist (fun σ τ => vacuumFreeEdge hD (edgeOfU U) σ τ)
           (fun σ τ => vacuumFreeEdge hD a₀ σ τ) < t / N2 := by
    have h1 := (hj_cont.comp hedge_cont).continuousAt (x := fun σ τ => U₀ σ τ)
    exact h1.eventually (Metric.ball_mem_nhds _ (div_pos ht hN2_pos))
  have hev_z : ∀ᶠ (U : (Fin (3 * circ₀.b) → Fin dDbl) → (Fin (3 * circ₀.b) → Fin dDbl) → ℂ)
      in nhds (fun σ τ => U₀ σ τ),
      ∑ σ : Fin 2 → Fin D, ‖residualVacVec hD (edgeOfU U) σ‖ ^ 2 < (δ_s + t) ^ 2 := by
    have h1 := (hz_cont.comp hedge_cont).continuousAt (x := fun σ τ => U₀ σ τ)
    have hlt : ∑ σ : Fin 2 → Fin D, ‖residualVacVec hD a₀ σ‖ ^ 2 < (δ_s + t) ^ 2 :=
      lt_of_le_of_lt hz₀_le (by nlinarith)
    exact h1.eventually (Iio_mem_nhds hlt)
  have hev_W : ∀ᶠ (U : (Fin (3 * circ₀.b) → Fin dDbl) → (Fin (3 * circ₀.b) → Fin dDbl) → ℂ)
      in nhds (fun σ τ => U₀ σ τ),
      dist (fun σ τ => windowOp hD m hm (vacuumFreeEdge hD (edgeOfU U)) σ τ)
           (fun σ τ => windowOp hD m hm (vacuumFreeEdge hD a₀) σ τ) < t / Nm := by
    have h1 := ((hW_cont.comp hj_cont).comp hedge_cont).continuousAt (x := fun σ τ => U₀ σ τ)
    exact h1.eventually (Metric.ball_mem_nhds _ (div_pos ht hNm_pos))
  obtain ⟨ε_U, hε_U_pos, hε_U_ball⟩ := Metric.eventually_nhds_iff.mp (hev_j.and (hev_z.and hev_W))
  obtain ⟨circ, _hper_eq, hb_eq, hS_eq, hU_close⟩ := exists_alg_circuit_close spec circ₀ hε_U_pos
  -- Transport along `hb_eq : circ.b = circ₀.b`!
  rcases circ with ⟨c_per, hc_per, c_layers, c_b, hc_b_pos, hc_b_dvd, hc_b_supp⟩
  dsimp only at hb_eq hS_eq hU_close
  subst hb_eq
  let circ' : PeriodicCircuit spec :=
    { period := c_per, hPeriod := hc_per, layers := c_layers, b := circ₀.b,
      hb_pos := hc_b_pos, hb_dvd := hc_b_dvd, hb_support := hc_b_supp }
  let U_alg := circuitUnitaryOnRing circ' (3 * circ₀.b) h3b
  have hdist_U : dist (fun σ τ => U_alg σ τ) (fun σ τ => U₀ σ τ) < ε_U := by
    rw [dist_pi_lt_iff hε_U_pos]; intro σ; rw [dist_pi_lt_iff hε_U_pos]; intro τ
    rw [Complex.dist_eq]; exact hU_close h3b h3b σ τ
  obtain ⟨hj_ball, hz_lt, hW_ball⟩ := hε_U_ball hdist_U
  have hedge_alg : computedEdgeMatrix spec circ' = edgeOfU U_alg := by
    unfold computedEdgeMatrix
    dsimp only [edgeOfU, padTo3b, circ', U_alg]
    have hS_eq' : (c_layers.map (·.maxGateLen)).sum = S := hS_eq
    simp only [hS_eq']
    rfl
  have ha_herm : (computedEdgeMatrix spec circ').IsHermitian := computedEdgeMatrix_isHermitian spec circ'
  have hj_herm : (vacuumFreeEdge hD (computedEdgeMatrix spec circ')).IsHermitian :=
    vacuumFreeEdge_isHermitian hD ha_herm
  have hj₀_herm : (vacuumFreeEdge hD a₀).IsHermitian := by
    have h1H : ((M₀ : ℂ) • (1 : LocalObs D 2)).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
        Complex.star_def, Complex.conj_ofReal]
    have h := hj₀_lo.isHermitian.sub h1H
    have heq : ((M₀ : ℂ) • (1 : LocalObs D 2) + vacuumFreeEdge hD a₀) - (M₀ : ℂ) • 1 = vacuumFreeEdge hD a₀ := by abel
    rwa [heq] at h
  have hj_ent : ∀ σ τ, ‖(vacuumFreeEdge hD (computedEdgeMatrix spec circ') - vacuumFreeEdge hD a₀) σ τ‖ ≤ t / N2 := by
    intro σ τ
    rw [hedge_alg, Matrix.sub_apply]
    have h1 := dist_le_pi_dist (fun σ τ => vacuumFreeEdge hD (edgeOfU U_alg) σ τ)
      (fun σ τ => vacuumFreeEdge hD a₀ σ τ) σ
    have h2 := dist_le_pi_dist (fun τ => vacuumFreeEdge hD (edgeOfU U_alg) σ τ)
      (fun τ => vacuumFreeEdge hD a₀ σ τ) τ
    rw [Complex.dist_eq] at h2; linarith
  have hdj_psd := posSemidef_of_entrywise_le (hj_herm.sub hj₀_herm) (le_of_lt (div_pos ht hN2_pos)) hj_ent
  have htN2 : t / N2 * (Fintype.card (Fin 2 → Fin D) : ℝ) = t := div_mul_cancel₀ t (ne_of_gt hN2_pos)
  rw [htN2] at hdj_psd
  have hW_herm : (windowOp hD m hm (vacuumFreeEdge hD (computedEdgeMatrix spec circ')) -
      windowOp hD m hm (vacuumFreeEdge hD a₀)).IsHermitian := by
    rw [← windowOp_sub]
    have hsub := hj_herm.sub hj₀_herm
    unfold windowOp
    have hL : (leftVacuumCompress hD (vacuumFreeEdge hD (computedEdgeMatrix spec circ') - vacuumFreeEdge hD a₀)).IsHermitian := by
      ext σ τ; rw [Matrix.conjTranspose_apply]
      have hE := congrFun (congrFun hsub.eq (fun i => if i = 0 then ⟨0, hD⟩ else σ 0))
        (fun i => if i = 0 then ⟨0, hD⟩ else τ 0)
      simpa [leftVacuumCompress, Matrix.conjTranspose_apply] using hE
    have hR : (rightVacuumCompress hD (vacuumFreeEdge hD (computedEdgeMatrix spec circ') - vacuumFreeEdge hD a₀)).IsHermitian := by
      ext σ τ; rw [Matrix.conjTranspose_apply]
      have hE := congrFun (congrFun hsub.eq (fun i => if i = 0 then σ 0 else ⟨0, hD⟩))
        (fun i => if i = 0 then τ 0 else ⟨0, hD⟩)
      simpa [rightVacuumCompress, Matrix.conjTranspose_apply] using hE
    have hembH : ∀ {r : ℕ} (off : ℕ) (hoff : off + r ≤ m) {A : LocalObs D r}, A.IsHermitian →
        (embedSubinterval off hoff A).IsHermitian := by
      intro r off hoff A hA; ext σ τ; rw [Matrix.conjTranspose_apply]
      unfold embedSubinterval; split_ifs with h1 h2 h2
      · have hE := congrFun (congrFun hA.eq
          (fun j : Fin r => σ ⟨off + j.val, by have := j.isLt; omega⟩))
          (fun j : Fin r => τ ⟨off + j.val, by have := j.isLt; omega⟩)
        simpa [Matrix.conjTranspose_apply] using hE
      · exact absurd (fun k hk => (h1 k hk).symm) h2
      · exact absurd (fun k hk => (h2 k hk).symm) h1
      · simp
    rw [Matrix.IsHermitian, Matrix.conjTranspose_add, Matrix.conjTranspose_add, Matrix.conjTranspose_sum,
      (hembH _ _ hL).eq, (hembH _ _ hR).eq]
    congr 2
    exact Finset.sum_congr rfl (fun i _ => (hembH _ _ hsub).eq)
  have hW_ent : ∀ σ τ, ‖(windowOp hD m hm (vacuumFreeEdge hD (computedEdgeMatrix spec circ')) -
      windowOp hD m hm (vacuumFreeEdge hD a₀)) σ τ‖ ≤ t / Nm := by
    intro σ τ
    rw [hedge_alg, Matrix.sub_apply]
    have h1 := dist_le_pi_dist (fun σ τ => windowOp hD m hm (vacuumFreeEdge hD (edgeOfU U_alg)) σ τ)
      (fun σ τ => windowOp hD m hm (vacuumFreeEdge hD a₀) σ τ) σ
    have h2 := dist_le_pi_dist (fun τ => windowOp hD m hm (vacuumFreeEdge hD (edgeOfU U_alg)) σ τ)
      (fun τ => windowOp hD m hm (vacuumFreeEdge hD a₀) σ τ) τ
    rw [Complex.dist_eq] at h2; linarith
  have hdW_psd := posSemidef_of_entrywise_le hW_herm (le_of_lt (div_pos ht hNm_pos)) hW_ent
  have htNm : t / Nm * (Fintype.card (Fin m → Fin D) : ℝ) = t := div_mul_cancel₀ t (ne_of_gt hNm_pos)
  rw [htNm] at hdW_psd
  refine ⟨circ', ?_, ?_, ?_, ?_⟩
  · -- `(M₀ + t) I - j_alg ≥ 0`
    have heq : (((M₀ + t : ℝ) : ℂ) • (1 : LocalObs D 2) - vacuumFreeEdge hD (computedEdgeMatrix spec circ')) =
        ((M₀ : ℂ) • 1 - vacuumFreeEdge hD a₀) +
        ((t : ℂ) • 1 - (vacuumFreeEdge hD (computedEdgeMatrix spec circ') - vacuumFreeEdge hD a₀)) := by
      ext σ τ; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Complex.ofReal_add]; ring
    rw [heq]; exact hj₀_up.add hdj_psd.1
  · -- `(M₀ + t) I + j_alg ≥ 0`
    have heq : (((M₀ + t : ℝ) : ℂ) • (1 : LocalObs D 2) + vacuumFreeEdge hD (computedEdgeMatrix spec circ')) =
        ((M₀ : ℂ) • 1 + vacuumFreeEdge hD a₀) +
        ((t : ℂ) • 1 + (vacuumFreeEdge hD (computedEdgeMatrix spec circ') - vacuumFreeEdge hD a₀)) := by
      ext σ τ; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Complex.ofReal_add]; ring
    rw [heq]; exact hj₀_lo.add hdj_psd.2
  · -- `∑ ‖z_alg σ‖² ≤ (δ_s + t)²`
    rw [hedge_alg]; exact le_of_lt hz_lt
  · -- Window lower bound on `ψ` with `ψ |0^m⟩ = 0`!
    intro θ hθ0 hθ1 ψ hψ0
    have hK := hK_lower θ hθ0 hθ1 ψ hψ0
    have hdiff_tot : ((((((m : ℝ) + 2) * δ_s + t : ℝ) : ℂ) • (1 : LocalObs D m) +
        (windowOp hD m hm (vacuumFreeEdge hD (computedEdgeMatrix spec circ')) - K_win))).PosSemidef := by
      have heq : ((((((m : ℝ) + 2) * δ_s + t : ℝ) : ℂ) • (1 : LocalObs D m) +
          (windowOp hD m hm (vacuumFreeEdge hD (computedEdgeMatrix spec circ')) - K_win))) =
          (((((m : ℝ) + 2) * δ_s : ℝ) : ℂ) • 1 + (windowOp hD m hm (vacuumFreeEdge hD a₀) - K_win)) +
          ((t : ℂ) • 1 + (windowOp hD m hm (vacuumFreeEdge hD (computedEdgeMatrix spec circ')) -
            windowOp hD m hm (vacuumFreeEdge hD a₀))) := by
        ext σ τ; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
          Complex.ofReal_add, Complex.ofReal_mul]; ring
      rw [heq]; exact hWj₀_lo.add hdW_psd.2
    have hq := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hdiff_tot).2 ψ
    rw [Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_add, dotProduct_sub, dotProduct_smul, smul_eq_mul, Complex.le_def] at hq
    have hRm_eq : (star ψ ⬝ᵥ (windowNonVacProj hD m *ᵥ ψ)).re = (star ψ ⬝ᵥ ψ).re := by
      have h1 : star ψ ⬝ᵥ (windowNonVacProj hD m *ᵥ ψ) = star ψ ⬝ᵥ ψ := by
        simp only [dotProduct, Matrix.mulVec, Pi.star_apply]
        refine Finset.sum_congr rfl (fun σ _ => ?_)
        by_cases hσ : σ = (fun _ => ⟨0, hD⟩)
        · subst hσ; simp [hψ0]
        · rw [Finset.sum_eq_single σ]
          · simp [windowNonVacProj, hσ]
          · intro τ _ hτ; simp [windowNonVacProj, Ne.symm hτ]
          · intro h; exact absurd (Finset.mem_univ _) h
      rw [h1]
    have hNm_nn : 0 ≤ (star ψ ⬝ᵥ (windowDefectOp hD m *ᵥ ψ)).re := by
      have h1 : star ψ ⬝ᵥ (windowDefectOp hD m *ᵥ ψ) =
          ((∑ σ : Fin m → Fin D, ((Finset.univ.filter (fun i : Fin m => σ i ≠ ⟨0, hD⟩)).card : ℝ) * ‖ψ σ‖ ^ 2 : ℝ) : ℂ) := by
        simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Complex.ofReal_sum]
        refine Finset.sum_congr rfl (fun σ _ => ?_)
        rw [Finset.sum_eq_single σ]
        · simp only [windowDefectOp, ↓reduceIte, Complex.ofReal_mul, Complex.ofReal_natCast]
          have hmul : star (ψ σ) * (((Finset.univ.filter (fun i : Fin m => σ i ≠ ⟨0, hD⟩)).card : ℂ) * ψ σ) =
              ((Finset.univ.filter (fun i : Fin m => σ i ≠ ⟨0, hD⟩)).card : ℂ) * (star (ψ σ) * ψ σ) := by ring
          rw [hmul, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow]
        · intro τ _ hτ; simp [windowDefectOp, Ne.symm hτ]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [h1, Complex.ofReal_re]
      exact Finset.sum_nonneg (fun _ _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
    simp only [Complex.zero_re, Complex.add_re, Complex.sub_re, Complex.re_ofReal_mul] at hq
    have hdiff_le : (star ψ ⬝ᵥ (K_win *ᵥ ψ)).re -
        (((m : ℝ) + 2) * δ_s + t) * (star ψ ⬝ᵥ (windowNonVacProj hD m *ᵥ ψ)).re ≤
        (star ψ ⬝ᵥ (windowOp hD m hm (vacuumFreeEdge hD (computedEdgeMatrix spec circ')) *ᵥ ψ)).re := by
      rw [hRm_eq]; linarith [hq.1]
    have htNm_le : (θ * κ - t) * (star ψ ⬝ᵥ (windowDefectOp hD m *ᵥ ψ)).re ≤
        (θ * κ) * (star ψ ⬝ᵥ (windowDefectOp hD m *ᵥ ψ)).re := by
      nlinarith
    linarith

/-! ### Part 5: Deriving `‖j₀‖ ≤ ‖a′‖ ≤ 3 ‖a₀‖` Directly from the Raw Edge Bound (`j₀ = Q a′ Q`) -/

/-- **Pure-Mathlib Operator-Norm Bound on `vacuumFreeEdge` from Raw Edge Matrix `a`:**
For any Hermitian two-block edge matrix `a : LocalObs D 2` with `a |00⟩⟨00| = 0` and raw
operator-norm bound `((M_a : ℂ) • 1 ± a).PosSemidef` (`0 ≤ M_a`):
1. `u = creationLeft hD a` satisfies `‖u‖² ≤ M_a²`, so `((M_a : ℂ) • 1 ± vacColOp hD u).PosSemidef`;
2. `shiftedEdge hD a = a - leftBlockOp D(u) + rightBlockOp D(u)` satisfies
   `(((3 * M_a : ℝ) : ℂ) • 1 ± shiftedEdge hD a).PosSemidef`;
3. Since `vacuumFreeEdge hD a = Q * shiftedEdge hD a * Q` where `Q = 1 - |00⟩⟨00|` is an
   orthogonal projection, `vacuumFreeEdge hD a` satisfies
   `(((3 * M_a : ℝ) : ℂ) • 1 ± vacuumFreeEdge hD a).PosSemidef`! -/
theorem vacuumFreeEdge_opNorm_le_three_mul {D : ℕ} (hD : 0 < D)
    {a : LocalObs D 2} (ha_herm : a.IsHermitian)
    (h00 : a (fun _ => ⟨0, hD⟩) (fun _ => ⟨0, hD⟩) = 0)
    {M_a : ℝ} (hMa : 0 ≤ M_a)
    (ha_up : ((M_a : ℂ) • (1 : LocalObs D 2) - a).PosSemidef)
    (ha_lo : ((M_a : ℂ) • (1 : LocalObs D 2) + a).PosSemidef) :
    (((3 * M_a : ℝ) : ℂ) • (1 : LocalObs D 2) - vacuumFreeEdge hD a).PosSemidef ∧
    (((3 * M_a : ℝ) : ℂ) • (1 : LocalObs D 2) + vacuumFreeEdge hD a).PosSemidef := by
  let z0 : Fin 2 → Fin D := fun _ => ⟨0, hD⟩
  let u := creationLeft hD a
  have hu0 : u ⟨0, hD⟩ = 0 := creationLeft_zero hD a
  -- Step 1: `∑ α, ‖u α‖² ≤ ∑ σ, ‖a σ z0‖² ≤ M_a²`.
  have hu_norm_sq : ∑ α : Fin D, ‖u α‖ ^ 2 ≤ M_a ^ 2 := by
    let emb : Fin D → (Fin 2 → Fin D) := fun α i => if i = 0 then α else ⟨0, hD⟩
    have hemb_inj : Function.Injective emb := fun α₁ α₂ h => by
      simpa [emb] using congrFun h 0
    have hle_sum : ∑ α : Fin D, ‖u α‖ ^ 2 ≤ ∑ σ : Fin 2 → Fin D, ‖a σ z0‖ ^ 2 := by
      have hterm : ∀ α : Fin D, ‖u α‖ ^ 2 ≤ ‖a (emb α) z0‖ ^ 2 := by
        intro α; dsimp only [u, creationLeft, emb, z0]
        by_cases hα : α = ⟨0, hD⟩
        · simp [hα]
        · simp [hα]
      calc ∑ α : Fin D, ‖u α‖ ^ 2
          ≤ ∑ α : Fin D, ‖a (emb α) z0‖ ^ 2 := Finset.sum_le_sum (fun α _ => hterm α)
        _ = ∑ σ ∈ Finset.univ.image emb, ‖a σ z0‖ ^ 2 :=
            (Finset.sum_image (f := fun σ => ‖a σ z0‖ ^ 2) (fun x _ y _ h => hemb_inj h)).symm
        _ ≤ ∑ σ : Fin 2 → Fin D, ‖a σ z0‖ ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)
    let e0 : (Fin 2 → Fin D) → ℂ := Pi.single z0 1
    have he0_norm : ∑ σ : Fin 2 → Fin D, ‖e0 σ‖ ^ 2 = 1 := by
      rw [Finset.sum_eq_single z0]
      · simp [e0]
      · intro σ _ hσ; simp [e0, hσ]
      · intro h; exact absurd (Finset.mem_univ z0) h
    have hmul_e0 : ∀ σ, (a *ᵥ e0) σ = a σ z0 := by
      intro σ; simp only [Matrix.mulVec, dotProduct, e0, Pi.single_apply]
      rw [Finset.sum_eq_single z0]
      · simp
      · intro τ _ hτ; simp [hτ]
      · intro h; exact absurd (Finset.mem_univ z0) h
    have ha_vec := norm_sq_mulVec_le_of_posSemidef_bound hMa ha_up ha_lo e0
    simp only [hmul_e0, he0_norm, mul_one] at ha_vec
    exact le_trans hle_sum ha_vec
  -- Step 2: `((M_a : ℂ) • 1 ± vacColOp hD u).PosSemidef` via Cauchy–Schwarz!
  have hDu_psd : ((M_a : ℂ) • (1 : LocalObs D 1) - vacColOp hD u).PosSemidef ∧
      ((M_a : ℂ) • (1 : LocalObs D 1) + vacColOp hD u).PosSemidef := by
    have hDuH := vacColOp_isHermitian hD u
    have h1H : ((M_a : ℂ) • (1 : LocalObs D 1)).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
        Complex.star_def, Complex.conj_ofReal]
    let z1 : Fin 1 → Fin D := fun _ => ⟨0, hD⟩
    have hquad : ∀ ψ : (Fin 1 → Fin D) → ℂ,
        |(star ψ ⬝ᵥ (vacColOp hD u *ᵥ ψ)).re| ≤ M_a * ∑ σ : Fin 1 → Fin D, ‖ψ σ‖ ^ 2 := by
      intro ψ
      let S : ℂ := ∑ α ∈ Finset.univ.erase ⟨0, hD⟩, star (ψ (fun _ => α)) * u α
      have hre : (star ψ ⬝ᵥ (vacColOp hD u *ᵥ ψ)).re = 2 * (S * ψ z1).re := by
        have hbij : ∀ f : (Fin 1 → Fin D) → ℂ,
            ∑ σ : Fin 1 → Fin D, f σ = ∑ α : Fin D, f (fun _ => α) := by
          intro f
          refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin D)) _ _ (fun σ => ?_)
          congr 1; funext i; fin_cases i; rfl
        have hexp : star ψ ⬝ᵥ (vacColOp hD u *ᵥ ψ) = S * ψ z1 + star (S * ψ z1) := by
          simp only [dotProduct, Matrix.mulVec, Pi.star_apply, vacColOp]
          rw [hbij]
          have hinner : ∀ α : Fin D,
              star (ψ (fun _ => α)) * ∑ τ : Fin 1 → Fin D,
                (u α * (if τ 0 = ⟨0, hD⟩ then 1 else 0) +
                  (if α = ⟨0, hD⟩ then 1 else 0) * star (u (τ 0))) * ψ τ =
              star (ψ (fun _ => α)) * u α * ψ z1 +
              (if α = ⟨0, hD⟩ then star (ψ z1) * ∑ β : Fin D, star (u β) * ψ (fun _ => β) else 0) := by
            intro α
            rw [hbij, Finset.mul_sum]
            have hsplit : ∑ β : Fin D, star (ψ (fun _ => α)) *
                ((u α * (if β = ⟨0, hD⟩ then (1 : ℂ) else 0) +
                  (if α = ⟨0, hD⟩ then 1 else 0) * star (u β)) * ψ (fun _ => β)) =
                (∑ β : Fin D, if β = ⟨0, hD⟩ then star (ψ (fun _ => α)) * u α * ψ (fun _ => β) else 0) +
                (∑ β : Fin D, if α = ⟨0, hD⟩ then star (ψ (fun _ => α)) * star (u β) * ψ (fun _ => β) else 0) := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl (fun β _ => by split_ifs <;> ring)
            rw [hsplit]
            have hs1 : ∑ β : Fin D, (if β = ⟨0, hD⟩ then star (ψ (fun _ => α)) * u α * ψ (fun _ => β) else 0) =
                star (ψ (fun _ => α)) * u α * ψ z1 := by
              rw [Finset.sum_eq_single ⟨0, hD⟩]
              · simp [z1]
              · intro β _ hβ; simp [hβ]
              · intro h; exact absurd (Finset.mem_univ _) h
            rw [hs1]; congr 1
            by_cases hα : α = ⟨0, hD⟩
            · subst hα; simp only [↓reduceIte, Finset.mul_sum]; refine Finset.sum_congr rfl (fun β _ => by dsimp only [z1]; ring)
            · simp [hα]
          simp_rw [hinner, Finset.sum_add_distrib, ← Finset.sum_mul]
          have hs2 : ∑ α : Fin D, (if α = ⟨0, hD⟩ then star (ψ z1) * ∑ β : Fin D, star (u β) * ψ (fun _ => β) else 0) =
              star (ψ z1) * ∑ β : Fin D, star (u β) * ψ (fun _ => β) := by
            rw [Finset.sum_eq_single ⟨0, hD⟩]
            · simp
            · intro α _ hα; simp [hα]
            · intro h; exact absurd (Finset.mem_univ _) h
          rw [hs2]
          have hd1 : ∑ α : Fin D, star (ψ (fun _ => α)) * u α = S := by
            dsimp only [S]
            rw [← Finset.add_sum_erase Finset.univ (fun α => star (ψ (fun _ => α)) * u α) (Finset.mem_univ ⟨0, hD⟩),
              hu0, mul_zero, zero_add]
          have hd2 : ∑ β : Fin D, star (u β) * ψ (fun _ => β) = star S := by
            dsimp only [S]
            rw [← Finset.add_sum_erase Finset.univ (fun β => star (u β) * ψ (fun _ => β)) (Finset.mem_univ ⟨0, hD⟩),
              hu0, star_zero, zero_mul, zero_add, star_sum]
            refine Finset.sum_congr rfl (fun β _ => by rw [star_mul, star_star])
          rw [hd1, hd2, star_mul, mul_comm (star (ψ z1))]
        rw [hexp, Complex.add_re, Complex.star_def, Complex.conj_re]; ring
      have habs : |(star ψ ⬝ᵥ (vacColOp hD u *ᵥ ψ)).re| ≤ 2 * ‖S‖ * ‖ψ z1‖ := by
        rw [hre, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        have h1 : |(S * ψ z1).re| ≤ ‖S‖ * ‖ψ z1‖ := by rw [← norm_mul]; exact Complex.abs_re_le_norm _
        linarith
      have hS_norm : ‖S‖ ≤ ∑ α ∈ Finset.univ.erase ⟨0, hD⟩, ‖ψ (fun _ => α)‖ * ‖u α‖ :=
        le_trans (norm_sum_le _ _) (Finset.sum_le_sum (fun α _ => by rw [norm_mul, norm_star]))
      have hCS := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ.erase ⟨0, hD⟩)
        (fun α => ‖ψ (fun _ => α)‖) (fun α => ‖u α‖)
      have hu_sub : ∑ α ∈ Finset.univ.erase ⟨0, hD⟩, ‖u α‖ ^ 2 ≤ M_a ^ 2 :=
        le_trans (Finset.sum_le_univ_sum_of_nonneg (fun _ => sq_nonneg _)) hu_norm_sq
      have hψ_nn : 0 ≤ ∑ α ∈ Finset.univ.erase ⟨0, hD⟩, ‖ψ (fun _ => α)‖ ^ 2 :=
        Finset.sum_nonneg (fun _ _ => sq_nonneg _)
      have hS_le : ‖S‖ ≤ M_a * Real.sqrt (∑ α ∈ Finset.univ.erase ⟨0, hD⟩, ‖ψ (fun _ => α)‖ ^ 2) := by
        have hsq : ‖S‖ ^ 2 ≤ (M_a * Real.sqrt (∑ α ∈ Finset.univ.erase ⟨0, hD⟩, ‖ψ (fun _ => α)‖ ^ 2)) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hψ_nn]
          have h1 : ‖S‖ ^ 2 ≤ (∑ α ∈ Finset.univ.erase ⟨0, hD⟩, ‖ψ (fun _ => α)‖ * ‖u α‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hS_norm 2
          nlinarith [mul_le_mul_of_nonneg_left hu_sub hψ_nn]
        exact le_of_sq_le_sq hsq (mul_nonneg hMa (Real.sqrt_nonneg _))
      have hamgm : 2 * Real.sqrt (∑ α ∈ Finset.univ.erase ⟨0, hD⟩, ‖ψ (fun _ => α)‖ ^ 2) * ‖ψ z1‖ ≤
          (∑ α ∈ Finset.univ.erase ⟨0, hD⟩, ‖ψ (fun _ => α)‖ ^ 2) + ‖ψ z1‖ ^ 2 := by
        have hsq := sq_nonneg (Real.sqrt (∑ α ∈ Finset.univ.erase ⟨0, hD⟩, ‖ψ (fun _ => α)‖ ^ 2) - ‖ψ z1‖)
        have hsr : Real.sqrt (∑ α ∈ Finset.univ.erase ⟨0, hD⟩, ‖ψ (fun _ => α)‖ ^ 2) ^ 2 =
            ∑ α ∈ Finset.univ.erase ⟨0, hD⟩, ‖ψ (fun _ => α)‖ ^ 2 := Real.sq_sqrt hψ_nn
        nlinarith
      have hsum_all : (∑ α ∈ Finset.univ.erase ⟨0, hD⟩, ‖ψ (fun _ => α)‖ ^ 2) + ‖ψ z1‖ ^ 2 =
          ∑ σ : Fin 1 → Fin D, ‖ψ σ‖ ^ 2 := by
        rw [add_comm]
        have h1 := Finset.add_sum_erase Finset.univ (fun α : Fin D => ‖ψ (fun _ => α)‖ ^ 2) (Finset.mem_univ ⟨0, hD⟩)
        rw [h1]
        symm
        refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin D)) _ _ (fun σ => ?_)
        congr 2; exact congrArg ψ (funext fun i => by fin_cases i; rfl)
      calc |(star ψ ⬝ᵥ (vacColOp hD u *ᵥ ψ)).re|
          ≤ 2 * ‖S‖ * ‖ψ z1‖ := habs
        _ ≤ 2 * (M_a * Real.sqrt (∑ α ∈ Finset.univ.erase ⟨0, hD⟩, ‖ψ (fun _ => α)‖ ^ 2)) * ‖ψ z1‖ := by gcongr
        _ = M_a * (2 * Real.sqrt (∑ α ∈ Finset.univ.erase ⟨0, hD⟩, ‖ψ (fun _ => α)‖ ^ 2) * ‖ψ z1‖) := by ring
        _ ≤ M_a * ((∑ α ∈ Finset.univ.erase ⟨0, hD⟩, ‖ψ (fun _ => α)‖ ^ 2) + ‖ψ z1‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hamgm hMa
        _ = M_a * ∑ σ : Fin 1 → Fin D, ‖ψ σ‖ ^ 2 := by rw [hsum_all]
    have hnorm_dot : ∀ ψ : (Fin 1 → Fin D) → ℂ,
        star ψ ⬝ᵥ (((M_a : ℂ) • (1 : LocalObs D 1)) *ᵥ ψ) =
          ((M_a * ∑ σ : Fin 1 → Fin D, ‖ψ σ‖ ^ 2 : ℝ) : ℂ) := by
      intro ψ
      rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
      conv_rhs => rw [Complex.ofReal_mul, Complex.ofReal_sum]
      congr 1; simp only [dotProduct, Pi.star_apply]
      refine Finset.sum_congr rfl (fun σ _ => by rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow])
    constructor
    · rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨h1H.sub hDuH, fun ψ => ?_⟩
      rw [Matrix.sub_mulVec, dotProduct_sub, hnorm_dot, Complex.le_def]
      simp only [Complex.zero_re, Complex.zero_im, Complex.sub_re, Complex.sub_im,
        Complex.ofReal_re, Complex.ofReal_im, hermitian_quadForm_im_zero' hDuH ψ, sub_self]
      exact ⟨by linarith [(abs_le.mp (hquad ψ)).2], trivial⟩
    · rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨h1H.add hDuH, fun ψ => ?_⟩
      rw [Matrix.add_mulVec, dotProduct_add, hnorm_dot, Complex.le_def]
      simp only [Complex.zero_re, Complex.zero_im, Complex.add_re, Complex.add_im,
        Complex.ofReal_re, Complex.ofReal_im, hermitian_quadForm_im_zero' hDuH ψ, add_zero]
      exact ⟨by linarith [(abs_le.mp (hquad ψ)).1], trivial⟩
  -- Step 3: Lift `leftBlockOp` and `rightBlockOp` (`embedSubinterval` at offsets `0` and `1`) to get `± a' ≤ 3 M_a`!
  have hleft_eq : ∀ A : LocalObs D 1, leftBlockOp A = embedSubinterval 0 (by decide : 0 + 1 ≤ 2) A := by
    intro A; ext σ τ; unfold leftBlockOp embedSubinterval
    have hiff : (σ 1 = τ 1) ↔ ∀ k : Fin 2, (k.val < 0 ∨ 0 + 1 ≤ k.val) → σ k = τ k := by
      constructor
      · intro h k hk; fin_cases k
        · simp at hk
        · exact h
      · intro h; exact h 1 (by decide)
    by_cases h : σ 1 = τ 1
    · rw [if_pos h, if_pos (hiff.mp h)]
      congr 1 <;> (funext j; fin_cases j; rfl)
    · rw [if_neg h, if_neg (fun h' => h (hiff.mpr h'))]
  have hright_eq : ∀ A : LocalObs D 1, rightBlockOp A = embedSubinterval 1 (by decide : 1 + 1 ≤ 2) A := by
    intro A; ext σ τ; unfold rightBlockOp embedSubinterval
    have hiff : (σ 0 = τ 0) ↔ ∀ k : Fin 2, (k.val < 1 ∨ 1 + 1 ≤ k.val) → σ k = τ k := by
      constructor
      · intro h k hk; fin_cases k
        · exact h
        · simp at hk
      · intro h; exact h 0 (by decide)
    by_cases h : σ 0 = τ 0
    · rw [if_pos h, if_pos (hiff.mp h)]
      congr 1 <;> (funext j; fin_cases j; rfl)
    · rw [if_neg h, if_neg (fun h' => h (hiff.mpr h'))]
  have hemb_sub2 : ∀ (off : ℕ) (hoff : off + 1 ≤ 2) (A B : LocalObs D 1),
      embedSubinterval off hoff (A - B) = embedSubinterval off hoff A - embedSubinterval off hoff B := by
    intro off hoff A B; ext σ τ; simp only [embedSubinterval, Matrix.sub_apply]; split_ifs <;> simp
  have hemb_add2 : ∀ (off : ℕ) (hoff : off + 1 ≤ 2) (A B : LocalObs D 1),
      embedSubinterval off hoff (A + B) = embedSubinterval off hoff A + embedSubinterval off hoff B := by
    intro off hoff A B; ext σ τ; simp only [embedSubinterval, Matrix.add_apply]; split_ifs <;> simp
  have hemb_smul2 : ∀ (off : ℕ) (hoff : off + 1 ≤ 2) (c : ℂ) (A : LocalObs D 1),
      embedSubinterval off hoff (c • A) = c • embedSubinterval off hoff A := by
    intro off hoff c A; ext σ τ; simp only [embedSubinterval, Matrix.smul_apply, smul_eq_mul]; split_ifs <;> simp
  have hL_up : ((M_a : ℂ) • (1 : LocalObs D 2) - leftBlockOp (vacColOp hD u)).PosSemidef := by
    rw [hleft_eq]; have h := embedSubinterval_posSemidef_sec5 0 (by decide : 0 + 1 ≤ 2) hDu_psd.1
    rwa [hemb_sub2, hemb_smul2, embedSubinterval_one_sec5] at h
  have hL_lo : ((M_a : ℂ) • (1 : LocalObs D 2) + leftBlockOp (vacColOp hD u)).PosSemidef := by
    rw [hleft_eq]; have h := embedSubinterval_posSemidef_sec5 0 (by decide : 0 + 1 ≤ 2) hDu_psd.2
    rwa [hemb_add2, hemb_smul2, embedSubinterval_one_sec5] at h
  have hR_up : ((M_a : ℂ) • (1 : LocalObs D 2) - rightBlockOp (vacColOp hD u)).PosSemidef := by
    rw [hright_eq]; have h := embedSubinterval_posSemidef_sec5 1 (by decide : 1 + 1 ≤ 2) hDu_psd.1
    rwa [hemb_sub2, hemb_smul2, embedSubinterval_one_sec5] at h
  have hR_lo : ((M_a : ℂ) • (1 : LocalObs D 2) + rightBlockOp (vacColOp hD u)).PosSemidef := by
    rw [hright_eq]; have h := embedSubinterval_posSemidef_sec5 1 (by decide : 1 + 1 ≤ 2) hDu_psd.2
    rwa [hemb_add2, hemb_smul2, embedSubinterval_one_sec5] at h
  have ha'_up : (((3 * M_a : ℝ) : ℂ) • (1 : LocalObs D 2) - shiftedEdge hD a).PosSemidef := by
    have heq : (((3 * M_a : ℝ) : ℂ) • (1 : LocalObs D 2) - shiftedEdge hD a) =
        ((M_a : ℂ) • 1 - a) + ((M_a : ℂ) • 1 + leftBlockOp (vacColOp hD u)) +
        ((M_a : ℂ) • 1 - rightBlockOp (vacColOp hD u)) := by
      unfold shiftedEdge; dsimp only [u]; ext σ τ
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
        Complex.ofReal_mul, Complex.ofReal_ofNat]; ring
    rw [heq]; exact (ha_up.add hL_lo).add hR_up
  have ha'_lo : (((3 * M_a : ℝ) : ℂ) • (1 : LocalObs D 2) + shiftedEdge hD a).PosSemidef := by
    have heq : (((3 * M_a : ℝ) : ℂ) • (1 : LocalObs D 2) + shiftedEdge hD a) =
        ((M_a : ℂ) • 1 + a) + ((M_a : ℂ) • 1 - leftBlockOp (vacColOp hD u)) +
        ((M_a : ℂ) • 1 + rightBlockOp (vacColOp hD u)) := by
      unfold shiftedEdge; dsimp only [u]; ext σ τ
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
        Complex.ofReal_mul, Complex.ofReal_ofNat]; ring
    rw [heq]; exact (ha_lo.add hL_up).add hR_lo
  -- Step 4: Exact projection identity `vacuumFreeEdge hD a = Q * shiftedEdge hD a * Q` (`Q = 1 - |00⟩⟨00|`)!
  let Q : LocalObs D 2 := fun σ τ => if σ = τ ∧ σ ≠ z0 then 1 else 0
  have hQ_herm : Qᴴ = Q := by
    ext σ τ; rw [Matrix.conjTranspose_apply]; dsimp only [Q]
    by_cases h1 : τ = σ ∧ τ ≠ z0
    · have h2 : σ = τ ∧ σ ≠ z0 := ⟨h1.1.symm, h1.1 ▸ h1.2⟩
      rw [if_pos h1, if_pos h2, star_one]
    · have h2 : ¬ (σ = τ ∧ σ ≠ z0) := fun h => h1 ⟨h.1.symm, h.1 ▸ h.2⟩
      rw [if_neg h1, if_neg h2, star_zero]
  have hj_eq_Q : vacuumFreeEdge hD a = Qᴴ * shiftedEdge hD a * Q := by
    rw [hQ_herm]; ext σ τ
    rw [Matrix.mul_apply]
    by_cases hσ : σ = z0
    · subst hσ
      rw [vacuumFreeEdge_row_zero hD ha_herm h00 τ]
      symm
      refine Finset.sum_eq_zero (fun ρ₂ _ => ?_)
      have h0 : (Q * shiftedEdge hD a) z0 ρ₂ = 0 := by
        rw [Matrix.mul_apply]
        exact Finset.sum_eq_zero (fun ρ₁ _ => by simp [Q])
      rw [h0, zero_mul]
    · by_cases hτ : τ = z0
      · subst hτ
        rw [vacuumFreeEdge_col_zero hD h00 σ]
        symm
        exact Finset.sum_eq_zero (fun ρ₂ _ => by simp [Q])
      · rw [Finset.sum_eq_single τ]
        · have hQτ : Q τ τ = 1 := by simp [Q, hτ]
          rw [hQτ, mul_one, Matrix.mul_apply, Finset.sum_eq_single σ]
          · have hQσ : Q σ σ = 1 := by simp [Q, hσ]
            rw [hQσ, one_mul, vacuumFreeEdge, Matrix.sub_apply]
            unfold vacPerturb
            rw [if_neg hσ, if_neg hτ]
            simp
          · intro ρ₁ _ hρ₁; simp [Q, Ne.symm hρ₁]
          · intro h; exact absurd (Finset.mem_univ σ) h
        · intro ρ₂ _ hρ₂; simp [Q, hρ₂]
        · intro h; exact absurd (Finset.mem_univ τ) h
  let P0 : LocalObs D 2 := fun σ τ => if σ = z0 ∧ τ = z0 then 1 else 0
  have h1Q_psd : (((3 * M_a : ℝ) : ℂ) • ((1 : LocalObs D 2) - Qᴴ * Q)).PosSemidef := by
    have hsub : (1 : LocalObs D 2) - Qᴴ * Q = P0 := by
      rw [hQ_herm]; ext σ τ
      rw [Matrix.sub_apply, Matrix.mul_apply]
      by_cases hστ : σ = τ
      · subst hστ
        rw [Matrix.one_apply_eq, Finset.sum_eq_single σ]
        · by_cases hσ : σ = z0 <;> simp [Q, P0, hσ]
        · intro ρ _ hρ; simp [Q, Ne.symm hρ]
        · intro h; exact absurd (Finset.mem_univ σ) h
      · rw [Matrix.one_apply_ne hστ]
        have h0 : ∑ ρ : Fin 2 → Fin D, Q σ ρ * Q ρ τ = 0 := by
          refine Finset.sum_eq_zero (fun ρ _ => ?_)
          by_cases h1 : σ = ρ
          · subst h1; simp [Q, hστ]
          · simp [Q, h1]
        have hnot : ¬ (σ = z0 ∧ τ = z0) := fun ⟨h1, h2⟩ => hστ (h1.trans h2.symm)
        rw [h0]; simp [P0, hnot]
    rw [hsub, Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun v => ?_⟩
    · ext σ τ; rw [Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul,
        smul_eq_mul, star_mul, Complex.star_def, Complex.conj_ofReal]
      dsimp only [P0]
      by_cases h : σ = z0 ∧ τ = z0
      · simp [h.1, h.2]
      · have h' : ¬ (τ = z0 ∧ σ = z0) := fun ⟨h1, h2⟩ => h ⟨h2, h1⟩
        simp [h, h']
    · have hdot : star v ⬝ᵥ ((((3 * M_a : ℝ) : ℂ) • P0) *ᵥ v) =
          ((3 * M_a * ‖v z0‖ ^ 2 : ℝ) : ℂ) := by
        rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
        have hP0v : star v ⬝ᵥ (P0 *ᵥ v) = ((‖v z0‖ ^ 2 : ℝ) : ℂ) := by
          simp only [dotProduct, Matrix.mulVec, Pi.star_apply, P0]
          rw [Finset.sum_eq_single z0]
          · rw [Finset.sum_eq_single z0]
            · rw [if_pos ⟨rfl, rfl⟩, one_mul, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow]
            · intro τ _ hτ; simp [hτ]
            · intro h; exact absurd (Finset.mem_univ z0) h
          · intro σ _ hσ
            have : ∑ τ : Fin 2 → Fin D, (if σ = z0 ∧ τ = z0 then (1 : ℂ) else 0) * v τ = 0 :=
              Finset.sum_eq_zero (fun τ _ => by simp [hσ])
            rw [this, mul_zero]
          · intro h; exact absurd (Finset.mem_univ z0) h
        rw [hP0v]; push_cast; rfl
      rw [hdot, Complex.le_def]
      simp only [Complex.zero_re, Complex.ofReal_re, Complex.zero_im, Complex.ofReal_im]
      exact ⟨by positivity, trivial⟩
  constructor
  · have hQ := ha'_up.conjTranspose_mul_mul_same Q
    have heq : (((3 * M_a : ℝ) : ℂ) • (1 : LocalObs D 2) - vacuumFreeEdge hD a) =
        Qᴴ * (((3 * M_a : ℝ) : ℂ) • 1 - shiftedEdge hD a) * Q +
        (((3 * M_a : ℝ) : ℂ) • (1 - Qᴴ * Q)) := by
      rw [hj_eq_Q, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, smul_sub]
      abel
    rw [heq]; exact hQ.add h1Q_psd
  · have hQ := ha'_lo.conjTranspose_mul_mul_same Q
    have heq : (((3 * M_a : ℝ) : ℂ) • (1 : LocalObs D 2) + vacuumFreeEdge hD a) =
        Qᴴ * (((3 * M_a : ℝ) : ℂ) • 1 + shiftedEdge hD a) * Q +
        (((3 * M_a : ℝ) : ℂ) • (1 - Qᴴ * Q)) := by
      rw [hj_eq_Q, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, smul_sub]
      abel
    rw [heq]; exact hQ.add h1Q_psd

end UniqueGroundState1DSpectralGap
