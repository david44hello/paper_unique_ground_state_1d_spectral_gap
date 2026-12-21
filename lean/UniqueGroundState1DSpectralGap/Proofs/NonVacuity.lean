-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import UniqueGroundState1DSpectralGap.Defs.CitedInputs
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Matrix.PosDef

@[expose] public section

namespace UniqueGroundState1DSpectralGap

open scoped BigOperators Matrix ComplexOrder

/-! ## Section 1: Uniqueness contrast (Xu et al. & classical Ising) and concrete non-vacuity

Unconditional pure-Mathlib proofs (zero external inputs):
1. Under uniqueness, `xuSupGap spec = bulkGap spec ω`.
2. Concrete classical ferromagnetic Ising chain (`d = 2`, `r = 2`, `p = diag(0, 1, 1, 0)`):
   - Every untwisted ring of length `n ≥ 2` has `ringUntwistedGap = 0`.
   - Two distinct infinite-line ground states `constProductState 0 ≠ constProductState 1`,
     EACH with `2 ≤ bulkGap classicalIsingFerromagnet`, proving `¬ HasUniqueGroundState`.
3. Concrete non-interacting gapped chain (`trivialGappedChain`, `d = 2`, `r = 1`, `p = diag(0, 1)`):
   - `ringGap trivialGappedChain n hn g = 1` for every `n ≥ 1` and every on-site symmetry `g`.
   - Concrete `ProductFrameRing` with `L = 3`, `D = fun _ => 2`, `SatisfiesBounds`, `k = 1`, `g = 1`,
     and `P.gap 0 = ringUntwistedGap trivialGappedChain 3 _`. -/

/-! ### Part 1: Coincidence with Xu et al. supremum gap under uniqueness -/

theorem xuSupGap_eq_bulkGap_of_unique (spec : SpinChainSpec) (ω : InfiniteLineState spec.d)
    (hω : IsGroundState spec ω) (huniq : HasUniqueGroundState spec) :
    xuSupGap spec = bulkGap spec ω := by
  unfold xuSupGap
  have hset :
      { v : ℝ | ∃ σ : InfiniteLineState spec.d, IsGroundState spec σ ∧ v = bulkGap spec σ } =
        {bulkGap spec ω} := by
    ext v
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨σ, hσ, rfl⟩
      obtain ⟨ω₀, _, hunique⟩ := huniq
      rw [hunique σ hσ, hunique ω hω]
    · intro hv
      exact ⟨ω, hω, hv⟩
  rw [hset, csSup_singleton]

/-! ### Part 2: General eigenvalue gap helpers for real diagonal Hermitian matrices -/

private theorem diagonal_quadForm_re {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : ι → ℝ) (v : ι → ℂ) :
    (star v ⬝ᵥ (Matrix.diagonal (fun σ => (f σ : ℂ)) *ᵥ v)).re =
      ∑ σ : ι, f σ * ‖v σ‖ ^ 2 := by
  simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply, Complex.re_sum]
  refine Finset.sum_congr rfl (fun σ _ => ?_)
  have hmul : star (v σ) * ((f σ : ℂ) * v σ) = (f σ : ℂ) * (star (v σ) * v σ) := by ring
  rw [hmul, Complex.star_def, Complex.conj_mul']
  norm_cast

private theorem diagonal_posSemidef_of_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : ι → ℝ) (hf : ∀ σ, 0 ≤ f σ) :
    (Matrix.diagonal (fun σ => (f σ : ℂ))).PosSemidef := by
  rw [Matrix.posSemidef_diagonal_iff]
  intro σ
  rw [Complex.le_def]
  exact ⟨by simpa using hf σ, by simp⟩

private theorem hermitian_dotProduct_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (x y : ι → ℂ) :
    star (H *ᵥ x) ⬝ᵥ y = star x ⬝ᵥ (H *ᵥ y) := by
  calc
    star (H *ᵥ x) ⬝ᵥ y = (star x ᵥ* Hᴴ) ⬝ᵥ y := by rw [Matrix.star_mulVec]
    _ = (star x ᵥ* H) ⬝ᵥ y := by rw [hH.eq]
    _ = star x ⬝ᵥ (H *ᵥ y) := (Matrix.dotProduct_mulVec (star x) H y).symm

private theorem ker_inner_eigenvector_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) {v : ι → ℂ} (hv : H *ᵥ v = 0)
    (j : ι) (hlam : hH.eigenvalues j ≠ 0) :
    inner ℂ (hH.eigenvectorBasis j) (WithLp.toLp 2 v) = 0 := by
  have h1 : star (⇑(hH.eigenvectorBasis j)) ⬝ᵥ (H *ᵥ v) = 0 := by rw [hv, dotProduct_zero]
  rw [← hermitian_dotProduct_mulVec hH, hH.mulVec_eigenvectorBasis j] at h1
  have h2 : star ((hH.eigenvalues j) • ⇑(hH.eigenvectorBasis j)) ⬝ᵥ v =
      (hH.eigenvalues j : ℂ) * (star (⇑(hH.eigenvectorBasis j)) ⬝ᵥ v) := by
    simp only [dotProduct, Pi.star_apply, Pi.smul_apply, RCLike.real_smul_eq_coe_smul (K := ℂ),
      smul_eq_mul, star_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun σ _ => ?_)
    rw [RCLike.star_def, RCLike.conj_ofReal,
      mul_comm ((starRingEnd ℂ) ((hH.eigenvectorBasis j).ofLp σ)), mul_assoc]
    rfl
  rw [h2] at h1
  have hdot0 : star (⇑(hH.eigenvectorBasis j)) ⬝ᵥ v = 0 :=
    (mul_eq_zero.mp h1).resolve_left (Complex.ofReal_ne_zero.mpr hlam)
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  exact hdot0

private theorem quadForm_re_spectral {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (u : ι → ℂ) :
    (star u ⬝ᵥ (H *ᵥ u)).re =
      ∑ j : ι, hH.eigenvalues j * ‖inner ℂ (hH.eigenvectorBasis j) (WithLp.toLp 2 u)‖ ^ 2 := by
  let uE : EuclideanSpace ℂ ι := WithLp.toLp 2 u
  have hrepr : u = ∑ j : ι, inner ℂ (hH.eigenvectorBasis j) uE • ⇑(hH.eigenvectorBasis j) := by
    ext σ
    have h := congrArg (fun x : EuclideanSpace ℂ ι => x σ) (hH.eigenvectorBasis.sum_repr' uE).symm
    simpa [uE, Finset.sum_apply] using h
  have hHu : H *ᵥ u = ∑ j : ι, (hH.eigenvalues j : ℂ) •
      (inner ℂ (hH.eigenvectorBasis j) uE • ⇑(hH.eigenvectorBasis j)) := by
    conv_lhs => rw [hrepr]
    rw [Matrix.mulVec_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Matrix.mulVec_smul, hH.mulVec_eigenvectorBasis j,
      RCLike.real_smul_eq_coe_smul (K := ℂ), smul_comm]
    rfl
  rw [hHu, dotProduct_sum, Complex.re_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  have hdot : star u ⬝ᵥ ⇑(hH.eigenvectorBasis j) =
      star (inner ℂ (hH.eigenvectorBasis j) uE) := by
    have h := inner_conj_symm (𝕜 := ℂ) (hH.eigenvectorBasis j) uE
    rw [← h, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    exact (star_star (⇑(hH.eigenvectorBasis j) ⬝ᵥ star u)).symm
  rw [hdot]
  have hmul :
      (hH.eigenvalues j : ℂ) * (inner ℂ (hH.eigenvectorBasis j) uE *
        star (inner ℂ (hH.eigenvectorBasis j) uE)) =
      (hH.eigenvalues j : ℂ) *
        (starRingEnd ℂ (inner ℂ (hH.eigenvectorBasis j) uE) *
          inner ℂ (hH.eigenvectorBasis j) uE) := by
    rw [Complex.star_def]; ring
  rw [hmul, Complex.conj_mul']
  norm_cast

/-- General lemma 1: if `H = diagonal f` with `f ≥ 0` vanishes at two distinct indices `s0 ≠ s1`,
then the first spectral spacing of `H` is `0`. -/
private theorem diagonal_gap_zero_of_two_zeros {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) {f : ι → ℝ}
    (hdiag : H = Matrix.diagonal (fun σ => (f σ : ℂ)))
    (hf : ∀ σ, 0 ≤ f σ) (hcard : 2 ≤ Fintype.card ι)
    {s0 s1 : ι} (hs01 : s0 ≠ s1) (hf0 : f s0 = 0) (hf1 : f s1 = 0)
    (h2lt : Fintype.card ι - 2 < Fintype.card ι)
    (h1lt : Fintype.card ι - 1 < Fintype.card ι) :
    hH.eigenvalues₀ ⟨Fintype.card ι - 2, h2lt⟩ -
      hH.eigenvalues₀ ⟨Fintype.card ι - 1, h1lt⟩ = 0 := by
  have hpsd : H.PosSemidef := by rw [hdiag]; exact diagonal_posSemidef_of_nonneg f hf
  have hnn : ∀ i, 0 ≤ hH.eigenvalues₀ i := fun i => by
    have h := hpsd.eigenvalues_nonneg ((Fintype.equivOfCardEq (Fintype.card_fin _)) i)
    simpa [Matrix.IsHermitian.eigenvalues] using h
  have hle : hH.eigenvalues₀ ⟨Fintype.card ι - 1, h1lt⟩ ≤
      hH.eigenvalues₀ ⟨Fintype.card ι - 2, h2lt⟩ :=
    hH.eigenvalues₀_antitone (Nat.sub_le_sub_left (Nat.le_succ 1) _)
  let v₁ : ι → ℂ := Pi.single s0 1
  let v₂ : ι → ℂ := Pi.single s1 1
  have hH₁ : H *ᵥ v₁ = 0 := by
    rw [hdiag]; ext σ
    simp only [Matrix.mulVec_diagonal, Pi.zero_apply, v₁, Pi.single_apply]
    split_ifs with h
    · subst h; simp [hf0]
    · simp
  have hH₂ : H *ᵥ v₂ = 0 := by
    rw [hdiag]; ext σ
    simp only [Matrix.mulVec_diagonal, Pi.zero_apply, v₂, Pi.single_apply]
    split_ifs with h
    · subst h; simp [hf1]
    · simp
  have htop_le : hH.eigenvalues₀ ⟨Fintype.card ι - 2, h2lt⟩ ≤ 0 := by
    by_contra hgt; push Not at hgt
    let e : ι ≃ Fin (Fintype.card ι) := (Fintype.equivOfCardEq (Fintype.card_fin _)).symm
    let i₀ : ι := e.symm ⟨Fintype.card ι - 1, h1lt⟩
    let w₀ : ι → ℂ := ⇑(hH.eigenvectorBasis i₀)
    let a₁ : ℂ := star w₀ ⬝ᵥ v₁
    let a₂ : ℂ := star w₀ ⬝ᵥ v₂
    let u : ι → ℂ := if a₁ = 0 then v₁ else a₂ • v₁ - a₁ • v₂
    have hu_ne : u ≠ 0 := by
      dsimp only [u]; split_ifs with ha₁
      · intro hz; have := congrFun hz s0; simp [v₁] at this
      · intro hz
        have hs1 := congrFun hz s1
        simp [v₁, v₂, hs01.symm] at hs1
        exact ha₁ hs1
    have hu_ker : H *ᵥ u = 0 := by
      dsimp only [u]; split_ifs with ha₁
      · exact hH₁
      · rw [Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul, hH₁, hH₂,
          smul_zero, smul_zero, sub_self]
    have hu_orth : star w₀ ⬝ᵥ u = 0 := by
      dsimp only [u]; split_ifs with ha₁
      · exact ha₁
      · simp only [dotProduct_sub, dotProduct_smul, smul_eq_mul]; dsimp only [a₁, a₂]; ring
    let uE : EuclideanSpace ℂ ι := WithLp.toLp 2 u
    have huE_ne : uE ≠ 0 := fun hz => hu_ne (by
      ext σ; exact congrArg (fun x : EuclideanSpace ℂ ι => x σ) hz)
    have hcomp_zero : ∀ j : ι, inner ℂ (hH.eigenvectorBasis j) uE = 0 := by
      intro j
      by_cases hj : j = i₀
      · subst hj
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
        exact hu_orth
      · have hj_idx : e j ≠ ⟨Fintype.card ι - 1, h1lt⟩ := fun heq =>
          hj (e.injective (by simp [i₀, heq]))
        have hj_le : e j ≤ ⟨Fintype.card ι - 2, h2lt⟩ := by
          have hlt' : (e j).val < Fintype.card ι := (e j).isLt
          have hne' : (e j).val ≠ Fintype.card ι - 1 := fun h => hj_idx (Fin.ext h)
          change (e j).val ≤ Fintype.card ι - 2; omega
        have hlam_pos : 0 < hH.eigenvalues j := by
          have hge := hH.eigenvalues₀_antitone hj_le
          change hH.eigenvalues₀ ⟨Fintype.card ι - 2, h2lt⟩ ≤ hH.eigenvalues j at hge
          linarith
        exact ker_inner_eigenvector_zero hH hu_ker j (ne_of_gt hlam_pos)
    have huE_eq := (hH.eigenvectorBasis.sum_repr' uE).symm
    have hsum0 : ∑ j : ι, inner ℂ (hH.eigenvectorBasis j) uE • hH.eigenvectorBasis j = 0 :=
      Finset.sum_eq_zero (fun j _ => by rw [hcomp_zero j, zero_smul])
    exact huE_ne (by rw [huE_eq, hsum0])
  have h0_eq : hH.eigenvalues₀ ⟨Fintype.card ι - 1, h1lt⟩ = 0 :=
    le_antisymm (le_trans hle htop_le) (hnn _)
  have h1_eq : hH.eigenvalues₀ ⟨Fintype.card ι - 2, h2lt⟩ = 0 :=
    le_antisymm htop_le (hnn _)
  linarith

/-- General lemma 2: if `H = diagonal f` with `f s0 = 0`, `f s1 = 1` (`s0 ≠ s1`), and
`1 ≤ f σ` for all `σ ≠ s0`, then the first spectral spacing of `H` equals `1`. -/
private theorem diagonal_gap_eq_one_of_zero_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) {f : ι → ℝ}
    (hdiag : H = Matrix.diagonal (fun σ => (f σ : ℂ)))
    (hcard : 2 ≤ Fintype.card ι)
    {s0 s1 : ι} (hs01 : s0 ≠ s1)
    (hf0 : f s0 = 0) (hf1 : f s1 = 1) (hf_ge : ∀ σ, σ ≠ s0 → 1 ≤ f σ)
    (h2lt : Fintype.card ι - 2 < Fintype.card ι)
    (h1lt : Fintype.card ι - 1 < Fintype.card ι) :
    hH.eigenvalues₀ ⟨Fintype.card ι - 2, h2lt⟩ -
      hH.eigenvalues₀ ⟨Fintype.card ι - 1, h1lt⟩ = 1 := by
  have hf_nn : ∀ σ, 0 ≤ f σ := fun σ => by
    by_cases h : σ = s0
    · subst h; rw [hf0]
    · linarith [hf_ge σ h]
  have hpsd : H.PosSemidef := by rw [hdiag]; exact diagonal_posSemidef_of_nonneg f hf_nn
  let e : ι ≃ Fin (Fintype.card ι) := (Fintype.equivOfCardEq (Fintype.card_fin _)).symm
  let v0 : ι → ℂ := Pi.single s0 1
  have hv0_ne : v0 ≠ 0 := fun hz => by have := congrFun hz s0; simp [v0] at this
  have hHv0 : H *ᵥ v0 = 0 := by
    rw [hdiag]; ext σ
    simp only [Matrix.mulVec_diagonal, Pi.zero_apply, v0, Pi.single_apply]
    split_ifs with h
    · subst h; simp [hf0]
    · simp
  have he0_nn : 0 ≤ hH.eigenvalues₀ ⟨Fintype.card ι - 1, h1lt⟩ := by
    have h := hpsd.eigenvalues_nonneg (e.symm ⟨Fintype.card ι - 1, h1lt⟩)
    simpa [Matrix.IsHermitian.eigenvalues, e] using h
  have he0_le : hH.eigenvalues₀ ⟨Fintype.card ι - 1, h1lt⟩ ≤ 0 := by
    by_contra hpos; push Not at hpos
    have hall : ∀ j : ι, 0 < hH.eigenvalues j := fun j =>
      lt_of_lt_of_le hpos (hH.eigenvalues₀_antitone
        (Fin.mk_le_mk.mpr (Nat.le_sub_one_of_lt (e j).isLt)))
    let v0E : EuclideanSpace ℂ ι := WithLp.toLp 2 v0
    have hcomp0 : ∀ j, inner ℂ (hH.eigenvectorBasis j) v0E = 0 := fun j =>
      ker_inner_eigenvector_zero hH hHv0 j (ne_of_gt (hall j))
    have hv0E_eq := (hH.eigenvectorBasis.sum_repr' v0E).symm
    have hsum0 : ∑ j, inner ℂ (hH.eigenvectorBasis j) v0E • hH.eigenvectorBasis j = 0 :=
      Finset.sum_eq_zero (fun j _ => by rw [hcomp0 j, zero_smul])
    exact hv0_ne (by ext σ; exact congrArg (fun x : EuclideanSpace ℂ ι => x σ) (hv0E_eq.trans hsum0))
  have he0 : hH.eigenvalues₀ ⟨Fintype.card ι - 1, h1lt⟩ = 0 := le_antisymm he0_le he0_nn
  -- `e₁ ≥ 1`:
  have he1_ge : 1 ≤ hH.eigenvalues₀ ⟨Fintype.card ι - 2, h2lt⟩ := by
    by_contra hlt; push Not at hlt
    let i₀ : ι := e.symm ⟨Fintype.card ι - 1, h1lt⟩
    let i₁ : ι := e.symm ⟨Fintype.card ι - 2, h2lt⟩
    have hi01 : i₀ ≠ i₁ := fun heq => by
      have := congrArg e heq
      simp only [Equiv.apply_symm_apply, i₀, i₁, Fin.mk.injEq] at this; omega
    let w₀ : ι → ℂ := ⇑(hH.eigenvectorBasis i₀)
    let w₁ : ι → ℂ := ⇑(hH.eigenvectorBasis i₁)
    let u : ι → ℂ := if w₀ s0 = 0 then w₀ else (w₁ s0) • w₀ - (w₀ s0) • w₁
    have hu_s0 : u s0 = 0 := by
      dsimp only [u]; split_ifs with h
      · exact h
      · simp; ring
    have hu_quad_ge : ∑ σ, ‖u σ‖ ^ 2 ≤ (star u ⬝ᵥ (H *ᵥ u)).re := by
      rw [hdiag, diagonal_quadForm_re]
      refine Finset.sum_le_sum (fun σ _ => ?_)
      by_cases hσ : σ = s0
      · subst hσ; simp [hu_s0]
      · nlinarith [hf_ge σ hσ, sq_nonneg ‖u σ‖]
    have hw0_norm : ∑ σ, ‖w₀ σ‖ ^ 2 = 1 := by
      have h : ‖hH.eigenvectorBasis i₀‖ ^ 2 = 1 := by
        rw [hH.eigenvectorBasis.orthonormal.1 i₀]; norm_num
      rw [← EuclideanSpace.norm_sq_eq]; exact h
    have hw01_orth : star w₀ ⬝ᵥ w₁ = 0 := by
      have h : inner ℂ (hH.eigenvectorBasis i₀) (hH.eigenvectorBasis i₁) = 0 :=
        hH.eigenvectorBasis.orthonormal.2 hi01
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at h; exact h
    have hw10_orth : star w₁ ⬝ᵥ w₀ = 0 := by
      have h : inner ℂ (hH.eigenvectorBasis i₁) (hH.eigenvectorBasis i₀) = 0 :=
        hH.eigenvectorBasis.orthonormal.2 hi01.symm
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at h; exact h
    have hw0_dot : star w₀ ⬝ᵥ w₀ = 1 := by
      have h : inner ℂ (hH.eigenvectorBasis i₀) (hH.eigenvectorBasis i₀) = 1 := by
        rw [inner_self_eq_norm_sq_to_K, hH.eigenvectorBasis.orthonormal.1 i₀]; simp
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at h; exact h
    have hw1_dot : star w₁ ⬝ᵥ w₁ = 1 := by
      have h : inner ℂ (hH.eigenvectorBasis i₁) (hH.eigenvectorBasis i₁) = 1 := by
        rw [inner_self_eq_norm_sq_to_K, hH.eigenvectorBasis.orthonormal.1 i₁]; simp
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at h; exact h
    have hlam0_eq : hH.eigenvalues i₀ = 0 := by
      change hH.eigenvalues₀ (e i₀) = 0; rw [Equiv.apply_symm_apply]; exact he0
    have hlam1_lt : hH.eigenvalues i₁ < 1 := by
      change hH.eigenvalues₀ (e i₁) < 1; rw [Equiv.apply_symm_apply]; exact hlt
    have hHw0 : H *ᵥ w₀ = 0 := by rw [hH.mulVec_eigenvectorBasis i₀, hlam0_eq, zero_smul]
    have hHw1 : H *ᵥ w₁ = (hH.eigenvalues i₁ : ℂ) • w₁ := by
      rw [hH.mulVec_eigenvectorBasis i₁, RCLike.real_smul_eq_coe_smul (K := ℂ)]
      rfl
    dsimp only [u] at hu_quad_ge
    split_ifs at hu_quad_ge with hws0
    · rw [hHw0, dotProduct_zero, Complex.zero_re, hw0_norm] at hu_quad_ge; linarith
    · have hnorm_u : ∑ σ, ‖(w₁ s0 • w₀ - w₀ s0 • w₁) σ‖ ^ 2 = ‖w₁ s0‖ ^ 2 + ‖w₀ s0‖ ^ 2 := by
        have hdot : (star (w₁ s0 • w₀ - w₀ s0 • w₁) ⬝ᵥ (w₁ s0 • w₀ - w₀ s0 • w₁)).re =
            ∑ σ, ‖(w₁ s0 • w₀ - w₀ s0 • w₁) σ‖ ^ 2 := by
          simp only [dotProduct, Pi.star_apply, Complex.re_sum]
          refine Finset.sum_congr rfl (fun σ _ => by rw [Complex.star_def, Complex.conj_mul']; norm_cast)
        rw [← hdot]
        simp only [star_sub, star_smul, sub_dotProduct, dotProduct_sub, smul_dotProduct,
          dotProduct_smul, smul_eq_mul, hw0_dot, hw1_dot, hw01_orth, hw10_orth]
        have h1 :
            w₁ s0 * (star (w₁ s0) * 1 - star (w₀ s0) * 0) -
              w₀ s0 * (star (w₁ s0) * 0 - star (w₀ s0) * 1) =
            star (w₁ s0) * w₁ s0 + star (w₀ s0) * w₀ s0 := by ring
        rw [h1, Complex.add_re, Complex.star_def, Complex.conj_mul', Complex.conj_mul']
        norm_cast
      have hquad_u : (star (w₁ s0 • w₀ - w₀ s0 • w₁) ⬝ᵥ (H *ᵥ (w₁ s0 • w₀ - w₀ s0 • w₁))).re =
          hH.eigenvalues i₁ * ‖w₀ s0‖ ^ 2 := by
        have hHu : H *ᵥ (w₁ s0 • w₀ - w₀ s0 • w₁) =
            (-(w₀ s0 * (hH.eigenvalues i₁ : ℂ))) • w₁ := by
          rw [Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul, hHw0, hHw1,
            smul_zero, zero_sub, smul_smul, neg_smul]
        rw [hHu, star_sub, star_smul, star_smul, sub_dotProduct, smul_dotProduct, smul_dotProduct,
          dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
          hw01_orth, hw1_dot]
        have h2 :
            -(w₀ s0 * (hH.eigenvalues i₁ : ℂ)) * (star (w₁ s0) * 0) -
              -(w₀ s0 * (hH.eigenvalues i₁ : ℂ)) * (star (w₀ s0) * 1) =
            (hH.eigenvalues i₁ : ℂ) * (star (w₀ s0) * w₀ s0) := by ring
        have h3 : (star (w₁ s0) * (-(w₀ s0 * (hH.eigenvalues i₁ : ℂ)) * 0) -
              star (w₀ s0) * (-(w₀ s0 * (hH.eigenvalues i₁ : ℂ)) * 1)) =
            (hH.eigenvalues i₁ : ℂ) * (star (w₀ s0) * w₀ s0) := by ring
        rw [h3, Complex.star_def, Complex.conj_mul']; norm_cast
      rw [hnorm_u, hquad_u] at hu_quad_ge
      have hw0s_pos : 0 < ‖w₀ s0‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hws0)
      nlinarith [sq_nonneg ‖w₁ s0‖]
  -- `e₁ ≤ 1`:
  have he1_le : hH.eigenvalues₀ ⟨Fintype.card ι - 2, h2lt⟩ ≤ 1 := by
    by_contra hgt; push Not at hgt
    let v1 : ι → ℂ := Pi.single s1 1
    let i₀ : ι := e.symm ⟨Fintype.card ι - 1, h1lt⟩
    let w₀ : ι → ℂ := ⇑(hH.eigenvectorBasis i₀)
    let a₀ : ℂ := star w₀ ⬝ᵥ v0
    let a₁ : ℂ := star w₀ ⬝ᵥ v1
    let u : ι → ℂ := if a₀ = 0 then v0 else a₁ • v0 - a₀ • v1
    have hu_orth : star w₀ ⬝ᵥ u = 0 := by
      dsimp only [u]; split_ifs with h
      · exact h
      · simp only [dotProduct_sub, dotProduct_smul, smul_eq_mul]; dsimp only [a₀, a₁]; ring
    have hu_norm_pos : 0 < ∑ σ, ‖u σ‖ ^ 2 := by
      dsimp only [u]; split_ifs with ha₀
      · rw [Finset.sum_eq_single s0]
        · simp [v0]
        · intro σ _ hσ; simp [v0, hσ]
        · intro h; exact absurd (Finset.mem_univ _) h
      · have hpos1 : 0 < ‖(a₁ • v0 - a₀ • v1) s1‖ ^ 2 := by
          have : (a₁ • v0 - a₀ • v1) s1 = -a₀ := by simp [v0, v1, hs01.symm]
          rw [this, norm_neg]; exact sq_pos_of_pos (norm_pos_iff.mpr ha₀)
        exact lt_of_lt_of_le hpos1
          (Finset.single_le_sum (f := fun σ => ‖(a₁ • v0 - a₀ • v1) σ‖ ^ 2)
            (fun _ _ => sq_nonneg _) (Finset.mem_univ s1))
    have hu_quad_le : (star u ⬝ᵥ (H *ᵥ u)).re ≤ ∑ σ, ‖u σ‖ ^ 2 := by
      rw [hdiag, diagonal_quadForm_re]
      refine Finset.sum_le_sum (fun σ _ => ?_)
      by_cases hσ0 : σ = s0
      · subst hσ0; simp [hf0]
      · by_cases hσ1 : σ = s1
        · subst hσ1; rw [hf1, one_mul]
        · have hu0 : u σ = 0 := by dsimp only [u]; split_ifs <;> simp [v0, v1, hσ0, hσ1]
          simp [hu0]
    let uE : EuclideanSpace ℂ ι := WithLp.toLp 2 u
    have hparseval : ∑ j, ‖inner ℂ (hH.eigenvectorBasis j) uE‖ ^ 2 = ∑ σ, ‖u σ‖ ^ 2 := by
      have h1 := hH.eigenvectorBasis.sum_sq_norm_inner_right uE
      rw [EuclideanSpace.norm_sq_eq] at h1
      exact h1
    have hcomp0 : inner ℂ (hH.eigenvectorBasis i₀) uE = 0 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]; exact hu_orth
    have hquad_ge : hH.eigenvalues₀ ⟨Fintype.card ι - 2, h2lt⟩ * ∑ σ, ‖u σ‖ ^ 2 ≤
        (star u ⬝ᵥ (H *ᵥ u)).re := by
      rw [quadForm_re_spectral hH u, ← hparseval, Finset.mul_sum]
      refine Finset.sum_le_sum (fun j _ => ?_)
      by_cases hj : j = i₀
      · subst hj
        change hH.eigenvalues₀ ⟨Fintype.card ι - 2, h2lt⟩ * ‖inner ℂ (hH.eigenvectorBasis i₀) uE‖ ^ 2 ≤
          hH.eigenvalues i₀ * ‖inner ℂ (hH.eigenvectorBasis i₀) uE‖ ^ 2
        rw [hcomp0]; simp
      · have hj_idx : e j ≠ ⟨Fintype.card ι - 1, h1lt⟩ := fun heq =>
          hj (e.injective (by simp [i₀, heq]))
        have hj_le : e j ≤ ⟨Fintype.card ι - 2, h2lt⟩ := by
          have hlt' : (e j).val < Fintype.card ι := (e j).isLt
          have hne' : (e j).val ≠ Fintype.card ι - 1 := fun h => hj_idx (Fin.ext h)
          change (e j).val ≤ Fintype.card ι - 2; omega
        have hge : hH.eigenvalues₀ ⟨Fintype.card ι - 2, h2lt⟩ ≤ hH.eigenvalues j :=
          hH.eigenvalues₀_antitone hj_le
        exact mul_le_mul_of_nonneg_right hge (sq_nonneg _)
    nlinarith
  have he1 : hH.eigenvalues₀ ⟨Fintype.card ι - 2, h2lt⟩ = 1 := le_antisymm he1_le he1_ge
  linarith

/-! ### Part 3: Concrete Classical Ferromagnetic Ising Counterexample -/

private theorem ising_ringHamiltonian_eq_diagonal (n : ℕ) (hn0 : 0 < n) :
    ringHamiltonian classicalIsingFerromagnet n hn0
      (OnSiteSymmetry.one classicalIsingFerromagnet) =
    Matrix.diagonal (fun σ : Fin n → Fin 2 =>
      ((Finset.univ.filter (fun x : Fin n =>
        σ x ≠ σ (ringSite n hn0 x 1))).card : ℂ)) := by
  have htwist : ∀ x : Fin n,
      twistTerm classicalIsingFerromagnet n x (OnSiteSymmetry.one classicalIsingFerromagnet) =
        classicalIsingP := by
    intro x
    have hu : twistUnitary 2 n x (1 : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
      ext a b
      by_cases h : a = b
      · subst h; simp [twistUnitary]
      · simp only [twistUnitary, Matrix.one_apply, h, ↓reduceIte]
        obtain ⟨j, hj⟩ := Function.ne_iff.mp h
        exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])
    change twistUnitary 2 n x (1 : Matrix (Fin 2) (Fin 2) ℂ) * classicalIsingP *
        (twistUnitary 2 n x (1 : Matrix (Fin 2) (Fin 2) ℂ))ᴴ = classicalIsingP
    rw [hu]; simp
  have hgoal :
      (∑ x : Fin n, embedOnRing hn0 x
        (twistTerm classicalIsingFerromagnet n x (OnSiteSymmetry.one classicalIsingFerromagnet)) :
        Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) =
      Matrix.diagonal (fun σ : Fin n → Fin 2 =>
        ((Finset.univ.filter (fun x : Fin n => σ x ≠ σ (ringSite n hn0 x 1))).card : ℂ)) := by
    ext σ τ
    rw [Matrix.sum_apply, Matrix.diagonal_apply]
    by_cases hστ : σ = τ
    · subst hστ; simp only [↓reduceIte]
      have hterm : ∀ x : Fin n,
          embedOnRing hn0 x
            (twistTerm classicalIsingFerromagnet n x (OnSiteSymmetry.one classicalIsingFerromagnet))
            σ σ =
          if σ x ≠ σ (ringSite n hn0 x 1) then (1 : ℂ) else 0 := by
        intro x; rw [htwist x]
        have h0 : ringSite n hn0 x 0 = x := by ext; simp [ringSite, Nat.mod_eq_of_lt x.isLt]
        change (if ∀ k : Fin n, (∀ j : Fin 2, ringSite n hn0 x j.val ≠ k) → σ k = σ k then
          classicalIsingP (fun j => σ (ringSite n hn0 x j.val))
            (fun j => σ (ringSite n hn0 x j.val)) else 0) = _
        simp only [implies_true, ↓reduceIte, classicalIsingP, true_and, Fin.val_zero, h0, Fin.val_one]
      calc
        ∑ x : Fin n,
            embedOnRing hn0 x
              (twistTerm classicalIsingFerromagnet n x (OnSiteSymmetry.one classicalIsingFerromagnet))
              σ σ
            = ∑ x : Fin n, if σ x ≠ σ (ringSite n hn0 x 1) then (1 : ℂ) else 0 :=
              Finset.sum_congr rfl (fun x _ => hterm x)
        _ = _ := Finset.sum_boole _ _
    · simp only [hστ, ↓reduceIte]
      refine Finset.sum_eq_zero (fun x _ => ?_)
      rw [htwist x]
      unfold embedOnRing classicalIsingP
      split_ifs with h1 h2
      · exfalso; apply hστ; funext k
        by_cases hk : ∃ j : Fin 2, ringSite n hn0 x j.val = k
        · obtain ⟨j, rfl⟩ := hk; exact congrFun h2.1 j
        · push Not at hk; exact h1 k hk
      · rfl
      · rfl
  exact hgoal

theorem classicalIsing_ringUntwistedGap_zero (n : ℕ) (hn : 2 ≤ n) :
    ringUntwistedGap classicalIsingFerromagnet n (Nat.le_trans (Nat.le_succ 1) hn) = 0 := by
  have hn1 : 1 ≤ n := Nat.le_trans (Nat.le_succ 1) hn
  have hn0 : 0 < n := Nat.lt_of_lt_of_le Nat.zero_lt_one hn1
  have hdiag : ringHamiltonian classicalIsingFerromagnet n hn0
      (OnSiteSymmetry.one classicalIsingFerromagnet) =
      Matrix.diagonal (fun σ : Fin n → Fin 2 =>
        (((Finset.univ.filter (fun x : Fin n =>
          σ x ≠ σ (ringSite n hn0 x 1))).card : ℝ) : ℂ)) := by
    simpa using ising_ringHamiltonian_eq_diagonal n hn0
  have hs01 : (fun _ : Fin n => (0 : Fin 2)) ≠ (fun _ : Fin n => (1 : Fin 2)) := fun h =>
    absurd (congrFun h ⟨0, hn0⟩) (by decide)
  exact diagonal_gap_zero_of_two_zeros
    (ringHamiltonian_isHermitian classicalIsingFerromagnet n hn0 _)
    hdiag (fun _ => Nat.cast_nonneg _) (two_le_card_ringConfig classicalIsingFerromagnet n hn1)
    hs01 (by simp) (by simp) _ _

/-- Constant product state `|c c c ...⟩` on the infinite line (`d = 2`). -/
private def constProductState (c : Fin 2) : InfiniteLineState 2 where
  eval := fun _ _ X => X (fun _ => c) (fun _ => c)
  map_add := fun _ _ _ _ => rfl
  map_smul := fun _ _ _ _ => rfl
  map_one := fun _ _ => by simp
  map_conjTranspose := fun _ _ X => by simp [Matrix.conjTranspose_apply]
  map_pos := fun _ m X => by
    have hmul : (Xᴴ * X) (fun _ => c) (fun _ => c) =
        ∑ σ : Fin m → Fin 2, star (X σ (fun _ => c)) * X σ (fun _ => c) := by
      simp [Matrix.mul_apply, Matrix.conjTranspose_apply]
    rw [hmul]
    constructor
    · simp only [Complex.im_sum]
      exact Finset.sum_eq_zero (fun σ _ => by rw [Complex.star_def, Complex.conj_mul']; norm_cast)
    · simp only [Complex.re_sum]
      exact Finset.sum_nonneg (fun σ _ => by
        rw [Complex.star_def, Complex.conj_mul']; norm_cast; positivity)
  map_shiftEmbed := fun _ leftPad m rightPad X => by simp [shiftEmbed]

private theorem ising_meetingHam_diag (m' : ℕ) :
    ∀ (σ τ : Fin (1 + (m' + 1) + 1) → Fin 2),
      meetingHam classicalIsingFerromagnet (m' + 1) σ τ =
      if σ = τ then
        ((Finset.univ.filter (fun j : Fin (m' + 2) =>
          σ ⟨j.val, by omega⟩ ≠ σ ⟨j.val + 1, by omega⟩)).card : ℂ)
      else 0 := by
  intro σ τ
  have hm_eq : meetingHam classicalIsingFerromagnet (m' + 1) =
      ∑ j : Fin (m' + 2),
        embedSubinterval j.val (meetingHam_bound (r := 2) (by omega) j) classicalIsingP := rfl
  rw [hm_eq, Matrix.sum_apply]
  by_cases hστ : σ = τ
  · subst hστ; simp only [↓reduceIte]
    have hterm : ∀ j : Fin (m' + 2),
        embedSubinterval j.val (meetingHam_bound (r := 2) (by omega) j) classicalIsingP σ σ =
        if σ ⟨j.val, by omega⟩ ≠ σ ⟨j.val + 1, by omega⟩ then (1 : ℂ) else 0 := by
      intro j
      change (if ∀ k : Fin (1 + (m' + 1) + 1), (k.val < j.val ∨ j.val + 2 ≤ k.val) → σ k = σ k then
        classicalIsingP
          (fun i => σ ⟨j.val + i.val, _⟩) (fun i => σ ⟨j.val + i.val, _⟩) else 0) = _
      simp only [implies_true, ↓reduceIte, classicalIsingP, true_and, Fin.val_zero, add_zero,
        Fin.val_one]
    simp_rw [hterm]; rw [Finset.sum_boole]
  · simp only [hστ, ↓reduceIte]
    refine Finset.sum_eq_zero (fun j _ => ?_)
    unfold embedSubinterval classicalIsingP
    split_ifs with h1 h2
    · exfalso; apply hστ; funext k
      by_cases hk : k.val < j.val ∨ j.val + 2 ≤ k.val
      · exact h1 k hk
      · push Not at hk
        have hk' : k.val - j.val < 2 := by omega
        have hstep := congrFun h2.1 ⟨k.val - j.val, hk'⟩
        have hidx : (⟨j.val + (k.val - j.val),
            Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk' j.val)
              (meetingHam_bound (r := 2) (by omega) j)⟩ : Fin (1 + (m' + 1) + 1)) = k := by
          ext; dsimp; omega
        simpa [hidx] using hstep
    · rfl
    · rfl

private theorem two_domain_walls {m' : ℕ} {c : Fin 2} {σ : Fin (1 + (m' + 1) + 1) → Fin 2}
    (hleft : σ ⟨0, by omega⟩ = c) (hright : σ ⟨m' + 2, by omega⟩ = c)
    (hne : σ ≠ fun _ => c) :
    2 ≤ (Finset.univ.filter (fun j : Fin (m' + 2) =>
      σ ⟨j.val, by omega⟩ ≠ σ ⟨j.val + 1, by omega⟩)).card := by
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hne
  have hk_lt_all : k.val < 1 + (m' + 1) + 1 := k.isLt
  have hk_pos : 0 < k.val := by
    by_contra h0
    have hk0 : k = ⟨0, by omega⟩ := Fin.ext (by change k.val = 0; omega)
    rw [hk0] at hk; exact hk hleft
  have hk_lt : k.val < m' + 2 := by
    by_contra hhi
    have hkm : k = ⟨m' + 2, by omega⟩ := Fin.ext (by change k.val = m' + 2; omega)
    rw [hkm] at hk; exact hk hright
  have hleft_wall : ∃ j₁ : Fin (m' + 2), j₁.val < k.val ∧
      σ ⟨j₁.val, by omega⟩ ≠ σ ⟨j₁.val + 1, by omega⟩ := by
    have haux : ∀ t : ℕ, (ht : t < 1 + (m' + 1) + 1) → σ ⟨t, ht⟩ ≠ c →
        ∃ j : ℕ, ∃ _ : j < t, σ ⟨j, by omega⟩ ≠ σ ⟨j + 1, by omega⟩ := by
      intro t
      induction t with
      | zero => intro _ h0; exact absurd hleft h0
      | succ t ih =>
        intro ht hst
        by_cases hprev : σ ⟨t, by omega⟩ = c
        · exact ⟨t, Nat.lt_succ_self t, by rw [hprev]; exact hst.symm⟩
        · obtain ⟨j, hj, hjump⟩ := ih (by omega) hprev
          exact ⟨j, Nat.lt_succ_of_lt hj, hjump⟩
    obtain ⟨j, hj, hjump⟩ := haux k.val hk_lt_all hk
    exact ⟨⟨j, by omega⟩, hj, hjump⟩
  have hright_wall : ∃ j₂ : Fin (m' + 2), k.val ≤ j₂.val ∧
      σ ⟨j₂.val, by omega⟩ ≠ σ ⟨j₂.val + 1, by omega⟩ := by
    have haux : ∀ d : ℕ, ∀ t : ℕ, t + d = m' + 2 → (ht : t < 1 + (m' + 1) + 1) → σ ⟨t, ht⟩ ≠ c →
        ∃ j : ℕ, ∃ _ : t ≤ j, ∃ _ : j < m' + 2, σ ⟨j, by omega⟩ ≠ σ ⟨j + 1, by omega⟩ := by
      intro d
      induction d with
      | zero =>
        intro t htd _ hst
        have htm : (⟨t, by omega⟩ : Fin (1 + (m' + 1) + 1)) = ⟨m' + 2, by omega⟩ :=
          Fin.ext (by change t = m' + 2; omega)
        rw [htm] at hst; exact absurd hright hst
      | succ d ih =>
        intro t htd ht hst
        by_cases hnext : σ ⟨t + 1, by omega⟩ = c
        · exact ⟨t, le_rfl, by omega, by rw [hnext]; exact hst⟩
        · obtain ⟨j, hj1, hj2, hjump⟩ := ih (t + 1) (by omega) (by omega) hnext
          exact ⟨j, by omega, hj2, hjump⟩
    obtain ⟨j, hj1, hj2, hjump⟩ := haux (m' + 2 - k.val) k.val (by omega) hk_lt_all hk
    exact ⟨⟨j, hj2⟩, hj1, hjump⟩
  obtain ⟨j₁, hj₁_lt, hj₁_wall⟩ := hleft_wall
  obtain ⟨j₂, hj₂_ge, hj₂_wall⟩ := hright_wall
  have hj12 : j₁ ≠ j₂ := fun heq => by rw [heq] at hj₁_lt; omega
  have hsub : ({j₁, j₂} : Finset (Fin (m' + 2))) ⊆
      Finset.univ.filter (fun j : Fin (m' + 2) =>
        σ ⟨j.val, by omega⟩ ≠ σ ⟨j.val + 1, by omega⟩) := by
    intro j hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj₁_wall⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj₂_wall⟩
  calc
    2 = ({j₁, j₂} : Finset (Fin (m' + 2))).card := (Finset.card_pair hj12).symm
    _ ≤ _ := Finset.card_le_card hsub

private theorem constProductState_ising_ground_and_gap (c : Fin 2) :
    IsGroundState classicalIsingFerromagnet (constProductState c) ∧
    2 ≤ bulkGap classicalIsingFerromagnet (constProductState c) := by
  have henergy : ∀ (a : ℤ) (m : ℕ) (X : LocalObs 2 m),
      (localEnergy classicalIsingFerromagnet (constProductState c) a m X).im = 0 ∧
      0 ≤ (localEnergy classicalIsingFerromagnet (constProductState c) a m X).re ∧
      2 * localVariance (constProductState c) a m X ≤
        (localEnergy classicalIsingFerromagnet (constProductState c) a m X).re := by
    intro a m X
    unfold localEnergy localCommutator localVariance constProductState
    dsimp only
    cases m with
    | zero =>
      have hvar0 : ((Xᴴ * X) (fun _ => c) (fun _ => c)).re - ‖X (fun _ => c) (fun _ => c)‖ ^ 2 = 0 := by
        have hmul : (Xᴴ * X) (fun _ => c) (fun _ => c) =
            star (X (fun _ => c) (fun _ => c)) * X (fun _ => c) (fun _ => c) := by
          simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
          rw [Finset.sum_eq_single (fun _ => c)]
          · intro σ _ hσ; exact absurd (Subsingleton.elim σ (fun _ => c)) hσ
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hmul, Complex.star_def, Complex.conj_mul']
        norm_cast; ring
      have h0e : ((shiftEmbed 1 0 1 X)ᴴ * ((0 : LocalObs 2 (1 + 0 + 1)) * shiftEmbed 1 0 1 X -
          shiftEmbed 1 0 1 X * (0 : LocalObs 2 (1 + 0 + 1)))) (fun _ => c) (fun _ => c) = 0 := by
        simp
      change (((shiftEmbed 1 0 1 X)ᴴ * ((0 : LocalObs 2 (1 + 0 + 1)) * shiftEmbed 1 0 1 X -
          shiftEmbed 1 0 1 X * (0 : LocalObs 2 (1 + 0 + 1)))) (fun _ => c) (fun _ => c)).im = 0 ∧
        0 ≤ (((shiftEmbed 1 0 1 X)ᴴ * ((0 : LocalObs 2 (1 + 0 + 1)) * shiftEmbed 1 0 1 X -
          shiftEmbed 1 0 1 X * (0 : LocalObs 2 (1 + 0 + 1)))) (fun _ => c) (fun _ => c)).re ∧
        2 * (((Xᴴ * X) (fun _ => c) (fun _ => c)).re - ‖X (fun _ => c) (fun _ => c)‖ ^ 2) ≤
          (((shiftEmbed 1 0 1 X)ᴴ * ((0 : LocalObs 2 (1 + 0 + 1)) * shiftEmbed 1 0 1 X -
          shiftEmbed 1 0 1 X * (0 : LocalObs 2 (1 + 0 + 1)))) (fun _ => c) (fun _ => c)).re
      rw [h0e, hvar0]; norm_num
    | succ m' =>
      set H : LocalObs 2 (1 + (m' + 1) + 1) := meetingHam classicalIsingFerromagnet (m' + 1)
      set Xe : LocalObs 2 (1 + (m' + 1) + 1) := shiftEmbed 1 (m' + 1) 1 X
      set σc : Fin (1 + (m' + 1) + 1) → Fin 2 := fun _ => c
      let E : (Fin (1 + (m' + 1) + 1) → Fin 2) → ℝ := fun σ =>
        ((Finset.univ.filter (fun j : Fin (m' + 2) =>
          σ ⟨j.val, by omega⟩ ≠ σ ⟨j.val + 1, by omega⟩)).card : ℝ)
      have hH_diag : ∀ σ τ, H σ τ = if σ = τ then (E σ : ℂ) else 0 := ising_meetingHam_diag m'
      have hE_c : E σc = 0 := by simp [E, σc]
      have hval : (Xeᴴ * (H * Xe - Xe * H)) σc σc =
          ∑ σ : Fin (1 + (m' + 1) + 1) → Fin 2, (E σ : ℂ) * (star (Xe σ σc) * Xe σ σc) := by
        rw [Matrix.mul_apply]
        refine Finset.sum_congr rfl (fun σ _ => ?_)
        rw [Matrix.conjTranspose_apply, Matrix.sub_apply]
        have h1 : (H * Xe) σ σc = (E σ : ℂ) * Xe σ σc := by
          rw [Matrix.mul_apply]
          rw [Finset.sum_eq_single σ]
          · rw [hH_diag σ σ]; simp
          · intro τ _ hτσ; rw [hH_diag σ τ]; simp [Ne.symm hτσ]
          · intro h; exact absurd (Finset.mem_univ σ) h
        have h2 : (Xe * H) σ σc = 0 := by
          rw [Matrix.mul_apply]
          refine Finset.sum_eq_zero (fun τ _ => ?_)
          rw [hH_diag τ σc]
          split_ifs with h
          · subst h; rw [hE_c]; simp
          · simp
        rw [h1, h2, sub_zero]; ring
      change ((Xeᴴ * (H * Xe - Xe * H)) σc σc).im = 0 ∧
        0 ≤ ((Xeᴴ * (H * Xe - Xe * H)) σc σc).re ∧
        2 * (((Xᴴ * X) (fun _ => c) (fun _ => c)).re - ‖X (fun _ => c) (fun _ => c)‖ ^ 2) ≤
          ((Xeᴴ * (H * Xe - Xe * H)) σc σc).re
      rw [hval]
      have hre_eq : (∑ σ : Fin (1 + (m' + 1) + 1) → Fin 2, (E σ : ℂ) * (star (Xe σ σc) * Xe σ σc)).re =
          ∑ σ : Fin (1 + (m' + 1) + 1) → Fin 2, E σ * ‖Xe σ σc‖ ^ 2 := by
        simp only [Complex.re_sum]
        refine Finset.sum_congr rfl (fun σ _ => by rw [Complex.star_def, Complex.conj_mul']; norm_cast)
      have him_eq : (∑ σ : Fin (1 + (m' + 1) + 1) → Fin 2, (E σ : ℂ) * (star (Xe σ σc) * Xe σ σc)).im = 0 := by
        simp only [Complex.im_sum]
        refine Finset.sum_eq_zero (fun σ _ => by rw [Complex.star_def, Complex.conj_mul']; norm_cast)
      have hsum_norm : ∑ σ : Fin (1 + (m' + 1) + 1) → Fin 2, ‖Xe σ σc‖ ^ 2 =
          ((Xᴴ * X) (fun _ => c) (fun _ => c)).re := by
        have h1 : (Xeᴴ * Xe) σc σc = (Xᴴ * X) (fun _ => c) (fun _ => c) := by
          simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Xe]
          let emb : (Fin (m' + 1) → Fin 2) → (Fin (1 + (m' + 1) + 1) → Fin 2) := fun μ k =>
            if hk : 1 ≤ k.val ∧ k.val < 1 + (m' + 1) then μ ⟨k.val - 1, by omega⟩ else c
          rw [← Finset.sum_subset (s₁ := Finset.univ.image emb) (Finset.subset_univ _)]
          · rw [Finset.sum_image]
            · refine Finset.sum_congr rfl (fun μ _ => ?_)
              have h1' : ∀ k : Fin (1 + (m' + 1) + 1), (k.val < 1 ∨ 1 + (m' + 1) ≤ k.val) → emb μ k = σc k := by
                intro k hk; dsimp only [emb, σc]; simp [show ¬ (1 ≤ k.val ∧ k.val < 1 + (m' + 1)) by omega]
              have hμeq : (fun j : Fin (m' + 1) => emb μ ⟨1 + j.val,
                  Nat.lt_of_lt_of_le (Nat.add_lt_add_left j.isLt 1) (Nat.le_add_right _ _)⟩) = μ := by
                ext j; dsimp only [emb]
                have hcond : 1 ≤ 1 + j.val ∧ 1 + j.val < 1 + (m' + 1) := ⟨by omega, by omega⟩
                simp only [hcond, and_self, ↓reduceDIte]
                have hfin : (⟨1 + j.val - 1, by omega⟩ : Fin (m' + 1)) = j := Fin.ext (by dsimp; omega)
                rw [hfin]
              have hsh : shiftEmbed 1 (m' + 1) 1 X (emb μ) σc = X μ (fun _ => c) := by
                change (if ∀ k : Fin (1 + (m' + 1) + 1), (k.val < 1 ∨ 1 + (m' + 1) ≤ k.val) → emb μ k = σc k then
                  X (fun j => emb μ ⟨1 + j.val, Nat.lt_of_lt_of_le (Nat.add_lt_add_left j.isLt 1) (Nat.le_add_right _ _)⟩)
                    (fun j => σc ⟨1 + j.val, Nat.lt_of_lt_of_le (Nat.add_lt_add_left j.isLt 1) (Nat.le_add_right _ _)⟩)
                else 0) = X μ (fun _ => c)
                rw [ite_eq_left_of_eq_true _ _ (eq_true h1'), hμeq]
              rw [hsh]
            · intro μ₁ _ μ₂ _ hEq; funext j
              have hval := congrFun hEq ⟨1 + j.val, by omega⟩
              dsimp only [emb] at hval
              have hcond : 1 ≤ 1 + j.val ∧ 1 + j.val < 1 + (m' + 1) := ⟨by omega, by omega⟩
              simp only [hcond, and_self, ↓reduceDIte] at hval
              have hfin : (⟨1 + j.val - 1, by omega⟩ : Fin (m' + 1)) = j := Fin.ext (by dsimp; omega)
              rw [hfin] at hval
              exact hval
          · intro μ _ hnot
            have hfail : ¬ (∀ k : Fin (1 + (m' + 1) + 1), (k.val < 1 ∨ 1 + (m' + 1) ≤ k.val) → μ k = σc k) := by
              intro hall; apply hnot
              refine Finset.mem_image.mpr ⟨fun j => μ ⟨1 + j.val, by omega⟩, Finset.mem_univ _, ?_⟩
              funext k; dsimp only [emb]; split_ifs with hk
              · congr 1; exact Fin.ext (by dsimp; omega)
              · exact (hall k (by omega)).symm
            have hsh0 : shiftEmbed 1 (m' + 1) 1 X μ σc = 0 := by
              change (if ∀ k : Fin (1 + (m' + 1) + 1), (k.val < 1 ∨ 1 + (m' + 1) ≤ k.val) → μ k = σc k then _ else 0) = 0
              rw [ite_eq_right (fun h => absurd h hfail)]
            rw [hsh0, star_zero, zero_mul]
        rw [← h1]
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum]
        refine Finset.sum_congr rfl (fun σ _ => by rw [Complex.star_def, Complex.conj_mul']; norm_cast)
      have hXesc : Xe σc σc = X (fun _ => c) (fun _ => c) := by simp [Xe, shiftEmbed, σc]
      refine ⟨him_eq, ?_, ?_⟩
      · rw [hre_eq]
        exact Finset.sum_nonneg (fun σ _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
      · rw [hre_eq, ← hsum_norm, ← hXesc]
        have hsplit : ∑ σ : Fin (1 + (m' + 1) + 1) → Fin 2, ‖Xe σ σc‖ ^ 2 =
            ‖Xe σc σc‖ ^ 2 + ∑ σ ∈ Finset.univ.erase σc, ‖Xe σ σc‖ ^ 2 :=
          (Finset.add_sum_erase Finset.univ (fun σ => ‖Xe σ σc‖ ^ 2) (Finset.mem_univ σc)).symm
        rw [hsplit, add_sub_cancel_left, Finset.mul_sum]
        have hsplitE : ∑ σ : Fin (1 + (m' + 1) + 1) → Fin 2, E σ * ‖Xe σ σc‖ ^ 2 =
            E σc * ‖Xe σc σc‖ ^ 2 + ∑ σ ∈ Finset.univ.erase σc, E σ * ‖Xe σ σc‖ ^ 2 :=
          (Finset.add_sum_erase Finset.univ (fun σ => E σ * ‖Xe σ σc‖ ^ 2) (Finset.mem_univ σc)).symm
        rw [hsplitE, hE_c, zero_mul, zero_add]
        refine Finset.sum_le_sum (fun σ hσ => ?_)
        have hne : σ ≠ σc := (Finset.mem_erase.mp hσ).1
        by_cases hXe0 : Xe σ σc = 0
        · simp [hXe0]
        · have hend : ∀ k : Fin (1 + (m' + 1) + 1), (k.val < 1 ∨ 1 + (m' + 1) ≤ k.val) → σ k = c := by
            by_contra hnot; apply hXe0
            change (if ∀ k : Fin (1 + (m' + 1) + 1), (k.val < 1 ∨ 1 + (m' + 1) ≤ k.val) → σ k = c then _ else 0) = 0
            rw [ite_eq_right (fun h => absurd h hnot)]
          have hleft : σ ⟨0, by omega⟩ = c := hend ⟨0, by omega⟩ (Or.inl Nat.zero_lt_one)
          have hright : σ ⟨m' + 2, by omega⟩ = c := hend ⟨m' + 2, by omega⟩ (Or.inr (by change 1 + (m' + 1) ≤ m' + 2; omega))
          have h2 : (2 : ℝ) ≤ E σ := by
            dsimp only [E]
            exact_mod_cast two_domain_walls hleft hright hne
          exact mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
  refine ⟨fun a m X => ⟨(henergy a m X).1, (henergy a m X).2.1⟩, ?_⟩
  unfold bulkGap
  let c' : Fin 2 := if c = 0 then 1 else 0
  have hcc' : c' ≠ c := by fin_cases c <;> decide
  let X₀ : LocalObs 2 1 := Matrix.single (fun _ => c') (fun _ => c) 1
  have hvar0_pos : 0 < localVariance (constProductState c) 0 1 X₀ := by
    have hX0 : X₀ (fun _ => c) (fun _ => c) = 0 := by
      have hneq : (fun _ : Fin 1 => c') ≠ (fun _ : Fin 1 => c) := fun h => hcc' (congrFun h 0)
      simp [X₀, hneq]
    have hX0sq : (X₀ᴴ * X₀) (fun _ => c) (fun _ => c) = 1 := by
      rw [Matrix.mul_apply]
      rw [Finset.sum_eq_single (fun _ => c')]
      · simp [X₀, Matrix.conjTranspose_apply]
      · intro σ _ hσ; simp [X₀, Matrix.conjTranspose_apply, Ne.symm hσ]
      · intro h; exact absurd (Finset.mem_univ _) h
    change ((X₀ᴴ * X₀) (fun _ => c) (fun _ => c)).re - ‖X₀ (fun _ => c) (fun _ => c)‖ ^ 2 > 0
    rw [hX0, hX0sq]; norm_num
  refine le_csInf ⟨_, 0, 1, X₀, hvar0_pos, rfl⟩ ?_
  rintro v ⟨a, m, X, hvar, rfl⟩
  exact (le_div_iff₀ hvar).mpr (henergy a m X).2.2

theorem classicalIsing_two_distinct_gapped_groundStates :
    ∃ ω₀ ω₁ : InfiniteLineState 2,
      ω₀ ≠ ω₁ ∧
      IsGroundState classicalIsingFerromagnet ω₀ ∧
      IsGroundState classicalIsingFerromagnet ω₁ ∧
      2 ≤ bulkGap classicalIsingFerromagnet ω₀ ∧
      2 ≤ bulkGap classicalIsingFerromagnet ω₁ := by
  have h0 := constProductState_ising_ground_and_gap 0
  have h1 := constProductState_ising_ground_and_gap 1
  have hne : constProductState 0 ≠ constProductState 1 := by
    intro heq
    have hval := congrArg (fun ω : InfiniteLineState 2 =>
      ω.eval 0 1 (Matrix.single (fun _ => 0) (fun _ => 0) 1)) heq
    simp [constProductState, Matrix.single_apply] at hval
    exact absurd (congrFun hval 0) (by decide)
  exact ⟨constProductState 0, constProductState 1, hne, h0.1, h1.1, h0.2, h1.2⟩

theorem classicalIsing_not_unique_groundState :
    ¬ HasUniqueGroundState classicalIsingFerromagnet := by
  obtain ⟨ω₀, ω₁, hne, h0, h1, _, _⟩ := classicalIsing_two_distinct_gapped_groundStates
  rintro ⟨ω, _, huniq⟩
  exact hne ((huniq ω₀ h0).trans (huniq ω₁ h1).symm)

/-! ### Part 4: Concrete Non-Vacuity for `trivialGappedChain` and linked `ProductFrameRing` -/

private theorem trivialGapped_ringHamiltonian_eq_diagonal (n : ℕ) (hn0 : 0 < n)
    (g : OnSiteSymmetry trivialGappedChain) :
    ringHamiltonian trivialGappedChain n hn0 g =
    Matrix.diagonal (fun σ : Fin n → Fin 2 =>
      ((Finset.univ.filter (fun x : Fin n => σ x ≠ 0)).card : ℂ)) := by
  have htwist : ∀ x : Fin n,
      twistTerm trivialGappedChain n x g = trivialGappedP := by
    intro x
    let U2 : Matrix (Fin 2) (Fin 2) ℂ := g.U
    have hu : twistUnitary 1 n x U2 = 1 := by
      ext a b
      have hlt : ¬ (n ≤ x.val) := Nat.not_le.mpr x.isLt
      by_cases h : a = b
      · subst h
        simp [twistUnitary, hlt]
      · have hne : a 0 ≠ b 0 := fun h0 => h (funext fun i => by fin_cases i; exact h0)
        simp [twistUnitary, hlt, hne, h]
    change twistUnitary 1 n x U2 * trivialGappedP * (twistUnitary 1 n x U2)ᴴ = trivialGappedP
    rw [hu]; simp
  have hgoal :
      (∑ x : Fin n, embedOnRing hn0 x (twistTerm trivialGappedChain n x g) :
        Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) =
      Matrix.diagonal (fun σ : Fin n → Fin 2 =>
        ((Finset.univ.filter (fun x : Fin n => σ x ≠ 0)).card : ℂ)) := by
    ext σ τ
    rw [Matrix.sum_apply, Matrix.diagonal_apply]
    by_cases hστ : σ = τ
    · subst hστ; simp only [↓reduceIte]
      have hterm : ∀ x : Fin n,
          embedOnRing hn0 x (twistTerm trivialGappedChain n x g) σ σ =
          if σ x ≠ 0 then (1 : ℂ) else 0 := by
        intro x; rw [htwist x]
        have h0 : ringSite n hn0 x 0 = x := by ext; simp [ringSite, Nat.mod_eq_of_lt x.isLt]
        change (if ∀ k : Fin n, (∀ j : Fin 1, ringSite n hn0 x j.val ≠ k) → σ k = σ k then
          trivialGappedP (fun j => σ (ringSite n hn0 x j.val)) (fun j => σ (ringSite n hn0 x j.val)) else 0) = _
        simp only [implies_true, ↓reduceIte, trivialGappedP, true_and, Fin.val_zero, h0]
      calc
        ∑ x : Fin n, embedOnRing hn0 x (twistTerm trivialGappedChain n x g) σ σ
            = ∑ x : Fin n, if σ x ≠ 0 then (1 : ℂ) else 0 :=
              Finset.sum_congr rfl (fun x _ => hterm x)
        _ = _ := Finset.sum_boole _ _
    · simp only [hστ, ↓reduceIte]
      refine Finset.sum_eq_zero (fun x _ => ?_)
      rw [htwist x]
      unfold embedOnRing trivialGappedP
      split_ifs with h1 h2
      · exfalso; apply hστ; funext k
        by_cases hk : ringSite n hn0 x 0 = k
        · rw [← hk]; exact congrFun h2.1 ⟨0, Nat.zero_lt_one⟩
        · exact h1 k (fun j => by
            have hj0 : j.val = 0 := Nat.lt_one_iff.mp j.isLt
            rw [hj0]; exact hk)
      · rfl
      · rfl
  exact hgoal

theorem trivialGapped_ringGap_eq_one (n : ℕ) (hn : 1 ≤ n)
    (g : OnSiteSymmetry trivialGappedChain) :
    ringGap trivialGappedChain n hn g = 1 := by
  have hn0 : 0 < n := Nat.lt_of_lt_of_le Nat.zero_lt_one hn
  let f : (Fin n → Fin 2) → ℝ := fun σ =>
    ((Finset.univ.filter (fun x : Fin n => σ x ≠ 0)).card : ℝ)
  have hdiag : ringHamiltonian trivialGappedChain n hn0 g =
      Matrix.diagonal (fun σ : Fin n → Fin 2 => (f σ : ℂ)) := by
    simpa [f] using trivialGapped_ringHamiltonian_eq_diagonal n hn0 g
  let s0 : Fin n → Fin 2 := fun _ => 0
  let s1 : Fin n → Fin 2 := Pi.single ⟨0, hn0⟩ 1
  have hs01 : s0 ≠ s1 := fun heq => by
    have := congrFun heq ⟨0, hn0⟩; simp [s0, s1] at this
  have hfs1 : f s1 = 1 := by
    dsimp only [f]
    have hfilt : Finset.univ.filter (fun x : Fin n => s1 x ≠ 0) = {⟨0, hn0⟩} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, s1,
        Pi.single_apply]
      by_cases hx : x = ⟨0, hn0⟩
      · subst hx; simp
      · simp [hx]
    rw [hfilt, Finset.card_singleton, Nat.cast_one]
  have hf_ge : ∀ σ : Fin n → Fin 2, σ ≠ s0 → 1 ≤ f σ := by
    intro σ hσ
    obtain ⟨x, hx⟩ : ∃ x : Fin n, σ x ≠ 0 := by
      by_contra hall; push Not at hall; exact hσ (funext hall)
    have : 1 ≤ (Finset.univ.filter (fun y : Fin n => σ y ≠ 0)).card :=
      Finset.one_le_card.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩⟩
    dsimp only [f]
    exact_mod_cast this
  exact diagonal_gap_eq_one_of_zero_one
    (ringHamiltonian_isHermitian trivialGappedChain n hn0 g)
    hdiag (two_le_card_ringConfig trivialGappedChain n hn)
    hs01 (by simp [f, s0]) hfs1 hf_ge _ _

/-- Concrete non-vacuity witness linked directly to `trivialGappedChain` on 3 qubit sites. -/
theorem concrete_productFrameRing_nonvacuity :
    ∃ P : ProductFrameRing,
      P.L = 3 ∧
      (∀ x, P.D x = 2) ∧
      P.SatisfiesBounds ∧
      P.k = 1 ∧ P.g = 1 ∧
      P.gap 0 = ringUntwistedGap trivialGappedChain 3 (Nat.succ_le_succ (Nat.zero_le 2)) := by
  let D : Fin 3 → ℕ := fun _ => 2
  let G0 : (x : Fin 3) →
      Matrix (Fin (D x) × Fin (D (ringSite 3 (Nat.succ_pos 2) x 1)))
             (Fin (D x) × Fin (D (ringSite 3 (Nat.succ_pos 2) x 1))) ℂ :=
    fun _ a b => if a = b ∧ a.1 ≠ 0 then 1 else 0
  have hG0_herm : ∀ x, (G0 x).IsHermitian := by
    intro x; ext a b
    change star (G0 x b a) = G0 x a b
    by_cases h : a = b
    · subst h; by_cases ha : a.1 = 0 <;> simp [G0, ha]
    · simp [G0, h, Ne.symm h]
  have hG0_bound : ∀ x, ((1 : ℂ) • 1 - G0 x).PosSemidef ∧ ((1 : ℂ) • 1 + G0 x).PosSemidef := by
    intro x; constructor
    · have h1 : (1 : ℂ) • 1 - G0 x = Matrix.diagonal (fun a : Fin 2 × Fin 2 =>
          (((if a.1 ≠ 0 then (0 : ℝ) else 1) : ℝ) : ℂ)) := by
        ext a b
        change ((1 : ℂ) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) - G0 x) a b = _
        rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.diagonal_apply, smul_eq_mul, one_mul]
        by_cases h : a = b
        · subst h; by_cases ha : a.1 = 0 <;> simp [G0, ha]
        · simp [G0, h]
      rw [h1]; exact diagonal_posSemidef_of_nonneg _ (fun a => by split_ifs <;> norm_num)
    · have h2 : (1 : ℂ) • 1 + G0 x = Matrix.diagonal (fun a : Fin 2 × Fin 2 =>
          (((if a.1 ≠ 0 then (2 : ℝ) else 1) : ℝ) : ℂ)) := by
        ext a b
        change ((1 : ℂ) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) + G0 x) a b = _
        rw [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.diagonal_apply, smul_eq_mul, one_mul]
        by_cases h : a = b
        · subst h; by_cases ha : a.1 = 0
          · simp [G0, ha]
          · simp [G0, ha]; norm_num
        · simp [G0, h]
      rw [h2]; exact diagonal_posSemidef_of_nonneg _ (fun a => by split_ifs <;> norm_num)
  let P : ProductFrameRing :=
    { L := 3, hL := le_rfl, D := D, hD_pos := fun _ => by norm_num [D],
      hCard := by simp [D], M := 1, ε := 0, k := 1, g := 1, cG := 0, cV := 0,
      hM := by norm_num, hε := le_rfl, hk := by norm_num, hg := by norm_num,
      omegaSite := fun _ a => if a = 0 then 1 else 0, hOmegaUnit := fun _ => by simp [D],
      Gterm := G0, Vterm := fun _ => 0, hG_herm := hG0_herm,
      hV_herm := fun _ => Matrix.isHermitian_zero, hG_bound := hG0_bound,
      hV_bound := fun _ => by simp [Matrix.PosSemidef.zero] }
  have hPG_diag : P.G = Matrix.diagonal (fun σ : Fin 3 → Fin 2 =>
      ((Finset.univ.filter (fun x : Fin 3 => σ x ≠ 0)).card : ℂ)) := by
    have hgoal :
        ((0 : ℂ) • 1 + ∑ x : Fin 3, embedEdgeGeneral (Nat.succ_pos 2) D x (G0 x) :
          Matrix (Fin 3 → Fin 2) (Fin 3 → Fin 2) ℂ) =
        Matrix.diagonal (fun σ : Fin 3 → Fin 2 =>
          ((Finset.univ.filter (fun x : Fin 3 => σ x ≠ 0)).card : ℂ)) := by
      rw [zero_smul, zero_add]
      ext σ τ
      rw [Matrix.sum_apply, Matrix.diagonal_apply]
      by_cases hστ : σ = τ
      · subst hστ; simp only [↓reduceIte]
        have hterm : ∀ x : Fin 3,
            embedEdgeGeneral (Nat.succ_pos 2) D x (G0 x) σ σ = if σ x ≠ 0 then (1 : ℂ) else 0 := by
          intro x; simp [embedEdgeGeneral, G0]
        simp_rw [hterm]; rw [Finset.sum_boole]
      · simp only [hστ, ↓reduceIte]
        refine Finset.sum_eq_zero (fun x _ => ?_)
        unfold embedEdgeGeneral G0
        split_ifs with h1 h2
        · exfalso; apply hστ; funext y
          by_cases hy1 : y = x
          · subst hy1; exact congrArg Prod.fst h2.1
          · by_cases hy2 : y = ringSite 3 (Nat.succ_pos 2) x 1
            · subst hy2; exact congrArg Prod.snd h2.1
            · exact h1 y hy1 hy2
        · rfl
        · rfl
    exact hgoal
  have hPN_eq : P.defectOp = P.G := by
    rw [hPG_diag]
    have hgoal :
        (∑ x : Fin 3, (Matrix.of (fun (σ' τ' : Fin 3 → Fin 2) =>
          if ∀ y : Fin 3, y ≠ x → σ' y = τ' y then
            (if σ' x = τ' x then (1 : ℂ) else 0) -
              (if σ' x = 0 then (1 : ℂ) else 0) * star (if τ' x = 0 then (1 : ℂ) else 0)
          else 0))) =
        Matrix.diagonal (fun σ' : Fin 3 → Fin 2 =>
          ((Finset.univ.filter (fun x : Fin 3 => σ' x ≠ 0)).card : ℂ)) := by
      ext σ τ
      rw [Matrix.sum_apply, Matrix.diagonal_apply]
      by_cases hστ : σ = τ
      · subst hστ; simp only [↓reduceIte, Matrix.of_apply]
        have hterm : ∀ x : Fin 3,
            (if ∀ y : Fin 3, y ≠ x → True then
              1 - (if σ x = 0 then (1 : ℂ) else 0) * star (if σ x = 0 then (1 : ℂ) else 0)
            else 0) = if σ x ≠ 0 then (1 : ℂ) else 0 := by
          intro x; by_cases h : σ x = 0 <;> simp [h]
        exact (Finset.sum_congr rfl (fun x _ => hterm x)).trans (Finset.sum_boole _ _)
      · simp only [hστ, ↓reduceIte, Matrix.of_apply]
        refine Finset.sum_eq_zero (fun x _ => ?_)
        by_cases h1 : ∀ y : Fin 3, y ≠ x → σ y = τ y
        · rw [ite_eq_left_of_eq_true _ _ (eq_true h1)]
          have hne : σ x ≠ τ x := fun hx => hστ (funext fun y =>
            if hy : y = x then hy ▸ hx else h1 y hy)
          have hzero : (if σ x = 0 then (1 : ℂ) else 0) * star (if τ x = 0 then (1 : ℂ) else 0) = 0 := by
            by_cases h0 : σ x = 0
            · have : τ x ≠ 0 := by rw [← h0]; exact hne.symm
              simp [h0, this]
            · simp [h0]
          rw [ite_eq_right_of_eq_false _ _ (eq_false hne), hzero, sub_self]
        · rw [ite_eq_right_of_eq_false _ _ (eq_false h1)]
    exact hgoal
  have hP_vac : P.vacProj = Matrix.diagonal (fun σ : Fin 3 → Fin 2 =>
      if σ = (fun _ => 0) then (1 : ℂ) else 0) := by
    have hgoal :
        (fun (σ τ : Fin 3 → Fin 2) =>
          (∏ x : Fin 3, if σ x = 0 then (1 : ℂ) else 0) *
            star (∏ x : Fin 3, if τ x = 0 then (1 : ℂ) else 0)) =
        Matrix.diagonal (fun σ' : Fin 3 → Fin 2 => if σ' = (fun _ => 0) then (1 : ℂ) else 0) := by
      ext σ τ
      rw [Matrix.diagonal_apply]
      have hprod : ∀ s : Fin 3 → Fin 2,
          (∏ x : Fin 3, if s x = 0 then (1 : ℂ) else 0) = if s = (fun _ => 0) then 1 else 0 := by
        intro s
        by_cases hs : s = (fun _ => 0)
        · subst hs; simp
        · obtain ⟨x, hx⟩ := Function.ne_iff.mp hs
          have h0 : (∏ y : Fin 3, if s y = 0 then (1 : ℂ) else 0) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ x) (by simp [hx])
          simp [hs, h0]
      rw [hprod σ, hprod τ]
      by_cases h1 : σ = (fun _ => 0)
      · subst h1
        by_cases h2 : τ = (fun _ => 0)
        · subst h2; simp
        · have hne : (fun _ : Fin 3 => (0 : Fin 2)) ≠ τ := Ne.symm h2
          rw [ite_eq_left_of_eq_true _ _ (eq_true rfl), ite_eq_right_of_eq_false _ _ (eq_false h2),
            ite_eq_right_of_eq_false _ _ (eq_false hne)]
          simp
      · rw [ite_eq_right_of_eq_false _ _ (eq_false h1)]
        by_cases h3 : σ = τ
        · subst h3
          rw [ite_eq_left_of_eq_true _ _ (eq_true rfl), ite_eq_right_of_eq_false _ _ (eq_false h1)]
          simp
        · rw [ite_eq_right_of_eq_false _ _ (eq_false h3)]; simp
    exact hgoal
  have hPH0_eq : P.H 0 = ringHamiltonian trivialGappedChain 3 (Nat.succ_pos 2)
      (OnSiteSymmetry.one trivialGappedChain) := by
    rw [ProductFrameRing.H, Complex.ofReal_zero, zero_smul, add_zero, hPG_diag,
      trivialGapped_ringHamiltonian_eq_diagonal 3 (Nat.succ_pos 2)]
  have hPgap : P.gap 0 = ringUntwistedGap trivialGappedChain 3 (Nat.succ_le_succ (Nat.zero_le 2)) := by
    have heig : ∀ {A B : Matrix (Fin 3 → Fin 2) (Fin 3 → Fin 2) ℂ} (hEq : A = B)
        (hA : A.IsHermitian) (hB : B.IsHermitian) (i : Fin (Fintype.card (Fin 3 → Fin 2))),
        hA.eigenvalues₀ i = hB.eigenvalues₀ i := by
      intro A B hEq hA hB i; subst hEq; rfl
    unfold ProductFrameRing.gap ProductFrameRing.secondEnergy ProductFrameRing.groundEnergy
      ringUntwistedGap ringGap ringSecondEnergy ringGroundEnergy
    have h1 := heig hPH0_eq (P.H_isHermitian 0)
      (ringHamiltonian_isHermitian trivialGappedChain 3 (Nat.succ_pos 2) _)
      ⟨Fintype.card (Fin 3 → Fin 2) - 2, by simp⟩
    have h2 := heig hPH0_eq (P.H_isHermitian 0)
      (ringHamiltonian_isHermitian trivialGappedChain 3 (Nat.succ_pos 2) _)
      ⟨Fintype.card (Fin 3 → Fin 2) - 1, by simp⟩
    exact congrArg₂ (· - ·) h1 h2
  refine ⟨P, rfl, fun _ => rfl, ⟨?_, ?_, ?_⟩, rfl, rfl, hPgap⟩
  · rw [hPG_diag]; ext σ
    simp only [Matrix.mulVec_diagonal, Pi.zero_apply, ProductFrameRing.omega, P]
    by_cases hs : σ = (fun _ => 0)
    · subst hs; simp
    · obtain ⟨x, hx⟩ := Function.ne_iff.mp hs
      have h0 : (∏ y : Fin 3, if σ y = 0 then (1 : ℂ) else 0) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ x) (by simp [hx])
      rw [h0, mul_zero]
  · rw [hPN_eq]
    have : P.G - ((1 : ℝ) : ℂ) • P.G = 0 := by simp
    rw [this]; exact Matrix.PosSemidef.zero
  · rw [hPG_diag, hP_vac]
    let gDiag : ((x : Fin 3) → Fin 2) → ℝ := fun σ =>
      ((Finset.univ.filter (fun x : Fin 3 => σ x ≠ 0)).card : ℝ) -
        if σ = (fun _ => 0) then 0 else 1
    have hdiff :
        Matrix.diagonal (fun σ : (x : Fin 3) → Fin 2 =>
          ((Finset.univ.filter (fun x : Fin 3 => σ x ≠ 0)).card : ℂ)) -
        ((1 : ℝ) : ℂ) • (1 - Matrix.diagonal (fun σ : (x : Fin 3) → Fin 2 =>
          if σ = (fun _ => 0) then (1 : ℂ) else 0)) =
        Matrix.diagonal (fun σ => (gDiag σ : ℂ)) := by
      ext σ τ
      by_cases h : σ = τ
      · subst h; by_cases hs : σ = (fun _ => 0) <;> simp [gDiag, hs]
      · simp [h]
    rw [hdiff]
    refine diagonal_posSemidef_of_nonneg gDiag (fun σ => ?_)
    dsimp only [gDiag]
    by_cases hs : σ = (fun _ => 0)
    · subst hs; simp
    · simp only [hs, ↓reduceIte]
      obtain ⟨x, hx⟩ := Function.ne_iff.mp hs
      have h1 : 1 ≤ (Finset.univ.filter (fun y : Fin 3 => σ y ≠ 0)).card :=
        Finset.one_le_card.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩⟩
      have h1r : (1 : ℝ) ≤ ((Finset.univ.filter (fun y : Fin 3 => σ y ≠ 0)).card : ℝ) := by
        exact_mod_cast h1
      linarith

/-- Proof of **Section 1 (Uniqueness contrast with Xu et al. & concrete non-vacuity)**. -/
theorem sec_1_xu_contrast_and_nonvacuity_proof :
    (∀ (spec : SpinChainSpec) (ω : InfiniteLineState spec.d),
      IsGroundState spec ω → HasUniqueGroundState spec →
        xuSupGap spec = bulkGap spec ω) ∧
    (∀ (n : ℕ) (hn : 2 ≤ n),
      ringUntwistedGap classicalIsingFerromagnet n (Nat.le_trans (Nat.le_succ 1) hn) = 0) ∧
    (∃ ω₀ ω₁ : InfiniteLineState 2,
      ω₀ ≠ ω₁ ∧
      IsGroundState classicalIsingFerromagnet ω₀ ∧
      IsGroundState classicalIsingFerromagnet ω₁ ∧
      2 ≤ bulkGap classicalIsingFerromagnet ω₀ ∧
      2 ≤ bulkGap classicalIsingFerromagnet ω₁) ∧
    (¬ HasUniqueGroundState classicalIsingFerromagnet) ∧
    (∀ (n : ℕ) (hn : 1 ≤ n) (g : OnSiteSymmetry trivialGappedChain),
      ringGap trivialGappedChain n hn g = 1) ∧
    (∃ P : ProductFrameRing,
      P.L = 3 ∧
      (∀ x, P.D x = 2) ∧
      P.SatisfiesBounds ∧
      P.k = 1 ∧ P.g = 1 ∧
      P.gap 0 = ringUntwistedGap trivialGappedChain 3 (Nat.succ_le_succ (Nat.zero_le 2))) :=
  ⟨xuSupGap_eq_bulkGap_of_unique,
   classicalIsing_ringUntwistedGap_zero,
   classicalIsing_two_distinct_gapped_groundStates,
   classicalIsing_not_unique_groundState,
   trivialGapped_ringGap_eq_one,
   concrete_productFrameRing_nonvacuity⟩

end UniqueGroundState1DSpectralGap
