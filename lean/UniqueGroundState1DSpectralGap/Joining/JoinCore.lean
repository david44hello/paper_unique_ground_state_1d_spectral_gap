-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import UniqueGroundState1DSpectralGap.Joining.SiteMap
public import Mathlib.Analysis.Matrix.Order

@[expose] public section

namespace UniqueGroundState1DSpectralGap

open scoped BigOperators Matrix ComplexOrder Kronecker
open Filter Topology

/-! # The linear algebra of the joining argument -/

/-- The tensor product of two vectors. -/
def vecTensor {ι κ : Type*} (u : ι → ℂ) (v : κ → ℂ) : ι × κ → ℂ := fun x => u x.1 * v x.2

namespace Joincore

section Basics
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

theorem vecNorm_add_le (u v : ι → ℂ) : vecNorm (u + v) ≤ vecNorm u + vecNorm v :=
  norm_add_le (WithLp.toLp 2 u : EuclideanSpace ℂ ι) (WithLp.toLp 2 v)

theorem vecNorm_smul (c : ℂ) (u : ι → ℂ) : vecNorm (c • u) = ‖c‖ * vecNorm u :=
  norm_smul c (WithLp.toLp 2 u : EuclideanSpace ℂ ι)

theorem vecNorm_nonneg (u : ι → ℂ) : 0 ≤ vecNorm u := norm_nonneg _

theorem re_star_dotProduct_le (u v : ι → ℂ) : |(star u ⬝ᵥ v).re| ≤ vecNorm u * vecNorm v := by
  have h := norm_inner_le_norm (𝕜 := ℂ) (WithLp.toLp 2 u : EuclideanSpace ℂ ι) (WithLp.toLp 2 v)
  have heq : inner ℂ (WithLp.toLp 2 u : EuclideanSpace ℂ ι) (WithLp.toLp 2 v) = star u ⬝ᵥ v := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  rw [heq] at h
  exact (Complex.abs_re_le_norm _).trans h

theorem vecNorm_sq_sum (v : ι → ℂ) : vecNorm v ^ 2 = ∑ i, ‖v i‖ ^ 2 := by
  unfold vecNorm
  rw [EuclideanSpace.norm_sq_eq]

theorem vecNorm_vecTensor (u : ι → ℂ) (v : κ → ℂ) : vecNorm (vecTensor u v) = vecNorm u * vecNorm v := by
  refine (pow_left_inj₀ (vecNorm_nonneg _) (mul_nonneg (vecNorm_nonneg _) (vecNorm_nonneg _)) two_ne_zero).mp ?_
  rw [mul_pow, vecNorm_sq_sum, vecNorm_sq_sum, vecNorm_sq_sum, Finset.sum_mul_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [vecTensor, norm_mul, mul_pow]

theorem kronecker_mulVec_vecTensor (M : Matrix ι ι ℂ) (N : Matrix κ κ ℂ) (u : ι → ℂ) (v : κ → ℂ) :
    (M ⊗ₖ N) *ᵥ vecTensor u v = vecTensor (M *ᵥ u) (N *ᵥ v) := by
  funext x
  simp only [Matrix.mulVec, dotProduct, vecTensor, Matrix.kroneckerMap_apply, Fintype.sum_prod_type,
    Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- A lower bound of the energy form and a small residual bound the energy from above. -/
theorem energy_le [DecidableEq ι] {H : Matrix ι ι ℂ} {E E' e : ℝ} {v z : ι → ℂ}
    (hE : E * (star v ⬝ᵥ v).re ≤ (star v ⬝ᵥ (H *ᵥ v)).re) (hv : H *ᵥ v = (E' : ℂ) • v + z)
    (hn : 4 / 5 ≤ vecNorm v ^ 2) (he : 0 < e) (hz : vecNorm z ≤ 3 / 2 * e) : E - E' ≤ 2 * e := by
  have h1 : (star v ⬝ᵥ (H *ᵥ v)).re = E' * vecNorm v ^ 2 + (star v ⬝ᵥ z).re := by
    rw [hv, dotProduct_add, dotProduct_smul, Complex.add_re, smul_eq_mul, Complex.re_ofReal_mul, vecNorm_sq]
  rw [h1, ← vecNorm_sq] at hE
  have h2 := (le_abs_self _).trans (re_star_dotProduct_le v z)
  have h0 := vecNorm_nonneg v
  have h3 : 3 / 4 ≤ vecNorm v := by nlinarith
  have h4 : vecNorm v * vecNorm z ≤ vecNorm v * (3 / 2 * e) := mul_le_mul_of_nonneg_left hz h0
  by_contra hc
  have hc := not_le.mp hc
  have h5 : (E - E') * vecNorm v * vecNorm v ≤ 3 / 2 * e * vecNorm v := by nlinarith
  have h6 : (E - E') * vecNorm v ≤ 3 / 2 * e := le_of_mul_le_mul_right h5 (by linarith)
  nlinarith

theorem posSemidef_sub [DecidableEq ι] {H : Matrix ι ι ℂ} (hH : H.IsHermitian) {E : ℝ}
    (hE : ∀ v, E * (star v ⬝ᵥ v).re ≤ (star v ⬝ᵥ (H *ᵥ v)).re) : (H - (E : ℂ) • 1).PosSemidef := by
  have hherm : (H - (E : ℂ) • 1).IsHermitian := by
    refine hH.sub ?_
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_one]
    simp
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨hherm, fun v => ?_⟩
  rw [Complex.nonneg_iff]
  refine ⟨?_, (hherm.im_star_dotProduct_mulVec_self v).symm⟩
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub, dotProduct_smul, Complex.sub_re,
    smul_eq_mul, Complex.re_ofReal_mul]
  linarith [hE v]

theorem kronecker_one_mulVec [DecidableEq ι] (N : Matrix κ κ ℂ) (y : ι × κ → ℂ) (s : ι) (t : κ) :
    (((1 : Matrix ι ι ℂ) ⊗ₖ N) *ᵥ y) (s, t) = (N *ᵥ fun t' => y (s, t')) t := by
  simp only [Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single s]
  · simp
  · intro s' _ hs
    simp [Matrix.one_apply_ne (Ne.symm hs)]
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem vecNorm_sq_slices (y : ι × κ → ℂ) : vecNorm y ^ 2 = ∑ s, vecNorm (fun t => y (s, t)) ^ 2 := by
  simp only [vecNorm_sq_sum, Fintype.sum_prod_type]

/-- The two parts of the energy commute and are positive, so each of them is bounded by their sum. -/
theorem vecNorm_part_le [DecidableEq ι] [DecidableEq κ] {h : Matrix ι ι ℂ} {h' : Matrix κ κ ℂ} (hh : h.PosSemidef)
    (hh' : h'.PosSemidef) (y : ι × κ → ℂ) :
    vecNorm (((1 : Matrix ι ι ℂ) ⊗ₖ h') *ᵥ y) ^ 2 ≤
      vecNorm ((h ⊗ₖ (1 : Matrix κ κ ℂ) + (1 : Matrix ι ι ℂ) ⊗ₖ h') *ᵥ y) ^ 2 := by
  have hP : (h ⊗ₖ (1 : Matrix κ κ ℂ))ᴴ = h ⊗ₖ (1 : Matrix κ κ ℂ) := by
    rw [Matrix.conjTranspose_kronecker, hh.1.eq, Matrix.conjTranspose_one]
  have hQ : ((1 : Matrix ι ι ℂ) ⊗ₖ h')ᴴ = (1 : Matrix ι ι ℂ) ⊗ₖ h' := by
    rw [Matrix.conjTranspose_kronecker, hh'.1.eq, Matrix.conjTranspose_one]
  have hPQ : h ⊗ₖ (1 : Matrix κ κ ℂ) * (1 : Matrix ι ι ℂ) ⊗ₖ h' = h ⊗ₖ h' := by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  have hQP : (1 : Matrix ι ι ℂ) ⊗ₖ h' * h ⊗ₖ (1 : Matrix κ κ ℂ) = h ⊗ₖ h' := by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  have hinner : ∀ M N : Matrix (ι × κ) (ι × κ) ℂ, star (M *ᵥ y) ⬝ᵥ (N *ᵥ y) = star y ⬝ᵥ ((Mᴴ * N) *ᵥ y) := by
    intro M N
    rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
  have hpos := (Matrix.posSemidef_iff_dotProduct_mulVec.mp (hh.kronecker hh')).2 y
  have hre := (Complex.nonneg_iff.mp hpos).1
  have h1 : vecNorm ((h ⊗ₖ (1 : Matrix κ κ ℂ) + (1 : Matrix ι ι ℂ) ⊗ₖ h') *ᵥ y) ^ 2 =
      vecNorm (h ⊗ₖ (1 : Matrix κ κ ℂ) *ᵥ y) ^ 2 + vecNorm (((1 : Matrix ι ι ℂ) ⊗ₖ h') *ᵥ y) ^ 2 +
        2 * (star y ⬝ᵥ ((h ⊗ₖ h') *ᵥ y)).re := by
    rw [vecNorm_sq, vecNorm_sq, vecNorm_sq, Matrix.add_mulVec, star_add, add_dotProduct, dotProduct_add, dotProduct_add,
      hinner (h ⊗ₖ (1 : Matrix κ κ ℂ)) ((1 : Matrix ι ι ℂ) ⊗ₖ h'), hinner ((1 : Matrix ι ι ℂ) ⊗ₖ h') (h ⊗ₖ (1 : Matrix κ κ ℂ)),
      hP, hQ, hPQ, hQP]
    simp only [Complex.add_re]
    ring
  rw [h1]
  nlinarith [sq_nonneg (vecNorm (h ⊗ₖ (1 : Matrix κ κ ℂ) *ᵥ y))]

end Basics

end Joincore

open Joincore in
/-- **Selection of a slice.** `H₁ ⊗ 1 + 1 ⊗ H₂` is the energy of two separate rings, `HN` the energy of the joined ring, `F` and `G` carry
vectors forward and back. Then the ground energies almost add up, and one slice of `G φ` is almost a ground vector of the second ring. -/
theorem join_slice {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (H₁ : Matrix ι ι ℂ) (H₂ : Matrix κ κ ℂ) (HN F ZF G ZG : Matrix (ι × κ) (ι × κ) ℂ)
    (hH₁ : H₁.IsHermitian) (hH₂ : H₂.IsHermitian) (hHN : HN.IsHermitian) (E₁ E₂ EN : ℝ)
    (hE₁ : ∀ v, E₁ * (star v ⬝ᵥ v).re ≤ (star v ⬝ᵥ (H₁ *ᵥ v)).re)
    (hE₂ : ∀ v, E₂ * (star v ⬝ᵥ v).re ≤ (star v ⬝ᵥ (H₂ *ᵥ v)).re)
    (hEN : ∀ v, EN * (star v ⬝ᵥ v).re ≤ (star v ⬝ᵥ (HN *ᵥ v)).re)
    (hF : HN * F = F * (H₁ ⊗ₖ (1 : Matrix κ κ ℂ) + (1 : Matrix ι ι ℂ) ⊗ₖ H₂) + ZF)
    (hG : (H₁ ⊗ₖ (1 : Matrix κ κ ℂ) + (1 : Matrix ι ι ℂ) ⊗ₖ H₂) * G = G * HN + ZG)
    (φ₁ : ι → ℂ) (φ₂ : κ → ℂ) (φ : ι × κ → ℂ)
    (h₁ : H₁ *ᵥ φ₁ = (E₁ : ℂ) • φ₁) (h₂ : H₂ *ᵥ φ₂ = (E₂ : ℂ) • φ₂) (hφ : HN *ᵥ φ = (EN : ℂ) • φ)
    (e : ℝ) (he : 0 < e) (he' : e ≤ 1 / 10)
    (hF₁ : 4 / 5 ≤ vecNorm (F *ᵥ vecTensor φ₁ φ₂) ^ 2) (hF₂ : vecNorm (ZF *ᵥ vecTensor φ₁ φ₂) ≤ 3 / 2 * e)
    (hG₁ : 4 / 5 ≤ vecNorm (G *ᵥ φ) ^ 2) (hG₂ : vecNorm (G *ᵥ φ) ^ 2 ≤ 5 / 4) (hG₃ : vecNorm (ZG *ᵥ φ) ≤ 3 / 2 * e) :
    |EN - E₁ - E₂| ≤ 2 * e ∧
      ∃ (s : ι) (a : ℝ) (y : κ → ℂ), 0 < a ∧ 1 / (2 * (Fintype.card ι : ℝ)) < a ^ 2 ∧ star y ⬝ᵥ y = 1 ∧
        (∀ t, (G *ᵥ φ) (s, t) = (a : ℂ) * y t) ∧ vecNorm (H₂ *ᵥ y - (E₂ : ℂ) • y) ≤ 9 * e := by
  have hP₁ := posSemidef_sub hH₁ hE₁
  have hP₂ := posSemidef_sub hH₂ hE₂
  set h : Matrix ι ι ℂ := H₁ - (E₁ : ℂ) • 1 with hh
  set h' : Matrix κ κ ℂ := H₂ - (E₂ : ℂ) • 1 with hh'
  set A : Matrix (ι × κ) (ι × κ) ℂ := H₁ ⊗ₖ (1 : Matrix κ κ ℂ) + (1 : Matrix ι ι ℂ) ⊗ₖ H₂ with hA
  have hA₀ : h ⊗ₖ (1 : Matrix κ κ ℂ) + (1 : Matrix ι ι ℂ) ⊗ₖ h' = A - ((E₁ + E₂ : ℝ) : ℂ) • 1 := by
    rw [hh, hh', hA, sub_eq_add_neg, sub_eq_add_neg, Matrix.add_kronecker, Matrix.kronecker_add, ← neg_smul, ← neg_smul,
      Matrix.smul_kronecker, Matrix.kronecker_smul, Matrix.one_kronecker_one, Complex.ofReal_add, add_smul, neg_smul, neg_smul]
    abel
  -- the forward estimate
  set u := vecTensor φ₁ φ₂ with hu
  have hAu : A *ᵥ u = ((E₁ + E₂ : ℝ) : ℂ) • u := by
    rw [hA, Matrix.add_mulVec, hu, kronecker_mulVec_vecTensor, kronecker_mulVec_vecTensor, h₁, h₂, Matrix.one_mulVec, Matrix.one_mulVec]
    funext x
    simp only [Pi.add_apply, Pi.smul_apply, vecTensor, smul_eq_mul, Complex.ofReal_add]
    ring
  have hv : HN *ᵥ (F *ᵥ u) = ((E₁ + E₂ : ℝ) : ℂ) • (F *ᵥ u) + ZF *ᵥ u := by
    rw [Matrix.mulVec_mulVec, hF, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, hAu, Matrix.mulVec_smul]
  have hup : EN - (E₁ + E₂) ≤ 2 * e := energy_le (hEN _) hv hF₁ he hF₂
  -- the reverse estimate
  set y := G *ᵥ φ with hy
  have hAy : A *ᵥ y = (EN : ℂ) • y + ZG *ᵥ φ := by
    rw [hy, Matrix.mulVec_mulVec, hG, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, hφ, Matrix.mulVec_smul]
  have hform : (E₁ + E₂) * (star y ⬝ᵥ y).re ≤ (star y ⬝ᵥ (A *ᵥ y)).re := by
    have hpos := (Matrix.posSemidef_iff_dotProduct_mulVec.mp
      ((hP₁.kronecker (Matrix.PosSemidef.one (n := κ) (R := ℂ))).add ((Matrix.PosSemidef.one (n := ι) (R := ℂ)).kronecker hP₂))).2 y
    have hre := (Complex.nonneg_iff.mp hpos).1
    rw [hA₀, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub, dotProduct_smul, Complex.sub_re,
      smul_eq_mul, Complex.re_ofReal_mul] at hre
    linarith
  have hdown : (E₁ + E₂) - EN ≤ 2 * e := energy_le hform hAy hG₁ he hG₃
  have habs : |EN - E₁ - E₂| ≤ 2 * e := abs_le.mpr ⟨by linarith, by linarith⟩
  refine ⟨habs, ?_⟩
  -- the residual of the second ring
  have hy0 := Joincore.vecNorm_nonneg y
  have hy1 : vecNorm y ≤ 9 / 8 := by nlinarith
  have hres : vecNorm ((h ⊗ₖ (1 : Matrix κ κ ℂ) + (1 : Matrix ι ι ℂ) ⊗ₖ h') *ᵥ y) ≤ 4 * e := by
    have heq : (h ⊗ₖ (1 : Matrix κ κ ℂ) + (1 : Matrix ι ι ℂ) ⊗ₖ h') *ᵥ y = ((EN - E₁ - E₂ : ℝ) : ℂ) • y + ZG *ᵥ φ := by
      rw [hA₀, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hAy, add_sub_right_comm, ← sub_smul,
        ← Complex.ofReal_sub, sub_sub]
    rw [heq]
    refine (Joincore.vecNorm_add_le _ _).trans ?_
    rw [Joincore.vecNorm_smul, Complex.norm_real, Real.norm_eq_abs]
    have h1 := mul_le_mul habs hy1 hy0 (by linarith)
    linarith
  have hpart : ∑ s, vecNorm (h' *ᵥ fun t => y (s, t)) ^ 2 ≤ 16 * e ^ 2 := by
    have h1 := vecNorm_part_le hP₁ hP₂ y
    have h2 : vecNorm (((1 : Matrix ι ι ℂ) ⊗ₖ h') *ᵥ y) ^ 2 = ∑ s, vecNorm (h' *ᵥ fun t => y (s, t)) ^ 2 := by
      rw [vecNorm_sq_slices]
      refine Finset.sum_congr rfl fun s _ => ?_
      congr 2
      funext t
      exact kronecker_one_mulVec h' y s t
    rw [← h2]
    refine h1.trans ?_
    have h3 := pow_le_pow_left₀ (Joincore.vecNorm_nonneg _) hres 2
    linarith [h3, mul_pow (4 : ℝ) e 2]
  -- the selection
  obtain ⟨s, hs⟩ : ∃ s, vecNorm (h' *ᵥ fun t => y (s, t)) ^ 2 <
      80 * e ^ 2 * (vecNorm (fun t => y (s, t)) ^ 2 - 1 / (2 * (Fintype.card ι : ℝ))) := by
    by_contra hc
    push Not at hc
    have h1 := Finset.sum_le_sum fun s (_ : s ∈ Finset.univ) => hc s
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← vecNorm_sq_slices, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h1
    have h2 : (Fintype.card ι : ℝ) * (1 / (2 * (Fintype.card ι : ℝ))) ≤ 1 / 2 := by
      rcases eq_or_ne (Fintype.card ι : ℝ) 0 with h0 | h0
      · rw [h0]
        norm_num
      · refine le_of_eq ?_
        field_simp
    have h3 : 0 < e ^ 2 := by positivity
    have h4 : 80 * e ^ 2 * (3 / 10) ≤ 80 * e ^ 2 * (vecNorm y ^ 2 - (Fintype.card ι : ℝ) * (1 / (2 * (Fintype.card ι : ℝ)))) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  set z : κ → ℂ := fun t => y (s, t) with hz
  have he2 : 0 < 80 * e ^ 2 := by positivity
  have hm : 0 ≤ 1 / (2 * (Fintype.card ι : ℝ)) := by positivity
  have hlt : 1 / (2 * (Fintype.card ι : ℝ)) < vecNorm z ^ 2 := by
    have h1 := (sq_nonneg (vecNorm (h' *ᵥ z))).trans_lt hs
    have h2 := (mul_pos_iff_of_pos_left he2).mp h1
    linarith
  have ha : 0 < vecNorm z := by
    rcases (Joincore.vecNorm_nonneg z).eq_or_lt with h0 | h0
    · rw [← h0, zero_pow two_ne_zero] at hlt
      exact absurd hlt (not_lt.mpr hm)
    · exact h0
  have hac : ((vecNorm z : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  have hnorm : ‖((vecNorm z : ℝ) : ℂ)⁻¹‖ = (vecNorm z)⁻¹ := by
    rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha]
  refine ⟨s, vecNorm z, ((vecNorm z : ℝ) : ℂ)⁻¹ • z, ha, hlt, ?_, ?_, ?_⟩
  · have h1 : star (((vecNorm z : ℝ) : ℂ)⁻¹ • z) ⬝ᵥ (((vecNorm z : ℝ) : ℂ)⁻¹ • z) =
        ((vecNorm (((vecNorm z : ℝ) : ℂ)⁻¹ • z) ^ 2 : ℝ) : ℂ) := by
      rw [vecNorm_sq]
      refine Complex.ext (Complex.ofReal_re _).symm ?_
      rw [Complex.ofReal_im]
      exact (Complex.nonneg_iff.mp (dotProduct_star_self_nonneg _)).2.symm
    rw [h1, Joincore.vecNorm_smul, hnorm, inv_mul_cancel₀ ha.ne']
    norm_num
  · intro t
    rw [Pi.smul_apply, smul_eq_mul, mul_inv_cancel_left₀ hac]
  · have h1 : H₂ *ᵥ (((vecNorm z : ℝ) : ℂ)⁻¹ • z) - (E₂ : ℂ) • (((vecNorm z : ℝ) : ℂ)⁻¹ • z) = ((vecNorm z : ℝ) : ℂ)⁻¹ • (h' *ᵥ z) := by
      rw [hh', Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.mulVec_smul, smul_sub, smul_comm (E₂ : ℂ)]
    rw [h1, Joincore.vecNorm_smul, hnorm, inv_mul_le_iff₀ ha]
    refine le_of_sq_le_sq ?_ (by positivity)
    have h2 : 80 * e ^ 2 * (vecNorm z ^ 2 - 1 / (2 * (Fintype.card ι : ℝ))) ≤ 80 * e ^ 2 * vecNorm z ^ 2 :=
      mul_le_mul_of_nonneg_left (by linarith) he2.le
    nlinarith [sq_nonneg (e * vecNorm z)]

open Joincore in
/-- **The carried vector.** An eigenvector of the first ring, tensored with a near-ground vector of the second one, is carried to
a near-eigenvector of the joined ring with the same excess energy. -/
theorem join_carried {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (H₁ : Matrix ι ι ℂ) (H₂ : Matrix κ κ ℂ) (HN F ZF : Matrix (ι × κ) (ι × κ) ℂ) (E₁ E₂ EN l : ℝ)
    (hF : HN * F = F * (H₁ ⊗ₖ (1 : Matrix κ κ ℂ) + (1 : Matrix ι ι ℂ) ⊗ₖ H₂) + ZF)
    (ψ : ι → ℂ) (y : κ → ℂ) (h₁ : H₁ *ᵥ ψ = ((E₁ + l : ℝ) : ℂ) • ψ) (hψ : star ψ ⬝ᵥ ψ = 1)
    (f : ℝ) (hf : 0 ≤ f) (hF' : ∀ v, vecNorm (F *ᵥ v) ≤ f * vecNorm v) :
    vecNorm (HN *ᵥ (F *ᵥ vecTensor ψ y) - ((EN + l : ℝ) : ℂ) • (F *ᵥ vecTensor ψ y)) ≤
      |EN - E₁ - E₂| * vecNorm (F *ᵥ vecTensor ψ y) + f * vecNorm (H₂ *ᵥ y - (E₂ : ℂ) • y) +
        vecNorm (ZF *ᵥ vecTensor ψ y) := by
  set z := H₂ *ᵥ y - (E₂ : ℂ) • y with hz
  have hAu : (H₁ ⊗ₖ (1 : Matrix κ κ ℂ) + (1 : Matrix ι ι ℂ) ⊗ₖ H₂) *ᵥ vecTensor ψ y =
      ((E₁ + l + E₂ : ℝ) : ℂ) • vecTensor ψ y + vecTensor ψ z := by
    rw [Matrix.add_mulVec, kronecker_mulVec_vecTensor, kronecker_mulVec_vecTensor, h₁, Matrix.one_mulVec, Matrix.one_mulVec, hz]
    funext x
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, vecTensor, smul_eq_mul, Complex.ofReal_add]
    ring
  have hw : HN *ᵥ (F *ᵥ vecTensor ψ y) - ((EN + l : ℝ) : ℂ) • (F *ᵥ vecTensor ψ y) =
      ((-(EN - E₁ - E₂) : ℝ) : ℂ) • (F *ᵥ vecTensor ψ y) + F *ᵥ vecTensor ψ z + ZF *ᵥ vecTensor ψ y := by
    rw [Matrix.mulVec_mulVec, hF, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, hAu, Matrix.mulVec_add, Matrix.mulVec_smul]
    funext x
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_neg]
    ring
  have hψ1 : vecNorm ψ = 1 := by
    have h1 := vecNorm_sq ψ
    rw [hψ, Complex.one_re] at h1
    exact (pow_eq_one_iff_of_nonneg (Joincore.vecNorm_nonneg ψ) two_ne_zero).mp h1
  rw [hw]
  refine (Joincore.vecNorm_add_le _ _).trans (add_le_add ((Joincore.vecNorm_add_le _ _).trans (add_le_add ?_ ?_)) le_rfl)
  · rw [Joincore.vecNorm_smul, Complex.norm_real, Real.norm_eq_abs, abs_neg]
  · refine (hF' _).trans (le_of_eq ?_)
    rw [vecNorm_vecTensor, hψ1, one_mul]

end UniqueGroundState1DSpectralGap
