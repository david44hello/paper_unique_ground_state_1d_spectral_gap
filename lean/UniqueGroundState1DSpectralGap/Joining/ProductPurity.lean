-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import UniqueGroundState1DSpectralGap.Joining.ProductState
public import UniqueGroundState1DSpectralGap.Proofs.Sec7_UCPAdmissibility

@[expose] public section

namespace UniqueGroundState1DSpectralGap

open scoped BigOperators Matrix ComplexOrder Kronecker
open Filter Topology

/-! # Purity of `ω ⊗ ω` -/

namespace Joinoperator

section
variable {d : ℕ}

theorem fits_of_le {K : ℕ} {a : ℤ} {m : ℕ} (h : a.natAbs + m ≤ K) : Fits K a m := by
  constructor <;> omega

/-- A positive linear functional on the local operators of two lines, dominated by a multiple of `ω ⊗ ω`. -/
structure Dominated (ω : InfiniteLineState d) (c : ℝ) (m : ∀ K : ℕ, TwoCopyObs d (2 * K + 1) →ₗ[ℂ] ℂ) : Prop where
  embed : ∀ (K j : ℕ) (Y : TwoCopyObs d (2 * K + 1)),
    m (K + j) (embedTwoCopySub j (by omega : j + (2 * K + 1) ≤ 2 * (K + j) + 1) Y) = m K Y
  star : ∀ K Y, m K Yᴴ = star (m K Y)
  pos : ∀ K (Y : TwoCopyObs d (2 * K + 1)), 0 ≤ (m K (Yᴴ * Y)).re
  le : ∀ K (Y : TwoCopyObs d (2 * K + 1)), (m K (Yᴴ * Y)).re ≤ c * (prodState ω K (Yᴴ * Y)).re

namespace Dominated
variable {ω : InfiniteLineState d} {c : ℝ} {m : ∀ K : ℕ, TwoCopyObs d (2 * K + 1) →ₗ[ℂ] ℂ}

theorem embed' (h : Dominated ω c m) {K N j : ℕ} (hN : N = K + j) (hj : j + (2 * K + 1) ≤ 2 * N + 1)
    (Y : TwoCopyObs d (2 * K + 1)) : m N (embedTwoCopySub j hj Y) = m K Y := by
  subst hN; exact h.embed K j Y

theorem one (h : Dominated ω c m) (K : ℕ) : m K 1 = m 0 1 := by
  rw [← h.embed' (Nat.zero_add K).symm (by omega) 1, embed_one]

theorem posSemidef (h : Dominated ω c m) {K : ℕ} {Y : TwoCopyObs d (2 * K + 1)} (hY : Y.PosSemidef) :
    (m K Y).im = 0 ∧ 0 ≤ (m K Y).re ∧ (m K Y).re ≤ c * (prodState ω K Y).re := by
  obtain ⟨B, rfl⟩ := exists_eq_conjTranspose_mul_self hY
  refine ⟨?_, h.pos K B, h.le K B⟩
  have h1 := h.star K (Bᴴ * B)
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose] at h1
  have h2 := congrArg Complex.im h1
  simp only [Complex.star_def, Complex.conj_im] at h2
  linarith

/-- The functional on a product of two operators of arbitrary windows. -/
noncomputable def pair (m : ∀ K : ℕ, TwoCopyObs d (2 * K + 1) →ₗ[ℂ] ℂ) (a₁ : ℤ) (m₁ : ℕ) (a₂ : ℤ) (m₂ : ℕ)
    (A : LocalObs d m₁) (B : LocalObs d m₂) : ℂ :=
  m (a₁.natAbs + m₁ + (a₂.natAbs + m₂))
    (tensorTwoCopy (place _ a₁ m₁ (fits_of_le (by omega)) A)
      (place _ a₂ m₂ (fits_of_le (by omega)) B))

theorem pair_eq (h : Dominated ω c m) {K : ℕ} {a₁ : ℤ} {m₁ : ℕ} {a₂ : ℤ} {m₂ : ℕ} (h₁ : Fits K a₁ m₁)
    (h₂ : Fits K a₂ m₂) (A : LocalObs d m₁) (B : LocalObs d m₂) :
    pair m a₁ m₁ a₂ m₂ A B = m K (tensorTwoCopy (place K a₁ m₁ h₁ A) (place K a₂ m₂ h₂ B)) := by
  have key : ∀ (K N j : ℕ) (_ : N = K + j) (h₁ : Fits K a₁ m₁) (h₂ : Fits K a₂ m₂) (h₁' : Fits N a₁ m₁)
      (h₂' : Fits N a₂ m₂), m N (tensorTwoCopy (place N a₁ m₁ h₁' A) (place N a₂ m₂ h₂' B)) =
        m K (tensorTwoCopy (place K a₁ m₁ h₁ A) (place K a₂ m₂ h₂ B)) := by
    intro K N j hN h₁ h₂ h₁' h₂'
    subst hN
    rw [← h.embed K j, embedTwoCopySub_tensorTwoCopy, place_embed h₁ j h₁', place_embed h₂ j h₂']
  have hf₁ : Fits (K + (a₁.natAbs + m₁ + (a₂.natAbs + m₂))) a₁ m₁ := fits_of_le (by omega)
  have hf₂ : Fits (K + (a₁.natAbs + m₁ + (a₂.natAbs + m₂))) a₂ m₂ := fits_of_le (by omega)
  rw [← key K _ _ rfl h₁ h₂ hf₁ hf₂]
  exact (key _ _ K (Nat.add_comm _ _) _ _ hf₁ hf₂).symm

/-- The pair functional as a two-copy state. -/
noncomputable def lineState (h : Dominated ω c m) : TwoCopyLineState d where
  eval := pair m
  map_add_left _ _ _ _ A₁ A₂ B := by
    simp only [pair, place, embedSubinterval_add, tensor_add_left, map_add]
  map_smul_left _ _ _ _ z A B := by
    simp only [pair, place, embedSubinterval_smul, tensor_smul_left, map_smul, smul_eq_mul]
  map_add_right _ _ _ _ A B₁ B₂ := by
    simp only [pair, place, embedSubinterval_add, tensor_add_right, map_add]
  map_smul_right _ _ _ _ z A B := by
    simp only [pair, place, embedSubinterval_smul, tensor_smul_right, map_smul, smul_eq_mul]
  map_conjTranspose _ _ _ _ A B := by
    simp only [pair, place, ← embedSubinterval_conjTranspose, ← tensor_conjTranspose, h.star]
  map_pos a₁ m₁ a₂ m₂ A B hA hB := by
    have h1 := h.posSemidef (K := a₁.natAbs + m₁ + (a₂.natAbs + m₂))
      (tensorTwoCopy_posSemidef (place_posSemidef (a := a₁) (fits_of_le (by omega)) hA)
        (place_posSemidef (a := a₂) (fits_of_le (by omega)) hB))
    exact ⟨h1.1, h1.2.1⟩
  map_shiftEmbed_left a₁ l₁ m₁ r₁ a₂ m₂ A B := by
    have hf : Fits (a₁.natAbs + 2 * l₁ + m₁ + r₁ + a₂.natAbs + m₂) (a₁ - l₁) (l₁ + m₁ + r₁) := fits_of_le (by omega)
    have hf₁ : Fits (a₁.natAbs + 2 * l₁ + m₁ + r₁ + a₂.natAbs + m₂) a₁ m₁ := fits_of_le (by omega)
    have hf₂ : Fits (a₁.natAbs + 2 * l₁ + m₁ + r₁ + a₂.natAbs + m₂) a₂ m₂ := fits_of_le (by omega)
    rw [h.pair_eq hf hf₂, h.pair_eq hf₁ hf₂, place_shift hf hf₁]
  map_shiftEmbed_right a₁ m₁ a₂ l₂ m₂ r₂ A B := by
    have hf : Fits (a₁.natAbs + m₁ + 2 * l₂ + r₂ + a₂.natAbs + m₂) (a₂ - l₂) (l₂ + m₂ + r₂) := fits_of_le (by omega)
    have hf₁ : Fits (a₁.natAbs + m₁ + 2 * l₂ + r₂ + a₂.natAbs + m₂) a₁ m₁ := fits_of_le (by omega)
    have hf₂ : Fits (a₁.natAbs + m₁ + 2 * l₂ + r₂ + a₂.natAbs + m₂) a₂ m₂ := fits_of_le (by omega)
    rw [h.pair_eq hf₁ hf, h.pair_eq hf₁ hf₂, place_shift hf hf₂]

/-- The first marginal of a normalized dominated functional. -/
noncomputable def left (h : Dominated ω c m) (h1 : m 0 1 = 1) : InfiniteLineState d where
  eval a₁ m₁ A := h.lineState.eval a₁ m₁ 0 0 A 1
  map_add _ _ _ _ := h.lineState.map_add_left _ _ _ _ _ _ _
  map_smul _ _ _ _ := h.lineState.map_smul_left _ _ _ _ _ _ _
  map_one a₁ m₁ := by
    change pair m _ _ _ _ _ _ = 1
    rw [pair, place_one, place_one, tensor_one, h.one, h1]
  map_conjTranspose a₁ m₁ X := by
    have := h.lineState.map_conjTranspose a₁ m₁ 0 0 X 1
    rwa [Matrix.conjTranspose_one] at this
  map_pos _ _ X := h.lineState.map_pos _ _ _ _ _ _ (Matrix.posSemidef_conjTranspose_mul_self X) Matrix.PosSemidef.one
  map_shiftEmbed _ _ _ _ _ := h.lineState.map_shiftEmbed_left _ _ _ _ _ _ _ _

/-- The second marginal of a normalized dominated functional. -/
noncomputable def right (h : Dominated ω c m) (h1 : m 0 1 = 1) : InfiniteLineState d where
  eval a₁ m₁ A := h.lineState.eval 0 0 a₁ m₁ 1 A
  map_add _ _ _ _ := h.lineState.map_add_right _ _ _ _ _ _ _
  map_smul _ _ _ _ := h.lineState.map_smul_right _ _ _ _ _ _ _
  map_one a₁ m₁ := by
    change pair m _ _ _ _ _ _ = 1
    rw [pair, place_one, place_one, tensor_one, h.one, h1]
  map_conjTranspose a₁ m₁ X := by
    have := h.lineState.map_conjTranspose 0 0 a₁ m₁ 1 X
    rwa [Matrix.conjTranspose_one] at this
  map_pos _ _ X := h.lineState.map_pos _ _ _ _ _ _ Matrix.PosSemidef.one (Matrix.posSemidef_conjTranspose_mul_self X)
  map_shiftEmbed _ _ _ _ _ := h.lineState.map_shiftEmbed_right _ _ _ _ _ _ _ _

theorem eq_of_one (hpure : IsPureLineState ω) (h : Dominated ω c m) (hc : 0 < c) (h1 : m 0 1 = 1) (K : ℕ)
    (Y : TwoCopyObs d (2 * K + 1)) : m K Y = prodState ω K Y := by
  have hL : h.left h1 = ω := by
    refine hpure _ c hc (fun a₁ m₁ A hA => ?_)
    have hp := (h.posSemidef (tensorTwoCopy_posSemidef (place_posSemidef (K := a₁.natAbs + m₁ + ((0 : ℤ).natAbs + 0))
      (a := a₁) (fits_of_le (by omega)) hA) Matrix.PosSemidef.one)).2.2
    rw [prodState_apply, eval_prodDensity_tensor, eval_place, ω.map_one, mul_one] at hp
    change (pair m a₁ m₁ 0 0 A 1).re ≤ _
    rw [pair, place_one]
    exact hp
  have hR : h.right h1 = ω := by
    refine hpure _ c hc (fun a₁ m₁ A hA => ?_)
    have hp := (h.posSemidef (tensorTwoCopy_posSemidef Matrix.PosSemidef.one
      (place_posSemidef (K := (0 : ℤ).natAbs + 0 + (a₁.natAbs + m₁))
      (a := a₁) (fits_of_le (by omega)) hA))).2.2
    rw [prodState_apply, eval_prodDensity_tensor, eval_place, ω.map_one, one_mul] at hp
    change (pair m 0 0 a₁ m₁ 1 A).re ≤ _
    rw [pair, place_one]
    exact hp
  have hone : ∀ a₁ m₁ a₂ m₂ (A : LocalObs d m₁), pair m a₁ m₁ a₂ m₂ A 1 = pair m a₁ m₁ 0 0 A 1 := by
    intro a₁ m₁ a₂ m₂ A
    have hf : Fits (a₁.natAbs + m₁ + (a₂.natAbs + m₂)) a₁ m₁ := fits_of_le (by omega)
    have hf₂ : Fits (a₁.natAbs + m₁ + (a₂.natAbs + m₂)) a₂ m₂ := fits_of_le (by omega)
    have hf₀ : Fits (a₁.natAbs + m₁ + (a₂.natAbs + m₂)) 0 0 := fits_of_le (by omega)
    rw [h.pair_eq hf hf₂, h.pair_eq hf hf₀, place_one, place_one]
  have hone' : ∀ a₁ m₁ a₂ m₂ (A : LocalObs d m₂), pair m a₁ m₁ a₂ m₂ 1 A = pair m 0 0 a₂ m₂ 1 A := by
    intro a₁ m₁ a₂ m₂ A
    have hf : Fits (a₁.natAbs + m₁ + (a₂.natAbs + m₂)) a₁ m₁ := fits_of_le (by omega)
    have hf₂ : Fits (a₁.natAbs + m₁ + (a₂.natAbs + m₂)) a₂ m₂ := fits_of_le (by omega)
    have hf₀ : Fits (a₁.natAbs + m₁ + (a₂.natAbs + m₂)) 0 0 := fits_of_le (by omega)
    rw [h.pair_eq hf hf₂, h.pair_eq hf₀ hf₂, place_one, place_one]
  have hprod := pure_product_factorization hpure h.lineState
    (fun a₁ m₁ a₂ m₂ A => (hone a₁ m₁ a₂ m₂ A).trans (congrArg (fun s : InfiniteLineState d => s.eval a₁ m₁ A) hL))
    (fun a₁ m₁ a₂ m₂ A => (hone' a₁ m₁ a₂ m₂ A).trans (congrArg (fun s : InfiniteLineState d => s.eval a₂ m₂ A) hR))
  refine linearMap_ext_tensor (fun A B => ?_) Y
  have hf : Fits K (-(K : ℤ)) (2 * K + 1) := by constructor <;> omega
  have hplace : ∀ A : LocalObs d (2 * K + 1), place K (-(K : ℤ)) (2 * K + 1) hf A = A := by
    intro A
    ext σ τ
    have h0 : (-(K : ℤ) + K).toNat = 0 := by omega
    unfold place
    rw [embedSubinterval_congr h0 _ (by omega)]
    unfold embedSubinterval
    rw [ite_eq_left (fun k hk => by have := k.isLt; omega)]
    congr 1 <;> funext j <;> congr 1 <;> exact Fin.ext (Nat.zero_add _)
  have h2 := hprod (-(K : ℤ)) (2 * K + 1) (-(K : ℤ)) (2 * K + 1) A B
  change pair m _ _ _ _ A B = _ at h2
  rw [h.pair_eq hf hf, hplace, hplace] at h2
  rw [h2, prodState_apply, eval_prodDensity_tensor]

/-- **Purity of `ω ⊗ ω`.** A positive functional that is dominated by a multiple of `ω ⊗ ω` is a multiple of `ω ⊗ ω`. -/
theorem eq_smul (hpure : IsPureLineState ω) (h : Dominated ω c m) (hc : 0 ≤ c) (K : ℕ)
    (Y : TwoCopyObs d (2 * K + 1)) : m K Y = m 0 1 * prodState ω K Y := by
  have h1 := h.posSemidef (K := 0) Matrix.PosSemidef.one
  set M : ℝ := (m 0 1).re with hM
  have hm : m 0 1 = (M : ℂ) := Complex.ext rfl (by simpa using h1.1)
  have hM1 : 0 < M + 1 := by linarith [h1.2.1]
  have hne : ((M + 1 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hM1.ne'
  let m' : ∀ K : ℕ, TwoCopyObs d (2 * K + 1) →ₗ[ℂ] ℂ := fun K => (((M + 1)⁻¹ : ℝ) : ℂ) • (m K + prodState ω K)
  have hm' : ∀ K Y, m' K Y = (((M + 1)⁻¹ : ℝ) : ℂ) * (m K Y + prodState ω K Y) := fun _ _ => rfl
  have hre : ∀ K Y, (m' K Y).re = (M + 1)⁻¹ * ((m K Y).re + (prodState ω K Y).re) := fun K Y => by
    rw [hm', Complex.re_ofReal_mul, Complex.add_re]
  have hinv : 0 < (M + 1)⁻¹ := inv_pos.mpr hM1
  have hd : Dominated ω ((M + 1)⁻¹ * (c + 1)) m' :=
    { embed := fun K j Y => by rw [hm', hm', h.embed, prodState_embed]
      star := fun K Y => by
        rw [hm', hm', h.star, prodState_star, star_mul', star_add, Complex.star_def, Complex.conj_ofReal]
      pos := fun K Y => by
        rw [hre]; exact mul_nonneg hinv.le (add_nonneg (h.pos K Y) (prodState_pos ω K Y))
      le := fun K Y => by
        rw [hre, mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ hinv.le
        linarith [h.le K Y] }
  have h2 := hd.eq_of_one hpure (mul_pos hinv (by linarith)) (by
    rw [hm', prodState_one, hm]
    push_cast at hne ⊢
    exact inv_mul_cancel₀ hne) K Y
  rw [hm', Complex.ofReal_inv, inv_mul_eq_iff_eq_mul₀ hne] at h2
  rw [hm]
  push_cast at h2
  linear_combination h2

end Dominated
end

end Joinoperator
end UniqueGroundState1DSpectralGap
