-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import UniqueGroundState1DSpectralGap.Proofs.RCF_Suite

@[expose] public section

namespace UniqueGroundState1DSpectralGap

open scoped BigOperators Matrix ComplexOrder

/-! ## Section 7: Lower-threshold bounds
This file proves matrix identities, conditional norm bounds, and finite ring and swap identities.
Main results: `inner_rep_eq_stateTensorChoi`, `norm_sq_rep_col_eq`,
`forward_norm_BWv_bounds_of_hilbert_intertwining`,
and `reverse_shift_lower_bound_of_admissibleEta`. -/

/-! ### Part 1: Elementary-Tensor Expansion & Exact Operator-to-Matrix Identities -/

private theorem inner_self_re_eq_norm_sq_sec7 {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] (x : H) :
    (inner ℂ x x).re = ‖x‖ ^ 2 := by
  rw [inner_self_eq_norm_sq_to_K]
  change ((‖x‖ : ℂ) ^ 2).re = ‖x‖ ^ 2
  rw [← Complex.ofReal_pow, Complex.ofReal_re]

private theorem densityEval_single_sec7 {d len : ℕ} (α : LocalObs d len)
    (σ τ : Fin len → Fin d) :
    densityEval α (Matrix.single σ τ 1) = α τ σ := by
  unfold densityEval Matrix.trace
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.single_apply]
  rw [Finset.sum_eq_single τ]
  · rw [Finset.sum_eq_single σ]
    · simp
    · intro x _ hx; simp [hx.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro x _ hx; exact Finset.sum_eq_zero (fun _ _ => by simp [hx.symm])
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Any two-copy observable `Y : TwoCopyObs d len` decomposes as a finite linear combination of
elementary tensor products `tensorTwoCopy (Matrix.single σ₁ τ₁ 1) (Matrix.single σ₂ τ₂ 1)`. -/
theorem twoCopyObs_eq_sum_single_tensor {d len : ℕ} (Y : TwoCopyObs d len) :
    Y = ∑ σ₁ : Fin len → Fin d, ∑ τ₁ : Fin len → Fin d,
        ∑ σ₂ : Fin len → Fin d, ∑ τ₂ : Fin len → Fin d,
          Y (σ₁, σ₂) (τ₁, τ₂) •
            tensorTwoCopy (Matrix.single σ₁ τ₁ (1 : ℂ)) (Matrix.single σ₂ τ₂ (1 : ℂ)) := by
  ext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, tensorTwoCopy, Matrix.single_apply]
  rw [Finset.sum_eq_single a₁]
  · rw [Finset.sum_eq_single b₁]
    · rw [Finset.sum_eq_single a₂]
      · rw [Finset.sum_eq_single b₂]
        · simp
        · intro τ₂ _ h; simp [h]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro σ₂ _ h
        exact Finset.sum_eq_zero (fun _ _ => by simp [h])
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro τ₁ _ h
      exact Finset.sum_eq_zero (fun _ _ => Finset.sum_eq_zero (fun _ _ => by simp [h]))
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro σ₁ _ h
    exact Finset.sum_eq_zero (fun _ _ => Finset.sum_eq_zero (fun _ _ =>
      Finset.sum_eq_zero (fun _ _ => by simp [h])))
  · intro h; exact absurd (Finset.mem_univ _) h

/-- **Exact Operator-to-Matrix Identity `J₀* Y J₀ = (α ⊗ ν)(Y)` (Section 7):**
On any complex pre-Hilbert space `H` (no completeness required), if a linear representation
`π₂ : TwoCopyObs d len →ₗ[ℂ] (H →ₗ[ℂ] H)` and two columns `J₀ : Fin 2 → H` agree with `α ⊗ ν`
on elementary tensors `tensorTwoCopy P Q`, then for every `Y : TwoCopyObs d len` and `i j : Fin 2`:
```
  ⟪J₀ i, π₂ Y (J₀ j)⟫_ℂ = stateTensorChoi α (twoVecCompressionChoi off hbound ψ) Y i j.
``` -/
theorem inner_rep_eq_stateTensorChoi {d len n : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (off : ℕ) (hbound : off + len ≤ n)
    (α : LocalObs d len) (ψ : Fin 2 → (Fin n → Fin d) → ℂ)
    (J₀ : Fin 2 → H) (π₂ : TwoCopyObs d len →ₗ[ℂ] (H →ₗ[ℂ] H))
    (hπ_tensor : ∀ (P Q : LocalObs d len) (i j : Fin 2),
      inner ℂ (J₀ i) (π₂ (tensorTwoCopy P Q) (J₀ j)) =
        densityEval α P * (star (ψ i) ⬝ᵥ (embedRingWindow off hbound Q *ᵥ ψ j)))
    (Y : TwoCopyObs d len) (i j : Fin 2) :
    inner ℂ (J₀ i) (π₂ Y (J₀ j)) =
      stateTensorChoi α (twoVecCompressionChoi off hbound ψ) Y i j := by
  conv_lhs => rw [twoCopyObs_eq_sum_single_tensor Y]
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply,
    inner_sum, inner_smul_right]
  rw [stateTensorChoi_expand_applyUCPChoi]
  refine Finset.sum_congr rfl (fun σ₁ _ => Finset.sum_congr rfl (fun τ₁ _ =>
    Finset.sum_congr rfl (fun σ₂ _ => Finset.sum_congr rfl (fun τ₂ _ => ?_))))
  rw [hπ_tensor, densityEval_single_sec7,
    ← applyUCPChoi_twoVecCompressionChoi off hbound ψ (Matrix.single σ₂ τ₂ 1) i j]
  ring

/-- **Exact Gram / Residual Quadratic-Form Identity on any Complex Pre-Hilbert Space:** -/
theorem norm_sq_rep_col_eq {d len n : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (off : ℕ) (hbound : off + len ≤ n)
    (α : LocalObs d len) (ψ : Fin 2 → (Fin n → Fin d) → ℂ)
    (J₀ : Fin 2 → H) (π₂ : TwoCopyObs d len →ₗ[ℂ] (H →ₗ[ℂ] H))
    (hπ_mul : ∀ (A B : TwoCopyObs d len) (x : H), π₂ (A * B) x = π₂ A (π₂ B x))
    (hπ_adj : ∀ (A : TwoCopyObs d len) (x y : H), inner ℂ x (π₂ Aᴴ y) = inner ℂ (π₂ A x) y)
    (hπ_tensor : ∀ (P Q : LocalObs d len) (i j : Fin 2),
      inner ℂ (J₀ i) (π₂ (tensorTwoCopy P Q) (J₀ j)) =
        densityEval α P * (star (ψ i) ⬝ᵥ (embedRingWindow off hbound Q *ᵥ ψ j)))
    (Y : TwoCopyObs d len) :
    let C_ν := twoVecCompressionChoi off hbound ψ
    let M := stateTensorChoi α C_ν (Yᴴ * Y)
    (∀ v : Fin 2 → ℂ, ‖∑ j : Fin 2, v j • π₂ Y (J₀ j)‖ ^ 2 = (star v ⬝ᵥ (M *ᵥ v)).re) ∧
    (‖π₂ Y (J₀ 1)‖ = Real.sqrt (M 1 1).re) := by
  intro C_ν M
  have hquad : ∀ v : Fin 2 → ℂ,
      ‖∑ j : Fin 2, v j • π₂ Y (J₀ j)‖ ^ 2 = (star v ⬝ᵥ (M *ᵥ v)).re := by
    intro v
    have hinner :
        inner ℂ (∑ i : Fin 2, v i • π₂ Y (J₀ i)) (∑ j : Fin 2, v j • π₂ Y (J₀ j)) =
        star v ⬝ᵥ (M *ᵥ v) := by
      rw [sum_inner]
      simp only [inner_sum, inner_smul_left, inner_smul_right, dotProduct, Matrix.mulVec,
        Pi.star_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
      have h1 : inner ℂ (π₂ Y (J₀ i)) (π₂ Y (J₀ j)) = M i j := by
        rw [← hπ_adj Y (J₀ i) (π₂ Y (J₀ j)), ← hπ_mul Yᴴ Y (J₀ j)]
        exact inner_rep_eq_stateTensorChoi off hbound α ψ J₀ π₂ hπ_tensor (Yᴴ * Y) i j
      rw [h1, Complex.star_def]
      ring
    have hre := congrArg Complex.re hinner
    rw [inner_self_re_eq_norm_sq_sec7] at hre
    exact hre
  refine ⟨hquad, ?_⟩
  have h1 := hquad (Pi.single 1 1)
  have hsum1 : (∑ j : Fin 2, (Pi.single (M := fun _ : Fin 2 => ℂ) 1 1) j • π₂ Y (J₀ j)) = π₂ Y (J₀ 1) := by
    rw [Finset.sum_eq_single 1]
    · simp
    · intro j _ hj; simp [hj]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hdot1 : star (Pi.single (M := fun _ : Fin 2 => ℂ) 1 1) ⬝ᵥ (M *ᵥ Pi.single 1 1) = M 1 1 := by
    simp [dotProduct, Matrix.mulVec, Pi.single_apply]
  rw [hsum1, hdot1] at h1
  rw [← Real.sqrt_sq (norm_nonneg (π₂ Y (J₀ 1))), h1]

/-! ### Part 2: Forward 2-Column Soundness & Reverse-Shift Lower Bound for Domain Maps `Dom →ₗ[ℂ] H` -/

/-- Given any vector `Φ` and any two vectors `w 0, w 1` in a complex pre-Hilbert space `H`,
there exists a unit vector `v : Fin 2 → ℂ` (`star v ⬝ᵥ v = 1`) such that
`⟪Φ, ∑ j : Fin 2, v j • w j⟫_ℂ = 0`. -/
theorem exists_unit_vec_orth_in_C2 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (Φ : H) (w : Fin 2 → H) :
    ∃ v : Fin 2 → ℂ, star v ⬝ᵥ v = 1 ∧ inner ℂ Φ (∑ j : Fin 2, v j • w j) = 0 := by
  let c₀ : ℂ := inner ℂ Φ (w 0)
  let c₁ : ℂ := inner ℂ Φ (w 1)
  by_cases hc₀ : c₀ = 0
  · refine ⟨Pi.single 0 1, ?_, ?_⟩
    · simp [dotProduct, Pi.single_apply]
    · simp [Pi.single_apply, c₀, hc₀]
  · let r : ℝ := Real.sqrt (‖c₁‖ ^ 2 + ‖c₀‖ ^ 2)
    have hsum_pos : 0 < ‖c₁‖ ^ 2 + ‖c₀‖ ^ 2 := by
      have hc0_pos : 0 < ‖c₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hc₀)
      linarith [sq_nonneg ‖c₁‖]
    have hr_pos : 0 < r := Real.sqrt_pos.mpr hsum_pos
    have hr_sq : r ^ 2 = ‖c₁‖ ^ 2 + ‖c₀‖ ^ 2 := Real.sq_sqrt (le_of_lt hsum_pos)
    let v : Fin 2 → ℂ := fun i => if i = 0 then ((r⁻¹ : ℝ) : ℂ) * c₁ else -(((r⁻¹ : ℝ) : ℂ) * c₀)
    refine ⟨v, ?_, ?_⟩
    · simp only [dotProduct, Fin.sum_univ_two, Pi.star_apply, v, ↓reduceIte,
        show (1 : Fin 2) ≠ 0 by decide, Complex.star_def, map_neg, map_mul, Complex.conj_ofReal]
      have h0 : ((r⁻¹ : ℝ) : ℂ) * (starRingEnd ℂ) c₁ * (((r⁻¹ : ℝ) : ℂ) * c₁) =
          (((r⁻¹ : ℝ) ^ 2 * ‖c₁‖ ^ 2 : ℝ) : ℂ) := by
        have hm : ((r⁻¹ : ℝ) : ℂ) * (starRingEnd ℂ) c₁ * (((r⁻¹ : ℝ) : ℂ) * c₁) =
            (((r⁻¹ : ℝ) : ℂ) ^ 2) * ((starRingEnd ℂ) c₁ * c₁) := by ring
        rw [hm, Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_mul]
      have h1 : -(((r⁻¹ : ℝ) : ℂ) * (starRingEnd ℂ) c₀) * -(((r⁻¹ : ℝ) : ℂ) * c₀) =
          (((r⁻¹ : ℝ) ^ 2 * ‖c₀‖ ^ 2 : ℝ) : ℂ) := by
        have hm : -(((r⁻¹ : ℝ) : ℂ) * (starRingEnd ℂ) c₀) * -(((r⁻¹ : ℝ) : ℂ) * c₀) =
            (((r⁻¹ : ℝ) : ℂ) ^ 2) * ((starRingEnd ℂ) c₀ * c₀) := by ring
        rw [hm, Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_mul]
      rw [h0, h1, ← Complex.ofReal_add]
      have hval : (r⁻¹ : ℝ) ^ 2 * ‖c₁‖ ^ 2 + (r⁻¹ : ℝ) ^ 2 * ‖c₀‖ ^ 2 = 1 := by
        have hr_ne : r ≠ 0 := ne_of_gt hr_pos
        calc (r⁻¹ : ℝ) ^ 2 * ‖c₁‖ ^ 2 + (r⁻¹ : ℝ) ^ 2 * ‖c₀‖ ^ 2
            = (r ^ 2)⁻¹ * (‖c₁‖ ^ 2 + ‖c₀‖ ^ 2) := by rw [inv_pow]; ring
          _ = (r ^ 2)⁻¹ * r ^ 2 := by rw [hr_sq]
          _ = 1 := inv_mul_cancel₀ (pow_ne_zero 2 hr_ne)
      rw [hval, Complex.ofReal_one]
    · simp only [Fin.sum_univ_two, inner_add_right, inner_smul_right, v, ↓reduceIte,
        show (1 : Fin 2) ≠ 0 by decide]
      change ((r⁻¹ : ℝ) : ℂ) * c₁ * c₀ + -(((r⁻¹ : ℝ) : ℂ) * c₀) * c₁ = 0
      ring

/-- **Forward 2-Column Soundness Inequality (`forward_norm_BWv_bounds_of_hilbert_intertwining`):**
Given `hdom0`, `hdom1`, subspace closure of `Dom : Submodule ℂ H` yields
`Wv := ∑ j : Fin 2, v j • π₂ Xe (J₀ j) ∈ Dom`; together with unit `v` (`hv`), representation and
tensor laws (`hπ_mul`, `hπ_adj`, `hπ_tensor`), positivity/nonnegativity (`ha`, `hc`, `he`,
`hγ : 0 ≤ γ_ring`), the three strict `PosDef` matrix bounds (`hXX_lo`, `hXX_up`, `hZZ_up`), and
both column equations (`hB0`, `hB1`), proves `a < ‖Wv‖ ∧ ‖B_op ⟨Wv, hWv_dom⟩‖ < c * γ_ring + e`. -/
theorem forward_norm_BWv_bounds_of_hilbert_intertwining {d len n : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (off : ℕ) (hbound : off + len ≤ n)
    (α : LocalObs d len) (ψ : Fin 2 → (Fin n → Fin d) → ℂ)
    (J₀ : Fin 2 → H) (π₂ : TwoCopyObs d len →ₗ[ℂ] (H →ₗ[ℂ] H))
    (hπ_mul : ∀ (A B : TwoCopyObs d len) (x : H), π₂ (A * B) x = π₂ A (π₂ B x))
    (hπ_adj : ∀ (A : TwoCopyObs d len) (x y : H), inner ℂ x (π₂ Aᴴ y) = inner ℂ (π₂ A x) y)
    (hπ_tensor : ∀ (P Q : LocalObs d len) (i j : Fin 2),
      inner ℂ (J₀ i) (π₂ (tensorTwoCopy P Q) (J₀ j)) =
        densityEval α P * (star (ψ i) ⬝ᵥ (embedRingWindow off hbound Q *ᵥ ψ j)))
    (Xe Z : TwoCopyObs d len)
    {a c e γ_ring : ℝ} (ha : 0 < a) (hc : 0 < c) (he : 0 < e) (hγ : 0 ≤ γ_ring)
    (hXX_lo : (stateTensorChoi α (twoVecCompressionChoi off hbound ψ) (Xeᴴ * Xe) -
      ((a ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)).PosDef)
    (hXX_up : (((c ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
      stateTensorChoi α (twoVecCompressionChoi off hbound ψ) (Xeᴴ * Xe)).PosDef)
    (hZZ_up : (((e ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
      stateTensorChoi α (twoVecCompressionChoi off hbound ψ) (Zᴴ * Z)).PosDef)
    (Dom : Submodule ℂ H) (B_op : Dom →ₗ[ℂ] H)
    (hdom0 : π₂ Xe (J₀ 0) ∈ Dom) (hdom1 : π₂ Xe (J₀ 1) ∈ Dom)
    (hB0 : B_op ⟨π₂ Xe (J₀ 0), hdom0⟩ = π₂ Z (J₀ 0))
    (hB1 : B_op ⟨π₂ Xe (J₀ 1), hdom1⟩ = (γ_ring : ℂ) • π₂ Xe (J₀ 1) + π₂ Z (J₀ 1))
    {v : Fin 2 → ℂ} (hv : star v ⬝ᵥ v = 1) :
    let Wv : H := ∑ j : Fin 2, v j • π₂ Xe (J₀ j)
    ∃ hWv_dom : Wv ∈ Dom, a < ‖Wv‖ ∧ ‖B_op ⟨Wv, hWv_dom⟩‖ < c * γ_ring + e := by
  intro Wv
  have hWv_dom : Wv ∈ Dom := by
    dsimp only [Wv]
    rw [Fin.sum_univ_two]
    exact Dom.add_mem (Dom.smul_mem (v 0) hdom0) (Dom.smul_mem (v 1) hdom1)
  refine ⟨hWv_dom, ?_⟩
  let C_ν := twoVecCompressionChoi off hbound ψ
  let MXX := stateTensorChoi α C_ν (Xeᴴ * Xe)
  let MZZ := stateTensorChoi α C_ν (Zᴴ * Z)
  obtain ⟨hX_quad, hX_col1⟩ := norm_sq_rep_col_eq off hbound α ψ J₀ π₂ hπ_mul hπ_adj hπ_tensor Xe
  obtain ⟨hZ_quad, _⟩ := norm_sq_rep_col_eq off hbound α ψ J₀ π₂ hπ_mul hπ_adj hπ_tensor Z
  have hv_ne : v ≠ 0 := fun h0 => by rw [h0] at hv; simp at hv
  have ha_lt : a < ‖Wv‖ := by
    have hpos := (Matrix.posDef_iff_dotProduct_mulVec.mp hXX_lo).2 hv_ne
    rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_smul, hv, smul_eq_mul, mul_one, Complex.lt_def] at hpos
    simp only [Complex.zero_re, Complex.sub_re, Complex.ofReal_re] at hpos
    have hsq : a ^ 2 < ‖Wv‖ ^ 2 := by
      have hq := hX_quad v
      dsimp only [Wv, MXX, C_ν] at hq hpos ⊢
      linarith
    have hlt_abs : a < |‖Wv‖| := by
      have h := Real.sqrt_lt_sqrt (sq_nonneg a) hsq
      rw [Real.sqrt_sq (le_of_lt ha), Real.sqrt_sq_eq_abs] at h
      exact h
    rwa [abs_of_nonneg (norm_nonneg _)] at hlt_abs
  have hWv_sub : (⟨Wv, hWv_dom⟩ : Dom) =
      v 0 • (⟨π₂ Xe (J₀ 0), hdom0⟩ : Dom) + v 1 • (⟨π₂ Xe (J₀ 1), hdom1⟩ : Dom) := by
    apply Subtype.ext
    change ∑ j : Fin 2, v j • π₂ Xe (J₀ j) = v 0 • π₂ Xe (J₀ 0) + v 1 • π₂ Xe (J₀ 1)
    exact Fin.sum_univ_two _
  have hBWv_eq : B_op ⟨Wv, hWv_dom⟩ =
      ((γ_ring : ℂ) * v 1) • π₂ Xe (J₀ 1) + ∑ j : Fin 2, v j • π₂ Z (J₀ j) := by
    rw [hWv_sub, map_add, map_smul, map_smul, hB0, hB1, Fin.sum_univ_two, smul_add, smul_smul,
      mul_comm (v 1) (γ_ring : ℂ)]
    abel
  have hZ_norm : ‖∑ j : Fin 2, v j • π₂ Z (J₀ j)‖ = Real.sqrt (star v ⬝ᵥ (MZZ *ᵥ v)).re := by
    rw [← Real.sqrt_sq (norm_nonneg _), hZ_quad v]
  have hBWv_le :
      ‖B_op ⟨Wv, hWv_dom⟩‖ ≤
        γ_ring * ‖v 1‖ * Real.sqrt (MXX 1 1).re + Real.sqrt (star v ⬝ᵥ (MZZ *ᵥ v)).re := by
    rw [hBWv_eq]
    calc ‖((γ_ring : ℂ) * v 1) • π₂ Xe (J₀ 1) + ∑ j : Fin 2, v j • π₂ Z (J₀ j)‖
        ≤ ‖((γ_ring : ℂ) * v 1) • π₂ Xe (J₀ 1)‖ + ‖∑ j : Fin 2, v j • π₂ Z (J₀ j)‖ :=
          norm_add_le _ _
      _ = ‖(γ_ring : ℂ) * v 1‖ * ‖π₂ Xe (J₀ 1)‖ + ‖∑ j : Fin 2, v j • π₂ Z (J₀ j)‖ := by
          rw [norm_smul]
      _ = γ_ring * ‖v 1‖ * Real.sqrt (MXX 1 1).re + Real.sqrt (star v ⬝ᵥ (MZZ *ᵥ v)).re := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hγ, hX_col1, hZ_norm]
  have h2nd := forward_second_coord_bound hc he hγ hXX_up hZZ_up hv
  exact ⟨ha_lt, lt_of_le_of_lt hBWv_le h2nd⟩

/-- Bounds the reverse shift below by minus the error bound divided by the positive norm bound.
Uses state compatibility, nonnegativity, strict norm and error bounds, and reverse intertwining. -/
theorem reverse_shift_lower_bound_of_admissibleEta {d len : ℕ} {H_rev : Type*}
    [NormedAddCommGroup H_rev] [InnerProductSpace ℂ H_rev]
    (η : TwoCopyObs d len) (Ω_B : H_rev) (π_rev : TwoCopyObs d len →ₗ[ℂ] (H_rev →ₗ[ℂ] H_rev))
    (hπ_mul : ∀ (A B : TwoCopyObs d len) (x : H_rev), π_rev (A * B) x = π_rev A (π_rev B x))
    (hπ_adj : ∀ (A : TwoCopyObs d len) (x y : H_rev), inner ℂ x (π_rev Aᴴ y) = inner ℂ (π_rev A x) y)
    (hπ_state : ∀ Y : TwoCopyObs d len, inner ℂ Ω_B (π_rev Y Ω_B) = twoCopyEval η Y)
    (Xe Z : TwoCopyObs d len)
    {a e b : ℝ} (ha : 0 < a) (he : 0 < e)
    (ha_lt : a ^ 2 < (twoCopyEval η (Xeᴴ * Xe)).re)
    (he_lt : (twoCopyEval η (Zᴴ * Z)).re < e ^ 2)
    (Dom : Submodule ℂ H_rev) (A_op : Dom →ₗ[ℂ] H_rev)
    (hA_nn : ∀ u : Dom, 0 ≤ (inner ℂ (u : H_rev) (A_op u)).re)
    (hdom : π_rev Xe Ω_B ∈ Dom)
    (hA_inter : A_op ⟨π_rev Xe Ω_B, hdom⟩ - (b : ℂ) • π_rev Xe Ω_B = π_rev Z Ω_B) :
    -e / a ≤ b := by
  let u : H_rev := π_rev Xe Ω_B
  have hu_sq : ‖u‖ ^ 2 = (twoCopyEval η (Xeᴴ * Xe)).re := by
    have h1 : inner ℂ u u = twoCopyEval η (Xeᴴ * Xe) := by
      dsimp only [u]
      rw [← hπ_adj Xe Ω_B (π_rev Xe Ω_B), ← hπ_mul Xeᴴ Xe Ω_B, hπ_state]
    have hre := congrArg Complex.re h1
    rw [inner_self_re_eq_norm_sq_sec7] at hre
    exact hre
  have hz_sq : ‖π_rev Z Ω_B‖ ^ 2 = (twoCopyEval η (Zᴴ * Z)).re := by
    have h1 : inner ℂ (π_rev Z Ω_B) (π_rev Z Ω_B) = twoCopyEval η (Zᴴ * Z) := by
      rw [← hπ_adj Z Ω_B (π_rev Z Ω_B), ← hπ_mul Zᴴ Z Ω_B, hπ_state]
    have hre := congrArg Complex.re h1
    rw [inner_self_re_eq_norm_sq_sec7] at hre
    exact hre
  have ha_lt_u : a < ‖u‖ := by
    have h := Real.sqrt_lt_sqrt (sq_nonneg a) (hu_sq ▸ ha_lt)
    rwa [Real.sqrt_sq (le_of_lt ha), Real.sqrt_sq (norm_nonneg u)] at h
  have hz_lt_e : ‖π_rev Z Ω_B‖ < e := by
    have h := Real.sqrt_lt_sqrt (sq_nonneg ‖π_rev Z Ω_B‖) (hz_sq ▸ he_lt)
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (le_of_lt he)] at h
  by_cases hb : 0 ≤ b
  · have hneg : -e / a < 0 := div_neg_of_neg_of_pos (neg_lt_zero.mpr he) ha
    linarith
  · push Not at hb
    have hcs : (inner ℂ u (A_op ⟨u, hdom⟩ - (b : ℂ) • u)).re ≤ ‖u‖ * ‖A_op ⟨u, hdom⟩ - (b : ℂ) • u‖ := by
      calc (inner ℂ u (A_op ⟨u, hdom⟩ - (b : ℂ) • u)).re
          ≤ ‖inner ℂ u (A_op ⟨u, hdom⟩ - (b : ℂ) • u)‖ := Complex.re_le_norm _
        _ ≤ ‖u‖ * ‖A_op ⟨u, hdom⟩ - (b : ℂ) • u‖ := norm_inner_le_norm _ _
    have hexp : (inner ℂ u (A_op ⟨u, hdom⟩ - (b : ℂ) • u)).re =
        (inner ℂ u (A_op ⟨u, hdom⟩)).re - b * ‖u‖ ^ 2 := by
      rw [inner_sub_right, inner_smul_right, Complex.sub_re, Complex.re_ofReal_mul,
        inner_self_re_eq_norm_sq_sec7]
    rw [hexp, hA_inter] at hcs
    have h1 : (-b) * ‖u‖ ^ 2 ≤ ‖u‖ * ‖π_rev Z Ω_B‖ := by linarith [hA_nn ⟨u, hdom⟩]
    have hu_pos : 0 < ‖u‖ := lt_trans ha ha_lt_u
    have h2 : (-b) * ‖u‖ ≤ ‖π_rev Z Ω_B‖ := by
      have hsq : (-b) * ‖u‖ * ‖u‖ ≤ ‖π_rev Z Ω_B‖ * ‖u‖ := by nlinarith
      exact le_of_mul_le_mul_right hsq hu_pos
    have h3 : (-b) * a ≤ e := by
      have hba : (-b) * a ≤ (-b) * ‖u‖ := mul_le_mul_of_nonneg_left (le_of_lt ha_lt_u) (by linarith)
      linarith
    rw [div_le_iff₀ ha]
    linarith

/-! ### Part 4: Explicit Inserted-Ring Ambient Space + Domain Submodule & Derivations
(Section 3 & Section 7) -/

/-! #### Part 4a: Pure Finite-Dimensional Right-Half Swap, Ring Commutator, and Symmetry Invariance -/

private theorem ite_true_eq {α : Type*} {P : Prop} [Decidable P] (h : P) (a b : α) :
    (if P then a else b) = a := ite_eq_left_iff.mpr (fun hn => absurd h hn)

private theorem ite_false_eq {α : Type*} {P : Prop} [Decidable P] (h : ¬P) (a b : α) :
    (if P then a else b) = b := ite_eq_right_iff.mpr (fun hp => absurd hp h)

/-- **Pure Finite-Dimensional Ring Commutator Identity:** -/
theorem ringHamiltonian_comm_embedRingWindow (spec : SpinChainSpec)
    (m n : ℕ) (hrm : spec.r < m) (hn1 : 1 ≤ n) (hn : 16 * (m + 1) ^ 2 ≤ n)
    (g : OnSiteSymmetry spec) (Q₀ : LocalObs spec.d (2 * m + 1)) :
    let hn0 : 0 < n := Nat.lt_of_lt_of_le Nat.zero_lt_one hn1
    let len := m + (2 * m + 1) + m
    let hoff : 0 + len ≤ n := by dsimp only [len]; nlinarith
    let Q := shiftEmbed m (2 * m + 1) m Q₀
    ringHamiltonian spec n hn0 g * embedRingWindow 0 hoff Q -
      embedRingWindow 0 hoff Q * ringHamiltonian spec n hn0 g =
      embedRingWindow 0 hoff
        (meetingHamOnI spec.d spec.r m spec.hr (le_of_lt hrm) spec.p * Q -
         Q * meetingHamOnI spec.d spec.r m spec.hr (le_of_lt hrm) spec.p) := by
  intro hn0 len hoff Q
  have hQ_emb : ∀ σ τ : Fin n → Fin spec.d,
      embedRingWindow 0 hoff Q σ τ =
        if ∀ k : Fin n, (k.val < m ∨ 3 * m + 1 ≤ k.val) → σ k = τ k then
          Q₀ (fun j => σ ⟨m + j.val, by have := j.isLt; dsimp only [len] at hoff; omega⟩)
             (fun j => τ ⟨m + j.val, by have := j.isLt; dsimp only [len] at hoff; omega⟩)
        else 0 := by
    intro σ τ
    unfold embedRingWindow Q shiftEmbed
    dsimp only
    by_cases h : ∀ k : Fin n, (k.val < m ∨ 3 * m + 1 ≤ k.val) → σ k = τ k
    · have h1 : ∀ k : Fin n, (k.val < 0 ∨ 0 + len ≤ k.val) → σ k = τ k :=
        fun k hk => h k (by dsimp only [len] at hk; omega)
      have h2 : ∀ k : Fin len, (k.val < m ∨ m + (2 * m + 1) ≤ k.val) →
          σ ⟨0 + k.val, by have := k.isLt; omega⟩ = τ ⟨0 + k.val, by have := k.isLt; omega⟩ :=
        fun k hk => h ⟨0 + k.val, by have := k.isLt; omega⟩ (by dsimp; omega)
      rw [ite_true_eq h1, ite_true_eq h2, ite_true_eq h]
      congr 1 <;> funext j <;> (congr 1; apply Fin.ext; simp)
    · rw [ite_false_eq h]
      by_cases h1 : ∀ k : Fin n, (k.val < 0 ∨ 0 + len ≤ k.val) → σ k = τ k
      · rw [ite_true_eq h1]
        have h2 : ¬ ∀ k : Fin len, (k.val < m ∨ m + (2 * m + 1) ≤ k.val) →
            σ ⟨0 + k.val, by have := k.isLt; omega⟩ = τ ⟨0 + k.val, by have := k.isLt; omega⟩ := by
          intro hh
          apply h; intro k hk
          by_cases hklen : k.val < len
          · have := hh ⟨k.val, hklen⟩ (by dsimp; omega)
            simpa using this
          · exact h1 k (Or.inr (by omega))
        rw [ite_false_eq h2]
      · rw [ite_false_eq h1]
  have hcomm_disjoint : ∀ (x : Fin n) (A : LocalObs spec.d spec.r),
      (∀ j : Fin spec.r, (ringSite n hn0 x j.val).val < m ∨ 3 * m + 1 ≤ (ringSite n hn0 x j.val).val) →
      embedOnRing hn0 x A * embedRingWindow 0 hoff Q =
        embedRingWindow 0 hoff Q * embedOnRing hn0 x A := by
    intro x A hdisj
    ext σ τ
    rw [Matrix.mul_apply, Matrix.mul_apply]
    simp_rw [hQ_emb, embedOnRing]
    let ρL : Fin n → Fin spec.d := fun k => if m ≤ k.val ∧ k.val < 3 * m + 1 then σ k else τ k
    let ρR : Fin n → Fin spec.d := fun k => if m ≤ k.val ∧ k.val < 3 * m + 1 then τ k else σ k
    have hL_sum :
        ∑ ρ : Fin n → Fin spec.d,
          (if ∀ k : Fin n, (∀ j : Fin spec.r, ringSite n hn0 x j.val ≠ k) → σ k = ρ k then
            A (fun j => σ (ringSite n hn0 x j.val)) (fun j => ρ (ringSite n hn0 x j.val)) else 0) *
          (if ∀ k : Fin n, (k.val < m ∨ 3 * m + 1 ≤ k.val) → ρ k = τ k then
            Q₀ (fun j => ρ ⟨m + j.val, by have := j.isLt; dsimp only [len] at hoff; omega⟩)
               (fun j => τ ⟨m + j.val, by have := j.isLt; dsimp only [len] at hoff; omega⟩) else 0) =
        (if ∀ k : Fin n, (∀ j : Fin spec.r, ringSite n hn0 x j.val ≠ k) → σ k = ρL k then
          A (fun j => σ (ringSite n hn0 x j.val)) (fun j => ρL (ringSite n hn0 x j.val)) else 0) *
        (if ∀ k : Fin n, (k.val < m ∨ 3 * m + 1 ≤ k.val) → ρL k = τ k then
          Q₀ (fun j => ρL ⟨m + j.val, by have := j.isLt; dsimp only [len] at hoff; omega⟩)
             (fun j => τ ⟨m + j.val, by have := j.isLt; dsimp only [len] at hoff; omega⟩) else 0) := by
      refine Finset.sum_eq_single ρL (fun ρ _ hne => ?_) (fun h => absurd (Finset.mem_univ _) h)
      by_cases h1 : ∀ k : Fin n, (∀ j : Fin spec.r, ringSite n hn0 x j.val ≠ k) → σ k = ρ k
      · by_cases h2 : ∀ k : Fin n, (k.val < m ∨ 3 * m + 1 ≤ k.val) → ρ k = τ k
        · exfalso; apply hne; funext k
          dsimp only [ρL]
          by_cases hk : m ≤ k.val ∧ k.val < 3 * m + 1
          · rw [ite_true_eq hk]
            exact (h1 k (fun j hj => by have := hdisj j; rw [hj] at this; omega)).symm
          · rw [ite_false_eq hk]
            exact h2 k (by omega)
        · rw [ite_false_eq h2, mul_zero]
      · rw [ite_false_eq h1, zero_mul]
    have hR_sum :
        ∑ ρ : Fin n → Fin spec.d,
          (if ∀ k : Fin n, (k.val < m ∨ 3 * m + 1 ≤ k.val) → σ k = ρ k then
            Q₀ (fun j => σ ⟨m + j.val, by have := j.isLt; dsimp only [len] at hoff; omega⟩)
               (fun j => ρ ⟨m + j.val, by have := j.isLt; dsimp only [len] at hoff; omega⟩) else 0) *
          (if ∀ k : Fin n, (∀ j : Fin spec.r, ringSite n hn0 x j.val ≠ k) → ρ k = τ k then
            A (fun j => ρ (ringSite n hn0 x j.val)) (fun j => τ (ringSite n hn0 x j.val)) else 0) =
        (if ∀ k : Fin n, (k.val < m ∨ 3 * m + 1 ≤ k.val) → σ k = ρR k then
          Q₀ (fun j => σ ⟨m + j.val, by have := j.isLt; dsimp only [len] at hoff; omega⟩)
             (fun j => ρR ⟨m + j.val, by have := j.isLt; dsimp only [len] at hoff; omega⟩) else 0) *
        (if ∀ k : Fin n, (∀ j : Fin spec.r, ringSite n hn0 x j.val ≠ k) → ρR k = τ k then
          A (fun j => ρR (ringSite n hn0 x j.val)) (fun j => τ (ringSite n hn0 x j.val)) else 0) := by
      refine Finset.sum_eq_single ρR (fun ρ _ hne => ?_) (fun h => absurd (Finset.mem_univ _) h)
      by_cases h1 : ∀ k : Fin n, (k.val < m ∨ 3 * m + 1 ≤ k.val) → σ k = ρ k
      · by_cases h2 : ∀ k : Fin n, (∀ j : Fin spec.r, ringSite n hn0 x j.val ≠ k) → ρ k = τ k
        · exfalso; apply hne; funext k
          dsimp only [ρR]
          by_cases hk : m ≤ k.val ∧ k.val < 3 * m + 1
          · rw [ite_true_eq hk]
            exact h2 k (fun j hj => by have := hdisj j; rw [hj] at this; omega)
          · rw [ite_false_eq hk]
            exact (h1 k (by omega)).symm
        · rw [ite_false_eq h2, mul_zero]
      · rw [ite_false_eq h1, zero_mul]
    rw [hL_sum, hR_sum]
    have hL2 : ∀ k : Fin n, (k.val < m ∨ 3 * m + 1 ≤ k.val) → ρL k = τ k := fun k hk => by
      dsimp only [ρL]; rw [ite_false_eq (by omega)]
    have hR1 : ∀ k : Fin n, (k.val < m ∨ 3 * m + 1 ≤ k.val) → σ k = ρR k := fun k hk => by
      dsimp only [ρR]; rw [ite_false_eq (by omega)]
    have hcond_eq :
        (∀ k : Fin n, (∀ j : Fin spec.r, ringSite n hn0 x j.val ≠ k) → σ k = ρL k) ↔
        (∀ k : Fin n, (∀ j : Fin spec.r, ringSite n hn0 x j.val ≠ k) → ρR k = τ k) := by
      refine forall_congr' (fun k => imp_congr_right (fun _ => ?_))
      dsimp only [ρL, ρR]
      by_cases hk : m ≤ k.val ∧ k.val < 3 * m + 1 <;> simp [hk]
    rw [ite_true_eq hL2, ite_true_eq hR1]
    by_cases hc : ∀ k : Fin n, (∀ j : Fin spec.r, ringSite n hn0 x j.val ≠ k) → σ k = ρL k
    · rw [ite_true_eq hc, ite_true_eq (hcond_eq.mp hc), mul_comm]
      congr 1
      · congr 1
        · funext j
          dsimp only [ρL]
          rw [ite_true_eq (by have := j.isLt; omega)]
        · funext j
          dsimp only [ρR]
          rw [ite_true_eq (by have := j.isLt; omega)]
      · congr 1
        · funext j
          dsimp only [ρR]
          have := hdisj j
          rw [ite_false_eq (by omega)]
        · funext j
          dsimp only [ρL]
          have := hdisj j
          rw [ite_false_eq (by omega)]
    · rw [ite_false_eq hc, ite_false_eq (fun h => hc (hcond_eq.mpr h)), zero_mul, mul_zero]
  have hmeet_eq : ∀ j : Fin (2 * m + spec.r),
      let x : Fin n := ⟨m - (spec.r - 1) + j.val, by have := j.isLt; dsimp only [len] at hoff; omega⟩
      embedOnRing hn0 x (twistTerm spec n x g) =
        embedRingWindow 0 hoff (embedSubinterval (m - (spec.r - 1) + j.val)
          (commOnI_bound spec.hr (le_of_lt hrm) j) spec.p) := by
    intro j x
    have hxr : x.val + spec.r ≤ n := by
      have hxval : x.val = m - (spec.r - 1) + j.val := rfl
      have := j.isLt; have := spec.hr; have := hrm; dsimp only [len] at hoff; omega
    have htw : twistTerm spec n x g = spec.p := by
      have hu : twistUnitary spec.r n x g.U = 1 := by
        ext σ τ
        unfold twistUnitary
        by_cases h : σ = τ
        · subst h
          simp only [Matrix.one_apply_eq]
          refine Finset.prod_eq_one (fun i _ => ?_)
          have hlt : ¬ (n ≤ x.val + i.val) := by have := i.isLt; omega
          simp [hlt]
        · simp only [Matrix.one_apply, h, ↓reduceIte]
          obtain ⟨i, hi⟩ := Function.ne_iff.mp h
          refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
          have hlt : ¬ (n ≤ x.val + i.val) := by have := i.isLt; omega
          simp [hlt, hi]
      unfold twistTerm
      rw [hu, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
    rw [htw]
    ext σ τ
    unfold embedOnRing embedRingWindow embedSubinterval
    dsimp only
    have hsite : ∀ i : Fin spec.r,
        ringSite n hn0 x i.val = ⟨x.val + i.val, by have := i.isLt; omega⟩ := by
      intro i
      apply Fin.ext
      dsimp only [ringSite]
      exact Nat.mod_eq_of_lt (by have := i.isLt; omega)
    have hcond :
        (∀ k : Fin n, (∀ i : Fin spec.r, ringSite n hn0 x i.val ≠ k) → σ k = τ k) ↔
        (∀ k : Fin n, (k.val < 0 ∨ 0 + len ≤ k.val) → σ k = τ k) ∧
        (∀ k : Fin len, (k.val < x.val ∨ x.val + spec.r ≤ k.val) →
          σ ⟨0 + k.val, by have := k.isLt; omega⟩ = τ ⟨0 + k.val, by have := k.isLt; omega⟩) := by
      constructor
      · intro h
        have hxval : x.val = m - (spec.r - 1) + j.val := rfl
        refine ⟨fun k hk => h k (fun i hi => by
            rw [hsite i] at hi
            have := congrArg Fin.val hi; dsimp only at this
            have := j.isLt; have := i.isLt; have := spec.hr; have := hrm
            dsimp only [len] at hk hoff; omega),
          fun k hk => h ⟨0 + k.val, by have := k.isLt; omega⟩ (fun i hi => by
            rw [hsite i] at hi
            have := congrArg Fin.val hi; dsimp only at this
            have := i.isLt; have := spec.hr; have := hrm; omega)⟩
      · rintro ⟨h1, h2⟩ k hk
        by_cases hklen : k.val < len
        · have hkout : k.val < x.val ∨ x.val + spec.r ≤ k.val := by
            by_contra hcon
            push Not at hcon
            have hne := hk ⟨k.val - x.val, by omega⟩
            rw [hsite] at hne
            apply hne
            apply Fin.ext; dsimp only; omega
          simpa using h2 ⟨k.val, hklen⟩ hkout
        · exact h1 k (Or.inr (by omega))
    by_cases hc : ∀ k : Fin n, (∀ i : Fin spec.r, ringSite n hn0 x i.val ≠ k) → σ k = τ k
    · obtain ⟨h1, h2⟩ := hcond.mp hc
      rw [ite_true_eq hc, ite_true_eq h1, ite_true_eq h2]
      congr 1 <;> funext i <;>
      · rw [hsite i]; congr 1; apply Fin.ext; dsimp only [x]; omega
    · rw [ite_false_eq hc]
      by_cases h1 : ∀ k : Fin n, (k.val < 0 ∨ 0 + len ≤ k.val) → σ k = τ k
      · rw [ite_true_eq h1]
        have h2 : ¬ ∀ k : Fin len, (k.val < x.val ∨ x.val + spec.r ≤ k.val) →
            σ ⟨0 + k.val, by have := k.isLt; omega⟩ = τ ⟨0 + k.val, by have := k.isLt; omega⟩ :=
          fun hh => hc (hcond.mpr ⟨h1, hh⟩)
        rw [ite_false_eq h2]
      · rw [ite_false_eq h1]
  have hring_comm :
      ringHamiltonian spec n hn0 g * embedRingWindow 0 hoff Q -
      embedRingWindow 0 hoff Q * ringHamiltonian spec n hn0 g =
      ∑ x : Fin n,
        (embedOnRing hn0 x (twistTerm spec n x g) * embedRingWindow 0 hoff Q -
         embedRingWindow 0 hoff Q * embedOnRing hn0 x (twistTerm spec n x g)) := by
    unfold ringHamiltonian
    rw [Matrix.sum_mul, Matrix.mul_sum, ← Finset.sum_sub_distrib]
  rw [hring_comm]
  have hrhs :
      embedRingWindow 0 hoff
        (meetingHamOnI spec.d spec.r m spec.hr (le_of_lt hrm) spec.p * Q -
         Q * meetingHamOnI spec.d spec.r m spec.hr (le_of_lt hrm) spec.p) =
      ∑ j : Fin (2 * m + spec.r),
        (embedRingWindow 0 hoff (embedSubinterval (m - (spec.r - 1) + j.val)
            (commOnI_bound spec.hr (le_of_lt hrm) j) spec.p) * embedRingWindow 0 hoff Q -
         embedRingWindow 0 hoff Q *
          embedRingWindow 0 hoff (embedSubinterval (m - (spec.r - 1) + j.val)
            (commOnI_bound spec.hr (le_of_lt hrm) j) spec.p)) := by
    have hlin_sub : ∀ A B : LocalObs spec.d len,
        embedRingWindow 0 hoff (A - B) = embedRingWindow 0 hoff A - embedRingWindow 0 hoff B := by
      intro A B; ext σ τ
      change (if ∀ k : Fin n, (k.val < 0 ∨ 0 + len ≤ k.val) → σ k = τ k then
          (A - B) (fun j => σ ⟨0 + j.val, by have := j.isLt; omega⟩)
                  (fun j => τ ⟨0 + j.val, by have := j.isLt; omega⟩) else 0) =
        (if ∀ k : Fin n, (k.val < 0 ∨ 0 + len ≤ k.val) → σ k = τ k then
          A (fun j => σ ⟨0 + j.val, by have := j.isLt; omega⟩)
            (fun j => τ ⟨0 + j.val, by have := j.isLt; omega⟩) else 0) -
        (if ∀ k : Fin n, (k.val < 0 ∨ 0 + len ≤ k.val) → σ k = τ k then
          B (fun j => σ ⟨0 + j.val, by have := j.isLt; omega⟩)
            (fun j => τ ⟨0 + j.val, by have := j.isLt; omega⟩) else 0)
      by_cases h : ∀ k : Fin n, (k.val < 0 ∨ 0 + len ≤ k.val) → σ k = τ k
      · rw [ite_true_eq h, ite_true_eq h, ite_true_eq h]; rfl
      · rw [ite_false_eq h, ite_false_eq h, ite_false_eq h, sub_zero]
    have hlin_sum : ∀ (f : Fin (2 * m + spec.r) → LocalObs spec.d len),
        embedRingWindow 0 hoff (∑ i : Fin (2 * m + spec.r), f i) =
          ∑ i : Fin (2 * m + spec.r), embedRingWindow 0 hoff (f i) := by
      intro f; ext σ τ
      rw [Matrix.sum_apply]
      change (if ∀ k : Fin n, (k.val < 0 ∨ 0 + len ≤ k.val) → σ k = τ k then
          (∑ i : Fin (2 * m + spec.r), f i)
            (fun j => σ ⟨0 + j.val, by have := j.isLt; omega⟩)
            (fun j => τ ⟨0 + j.val, by have := j.isLt; omega⟩) else 0) =
        ∑ i : Fin (2 * m + spec.r), (if ∀ k : Fin n, (k.val < 0 ∨ 0 + len ≤ k.val) → σ k = τ k then
          f i (fun j => σ ⟨0 + j.val, by have := j.isLt; omega⟩)
              (fun j => τ ⟨0 + j.val, by have := j.isLt; omega⟩) else 0)
      by_cases h : ∀ k : Fin n, (k.val < 0 ∨ 0 + len ≤ k.val) → σ k = τ k
      · simp_rw [ite_true_eq h]; simp only [Matrix.sum_apply]
      · simp_rw [ite_false_eq h, Finset.sum_const_zero]
    rw [hlin_sub, embedRingWindow_mul, embedRingWindow_mul]
    have hH_emb : embedRingWindow 0 hoff (meetingHamOnI spec.d spec.r m spec.hr (le_of_lt hrm) spec.p) =
        ∑ j : Fin (2 * m + spec.r),
          embedRingWindow 0 hoff (embedSubinterval (m - (spec.r - 1) + j.val)
            (commOnI_bound spec.hr (le_of_lt hrm) j) spec.p) := by
      unfold meetingHamOnI
      exact hlin_sum _
    rw [hH_emb, Matrix.sum_mul, Matrix.mul_sum, ← Finset.sum_sub_distrib]
  rw [hrhs]
  let S_meet : Finset (Fin n) := Finset.univ.filter (fun x : Fin n =>
    m - (spec.r - 1) ≤ x.val ∧ x.val < m - (spec.r - 1) + (2 * m + spec.r))
  have hsub_meet :
      ∑ x : Fin n,
        (embedOnRing hn0 x (twistTerm spec n x g) * embedRingWindow 0 hoff Q -
         embedRingWindow 0 hoff Q * embedOnRing hn0 x (twistTerm spec n x g)) =
      ∑ x ∈ S_meet,
        (embedOnRing hn0 x (twistTerm spec n x g) * embedRingWindow 0 hoff Q -
         embedRingWindow 0 hoff Q * embedOnRing hn0 x (twistTerm spec n x g)) := by
    symm
    refine Finset.sum_subset (Finset.subset_univ S_meet) (fun x _ hx => ?_)
    have hnot : x.val < m - (spec.r - 1) ∨ m - (spec.r - 1) + (2 * m + spec.r) ≤ x.val := by
      have := (Finset.mem_filter.not.mp hx)
      push Not at this
      have h' := this (Finset.mem_univ x)
      omega
    have hdisj : ∀ j : Fin spec.r,
        (ringSite n hn0 x j.val).val < m ∨ 3 * m + 1 ≤ (ringSite n hn0 x j.val).val := by
      intro j
      dsimp only [ringSite]
      have hj := j.isLt
      have hxlt := x.isLt
      have hr1 := spec.hr
      rcases hnot with hlo | hhi
      · left
        have hlt : x.val + j.val < n := by dsimp only [len] at hoff; omega
        rw [Nat.mod_eq_of_lt hlt]
        omega
      · by_cases hwrap : x.val + j.val < n
        · right
          rw [Nat.mod_eq_of_lt hwrap]
          omega
        · left
          have hmod : (x.val + j.val) % n = x.val + j.val - n := by
            have hlt : x.val + j.val - n < n := by dsimp only [len] at hoff; omega
            have heq : x.val + j.val = (x.val + j.val - n) + n := by omega
            conv_lhs => rw [heq]
            rw [Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
          rw [hmod]
          omega
    rw [hcomm_disjoint x (twistTerm spec n x g) hdisj, sub_self]
  rw [hsub_meet]
  symm
  refine Finset.sum_bij
    (fun j _ => (⟨m - (spec.r - 1) + j.val, by have := j.isLt; dsimp only [len] at hoff; omega⟩ : Fin n))
    (fun j _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by have := j.isLt; dsimp only; omega⟩)
    (fun j₁ _ j₂ _ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
    (fun x hx => ?_) (fun j _ => by rw [hmeet_eq j])
  have hxb := (Finset.mem_filter.mp hx).2
  refine ⟨⟨x.val - (m - (spec.r - 1)), by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩

/-- **Shifted Ring Hamiltonian Nonnegativity (`0 ≤ H_{n,g} - E_{n,g}` in tensor quadratic form):** -/
theorem ringHamiltonian_sub_groundEnergy_tensor_nonneg (spec : SpinChainSpec)
    (n : ℕ) (hn1 : 1 ≤ n) (g : OnSiteSymmetry spec)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (f : (Fin n → Fin spec.d) → E) :
    let hn0 : 0 < n := Nat.lt_of_lt_of_le Nat.zero_lt_one hn1
    let H_shift := ringHamiltonian spec n hn0 g - (ringGroundEnergy spec n hn1 g : ℂ) • 1
    0 ≤ (∑ σ : Fin n → Fin spec.d, ∑ τ : Fin n → Fin spec.d,
          H_shift σ τ * inner ℂ (f σ) (f τ)).re := by
  intro hn0 H_shift
  have hH := ringHamiltonian_isHermitian spec n hn0 g
  let U : Matrix (Fin n → Fin spec.d) (Fin n → Fin spec.d) ℂ := ↑(hH.eigenvectorUnitary)
  have hspec : ringHamiltonian spec n hn0 g =
      U * Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) * star U := by
    have h := hH.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at h
    exact h
  have hU_mul : U * star U = 1 := Matrix.mem_unitaryGroup_iff.mp hH.eigenvectorUnitary.prop
  have hH_shift_entry : ∀ σ τ,
      H_shift σ τ =
        ∑ k : Fin n → Fin spec.d,
          ((hH.eigenvalues k - ringGroundEnergy spec n hn1 g : ℝ) : ℂ) *
            (U σ k * star (U τ k)) := by
    intro σ τ
    have h1 : H_shift =
        U * Matrix.diagonal (fun k => ((hH.eigenvalues k - ringGroundEnergy spec n hn1 g : ℝ) : ℂ)) *
          star U := by
      dsimp only [H_shift]
      conv_lhs => rw [hspec, ← hU_mul]
      have hdiag :
          Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) -
            (ringGroundEnergy spec n hn1 g : ℂ) • (1 : Matrix (Fin n → Fin spec.d) (Fin n → Fin spec.d) ℂ) =
          Matrix.diagonal (fun k => ((hH.eigenvalues k - ringGroundEnergy spec n hn1 g : ℝ) : ℂ)) := by
        ext a b
        by_cases hab : a = b
        · subst hab; simp [Matrix.diagonal]
        · simp [Matrix.diagonal, hab]
      rw [← hdiag, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_one]
    rw [h1, Matrix.mul_apply]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [Matrix.mul_diagonal]
    change U σ k * ((hH.eigenvalues k - ringGroundEnergy spec n hn1 g : ℝ) : ℂ) * star (U τ k) = _
    ring
  have hsum_eq :
      (∑ σ : Fin n → Fin spec.d, ∑ τ : Fin n → Fin spec.d,
        H_shift σ τ * inner ℂ (f σ) (f τ)) =
      ∑ k : Fin n → Fin spec.d,
        ((hH.eigenvalues k - ringGroundEnergy spec n hn1 g : ℝ) : ℂ) *
          inner ℂ (∑ σ : Fin n → Fin spec.d, star (U σ k) • f σ)
                  (∑ τ : Fin n → Fin spec.d, star (U τ k) • f τ) := by
    have hstep1 :
        ∑ σ : Fin n → Fin spec.d, ∑ τ : Fin n → Fin spec.d,
          H_shift σ τ * inner ℂ (f σ) (f τ) =
        ∑ σ : Fin n → Fin spec.d, ∑ τ : Fin n → Fin spec.d, ∑ k : Fin n → Fin spec.d,
          ((hH.eigenvalues k - ringGroundEnergy spec n hn1 g : ℝ) : ℂ) *
            (U σ k * star (U τ k)) * inner ℂ (f σ) (f τ) := by
      refine Finset.sum_congr rfl (fun σ _ => Finset.sum_congr rfl (fun τ _ => ?_))
      rw [hH_shift_entry, Finset.sum_mul]
    rw [hstep1]
    conv_lhs =>
      arg 2; ext σ
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [sum_inner]
    simp_rw [inner_sum, inner_smul_left, inner_smul_right, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun σ _ => Finset.sum_congr rfl (fun τ _ => ?_))
    have hst : (starRingEnd ℂ) (star (U σ k)) = U σ k := star_star _
    rw [hst]
    ring
  rw [hsum_eq, Complex.re_sum]
  refine Finset.sum_nonneg (fun k _ => ?_)
  rw [Complex.re_ofReal_mul, inner_self_re_eq_norm_sq_sec7]
  refine mul_nonneg ?_ (sq_nonneg _)
  unfold ringGroundEnergy Matrix.IsHermitian.eigenvalues
  have hle :
      (Fintype.equivOfCardEq (Fintype.card_fin _)).symm k ≤
        ⟨Fintype.card (Fin n → Fin spec.d) - 1,
          Nat.sub_lt (Nat.lt_of_lt_of_le Nat.zero_lt_one (one_le_card_ringConfig spec n hn1))
            Nat.zero_lt_one⟩ :=
    Fin.le_def.mpr (Nat.le_sub_one_of_lt ((Fintype.equivOfCardEq (Fintype.card_fin _)).symm k).isLt)
  exact sub_nonneg.mpr (hH.eigenvalues₀_antitone hle)

/-! ### Local right-half swap identities
Proves swap and conjugation identities, including `localSwapRightHalf_conj_sumHam_add_crossDiff`.
Also proves `localCrossDiff_isHermitian`. -/

-- Proves that applying the local right-half swap twice returns the original pair of configurations.

private theorem localSwapRightConfig_invol {d K : ℕ}
    (σ : (Fin (2 * K + 1) → Fin d) × (Fin (2 * K + 1) → Fin d)) :
    localSwapRightConfig (localSwapRightConfig σ) = σ := by
  apply Prod.ext <;> (funext s; dsimp only [localSwapRightConfig]; split_ifs <;> rfl)

-- Proves that the local right-half swap matrix squares to the identity.

theorem localSwapRightHalf_mul_self (d K : ℕ) :
    localSwapRightHalf d K * localSwapRightHalf d K = 1 := by
  ext σ τ
  rw [Matrix.mul_apply, Matrix.one_apply]
  unfold localSwapRightHalf
  rw [Finset.sum_eq_single (localSwapRightConfig σ)]
  · rw [ite_true_eq rfl, one_mul, localSwapRightConfig_invol]
  · intro ρ _ hρ; rw [ite_false_eq (Ne.symm hρ), zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem localSwapRightHalf_conjTranspose (d K : ℕ) :
    (localSwapRightHalf d K)ᴴ = localSwapRightHalf d K := by
  ext σ τ
  rw [Matrix.conjTranspose_apply]
  unfold localSwapRightHalf
  have hiff : localSwapRightConfig τ = σ ↔ localSwapRightConfig σ = τ :=
    ⟨fun h => by rw [← h, localSwapRightConfig_invol],
     fun h => by rw [← h, localSwapRightConfig_invol]⟩
  by_cases h : localSwapRightConfig σ = τ
  · rw [ite_true_eq (hiff.mpr h), ite_true_eq h, star_one]
  · rw [ite_false_eq (mt hiff.mp h), ite_false_eq h, star_zero]

private theorem localSwapRightHalf_conj_entry {d K : ℕ} (A : TwoCopyObs d (2 * K + 1))
    (σ τ : (Fin (2 * K + 1) → Fin d) × (Fin (2 * K + 1) → Fin d)) :
    (localSwapRightHalf d K * A * localSwapRightHalf d K) σ τ =
      A (localSwapRightConfig σ) (localSwapRightConfig τ) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (localSwapRightConfig τ)]
  · rw [Matrix.mul_apply, Finset.sum_eq_single (localSwapRightConfig σ)]
    · simp [localSwapRightHalf, localSwapRightConfig_invol]
    · intro ρ _ hρ; simp [localSwapRightHalf, Ne.symm hρ]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro ρ _ hρ
    have hne : localSwapRightConfig ρ ≠ τ := fun h => hρ (by rw [← h, localSwapRightConfig_invol])
    simp [localSwapRightHalf, hne]
  · intro h; exact absurd (Finset.mem_univ _) h

-- Proves that conjugating a local cross term by the right-half swap toggles its right-side copy choice.

theorem localSwapRightHalf_conj_crossTerm {d r k : ℕ} (hr : 1 ≤ r) (j : Fin (r - 1))
    (lc rc : Bool) (p : LocalObs d r) :
    localSwapRightHalf d (k + r) * localEmbedCrossTerm hr j lc rc p *
        localSwapRightHalf d (k + r) =
      localEmbedCrossTerm hr j lc (!rc) p := by
  ext σ τ
  rw [localSwapRightHalf_conj_entry]
  unfold localEmbedCrossTerm localSwapRightConfig
  dsimp only
  have hcond :
      (∀ s : Fin (2 * (k + r) + 1),
        ((s.val < k + r - (r - 1) + j.val ∨ k + r - (r - 1) + j.val + r ≤ s.val) →
          (if s.val < k + r then σ.1 s else σ.2 s) = (if s.val < k + r then τ.1 s else τ.2 s) ∧
          (if s.val < k + r then σ.2 s else σ.1 s) = (if s.val < k + r then τ.2 s else τ.1 s)) ∧
        ((k + r - (r - 1) + j.val ≤ s.val ∧ s.val < k + r - (r - 1) + j.val + r) →
          if (if s.val < k + r then lc else rc) then
            (if s.val < k + r then σ.1 s else σ.2 s) = (if s.val < k + r then τ.1 s else τ.2 s)
          else
            (if s.val < k + r then σ.2 s else σ.1 s) = (if s.val < k + r then τ.2 s else τ.1 s))) ↔
      (∀ s : Fin (2 * (k + r) + 1),
        ((s.val < k + r - (r - 1) + j.val ∨ k + r - (r - 1) + j.val + r ≤ s.val) →
          σ.1 s = τ.1 s ∧ σ.2 s = τ.2 s) ∧
        ((k + r - (r - 1) + j.val ≤ s.val ∧ s.val < k + r - (r - 1) + j.val + r) →
          if (if s.val < k + r then lc else !rc) then σ.1 s = τ.1 s else σ.2 s = τ.2 s)) := by
    refine forall_congr' (fun s => and_congr ?_ ?_)
    · refine imp_congr_right (fun _ => ?_)
      by_cases hs : s.val < k + r
      · simp [hs]
      · simp [hs, and_comm]
    · refine imp_congr_right (fun _ => ?_)
      by_cases hs : s.val < k + r
      · simp [hs]
      · cases rc <;> simp [hs]
  by_cases hc :
      ∀ s : Fin (2 * (k + r) + 1),
        ((s.val < k + r - (r - 1) + j.val ∨ k + r - (r - 1) + j.val + r ≤ s.val) →
          σ.1 s = τ.1 s ∧ σ.2 s = τ.2 s) ∧
        ((k + r - (r - 1) + j.val ≤ s.val ∧ s.val < k + r - (r - 1) + j.val + r) →
          if (if s.val < k + r then lc else !rc) then σ.1 s = τ.1 s else σ.2 s = τ.2 s)
  · rw [ite_true_eq (hcond.mpr hc), ite_true_eq hc]
    congr 1
    · funext i
      by_cases hs : k + r - (r - 1) + j.val + i.val < k + r
      · simp [hs]
      · cases rc <;> simp [hs]
    · funext i
      by_cases hs : k + r - (r - 1) + j.val + i.val < k + r
      · simp [hs]
      · cases rc <;> simp [hs]
  · rw [ite_false_eq (mt hcond.mp hc), ite_false_eq hc]

/-- **Pure Finite-Dimensional Local `S (H12_loc + D_loc) S = H12_loc`:** -/
theorem localSwapRightHalf_conj_sumHam_add_crossDiff {d r k : ℕ} (hr : 1 ≤ r) (p : LocalObs d r) :
    localSwapRightHalf d (k + r) * (localSumHam d r k p + localCrossDiff d r k hr p) *
        localSwapRightHalf d (k + r) =
      localSumHam d r k p := by
  let S := localSwapRightHalf d (k + r)
  have hterm : ∀ t : Fin (2 * k + r),
      let off := t.val + 1
      let hoff : off + r ≤ 2 * (k + r) + 1 := by have := t.isLt; omega
      let E := embedSubinterval off hoff p
      let Tpair := tensorTwoCopy E 1 + tensorTwoCopy 1 E
      (off + r ≤ k + r ∨ k + r ≤ off) → S * Tpair * S = Tpair := by
    intro t off hoff E Tpair hside
    ext σ τ
    rw [localSwapRightHalf_conj_entry]
    dsimp only [Tpair, E, localSwapRightConfig]
    simp only [Matrix.add_apply, tensorTwoCopy, Matrix.one_apply, embedSubinterval]
    rcases hside with hL | hR
    · -- Support lies strictly in `< k + r`: left half is untouched by `S`
      have h1 :
          ((∀ s : Fin (2 * (k + r) + 1), (s.val < off ∨ off + r ≤ s.val) →
              (if s.val < k + r then σ.1 s else σ.2 s) = (if s.val < k + r then τ.1 s else τ.2 s)) ∧
            (fun s : Fin (2 * (k + r) + 1) => if s.val < k + r then σ.2 s else σ.1 s) =
            (fun s : Fin (2 * (k + r) + 1) => if s.val < k + r then τ.2 s else τ.1 s)) ↔
          ((∀ s : Fin (2 * (k + r) + 1), (s.val < off ∨ off + r ≤ s.val) → σ.1 s = τ.1 s) ∧
            σ.2 = τ.2) := by
        constructor
        · rintro ⟨ha, hb⟩
          refine ⟨fun s hs => ?_, funext (fun s => ?_)⟩
          · by_cases hlt : s.val < k + r
            · have := ha s hs; simpa [hlt] using this
            · have := congrFun hb s; simpa [hlt] using this
          · by_cases hlt : s.val < k + r
            · have := congrFun hb s; simpa [hlt] using this
            · have := ha s (Or.inr (by omega)); simpa [hlt] using this
        · rintro ⟨ha, hb⟩
          refine ⟨fun s hs => ?_, funext (fun s => ?_)⟩
          · by_cases hlt : s.val < k + r
            · simp [hlt, ha s hs]
            · simp [hlt, hb]
          · by_cases hlt : s.val < k + r
            · simp [hlt, hb]
            · simp [hlt, ha s (Or.inr (by omega))]
      have h2 :
          ((fun s : Fin (2 * (k + r) + 1) => if s.val < k + r then σ.1 s else σ.2 s) =
            (fun s : Fin (2 * (k + r) + 1) => if s.val < k + r then τ.1 s else τ.2 s) ∧
            (∀ s : Fin (2 * (k + r) + 1), (s.val < off ∨ off + r ≤ s.val) →
              (if s.val < k + r then σ.2 s else σ.1 s) = (if s.val < k + r then τ.2 s else τ.1 s))) ↔
          (σ.1 = τ.1 ∧
            (∀ s : Fin (2 * (k + r) + 1), (s.val < off ∨ off + r ≤ s.val) → σ.2 s = τ.2 s)) := by
        constructor
        · rintro ⟨ha, hb⟩
          refine ⟨funext (fun s => ?_), fun s hs => ?_⟩
          · by_cases hlt : s.val < k + r
            · have := congrFun ha s; simpa [hlt] using this
            · have := hb s (Or.inr (by omega)); simpa [hlt] using this
          · by_cases hlt : s.val < k + r
            · have := hb s hs; simpa [hlt] using this
            · have := congrFun ha s; simpa [hlt] using this
        · rintro ⟨ha, hb⟩
          refine ⟨funext (fun s => ?_), fun s hs => ?_⟩
          · by_cases hlt : s.val < k + r
            · simp [hlt, ha]
            · simp [hlt, hb s (Or.inr (by omega))]
          · by_cases hlt : s.val < k + r
            · simp [hlt, hb s hs]
            · simp [hlt, ha]
      congr 1
      · by_cases hc : (∀ s : Fin (2 * (k + r) + 1), (s.val < off ∨ off + r ≤ s.val) → σ.1 s = τ.1 s) ∧ σ.2 = τ.2
        · have hc' := h1.mpr hc
          rw [ite_true_eq hc'.1, ite_true_eq hc'.2, ite_true_eq hc.1, ite_true_eq hc.2]
          congr 1
          congr 1
          · funext j; rw [ite_true_eq (by have := j.isLt; omega)]
          · funext j; rw [ite_true_eq (by have := j.isLt; omega)]
        · have hnc : ¬ ((∀ s : Fin (2 * (k + r) + 1), (s.val < off ∨ off + r ≤ s.val) →
              (if s.val < k + r then σ.1 s else σ.2 s) = (if s.val < k + r then τ.1 s else τ.2 s)) ∧
              (fun s : Fin (2 * (k + r) + 1) => if s.val < k + r then σ.2 s else σ.1 s) =
              (fun s : Fin (2 * (k + r) + 1) => if s.val < k + r then τ.2 s else τ.1 s)) :=
            mt h1.mp hc
          have hL0 : (if ∀ s : Fin (2 * (k + r) + 1), (s.val < off ∨ off + r ≤ s.val) →
                (if s.val < k + r then σ.1 s else σ.2 s) = (if s.val < k + r then τ.1 s else τ.2 s) then
              p (fun j => if off + j.val < k + r then σ.1 ⟨off + j.val, by have := j.isLt; omega⟩ else σ.2 ⟨off + j.val, by have := j.isLt; omega⟩)
                (fun j => if off + j.val < k + r then τ.1 ⟨off + j.val, by have := j.isLt; omega⟩ else τ.2 ⟨off + j.val, by have := j.isLt; omega⟩)
              else 0) *
              (if (fun s : Fin (2 * (k + r) + 1) => if s.val < k + r then σ.2 s else σ.1 s) =
                  (fun s : Fin (2 * (k + r) + 1) => if s.val < k + r then τ.2 s else τ.1 s) then (1 : ℂ) else 0) = 0 := by
            by_cases ha : ∀ s : Fin (2 * (k + r) + 1), (s.val < off ∨ off + r ≤ s.val) →
                (if s.val < k + r then σ.1 s else σ.2 s) = (if s.val < k + r then τ.1 s else τ.2 s)
            · have hb : (fun s : Fin (2 * (k + r) + 1) => if s.val < k + r then σ.2 s else σ.1 s) ≠
                  (fun s : Fin (2 * (k + r) + 1) => if s.val < k + r then τ.2 s else τ.1 s) := fun hb => hnc ⟨ha, hb⟩
              rw [ite_false_eq hb, mul_zero]
            · rw [ite_false_eq ha, zero_mul]
          have hR0 : (if ∀ s : Fin (2 * (k + r) + 1), (s.val < off ∨ off + r ≤ s.val) → σ.1 s = τ.1 s then
              p (fun j => σ.1 ⟨off + j.val, by have := j.isLt; omega⟩)
                (fun j => τ.1 ⟨off + j.val, by have := j.isLt; omega⟩) else 0) *
              (if σ.2 = τ.2 then (1 : ℂ) else 0) = 0 := by
            by_cases ha : ∀ s : Fin (2 * (k + r) + 1), (s.val < off ∨ off + r ≤ s.val) → σ.1 s = τ.1 s
            · have hb : σ.2 ≠ τ.2 := fun hb => hc ⟨ha, hb⟩
              rw [ite_false_eq hb, mul_zero]
            · rw [ite_false_eq ha, zero_mul]
          rw [hL0, hR0]
      · by_cases hc : σ.1 = τ.1 ∧ (∀ s : Fin (2 * (k + r) + 1), (s.val < off ∨ off + r ≤ s.val) → σ.2 s = τ.2 s)
        · have hc' := h2.mpr hc
          rw [ite_true_eq hc'.1, ite_true_eq hc'.2, ite_true_eq hc.1, ite_true_eq hc.2]
          congr 1
          congr 1
          · funext j; rw [ite_true_eq (by have := j.isLt; omega)]
          · funext j; rw [ite_true_eq (by have := j.isLt; omega)]
        · have hnc : ¬ ((fun s : Fin (2 * (k + r) + 1) => if s.val < k + r then σ.1 s else σ.2 s) =
              (fun s : Fin (2 * (k + r) + 1) => if s.val < k + r then τ.1 s else τ.2 s) ∧
              (∀ s : Fin (2 * (k + r) + 1), (s.val < off ∨ off + r ≤ s.val) →
                (if s.val < k + r then σ.2 s else σ.1 s) = (if s.val < k + r then τ.2 s else τ.1 s))) :=
            mt h2.mp hc
          have hL0 : (if (fun s : Fin (2 * (k + r) + 1) => if s.val < k + r then σ.1 s else σ.2 s) =
                  (fun s : Fin (2 * (k + r) + 1) => if s.val < k + r then τ.1 s else τ.2 s) then (1 : ℂ) else 0) *
              (if ∀ s : Fin (2 * (k + r) + 1), (s.val < off ∨ off + r ≤ s.val) →
                (if s.val < k + r then σ.2 s else σ.1 s) = (if s.val < k + r then τ.2 s else τ.1 s) then
              p (fun j => if off + j.val < k + r then σ.2 ⟨off + j.val, by have := j.isLt; omega⟩ else σ.1 ⟨off + j.val, by have := j.isLt; omega⟩)
                (fun j => if off + j.val < k + r then τ.2 ⟨off + j.val, by have := j.isLt; omega⟩ else τ.1 ⟨off + j.val, by have := j.isLt; omega⟩)
              else 0) = 0 := by
            by_cases ha : (fun s : Fin (2 * (k + r) + 1) => if s.val < k + r then σ.1 s else σ.2 s) =
                (fun s : Fin (2 * (k + r) + 1) => if s.val < k + r then τ.1 s else τ.2 s)
            · have hb : ¬ ∀ s : Fin (2 * (k + r) + 1), (s.val < off ∨ off + r ≤ s.val) →
                  (if s.val < k + r then σ.2 s else σ.1 s) = (if s.val < k + r then τ.2 s else τ.1 s) := fun hb => hnc ⟨ha, hb⟩
              rw [ite_false_eq hb, mul_zero]
            · rw [ite_false_eq ha, zero_mul]
          have hR0 : (if σ.1 = τ.1 then (1 : ℂ) else 0) *
              (if ∀ s : Fin (2 * (k + r) + 1), (s.val < off ∨ off + r ≤ s.val) → σ.2 s = τ.2 s then
              p (fun j => σ.2 ⟨off + j.val, by have := j.isLt; omega⟩)
                (fun j => τ.2 ⟨off + j.val, by have := j.isLt; omega⟩) else 0) = 0 := by
            by_cases ha : σ.1 = τ.1
            · have hb : ¬ ∀ s : Fin (2 * (k + r) + 1), (s.val < off ∨ off + r ≤ s.val) → σ.2 s = τ.2 s := fun hb => hc ⟨ha, hb⟩
              rw [ite_false_eq hb, mul_zero]
            · rw [ite_false_eq ha, zero_mul]
          rw [hL0, hR0]
    · -- Support lies strictly in `≥ k + r`: `S` swaps the two summands
      have h1 :
          ((∀ s : Fin (2 * (k + r) + 1), (s.val < off ∨ off + r ≤ s.val) →
              (if s.val < k + r then σ.1 s else σ.2 s) = (if s.val < k + r then τ.1 s else τ.2 s)) ∧
            (fun s : Fin (2 * (k + r) + 1) => if s.val < k + r then σ.2 s else σ.1 s) =
            (fun s : Fin (2 * (k + r) + 1) => if s.val < k + r then τ.2 s else τ.1 s)) ↔
          (σ.1 = τ.1 ∧
            (∀ s : Fin (2 * (k + r) + 1), (s.val < off ∨ off + r ≤ s.val) → σ.2 s = τ.2 s)) := by
        constructor
        · rintro ⟨ha, hb⟩
          refine ⟨funext (fun s => ?_), fun s hs => ?_⟩
          · by_cases hlt : s.val < k + r
            · have := ha s (Or.inl (by omega)); simpa [hlt] using this
            · have := congrFun hb s; simpa [hlt] using this
          · by_cases hlt : s.val < k + r
            · have := congrFun hb s; simpa [hlt] using this
            · have := ha s hs; simpa [hlt] using this
        · rintro ⟨ha, hb⟩
          refine ⟨fun s hs => ?_, funext (fun s => ?_)⟩
          · by_cases hlt : s.val < k + r
            · simp [hlt, ha]
            · simp [hlt, hb s hs]
          · by_cases hlt : s.val < k + r
            · simp [hlt, hb s (Or.inl (by omega))]
            · simp [hlt, ha]
      have h2 :
          ((fun s : Fin (2 * (k + r) + 1) => if s.val < k + r then σ.1 s else σ.2 s) =
            (fun s : Fin (2 * (k + r) + 1) => if s.val < k + r then τ.1 s else τ.2 s) ∧
            (∀ s : Fin (2 * (k + r) + 1), (s.val < off ∨ off + r ≤ s.val) →
              (if s.val < k + r then σ.2 s else σ.1 s) = (if s.val < k + r then τ.2 s else τ.1 s))) ↔
          ((∀ s : Fin (2 * (k + r) + 1), (s.val < off ∨ off + r ≤ s.val) → σ.1 s = τ.1 s) ∧
            σ.2 = τ.2) := by
        constructor
        · rintro ⟨ha, hb⟩
          refine ⟨fun s hs => ?_, funext (fun s => ?_)⟩
          · by_cases hlt : s.val < k + r
            · have := congrFun ha s; simpa [hlt] using this
            · have := hb s hs; simpa [hlt] using this
          · by_cases hlt : s.val < k + r
            · have := hb s (Or.inl (by omega)); simpa [hlt] using this
            · have := congrFun ha s; simpa [hlt] using this
        · rintro ⟨ha, hb⟩
          refine ⟨funext (fun s => ?_), fun s hs => ?_⟩
          · by_cases hlt : s.val < k + r
            · simp [hlt, ha s (Or.inl (by omega))]
            · simp [hlt, hb]
          · by_cases hlt : s.val < k + r
            · simp [hlt, hb]
            · simp [hlt, ha s hs]
      rw [add_comm]
      congr 1
      · by_cases hc : (∀ s : Fin (2 * (k + r) + 1), (s.val < off ∨ off + r ≤ s.val) → σ.1 s = τ.1 s) ∧ σ.2 = τ.2
        · have hc' := h2.mpr hc
          rw [ite_true_eq hc'.1, ite_true_eq hc'.2, ite_true_eq hc.1, ite_true_eq hc.2, one_mul, mul_one]
          congr 1
          · funext j; rw [ite_false_eq (by omega)]
          · funext j; rw [ite_false_eq (by omega)]
        · have hnc : ¬ ((fun s : Fin (2 * (k + r) + 1) => if s.val < k + r then σ.1 s else σ.2 s) =
              (fun s : Fin (2 * (k + r) + 1) => if s.val < k + r then τ.1 s else τ.2 s) ∧
              (∀ s : Fin (2 * (k + r) + 1), (s.val < off ∨ off + r ≤ s.val) →
                (if s.val < k + r then σ.2 s else σ.1 s) = (if s.val < k + r then τ.2 s else τ.1 s))) :=
            mt h2.mp hc
          have hL0 : (if (fun s : Fin (2 * (k + r) + 1) => if s.val < k + r then σ.1 s else σ.2 s) =
                  (fun s : Fin (2 * (k + r) + 1) => if s.val < k + r then τ.1 s else τ.2 s) then (1 : ℂ) else 0) *
              (if ∀ s : Fin (2 * (k + r) + 1), (s.val < off ∨ off + r ≤ s.val) →
                (if s.val < k + r then σ.2 s else σ.1 s) = (if s.val < k + r then τ.2 s else τ.1 s) then
              p (fun j => if off + j.val < k + r then σ.2 ⟨off + j.val, by have := j.isLt; omega⟩ else σ.1 ⟨off + j.val, by have := j.isLt; omega⟩)
                (fun j => if off + j.val < k + r then τ.2 ⟨off + j.val, by have := j.isLt; omega⟩ else τ.1 ⟨off + j.val, by have := j.isLt; omega⟩)
              else 0) = 0 := by
            by_cases ha : (fun s : Fin (2 * (k + r) + 1) => if s.val < k + r then σ.1 s else σ.2 s) =
                (fun s : Fin (2 * (k + r) + 1) => if s.val < k + r then τ.1 s else τ.2 s)
            · have hb : ¬ ∀ s : Fin (2 * (k + r) + 1), (s.val < off ∨ off + r ≤ s.val) →
                  (if s.val < k + r then σ.2 s else σ.1 s) = (if s.val < k + r then τ.2 s else τ.1 s) := fun hb => hnc ⟨ha, hb⟩
              rw [ite_false_eq hb, mul_zero]
            · rw [ite_false_eq ha, zero_mul]
          have hR0 : (if ∀ s : Fin (2 * (k + r) + 1), (s.val < off ∨ off + r ≤ s.val) → σ.1 s = τ.1 s then
              p (fun j => σ.1 ⟨off + j.val, by have := j.isLt; omega⟩)
                (fun j => τ.1 ⟨off + j.val, by have := j.isLt; omega⟩) else 0) *
              (if σ.2 = τ.2 then (1 : ℂ) else 0) = 0 := by
            by_cases ha : ∀ s : Fin (2 * (k + r) + 1), (s.val < off ∨ off + r ≤ s.val) → σ.1 s = τ.1 s
            · have hb : σ.2 ≠ τ.2 := fun hb => hc ⟨ha, hb⟩
              rw [ite_false_eq hb, mul_zero]
            · rw [ite_false_eq ha, zero_mul]
          rw [hL0, hR0]
      · by_cases hc : σ.1 = τ.1 ∧ (∀ s : Fin (2 * (k + r) + 1), (s.val < off ∨ off + r ≤ s.val) → σ.2 s = τ.2 s)
        · have hc' := h1.mpr hc
          rw [ite_true_eq hc'.1, ite_true_eq hc'.2, ite_true_eq hc.1, ite_true_eq hc.2, one_mul, mul_one]
          congr 1
          · funext j; rw [ite_false_eq (by omega)]
          · funext j; rw [ite_false_eq (by omega)]
        · have hnc : ¬ ((∀ s : Fin (2 * (k + r) + 1), (s.val < off ∨ off + r ≤ s.val) →
              (if s.val < k + r then σ.1 s else σ.2 s) = (if s.val < k + r then τ.1 s else τ.2 s)) ∧
              (fun s : Fin (2 * (k + r) + 1) => if s.val < k + r then σ.2 s else σ.1 s) =
              (fun s : Fin (2 * (k + r) + 1) => if s.val < k + r then τ.2 s else τ.1 s)) :=
            mt h1.mp hc
          have hL0 : (if ∀ s : Fin (2 * (k + r) + 1), (s.val < off ∨ off + r ≤ s.val) →
                (if s.val < k + r then σ.1 s else σ.2 s) = (if s.val < k + r then τ.1 s else τ.2 s) then
              p (fun j => if off + j.val < k + r then σ.1 ⟨off + j.val, by have := j.isLt; omega⟩ else σ.2 ⟨off + j.val, by have := j.isLt; omega⟩)
                (fun j => if off + j.val < k + r then τ.1 ⟨off + j.val, by have := j.isLt; omega⟩ else τ.2 ⟨off + j.val, by have := j.isLt; omega⟩)
              else 0) *
              (if (fun s : Fin (2 * (k + r) + 1) => if s.val < k + r then σ.2 s else σ.1 s) =
                  (fun s : Fin (2 * (k + r) + 1) => if s.val < k + r then τ.2 s else τ.1 s) then (1 : ℂ) else 0) = 0 := by
            by_cases ha : ∀ s : Fin (2 * (k + r) + 1), (s.val < off ∨ off + r ≤ s.val) →
                (if s.val < k + r then σ.1 s else σ.2 s) = (if s.val < k + r then τ.1 s else τ.2 s)
            · have hb : (fun s : Fin (2 * (k + r) + 1) => if s.val < k + r then σ.2 s else σ.1 s) ≠
                  (fun s : Fin (2 * (k + r) + 1) => if s.val < k + r then τ.2 s else τ.1 s) := fun hb => hnc ⟨ha, hb⟩
              rw [ite_false_eq hb, mul_zero]
            · rw [ite_false_eq ha, zero_mul]
          have hR0 : (if σ.1 = τ.1 then (1 : ℂ) else 0) *
              (if ∀ s : Fin (2 * (k + r) + 1), (s.val < off ∨ off + r ≤ s.val) → σ.2 s = τ.2 s then
              p (fun j => σ.2 ⟨off + j.val, by have := j.isLt; omega⟩)
                (fun j => τ.2 ⟨off + j.val, by have := j.isLt; omega⟩) else 0) = 0 := by
            by_cases ha : σ.1 = τ.1
            · have hb : ¬ ∀ s : Fin (2 * (k + r) + 1), (s.val < off ∨ off + r ≤ s.val) → σ.2 s = τ.2 s := fun hb => hc ⟨ha, hb⟩
              rw [ite_false_eq hb, mul_zero]
            · rw [ite_false_eq ha, zero_mul]
          rw [hL0, hR0]
  have hstraddle : ∀ j : Fin (r - 1),
      let off := (k + r) - (r - 1) + j.val
      let hoff : off + r ≤ 2 * (k + r) + 1 := by have := j.isLt; omega
      let E := embedSubinterval off hoff p
      tensorTwoCopy E 1 = localEmbedCrossTerm hr j false false p ∧
      tensorTwoCopy 1 E = localEmbedCrossTerm hr j true true p := by
    intro j off hoff E
    constructor
    · ext σ τ
      unfold tensorTwoCopy E embedSubinterval localEmbedCrossTerm
      dsimp only
      simp only [Matrix.one_apply, ite_self, Bool.false_eq_true, ↓reduceIte]
      have hiff :
          ((∀ s : Fin (2 * (k + r) + 1), (s.val < off ∨ off + r ≤ s.val) → σ.1 s = τ.1 s) ∧
            σ.2 = τ.2) ↔
          (∀ s : Fin (2 * (k + r) + 1),
            ((s.val < off ∨ off + r ≤ s.val) → σ.1 s = τ.1 s ∧ σ.2 s = τ.2 s) ∧
            ((off ≤ s.val ∧ s.val < off + r) → σ.2 s = τ.2 s)) := by
        constructor
        · rintro ⟨h1, h2⟩ s
          exact ⟨fun hs => ⟨h1 s hs, congrFun h2 s⟩, fun _ => congrFun h2 s⟩
        · intro h
          refine ⟨fun s hs => ((h s).1 hs).1, funext (fun s => ?_)⟩
          by_cases hs : s.val < off ∨ off + r ≤ s.val
          · exact ((h s).1 hs).2
          · exact (h s).2 (by omega)
      by_cases hc :
          (∀ s : Fin (2 * (k + r) + 1), (s.val < off ∨ off + r ≤ s.val) → σ.1 s = τ.1 s) ∧
          σ.2 = τ.2
      · rw [ite_true_eq hc.1, ite_true_eq hc.2, ite_true_eq (hiff.mp hc), mul_one]
      · rw [ite_false_eq (mt hiff.mpr hc)]
        by_cases h1 : ∀ s : Fin (2 * (k + r) + 1), (s.val < off ∨ off + r ≤ s.val) → σ.1 s = τ.1 s
        · have h2 : σ.2 ≠ τ.2 := fun h2 => hc ⟨h1, h2⟩
          rw [ite_false_eq h2, mul_zero]
        · rw [ite_false_eq h1, zero_mul]
    · ext σ τ
      unfold tensorTwoCopy E embedSubinterval localEmbedCrossTerm
      dsimp only
      simp only [Matrix.one_apply, ite_self, ↓reduceIte]
      have hiff :
          (σ.1 = τ.1 ∧
            (∀ s : Fin (2 * (k + r) + 1), (s.val < off ∨ off + r ≤ s.val) → σ.2 s = τ.2 s)) ↔
          (∀ s : Fin (2 * (k + r) + 1),
            ((s.val < off ∨ off + r ≤ s.val) → σ.1 s = τ.1 s ∧ σ.2 s = τ.2 s) ∧
            ((off ≤ s.val ∧ s.val < off + r) → σ.1 s = τ.1 s)) := by
        constructor
        · rintro ⟨h1, h2⟩ s
          exact ⟨fun hs => ⟨congrFun h1 s, h2 s hs⟩, fun _ => congrFun h1 s⟩
        · intro h
          refine ⟨funext (fun s => ?_), fun s hs => ((h s).1 hs).2⟩
          by_cases hs : s.val < off ∨ off + r ≤ s.val
          · exact ((h s).1 hs).1
          · exact (h s).2 (by omega)
      by_cases hc :
          σ.1 = τ.1 ∧
          (∀ s : Fin (2 * (k + r) + 1), (s.val < off ∨ off + r ≤ s.val) → σ.2 s = τ.2 s)
      · rw [ite_true_eq hc.1, ite_true_eq hc.2, ite_true_eq (hiff.mp hc), one_mul]
      · rw [ite_false_eq (mt hiff.mpr hc)]
        by_cases h1 : σ.1 = τ.1
        · have h2 : ¬ ∀ s : Fin (2 * (k + r) + 1), (s.val < off ∨ off + r ≤ s.val) → σ.2 s = τ.2 s :=
            fun h2 => hc ⟨h1, h2⟩
          rw [ite_false_eq h2, mul_zero]
        · rw [ite_false_eq h1, zero_mul]
  have hsum_decomp :
      localSumHam d r k p =
        ∑ t : Fin (2 * k + r),
          (tensorTwoCopy (embedSubinterval (t.val + 1) (by have := t.isLt; omega) p) 1 +
           tensorTwoCopy 1 (embedSubinterval (t.val + 1) (by have := t.isLt; omega) p)) := by
    unfold localSumHam
    ext ⟨σ₁, σ₂⟩ ⟨τ₁, τ₂⟩
    simp only [Matrix.add_apply, Matrix.sum_apply, tensorTwoCopy, Matrix.one_apply,
      Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
  let S_str : Finset (Fin (2 * k + r)) :=
    Finset.univ.filter (fun t : Fin (2 * k + r) => k ≤ t.val ∧ t.val < k + (r - 1))
  have hS_split :
      localSumHam d r k p =
        (∑ t ∈ Finset.univ \ S_str,
          (tensorTwoCopy (embedSubinterval (t.val + 1) (by have := t.isLt; omega) p) 1 +
           tensorTwoCopy 1 (embedSubinterval (t.val + 1) (by have := t.isLt; omega) p))) +
        (∑ j : Fin (r - 1),
          (localEmbedCrossTerm hr j false false p + localEmbedCrossTerm hr j true true p)) := by
    rw [hsum_decomp, ← Finset.sum_sdiff (Finset.subset_univ S_str)]
    congr 1
    symm
    refine Finset.sum_bij (fun j _ => (⟨k + j.val, by have := j.isLt; omega⟩ : Fin (2 * k + r)))
      (fun j _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by have := j.isLt; dsimp; omega⟩)
      (fun a _ b _ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
      (fun t ht => ?_) (fun j _ => ?_)
    · have hb := (Finset.mem_filter.mp ht).2
      refine ⟨⟨t.val - k, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩
    · have hoff_eq : (k + j.val) + 1 = (k + r) - (r - 1) + j.val := by omega
      have hst := hstraddle j
      have hemb : embedSubinterval (k + j.val + 1) (by have := j.isLt; omega : (k + j.val + 1) + r ≤ 2 * (k + r) + 1) p =
          embedSubinterval ((k + r) - (r - 1) + j.val) (by have := j.isLt; omega) p := by
        ext a b; unfold embedSubinterval; simp only [hoff_eq]
      dsimp only
      rw [hemb, hst.1, hst.2]
  have hsum_add_D :
      localSumHam d r k p + localCrossDiff d r k hr p =
        (∑ t ∈ Finset.univ \ S_str,
          (tensorTwoCopy (embedSubinterval (t.val + 1) (by have := t.isLt; omega) p) 1 +
           tensorTwoCopy 1 (embedSubinterval (t.val + 1) (by have := t.isLt; omega) p))) +
        (∑ j : Fin (r - 1),
          (localEmbedCrossTerm hr j false true p + localEmbedCrossTerm hr j true false p)) := by
    rw [hS_split, add_assoc]
    congr 1
    unfold localCrossDiff
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun j _ => by abel)
  rw [hsum_add_D, hS_split, Matrix.mul_add, Matrix.add_mul]
  congr 1
  · rw [Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl (fun t ht => ?_)
    have hnot : ¬ (k ≤ t.val ∧ t.val < k + (r - 1)) := by
      have h1 := (Finset.mem_sdiff.mp ht).2
      intro hc; exact h1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩)
    exact hterm t (by omega)
  · rw [Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    simp only [Matrix.mul_add, Matrix.add_mul, localSwapRightHalf_conj_crossTerm,
      Bool.not_true, Bool.not_false]

theorem localCrossDiff_isHermitian {d r k : ℕ} (hr : 1 ≤ r) {p : LocalObs d r} (hp : p.IsHermitian) :
    (localCrossDiff d r k hr p).IsHermitian := by
  have hterm : ∀ (j : Fin (r - 1)) (lc rc : Bool),
      (localEmbedCrossTerm (k := k) hr j lc rc p).IsHermitian := by
    intro j lc rc; ext ⟨σ₁, σ₂⟩ ⟨τ₁, τ₂⟩
    rw [Matrix.conjTranspose_apply]; unfold localEmbedCrossTerm; dsimp only
    have hiff :
        (∀ s : Fin (2 * (k + r) + 1),
          ((s.val < k + r - (r - 1) + j.val ∨ k + r - (r - 1) + j.val + r ≤ s.val) →
            τ₁ s = σ₁ s ∧ τ₂ s = σ₂ s) ∧
          ((k + r - (r - 1) + j.val ≤ s.val ∧ s.val < k + r - (r - 1) + j.val + r) →
            if (if s.val < k + r then lc else rc) then τ₁ s = σ₁ s else τ₂ s = σ₂ s)) ↔
        (∀ s : Fin (2 * (k + r) + 1),
          ((s.val < k + r - (r - 1) + j.val ∨ k + r - (r - 1) + j.val + r ≤ s.val) →
            σ₁ s = τ₁ s ∧ σ₂ s = τ₂ s) ∧
          ((k + r - (r - 1) + j.val ≤ s.val ∧ s.val < k + r - (r - 1) + j.val + r) →
            if (if s.val < k + r then lc else rc) then σ₁ s = τ₁ s else σ₂ s = τ₂ s)) := by
      refine forall_congr' (fun s => and_congr ?_ ?_)
      · refine imp_congr_right (fun _ => and_congr eq_comm eq_comm)
      · refine imp_congr_right (fun _ => ?_); split_ifs <;> exact eq_comm
    by_cases hc :
        ∀ s : Fin (2 * (k + r) + 1),
          ((s.val < k + r - (r - 1) + j.val ∨ k + r - (r - 1) + j.val + r ≤ s.val) →
            σ₁ s = τ₁ s ∧ σ₂ s = τ₂ s) ∧
          ((k + r - (r - 1) + j.val ≤ s.val ∧ s.val < k + r - (r - 1) + j.val + r) →
            if (if s.val < k + r then lc else rc) then σ₁ s = τ₁ s else σ₂ s = τ₂ s)
    · rw [ite_true_eq (hiff.mpr hc), ite_true_eq hc]
      have hp_entry := congrFun (congrFun hp
        (fun i : Fin r =>
          let pos : Fin (2 * (k + r) + 1) := ⟨k + r - (r - 1) + j.val + i.val, by have := j.isLt; have := i.isLt; omega⟩
          if (if pos.val < k + r then lc else rc) then σ₂ pos else σ₁ pos))
        (fun i : Fin r =>
          let pos : Fin (2 * (k + r) + 1) := ⟨k + r - (r - 1) + j.val + i.val, by have := j.isLt; have := i.isLt; omega⟩
          if (if pos.val < k + r then lc else rc) then τ₂ pos else τ₁ pos)
      simpa [Matrix.conjTranspose_apply] using hp_entry
    · rw [ite_false_eq (mt hiff.mp hc), ite_false_eq hc, star_zero]
  unfold localCrossDiff
  rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_sub, Matrix.conjTranspose_add,
    hterm j false true, hterm j true false, hterm j false false, hterm j true true]

theorem localSwapRightHalf_conj_embedTwoCopySub {d k r : ℕ}
    (X : TwoCopyObs d (2 * k + 1)) :
    localSwapRightHalf d (k + r) *
      embedTwoCopySub r (by omega : r + (2 * k + 1) ≤ 2 * (k + r) + 1) X *
      localSwapRightHalf d (k + r) =
    embedTwoCopySub r (by omega : r + (2 * k + 1) ≤ 2 * (k + r) + 1)
      (localSwapRightHalf d k * X * localSwapRightHalf d k) := by
  ext σ τ
  rw [localSwapRightHalf_conj_entry]
  unfold embedTwoCopySub localSwapRightConfig
  dsimp only
  have hcond :
      (∀ s : Fin (2 * (k + r) + 1), (s.val < r ∨ r + (2 * k + 1) ≤ s.val) →
        (if s.val < k + r then σ.1 s else σ.2 s) = (if s.val < k + r then τ.1 s else τ.2 s) ∧
        (if s.val < k + r then σ.2 s else σ.1 s) = (if s.val < k + r then τ.2 s else τ.1 s)) ↔
      (∀ s : Fin (2 * (k + r) + 1), (s.val < r ∨ r + (2 * k + 1) ≤ s.val) →
        σ.1 s = τ.1 s ∧ σ.2 s = τ.2 s) := by
    refine forall_congr' (fun s => imp_congr_right (fun _ => ?_))
    by_cases hs : s.val < k + r
    · simp [hs]
    · simp [hs, and_comm]
  by_cases hc : ∀ s : Fin (2 * (k + r) + 1), (s.val < r ∨ r + (2 * k + 1) ≤ s.val) →
      σ.1 s = τ.1 s ∧ σ.2 s = τ.2 s
  · rw [ite_true_eq (hcond.mpr hc), ite_true_eq hc, localSwapRightHalf_conj_entry]
    unfold localSwapRightConfig
    congr 1
    · apply Prod.ext
      · funext j; have hlt : r + j.val < k + r ↔ j.val < k := by omega
        simp only [hlt]
      · funext j; have hlt : r + j.val < k + r ↔ j.val < k := by omega
        simp only [hlt]
    · apply Prod.ext
      · funext j; have hlt : r + j.val < k + r ↔ j.val < k := by omega
        simp only [hlt]
      · funext j; have hlt : r + j.val < k + r ↔ j.val < k := by omega
        simp only [hlt]
  · rw [ite_false_eq (mt hcond.mp hc), ite_false_eq hc]

end UniqueGroundState1DSpectralGap
