-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import UniqueGroundState1DSpectralGap.Proofs.RCF_Suite

@[expose] public section

namespace UniqueGroundState1DSpectralGap

open scoped BigOperators Matrix ComplexOrder

/-! ## Section 7 Lower-Threshold Bridge (`Proofs/Sec7_ThresholdLowerBridge.lean`)

Connects `Proofs/Sec7_UCPAdmissibility.lean`, `Proofs/Sec7_ThresholdLowerComplete.lean`, and
`Proofs/RCF_Suite.lean` in **100% pure Mathlib** (0 external axioms, 0 sorries) to derive the
remaining 2/7 fields (`threshold_lower_witness` and `threshold_lower_complete`) of
`UniformRCFRealization canonicalRCFEncoders rcf` as a **conditional intermediate result** from
narrowed infinite-volume GNS / Bratteli–Robinson / Matsui-split / Stone-uniqueness ingredients
on **explicit domain-to-ambient maps `Dom →ₗ[ℂ] H`** (never claiming unbounded operators are
endomorphisms of their domains or total on completed GNS spaces, requiring `0 < bulkGap spec ω`
throughout, quantifying `RingInsertionEquiv` BEFORE `X` and `ψ` with ZERO marginal hypotheses
`hU_left`/`hU_right`, and deriving the generator shifts `c` and `b` from local commutator
matching + irreducible generator uniqueness rather than assuming them!):

1. **Exact operator-to-matrix Choi/Gram/residual identities on ANY complex pre-Hilbert space `H`:**
   - `twoCopyObs_eq_sum_single_tensor`: elementary-tensor decomposition of any `Y : TwoCopyObs d len`.
   - `inner_rep_eq_stateTensorChoi`: proves `⟪J₀ i, π₂ Y (J₀ j)⟫ = stateTensorChoi α (twoVecCompressionChoi off hbound ψ) Y i j`
     for EVERY `Y : TwoCopyObs d len` from agreement on elementary tensors (Section 7).
   - `norm_sq_rep_col_eq`: exact Gram and residual quadratic-form identities.
2. **Forward 2-column soundness & reverse-shift lower bound for domain-to-ambient operators
   `A_op, B_op : Dom →ₗ[ℂ] H` (Section 7):**
   - `exists_unit_vec_orth_in_C2`: unit `v : Fin 2 → ℂ` making `∑ j, v j • w j` orthogonal to `Φ_B`.
   - `forward_norm_BWv_bounds_of_hilbert_intertwining`: derives `a < ‖W v‖` and `‖B_op ⟨W v, _⟩‖ < c * γ_ring + e`.
   - `reverse_shift_lower_bound_of_admissibleEta`: derives `-e / a ≤ b` from `AdmissibleEta` and `A_op ≥ 0`.
3. **Derivation of the local sewing witness (public Eq. (4), Section 3 & Section 7):**
   - `twoCopy_swap_shift_eq_zero`: cancels the continuous-character scalar shift (`2c = 0 ⇒ c = 0`)
     from `S² = 1` and `S D S = -D` using `K₂ : Dom₂ →ₗ[ℂ] H₂` (never applying `K₂` twice!).
   - `twoCopy_swap_vac_annihilated`: derives `K₂ ⟨S Φ, _⟩ + D (S Φ) = 0` and `‖S Φ‖ = 1`.
   - `sewing_local_witness_of_twoCopy_swap_core`: derives the strict `(tlParamA, tlParamC, tlParamE)`
     two-window inequalities in `ω ⊗ ω` (public Eq. (4), Section 7) by approximating `S Φ`
     in the `K₂`-graph norm below `min (min (1 - a) (c - 1)) (e / (1 + M_D))`.
4. **Explicit inserted-ring ambient space `RingInsertAmbient` + domain submodule
   `ringInsertDomSubmodule` & derivation of forward/reverse intertwining, `AdmissibleEta` (with
   ZERO `hU_left`/`hU_right` assumptions!), and orthogonal gap bound (Section 3 & Section 7):**
   - Pure finite-dimensional right-half swap `swapRightHalf`: `S² = 1`, `Sᴴ = S`, `S D S = -D`,
     `S (H₁₂ + D) S = H₁₂`; plus `twoWindowCrossDiff_isHermitian`.
   - Pure finite-dimensional ring commutator `ringHamiltonian_comm_embedRingWindow` and
     `ringHamiltonian_sub_groundEnergy_tensor_nonneg`.
   - Explicitly constructs `RingInsertAmbient`, `ringInsertDomSubmodule`, `ringInsertFwdRep` (`π_fwd`),
     `ringInsertRevRep` (`π_rev`), `ringInsertJ0` (`J₀`), `ringInsertAOp`, `ringInsertDOp`, `ringInsertBOp`,
     and **PROVES** domain invariance, `A ≥ 0`, symmetry of `A` and `B`, `[B, π_rev Y] = π_rev ([H₁₂, Y])`,
     both forward equations, the reverse equation, **`AdmissibleEta η_rev` directly from `(B - b) π_rev(Y) Φ_B = π_rev([H₁₂, Y]) Φ_B` + `hU_gen` + `hK_nonneg`/`hK_im` (ZERO `hU_left`/`hU_right`!)**,
     and the orthogonal gap bound `(b + bulkGap spec ω) * ‖u‖ ≤ ‖B u‖`!
5. **Thin Matsui Half-Chain Split + Local Relabeling + Generic Stone / Irreducible Generator
   Uniqueness Derivation Layer (`twoCopySwapCoreData_of_matsui_swap_and_stone`,
   `ringInsertionEquiv_of_matsui_relabeling_and_stone`, `canonical_realization_of_matsui_split_and_stone`):**
   - Derives `TwoCopySwapCoreData` (`D_op`, `hSDS`, `hπ₂_Z`, `c_shift`, `hconj`) and `RingInsertionEquiv`
     (`b`, `hU_gen`) purely from Matsui local-observable intertwining + generic irreducible
     equivalent-generator scalar-shift uniqueness (PRODUCING `c` and `b` after proving matching
     local commutators!).
   - `canonical_threshold_lower_witness_of_sewing_rep` (field 6/7 `threshold_lower_witness`),
   - `canonical_threshold_lower_complete_of_face_and_sewing` (field 7/7 `threshold_lower_complete`),
   - `canonical_realization_of_sec7_external_inputs` (all 7/7 fields of `UniformRCFRealization`). -/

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
On ANY complex pre-Hilbert space `H` (no completeness required), if a linear representation
`π₂ : TwoCopyObs d len →ₗ[ℂ] (H →ₗ[ℂ] H)` and two columns `J₀ : Fin 2 → H` agree with `α ⊗ ν`
on elementary tensors `tensorTwoCopy P Q`, then for EVERY `Y : TwoCopyObs d len` and `i j : Fin 2`:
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

/-- **Exact Gram / Residual Quadratic-Form Identity on ANY Complex Pre-Hilbert Space:** -/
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

/-- Given ANY vector `Φ` and any two vectors `w 0, w 1` in a complex pre-Hilbert space `H`,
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

/-- **Forward 2-Column Soundness Inequality for Domain-to-Ambient Operators `B_op : Dom →ₗ[ℂ] H`
(Section 7 forward soundness):**
Since `Dom : Submodule ℂ H` is a subspace containing both columns `π₂ Xe (J₀ 0)` and `π₂ Xe (J₀ 1)`,
their linear combination `Wv := ∑ j : Fin 2, v j • π₂ Xe (J₀ j)` automatically lies in `Dom`, and
```
  a < ‖Wv‖ ∧ ‖B_op ⟨Wv, hWv_dom⟩‖ < c * γ_ring + e!
``` -/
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

/-- **Reverse-Shift Lower Bound `-e / a ≤ b` for a Domain-to-Ambient Operator `A_op : Dom →ₗ[ℂ] H`
(Section 7 reverse shift lower bound):**
If `A_op ≥ 0` on `Dom : Submodule ℂ H` and `A_op ⟨π_rev Xe Ω_B, hdom⟩ - b • π_rev Xe Ω_B = π_rev Z Ω_B`
with `a^2 < ‖π_rev Xe Ω_B‖^2` and `‖π_rev Z Ω_B‖^2 < e^2`, then `-e / a ≤ b`! -/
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

/-! ### Part 3: Derivation of the Local Sewing Witness (Public Eq. (4), Section 3 & Section 7) -/

/-- Two-copy GNS ambient pre-Hilbert space `H₂` with domain subspace `Dom₂ : Submodule ℂ H₂`
and genuine domain-to-ambient generator `K₂ : Dom₂ →ₗ[ℂ] H₂` (NEVER claiming `K₂` is an
endomorphism of `Dom₂` or total on a completed Hilbert space!), together with the bounded local
crossing perturbation `D_op : H₂ →ₗ[ℂ] H₂`, the unitary right-half swap involution `S : H₂ →ₗ[ℂ] H₂`
preserving `Dom₂` (`S² = 1`, `‖S u‖ = ‖u‖`, `S D S = -D`, `S K₂ S = K₂ + D + c`), and the local
graph-core property for `K₂` (Section 3 two-copy sewing). -/
structure TwoCopySwapCoreData (spec : SpinChainSpec) (ω : InfiniteLineState spec.d) where
  H₂ : Type
  instNormed : NormedAddCommGroup H₂
  instInner : InnerProductSpace ℂ H₂
  Dom₂ : Submodule ℂ H₂
  Φ : H₂
  hΦ_dom : Φ ∈ Dom₂
  hΦ_norm : ‖Φ‖ = 1
  K₂ : Dom₂ →ₗ[ℂ] H₂
  D_op : H₂ →ₗ[ℂ] H₂
  S : H₂ →ₗ[ℂ] H₂
  hK₂_vac : K₂ ⟨Φ, hΦ_dom⟩ = 0
  M_D : ℝ
  hMD_nn : 0 ≤ M_D
  hD_bound : ∀ u : H₂, ‖D_op u‖ ≤ M_D * ‖u‖
  hS_inv : ∀ u : H₂, S (S u) = u
  hS_iso : ∀ u : H₂, ‖S u‖ = ‖u‖
  hS_dom : ∀ u : H₂, u ∈ Dom₂ → S u ∈ Dom₂
  hSDS : ∀ u : H₂, S (D_op (S u)) = -D_op u
  c_shift : ℝ
  hconj : ∀ u : Dom₂,
    S (K₂ ⟨S (u : H₂), hS_dom u.1 u.2⟩) = K₂ u + D_op (u : H₂) + (c_shift : ℂ) • (u : H₂)
  π₂ : ∀ K : ℕ, TwoCopyObs spec.d (2 * K + 1) →ₗ[ℂ] (H₂ →ₗ[ℂ] H₂)
  hπ₂_dom : ∀ (K : ℕ) (Y : TwoCopyObs spec.d (2 * K + 1)) (u : H₂), u ∈ Dom₂ → π₂ K Y u ∈ Dom₂
  hπ₂_mul : ∀ (K : ℕ) (A B : TwoCopyObs spec.d (2 * K + 1)) (u : H₂),
    π₂ K (A * B) u = π₂ K A (π₂ K B u)
  hπ₂_adj : ∀ (K : ℕ) (A : TwoCopyObs spec.d (2 * K + 1)) (u v : H₂),
    inner ℂ u (π₂ K Aᴴ v) = inner ℂ (π₂ K A u) v
  hπ₂_state : ∀ (K : ℕ) (Y : TwoCopyObs spec.d (2 * K + 1)),
    inner ℂ Φ (π₂ K Y Φ) =
      twoCopyEval (tensorTwoCopy (stateDensityMatrix ω (-(K : ℤ)) (2 * K + 1))
                                 (stateDensityMatrix ω (-(K : ℤ)) (2 * K + 1))) Y
  hπ₂_Z : ∀ (k : ℕ) (X : TwoCopyObs spec.d (2 * k + 1)),
    let K_z := k + spec.r
    let X_loc := embedTwoCopySub spec.r (by omega : spec.r + (2 * k + 1) ≤ 2 * K_z + 1) X
    let Z_loc := localTwoWindowZ spec.d spec.r k spec.hr spec.p X
    K₂ ⟨π₂ K_z X_loc Φ, hπ₂_dom K_z X_loc Φ hΦ_dom⟩ + D_op (π₂ K_z X_loc Φ) = π₂ K_z Z_loc Φ
  /-- Local graph-core density for `K₂` on `Dom₂` (independent of `S`, `D`, and `(l, q)`). -/
  hcore : ∀ (v : Dom₂) (ε : ℝ), 0 < ε →
    ∃ (k : ℕ) (X : TwoCopyObs spec.d (2 * k + 1)),
      let K_z := k + spec.r
      let X_loc := embedTwoCopySub spec.r (by omega : spec.r + (2 * k + 1) ≤ 2 * K_z + 1) X
      ‖π₂ K_z X_loc Φ - (v : H₂)‖ < ε ∧
      ‖K₂ (⟨π₂ K_z X_loc Φ, hπ₂_dom K_z X_loc Φ hΦ_dom⟩ - v)‖ < ε

attribute [instance] TwoCopySwapCoreData.instNormed TwoCopySwapCoreData.instInner

/-- **Cancellation of the Continuous-Character Shift `2c = 0 ⇒ c = 0` (Section 3):**
From `S² = 1`, `S D S = -D`, `S K₂ S = K₂ + D + c` on `Dom₂ →ₗ[ℂ] H₂`, and `‖Φ‖ = 1` (`Φ ≠ 0`),
derives `c = 0` without ever applying `K₂` twice! -/
theorem twoCopy_swap_shift_eq_zero (spec : SpinChainSpec) (ω : InfiniteLineState spec.d)
    (data : TwoCopySwapCoreData spec ω) :
    data.c_shift = 0 := by
  have hΦ_ne : data.Φ ≠ 0 := by
    intro h0
    have := data.hΦ_norm
    rw [h0, norm_zero] at this
    norm_num at this
  let u₀ : data.Dom₂ := ⟨data.Φ, data.hΦ_dom⟩
  let Su₀ : data.Dom₂ := ⟨data.S data.Φ, data.hS_dom data.Φ data.hΦ_dom⟩
  have hSSu : (⟨data.S (Su₀ : data.H₂), data.hS_dom Su₀.1 Su₀.2⟩ : data.Dom₂) = u₀ :=
    Subtype.ext (data.hS_inv data.Φ)
  have h1 := data.hconj Su₀
  rw [hSSu] at h1
  have h2 := congrArg data.S h1
  rw [data.hS_inv (data.K₂ u₀), map_add, map_add, data.hconj u₀,
    data.hSDS data.Φ, map_smul, data.hS_inv data.Φ] at h2
  have h3 : ((2 * data.c_shift : ℂ)) • data.Φ = 0 := by
    have h4 : data.K₂ u₀ + data.D_op data.Φ + (data.c_shift : ℂ) • data.Φ +
        -data.D_op data.Φ + (data.c_shift : ℂ) • data.Φ =
        data.K₂ u₀ + (2 * (data.c_shift : ℂ)) • data.Φ := by
      rw [two_mul, add_smul]
      abel
    rw [h4] at h2
    exact (add_right_cancel (b := data.K₂ u₀) (by rw [zero_add, add_comm]; exact h2)).symm
  rcases smul_eq_zero.mp h3 with h2c | h0
  · have hcC : (data.c_shift : ℂ) = 0 := (mul_eq_zero.mp h2c).resolve_left (by norm_num)
    exact Complex.ofReal_eq_zero.mp hcC
  · exact absurd h0 hΦ_ne

/-- **Annihilation of `S Φ` by `K₂ + D` (`K₂ ⟨S Φ, _⟩ + D (S Φ) = 0`, after the scalar cancellation in Section 3):** -/
theorem twoCopy_swap_vac_annihilated (spec : SpinChainSpec) (ω : InfiniteLineState spec.d)
    (data : TwoCopySwapCoreData spec ω) :
    data.K₂ ⟨data.S data.Φ, data.hS_dom data.Φ data.hΦ_dom⟩ + data.D_op (data.S data.Φ) = 0 ∧
    ‖data.S data.Φ‖ = 1 := by
  have hc0 := twoCopy_swap_shift_eq_zero spec ω data
  let Su₀ : data.Dom₂ := ⟨data.S data.Φ, data.hS_dom data.Φ data.hΦ_dom⟩
  have hSSu : (⟨data.S (Su₀ : data.H₂), data.hS_dom Su₀.1 Su₀.2⟩ : data.Dom₂) =
      ⟨data.Φ, data.hΦ_dom⟩ := Subtype.ext (data.hS_inv data.Φ)
  have h := data.hconj Su₀
  rw [hSSu, data.hK₂_vac, map_zero, hc0, Complex.ofReal_zero, zero_smul, add_zero] at h
  exact ⟨h.symm, by rw [data.hS_iso, data.hΦ_norm]⟩

/-- **Derivation of the Local Sewing Witness (Public Eq. (4), Section 3 & Section 7):**
Cancels `c = 0` via `twoCopy_swap_shift_eq_zero`, obtains `K₂ ⟨S Φ, _⟩ + D (S Φ) = 0` and
`‖S Φ‖ = 1`, and approximates `S Φ` in the `K₂`-graph norm below
`min (min (1 - a) (c - 1)) (e / (1 + M_D))` to produce a local two-window witness `X` satisfying
the strict `(tlParamA l q, tlParamC l q, tlParamE l q)` inequalities in `ω ⊗ ω`! -/
theorem sewing_local_witness_of_twoCopy_swap_core (spec : SpinChainSpec)
    (ω : InfiniteLineState spec.d) (data : TwoCopySwapCoreData spec ω)
    (l q : ℚ) (hl : 0 < l) (hlq : l < q) :
    ∃ (k : ℕ) (X : TwoCopyObs spec.d (2 * k + 1)),
      let K_z := k + spec.r
      let ρ_prod := tensorTwoCopy (stateDensityMatrix ω (-(K_z : ℤ)) (2 * K_z + 1))
                                  (stateDensityMatrix ω (-(K_z : ℤ)) (2 * K_z + 1))
      let X_loc := embedTwoCopySub spec.r (by omega : spec.r + (2 * k + 1) ≤ 2 * K_z + 1) X
      let Z_loc := localTwoWindowZ spec.d spec.r k spec.hr spec.p X
      (tlParamA l q : ℝ) ^ 2 < (twoCopyEval ρ_prod (X_locᴴ * X_loc)).re ∧
      (twoCopyEval ρ_prod (X_locᴴ * X_loc)).re < (tlParamC l q : ℝ) ^ 2 ∧
      (twoCopyEval ρ_prod (Z_locᴴ * Z_loc)).re < (tlParamE l q : ℝ) ^ 2 := by
  obtain ⟨ha0, ha1, hc1, he0, _⟩ := tlParam_bounds hl hlq
  set a : ℝ := (tlParamA l q : ℝ)
  set c : ℝ := (tlParamC l q : ℝ)
  set e : ℝ := (tlParamE l q : ℝ)
  obtain ⟨hSΦ_ann, hSΦ_norm⟩ := twoCopy_swap_vac_annihilated spec ω data
  have h1MD_pos : 0 < 1 + data.M_D := by linarith [data.hMD_nn]
  let δ : ℝ := min (min (1 - a) (c - 1)) (e / (1 + data.M_D))
  have hδ_pos : 0 < δ :=
    lt_min (lt_min (by linarith) (by linarith)) (div_pos he0 h1MD_pos)
  let Su₀ : data.Dom₂ := ⟨data.S data.Φ, data.hS_dom data.Φ data.hΦ_dom⟩
  obtain ⟨k, X, hnorm_err, hK_err⟩ := data.hcore Su₀ δ hδ_pos
  refine ⟨k, X, ?_⟩
  dsimp only
  let K_z := k + spec.r
  let ρ_prod := tensorTwoCopy (stateDensityMatrix ω (-(K_z : ℤ)) (2 * K_z + 1))
                              (stateDensityMatrix ω (-(K_z : ℤ)) (2 * K_z + 1))
  let X_loc := embedTwoCopySub spec.r (by omega : spec.r + (2 * k + 1) ≤ 2 * K_z + 1) X
  let Z_loc := localTwoWindowZ spec.d spec.r k spec.hr spec.p X
  let u : data.H₂ := data.π₂ K_z X_loc data.Φ
  let hu_dom : u ∈ data.Dom₂ := data.hπ₂_dom K_z X_loc data.Φ data.hΦ_dom
  have hu_sq : ‖u‖ ^ 2 = (twoCopyEval ρ_prod (X_locᴴ * X_loc)).re := by
    have h1 : inner ℂ u u = twoCopyEval ρ_prod (X_locᴴ * X_loc) := by
      dsimp only [u]
      rw [← data.hπ₂_adj K_z X_loc data.Φ (data.π₂ K_z X_loc data.Φ),
        ← data.hπ₂_mul K_z X_locᴴ X_loc data.Φ, data.hπ₂_state K_z]
    have hre := congrArg Complex.re h1
    rw [inner_self_re_eq_norm_sq_sec7] at hre
    exact hre
  have hz_sq : ‖data.K₂ ⟨u, hu_dom⟩ + data.D_op u‖ ^ 2 = (twoCopyEval ρ_prod (Z_locᴴ * Z_loc)).re := by
    have hz_eq : data.K₂ ⟨u, hu_dom⟩ + data.D_op u = data.π₂ K_z Z_loc data.Φ := data.hπ₂_Z k X
    rw [hz_eq]
    have h1 : inner ℂ (data.π₂ K_z Z_loc data.Φ) (data.π₂ K_z Z_loc data.Φ) =
        twoCopyEval ρ_prod (Z_locᴴ * Z_loc) := by
      rw [← data.hπ₂_adj K_z Z_loc data.Φ (data.π₂ K_z Z_loc data.Φ),
        ← data.hπ₂_mul K_z Z_locᴴ Z_loc data.Φ, data.hπ₂_state K_z]
    have hre := congrArg Complex.re h1
    rw [inner_self_re_eq_norm_sq_sec7] at hre
    exact hre
  have hδ_a : δ ≤ 1 - a := le_trans (min_le_left _ _) (min_le_left _ _)
  have hδ_c : δ ≤ c - 1 := le_trans (min_le_left _ _) (min_le_right _ _)
  have hδ_e : (1 + data.M_D) * δ ≤ e := (le_div_iff₀' h1MD_pos).mp (min_le_right _ _)
  have hu_gt_a : a < ‖u‖ := by
    have htri : ‖data.S data.Φ‖ ≤ ‖u‖ + ‖u - data.S data.Φ‖ := by
      have := norm_sub_le u (u - data.S data.Φ)
      simpa using this
    linarith [hSΦ_norm, hnorm_err, hδ_a]
  have hu_lt_c : ‖u‖ < c := by
    have htri : ‖u‖ ≤ ‖data.S data.Φ‖ + ‖u - data.S data.Φ‖ := by
      have := norm_add_le (data.S data.Φ) (u - data.S data.Φ)
      simpa [add_sub_cancel] using this
    linarith [hSΦ_norm, hnorm_err, hδ_c]
  have hz_lt_e : ‖data.K₂ ⟨u, hu_dom⟩ + data.D_op u‖ < e := by
    have hdiff : data.K₂ ⟨u, hu_dom⟩ + data.D_op u =
        data.K₂ (⟨u, hu_dom⟩ - Su₀) + data.D_op (u - data.S data.Φ) := by
      rw [map_sub, map_sub]
      calc data.K₂ ⟨u, hu_dom⟩ + data.D_op u
          = data.K₂ ⟨u, hu_dom⟩ + data.D_op u - (data.K₂ Su₀ + data.D_op (data.S data.Φ)) := by
            rw [hSΦ_ann, sub_zero]
        _ = (data.K₂ ⟨u, hu_dom⟩ - data.K₂ Su₀) + (data.D_op u - data.D_op (data.S data.Φ)) := by
            abel
    rw [hdiff]
    have hD_le : ‖data.D_op (u - data.S data.Φ)‖ ≤ data.M_D * δ := by
      calc ‖data.D_op (u - data.S data.Φ)‖
          ≤ data.M_D * ‖u - data.S data.Φ‖ := data.hD_bound _
        _ ≤ data.M_D * δ := mul_le_mul_of_nonneg_left (le_of_lt hnorm_err) data.hMD_nn
    have htri : ‖data.K₂ (⟨u, hu_dom⟩ - Su₀) + data.D_op (u - data.S data.Φ)‖ ≤
        ‖data.K₂ (⟨u, hu_dom⟩ - Su₀)‖ + ‖data.D_op (u - data.S data.Φ)‖ := norm_add_le _ _
    nlinarith [hK_err, hD_le, hδ_e]
  refine ⟨?_, ?_, ?_⟩
  · rw [← hu_sq]; nlinarith [ha0, hu_gt_a]
  · rw [← hu_sq]; nlinarith [norm_nonneg u, hu_lt_c]
  · rw [← hz_sq]; nlinarith [norm_nonneg (data.K₂ ⟨u, hu_dom⟩ + data.D_op u), hz_lt_e]

/-! ### Part 4: Explicit Inserted-Ring Ambient Space + Domain Submodule & Derivations
(Section 3 & Section 7) -/

/-! #### Part 4a: Pure Finite-Dimensional Right-Half Swap, Ring Commutator, and Symmetry Invariance -/

/-- Swap the right half (`s ≥ 2 * m`) between copy 1 and copy 2 of a two-copy configuration on
`I = [0, 4m]` (length `m + (2m + 1) + m`). -/
def swapRightConfig (d m : ℕ)
    (σ : (Fin (m + (2 * m + 1) + m) → Fin d) × (Fin (m + (2 * m + 1) + m) → Fin d)) :
    (Fin (m + (2 * m + 1) + m) → Fin d) × (Fin (m + (2 * m + 1) + m) → Fin d) :=
  (fun s => if s.val < 2 * m then σ.1 s else σ.2 s,
   fun s => if s.val < 2 * m then σ.2 s else σ.1 s)

theorem swapRightConfig_invol (d m : ℕ)
    (σ : (Fin (m + (2 * m + 1) + m) → Fin d) × (Fin (m + (2 * m + 1) + m) → Fin d)) :
    swapRightConfig d m (swapRightConfig d m σ) = σ := by
  rcases σ with ⟨σ₁, σ₂⟩
  ext s <;> dsimp [swapRightConfig] <;> split_ifs <;> rfl

/-- Explicit finite-dimensional unitary permutation matrix swapping the right halves (`s ≥ 2m`)
of copy 1 and copy 2 on `I × I`. -/
def swapRightHalf (d m : ℕ) : TwoCopyObs d (m + (2 * m + 1) + m) :=
  fun σ τ => if τ = swapRightConfig d m σ then 1 else 0

theorem swapRightHalf_conj_apply {d m : ℕ} (Y : TwoCopyObs d (m + (2 * m + 1) + m))
    (σ τ : (Fin (m + (2 * m + 1) + m) → Fin d) × (Fin (m + (2 * m + 1) + m) → Fin d)) :
    (swapRightHalf d m * Y * swapRightHalf d m) σ τ =
      Y (swapRightConfig d m σ) (swapRightConfig d m τ) := by
  rw [Matrix.mul_apply]
  have h1 : ∀ ρ, (swapRightHalf d m * Y) σ ρ = Y (swapRightConfig d m σ) ρ := by
    intro ρ
    rw [Matrix.mul_apply]
    simp only [swapRightHalf]
    rw [Finset.sum_eq_single (swapRightConfig d m σ)]
    · simp
    · intro x _ hx; simp [hx]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [h1, swapRightHalf]
  rw [Finset.sum_eq_single (swapRightConfig d m τ)]
  · rw [swapRightConfig_invol]; simp
  · intro x _ hx
    have hne : τ ≠ swapRightConfig d m x := by
      intro h; apply hx; rw [h, swapRightConfig_invol]
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem swapRightHalf_mul_self (d m : ℕ) :
    swapRightHalf d m * swapRightHalf d m = 1 := by
  ext σ τ
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [swapRightHalf]
  rw [Finset.sum_eq_single (swapRightConfig d m σ)]
  · rw [swapRightConfig_invol]; simp [eq_comm]
  · intro x _ hx; simp [hx]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem swapRightHalf_conjTranspose (d m : ℕ) :
    (swapRightHalf d m)ᴴ = swapRightHalf d m := by
  ext σ τ
  simp only [Matrix.conjTranspose_apply, swapRightHalf]
  by_cases h : τ = swapRightConfig d m σ
  · subst h; rw [swapRightConfig_invol]; simp
  · have h' : σ ≠ swapRightConfig d m τ := by
      intro hEq; apply h; rw [hEq, swapRightConfig_invol]
    simp [h, h']

private theorem ite_true_eq {α : Type*} {P : Prop} [Decidable P] (h : P) (a b : α) :
    (if P then a else b) = a := ite_eq_left_iff.mpr (fun hn => absurd h hn)

private theorem ite_false_eq {α : Type*} {P : Prop} [Decidable P] (h : ¬P) (a b : α) :
    (if P then a else b) = b := ite_eq_right_iff.mpr (fun hp => absurd hp h)

private theorem dite_true_eq {α : Type*} {P : Prop} [Decidable P] (h : P)
    (a : P → α) (b : ¬P → α) : (if hp : P then a hp else b hp) = a h := by
  simp only [h, ↓reduceDIte]

private theorem dite_false_eq {α : Type*} {P : Prop} [Decidable P] (h : ¬P)
    (a : P → α) (b : ¬P → α) : (if hp : P then a hp else b hp) = b h := by
  simp only [h, ↓reduceDIte]

private theorem mat_conj_mul_sec7 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S A B : Matrix ι ι ℂ) (hS2 : S * S = 1) :
    (S * A * S) * (S * B * S) = S * (A * B) * S := by
  calc (S * A * S) * (S * B * S)
      = S * A * (S * S) * B * S := by simp only [Matrix.mul_assoc]
    _ = S * (A * B) * S := by rw [hS2, Matrix.mul_one]; simp only [Matrix.mul_assoc]

private theorem mat_conj_invol_sec7 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S A : Matrix ι ι ℂ) (hS2 : S * S = 1) :
    S * (S * A * S) * S = A := by
  calc S * (S * A * S) * S
      = (S * S) * A * (S * S) := by simp only [Matrix.mul_assoc]
    _ = A := by rw [hS2, Matrix.one_mul, Matrix.mul_one]

/-- Conjugating `embedCrossTerm` by `swapRightHalf` flips `rightCopy` while preserving `leftCopy`. -/
theorem swapRightHalf_conj_embedCrossTerm {d r m : ℕ} (hr : 1 ≤ r) (hrm : r ≤ m)
    (j : Fin (r - 1)) (lc rc : Bool) (p : LocalObs d r) :
    swapRightHalf d m * embedCrossTerm hr hrm j lc rc p * swapRightHalf d m =
      embedCrossTerm hr hrm j lc (!rc) p := by
  ext σ τ
  rw [swapRightHalf_conj_apply]
  unfold embedCrossTerm
  dsimp only
  have hcond :
      (∀ s : Fin (m + (2 * m + 1) + m),
        ((s.val < 2 * m - (r - 1) + j.val ∨ 2 * m - (r - 1) + j.val + r ≤ s.val) →
          (swapRightConfig d m σ).1 s = (swapRightConfig d m τ).1 s ∧
          (swapRightConfig d m σ).2 s = (swapRightConfig d m τ).2 s) ∧
        ((2 * m - (r - 1) + j.val ≤ s.val ∧ s.val < 2 * m - (r - 1) + j.val + r) →
          if (if s.val < 2 * m then lc else rc) = true
          then (swapRightConfig d m σ).1 s = (swapRightConfig d m τ).1 s
          else (swapRightConfig d m σ).2 s = (swapRightConfig d m τ).2 s)) ↔
      (∀ s : Fin (m + (2 * m + 1) + m),
        ((s.val < 2 * m - (r - 1) + j.val ∨ 2 * m - (r - 1) + j.val + r ≤ s.val) →
          σ.1 s = τ.1 s ∧ σ.2 s = τ.2 s) ∧
        ((2 * m - (r - 1) + j.val ≤ s.val ∧ s.val < 2 * m - (r - 1) + j.val + r) →
          if (if s.val < 2 * m then lc else !rc) = true
          then σ.1 s = τ.1 s else σ.2 s = τ.2 s)) := by
    refine forall_congr' (fun s => and_congr ?_ ?_)
    · refine imp_congr_right (fun _ => ?_)
      dsimp only [swapRightConfig]
      by_cases hs : s.val < 2 * m
      · simp [hs]
      · simp [hs, and_comm]
    · refine imp_congr_right (fun _ => ?_)
      dsimp only [swapRightConfig]
      by_cases hs : s.val < 2 * m
      · simp [hs]
      · cases rc <;> simp [hs]
  by_cases hc :
      ∀ s : Fin (m + (2 * m + 1) + m),
        ((s.val < 2 * m - (r - 1) + j.val ∨ 2 * m - (r - 1) + j.val + r ≤ s.val) →
          σ.1 s = τ.1 s ∧ σ.2 s = τ.2 s) ∧
        ((2 * m - (r - 1) + j.val ≤ s.val ∧ s.val < 2 * m - (r - 1) + j.val + r) →
          if (if s.val < 2 * m then lc else !rc) = true
          then σ.1 s = τ.1 s else σ.2 s = τ.2 s)
  · rw [ite_true_eq (hcond.mpr hc), ite_true_eq hc]
    congr 1 <;> ext i <;>
    · dsimp only [swapRightConfig]
      by_cases hs : 2 * m - (r - 1) + j.val + i.val < 2 * m
      · simp [hs]
      · cases rc <;> simp [hs]
  · rw [ite_false_eq (fun h => hc (hcond.mp h)), ite_false_eq hc]

/-- **Exact finite-dimensional identity `S D S = -D` for `twoWindowCrossDiff`:** -/
theorem swapRightHalf_conj_crossDiff {d r m : ℕ} (hr : 1 ≤ r) (hrm : r ≤ m) (p : LocalObs d r) :
    swapRightHalf d m * twoWindowCrossDiff d r m hr hrm p * swapRightHalf d m =
      -twoWindowCrossDiff d r m hr hrm p := by
  unfold twoWindowCrossDiff
  rw [Matrix.mul_sum, Matrix.sum_mul, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
    swapRightHalf_conj_embedCrossTerm, Bool.not_true, Bool.not_false]
  abel

private theorem ite_ite_zero_eq_zero {P Q : Prop} [Decidable P] [Decidable Q]
    (h : ¬(P ∧ Q)) (x : ℂ) :
    (if P then (if Q then x else 0) else 0) = 0 := by
  by_cases hP : P
  · rw [ite_true_eq hP, ite_false_eq (fun hQ => h ⟨hP, hQ⟩)]
  · rw [ite_false_eq hP]

private theorem ite_ite_zero_eq_zero_comm {P Q : Prop} [Decidable P] [Decidable Q]
    (h : ¬(P ∧ Q)) (x : ℂ) :
    (if Q then (if P then x else 0) else 0) = 0 := by
  by_cases hQ : Q
  · rw [ite_true_eq hQ, ite_false_eq (fun hP => h ⟨hP, hQ⟩)]
  · rw [ite_false_eq hQ]

/-- **Exact finite-dimensional identity `S (H₁₂ + D) S = H₁₂` on `I × I`:** -/
theorem swapRightHalf_conj_sumHam_add_crossDiff {d r m : ℕ} (hr : 1 ≤ r) (hrm : r ≤ m)
    (p : LocalObs d r) :
    swapRightHalf d m * (twoWindowSumHam d r m hr hrm p + twoWindowCrossDiff d r m hr hrm p) *
      swapRightHalf d m =
      twoWindowSumHam d r m hr hrm p := by
  let E (j : Fin (2 * m + r)) : LocalObs d (m + (2 * m + 1) + m) :=
    embedSubinterval (m - (r - 1) + j.val) (commOnI_bound hr hrm j) p
  let T1 (j : Fin (2 * m + r)) : TwoCopyObs d (m + (2 * m + 1) + m) :=
    tensorTwoCopy (E j) 1
  let T2 (j : Fin (2 * m + r)) : TwoCopyObs d (m + (2 * m + 1) + m) :=
    tensorTwoCopy 1 (E j)
  have hsumHam : twoWindowSumHam d r m hr hrm p = ∑ j : Fin (2 * m + r), (T1 j + T2 j) := by
    ext ⟨σ₁, σ₂⟩ ⟨τ₁, τ₂⟩
    simp only [twoWindowSumHam, meetingHamOnI, Matrix.sum_apply, Matrix.add_apply,
      T1, T2, E, tensorTwoCopy, Matrix.one_apply, mul_ite, mul_one, mul_zero,
      ite_mul, one_mul, zero_mul, Finset.sum_add_distrib]
    congr 1
    · by_cases h : σ₂ = τ₂ <;> simp [h]
    · by_cases h : σ₁ = τ₁ <;> simp [h]
  have hcross_ff : ∀ t : Fin (r - 1),
      T1 ⟨m + t.val, by have := t.isLt; omega⟩ = embedCrossTerm hr hrm t false false p := by
    intro t
    ext ⟨σ₁, σ₂⟩ ⟨τ₁, τ₂⟩
    have hst : m - (r - 1) + (m + t.val) = 2 * m - (r - 1) + t.val := by omega
    simp only [T1, E, tensorTwoCopy, embedSubinterval, Matrix.one_apply, embedCrossTerm,
      mul_ite, mul_one, mul_zero, hst, ite_self, Bool.false_eq_true, ↓reduceIte]
    by_cases h :
        (∀ s : Fin (m + (2 * m + 1) + m),
          ((s.val < 2 * m - (r - 1) + t.val ∨ 2 * m - (r - 1) + t.val + r ≤ s.val) →
            σ₁ s = τ₁ s ∧ σ₂ s = τ₂ s) ∧
          ((2 * m - (r - 1) + t.val ≤ s.val ∧ s.val < 2 * m - (r - 1) + t.val + r) →
            σ₂ s = τ₂ s))
    · have h2 : σ₂ = τ₂ := by
        funext s
        by_cases hs : s.val < 2 * m - (r - 1) + t.val ∨ 2 * m - (r - 1) + t.val + r ≤ s.val
        · exact ((h s).1 hs).2
        · exact (h s).2 (by omega)
      have h1 : ∀ k : Fin (m + (2 * m + 1) + m),
          (k.val < 2 * m - (r - 1) + t.val ∨ 2 * m - (r - 1) + t.val + r ≤ k.val) → σ₁ k = τ₁ k :=
        fun k hk => ((h k).1 hk).1
      rw [ite_true_eq h2, ite_true_eq h1, ite_true_eq h]
    · rw [ite_false_eq h]
      by_cases h2 : σ₂ = τ₂
      · rw [ite_true_eq h2]
        by_cases h1 : ∀ k : Fin (m + (2 * m + 1) + m),
            (k.val < 2 * m - (r - 1) + t.val ∨ 2 * m - (r - 1) + t.val + r ≤ k.val) → σ₁ k = τ₁ k
        · exfalso; apply h; intro s
          exact ⟨fun hs => ⟨h1 s hs, congrFun h2 s⟩, fun _ => congrFun h2 s⟩
        · rw [ite_false_eq h1]
      · rw [ite_false_eq h2]
  have hcross_tt : ∀ t : Fin (r - 1),
      T2 ⟨m + t.val, by have := t.isLt; omega⟩ = embedCrossTerm hr hrm t true true p := by
    intro t
    ext ⟨σ₁, σ₂⟩ ⟨τ₁, τ₂⟩
    have hst : m - (r - 1) + (m + t.val) = 2 * m - (r - 1) + t.val := by omega
    simp only [T2, E, tensorTwoCopy, embedSubinterval, Matrix.one_apply, embedCrossTerm,
      ite_mul, one_mul, zero_mul, hst, ite_self, ↓reduceIte]
    by_cases h :
        (∀ s : Fin (m + (2 * m + 1) + m),
          ((s.val < 2 * m - (r - 1) + t.val ∨ 2 * m - (r - 1) + t.val + r ≤ s.val) →
            σ₁ s = τ₁ s ∧ σ₂ s = τ₂ s) ∧
          ((2 * m - (r - 1) + t.val ≤ s.val ∧ s.val < 2 * m - (r - 1) + t.val + r) →
            σ₁ s = τ₁ s))
    · have h1 : σ₁ = τ₁ := by
        funext s
        by_cases hs : s.val < 2 * m - (r - 1) + t.val ∨ 2 * m - (r - 1) + t.val + r ≤ s.val
        · exact ((h s).1 hs).1
        · exact (h s).2 (by omega)
      have h2 : ∀ k : Fin (m + (2 * m + 1) + m),
          (k.val < 2 * m - (r - 1) + t.val ∨ 2 * m - (r - 1) + t.val + r ≤ k.val) → σ₂ k = τ₂ k :=
        fun k hk => ((h k).1 hk).2
      rw [ite_true_eq h1, ite_true_eq h2, ite_true_eq h]
    · rw [ite_false_eq h]
      by_cases h1 : σ₁ = τ₁
      · rw [ite_true_eq h1]
        by_cases h2 : ∀ k : Fin (m + (2 * m + 1) + m),
            (k.val < 2 * m - (r - 1) + t.val ∨ 2 * m - (r - 1) + t.val + r ≤ k.val) → σ₂ k = τ₂ k
        · exfalso; apply h; intro s
          exact ⟨fun hs => ⟨congrFun h1 s, h2 s hs⟩, fun _ => congrFun h1 s⟩
        · rw [ite_false_eq h2]
      · rw [ite_false_eq h1]
  let term (j : Fin (2 * m + r)) : TwoCopyObs d (m + (2 * m + 1) + m) :=
    if hj : m ≤ j.val ∧ j.val < m + (r - 1) then
      embedCrossTerm hr hrm ⟨j.val - m, by omega⟩ false true p +
      embedCrossTerm hr hrm ⟨j.val - m, by omega⟩ true false p
    else T1 j + T2 j
  have hcomb : twoWindowSumHam d r m hr hrm p + twoWindowCrossDiff d r m hr hrm p =
      ∑ j : Fin (2 * m + r), term j := by
    rw [hsumHam]
    unfold twoWindowCrossDiff
    have hdiff_eq :
        ∑ t : Fin (r - 1),
          (embedCrossTerm hr hrm t false true p + embedCrossTerm hr hrm t true false p -
           embedCrossTerm hr hrm t false false p - embedCrossTerm hr hrm t true true p) =
        ∑ j : Fin (2 * m + r),
          if hj : m ≤ j.val ∧ j.val < m + (r - 1) then
            (embedCrossTerm hr hrm ⟨j.val - m, by omega⟩ false true p +
             embedCrossTerm hr hrm ⟨j.val - m, by omega⟩ true false p -
             embedCrossTerm hr hrm ⟨j.val - m, by omega⟩ false false p -
             embedCrossTerm hr hrm ⟨j.val - m, by omega⟩ true true p)
          else 0 := by
      let S_cross : Finset (Fin (2 * m + r)) :=
        Finset.univ.filter (fun j : Fin (2 * m + r) => m ≤ j.val ∧ j.val < m + (r - 1))
      have hsub :
          ∑ j : Fin (2 * m + r),
            (if hj : m ≤ j.val ∧ j.val < m + (r - 1) then
              (embedCrossTerm hr hrm ⟨j.val - m, by omega⟩ false true p +
               embedCrossTerm hr hrm ⟨j.val - m, by omega⟩ true false p -
               embedCrossTerm hr hrm ⟨j.val - m, by omega⟩ false false p -
               embedCrossTerm hr hrm ⟨j.val - m, by omega⟩ true true p)
            else 0) =
          ∑ j ∈ S_cross,
            (if hj : m ≤ j.val ∧ j.val < m + (r - 1) then
              (embedCrossTerm hr hrm ⟨j.val - m, by omega⟩ false true p +
               embedCrossTerm hr hrm ⟨j.val - m, by omega⟩ true false p -
               embedCrossTerm hr hrm ⟨j.val - m, by omega⟩ false false p -
               embedCrossTerm hr hrm ⟨j.val - m, by omega⟩ true true p)
            else 0) := by
        symm
        refine Finset.sum_subset (Finset.subset_univ S_cross) (fun j _ hj => ?_)
        have hnot : ¬(m ≤ j.val ∧ j.val < m + (r - 1)) := fun h =>
          hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩)
        simp only [hnot, ↓reduceDIte]
      rw [hsub]
      refine Finset.sum_bij (fun t _ => (⟨m + t.val, by have := t.isLt; omega⟩ : Fin (2 * m + r)))
        (fun t _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by have := t.isLt; dsimp only; omega⟩)
        (fun t₁ _ t₂ _ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
        (fun j hj => ?_) (fun t _ => ?_)
      · have hbounds := (Finset.mem_filter.mp hj).2
        refine ⟨⟨j.val - m, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩
      · have hbounds : m ≤ m + t.val ∧ m + t.val < m + (r - 1) := by have := t.isLt; omega
        have hsub : (⟨m + t.val - m, by have := t.isLt; omega⟩ : Fin (r - 1)) = t :=
          Fin.ext (by dsimp; omega)
        rw [dite_true_eq hbounds, hsub]
    rw [hdiff_eq, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    dsimp only [term]
    by_cases hj : m ≤ j.val ∧ j.val < m + (r - 1)
    · rw [dite_true_eq hj, dite_true_eq hj]
      have hj_eq : (⟨m + (j.val - m), by omega⟩ : Fin (2 * m + r)) = j := Fin.ext (by dsimp; omega)
      have hff := hcross_ff ⟨j.val - m, by omega⟩
      have htt := hcross_tt ⟨j.val - m, by omega⟩
      simp only [hj_eq] at hff htt
      rw [← hff, ← htt]
      abel
    · rw [dite_false_eq hj, dite_false_eq hj, add_zero]
  rw [hcomb, hsumHam, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  dsimp only [term]
  by_cases hj : m ≤ j.val ∧ j.val < m + (r - 1)
  · rw [dite_true_eq hj, Matrix.mul_add, Matrix.add_mul,
      swapRightHalf_conj_embedCrossTerm, swapRightHalf_conj_embedCrossTerm]
    simp only [Bool.not_true, Bool.not_false]
    have hj_eq : (⟨m + (j.val - m), by omega⟩ : Fin (2 * m + r)) = j := Fin.ext (by dsimp; omega)
    have hff := hcross_ff ⟨j.val - m, by omega⟩
    have htt := hcross_tt ⟨j.val - m, by omega⟩
    simp only [hj_eq] at hff htt
    rw [← hff, ← htt]
  · rw [dite_false_eq hj]
    ext ⟨σ₁, σ₂⟩ ⟨τ₁, τ₂⟩
    rw [swapRightHalf_conj_apply]
    simp only [Matrix.add_apply, T1, T2, E, tensorTwoCopy, embedSubinterval, Matrix.one_apply,
      mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul]
    by_cases hleft : j.val < m
    · have hlt2m : m - (r - 1) + j.val + r ≤ 2 * m := by omega
      have h1_iff :
          (swapRightConfig d m (σ₁, σ₂)).2 = (swapRightConfig d m (τ₁, τ₂)).2 ∧
          (∀ k : Fin (m + (2 * m + 1) + m),
            (k.val < m - (r - 1) + j.val ∨ m - (r - 1) + j.val + r ≤ k.val) →
              (swapRightConfig d m (σ₁, σ₂)).1 k = (swapRightConfig d m (τ₁, τ₂)).1 k) ↔
          σ₂ = τ₂ ∧
          (∀ k : Fin (m + (2 * m + 1) + m),
            (k.val < m - (r - 1) + j.val ∨ m - (r - 1) + j.val + r ≤ k.val) → σ₁ k = τ₁ k) := by
        constructor
        · rintro ⟨h2, h1⟩
          refine ⟨?_, ?_⟩
          · funext s
            by_cases hs : s.val < 2 * m
            · have := congrFun h2 s; simpa [swapRightConfig, hs] using this
            · have hs_out : m - (r - 1) + j.val + r ≤ s.val := by omega
              have := h1 s (Or.inr hs_out); simpa [swapRightConfig, hs] using this
          · intro k hk
            by_cases hs : k.val < 2 * m
            · have := h1 k hk; simpa [swapRightConfig, hs] using this
            · have := congrFun h2 k; simpa [swapRightConfig, hs] using this
        · rintro ⟨h2, h1⟩
          refine ⟨?_, ?_⟩
          · funext s
            by_cases hs : s.val < 2 * m
            · simp [swapRightConfig, hs, h2]
            · have hs_out : m - (r - 1) + j.val + r ≤ s.val := by omega
              simp [swapRightConfig, hs, h1 s (Or.inr hs_out)]
          · intro k hk
            by_cases hs : k.val < 2 * m
            · simp [swapRightConfig, hs, h1 k hk]
            · simp [swapRightConfig, hs, h2]
      have h2_iff :
          (swapRightConfig d m (σ₁, σ₂)).1 = (swapRightConfig d m (τ₁, τ₂)).1 ∧
          (∀ k : Fin (m + (2 * m + 1) + m),
            (k.val < m - (r - 1) + j.val ∨ m - (r - 1) + j.val + r ≤ k.val) →
              (swapRightConfig d m (σ₁, σ₂)).2 k = (swapRightConfig d m (τ₁, τ₂)).2 k) ↔
          σ₁ = τ₁ ∧
          (∀ k : Fin (m + (2 * m + 1) + m),
            (k.val < m - (r - 1) + j.val ∨ m - (r - 1) + j.val + r ≤ k.val) → σ₂ k = τ₂ k) := by
        constructor
        · rintro ⟨h1, h2⟩
          refine ⟨?_, ?_⟩
          · funext s
            by_cases hs : s.val < 2 * m
            · have := congrFun h1 s; simpa [swapRightConfig, hs] using this
            · have hs_out : m - (r - 1) + j.val + r ≤ s.val := by omega
              have := h2 s (Or.inr hs_out); simpa [swapRightConfig, hs] using this
          · intro k hk
            by_cases hs : k.val < 2 * m
            · have := h2 k hk; simpa [swapRightConfig, hs] using this
            · have := congrFun h1 k; simpa [swapRightConfig, hs] using this
        · rintro ⟨h1, h2⟩
          refine ⟨?_, ?_⟩
          · funext s
            by_cases hs : s.val < 2 * m
            · simp [swapRightConfig, hs, h1]
            · have hs_out : m - (r - 1) + j.val + r ≤ s.val := by omega
              simp [swapRightConfig, hs, h2 s (Or.inr hs_out)]
          · intro k hk
            by_cases hs : k.val < 2 * m
            · simp [swapRightConfig, hs, h2 k hk]
            · simp [swapRightConfig, hs, h1]
      congr 1
      · by_cases hL : σ₂ = τ₂ ∧ ∀ k : Fin (m + (2 * m + 1) + m),
            (k.val < m - (r - 1) + j.val ∨ m - (r - 1) + j.val + r ≤ k.val) → σ₁ k = τ₁ k
        · obtain ⟨h2', h1'⟩ := h1_iff.mpr hL
          rw [ite_true_eq h2', ite_true_eq h1', ite_true_eq hL.1, ite_true_eq hL.2]
          congr 1 <;> funext i <;>
          · have hi : m - (r - 1) + j.val + i.val < 2 * m := by have := i.isLt; omega
            simp [swapRightConfig, hi]
        · have hL' : ¬((swapRightConfig d m (σ₁, σ₂)).2 = (swapRightConfig d m (τ₁, τ₂)).2 ∧
            ∀ k : Fin (m + (2 * m + 1) + m),
              (k.val < m - (r - 1) + j.val ∨ m - (r - 1) + j.val + r ≤ k.val) →
                (swapRightConfig d m (σ₁, σ₂)).1 k = (swapRightConfig d m (τ₁, τ₂)).1 k) :=
            fun h => hL (h1_iff.mp h)
          rw [ite_ite_zero_eq_zero hL', ite_ite_zero_eq_zero hL]
      · by_cases hR : σ₁ = τ₁ ∧ ∀ k : Fin (m + (2 * m + 1) + m),
            (k.val < m - (r - 1) + j.val ∨ m - (r - 1) + j.val + r ≤ k.val) → σ₂ k = τ₂ k
        · obtain ⟨h1', h2'⟩ := h2_iff.mpr hR
          rw [ite_true_eq h1', ite_true_eq h2', ite_true_eq hR.1, ite_true_eq hR.2]
          congr 1 <;> funext i <;>
          · have hi : m - (r - 1) + j.val + i.val < 2 * m := by have := i.isLt; omega
            simp [swapRightConfig, hi]
        · have hR' : ¬((swapRightConfig d m (σ₁, σ₂)).1 = (swapRightConfig d m (τ₁, τ₂)).1 ∧
            ∀ k : Fin (m + (2 * m + 1) + m),
              (k.val < m - (r - 1) + j.val ∨ m - (r - 1) + j.val + r ≤ k.val) →
                (swapRightConfig d m (σ₁, σ₂)).2 k = (swapRightConfig d m (τ₁, τ₂)).2 k) :=
            fun h => hR (h2_iff.mp h)
          rw [ite_ite_zero_eq_zero_comm hR', ite_ite_zero_eq_zero_comm hR]
    · have hge2m : 2 * m ≤ m - (r - 1) + j.val := by omega
      have h12_iff :
          (swapRightConfig d m (σ₁, σ₂)).2 = (swapRightConfig d m (τ₁, τ₂)).2 ∧
          (∀ k : Fin (m + (2 * m + 1) + m),
            (k.val < m - (r - 1) + j.val ∨ m - (r - 1) + j.val + r ≤ k.val) →
              (swapRightConfig d m (σ₁, σ₂)).1 k = (swapRightConfig d m (τ₁, τ₂)).1 k) ↔
          σ₁ = τ₁ ∧
          (∀ k : Fin (m + (2 * m + 1) + m),
            (k.val < m - (r - 1) + j.val ∨ m - (r - 1) + j.val + r ≤ k.val) → σ₂ k = τ₂ k) := by
        constructor
        · rintro ⟨h2, h1⟩
          refine ⟨?_, ?_⟩
          · funext s
            by_cases hs : s.val < 2 * m
            · have hs_out : s.val < m - (r - 1) + j.val := by omega
              have := h1 s (Or.inl hs_out); simpa [swapRightConfig, hs] using this
            · have := congrFun h2 s; simpa [swapRightConfig, hs] using this
          · intro k hk
            by_cases hs : k.val < 2 * m
            · have := congrFun h2 k; simpa [swapRightConfig, hs] using this
            · have := h1 k hk; simpa [swapRightConfig, hs] using this
        · rintro ⟨h1, h2⟩
          refine ⟨?_, ?_⟩
          · funext s
            by_cases hs : s.val < 2 * m
            · have hs_out : s.val < m - (r - 1) + j.val := by omega
              simp [swapRightConfig, hs, h2 s (Or.inl hs_out)]
            · simp [swapRightConfig, hs, h1]
          · intro k hk
            by_cases hs : k.val < 2 * m
            · simp [swapRightConfig, hs, h1]
            · simp [swapRightConfig, hs, h2 k hk]
      have h21_iff :
          (swapRightConfig d m (σ₁, σ₂)).1 = (swapRightConfig d m (τ₁, τ₂)).1 ∧
          (∀ k : Fin (m + (2 * m + 1) + m),
            (k.val < m - (r - 1) + j.val ∨ m - (r - 1) + j.val + r ≤ k.val) →
              (swapRightConfig d m (σ₁, σ₂)).2 k = (swapRightConfig d m (τ₁, τ₂)).2 k) ↔
          σ₂ = τ₂ ∧
          (∀ k : Fin (m + (2 * m + 1) + m),
            (k.val < m - (r - 1) + j.val ∨ m - (r - 1) + j.val + r ≤ k.val) → σ₁ k = τ₁ k) := by
        constructor
        · rintro ⟨h1, h2⟩
          refine ⟨?_, ?_⟩
          · funext s
            by_cases hs : s.val < 2 * m
            · have hs_out : s.val < m - (r - 1) + j.val := by omega
              have := h2 s (Or.inl hs_out); simpa [swapRightConfig, hs] using this
            · have := congrFun h1 s; simpa [swapRightConfig, hs] using this
          · intro k hk
            by_cases hs : k.val < 2 * m
            · have := congrFun h1 k; simpa [swapRightConfig, hs] using this
            · have := h2 k hk; simpa [swapRightConfig, hs] using this
        · rintro ⟨h2, h1⟩
          refine ⟨?_, ?_⟩
          · funext s
            by_cases hs : s.val < 2 * m
            · have hs_out : s.val < m - (r - 1) + j.val := by omega
              simp [swapRightConfig, hs, h1 s (Or.inl hs_out)]
            · simp [swapRightConfig, hs, h2]
          · intro k hk
            by_cases hs : k.val < 2 * m
            · simp [swapRightConfig, hs, h2]
            · simp [swapRightConfig, hs, h1 k hk]
      rw [add_comm]
      congr 1
      · by_cases hL : σ₂ = τ₂ ∧ ∀ k : Fin (m + (2 * m + 1) + m),
            (k.val < m - (r - 1) + j.val ∨ m - (r - 1) + j.val + r ≤ k.val) → σ₁ k = τ₁ k
        · obtain ⟨h1', h2'⟩ := h21_iff.mpr hL
          rw [ite_true_eq h1', ite_true_eq h2', ite_true_eq hL.1, ite_true_eq hL.2]
          congr 1 <;> funext i <;>
          · have hi : ¬ (m - (r - 1) + j.val + i.val < 2 * m) := by omega
            simp [swapRightConfig, hi]
        · have hL' : ¬((swapRightConfig d m (σ₁, σ₂)).1 = (swapRightConfig d m (τ₁, τ₂)).1 ∧
            ∀ k : Fin (m + (2 * m + 1) + m),
              (k.val < m - (r - 1) + j.val ∨ m - (r - 1) + j.val + r ≤ k.val) →
                (swapRightConfig d m (σ₁, σ₂)).2 k = (swapRightConfig d m (τ₁, τ₂)).2 k) :=
            fun h => hL (h21_iff.mp h)
          rw [ite_ite_zero_eq_zero_comm hL', ite_ite_zero_eq_zero hL]
      · by_cases hR : σ₁ = τ₁ ∧ ∀ k : Fin (m + (2 * m + 1) + m),
            (k.val < m - (r - 1) + j.val ∨ m - (r - 1) + j.val + r ≤ k.val) → σ₂ k = τ₂ k
        · obtain ⟨h2', h1'⟩ := h12_iff.mpr hR
          rw [ite_true_eq h2', ite_true_eq h1', ite_true_eq hR.1, ite_true_eq hR.2]
          congr 1 <;> funext i <;>
          · have hi : ¬ (m - (r - 1) + j.val + i.val < 2 * m) := by omega
            simp [swapRightConfig, hi]
        · have hR' : ¬((swapRightConfig d m (σ₁, σ₂)).2 = (swapRightConfig d m (τ₁, τ₂)).2 ∧
            ∀ k : Fin (m + (2 * m + 1) + m),
              (k.val < m - (r - 1) + j.val ∨ m - (r - 1) + j.val + r ≤ k.val) →
                (swapRightConfig d m (σ₁, σ₂)).1 k = (swapRightConfig d m (τ₁, τ₂)).1 k) :=
            fun h => hR (h12_iff.mp h)
          rw [ite_ite_zero_eq_zero hR', ite_ite_zero_eq_zero_comm hR]

/-- Any `embedTwoWindow hkm X` (`k ≤ m`) is of the form `embedTwoWindow (le_refl m) X'`. -/
theorem embedTwoWindow_eq_inner {d k m : ℕ} (hkm : k ≤ m) (X : TwoCopyObs d (2 * k + 1)) :
    ∃ X' : TwoCopyObs d (2 * m + 1),
      embedTwoWindow hkm X = embedTwoWindow (le_refl m) X' := by
  refine ⟨embedTwoCopySub (m - k) (by omega) X, ?_⟩
  ext ⟨σ₁, σ₂⟩ ⟨τ₁, τ₂⟩
  unfold embedTwoWindow embedTwoCopySub
  dsimp only
  by_cases h :
      ∀ s : Fin (m + (2 * m + 1) + m),
        (s.val < 2 * m - k ∨ 2 * m - k + (2 * k + 1) ≤ s.val) → σ₁ s = τ₁ s ∧ σ₂ s = τ₂ s
  · have h_out : ∀ s : Fin (m + (2 * m + 1) + m),
        (s.val < 2 * m - m ∨ 2 * m - m + (2 * m + 1) ≤ s.val) → σ₁ s = τ₁ s ∧ σ₂ s = τ₂ s :=
      fun s hs => h s (by omega)
    have h_in : ∀ s : Fin (2 * m + 1),
        (s.val < m - k ∨ m - k + (2 * k + 1) ≤ s.val) →
          σ₁ ⟨2 * m - m + s.val, by have := s.isLt; omega⟩ =
          τ₁ ⟨2 * m - m + s.val, by have := s.isLt; omega⟩ ∧
          σ₂ ⟨2 * m - m + s.val, by have := s.isLt; omega⟩ =
          τ₂ ⟨2 * m - m + s.val, by have := s.isLt; omega⟩ :=
      fun s hs => h ⟨2 * m - m + s.val, by have := s.isLt; omega⟩ (by dsimp; omega)
    rw [ite_true_eq h, ite_true_eq h_out, ite_true_eq h_in]
    have hidx : ∀ j : Fin (2 * k + 1),
        (⟨2 * m - k + j.val, by have := j.isLt; omega⟩ : Fin (m + (2 * m + 1) + m)) =
        ⟨2 * m - m + (⟨m - k + j.val, by have := j.isLt; omega⟩ : Fin (2 * m + 1)).val,
          by have := j.isLt; omega⟩ :=
      fun j => Fin.ext (by dsimp only; omega)
    congr 1
    · apply Prod.ext
      · funext j; exact congrArg σ₁ (hidx j)
      · funext j; exact congrArg σ₂ (hidx j)
    · apply Prod.ext
      · funext j; exact congrArg τ₁ (hidx j)
      · funext j; exact congrArg τ₂ (hidx j)
  · rw [ite_false_eq h]
    by_cases h_out : ∀ s : Fin (m + (2 * m + 1) + m),
        (s.val < 2 * m - m ∨ 2 * m - m + (2 * m + 1) ≤ s.val) → σ₁ s = τ₁ s ∧ σ₂ s = τ₂ s
    · rw [ite_true_eq h_out]
      have h_nin : ¬ (∀ s : Fin (2 * m + 1),
          (s.val < m - k ∨ m - k + (2 * k + 1) ≤ s.val) →
            σ₁ ⟨2 * m - m + s.val, by have := s.isLt; omega⟩ =
            τ₁ ⟨2 * m - m + s.val, by have := s.isLt; omega⟩ ∧
            σ₂ ⟨2 * m - m + s.val, by have := s.isLt; omega⟩ =
            τ₂ ⟨2 * m - m + s.val, by have := s.isLt; omega⟩) := by
        intro hin
        apply h
        intro s hs
        by_cases hs0 : s.val < 2 * m - m ∨ 2 * m - m + (2 * m + 1) ≤ s.val
        · exact h_out s hs0
        · have := hin ⟨s.val - (2 * m - m), by omega⟩ (by dsimp; omega)
          have hidx : (⟨2 * m - m + (s.val - (2 * m - m)), by have := s.isLt; omega⟩ :
              Fin (m + (2 * m + 1) + m)) = s := Fin.ext (by dsimp; omega)
          simpa [hidx] using this
      rw [ite_false_eq h_nin]
    · rw [ite_false_eq h_out]

/-- Conjugation by `swapRightHalf` preserves inner-window support `embedTwoWindow (le_refl m)`. -/
theorem swapRightHalf_conj_embedTwoWindow {d m : ℕ} (Y₀ : TwoCopyObs d (2 * m + 1)) :
    ∃ Y₀' : TwoCopyObs d (2 * m + 1),
      swapRightHalf d m * embedTwoWindow (le_refl m) Y₀ * swapRightHalf d m =
        embedTwoWindow (le_refl m) Y₀' := by
  let swapJ (a : (Fin (2 * m + 1) → Fin d) × (Fin (2 * m + 1) → Fin d)) :
      (Fin (2 * m + 1) → Fin d) × (Fin (2 * m + 1) → Fin d) :=
    (fun j => if j.val < m then a.1 j else a.2 j,
     fun j => if j.val < m then a.2 j else a.1 j)
  refine ⟨fun a b => Y₀ (swapJ a) (swapJ b), ?_⟩
  ext ⟨σ₁, σ₂⟩ ⟨τ₁, τ₂⟩
  rw [swapRightHalf_conj_apply]
  unfold embedTwoWindow
  dsimp only
  have hcond :
      (∀ s : Fin (m + (2 * m + 1) + m),
        (s.val < 2 * m - m ∨ 2 * m - m + (2 * m + 1) ≤ s.val) →
          (swapRightConfig d m (σ₁, σ₂)).1 s = (swapRightConfig d m (τ₁, τ₂)).1 s ∧
          (swapRightConfig d m (σ₁, σ₂)).2 s = (swapRightConfig d m (τ₁, τ₂)).2 s) ↔
      (∀ s : Fin (m + (2 * m + 1) + m),
        (s.val < 2 * m - m ∨ 2 * m - m + (2 * m + 1) ≤ s.val) →
          σ₁ s = τ₁ s ∧ σ₂ s = τ₂ s) := by
    refine forall_congr' (fun s => imp_congr_right (fun _ => ?_))
    dsimp only [swapRightConfig]
    by_cases hs : s.val < 2 * m
    · simp [hs]
    · simp [hs, and_comm]
  by_cases h : ∀ s : Fin (m + (2 * m + 1) + m),
      (s.val < 2 * m - m ∨ 2 * m - m + (2 * m + 1) ≤ s.val) → σ₁ s = τ₁ s ∧ σ₂ s = τ₂ s
  · rw [ite_true_eq (hcond.mpr h), ite_true_eq h]
    congr 1 <;> ext j <;>
    · dsimp only [swapRightConfig, swapJ]
      have hlt : 2 * m - m + j.val < 2 * m ↔ j.val < m := by omega
      simp only [hlt]
  · rw [ite_false_eq (fun hc => h (hcond.mp hc)), ite_false_eq h]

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

/-- **Arbitrary-Site Ground-State Eq. (14) Admissibility (`u = 0`):** -/
theorem line_state_satisfies_eq14_zero_at (spec : SpinChainSpec)
    (ω : InfiniteLineState spec.d) (hω : IsGroundState spec ω)
    (a : ℤ) (m : ℕ) (hrm : spec.r ≤ m) :
    SatisfiesEq14 spec.d spec.r m spec.hr hrm spec.p
      (stateDensityMatrix ω a (m + (2 * m + 1) + m)) 0 := by
  let shift : ℤ := a + 2 * (m : ℤ)
  let ω' : InfiniteLineState spec.d := {
    eval := fun b len A => ω.eval (b + shift) len A
    map_add := fun b len X Y => ω.map_add (b + shift) len X Y
    map_smul := fun b len c X => ω.map_smul (b + shift) len c X
    map_one := fun b len => ω.map_one (b + shift) len
    map_conjTranspose := fun b len X => ω.map_conjTranspose (b + shift) len X
    map_pos := fun b len X => ω.map_pos (b + shift) len X
    map_shiftEmbed := fun b lp len rp X => by
      have h := ω.map_shiftEmbed (b + shift) lp len rp X
      have hidx : b + shift - ↑lp = (b - ↑lp) + shift := by omega
      rwa [hidx] at h
  }
  have hω' : IsGroundState spec ω' := fun b len X => by
    have h := hω (b + shift) len X
    unfold localEnergy at h ⊢
    dsimp only [ω']
    have hidx : b + shift - ↑(spec.r - 1) = (b - ↑(spec.r - 1)) + shift := by omega
    rwa [hidx] at h
  have h0_le : (0 : ℝ) ≤ bulkGap spec ω' := by
    unfold bulkGap
    refine Real.sInf_nonneg (fun v hv => ?_)
    rcases hv with ⟨b, len, X, hvar, rfl⟩
    exact div_nonneg (hω' b len X).2 (le_of_lt hvar)
  have heq : stateDensityMatrix ω' (-(2 * (m : ℤ))) (m + (2 * m + 1) + m) =
      stateDensityMatrix ω a (m + (2 * m + 1) + m) := by
    ext σ τ
    unfold stateDensityMatrix
    dsimp only [ω', shift]
    have hidx : -(2 * (m : ℤ)) + (a + 2 * (m : ℤ)) = a := by omega
    rw [hidx]
  rw [← heq]
  exact line_state_satisfies_eq14 spec ω' hω' 0 h0_le m hrm

private theorem tensorPowerMatrix_conjTranspose {d : ℕ} (len : ℕ)
    (U : Matrix (Fin d) (Fin d) ℂ) :
    (tensorPowerMatrix len U)ᴴ = tensorPowerMatrix len Uᴴ := by
  ext σ τ
  simp only [Matrix.conjTranspose_apply, tensorPowerMatrix, Complex.star_def, map_prod]

private theorem tensorPowerMatrix_mul {d : ℕ} (len : ℕ)
    (U V : Matrix (Fin d) (Fin d) ℂ) :
    tensorPowerMatrix len U * tensorPowerMatrix len V = tensorPowerMatrix len (U * V) := by
  ext σ τ
  rw [Matrix.mul_apply]
  simp only [tensorPowerMatrix, Matrix.mul_apply]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl (fun ρ _ => ?_)
  rw [← Finset.prod_mul_distrib]

private theorem tensorPowerMatrix_one {d : ℕ} (len : ℕ) :
    tensorPowerMatrix len (1 : Matrix (Fin d) (Fin d) ℂ) = 1 := by
  ext σ τ
  by_cases h : σ = τ
  · subst h; simp [tensorPowerMatrix]
  · simp only [tensorPowerMatrix, Matrix.one_apply, h, ↓reduceIte]
    obtain ⟨j, hj⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])

private theorem tensorPowerMatrix_conj_shiftEmbed {d : ℕ} (lp m rp : ℕ)
    (U : Matrix (Fin d) (Fin d) ℂ) (hUU : U * Uᴴ = 1) (hUhU : Uᴴ * U = 1) (X : LocalObs d m) :
    tensorPowerMatrix (lp + m + rp) U * shiftEmbed lp m rp X *
      (tensorPowerMatrix (lp + m + rp) U)ᴴ =
      shiftEmbed lp m rp (tensorPowerMatrix m U * X * (tensorPowerMatrix m U)ᴴ) := by
  have hU_N : tensorPowerMatrix (lp + m + rp) U * (tensorPowerMatrix (lp + m + rp) U)ᴴ = 1 := by
    rw [tensorPowerMatrix_conjTranspose, tensorPowerMatrix_mul, hUU, tensorPowerMatrix_one]
  have hU_m : (tensorPowerMatrix m U)ᴴ * tensorPowerMatrix m U = 1 := by
    rw [tensorPowerMatrix_conjTranspose, tensorPowerMatrix_mul, hUhU, tensorPowerMatrix_one]
  -- Prove the fast single-sum intertwining identity `U_N * shiftEmbed X = shiftEmbed (U_m * X * U_mᴴ) * U_N`!
  have hinter :
      tensorPowerMatrix (lp + m + rp) U * shiftEmbed lp m rp X =
        shiftEmbed lp m rp (tensorPowerMatrix m U * X * (tensorPowerMatrix m U)ᴴ) *
          tensorPowerMatrix (lp + m + rp) U := by
    let S_out : Finset (Fin (lp + m + rp)) :=
      Finset.univ.filter (fun k : Fin (lp + m + rp) => k.val < lp ∨ lp + m ≤ k.val)
    let S_in : Finset (Fin (lp + m + rp)) :=
      Finset.univ.filter (fun k : Fin (lp + m + rp) => ¬(k.val < lp ∨ lp + m ≤ k.val))
    have hprod_split : ∀ (F : Fin (lp + m + rp) → ℂ),
        (∏ j : Fin (lp + m + rp), F j) =
          (∏ j : Fin m, F ⟨lp + j.val, by have := j.isLt; omega⟩) * (∏ k ∈ S_out, F k) := by
      intro F
      have hdisj : Disjoint S_in S_out := Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h1 h2)
      have hunion : S_in ∪ S_out = Finset.univ := by
        ext k
        simp only [S_in, S_out, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        exact (em _).symm
      rw [← hunion, Finset.prod_union hdisj]
      congr 1
      symm
      refine Finset.prod_bij (fun j _ => (⟨lp + j.val, by have := j.isLt; omega⟩ : Fin (lp + m + rp)))
        (fun j _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by have := j.isLt; dsimp only; omega⟩)
        (fun j₁ _ j₂ _ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
        (fun k hk => ?_) (fun _ _ => rfl)
      have hk' := (Finset.mem_filter.mp hk).2
      refine ⟨⟨k.val - lp, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩
    let repl (σ : Fin (lp + m + rp) → Fin d) (a : Fin m → Fin d) : Fin (lp + m + rp) → Fin d :=
      fun k => if hk : k.val < lp ∨ lp + m ≤ k.val then σ k else a ⟨k.val - lp, by omega⟩
    have hLHS : ∀ σ τ,
        (tensorPowerMatrix (lp + m + rp) U * shiftEmbed lp m rp X) σ τ =
        (∏ k ∈ S_out, U (σ k) (τ k)) *
        (tensorPowerMatrix m U * X)
          (fun j => σ ⟨lp + j.val, by have := j.isLt; omega⟩)
          (fun j => τ ⟨lp + j.val, by have := j.isLt; omega⟩) := by
      intro σ τ
      rw [Matrix.mul_apply]
      let T := Finset.univ.filter (fun ρ : Fin (lp + m + rp) → Fin d =>
        ∀ k : Fin (lp + m + rp), (k.val < lp ∨ lp + m ≤ k.val) → ρ k = τ k)
      have hsub :
          ∑ ρ : Fin (lp + m + rp) → Fin d,
            tensorPowerMatrix (lp + m + rp) U σ ρ * shiftEmbed lp m rp X ρ τ =
          ∑ ρ ∈ T, tensorPowerMatrix (lp + m + rp) U σ ρ * shiftEmbed lp m rp X ρ τ := by
        symm
        refine Finset.sum_subset (Finset.subset_univ T) (fun ρ _ hρ => ?_)
        have hnot : ¬ ∀ k : Fin (lp + m + rp), (k.val < lp ∨ lp + m ≤ k.val) → ρ k = τ k :=
          fun h => hρ (Finset.mem_filter.mpr ⟨Finset.mem_univ ρ, h⟩)
        simp [shiftEmbed, hnot]
      rw [hsub, Matrix.mul_apply, Finset.mul_sum]
      symm
      refine Finset.sum_bij (fun a _ => repl τ a)
        (fun a _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun k hk => by simp [repl, hk]⟩)
        (fun a₁ _ a₂ _ h => by
          funext j
          have := congrFun h ⟨lp + j.val, by have := j.isLt; omega⟩
          have hnot : ¬(lp + j.val < lp ∨ lp + m ≤ lp + j.val) := by have := j.isLt; omega
          simp only [repl, hnot, ↓reduceDIte] at this
          simpa [show (⟨lp + j.val - lp, by have := j.isLt; omega⟩ : Fin m) = j from
            Fin.ext (by dsimp; omega)] using this)
        (fun ρ hρ => ⟨fun j => ρ ⟨lp + j.val, by have := j.isLt; omega⟩, Finset.mem_univ _, by
          funext k
          by_cases hk : k.val < lp ∨ lp + m ≤ k.val
          · simp [repl, hk, (Finset.mem_filter.mp hρ).2 k hk]
          · simp only [repl, hk, ↓reduceDIte]; congr 1; apply Fin.ext; dsimp; omega⟩)
        (fun a _ => ?_)
      have hcond : ∀ k : Fin (lp + m + rp), (k.val < lp ∨ lp + m ≤ k.val) → repl τ a k = τ k :=
        fun k hk => by simp [repl, hk]
      have h1 : tensorPowerMatrix (lp + m + rp) U σ (repl τ a) =
          tensorPowerMatrix m U (fun j => σ ⟨lp + j.val, by have := j.isLt; omega⟩) a *
          (∏ k ∈ S_out, U (σ k) (τ k)) := by
        unfold tensorPowerMatrix
        rw [hprod_split]
        congr 1
        · refine Finset.prod_congr rfl (fun j _ => ?_)
          have hnot : ¬(lp + j.val < lp ∨ lp + m ≤ lp + j.val) := by have := j.isLt; omega
          simp only [repl, hnot, ↓reduceDIte]
          have hidx : (⟨lp + j.val - lp, by have := j.isLt; omega⟩ : Fin m) = j :=
            Fin.ext (Nat.add_sub_cancel_left lp j.val)
          rw [hidx]
        · refine Finset.prod_congr rfl (fun k hk => ?_)
          rw [hcond k (Finset.mem_filter.mp hk).2]
      have h2 : shiftEmbed lp m rp X (repl τ a) τ =
          X a (fun j => τ ⟨lp + j.val, by have := j.isLt; omega⟩) := by
        unfold shiftEmbed
        rw [ite_true_eq hcond]
        congr 1; funext j
        have hnot : ¬(lp + j.val < lp ∨ lp + m ≤ lp + j.val) := by have := j.isLt; omega
        simp only [repl, hnot, ↓reduceDIte]
        have hidx : (⟨lp + j.val - lp, by have := j.isLt; omega⟩ : Fin m) = j :=
          Fin.ext (Nat.add_sub_cancel_left lp j.val)
        rw [hidx]
      rw [h1, h2]; ring
    have hRHS : ∀ σ τ (Y : LocalObs d m),
        (shiftEmbed lp m rp Y * tensorPowerMatrix (lp + m + rp) U) σ τ =
        (∏ k ∈ S_out, U (σ k) (τ k)) *
        (Y * tensorPowerMatrix m U)
          (fun j => σ ⟨lp + j.val, by have := j.isLt; omega⟩)
          (fun j => τ ⟨lp + j.val, by have := j.isLt; omega⟩) := by
      intro σ τ Y
      rw [Matrix.mul_apply]
      let T := Finset.univ.filter (fun ρ : Fin (lp + m + rp) → Fin d =>
        ∀ k : Fin (lp + m + rp), (k.val < lp ∨ lp + m ≤ k.val) → σ k = ρ k)
      have hsub :
          ∑ ρ : Fin (lp + m + rp) → Fin d,
            shiftEmbed lp m rp Y σ ρ * tensorPowerMatrix (lp + m + rp) U ρ τ =
          ∑ ρ ∈ T, shiftEmbed lp m rp Y σ ρ * tensorPowerMatrix (lp + m + rp) U ρ τ := by
        symm
        refine Finset.sum_subset (Finset.subset_univ T) (fun ρ _ hρ => ?_)
        have hnot : ¬ ∀ k : Fin (lp + m + rp), (k.val < lp ∨ lp + m ≤ k.val) → σ k = ρ k :=
          fun h => hρ (Finset.mem_filter.mpr ⟨Finset.mem_univ ρ, h⟩)
        simp [shiftEmbed, hnot]
      rw [hsub, Matrix.mul_apply, Finset.mul_sum]
      symm
      refine Finset.sum_bij (fun a _ => repl σ a)
        (fun a _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun k hk => by simp [repl, hk]⟩)
        (fun a₁ _ a₂ _ h => by
          funext j
          have := congrFun h ⟨lp + j.val, by have := j.isLt; omega⟩
          have hnot : ¬(lp + j.val < lp ∨ lp + m ≤ lp + j.val) := by have := j.isLt; omega
          simp only [repl, hnot, ↓reduceDIte] at this
          simpa [show (⟨lp + j.val - lp, by have := j.isLt; omega⟩ : Fin m) = j from
            Fin.ext (by dsimp; omega)] using this)
        (fun ρ hρ => ⟨fun j => ρ ⟨lp + j.val, by have := j.isLt; omega⟩, Finset.mem_univ _, by
          funext k
          by_cases hk : k.val < lp ∨ lp + m ≤ k.val
          · simp [repl, hk, ((Finset.mem_filter.mp hρ).2 k hk).symm]
          · simp only [repl, hk, ↓reduceDIte]; congr 1; apply Fin.ext; dsimp; omega⟩)
        (fun a _ => ?_)
      have hcond : ∀ k : Fin (lp + m + rp), (k.val < lp ∨ lp + m ≤ k.val) → σ k = repl σ a k :=
        fun k hk => by simp [repl, hk]
      have h1 : tensorPowerMatrix (lp + m + rp) U (repl σ a) τ =
          tensorPowerMatrix m U a (fun j => τ ⟨lp + j.val, by have := j.isLt; omega⟩) *
          (∏ k ∈ S_out, U (σ k) (τ k)) := by
        unfold tensorPowerMatrix
        rw [hprod_split]
        congr 1
        · refine Finset.prod_congr rfl (fun j _ => ?_)
          have hnot : ¬(lp + j.val < lp ∨ lp + m ≤ lp + j.val) := by have := j.isLt; omega
          simp only [repl, hnot, ↓reduceDIte]
          have hidx : (⟨lp + j.val - lp, by have := j.isLt; omega⟩ : Fin m) = j :=
            Fin.ext (Nat.add_sub_cancel_left lp j.val)
          rw [hidx]
        · refine Finset.prod_congr rfl (fun k hk => ?_)
          rw [← hcond k (Finset.mem_filter.mp hk).2]
      have h2 : shiftEmbed lp m rp Y σ (repl σ a) =
          Y (fun j => σ ⟨lp + j.val, by have := j.isLt; omega⟩) a := by
        unfold shiftEmbed
        rw [ite_true_eq hcond]
        congr 1; funext j
        have hnot : ¬(lp + j.val < lp ∨ lp + m ≤ lp + j.val) := by have := j.isLt; omega
        simp only [repl, hnot, ↓reduceDIte]
        have hidx : (⟨lp + j.val - lp, by have := j.isLt; omega⟩ : Fin m) = j :=
          Fin.ext (Nat.add_sub_cancel_left lp j.val)
        rw [hidx]
      rw [h1, h2]; ring
    ext σ τ
    rw [hLHS, hRHS, Matrix.mul_assoc, hU_m, Matrix.mul_one]
  calc tensorPowerMatrix (lp + m + rp) U * shiftEmbed lp m rp X *
        (tensorPowerMatrix (lp + m + rp) U)ᴴ
      = shiftEmbed lp m rp (tensorPowerMatrix m U * X * (tensorPowerMatrix m U)ᴴ) *
        (tensorPowerMatrix (lp + m + rp) U * (tensorPowerMatrix (lp + m + rp) U)ᴴ) := by
          rw [hinter, Matrix.mul_assoc]
    _ = shiftEmbed lp m rp (tensorPowerMatrix m U * X * (tensorPowerMatrix m U)ᴴ) := by
          rw [hU_N, Matrix.mul_one]

private theorem tensorPowerMatrix_conj_embedSubinterval {d len r : ℕ}
    (offset : ℕ) (hoff : offset + r ≤ len)
    (U : Matrix (Fin d) (Fin d) ℂ) (hUU : U * Uᴴ = 1) (hUhU : Uᴴ * U = 1) (A : LocalObs d r) :
    tensorPowerMatrix len U * embedSubinterval offset hoff A * (tensorPowerMatrix len U)ᴴ =
      embedSubinterval offset hoff (tensorPowerMatrix r U * A * (tensorPowerMatrix r U)ᴴ) := by
  have hlen : len = offset + r + (len - (offset + r)) := by omega
  revert hoff
  rw [hlen]
  intro hoff
  have hemb : ∀ B : LocalObs d r,
      embedSubinterval offset hoff B = shiftEmbed offset r (len - (offset + r)) B := by
    intro B; ext σ τ; rfl
  rw [hemb, hemb]
  exact tensorPowerMatrix_conj_shiftEmbed offset r (len - (offset + r)) U hUU hUhU A

/-- **On-Site Symmetry Invariance of `SatisfiesEq14 ... 0`:** -/
theorem satisfiesEq14_zero_conj_symmetry (spec : SpinChainSpec) (m : ℕ) (hrm : spec.r ≤ m)
    (g : OnSiteSymmetry spec)
    (α : LocalObs spec.d (m + (2 * m + 1) + m))
    (hα : SatisfiesEq14 spec.d spec.r m spec.hr hrm spec.p α 0) :
    let len := m + (2 * m + 1) + m
    let Ug := tensorPowerMatrix len g.U
    SatisfiesEq14 spec.d spec.r m spec.hr hrm spec.p (Ugᴴ * α * Ug) 0 := by
  intro len Ug X
  have hUhU : Ugᴴ * Ug = 1 := by
    rw [tensorPowerMatrix_conjTranspose, tensorPowerMatrix_mul, g.hU_conj_mul, tensorPowerMatrix_one]
  let Umid := tensorPowerMatrix (2 * m + 1) g.U
  let X' : LocalObs spec.d (2 * m + 1) := Umid * X * Umidᴴ
  have hXe' : shiftEmbed m (2 * m + 1) m X' = Ug * shiftEmbed m (2 * m + 1) m X * Ugᴴ :=
    (tensorPowerMatrix_conj_shiftEmbed m (2 * m + 1) m g.U g.hU_mul_conj g.hU_conj_mul X).symm
  have hH_inv : Ug * meetingHamOnI spec.d spec.r m spec.hr hrm spec.p * Ugᴴ =
      meetingHamOnI spec.d spec.r m spec.hr hrm spec.p := by
    unfold meetingHamOnI
    rw [Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [tensorPowerMatrix_conj_embedSubinterval _ _ g.U g.hU_mul_conj g.hU_conj_mul spec.p, g.hU_preserves]
  have hcomm_eq :
      Ug * commOnI spec.d spec.r m spec.hr hrm spec.p X * Ugᴴ =
        commOnI spec.d spec.r m spec.hr hrm spec.p X' := by
    symm
    unfold commOnI
    dsimp only
    conv_lhs => rw [hXe', ← hH_inv]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    congr 1
    · rw [← Matrix.mul_assoc Ugᴴ Ug, hUhU, Matrix.one_mul]
    · rw [← Matrix.mul_assoc Ugᴴ Ug, hUhU, Matrix.one_mul]
  have hE_eq :
      densityEval (Ugᴴ * α * Ug)
        ((shiftEmbed m (2 * m + 1) m X)ᴴ * commOnI spec.d spec.r m spec.hr hrm spec.p X) =
      densityEval α
        ((shiftEmbed m (2 * m + 1) m X')ᴴ * commOnI spec.d spec.r m spec.hr hrm spec.p X') := by
    unfold densityEval
    rw [hXe', ← hcomm_eq, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose]
    have hcyc :
        Matrix.trace (Ugᴴ * α * Ug *
          ((shiftEmbed m (2 * m + 1) m X)ᴴ * commOnI spec.d spec.r m spec.hr hrm spec.p X)) =
        Matrix.trace (α * (Ug * (shiftEmbed m (2 * m + 1) m X)ᴴ * Ugᴴ *
          (Ug * commOnI spec.d spec.r m spec.hr hrm spec.p X * Ugᴴ))) := by
      have h1 :
          Matrix.trace (Ugᴴ * α * Ug *
            ((shiftEmbed m (2 * m + 1) m X)ᴴ * commOnI spec.d spec.r m spec.hr hrm spec.p X)) =
          Matrix.trace (α * (Ug * ((shiftEmbed m (2 * m + 1) m X)ᴴ *
            commOnI spec.d spec.r m spec.hr hrm spec.p X) * Ugᴴ)) := by
        rw [Matrix.mul_assoc Ugᴴ α, Matrix.mul_assoc Ugᴴ, Matrix.trace_mul_comm]
        simp only [Matrix.mul_assoc]
      rw [h1]
      congr 1
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Ugᴴ Ug, hUhU, Matrix.one_mul]
    simpa [Matrix.mul_assoc] using hcyc
  dsimp only
  rw [hE_eq, zero_mul]
  have hspec := hα X'
  dsimp only at hspec
  rw [zero_mul] at hspec
  exact hspec

/-! #### Part 4b: Explicit Inserted-Ring Ambient Space `RingInsertAmbient`, Domain Submodule
`ringInsertDomSubmodule`, and Domain-to-Ambient Operators `A_op, B_op : Dom_AB →ₗ[ℂ] H_AB` -/

-- `RingInsertAmbient`, `SingleLineGNSDomain` are defined in `Defs/ExternalInputs.lean`.

/-- **Derived Form Reality for `K_line`:** immediate from symmetry `hK_symm`! -/
theorem SingleLineGNSDomain.hK_im {spec : SpinChainSpec} {ω : InfiniteLineState spec.d}
    (gns : SingleLineGNSDomain spec ω) (u : gns.Dom_line) :
    (inner ℂ (u : gns.H_line) (gns.K_line u)).im = 0 := by
  have h1 := gns.hK_symm u u
  have h2 := inner_conj_symm (𝕜 := ℂ) (gns.K_line u) (u : gns.H_line)
  rw [← h1] at h2
  have h3 := congrArg Complex.im h2
  simp only [Complex.conj_im] at h3
  linarith

-- `ringInsertDomSubmodule`, `ringWin`, `ringUpd` are defined in `Defs/ExternalInputs.lean`.

private theorem ringWin_ringUpd {d len n : ℕ} (hoff : 0 + len ≤ n)
    (σ : Fin n → Fin d) (τ₂ : Fin len → Fin d) :
    ringWin hoff (ringUpd hoff σ τ₂) = τ₂ := by
  ext j; simp [ringWin, ringUpd, j.isLt]

private theorem ringUpd_ringWin {d len n : ℕ} (hoff : 0 + len ≤ n) (σ : Fin n → Fin d) :
    ringUpd hoff σ (ringWin hoff σ) = σ := by
  ext k; dsimp only [ringUpd, ringWin]; split_ifs <;> rfl

private theorem ringUpd_ringUpd {d len n : ℕ} (hoff : 0 + len ≤ n)
    (σ : Fin n → Fin d) (μ₂ τ₂ : Fin len → Fin d) :
    ringUpd hoff (ringUpd hoff σ μ₂) τ₂ = ringUpd hoff σ τ₂ := by
  ext k; dsimp only [ringUpd]; split_ifs <;> rfl

-- `twoCopySlice1`, `ringInsertFwdRep` are defined in `Defs/ExternalInputs.lean`.

/-- **Derived Domain Invariance under `π_fwd`:** every local two-copy observable preserves `Dom_AB`! -/
theorem ringInsertFwdRep_mem_dom (spec : SpinChainSpec) (ω : InfiniteLineState spec.d)
    (gns : SingleLineGNSDomain spec ω) (m n : ℕ)
    (hoff : 0 + (m + (2 * m + 1) + m) ≤ n)
    (Y : TwoCopyObs spec.d (m + (2 * m + 1) + m))
    (f : RingInsertAmbient gns.H_line spec.d n)
    (hf : f ∈ ringInsertDomSubmodule spec ω gns n) :
    ringInsertFwdRep spec ω gns m n hoff Y f ∈ ringInsertDomSubmodule spec ω gns n := by
  intro σ
  change (∑ τ₂, gns.π_line _ _ (twoCopySlice1 Y (ringWin hoff σ) τ₂)
      (f (ringUpd hoff σ τ₂))) ∈ gns.Dom_line
  exact gns.Dom_line.sum_mem (fun τ₂ _ => gns.hπ_dom _ _ _ _ (hf (ringUpd hoff σ τ₂)))

theorem ringInsertFwdRep_mul (spec : SpinChainSpec) (ω : InfiniteLineState spec.d)
    (gns : SingleLineGNSDomain spec ω) (m n : ℕ)
    (hoff : 0 + (m + (2 * m + 1) + m) ≤ n)
    (A B : TwoCopyObs spec.d (m + (2 * m + 1) + m))
    (f : RingInsertAmbient gns.H_line spec.d n) :
    ringInsertFwdRep spec ω gns m n hoff (A * B) f =
      ringInsertFwdRep spec ω gns m n hoff A (ringInsertFwdRep spec ω gns m n hoff B f) := by
  ext σ
  change ∑ τ₂, gns.π_line _ _ (twoCopySlice1 (A * B) (ringWin hoff σ) τ₂)
      (f (ringUpd hoff σ τ₂)) =
    ∑ μ₂, gns.π_line _ _ (twoCopySlice1 A (ringWin hoff σ) μ₂)
      (∑ τ₂, gns.π_line _ _ (twoCopySlice1 B (ringWin hoff (ringUpd hoff σ μ₂)) τ₂)
        (f (ringUpd hoff (ringUpd hoff σ μ₂) τ₂)))
  simp_rw [map_sum, ringWin_ringUpd, ringUpd_ringUpd]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun τ₂ _ => ?_)
  have hmat : twoCopySlice1 (A * B) (ringWin hoff σ) τ₂ =
      ∑ μ₂ : Fin (m + (2 * m + 1) + m) → Fin spec.d,
        twoCopySlice1 A (ringWin hoff σ) μ₂ * twoCopySlice1 B μ₂ τ₂ := by
    ext σ₁ τ₁
    change (A * B) (σ₁, ringWin hoff σ) (τ₁, τ₂) = _
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm]
    simp only [Matrix.sum_apply, Matrix.mul_apply, twoCopySlice1, Matrix.of_apply]
  rw [hmat, map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl (fun μ₂ _ => gns.hπ_mul _ _ _ _ _)

theorem ringInsertFwdRep_one (spec : SpinChainSpec) (ω : InfiniteLineState spec.d)
    (gns : SingleLineGNSDomain spec ω) (m n : ℕ)
    (hoff : 0 + (m + (2 * m + 1) + m) ≤ n)
    (f : RingInsertAmbient gns.H_line spec.d n) :
    ringInsertFwdRep spec ω gns m n hoff 1 f = f := by
  ext σ
  change ∑ τ₂, gns.π_line _ _ (twoCopySlice1 1 (ringWin hoff σ) τ₂)
      (f (ringUpd hoff σ τ₂)) = f σ
  rw [Finset.sum_eq_single (ringWin hoff σ)]
  · have h1 : twoCopySlice1 (1 : TwoCopyObs spec.d (m + (2 * m + 1) + m))
        (ringWin hoff σ) (ringWin hoff σ) = 1 := by
      ext σ₁ τ₁
      change (1 : TwoCopyObs spec.d (m + (2 * m + 1) + m)) (σ₁, ringWin hoff σ) (τ₁, ringWin hoff σ) =
        (1 : LocalObs spec.d (m + (2 * m + 1) + m)) σ₁ τ₁
      simp only [Matrix.one_apply, Prod.mk.injEq, and_true]
    rw [h1, gns.hπ_one, ringUpd_ringWin]
  · intro τ₂ _ hne
    have h0 : twoCopySlice1 (1 : TwoCopyObs spec.d (m + (2 * m + 1) + m))
        (ringWin hoff σ) τ₂ = 0 := by
      ext σ₁ τ₁
      change (1 : TwoCopyObs spec.d (m + (2 * m + 1) + m)) (σ₁, ringWin hoff σ) (τ₁, τ₂) = 0
      simp only [Matrix.one_apply, Prod.mk.injEq, hne.symm, and_false, ↓reduceIte]
    rw [h0, map_zero, LinearMap.zero_apply]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem ringInsertFwdRep_adj (spec : SpinChainSpec) (ω : InfiniteLineState spec.d)
    (gns : SingleLineGNSDomain spec ω) (m n : ℕ)
    (hoff : 0 + (m + (2 * m + 1) + m) ≤ n)
    (A : TwoCopyObs spec.d (m + (2 * m + 1) + m))
    (f h : RingInsertAmbient gns.H_line spec.d n) :
    inner ℂ f (ringInsertFwdRep spec ω gns m n hoff Aᴴ h) =
      inner ℂ (ringInsertFwdRep spec ω gns m n hoff A f) h := by
  rw [PiLp.inner_apply, PiLp.inner_apply]
  change ∑ σ, inner ℂ (f σ)
      (∑ τ₂, gns.π_line _ _ (twoCopySlice1 Aᴴ (ringWin hoff σ) τ₂) (h (ringUpd hoff σ τ₂))) =
    ∑ σ, inner ℂ
      (∑ τ₂, gns.π_line _ _ (twoCopySlice1 A (ringWin hoff σ) τ₂) (f (ringUpd hoff σ τ₂)))
      (h σ)
  simp_rw [inner_sum, sum_inner]
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
  let e : ((Fin n → Fin spec.d) × (Fin (m + (2 * m + 1) + m) → Fin spec.d)) ≃
      ((Fin n → Fin spec.d) × (Fin (m + (2 * m + 1) + m) → Fin spec.d)) := {
    toFun := fun p => (ringUpd hoff p.1 p.2, ringWin hoff p.1)
    invFun := fun p => (ringUpd hoff p.1 p.2, ringWin hoff p.1)
    left_inv := fun ⟨σ, τ₂⟩ => by
      apply Prod.ext
      · funext k; dsimp only [ringUpd, ringWin]; split_ifs with hk <;> rfl
      · exact ringWin_ringUpd hoff σ τ₂
    right_inv := fun ⟨σ, τ₂⟩ => by
      apply Prod.ext
      · funext k; dsimp only [ringUpd, ringWin]; split_ifs with hk <;> rfl
      · exact ringWin_ringUpd hoff σ τ₂
  }
  refine Fintype.sum_equiv e _ _ (fun ⟨σ, τ₂⟩ => ?_)
  have h1 : ringUpd hoff (ringUpd hoff σ τ₂) (ringWin hoff σ) = σ := by
    funext k; dsimp only [ringUpd, ringWin]; split_ifs <;> rfl
  have h2 : ringWin hoff (ringUpd hoff σ τ₂) = τ₂ := ringWin_ringUpd hoff σ τ₂
  change inner ℂ (f σ) (gns.π_line _ _ (twoCopySlice1 Aᴴ (ringWin hoff σ) τ₂) (h (ringUpd hoff σ τ₂))) =
    inner ℂ (gns.π_line _ _ (twoCopySlice1 A (ringWin hoff (ringUpd hoff σ τ₂)) (ringWin hoff σ))
      (f (ringUpd hoff (ringUpd hoff σ τ₂) (ringWin hoff σ)))) (h (ringUpd hoff σ τ₂))
  rw [h1, h2]
  have hadj_mat : twoCopySlice1 Aᴴ (ringWin hoff σ) τ₂ = (twoCopySlice1 A τ₂ (ringWin hoff σ))ᴴ := rfl
  rw [hadj_mat, gns.hπ_adj]

theorem ringInsertFwdRep_tensorTwoCopy_apply (spec : SpinChainSpec) (ω : InfiniteLineState spec.d)
    (gns : SingleLineGNSDomain spec ω) (m n : ℕ)
    (hoff : 0 + (m + (2 * m + 1) + m) ≤ n)
    (P Q : LocalObs spec.d (m + (2 * m + 1) + m))
    (f : RingInsertAmbient gns.H_line spec.d n) (σ : Fin n → Fin spec.d) :
    (ringInsertFwdRep spec ω gns m n hoff (tensorTwoCopy P Q) f) σ =
      ∑ τ : Fin n → Fin spec.d,
        embedRingWindow 0 hoff Q σ τ • gns.π_line (-(2 * (m : ℤ))) (m + (2 * m + 1) + m) P (f τ) := by
  let len := m + (2 * m + 1) + m
  change ∑ τ₂ : Fin len → Fin spec.d,
      gns.π_line (-(2 * (m : ℤ))) len (twoCopySlice1 (tensorTwoCopy P Q) (ringWin hoff σ) τ₂)
        (f (ringUpd hoff σ τ₂)) = _
  have hsmul : ∀ τ₂ : Fin len → Fin spec.d,
      twoCopySlice1 (tensorTwoCopy P Q) (ringWin hoff σ) τ₂ = Q (ringWin hoff σ) τ₂ • P := by
    intro τ₂; ext σ₁ τ₁
    change P σ₁ τ₁ * Q (ringWin hoff σ) τ₂ = Q (ringWin hoff σ) τ₂ * P σ₁ τ₁
    exact mul_comm _ _
  simp_rw [hsmul, map_smul, LinearMap.smul_apply]
  let S : Finset (Fin n → Fin spec.d) :=
    Finset.univ.filter (fun τ : Fin n → Fin spec.d =>
      ∀ k : Fin n, (k.val < 0 ∨ 0 + len ≤ k.val) → σ k = τ k)
  symm
  rw [← Finset.sum_subset (Finset.subset_univ S)]
  · symm
    refine Finset.sum_bij (fun τ₂ _ => ringUpd hoff σ τ₂)
      (fun τ₂ _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun k hk => by
        dsimp only [ringUpd]; rw [dite_false_eq (by omega)]⟩)
      (fun a _ b _ h => by
        have := congrArg (ringWin hoff) h; rwa [ringWin_ringUpd, ringWin_ringUpd] at this)
      (fun τ hτ => ?_) (fun τ₂ _ => ?_)
    · refine ⟨ringWin hoff τ, Finset.mem_univ _, ?_⟩
      funext k
      dsimp only [ringUpd, ringWin]
      by_cases hk : k.val < len
      · rw [dite_true_eq hk]
      · rw [dite_false_eq hk]; exact (Finset.mem_filter.mp hτ).2 k (Or.inr (by omega))
    · unfold embedRingWindow
      rw [ite_true_eq (fun k hk => by dsimp only [ringUpd]; rw [dite_false_eq (by omega)])]
      have hwin : (fun j : Fin len => ringUpd hoff σ τ₂ ⟨0 + j.val, by have := j.isLt; omega⟩) = τ₂ := by
        funext j; dsimp only [ringUpd]; rw [dite_true_eq (by have := j.isLt; omega)]; congr 1; apply Fin.ext; simp
      have hwinσ : (fun j : Fin len => σ ⟨0 + j.val, by have := j.isLt; omega⟩) = ringWin hoff σ := by
        funext j; dsimp only [ringWin]; congr 1; apply Fin.ext; simp
      rw [hwin, hwinσ]
  · intro τ _ hτ
    have hnot : ¬ ∀ k : Fin n, (k.val < 0 ∨ 0 + len ≤ k.val) → σ k = τ k :=
      fun h => hτ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    unfold embedRingWindow
    rw [ite_false_eq hnot, zero_smul]

/-- Explicit reverse two-copy `*-representation` `π_rev Y := π_fwd (swapRightHalf * Y * swapRightHalf)`
on `RingInsertAmbient gns.H_line spec.d n`. -/
noncomputable def ringInsertRevRep (spec : SpinChainSpec) (ω : InfiniteLineState spec.d)
    (gns : SingleLineGNSDomain spec ω) (m n : ℕ)
    (hoff : 0 + (m + (2 * m + 1) + m) ≤ n) :
    TwoCopyObs spec.d (m + (2 * m + 1) + m) →ₗ[ℂ]
      (RingInsertAmbient gns.H_line spec.d n →ₗ[ℂ] RingInsertAmbient gns.H_line spec.d n) :=
  let S := swapRightHalf spec.d m
  { toFun := fun Y => ringInsertFwdRep spec ω gns m n hoff (S * Y * S)
    map_add' := fun A B => by simp only [Matrix.mul_add, Matrix.add_mul, map_add]
    map_smul' := fun c A => by simp only [Matrix.mul_smul, Matrix.smul_mul, map_smul]; rfl }

/-- **Derived Domain Invariance under `π_rev`:** -/
theorem ringInsertRevRep_mem_dom (spec : SpinChainSpec) (ω : InfiniteLineState spec.d)
    (gns : SingleLineGNSDomain spec ω) (m n : ℕ)
    (hoff : 0 + (m + (2 * m + 1) + m) ≤ n)
    (Y : TwoCopyObs spec.d (m + (2 * m + 1) + m))
    (f : RingInsertAmbient gns.H_line spec.d n)
    (hf : f ∈ ringInsertDomSubmodule spec ω gns n) :
    ringInsertRevRep spec ω gns m n hoff Y f ∈ ringInsertDomSubmodule spec ω gns n :=
  ringInsertFwdRep_mem_dom spec ω gns m n hoff _ f hf

theorem ringInsertRevRep_mul (spec : SpinChainSpec) (ω : InfiniteLineState spec.d)
    (gns : SingleLineGNSDomain spec ω) (m n : ℕ)
    (hoff : 0 + (m + (2 * m + 1) + m) ≤ n)
    (A B : TwoCopyObs spec.d (m + (2 * m + 1) + m))
    (f : RingInsertAmbient gns.H_line spec.d n) :
    ringInsertRevRep spec ω gns m n hoff (A * B) f =
      ringInsertRevRep spec ω gns m n hoff A (ringInsertRevRep spec ω gns m n hoff B f) := by
  dsimp only [ringInsertRevRep, LinearMap.coe_mk, AddHom.coe_mk]
  rw [← ringInsertFwdRep_mul]
  congr 2
  exact (mat_conj_mul_sec7 (swapRightHalf spec.d m) A B (swapRightHalf_mul_self spec.d m)).symm

theorem ringInsertRevRep_one (spec : SpinChainSpec) (ω : InfiniteLineState spec.d)
    (gns : SingleLineGNSDomain spec ω) (m n : ℕ)
    (hoff : 0 + (m + (2 * m + 1) + m) ≤ n)
    (f : RingInsertAmbient gns.H_line spec.d n) :
    ringInsertRevRep spec ω gns m n hoff 1 f = f := by
  dsimp only [ringInsertRevRep, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Matrix.mul_one, swapRightHalf_mul_self, ringInsertFwdRep_one]

theorem ringInsertRevRep_adj (spec : SpinChainSpec) (ω : InfiniteLineState spec.d)
    (gns : SingleLineGNSDomain spec ω) (m n : ℕ)
    (hoff : 0 + (m + (2 * m + 1) + m) ≤ n)
    (A : TwoCopyObs spec.d (m + (2 * m + 1) + m))
    (f h : RingInsertAmbient gns.H_line spec.d n) :
    inner ℂ f (ringInsertRevRep spec ω gns m n hoff Aᴴ h) =
      inner ℂ (ringInsertRevRep spec ω gns m n hoff A f) h := by
  dsimp only [ringInsertRevRep, LinearMap.coe_mk, AddHom.coe_mk]
  have hH : swapRightHalf spec.d m * Aᴴ * swapRightHalf spec.d m =
      (swapRightHalf spec.d m * A * swapRightHalf spec.d m)ᴴ := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, swapRightHalf_conjTranspose,
      Matrix.mul_assoc]
  rw [hH]
  exact ringInsertFwdRep_adj spec ω gns m n hoff _ f h

/-- Explicit forward columns `J₀ i = Ω_line ⊗ ψ i` in `RingInsertAmbient gns.H_line spec.d n`. -/
def ringInsertJ0 (spec : SpinChainSpec) (ω : InfiniteLineState spec.d)
    (gns : SingleLineGNSDomain spec ω) (n : ℕ)
    (ψ : Fin 2 → (Fin n → Fin spec.d) → ℂ) (i : Fin 2) :
    RingInsertAmbient gns.H_line spec.d n :=
  WithLp.toLp 2 (fun σ : Fin n → Fin spec.d => ψ i σ • gns.Ω_line)

/-- **Derived Domain Membership `J₀ i ∈ Dom_AB`:** -/
theorem ringInsertJ0_mem_dom (spec : SpinChainSpec) (ω : InfiniteLineState spec.d)
    (gns : SingleLineGNSDomain spec ω) (n : ℕ)
    (ψ : Fin 2 → (Fin n → Fin spec.d) → ℂ) (i : Fin 2) :
    ringInsertJ0 spec ω gns n ψ i ∈ ringInsertDomSubmodule spec ω gns n :=
  fun σ => gns.Dom_line.smul_mem (ψ i σ) gns.hΩ_dom

/-- **Derived `α ⊗ ν` Elementary-Tensor Identity on `RingInsertAmbient` (zero assumptions!):** -/
theorem ringInsertJ0_inner_tensor (spec : SpinChainSpec) (ω : InfiniteLineState spec.d)
    (gns : SingleLineGNSDomain spec ω) (m n : ℕ)
    (hoff : 0 + (m + (2 * m + 1) + m) ≤ n)
    (ψ : Fin 2 → (Fin n → Fin spec.d) → ℂ)
    (P Q : LocalObs spec.d (m + (2 * m + 1) + m)) (i j : Fin 2) :
    let len := m + (2 * m + 1) + m
    let α := stateDensityMatrix ω (-(2 * (m : ℤ))) len
    inner ℂ (ringInsertJ0 spec ω gns n ψ i)
      (ringInsertFwdRep spec ω gns m n hoff (tensorTwoCopy P Q) (ringInsertJ0 spec ω gns n ψ j)) =
      densityEval α P * (star (ψ i) ⬝ᵥ (embedRingWindow 0 hoff Q *ᵥ ψ j)) := by
  intro len α
  rw [PiLp.inner_apply]
  simp_rw [ringInsertFwdRep_tensorTwoCopy_apply]
  change ∑ σ, inner ℂ (ψ i σ • gns.Ω_line)
      (∑ τ, embedRingWindow 0 hoff Q σ τ • gns.π_line (-(2 * (m : ℤ))) len P (ψ j τ • gns.Ω_line)) = _
  simp_rw [map_smul, inner_sum, inner_smul_left, inner_smul_right, gns.hπ_state,
    ← densityEval_stateDensityMatrix]
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun σ _ => Finset.sum_congr rfl (fun τ _ => ?_))
  rw [Complex.star_def]
  ring

-- `ringInsertAOp` is defined in `Defs/ExternalInputs.lean`.

/-- **Derived `A_op ≥ 0` on `Dom_AB`:** -/
theorem ringInsertAOp_nonneg (spec : SpinChainSpec) (ω : InfiniteLineState spec.d)
    (gns : SingleLineGNSDomain spec ω) (n : ℕ) (hn1 : 1 ≤ n) (g : OnSiteSymmetry spec)
    (f : ringInsertDomSubmodule spec ω gns n) :
    0 ≤ (inner ℂ (f : RingInsertAmbient gns.H_line spec.d n)
      (ringInsertAOp spec ω gns n hn1 g f)).re := by
  let hn0 : 0 < n := Nat.lt_of_lt_of_le Nat.zero_lt_one hn1
  let H_shift := ringHamiltonian spec n hn0 g - (ringGroundEnergy spec n hn1 g : ℂ) • 1
  rw [PiLp.inner_apply]
  change 0 ≤ (∑ σ, inner ℂ (f.1 σ) (gns.K_line ⟨f.1 σ, f.2 σ⟩ + ∑ τ, H_shift σ τ • f.1 τ)).re
  simp_rw [inner_add_right, inner_sum, inner_smul_right, Finset.sum_add_distrib, Complex.add_re]
  refine add_nonneg ?_ ?_
  · rw [Complex.re_sum]
    exact Finset.sum_nonneg (fun σ _ => gns.hK_nonneg ⟨f.1 σ, f.2 σ⟩)
  · exact ringHamiltonian_sub_groundEnergy_tensor_nonneg spec n hn1 g (fun σ => f.1 σ)

/-- **Derived Eigenvalue Equations for `A_op` on `J₀ 0` and `J₀ 1`:** -/
theorem ringInsertAOp_J0 (spec : SpinChainSpec) (ω : InfiniteLineState spec.d)
    (gns : SingleLineGNSDomain spec ω) (n : ℕ) (hn1 : 1 ≤ n) (g : OnSiteSymmetry spec)
    (ψ : Fin 2 → (Fin n → Fin spec.d) → ℂ)
    (hψ0 : ringHamiltonian spec n (Nat.lt_of_lt_of_le Nat.zero_lt_one hn1) g *ᵥ ψ 0 =
      (ringGroundEnergy spec n hn1 g : ℂ) • ψ 0)
    (hψ1 : ringHamiltonian spec n (Nat.lt_of_lt_of_le Nat.zero_lt_one hn1) g *ᵥ ψ 1 =
      (ringSecondEnergy spec n hn1 g : ℂ) • ψ 1) :
    ringInsertAOp spec ω gns n hn1 g
      ⟨ringInsertJ0 spec ω gns n ψ 0, ringInsertJ0_mem_dom spec ω gns n ψ 0⟩ = 0 ∧
    ringInsertAOp spec ω gns n hn1 g
      ⟨ringInsertJ0 spec ω gns n ψ 1, ringInsertJ0_mem_dom spec ω gns n ψ 1⟩ =
      (ringGap spec n hn1 g : ℂ) • ringInsertJ0 spec ω gns n ψ 1 := by
  let hn0 : 0 < n := Nat.lt_of_lt_of_le Nat.zero_lt_one hn1
  let H_shift := ringHamiltonian spec n hn0 g - (ringGroundEnergy spec n hn1 g : ℂ) • 1
  constructor
  · ext σ
    have hsub : (⟨ψ 0 σ • gns.Ω_line, gns.Dom_line.smul_mem (ψ 0 σ) gns.hΩ_dom⟩ : gns.Dom_line) =
        ψ 0 σ • ⟨gns.Ω_line, gns.hΩ_dom⟩ := Subtype.ext rfl
    change gns.K_line ⟨ψ 0 σ • gns.Ω_line, _⟩ + ∑ τ, H_shift σ τ • (ψ 0 τ • gns.Ω_line) = 0
    rw [hsub, map_smul, gns.hK_vac, smul_zero, zero_add]
    simp_rw [smul_smul, ← Finset.sum_smul]
    have hmul : (∑ τ, H_shift σ τ * ψ 0 τ) = 0 := by
      change (H_shift *ᵥ ψ 0) σ = 0
      dsimp only [H_shift]
      rw [Matrix.sub_mulVec, hψ0, Matrix.smul_mulVec, Matrix.one_mulVec, sub_self, Pi.zero_apply]
    rw [hmul, zero_smul]
  · ext σ
    have hsub : (⟨ψ 1 σ • gns.Ω_line, gns.Dom_line.smul_mem (ψ 1 σ) gns.hΩ_dom⟩ : gns.Dom_line) =
        ψ 1 σ • ⟨gns.Ω_line, gns.hΩ_dom⟩ := Subtype.ext rfl
    change gns.K_line ⟨ψ 1 σ • gns.Ω_line, _⟩ + ∑ τ, H_shift σ τ • (ψ 1 τ • gns.Ω_line) =
      (ringGap spec n hn1 g : ℂ) • (ψ 1 σ • gns.Ω_line)
    rw [hsub, map_smul, gns.hK_vac, smul_zero, zero_add]
    simp_rw [smul_smul, ← Finset.sum_smul]
    have hmul : (∑ τ, H_shift σ τ * ψ 1 τ) = (ringGap spec n hn1 g : ℂ) * ψ 1 σ := by
      change (H_shift *ᵥ ψ 1) σ = _
      dsimp only [H_shift]
      rw [Matrix.sub_mulVec, hψ1, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.sub_apply,
        Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
      unfold ringGap
      push_cast
      ring
    rw [hmul]

/-- **Derived Commutator `[A_op, π_fwd Y] f = π_fwd ([twoWindowSumHam, Y]) f` in `H_AB`
for every inner-window `Y` and `f ∈ Dom_AB`:** -/
theorem ringInsertAOp_comm_fwdRep (spec : SpinChainSpec) (ω : InfiniteLineState spec.d)
    (gns : SingleLineGNSDomain spec ω)
    (m n : ℕ) (hrm : spec.r < m) (hn1 : 1 ≤ n) (hn : 16 * (m + 1) ^ 2 ≤ n)
    (g : OnSiteSymmetry spec)
    (Y₀ : TwoCopyObs spec.d (2 * m + 1))
    (f : ringInsertDomSubmodule spec ω gns n) :
    let len := m + (2 * m + 1) + m
    let hoff : 0 + len ≤ n := by dsimp only [len]; nlinarith
    let Y := embedTwoWindow (le_refl m) Y₀
    let H12 := twoWindowSumHam spec.d spec.r m spec.hr (le_of_lt hrm) spec.p
    ringInsertAOp spec ω gns n hn1 g
      ⟨ringInsertFwdRep spec ω gns m n hoff Y f.1,
        ringInsertFwdRep_mem_dom spec ω gns m n hoff Y f.1 f.2⟩ -
      ringInsertFwdRep spec ω gns m n hoff Y (ringInsertAOp spec ω gns n hn1 g f) =
      ringInsertFwdRep spec ω gns m n hoff (H12 * Y - Y * H12) f.1 := by
  intro len hoff Y H12
  let hn0 : 0 < n := Nat.lt_of_lt_of_le Nat.zero_lt_one hn1
  let H_shift := ringHamiltonian spec n hn0 g - (ringGroundEnergy spec n hn1 g : ℂ) • 1
  let HI := meetingHamOnI spec.d spec.r m spec.hr (le_of_lt hrm) spec.p
  have hH12_eq : H12 = tensorTwoCopy HI 1 + tensorTwoCopy 1 HI := by
    ext ⟨σ₁, σ₂⟩ ⟨τ₁, τ₂⟩
    simp only [H12, HI, twoWindowSumHam, Matrix.add_apply, tensorTwoCopy, Matrix.one_apply,
      mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul]
  have hline : ∀ σ : Fin n → Fin spec.d,
      gns.K_line ⟨(ringInsertFwdRep spec ω gns m n hoff Y f.1) σ,
        ringInsertFwdRep_mem_dom spec ω gns m n hoff Y f.1 f.2 σ⟩ -
      (∑ τ₂ : Fin len → Fin spec.d,
        gns.π_line (-(2 * (m : ℤ))) len (twoCopySlice1 Y (ringWin hoff σ) τ₂)
          (gns.K_line ⟨f.1 (ringUpd hoff σ τ₂), f.2 (ringUpd hoff σ τ₂)⟩)) =
      (ringInsertFwdRep spec ω gns m n hoff (tensorTwoCopy HI 1 * Y - Y * tensorTwoCopy HI 1) f.1) σ := by
    intro σ
    have hsum_sub :
        (⟨(ringInsertFwdRep spec ω gns m n hoff Y f.1) σ,
          ringInsertFwdRep_mem_dom spec ω gns m n hoff Y f.1 f.2 σ⟩ : gns.Dom_line) =
        ∑ τ₂ : Fin len → Fin spec.d,
          ⟨gns.π_line (-(2 * (m : ℤ))) len (twoCopySlice1 Y (ringWin hoff σ) τ₂)
            (f.1 (ringUpd hoff σ τ₂)),
           gns.hπ_dom _ _ _ _ (f.2 (ringUpd hoff σ τ₂))⟩ := by
      apply Subtype.ext
      rw [Submodule.coe_sum]
      rfl
    rw [hsum_sub, map_sum, ← Finset.sum_sub_distrib]
    change ∑ τ₂, _ = ∑ τ₂, gns.π_line _ _
        (twoCopySlice1 (tensorTwoCopy HI 1 * Y - Y * tensorTwoCopy HI 1) (ringWin hoff σ) τ₂)
        (f.1 (ringUpd hoff σ τ₂))
    refine Finset.sum_congr rfl (fun τ₂ _ => ?_)
    have hslice : ∃ P₀ : LocalObs spec.d (2 * m + 1),
        twoCopySlice1 Y (ringWin hoff σ) τ₂ = shiftEmbed m (2 * m + 1) m P₀ := by
      by_cases h2 : ∀ s : Fin len, (s.val < m ∨ m + (2 * m + 1) ≤ s.val) →
          ringWin hoff σ s = τ₂ s
      · refine ⟨fun a b => Y₀ (a, fun j => ringWin hoff σ ⟨m + j.val, by have := j.isLt; omega⟩)
            (b, fun j => τ₂ ⟨m + j.val, by have := j.isLt; omega⟩), ?_⟩
        ext σ₁ τ₁
        change Y (σ₁, ringWin hoff σ) (τ₁, τ₂) = shiftEmbed m (2 * m + 1) m _ σ₁ τ₁
        unfold Y embedTwoWindow shiftEmbed
        dsimp only
        have hpad : 2 * m - m = m := by omega
        simp only [hpad]
        by_cases h1 : ∀ s : Fin len, (s.val < m ∨ m + (2 * m + 1) ≤ s.val) → σ₁ s = τ₁ s
        · rw [ite_true_eq (fun s hs => ⟨h1 s hs, h2 s hs⟩), ite_true_eq h1]
        · rw [ite_false_eq (fun h => h1 (fun s hs => (h s hs).1)), ite_false_eq h1]
      · refine ⟨0, ?_⟩
        ext σ₁ τ₁
        change Y (σ₁, ringWin hoff σ) (τ₁, τ₂) = shiftEmbed m (2 * m + 1) m 0 σ₁ τ₁
        unfold Y embedTwoWindow shiftEmbed
        dsimp only
        have hpad : 2 * m - m = m := by omega
        simp only [hpad]
        rw [ite_false_eq (fun h => h2 (fun s hs => (h s hs).2))]
        simp
    obtain ⟨P₀, hP₀⟩ := hslice
    have hK_eq :
        gns.K_line ⟨gns.π_line (-(2 * (m : ℤ))) len (twoCopySlice1 Y (ringWin hoff σ) τ₂)
            (f.1 (ringUpd hoff σ τ₂)), gns.hπ_dom _ _ _ _ (f.2 (ringUpd hoff σ τ₂))⟩ =
        gns.K_line ⟨gns.π_line (-(2 * (m : ℤ))) len (shiftEmbed m (2 * m + 1) m P₀)
            (f.1 (ringUpd hoff σ τ₂)), gns.hπ_dom _ _ _ _ (f.2 (ringUpd hoff σ τ₂))⟩ := by
      congr 1; apply Subtype.ext; rw [hP₀]
    rw [hK_eq, hP₀, gns.hK_comm m (le_of_lt hrm) P₀ ⟨f.1 (ringUpd hoff σ τ₂), f.2 (ringUpd hoff σ τ₂)⟩]
    congr 2
    rw [← hP₀]
    ext σ₁ τ₁
    simp only [twoCopySlice1, Matrix.of_apply, Matrix.sub_apply, Matrix.mul_apply, tensorTwoCopy,
      Matrix.one_apply, Fintype.sum_prod_type]
    congr 1
    · symm
      rw [Finset.sum_comm]
      rw [Finset.sum_eq_single (ringWin hoff σ)]
      · simp; rfl
      · intro x _ hx; exact Finset.sum_eq_zero (fun _ _ => by simp [hx.symm])
      · intro h; exact absurd (Finset.mem_univ _) h
    · symm
      rw [Finset.sum_comm]
      rw [Finset.sum_eq_single τ₂]
      · simp; rfl
      · intro x _ hx; exact Finset.sum_eq_zero (fun _ _ => by simp [hx])
      · intro h; exact absurd (Finset.mem_univ _) h
  have hring : ∀ σ : Fin n → Fin spec.d,
      (∑ τ : Fin n → Fin spec.d, H_shift σ τ • (ringInsertFwdRep spec ω gns m n hoff Y f.1) τ) -
      (∑ τ₂ : Fin len → Fin spec.d,
        gns.π_line (-(2 * (m : ℤ))) len (twoCopySlice1 Y (ringWin hoff σ) τ₂)
          (∑ τ : Fin n → Fin spec.d, H_shift (ringUpd hoff σ τ₂) τ • f.1 τ)) =
      (ringInsertFwdRep spec ω gns m n hoff (tensorTwoCopy 1 HI * Y - Y * tensorTwoCopy 1 HI) f.1) σ := by
    intro σ
    let Qslice (σ₁ τ₁ : Fin len → Fin spec.d) : LocalObs spec.d len :=
      fun σ₂ τ₂ => Y (σ₁, σ₂) (τ₁, τ₂)
    have hY_decomp : Y = ∑ σ₁ : Fin len → Fin spec.d, ∑ τ₁ : Fin len → Fin spec.d,
        tensorTwoCopy (Matrix.single σ₁ τ₁ (1 : ℂ)) (Qslice σ₁ τ₁) := by
      ext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩
      simp only [Matrix.sum_apply, tensorTwoCopy, Matrix.single_apply, Qslice]
      rw [Finset.sum_eq_single a₁]
      · rw [Finset.sum_eq_single b₁]
        · simp
        · intro τ₁ _ h; simp [h]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro σ₁ _ h; exact Finset.sum_eq_zero (fun _ _ => by simp [h])
      · intro h; exact absurd (Finset.mem_univ _) h
    have hQ_inner : ∀ σ₁ τ₁ : Fin len → Fin spec.d,
        ∃ Q₀ : LocalObs spec.d (2 * m + 1), Qslice σ₁ τ₁ = shiftEmbed m (2 * m + 1) m Q₀ := by
      intro σ₁ τ₁
      by_cases h1 : ∀ s : Fin len, (s.val < m ∨ m + (2 * m + 1) ≤ s.val) → σ₁ s = τ₁ s
      · refine ⟨fun a b => Y₀ (fun j => σ₁ ⟨m + j.val, by have := j.isLt; omega⟩, a)
            (fun j => τ₁ ⟨m + j.val, by have := j.isLt; omega⟩, b), ?_⟩
        ext σ₂ τ₂
        unfold Qslice Y embedTwoWindow shiftEmbed
        dsimp only
        have hpad : 2 * m - m = m := by omega
        simp only [hpad]
        by_cases h2 : ∀ s : Fin len, (s.val < m ∨ m + (2 * m + 1) ≤ s.val) → σ₂ s = τ₂ s
        · rw [ite_true_eq (fun s hs => ⟨h1 s hs, h2 s hs⟩), ite_true_eq h2]
        · rw [ite_false_eq (fun h => h2 (fun s hs => (h s hs).2)), ite_false_eq h2]
      · refine ⟨0, ?_⟩
        ext σ₂ τ₂
        unfold Qslice Y embedTwoWindow shiftEmbed
        dsimp only
        have hpad : 2 * m - m = m := by omega
        simp only [hpad]
        rw [ite_false_eq (fun h => h1 (fun s hs => (h s hs).1))]
        simp
    have helem : ∀ (P : LocalObs spec.d len) (Q₀ : LocalObs spec.d (2 * m + 1)),
        let Q := shiftEmbed m (2 * m + 1) m Q₀
        (∑ τ : Fin n → Fin spec.d,
          H_shift σ τ • (ringInsertFwdRep spec ω gns m n hoff (tensorTwoCopy P Q) f.1) τ) -
        (ringInsertFwdRep spec ω gns m n hoff (tensorTwoCopy P Q)
          (WithLp.toLp 2 (fun ρ : Fin n → Fin spec.d => ∑ τ, H_shift ρ τ • f.1 τ))) σ =
        (ringInsertFwdRep spec ω gns m n hoff
          (tensorTwoCopy 1 HI * tensorTwoCopy P Q - tensorTwoCopy P Q * tensorTwoCopy 1 HI) f.1) σ := by
      intro P Q₀ Q
      have hT1 : tensorTwoCopy 1 HI * tensorTwoCopy P Q - tensorTwoCopy P Q * tensorTwoCopy 1 HI =
          tensorTwoCopy P (HI * Q - Q * HI) := by
        ext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩
        simp only [Matrix.sub_apply, Matrix.mul_apply, tensorTwoCopy, Matrix.one_apply,
          Fintype.sum_prod_type]
        have hA : ∑ x : Fin len → Fin spec.d, ∑ y : Fin len → Fin spec.d,
            (if a₁ = x then (1 : ℂ) else 0) * HI a₂ y * (P x b₁ * Q y b₂) =
            P a₁ b₁ * ∑ y : Fin len → Fin spec.d, HI a₂ y * Q y b₂ := by
          rw [Finset.sum_eq_single a₁]
          · simp [Finset.mul_sum]; refine Finset.sum_congr rfl (fun _ _ => by ring)
          · intro x _ hx; exact Finset.sum_eq_zero (fun _ _ => by simp [hx.symm])
          · intro h; exact absurd (Finset.mem_univ _) h
        have hB : ∑ x : Fin len → Fin spec.d, ∑ y : Fin len → Fin spec.d,
            P a₁ x * Q a₂ y * ((if x = b₁ then (1 : ℂ) else 0) * HI y b₂) =
            P a₁ b₁ * ∑ y : Fin len → Fin spec.d, Q a₂ y * HI y b₂ := by
          rw [Finset.sum_eq_single b₁]
          · simp [Finset.mul_sum]; refine Finset.sum_congr rfl (fun _ _ => by ring)
          · intro x _ hx; exact Finset.sum_eq_zero (fun _ _ => by simp [hx])
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hA, hB, ← mul_sub]
      rw [hT1]
      simp_rw [ringInsertFwdRep_tensorTwoCopy_apply]
      have hcomm :
          H_shift * embedRingWindow 0 hoff Q - embedRingWindow 0 hoff Q * H_shift =
          embedRingWindow 0 hoff (HI * Q - Q * HI) := by
        have hsub : H_shift * embedRingWindow 0 hoff Q - embedRingWindow 0 hoff Q * H_shift =
            ringHamiltonian spec n hn0 g * embedRingWindow 0 hoff Q -
            embedRingWindow 0 hoff Q * ringHamiltonian spec n hn0 g := by
          dsimp only [H_shift]
          rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
            Matrix.one_mul, Matrix.mul_one]
          abel
        rw [hsub]
        exact ringHamiltonian_comm_embedRingWindow spec m n hrm hn1 hn g Q₀
      rw [← hcomm]
      have hL :
          ∑ τ : Fin n → Fin spec.d,
            H_shift σ τ • ∑ ρ : Fin n → Fin spec.d,
              embedRingWindow 0 hoff Q τ ρ • gns.π_line (-(2 * (m : ℤ))) len P (f.1 ρ) =
          ∑ ρ : Fin n → Fin spec.d,
            (H_shift * embedRingWindow 0 hoff Q) σ ρ • gns.π_line (-(2 * (m : ℤ))) len P (f.1 ρ) := by
        simp_rw [Finset.smul_sum, smul_smul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun ρ _ => ?_)
        rw [Matrix.mul_apply, Finset.sum_smul]
      have hR :
          ∑ τ : Fin n → Fin spec.d,
            embedRingWindow 0 hoff Q σ τ •
              gns.π_line (-(2 * (m : ℤ))) len P (∑ ρ : Fin n → Fin spec.d, H_shift τ ρ • f.1 ρ) =
          ∑ ρ : Fin n → Fin spec.d,
            (embedRingWindow 0 hoff Q * H_shift) σ ρ • gns.π_line (-(2 * (m : ℤ))) len P (f.1 ρ) := by
        simp_rw [map_sum, map_smul, Finset.smul_sum, smul_smul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun ρ _ => ?_)
        rw [Matrix.mul_apply, Finset.sum_smul]
      rw [hL, hR, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun ρ _ => ?_)
      rw [Matrix.sub_apply, sub_smul]
    let f_ring : RingInsertAmbient gns.H_line spec.d n :=
      WithLp.toLp 2 (fun ρ : Fin n → Fin spec.d => ∑ τ, H_shift ρ τ • f.1 τ)
    change (∑ τ, H_shift σ τ • (ringInsertFwdRep spec ω gns m n hoff Y f.1) τ) -
        (ringInsertFwdRep spec ω gns m n hoff Y f_ring) σ = _
    have hpi_sum : ∀ (G : (Fin len → Fin spec.d) → RingInsertAmbient gns.H_line spec.d n)
        (ρ : Fin n → Fin spec.d), (∑ i, G i) ρ = ∑ i, G i ρ := by
      intro G ρ
      change (WithLp.ofLp (∑ i, G i)) ρ = ∑ i, G i ρ
      rw [WithLp.ofLp_sum, Finset.sum_apply]
    conv_lhs => rw [hY_decomp]
    conv_rhs => rw [hY_decomp]
    simp only [map_sum, LinearMap.sum_apply, Matrix.mul_sum, Matrix.sum_mul]
    have hrhs_sub :
        (ringInsertFwdRep spec ω gns m n hoff
          ((∑ σ₁, ∑ τ₁, tensorTwoCopy 1 HI * tensorTwoCopy (Matrix.single σ₁ τ₁ 1) (Qslice σ₁ τ₁)) -
           (∑ σ₁, ∑ τ₁, tensorTwoCopy (Matrix.single σ₁ τ₁ 1) (Qslice σ₁ τ₁) * tensorTwoCopy 1 HI)) f.1) σ =
        ∑ σ₁, ∑ τ₁,
          (ringInsertFwdRep spec ω gns m n hoff
            (tensorTwoCopy 1 HI * tensorTwoCopy (Matrix.single σ₁ τ₁ 1) (Qslice σ₁ τ₁) -
             tensorTwoCopy (Matrix.single σ₁ τ₁ 1) (Qslice σ₁ τ₁) * tensorTwoCopy 1 HI) f.1) σ := by
      rw [← Finset.sum_sub_distrib]
      simp_rw [← Finset.sum_sub_distrib]
      rw [map_sum, LinearMap.sum_apply, hpi_sum]
      refine Finset.sum_congr rfl (fun σ₁ _ => ?_)
      rw [map_sum, LinearMap.sum_apply, hpi_sum]
    have hlhs_expand :
        (∑ τ, H_shift σ τ • (∑ σ₁, ∑ τ₁,
          ringInsertFwdRep spec ω gns m n hoff (tensorTwoCopy (Matrix.single σ₁ τ₁ 1) (Qslice σ₁ τ₁)) f.1) τ) -
        (∑ σ₁, ∑ τ₁,
          ringInsertFwdRep spec ω gns m n hoff (tensorTwoCopy (Matrix.single σ₁ τ₁ 1) (Qslice σ₁ τ₁)) f_ring) σ =
        (∑ τ, H_shift σ τ • ∑ σ₁, ∑ τ₁,
          (ringInsertFwdRep spec ω gns m n hoff (tensorTwoCopy (Matrix.single σ₁ τ₁ 1) (Qslice σ₁ τ₁)) f.1) τ) -
        (∑ σ₁, ∑ τ₁,
          (ringInsertFwdRep spec ω gns m n hoff (tensorTwoCopy (Matrix.single σ₁ τ₁ 1) (Qslice σ₁ τ₁)) f_ring) σ) := by
      congr 1
      · refine Finset.sum_congr rfl (fun τ _ => ?_)
        congr 1
        rw [hpi_sum]
        refine Finset.sum_congr rfl (fun σ₁ _ => hpi_sum _ τ)
      · rw [hpi_sum]
        refine Finset.sum_congr rfl (fun σ₁ _ => hpi_sum _ σ)
    rw [hrhs_sub, hlhs_expand]
    simp_rw [Finset.smul_sum]
    rw [Finset.sum_comm]
    conv_lhs =>
      arg 1; arg 2; ext σ₁
      rw [Finset.sum_comm]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun σ₁ _ => ?_)
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun τ₁ _ => ?_)
    obtain ⟨Q₀, hQ₀⟩ := hQ_inner σ₁ τ₁
    rw [hQ₀]
    exact helem (Matrix.single σ₁ τ₁ 1) Q₀
  ext σ
  have h1 := hline σ
  have h2 := hring σ
  have htot : H12 * Y - Y * H12 =
      (tensorTwoCopy HI 1 * Y - Y * tensorTwoCopy HI 1) +
      (tensorTwoCopy 1 HI * Y - Y * tensorTwoCopy 1 HI) := by
    rw [hH12_eq, Matrix.add_mul, Matrix.mul_add]
    abel
  rw [htot, map_add, LinearMap.add_apply]
  change (gns.K_line ⟨(ringInsertFwdRep spec ω gns m n hoff Y f.1) σ, _⟩ +
      ∑ τ, H_shift σ τ • (ringInsertFwdRep spec ω gns m n hoff Y f.1) τ) -
    (∑ τ₂, gns.π_line (-(2 * (m : ℤ))) len (twoCopySlice1 Y (ringWin hoff σ) τ₂)
      (gns.K_line ⟨f.1 (ringUpd hoff σ τ₂), f.2 (ringUpd hoff σ τ₂)⟩ +
        ∑ τ, H_shift (ringUpd hoff σ τ₂) τ • f.1 τ)) =
    (ringInsertFwdRep spec ω gns m n hoff (tensorTwoCopy HI 1 * Y - Y * tensorTwoCopy HI 1) f.1) σ +
    (ringInsertFwdRep spec ω gns m n hoff (tensorTwoCopy 1 HI * Y - Y * tensorTwoCopy 1 HI) f.1) σ
  simp_rw [map_add, Finset.sum_add_distrib]
  rw [← h1, ← h2]
  abel

-- `ringInsertDOp`, `ringInsertBOp` are defined in `Defs/ExternalInputs.lean`.

/-- Pure finite-dimensional Hermiticity of `twoWindowCrossDiff` when `p.IsHermitian`. -/
theorem twoWindowCrossDiff_isHermitian {d r m : ℕ} (hr : 1 ≤ r) (hrm : r ≤ m)
    {p : LocalObs d r} (hp : p.IsHermitian) :
    (twoWindowCrossDiff d r m hr hrm p).IsHermitian := by
  have hterm : ∀ (j : Fin (r - 1)) (lc rc : Bool),
      (embedCrossTerm hr hrm j lc rc p).IsHermitian := by
    intro j lc rc
    ext ⟨σ₁, σ₂⟩ ⟨τ₁, τ₂⟩
    rw [Matrix.conjTranspose_apply]
    unfold embedCrossTerm
    dsimp only
    have hiff :
        (∀ s : Fin (m + (2 * m + 1) + m),
          ((s.val < 2 * m - (r - 1) + j.val ∨ 2 * m - (r - 1) + j.val + r ≤ s.val) →
            τ₁ s = σ₁ s ∧ τ₂ s = σ₂ s) ∧
          ((2 * m - (r - 1) + j.val ≤ s.val ∧ s.val < 2 * m - (r - 1) + j.val + r) →
            if (if s.val < 2 * m then lc else rc) then τ₁ s = σ₁ s else τ₂ s = σ₂ s)) ↔
        (∀ s : Fin (m + (2 * m + 1) + m),
          ((s.val < 2 * m - (r - 1) + j.val ∨ 2 * m - (r - 1) + j.val + r ≤ s.val) →
            σ₁ s = τ₁ s ∧ σ₂ s = τ₂ s) ∧
          ((2 * m - (r - 1) + j.val ≤ s.val ∧ s.val < 2 * m - (r - 1) + j.val + r) →
            if (if s.val < 2 * m then lc else rc) then σ₁ s = τ₁ s else σ₂ s = τ₂ s)) := by
      refine forall_congr' (fun s => and_congr ?_ ?_)
      · refine imp_congr_right (fun _ => and_congr eq_comm eq_comm)
      · refine imp_congr_right (fun _ => ?_); split_ifs <;> exact eq_comm
    by_cases hc :
        ∀ s : Fin (m + (2 * m + 1) + m),
          ((s.val < 2 * m - (r - 1) + j.val ∨ 2 * m - (r - 1) + j.val + r ≤ s.val) →
            σ₁ s = τ₁ s ∧ σ₂ s = τ₂ s) ∧
          ((2 * m - (r - 1) + j.val ≤ s.val ∧ s.val < 2 * m - (r - 1) + j.val + r) →
            if (if s.val < 2 * m then lc else rc) then σ₁ s = τ₁ s else σ₂ s = τ₂ s)
    · rw [ite_true_eq (hiff.mpr hc), ite_true_eq hc]
      have hp_entry := congrFun (congrFun hp
        (fun i : Fin r =>
          let pos : Fin (m + (2 * m + 1) + m) := ⟨2 * m - (r - 1) + j.val + i.val, by have := j.isLt; have := i.isLt; omega⟩
          if (if pos.val < 2 * m then lc else rc) then σ₂ pos else σ₁ pos))
        (fun i : Fin r =>
          let pos : Fin (m + (2 * m + 1) + m) := ⟨2 * m - (r - 1) + j.val + i.val, by have := j.isLt; have := i.isLt; omega⟩
          if (if pos.val < 2 * m then lc else rc) then τ₂ pos else τ₁ pos)
      simpa [Matrix.conjTranspose_apply] using hp_entry
    · rw [ite_false_eq (mt hiff.mp hc), ite_false_eq hc, star_zero]
  unfold twoWindowCrossDiff
  rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_sub, Matrix.conjTranspose_add,
    hterm j false true, hterm j true false, hterm j false false, hterm j true true]

/-- **Derived Symmetry of `A_op` on `Dom_AB`:** -/
theorem ringInsertAOp_symm (spec : SpinChainSpec) (ω : InfiniteLineState spec.d)
    (gns : SingleLineGNSDomain spec ω) (n : ℕ) (hn1 : 1 ≤ n) (g : OnSiteSymmetry spec)
    (u v : ringInsertDomSubmodule spec ω gns n) :
    inner ℂ (u : RingInsertAmbient gns.H_line spec.d n) (ringInsertAOp spec ω gns n hn1 g v) =
      inner ℂ (ringInsertAOp spec ω gns n hn1 g u) (v : RingInsertAmbient gns.H_line spec.d n) := by
  let hn0 : 0 < n := Nat.lt_of_lt_of_le Nat.zero_lt_one hn1
  let H_shift := ringHamiltonian spec n hn0 g - (ringGroundEnergy spec n hn1 g : ℂ) • 1
  have hH_herm : H_shift.IsHermitian := by
    dsimp only [H_shift]
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_one, ringHamiltonian_isHermitian spec n hn0 g]
    simp
  rw [PiLp.inner_apply, PiLp.inner_apply]
  change ∑ σ, inner ℂ (u.1 σ) (gns.K_line ⟨v.1 σ, v.2 σ⟩ + ∑ τ, H_shift σ τ • v.1 τ) =
    ∑ σ, inner ℂ (gns.K_line ⟨u.1 σ, u.2 σ⟩ + ∑ τ, H_shift σ τ • u.1 τ) (v.1 σ)
  simp_rw [inner_add_right, inner_add_left, inner_sum, sum_inner, inner_smul_right, inner_smul_left,
    Finset.sum_add_distrib]
  congr 1
  · exact Finset.sum_congr rfl (fun σ _ => gns.hK_symm ⟨u.1 σ, u.2 σ⟩ ⟨v.1 σ, v.2 σ⟩)
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun σ _ => Finset.sum_congr rfl (fun τ _ => ?_))
    have hent : H_shift τ σ = (starRingEnd ℂ) (H_shift σ τ) := by
      have h := congrFun (congrFun hH_herm τ) σ
      simpa [Matrix.conjTranspose_apply, Complex.star_def] using h.symm
    rw [hent]

/-- **Derived Symmetry of `B_op` on `Dom_AB`:** -/
theorem ringInsertBOp_symm (spec : SpinChainSpec) (ω : InfiniteLineState spec.d)
    (gns : SingleLineGNSDomain spec ω) (m n : ℕ) (hrm : spec.r < m) (hn1 : 1 ≤ n)
    (hoff : 0 + (m + (2 * m + 1) + m) ≤ n) (g : OnSiteSymmetry spec)
    (u v : ringInsertDomSubmodule spec ω gns n) :
    inner ℂ (u : RingInsertAmbient gns.H_line spec.d n)
        (ringInsertBOp spec ω gns m n hrm hn1 hoff g v) =
      inner ℂ (ringInsertBOp spec ω gns m n hrm hn1 hoff g u)
        (v : RingInsertAmbient gns.H_line spec.d n) := by
  unfold ringInsertBOp
  simp only [LinearMap.add_apply, LinearMap.comp_apply, Submodule.coe_subtype,
    inner_add_right, inner_add_left]
  congr 1
  · exact ringInsertAOp_symm spec ω gns n hn1 g u v
  · unfold ringInsertDOp
    have hDh : (twoWindowCrossDiff spec.d spec.r m spec.hr (le_of_lt hrm) spec.p)ᴴ =
        twoWindowCrossDiff spec.d spec.r m spec.hr (le_of_lt hrm) spec.p :=
      twoWindowCrossDiff_isHermitian spec.hr (le_of_lt hrm) spec.hp_herm
    conv_lhs => rw [← hDh]
    exact ringInsertFwdRep_adj spec ω gns m n hoff _ u.1 v.1

/-- **Derived Sewn-Window Commutator `[B_op, π_rev Y] = π_rev ([H₁₂, Y])` for EVERY inner-window `Y`:** -/
theorem ringInsertBOp_comm_revRep (spec : SpinChainSpec) (ω : InfiniteLineState spec.d)
    (gns : SingleLineGNSDomain spec ω)
    (m n : ℕ) (hrm : spec.r < m) (hn1 : 1 ≤ n) (hn : 16 * (m + 1) ^ 2 ≤ n)
    (g : OnSiteSymmetry spec)
    (Y₀ : TwoCopyObs spec.d (2 * m + 1))
    (f : ringInsertDomSubmodule spec ω gns n) :
    let len := m + (2 * m + 1) + m
    let hoff : 0 + len ≤ n := by dsimp only [len]; nlinarith
    let Y := embedTwoWindow (le_refl m) Y₀
    let H12 := twoWindowSumHam spec.d spec.r m spec.hr (le_of_lt hrm) spec.p
    let π_rev := ringInsertRevRep spec ω gns m n hoff
    let B_op := ringInsertBOp spec ω gns m n hrm hn1 hoff g
    B_op ⟨π_rev Y f.1, ringInsertRevRep_mem_dom spec ω gns m n hoff Y f.1 f.2⟩ -
      π_rev Y (B_op f) =
      π_rev (H12 * Y - Y * H12) f.1 := by
  intro len hoff Y H12 π_rev B_op
  let S := swapRightHalf spec.d m
  let D := twoWindowCrossDiff spec.d spec.r m spec.hr (le_of_lt hrm) spec.p
  let π_fwd := ringInsertFwdRep spec ω gns m n hoff
  let A_op := ringInsertAOp spec ω gns n hn1 g
  obtain ⟨Y₀', hY₀'⟩ := swapRightHalf_conj_embedTwoWindow Y₀
  have hS2 : S * S = 1 := swapRightHalf_mul_self spec.d m
  have hcommA : A_op ⟨π_rev Y f.1, ringInsertRevRep_mem_dom spec ω gns m n hoff Y f.1 f.2⟩ -
      π_rev Y (A_op f) = π_fwd (H12 * (S * Y * S) - (S * Y * S) * H12) f.1 := by
    have h := ringInsertAOp_comm_fwdRep spec ω gns m n hrm hn1 hn g Y₀' f
    have hsub_eq :
        (⟨π_rev Y f.1, ringInsertRevRep_mem_dom spec ω gns m n hoff Y f.1 f.2⟩ :
          ringInsertDomSubmodule spec ω gns n) =
        ⟨π_fwd (embedTwoWindow (le_refl m) Y₀') f.1,
          ringInsertFwdRep_mem_dom spec ω gns m n hoff _ f.1 f.2⟩ := by
      apply Subtype.ext; change π_fwd (S * Y * S) f.1 = _; rw [hY₀']
    rw [hsub_eq]
    have h1 : π_rev Y (A_op f) = π_fwd (embedTwoWindow (le_refl m) Y₀') (A_op f) := by
      change π_fwd (S * Y * S) (A_op f) = _; rw [hY₀']
    rw [h1, hY₀']
    exact h
  have hcommD : ringInsertDOp spec ω gns m n hrm hoff (π_rev Y f.1) -
      π_rev Y (ringInsertDOp spec ω gns m n hrm hoff f.1) =
      π_fwd (D * (S * Y * S) - (S * Y * S) * D) f.1 := by
    have h1 : ringInsertDOp spec ω gns m n hrm hoff (π_rev Y f.1) =
        π_fwd (D * (S * Y * S)) f.1 := (ringInsertFwdRep_mul spec ω gns m n hoff D (S * Y * S) f.1).symm
    have h2 : π_rev Y (ringInsertDOp spec ω gns m n hrm hoff f.1) =
        π_fwd ((S * Y * S) * D) f.1 := (ringInsertFwdRep_mul spec ω gns m n hoff (S * Y * S) D f.1).symm
    rw [h1, h2, ← LinearMap.sub_apply, ← map_sub]
  have hsum : B_op ⟨π_rev Y f.1, ringInsertRevRep_mem_dom spec ω gns m n hoff Y f.1 f.2⟩ -
      π_rev Y (B_op f) =
      (A_op ⟨π_rev Y f.1, ringInsertRevRep_mem_dom spec ω gns m n hoff Y f.1 f.2⟩ - π_rev Y (A_op f)) +
      (ringInsertDOp spec ω gns m n hrm hoff (π_rev Y f.1) -
        π_rev Y (ringInsertDOp spec ω gns m n hrm hoff f.1)) := by
    dsimp only [B_op, ringInsertBOp]
    rw [LinearMap.add_apply, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply,
      map_add]
    change (A_op _ + ringInsertDOp spec ω gns m n hrm hoff (π_rev Y f.1)) -
      (π_rev Y (A_op f) + π_rev Y (ringInsertDOp spec ω gns m n hrm hoff f.1)) = _
    abel
  rw [hsum, hcommA, hcommD, ← LinearMap.add_apply, ← map_add]
  change π_fwd _ f.1 = π_fwd (S * (H12 * Y - Y * H12) * S) f.1
  congr 2
  have hSH : S * (H12 + D) * S = H12 := swapRightHalf_conj_sumHam_add_crossDiff spec.hr (le_of_lt hrm) spec.p
  have hHD : H12 + D = S * H12 * S := by
    conv_rhs => rw [← hSH]
    exact (mat_conj_invol_sec7 S (H12 + D) hS2).symm
  have hmul1 : (S * H12 * S) * (S * Y * S) = S * (H12 * Y) * S := mat_conj_mul_sec7 S H12 Y hS2
  have hmul2 : (S * Y * S) * (S * H12 * S) = S * (Y * H12) * S := mat_conj_mul_sec7 S Y H12 hS2
  calc (H12 * (S * Y * S) - (S * Y * S) * H12) + (D * (S * Y * S) - (S * Y * S) * D)
      = (H12 + D) * (S * Y * S) - (S * Y * S) * (H12 + D) := by
        rw [Matrix.add_mul, Matrix.mul_add]; abel
    _ = (S * H12 * S) * (S * Y * S) - (S * Y * S) * (S * H12 * S) := by rw [hHD]
    _ = S * (H12 * Y - Y * H12) * S := by
        rw [hmul1, hmul2, Matrix.mul_sub, Matrix.sub_mul]

/-- **Derived Forward Equations on `Dom_AB →ₗ[ℂ] H_AB` (zero assumptions!):** -/
theorem ringInsertBOp_forward_eqs (spec : SpinChainSpec) (ω : InfiniteLineState spec.d)
    (gns : SingleLineGNSDomain spec ω)
    (m k n : ℕ) (hrm : spec.r < m) (hkm : k ≤ m) (hn1 : 1 ≤ n) (hn : 16 * (m + 1) ^ 2 ≤ n)
    (g : OnSiteSymmetry spec) (X : TwoCopyObs spec.d (2 * k + 1))
    (ψ : Fin 2 → (Fin n → Fin spec.d) → ℂ)
    (hψ0 : ringHamiltonian spec n (Nat.lt_of_lt_of_le Nat.zero_lt_one hn1) g *ᵥ ψ 0 =
      (ringGroundEnergy spec n hn1 g : ℂ) • ψ 0)
    (hψ1 : ringHamiltonian spec n (Nat.lt_of_lt_of_le Nat.zero_lt_one hn1) g *ᵥ ψ 1 =
      (ringSecondEnergy spec n hn1 g : ℂ) • ψ 1) :
    let len := m + (2 * m + 1) + m
    let hoff : 0 + len ≤ n := by dsimp only [len]; nlinarith
    let Xe := embedTwoWindow hkm X
    let Z := twoWindowZ spec.d spec.r k m spec.hr (le_of_lt hrm) hkm spec.p X
    let π_fwd := ringInsertFwdRep spec ω gns m n hoff
    let J₀ := ringInsertJ0 spec ω gns n ψ
    let B_op := ringInsertBOp spec ω gns m n hrm hn1 hoff g
    let hdom0 := ringInsertFwdRep_mem_dom spec ω gns m n hoff Xe (J₀ 0) (ringInsertJ0_mem_dom spec ω gns n ψ 0)
    let hdom1 := ringInsertFwdRep_mem_dom spec ω gns m n hoff Xe (J₀ 1) (ringInsertJ0_mem_dom spec ω gns n ψ 1)
    B_op ⟨π_fwd Xe (J₀ 0), hdom0⟩ = π_fwd Z (J₀ 0) ∧
    B_op ⟨π_fwd Xe (J₀ 1), hdom1⟩ = (ringGap spec n hn1 g : ℂ) • π_fwd Xe (J₀ 1) + π_fwd Z (J₀ 1) := by
  intro len hoff Xe Z π_fwd J₀ B_op hdom0 hdom1
  obtain ⟨X', hX'⟩ := embedTwoWindow_eq_inner hkm X
  obtain ⟨hA0, hA1⟩ := ringInsertAOp_J0 spec ω gns n hn1 g ψ hψ0 hψ1
  have hgen : ∀ u : ringInsertDomSubmodule spec ω gns n,
      B_op ⟨π_fwd Xe u.1, ringInsertFwdRep_mem_dom spec ω gns m n hoff Xe u.1 u.2⟩ =
        π_fwd Xe (ringInsertAOp spec ω gns n hn1 g u) + π_fwd Z u.1 := by
    intro u
    have hcomm := ringInsertAOp_comm_fwdRep spec ω gns m n hrm hn1 hn g X' u
    have hsub_eq :
        (⟨π_fwd Xe u.1, ringInsertFwdRep_mem_dom spec ω gns m n hoff Xe u.1 u.2⟩ :
          ringInsertDomSubmodule spec ω gns n) =
        ⟨ringInsertFwdRep spec ω gns m n hoff (embedTwoWindow (le_refl m) X') u.1,
          ringInsertFwdRep_mem_dom spec ω gns m n hoff _ u.1 u.2⟩ := by
      apply Subtype.ext; rw [← hX']
    have hD : ringInsertDOp spec ω gns m n hrm hoff (π_fwd Xe u.1) =
        π_fwd (twoWindowCrossDiff spec.d spec.r m spec.hr (le_of_lt hrm) spec.p * Xe) u.1 := by
      unfold ringInsertDOp
      exact (ringInsertFwdRep_mul spec ω gns m n hoff _ Xe u.1).symm
    have hZ : π_fwd Z u.1 =
        π_fwd (twoWindowSumHam spec.d spec.r m spec.hr (le_of_lt hrm) spec.p * Xe -
               Xe * twoWindowSumHam spec.d spec.r m spec.hr (le_of_lt hrm) spec.p) u.1 +
        π_fwd (twoWindowCrossDiff spec.d spec.r m spec.hr (le_of_lt hrm) spec.p * Xe) u.1 := by
      unfold Z twoWindowZ
      rw [map_add, LinearMap.add_apply]
    dsimp only [B_op, ringInsertBOp]
    rw [LinearMap.add_apply, LinearMap.comp_apply, Submodule.coe_subtype, hsub_eq, hZ, ← hD]
    rw [← hX'] at hcomm
    have hcomm' : ringInsertAOp spec ω gns n hn1 g
        ⟨ringInsertFwdRep spec ω gns m n hoff (embedTwoWindow (le_refl m) X') u.1,
          ringInsertFwdRep_mem_dom spec ω gns m n hoff _ u.1 u.2⟩ =
        π_fwd Xe (ringInsertAOp spec ω gns n hn1 g u) +
        π_fwd (twoWindowSumHam spec.d spec.r m spec.hr (le_of_lt hrm) spec.p * Xe -
               Xe * twoWindowSumHam spec.d spec.r m spec.hr (le_of_lt hrm) spec.p) u.1 := by
      have hcomm2 : ringInsertAOp spec ω gns n hn1 g
          ⟨ringInsertFwdRep spec ω gns m n hoff (embedTwoWindow (le_refl m) X') u.1,
            ringInsertFwdRep_mem_dom spec ω gns m n hoff _ u.1 u.2⟩ -
          π_fwd Xe (ringInsertAOp spec ω gns n hn1 g u) =
          π_fwd (twoWindowSumHam spec.d spec.r m spec.hr (le_of_lt hrm) spec.p * Xe -
                 Xe * twoWindowSumHam spec.d spec.r m spec.hr (le_of_lt hrm) spec.p) u.1 := by
        simpa only [← hX'] using hcomm
      exact eq_add_of_sub_eq' hcomm2
    rw [hcomm']
    have hD2 : ringInsertDOp spec ω gns m n hrm hoff
        (ringInsertFwdRep spec ω gns m n hoff (embedTwoWindow (le_refl m) X') u.1) =
        ringInsertDOp spec ω gns m n hrm hoff (π_fwd Xe u.1) := by rw [← hX']
    rw [hD2]
    abel
  constructor
  · have h0 := hgen ⟨J₀ 0, ringInsertJ0_mem_dom spec ω gns n ψ 0⟩
    rw [hA0, map_zero, zero_add] at h0
    exact h0
  · have h1 := hgen ⟨J₀ 1, ringInsertJ0_mem_dom spec ω gns n ψ 1⟩
    rw [hA1, map_smul] at h1
    exact h1

/-- **Derived Reverse Operator Identity on `Dom_AB →ₗ[ℂ] H_AB` (zero assumptions!):** -/
theorem ringInsertAOp_reverse_eq (spec : SpinChainSpec) (ω : InfiniteLineState spec.d)
    (gns : SingleLineGNSDomain spec ω)
    (m k n : ℕ) (hrm : spec.r < m) (hkm : k ≤ m) (hn1 : 1 ≤ n) (hn : 16 * (m + 1) ^ 2 ≤ n)
    (g : OnSiteSymmetry spec) (X : TwoCopyObs spec.d (2 * k + 1))
    (b : ℝ) (Φ_B : ringInsertDomSubmodule spec ω gns n)
    (hB_eig : ringInsertBOp spec ω gns m n hrm hn1 (by nlinarith) g Φ_B = (b : ℂ) • Φ_B.1) :
    let len := m + (2 * m + 1) + m
    let hoff : 0 + len ≤ n := by dsimp only [len]; nlinarith
    let Xe := embedTwoWindow hkm X
    let Z := twoWindowZ spec.d spec.r k m spec.hr (le_of_lt hrm) hkm spec.p X
    let π_rev := ringInsertRevRep spec ω gns m n hoff
    let hdom := ringInsertRevRep_mem_dom spec ω gns m n hoff Xe Φ_B.1 Φ_B.2
    ringInsertAOp spec ω gns n hn1 g ⟨π_rev Xe Φ_B.1, hdom⟩ - (b : ℂ) • π_rev Xe Φ_B.1 =
      π_rev Z Φ_B.1 := by
  intro len hoff Xe Z π_rev hdom
  let S := swapRightHalf spec.d m
  let H12 := twoWindowSumHam spec.d spec.r m spec.hr (le_of_lt hrm) spec.p
  let D := twoWindowCrossDiff spec.d spec.r m spec.hr (le_of_lt hrm) spec.p
  let π_fwd := ringInsertFwdRep spec ω gns m n hoff
  let A_op := ringInsertAOp spec ω gns n hn1 g
  let B_op := ringInsertBOp spec ω gns m n hrm hn1 hoff g
  obtain ⟨X', hX'⟩ := embedTwoWindow_eq_inner hkm X
  obtain ⟨Y₀', hY₀'⟩ := swapRightHalf_conj_embedTwoWindow X'
  have hSXe : S * Xe * S = embedTwoWindow (le_refl m) Y₀' := by
    change S * embedTwoWindow hkm X * S = embedTwoWindow (le_refl m) Y₀'
    rw [hX']
    exact hY₀'
  have hS2 : S * S = 1 := swapRightHalf_mul_self spec.d m
  have hcommA : A_op ⟨π_rev Xe Φ_B.1, hdom⟩ - π_rev Xe (A_op Φ_B) =
      π_fwd (H12 * (S * Xe * S) - (S * Xe * S) * H12) Φ_B.1 := by
    have h := ringInsertAOp_comm_fwdRep spec ω gns m n hrm hn1 hn g Y₀' Φ_B
    have hsub_eq :
        (⟨π_rev Xe Φ_B.1, hdom⟩ : ringInsertDomSubmodule spec ω gns n) =
        ⟨ringInsertFwdRep spec ω gns m n hoff (embedTwoWindow (le_refl m) Y₀') Φ_B.1,
          ringInsertFwdRep_mem_dom spec ω gns m n hoff _ Φ_B.1 Φ_B.2⟩ := by
      apply Subtype.ext; change π_fwd (S * Xe * S) Φ_B.1 = _; rw [hSXe]
    rw [hsub_eq]
    have h1 : π_rev Xe (A_op Φ_B) =
        ringInsertFwdRep spec ω gns m n hoff (embedTwoWindow (le_refl m) Y₀') (A_op Φ_B) := by
      change π_fwd (S * Xe * S) (A_op Φ_B) = _; rw [hSXe]
    rw [h1, hSXe]
    exact h
  have hcommD : ringInsertDOp spec ω gns m n hrm hoff (π_rev Xe Φ_B.1) -
      π_rev Xe (ringInsertDOp spec ω gns m n hrm hoff Φ_B.1) =
      π_fwd (D * (S * Xe * S) - (S * Xe * S) * D) Φ_B.1 := by
    have h1 : ringInsertDOp spec ω gns m n hrm hoff (π_rev Xe Φ_B.1) =
        π_fwd (D * (S * Xe * S)) Φ_B.1 := (ringInsertFwdRep_mul spec ω gns m n hoff D (S * Xe * S) Φ_B.1).symm
    have h2 : π_rev Xe (ringInsertDOp spec ω gns m n hrm hoff Φ_B.1) =
        π_fwd ((S * Xe * S) * D) Φ_B.1 := (ringInsertFwdRep_mul spec ω gns m n hoff (S * Xe * S) D Φ_B.1).symm
    rw [h1, h2, ← LinearMap.sub_apply, ← map_sub]
  have hcommB : B_op ⟨π_rev Xe Φ_B.1, hdom⟩ - π_rev Xe (B_op Φ_B) =
      π_rev (H12 * Xe - Xe * H12) Φ_B.1 := by
    have hsum : B_op ⟨π_rev Xe Φ_B.1, hdom⟩ - π_rev Xe (B_op Φ_B) =
        (A_op ⟨π_rev Xe Φ_B.1, hdom⟩ - π_rev Xe (A_op Φ_B)) +
        (ringInsertDOp spec ω gns m n hrm hoff (π_rev Xe Φ_B.1) -
          π_rev Xe (ringInsertDOp spec ω gns m n hrm hoff Φ_B.1)) := by
      dsimp only [B_op, ringInsertBOp]
      rw [LinearMap.add_apply, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply,
        map_add]
      change (A_op ⟨π_rev Xe Φ_B.1, hdom⟩ + ringInsertDOp spec ω gns m n hrm hoff (π_rev Xe Φ_B.1)) -
        (π_rev Xe (A_op Φ_B) + π_rev Xe (ringInsertDOp spec ω gns m n hrm hoff Φ_B.1)) = _
      abel
    rw [hsum, hcommA, hcommD, ← LinearMap.add_apply, ← map_add]
    change π_fwd _ Φ_B.1 = π_fwd (S * (H12 * Xe - Xe * H12) * S) Φ_B.1
    congr 2
    have hSH : S * (H12 + D) * S = H12 := swapRightHalf_conj_sumHam_add_crossDiff spec.hr (le_of_lt hrm) spec.p
    have hHD : H12 + D = S * H12 * S := by
      conv_rhs => rw [← hSH]
      exact (mat_conj_invol_sec7 S (H12 + D) hS2).symm
    have hmul1 : (S * H12 * S) * (S * Xe * S) = S * (H12 * Xe) * S :=
      mat_conj_mul_sec7 S H12 Xe hS2
    have hmul2 : (S * Xe * S) * (S * H12 * S) = S * (Xe * H12) * S :=
      mat_conj_mul_sec7 S Xe H12 hS2
    calc (H12 * (S * Xe * S) - (S * Xe * S) * H12) + (D * (S * Xe * S) - (S * Xe * S) * D)
        = (H12 + D) * (S * Xe * S) - (S * Xe * S) * (H12 + D) := by
          rw [Matrix.add_mul, Matrix.mul_add]; abel
      _ = (S * H12 * S) * (S * Xe * S) - (S * Xe * S) * (S * H12 * S) := by rw [hHD]
      _ = S * (H12 * Xe - Xe * H12) * S := by
          rw [hmul1, hmul2, Matrix.mul_sub, Matrix.sub_mul]
  have hnegD : -(ringInsertDOp spec ω gns m n hrm hoff (π_rev Xe Φ_B.1)) = π_rev (D * Xe) Φ_B.1 := by
    have hSDS : S * D * S = -D := swapRightHalf_conj_crossDiff spec.hr (le_of_lt hrm) spec.p
    have hD_eq : -D = S * D * S := hSDS.symm
    have h1 : ringInsertDOp spec ω gns m n hrm hoff (π_rev Xe Φ_B.1) =
        π_fwd (D * (S * Xe * S)) Φ_B.1 := (ringInsertFwdRep_mul spec ω gns m n hoff D (S * Xe * S) Φ_B.1).symm
    change -(ringInsertDOp spec ω gns m n hrm hoff (π_rev Xe Φ_B.1)) = π_fwd (S * (D * Xe) * S) Φ_B.1
    rw [h1, ← LinearMap.neg_apply, ← map_neg, ← Matrix.neg_mul, hD_eq]
    congr 2
    exact mat_conj_mul_sec7 S D Xe hS2
  have hAB : A_op ⟨π_rev Xe Φ_B.1, hdom⟩ =
      B_op ⟨π_rev Xe Φ_B.1, hdom⟩ + -(ringInsertDOp spec ω gns m n hrm hoff (π_rev Xe Φ_B.1)) := by
    dsimp only [B_op, ringInsertBOp]
    rw [LinearMap.add_apply, LinearMap.comp_apply, Submodule.coe_subtype]
    abel
  have hBeig_app : π_rev Xe (B_op Φ_B) = (b : ℂ) • π_rev Xe Φ_B.1 := by
    rw [hB_eig, map_smul]
  calc A_op ⟨π_rev Xe Φ_B.1, hdom⟩ - (b : ℂ) • π_rev Xe Φ_B.1
      = (B_op ⟨π_rev Xe Φ_B.1, hdom⟩ - π_rev Xe (B_op Φ_B)) +
        -(ringInsertDOp spec ω gns m n hrm hoff (π_rev Xe Φ_B.1)) := by
          rw [hAB, hBeig_app]; abel
    _ = π_rev (H12 * Xe - Xe * H12) Φ_B.1 + π_rev (D * Xe) Φ_B.1 := by rw [hcommB, hnegD]
    _ = π_rev Z Φ_B.1 := by
          unfold Z twoWindowZ
          rw [map_add, LinearMap.add_apply]

/-- Finite-dimensional density matrix representing `Y ↦ ⟪Φ, π Y Φ⟫` for a unit vector `Φ`
under a unital `*-representation` `π` of `TwoCopyObs d len`. -/
def repTwoCopyDensityMatrix {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {d len : ℕ} (Φ : H) (π : TwoCopyObs d len →ₗ[ℂ] (H →ₗ[ℂ] H)) : TwoCopyObs d len :=
  fun σ τ => inner ℂ Φ (π (Matrix.single τ σ 1) Φ)

theorem twoCopyEval_repTwoCopyDensityMatrix {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {d len : ℕ} (Φ : H) (π : TwoCopyObs d len →ₗ[ℂ] (H →ₗ[ℂ] H)) (Y : TwoCopyObs d len) :
    twoCopyEval (repTwoCopyDensityMatrix Φ π) Y = inner ℂ Φ (π Y Φ) := by
  have hdecomp : Y = ∑ σ, ∑ τ, Y τ σ • Matrix.single τ σ (1 : ℂ) := by
    ext a b
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.single_apply]
    rw [Finset.sum_eq_single b]
    · rw [Finset.sum_eq_single a]
      · simp
      · intro τ _ h; simp [h]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro σ _ h; exact Finset.sum_eq_zero (fun _ _ => by simp [h])
    · intro h; exact absurd (Finset.mem_univ _) h
  conv_rhs => rw [hdecomp]
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply,
    inner_sum, inner_smul_right]
  unfold twoCopyEval Matrix.trace
  simp only [Matrix.diag_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl (fun σ _ => Finset.sum_congr rfl (fun τ _ => mul_comm _ _))

theorem isTwoCopyDensityMatrix_repTwoCopyDensityMatrix {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {d len : ℕ} (hd : 0 < d) (Φ : H) (hΦ : ‖Φ‖ = 1)
    (π : TwoCopyObs d len →ₗ[ℂ] (H →ₗ[ℂ] H))
    (hπ_mul : ∀ A B x, π (A * B) x = π A (π B x))
    (hπ_one : ∀ x, π 1 x = x)
    (hπ_adj : ∀ A x y, inner ℂ x (π Aᴴ y) = inner ℂ (π A x) y) :
    IsTwoCopyDensityMatrix (repTwoCopyDensityMatrix Φ π) := by
  let η := repTwoCopyDensityMatrix Φ π
  have hHerm : η.IsHermitian := by
    ext σ τ
    change (starRingEnd ℂ) (inner ℂ Φ (π (Matrix.single σ τ 1) Φ)) =
      inner ℂ Φ (π (Matrix.single τ σ 1) Φ)
    rw [inner_conj_symm, ← hπ_adj]
    have hsing : (Matrix.single σ τ (1 : ℂ))ᴴ = Matrix.single τ σ (1 : ℂ) := by
      ext a b
      simp [Matrix.conjTranspose_apply, Matrix.single_apply, and_comm]
    rw [hsing]
  refine ⟨?_, ?_⟩
  · rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨hHerm, fun x => ?_⟩
    let e₀ : (Fin len → Fin d) × (Fin len → Fin d) := (fun _ => ⟨0, hd⟩, fun _ => ⟨0, hd⟩)
    let B : TwoCopyObs d len := fun ρ σ => if ρ = e₀ then star (x σ) else 0
    have hBB : ∀ τ σ, (Bᴴ * B) τ σ = x τ * star (x σ) := by
      intro τ σ
      rw [Matrix.mul_apply]
      rw [Finset.sum_eq_single e₀]
      · change star (if e₀ = e₀ then star (x τ) else 0) * (if e₀ = e₀ then star (x σ) else 0) = _
        simp
      · intro ρ _ hρ
        change star (if ρ = e₀ then star (x τ) else 0) * (if ρ = e₀ then star (x σ) else 0) = 0
        simp [hρ]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hquad : star x ⬝ᵥ (η *ᵥ x) = inner ℂ (π B Φ) (π B Φ) := by
      rw [← hπ_adj B Φ (π B Φ), ← hπ_mul Bᴴ B Φ, ← twoCopyEval_repTwoCopyDensityMatrix]
      unfold twoCopyEval Matrix.trace
      simp only [Matrix.diag_apply, Matrix.mul_apply, hBB, dotProduct, Matrix.mulVec,
        Pi.star_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun σ _ => Finset.sum_congr rfl (fun τ _ => by ring))
    have hnormC : inner ℂ (π B Φ) (π B Φ) = ((‖π B Φ‖ ^ 2 : ℝ) : ℂ) := by
      rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
    rw [hquad, hnormC]
    exact Complex.zero_le_real.mpr (sq_nonneg _)
  · have h1 : (1 : TwoCopyObs d len) = ∑ σ, Matrix.single σ σ (1 : ℂ) := by
      ext a b
      simp only [Matrix.sum_apply, Matrix.single_apply, Matrix.one_apply]
      rw [Finset.sum_eq_single a]
      · simp
      · intro σ _ h
        simp [h]
      · intro h; exact absurd (Finset.mem_univ _) h
    have htr : Matrix.trace η = inner ℂ Φ (π 1 Φ) := by
      conv_rhs => rw [h1]
      simp only [map_sum, LinearMap.sum_apply, inner_sum]
      rfl
    rw [htr, hπ_one, inner_self_eq_norm_sq_to_K, hΦ]
    simp

/-- **Inserted-Ring Unitary Identification (`U B U⁻¹ = K + b`, Section 3):**
Quantified BEFORE `X` and `ψ` (ONE single insertion operator `(b, U)` per `(m, n, g)`, with
**ZERO marginal assumptions `hU_left`/`hU_right`**!), acting between the ambient spaces
`RingInsertAmbient gns.H_line spec.d n ≃ₗᵢ[ℂ] gns.H_line` and mapping `Dom_AB` onto `Dom_line`
(`hU_dom`) with `U (B_op u) = K_line ⟨U u, _⟩ + b • U u`.
Both Eq. (14) marginals (`AdmissibleEta η_rev`) are **DERIVED** directly from `hU_gen` +
`ringInsertBOp_comm_revRep` + `gns.hK_nonneg` + `gns.hK_im`! -/
structure RingInsertionEquiv (spec : SpinChainSpec) (ω : InfiniteLineState spec.d)
    (gns : SingleLineGNSDomain spec ω)
    (m n : ℕ) (hrm : spec.r < m) (hn1 : 1 ≤ n) (hn : 16 * (m + 1) ^ 2 ≤ n)
    (g : OnSiteSymmetry spec) where
  b : ℝ
  U : RingInsertAmbient gns.H_line spec.d n ≃ₗᵢ[ℂ] gns.H_line
  hU_dom : ∀ f : RingInsertAmbient gns.H_line spec.d n,
    f ∈ ringInsertDomSubmodule spec ω gns n ↔ U f ∈ gns.Dom_line
  hU_gen : ∀ u : ringInsertDomSubmodule spec ω gns n,
    U (ringInsertBOp spec ω gns m n hrm hn1 (by nlinarith) g u) =
      gns.K_line ⟨U u.1, (hU_dom u.1).mp u.2⟩ + (b : ℂ) • U u.1

/-- **Derived Ground Vector, Reverse `AdmissibleEta` (with ZERO `hU_left`/`hU_right`!),
Reverse Equation, and Orthogonal Gap Bound from `RingInsertionEquiv`:** -/
theorem ringInsertion_derived_properties (spec : SpinChainSpec)
    (ω : InfiniteLineState spec.d) (_hω : IsGroundState spec ω)
    (gns : SingleLineGNSDomain spec ω)
    (m k n : ℕ) (hrm : spec.r < m) (hkm : k ≤ m) (hn1 : 1 ≤ n) (hn : 16 * (m + 1) ^ 2 ≤ n)
    (g : OnSiteSymmetry spec) (X : TwoCopyObs spec.d (2 * k + 1))
    (eqv : RingInsertionEquiv spec ω gns m n hrm hn1 hn g) :
    let len := m + (2 * m + 1) + m
    let hoff : 0 + len ≤ n := by dsimp only [len]; nlinarith
    let Φ_B : RingInsertAmbient gns.H_line spec.d n := eqv.U.symm gns.Ω_line
    let π_rev := ringInsertRevRep spec ω gns m n hoff
    let η_rev := repTwoCopyDensityMatrix Φ_B π_rev
    let Xe := embedTwoWindow hkm X
    let Z := twoWindowZ spec.d spec.r k m spec.hr (le_of_lt hrm) hkm spec.p X
    ∃ (hΦ_dom : Φ_B ∈ ringInsertDomSubmodule spec ω gns n),
      let hrev_dom := ringInsertRevRep_mem_dom spec ω gns m n hoff Xe Φ_B hΦ_dom
      AdmissibleEta spec.d spec.r m spec.hr (le_of_lt hrm) spec.p η_rev ∧
      (∀ Y, inner ℂ Φ_B (π_rev Y Φ_B) = twoCopyEval η_rev Y) ∧
      (ringInsertAOp spec ω gns n hn1 g ⟨π_rev Xe Φ_B, hrev_dom⟩ - (eqv.b : ℂ) • π_rev Xe Φ_B =
        π_rev Z Φ_B) ∧
      (∀ u : ringInsertDomSubmodule spec ω gns n,
        inner ℂ Φ_B u.1 = 0 → 0 ≤ eqv.b + bulkGap spec ω →
        (eqv.b + bulkGap spec ω) * ‖u.1‖ ≤
          ‖ringInsertBOp spec ω gns m n hrm hn1 hoff g u‖) := by
  intro len hoff Φ_B π_rev η_rev Xe Z
  have hΦ_dom : Φ_B ∈ ringInsertDomSubmodule spec ω gns n := by
    rw [eqv.hU_dom]
    dsimp only [Φ_B]
    rw [LinearIsometryEquiv.apply_symm_apply]
    exact gns.hΩ_dom
  refine ⟨hΦ_dom, ?_⟩
  have hΦ_norm : ‖Φ_B‖ = 1 := by
    dsimp only [Φ_B]
    rw [eqv.U.symm.norm_map, gns.hΩ_norm]
  have hB_eig : ringInsertBOp spec ω gns m n hrm hn1 hoff g ⟨Φ_B, hΦ_dom⟩ = (eqv.b : ℂ) • Φ_B := by
    apply eqv.U.injective
    rw [eqv.hU_gen ⟨Φ_B, hΦ_dom⟩, LinearIsometryEquiv.map_smul]
    have hUΦ : (⟨eqv.U Φ_B, (eqv.hU_dom Φ_B).mp hΦ_dom⟩ : gns.Dom_line) =
        ⟨gns.Ω_line, gns.hΩ_dom⟩ := Subtype.ext (LinearIsometryEquiv.apply_symm_apply eqv.U gns.Ω_line)
    rw [hUΦ, gns.hK_vac, zero_add]
  have hη_dm : IsTwoCopyDensityMatrix η_rev :=
    isTwoCopyDensityMatrix_repTwoCopyDensityMatrix (by have := spec.hd; omega) Φ_B hΦ_norm π_rev
      (ringInsertRevRep_mul spec ω gns m n hoff)
      (ringInsertRevRep_one spec ω gns m n hoff)
      (ringInsertRevRep_adj spec ω gns m n hoff)
  have hη_eval : ∀ Y, inner ℂ Φ_B (π_rev Y Φ_B) = twoCopyEval η_rev Y :=
    fun Y => (twoCopyEval_repTwoCopyDensityMatrix Φ_B π_rev Y).symm
  -- **Direct derivation of `AdmissibleEta η_rev` WITHOUT `hU_left`/`hU_right`:**
  -- For any inner `Y₀ : TwoCopyObs d (2*m + 1)`, `(B - b)(π_rev Y Φ_B) = π_rev([H12, Y]) Φ_B`,
  -- so `twoCopyEval η_rev (Yᴴ * [H12, Y]) = ⟨U(π_rev Y Φ_B), K_line(U(π_rev Y Φ_B))⟩`,
  -- which is real (`gns.hK_im`) and nonnegative (`gns.hK_nonneg`)!
  have hquad_inner : ∀ Y₀ : TwoCopyObs spec.d (2 * m + 1),
      let Y := embedTwoWindow (le_refl m) Y₀
      let H12 := twoWindowSumHam spec.d spec.r m spec.hr (le_of_lt hrm) spec.p
      let E := twoCopyEval η_rev (Yᴴ * (H12 * Y - Y * H12))
      E.im = 0 ∧ 0 ≤ E.re := by
    intro Y₀ Y H12 E
    have hcomm := ringInsertBOp_comm_revRep spec ω gns m n hrm hn1 hn g Y₀ ⟨Φ_B, hΦ_dom⟩
    dsimp only at hcomm
    rw [hB_eig, map_smul] at hcomm
    let u : ringInsertDomSubmodule spec ω gns n :=
      ⟨π_rev Y Φ_B, ringInsertRevRep_mem_dom spec ω gns m n hoff Y Φ_B hΦ_dom⟩
    let v : gns.Dom_line := ⟨eqv.U u.1, (eqv.hU_dom u.1).mp u.2⟩
    have hE_eq : E = inner ℂ (v : gns.H_line) (gns.K_line v) := by
      dsimp only [E]
      rw [← hη_eval, ringInsertRevRep_mul spec ω gns m n hoff,
        ringInsertRevRep_adj spec ω gns m n hoff, ← hcomm]
      have hiso := (eqv.U.inner_map_map u.1
        (ringInsertBOp spec ω gns m n hrm hn1 hoff g u - (eqv.b : ℂ) • u.1)).symm
      rw [hiso, map_sub, eqv.hU_gen u, eqv.U.map_smul, add_sub_cancel_right]
    rw [hE_eq]
    exact ⟨gns.hK_im v, gns.hK_nonneg v⟩
  have hleft_eval : ∀ M : LocalObs spec.d len,
      densityEval (twoCopyLeftMarginal η_rev) M = twoCopyEval η_rev (tensorTwoCopy M 1) := by
    intro M
    change ∑ σ₁, ∑ τ₁, (∑ σ₂, η_rev (σ₁, σ₂) (τ₁, σ₂)) * M τ₁ σ₁ =
      ∑ p : (Fin len → Fin spec.d) × (Fin len → Fin spec.d),
        ∑ q : (Fin len → Fin spec.d) × (Fin len → Fin spec.d),
          η_rev p q * (M q.1 p.1 * (1 : LocalObs spec.d len) q.2 p.2)
    simp_rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun σ₁ _ => ?_)
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun σ₂ _ => Finset.sum_congr rfl (fun τ₁ _ => ?_))
    rw [Finset.sum_eq_single σ₂]
    · simp
    · intro τ₂ _ h; simp [h]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hright_eval : ∀ M : LocalObs spec.d len,
      densityEval (twoCopyRightMarginal η_rev) M = twoCopyEval η_rev (tensorTwoCopy 1 M) := by
    intro M
    change ∑ σ₂, ∑ τ₂, (∑ σ₁, η_rev (σ₁, σ₂) (σ₁, τ₂)) * M τ₂ σ₂ =
      ∑ p : (Fin len → Fin spec.d) × (Fin len → Fin spec.d),
        ∑ q : (Fin len → Fin spec.d) × (Fin len → Fin spec.d),
          η_rev p q * ((1 : LocalObs spec.d len) q.1 p.1 * M q.2 p.2)
    simp_rw [Fintype.sum_prod_type]
    simp_rw [Finset.sum_mul]
    conv_lhs =>
      arg 2; ext σ₂
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun σ₁ _ => Finset.sum_congr rfl (fun σ₂ _ => ?_))
    symm
    rw [Finset.sum_eq_single σ₁]
    · refine Finset.sum_congr rfl (fun τ₂ _ => by simp)
    · intro τ₁ _ h; exact Finset.sum_eq_zero (fun _ _ => by simp [h])
    · intro h; exact absurd (Finset.mem_univ _) h
  have hη_adm : AdmissibleEta spec.d spec.r m spec.hr (le_of_lt hrm) spec.p η_rev := by
    let HI := meetingHamOnI spec.d spec.r m spec.hr (le_of_lt hrm) spec.p
    let H12 := twoWindowSumHam spec.d spec.r m spec.hr (le_of_lt hrm) spec.p
    refine ⟨hη_dm, ?_, ?_⟩
    · intro X₀
      let X' := shiftEmbed m (2 * m + 1) m X₀
      let Y₀ : TwoCopyObs spec.d (2 * m + 1) := tensorTwoCopy X₀ 1
      have hY_eq : embedTwoWindow (le_refl m) Y₀ = tensorTwoCopy X' 1 := by
        ext ⟨σ₁, σ₂⟩ ⟨τ₁, τ₂⟩
        unfold embedTwoWindow Y₀ X' shiftEmbed tensorTwoCopy
        dsimp only
        have hpad : 2 * m - m = m := by omega
        simp only [hpad, Matrix.one_apply]
        by_cases h2 : σ₂ = τ₂
        · subst h2
          simp only [↓reduceIte, mul_one]
          by_cases h1 : ∀ s : Fin len, (s.val < m ∨ m + (2 * m + 1) ≤ s.val) → σ₁ s = τ₁ s
          · rw [ite_true_eq (fun s hs => ⟨h1 s hs, trivial⟩), ite_true_eq h1]
          · rw [ite_false_eq (fun h => h1 (fun s hs => (h s hs).1)), ite_false_eq h1]
        · rw [ite_false_eq h2, mul_zero]
          by_cases h1 : ∀ s : Fin len, (s.val < m ∨ m + (2 * m + 1) ≤ s.val) → σ₁ s = τ₁ s ∧ σ₂ s = τ₂ s
          · rw [ite_true_eq h1]
            have hne_in : (fun j : Fin (2 * m + 1) => σ₂ ⟨m + j.val, by have := j.isLt; omega⟩) ≠
                (fun j : Fin (2 * m + 1) => τ₂ ⟨m + j.val, by have := j.isLt; omega⟩) := by
              intro heq; apply h2; funext s
              by_cases hs : s.val < m ∨ m + (2 * m + 1) ≤ s.val
              · exact (h1 s hs).2
              · have := congrFun heq ⟨s.val - m, by omega⟩
                have hidx : (⟨m + (s.val - m), by omega⟩ : Fin len) = s := Fin.ext (by dsimp; omega)
                simpa only [hidx] using this
            rw [ite_false_eq hne_in, mul_zero]
          · rw [ite_false_eq h1]
      have hcomm_L :
          (tensorTwoCopy X' 1)ᴴ * (H12 * tensorTwoCopy X' 1 - tensorTwoCopy X' 1 * H12) =
            tensorTwoCopy (X'ᴴ * commOnI spec.d spec.r m spec.hr (le_of_lt hrm) spec.p X₀) 1 := by
        have htmul : ∀ (A B C D : LocalObs spec.d len),
            tensorTwoCopy A B * tensorTwoCopy C D = tensorTwoCopy (A * C) (B * D) := by
          intro A B C D; ext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩
          simp only [Matrix.mul_apply, tensorTwoCopy, Fintype.sum_prod_type, Finset.sum_mul,
            Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => by ring))
        have hH12_eq : H12 = tensorTwoCopy HI 1 + tensorTwoCopy 1 HI := by
          ext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩
          simp only [H12, HI, twoWindowSumHam, Matrix.add_apply, tensorTwoCopy, Matrix.one_apply,
            mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul]
        have h1 : H12 * tensorTwoCopy X' 1 - tensorTwoCopy X' 1 * H12 =
            tensorTwoCopy (HI * X' - X' * HI) 1 := by
          rw [hH12_eq, Matrix.add_mul, Matrix.mul_add, htmul, htmul, htmul, htmul]
          simp only [Matrix.one_mul, Matrix.mul_one]
          ext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩
          simp only [Matrix.sub_apply, Matrix.add_apply, tensorTwoCopy]; ring
        have hXadj : (tensorTwoCopy X' (1 : LocalObs spec.d len))ᴴ = tensorTwoCopy X'ᴴ 1 := by
          ext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩
          simp only [Matrix.conjTranspose_apply, tensorTwoCopy, Matrix.one_apply, star_mul']
          by_cases h : b₂ = a₂
          · subst h; simp
          · simp [h, Ne.symm h]
        rw [h1, hXadj, htmul, Matrix.one_mul]
        rfl
      have hE_eq : densityEval (twoCopyLeftMarginal η_rev)
          (X'ᴴ * commOnI spec.d spec.r m spec.hr (le_of_lt hrm) spec.p X₀) =
          twoCopyEval η_rev
            ((embedTwoWindow (le_refl m) Y₀)ᴴ *
              (H12 * embedTwoWindow (le_refl m) Y₀ - embedTwoWindow (le_refl m) Y₀ * H12)) := by
        rw [hY_eq, hcomm_L, hleft_eval]
      have hq := hquad_inner Y₀
      dsimp only at hq ⊢
      rw [hE_eq, zero_mul]
      exact hq
    · intro X₀
      let X' := shiftEmbed m (2 * m + 1) m X₀
      let Y₀ : TwoCopyObs spec.d (2 * m + 1) := tensorTwoCopy 1 X₀
      have hY_eq : embedTwoWindow (le_refl m) Y₀ = tensorTwoCopy 1 X' := by
        ext ⟨σ₁, σ₂⟩ ⟨τ₁, τ₂⟩
        unfold embedTwoWindow Y₀ X' shiftEmbed tensorTwoCopy
        dsimp only
        have hpad : 2 * m - m = m := by omega
        simp only [hpad, Matrix.one_apply]
        by_cases h1 : σ₁ = τ₁
        · subst h1
          simp only [↓reduceIte, one_mul]
          by_cases h2 : ∀ s : Fin len, (s.val < m ∨ m + (2 * m + 1) ≤ s.val) → σ₂ s = τ₂ s
          · rw [ite_true_eq (fun s hs => ⟨trivial, h2 s hs⟩), ite_true_eq h2]
          · rw [ite_false_eq (fun h => h2 (fun s hs => (h s hs).2)), ite_false_eq h2]
        · rw [ite_false_eq h1, zero_mul]
          by_cases h2 : ∀ s : Fin len, (s.val < m ∨ m + (2 * m + 1) ≤ s.val) → σ₁ s = τ₁ s ∧ σ₂ s = τ₂ s
          · rw [ite_true_eq h2]
            have hne_in : (fun j : Fin (2 * m + 1) => σ₁ ⟨m + j.val, by have := j.isLt; omega⟩) ≠
                (fun j : Fin (2 * m + 1) => τ₁ ⟨m + j.val, by have := j.isLt; omega⟩) := by
              intro heq; apply h1; funext s
              by_cases hs : s.val < m ∨ m + (2 * m + 1) ≤ s.val
              · exact (h2 s hs).1
              · have := congrFun heq ⟨s.val - m, by omega⟩
                have hidx : (⟨m + (s.val - m), by omega⟩ : Fin len) = s := Fin.ext (by dsimp; omega)
                simpa only [hidx] using this
            rw [ite_false_eq hne_in, zero_mul]
          · rw [ite_false_eq h2]
      have hcomm_R :
          (tensorTwoCopy 1 X')ᴴ * (H12 * tensorTwoCopy 1 X' - tensorTwoCopy 1 X' * H12) =
            tensorTwoCopy 1 (X'ᴴ * commOnI spec.d spec.r m spec.hr (le_of_lt hrm) spec.p X₀) := by
        have htmul : ∀ (A B C D : LocalObs spec.d len),
            tensorTwoCopy A B * tensorTwoCopy C D = tensorTwoCopy (A * C) (B * D) := by
          intro A B C D; ext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩
          simp only [Matrix.mul_apply, tensorTwoCopy, Fintype.sum_prod_type, Finset.sum_mul,
            Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => by ring))
        have hH12_eq : H12 = tensorTwoCopy HI 1 + tensorTwoCopy 1 HI := by
          ext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩
          simp only [H12, HI, twoWindowSumHam, Matrix.add_apply, tensorTwoCopy, Matrix.one_apply,
            mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul]
        have h1 : H12 * tensorTwoCopy 1 X' - tensorTwoCopy 1 X' * H12 =
            tensorTwoCopy 1 (HI * X' - X' * HI) := by
          rw [hH12_eq, Matrix.add_mul, Matrix.mul_add, htmul, htmul, htmul, htmul]
          simp only [Matrix.one_mul, Matrix.mul_one]
          ext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩
          simp only [Matrix.sub_apply, Matrix.add_apply, tensorTwoCopy]; ring
        have hXadj : (tensorTwoCopy (1 : LocalObs spec.d len) X')ᴴ = tensorTwoCopy 1 X'ᴴ := by
          ext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩
          simp only [Matrix.conjTranspose_apply, tensorTwoCopy, Matrix.one_apply, star_mul']
          by_cases h : b₁ = a₁
          · subst h; simp
          · simp [h, Ne.symm h]
        rw [h1, hXadj, htmul, Matrix.one_mul]
        rfl
      have hE_eq : densityEval (twoCopyRightMarginal η_rev)
          (X'ᴴ * commOnI spec.d spec.r m spec.hr (le_of_lt hrm) spec.p X₀) =
          twoCopyEval η_rev
            ((embedTwoWindow (le_refl m) Y₀)ᴴ *
              (H12 * embedTwoWindow (le_refl m) Y₀ - embedTwoWindow (le_refl m) Y₀ * H12)) := by
        rw [hY_eq, hcomm_R, hright_eval]
      have hq := hquad_inner Y₀
      dsimp only at hq ⊢
      rw [hE_eq, zero_mul]
      exact hq
  have hrev_eq :=
    ringInsertAOp_reverse_eq spec ω gns m k n hrm hkm hn1 hn g X eqv.b ⟨Φ_B, hΦ_dom⟩ hB_eig
  have horth_gap : ∀ u : ringInsertDomSubmodule spec ω gns n,
      inner ℂ Φ_B u.1 = 0 → 0 ≤ eqv.b + bulkGap spec ω →
      (eqv.b + bulkGap spec ω) * ‖u.1‖ ≤ ‖ringInsertBOp spec ω gns m n hrm hn1 hoff g u‖ := by
    intro u horth hbg_nn
    set v : gns.H_line := eqv.U u.1
    let hv_dom : v ∈ gns.Dom_line := (eqv.hU_dom u.1).mp u.2
    have hv_norm : ‖v‖ = ‖u.1‖ := eqv.U.norm_map u.1
    have hv_orth : inner ℂ gns.Ω_line v = 0 := by
      have h := eqv.U.inner_map_map Φ_B u.1
      dsimp only [Φ_B] at h
      rw [LinearIsometryEquiv.apply_symm_apply] at h
      rw [h, horth]
    have hBu_norm : ‖ringInsertBOp spec ω gns m n hrm hn1 hoff g u‖ =
        ‖gns.K_line ⟨v, hv_dom⟩ + (eqv.b : ℂ) • v‖ := by
      rw [← eqv.U.norm_map, eqv.hU_gen u]
    rw [hBu_norm, ← hv_norm]
    by_cases hv0 : ‖v‖ = 0
    · rw [hv0, mul_zero]; exact norm_nonneg _
    · have hv_pos : 0 < ‖v‖ := lt_of_le_of_ne (norm_nonneg v) (Ne.symm hv0)
      have hquad : (eqv.b + bulkGap spec ω) * ‖v‖ ^ 2 ≤
          (inner ℂ v (gns.K_line ⟨v, hv_dom⟩ + (eqv.b : ℂ) • v)).re := by
        rw [inner_add_right, inner_smul_right, Complex.add_re, Complex.re_ofReal_mul,
          inner_self_re_eq_norm_sq_sec7]
        linarith [gns.hK_gap ⟨v, hv_dom⟩ hv_orth]
      have hcs : (inner ℂ v (gns.K_line ⟨v, hv_dom⟩ + (eqv.b : ℂ) • v)).re ≤
          ‖v‖ * ‖gns.K_line ⟨v, hv_dom⟩ + (eqv.b : ℂ) • v‖ :=
        le_trans (Complex.re_le_norm _) (norm_inner_le_norm _ _)
      have hsq : (eqv.b + bulkGap spec ω) * ‖v‖ * ‖v‖ ≤
          ‖gns.K_line ⟨v, hv_dom⟩ + (eqv.b : ℂ) • v‖ * ‖v‖ := by nlinarith
      exact le_of_mul_le_mul_right hsq hv_pos
  exact ⟨hη_adm, hη_eval, hrev_eq, horth_gap⟩

/-! ### Part 5: Narrowed Section 7 Conditional Intermediate Interface & Full 7/7 Assembly -/

/-- **Conditional intermediate interface** isolating the infinite-volume GNS / Bratteli–Robinson /
Matsui-split / inserted-ring generator identities for Section 7 (`threshold_lower_witness` &
`threshold_lower_complete` of `UniformRCFRealization`).

Every unbounded generator (`K₂`, `K_line`, `A_op`, `B_op`) is typed strictly as a **domain-to-ambient
linear map `Dom →ₗ[ℂ] H`** (never assuming completeness or domain-endomorphism closure), every
split/sewing input requires a **strictly positive bulk gap (`0 < bulkGap spec ω`)**, the inserted-ring
unitary equivalence `(b, U)` is quantified **BEFORE `X` and `ψ`**, and ALL paper-internal deductions —
`2c = 0 ⇒ c = 0`, local sewing witness (public Eq. (4), Section 7) via graph-core approximation,
explicit `RingInsertAmbient` & `ringInsertDomSubmodule`, `A_op ≥ 0`, forward & reverse intertwining
equations, `AdmissibleEta` for the reverse marginal, orthogonal gap bound `(b + γ) ‖u‖ ≤ ‖B u‖`,
and `UniformRCFRealization` assembly — are **proved unconditionally in pure Mathlib** above! -/
structure Sec7GNSAndMatsuiInput (spec : SpinChainSpec) where
  /-- Bratteli–Robinson II Thm. 5.3.37 face property of infinite-line ground states. -/
  ground_state_face :
    ∀ (ω ω₁ ω₂ : InfiniteLineState spec.d),
      IsGroundState spec ω →
      ∀ t : ℝ, 0 < t → t < 1 →
      (∀ (a : ℤ) (m : ℕ) (A : LocalObs spec.d m),
        ω.eval a m A = (t : ℂ) * ω₁.eval a m A + ((1 - t : ℝ) : ℂ) * ω₂.eval a m A) →
      IsGroundState spec ω₁ ∧ IsGroundState spec ω₂
  /-- Two-copy GNS domain `K₂ : Dom₂ →ₗ[ℂ] H₂` + split swap involution + local graph core for a
  **gapped** unique pure ground state (`0 < bulkGap spec ω`; Section 3). -/
  two_copy_swap_core :
    ∀ (ω : InfiniteLineState spec.d),
      IsGroundState spec ω → HasUniqueGroundState spec → IsPureLineState ω →
      0 < bulkGap spec ω →
      Nonempty (TwoCopySwapCoreData spec ω)
  /-- Single-line GNS domain `K_line : Dom_line →ₗ[ℂ] H_line` + inserted-ring unitary equivalence
  `U B U⁻¹ = K + b` (quantified BEFORE `X` and `ψ`!) for a **gapped** unique pure ground state
  (`0 < bulkGap spec ω`; Section 3). -/
  ring_insertion_gns :
    ∀ (ω : InfiniteLineState spec.d),
      IsGroundState spec ω → HasUniqueGroundState spec → IsPureLineState ω →
      0 < bulkGap spec ω →
      ∃ gns : SingleLineGNSDomain spec ω,
        ∀ (m₂ : ℕ) (hrm : spec.r < m₂) (n : ℕ) (hn1 : 1 ≤ n) (hn : 16 * (m₂ + 1) ^ 2 ≤ n)
          (g : OnSiteSymmetry spec),
          Nonempty (RingInsertionEquiv spec ω gns m₂ n hrm hn1 hn g)

/-- **Field 6/7 (`threshold_lower_witness`) from `Sec7GNSAndMatsuiInput` + `RCFDecider`:** -/
theorem canonical_threshold_lower_witness_of_sewing_rep (rcf : RCFDecider)
    (spec : SpinChainSpec) (hsec7 : Sec7GNSAndMatsuiInput spec)
    (name : EntryName spec.d spec.r) (hname : NamesInteraction spec name)
    (ω : InfiniteLineState spec.d) (hω : IsGroundState spec ω) (huniq : HasUniqueGroundState spec)
    (l q : ℚ) (hl : 0 < l) (hlq : l < q) (hq : (q : ℝ) < bulkGap spec ω)
    (s m₂ : ℕ)
    (hacc : (buildUniformAlgorithms canonicalRCFEncoders rcf).thresholdLowerTest spec.d spec.r (name.box s) l q s = some m₂) :
    ∃ (a c e : ℝ), 0 < a ∧ a < 1 ∧ 1 < c ∧ 0 < e ∧
      c * (l : ℝ) + 2 * e < a * (q : ℝ) ∧
      ∀ (n : ℕ) (hn1 : 1 ≤ n), 16 * (m₂ + 1) ^ 2 ≤ n → ∀ g : OnSiteSymmetry spec,
        ringGap spec n hn1 g ≤ (l : ℝ) →
          ∃ (b normBWv : ℝ),
            -e / a ≤ b ∧
            (b + bulkGap spec ω) * a ≤ normBWv ∧
            normBWv < c * ringGap spec n hn1 g + e := by
  have hpure : IsPureLineState ω :=
    pure_of_unique_and_face spec ω hω huniq (hsec7.ground_state_face ω · · hω)
  have hbg_pos0 : 0 < bulkGap spec ω := by
    have hlR : (0 : ℝ) < (l : ℝ) := by exact_mod_cast hl
    have hqR : (l : ℝ) < (q : ℝ) := by exact_mod_cast hlq
    linarith
  have hex_code : ∃ φ : RCFFormula,
      canonicalEncodeThresholdLower spec.d spec.r (name.box s) l q s = some (m₂, φ) ∧
      rcf.decide φ = true := by
    unfold buildUniformAlgorithms canonicalRCFEncoders at hacc
    dsimp only at hacc
    cases h : canonicalEncodeThresholdLower spec.d spec.r (name.box s) l q s with
    | none => rw [h] at hacc; simp at hacc
    | some p =>
      rcases p with ⟨m', φ⟩
      rw [h] at hacc
      dsimp only at hacc
      by_cases hd : rcf.decide φ = true
      · simp only [hd, ↓reduceIte, Option.some.injEq] at hacc
        subst hacc
        exact ⟨φ, rfl, hd⟩
      · simp [hd] at hacc
  obtain ⟨φ, hcode, hdec⟩ := hex_code
  obtain ⟨ha0, ha1, hc1, he0, hsep, hrm, hkm, X, heta_spec, hring_spec⟩ :=
    canonical_threshold_lower_soundness_step rcf spec name hname ω hω l q s m₂ φ hcode hdec
  obtain ⟨gns, hring_ins⟩ := hsec7.ring_insertion_gns ω hω huniq hpure hbg_pos0
  set a : ℝ := (tlParamA l q : ℝ)
  set c : ℝ := (tlParamC l q : ℝ)
  set e : ℝ := (tlParamE l q : ℝ)
  refine ⟨a, c, e, ha0, ha1, hc1, he0, hsep, fun n hn1 hn g hgap => ?_⟩
  obtain ⟨ψ, lam, _hortho, hψ0, hψ1, _hψT, _hlam1, _hadm, hXX_lo, hXX_up, hZZ_up⟩ :=
    hring_spec n hn1 hn g hgap
  obtain ⟨eqv⟩ := hring_ins m₂ hrm n hn1 hn g
  let len := m₂ + (2 * m₂ + 1) + m₂
  let hoff : 0 + len ≤ n := by dsimp only [len]; nlinarith
  let Φ_B : RingInsertAmbient gns.H_line spec.d n := eqv.U.symm gns.Ω_line
  let π_fwd := ringInsertFwdRep spec ω gns m₂ n hoff
  let π_rev := ringInsertRevRep spec ω gns m₂ n hoff
  let η_rev := repTwoCopyDensityMatrix Φ_B π_rev
  let J₀ := ringInsertJ0 spec ω gns n ψ
  let Dom_AB := ringInsertDomSubmodule spec ω gns n
  let A_op := ringInsertAOp spec ω gns n hn1 g
  let B_op := ringInsertBOp spec ω gns m₂ n hrm hn1 hoff g
  let Xe := embedTwoWindow hkm X
  let Z := twoWindowZ spec.d spec.r (Nat.unpair s).1 m₂ spec.hr (le_of_lt hrm) hkm spec.p X
  obtain ⟨hΦ_dom, hη_adm, hη_eval, hrev_eq, horth_gap⟩ :=
    ringInsertion_derived_properties spec ω hω gns m₂ (Nat.unpair s).1 n hrm hkm hn1 hn g X eqv
  obtain ⟨hB0, hB1⟩ :=
    ringInsertBOp_forward_eqs spec ω gns m₂ (Nat.unpair s).1 n hrm hkm hn1 hn g X ψ hψ0 hψ1
  obtain ⟨hη_lo, _, hη_Z⟩ := heta_spec η_rev hη_adm
  have hrev_dom : π_rev Xe Φ_B ∈ Dom_AB :=
    ringInsertRevRep_mem_dom spec ω gns m₂ n hoff Xe Φ_B hΦ_dom
  have hb_ge : -e / a ≤ eqv.b :=
    reverse_shift_lower_bound_of_admissibleEta η_rev Φ_B π_rev
      (ringInsertRevRep_mul spec ω gns m₂ n hoff)
      (ringInsertRevRep_adj spec ω gns m₂ n hoff)
      hη_eval Xe Z ha0 he0 hη_lo hη_Z Dom_AB A_op
      (ringInsertAOp_nonneg spec ω gns n hn1 g) hrev_dom hrev_eq
  obtain ⟨v, hv_unit, hv_orth⟩ := exists_unit_vec_orth_in_C2 Φ_B (fun j => π_fwd Xe (J₀ j))
  have hγ_nn : 0 ≤ ringGap spec n hn1 g := ringGap_nonneg spec n hn1 g
  have hdom0 : π_fwd Xe (J₀ 0) ∈ Dom_AB :=
    ringInsertFwdRep_mem_dom spec ω gns m₂ n hoff Xe (J₀ 0) (ringInsertJ0_mem_dom spec ω gns n ψ 0)
  have hdom1 : π_fwd Xe (J₀ 1) ∈ Dom_AB :=
    ringInsertFwdRep_mem_dom spec ω gns m₂ n hoff Xe (J₀ 1) (ringInsertJ0_mem_dom spec ω gns n ψ 1)
  obtain ⟨hWv_dom, ha_lt_Wv, hBWv_lt⟩ :=
    forward_norm_BWv_bounds_of_hilbert_intertwining 0 hoff
      (stateDensityMatrix ω (-(2 * (m₂ : ℤ))) len) ψ
      J₀ π_fwd
      (ringInsertFwdRep_mul spec ω gns m₂ n hoff)
      (ringInsertFwdRep_adj spec ω gns m₂ n hoff)
      (ringInsertJ0_inner_tensor spec ω gns m₂ n hoff ψ)
      Xe Z ha0 (by linarith) he0 hγ_nn
      hXX_lo hXX_up hZZ_up Dom_AB B_op hdom0 hdom1 hB0 hB1 hv_unit
  let Wv : RingInsertAmbient gns.H_line spec.d n := ∑ j : Fin 2, v j • π_fwd Xe (J₀ j)
  have hbg_pos : 0 < eqv.b + bulkGap spec ω := by
    have hl_pos : (0 : ℝ) < (l : ℝ) := by exact_mod_cast hl
    have he_lt_aq : e < a * bulkGap spec ω := by nlinarith
    have hea_lt : e / a < bulkGap spec ω := (div_lt_iff₀ ha0).mpr (by linarith)
    have hneg_eq : -e / a = -(e / a) := neg_div a e
    linarith
  have hgap_lb : (eqv.b + bulkGap spec ω) * a ≤ ‖B_op ⟨Wv, hWv_dom⟩‖ := by
    have h1 : (eqv.b + bulkGap spec ω) * a ≤ (eqv.b + bulkGap spec ω) * ‖Wv‖ :=
      mul_le_mul_of_nonneg_left (le_of_lt ha_lt_Wv) (le_of_lt hbg_pos)
    exact le_trans h1 (horth_gap ⟨Wv, hWv_dom⟩ hv_orth (le_of_lt hbg_pos))
  exact ⟨eqv.b, ‖B_op ⟨Wv, hWv_dom⟩‖, hb_ge, hgap_lb, hBWv_lt⟩

/-- **Field 7/7 (`threshold_lower_complete`) from `Sec7GNSAndMatsuiInput` + `RCFDecider`:** -/
theorem canonical_threshold_lower_complete_of_face_and_sewing (rcf : RCFDecider)
    (spec : SpinChainSpec) (hsec7 : Sec7GNSAndMatsuiInput spec)
    (name : EntryName spec.d spec.r) (hname : NamesInteraction spec name)
    (ω : InfiniteLineState spec.d) (hω : IsGroundState spec ω) (huniq : HasUniqueGroundState spec)
    (l q : ℚ) (hl : 0 < l) (hlq : l < q) (hq : (q : ℝ) < bulkGap spec ω) :
    ∃ s m₂ : ℕ,
      (buildUniformAlgorithms canonicalRCFEncoders rcf).thresholdLowerTest spec.d spec.r (name.box s) l q s = some m₂ := by
  have hpure : IsPureLineState ω :=
    pure_of_unique_and_face spec ω hω huniq (hsec7.ground_state_face ω · · hω)
  have hbg_pos : 0 < bulkGap spec ω := by
    have hlR : (0 : ℝ) < (l : ℝ) := by exact_mod_cast hl
    have hqR : (l : ℝ) < (q : ℝ) := by exact_mod_cast hlq
    linarith
  obtain ⟨data⟩ := hsec7.two_copy_swap_core ω hω huniq hpure hbg_pos
  obtain ⟨k, X, hX_wit⟩ := sewing_local_witness_of_twoCopy_swap_core spec ω data l q hl hlq
  obtain ⟨s, m₂, φ, hcode, hdec⟩ :=
    canonical_threshold_lower_complete_of_sewing_witness rcf spec name hname ω hω huniq hpure
      l q hl hlq k X hX_wit
  refine ⟨s, m₂, ?_⟩
  unfold buildUniformAlgorithms canonicalRCFEncoders
  dsimp only
  rw [hcode]
  simp [hdec]

/-- **Complete 7/7 Assembly of `UniformRCFRealization canonicalRCFEncoders rcf`
(Conditional Intermediate Result):** -/
theorem canonical_realization_of_sec7_external_inputs (rcf : RCFDecider)
    (hsec7 : ∀ spec : SpinChainSpec, Sec7GNSAndMatsuiInput spec) :
    UniformRCFRealization canonicalRCFEncoders rcf :=
  canonical_realization_of_threshold_lower rcf
    (fun spec name hname ω hω huniq l q hl hlq hq s m₂ hacc =>
      canonical_threshold_lower_witness_of_sewing_rep rcf spec (hsec7 spec) name hname ω hω huniq
        l q hl hlq hq s m₂ hacc)
    (fun spec name hname ω hω huniq l q hl hlq hq =>
      canonical_threshold_lower_complete_of_face_and_sewing rcf spec (hsec7 spec) name hname ω hω huniq
        l q hl hlq hq)


/-! ### Part 6: Thin Derivation Layer — Matsui Half-Chain Split + Local Relabeling + Generic Stone / Irreducible Generator Uniqueness

Derives BOTH `TwoCopySwapCoreData` (`D_op`, `hSDS`, `hπ₂_Z`, `c_shift`, `hconj`) and the
`m`-independent `RingInsertionEquiv` (`b`, `hU_gen`, `hU_left`, `hU_right`) purely from:
1. Pure finite-dimensional local right-half swap identities (`localSwapRightHalf`, `localCrossDiff`,
   `localSumHam`);
2. Matsui half-chain split / local-observable intertwining ONLY (ZERO generator shifts `c` or `b`
   assumed!); and
3. Generic irreducible equivalent-generator scalar-shift uniqueness (superseded by the
   Stone orbit-differentiability + bounded Schur derivation in `Sec7_DynamicsDerivation.lean`),
   PRODUCING `c` and `b` AFTER proving matching local commutators! -/

-- `localSwapRightConfig` is defined in `Defs/ExternalInputs.lean`.

private theorem localSwapRightConfig_invol {d K : ℕ}
    (σ : (Fin (2 * K + 1) → Fin d) × (Fin (2 * K + 1) → Fin d)) :
    localSwapRightConfig (localSwapRightConfig σ) = σ := by
  apply Prod.ext <;> (funext s; dsimp only [localSwapRightConfig]; split_ifs <;> rfl)

-- `localSwapRightHalf` is defined in `Defs/ExternalInputs.lean`.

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

-- `localSumHam`, `localCrossDiff` are defined in `Defs/ExternalInputs.lean`.

theorem localTwoWindowZ_eq_comm_add_cross (d r k : ℕ) (hr : 1 ≤ r) (p : LocalObs d r)
    (X : TwoCopyObs d (2 * k + 1)) :
    let Xe := embedTwoCopySub r (by omega : r + (2 * k + 1) ≤ 2 * (k + r) + 1) X
    localTwoWindowZ d r k hr p X =
      (localSumHam d r k p * Xe - Xe * localSumHam d r k p) + localCrossDiff d r k hr p * Xe :=
  rfl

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

/-- **Pure Finite-Dimensional Local `S D_loc S = -D_loc`:** -/
theorem localSwapRightHalf_conj_crossDiff {d r k : ℕ} (hr : 1 ≤ r) (p : LocalObs d r) :
    localSwapRightHalf d (k + r) * localCrossDiff d r k hr p * localSwapRightHalf d (k + r) =
      -localCrossDiff d r k hr p := by
  unfold localCrossDiff
  rw [Matrix.mul_sum, Matrix.sum_mul, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul,
    localSwapRightHalf_conj_crossTerm]
  simp only [Bool.not_true, Bool.not_false]
  abel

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
    · -- Support lies strictly in `< k + r`: left half is untouched by `S`!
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
    · -- Support lies strictly in `≥ k + r`: `S` swaps the two summands!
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

theorem localCrossDiff_eq_sub {d r k : ℕ} (hr : 1 ≤ r) (p : LocalObs d r) :
    localCrossDiff d r k hr p =
      embedTwoCopySub k (by omega : k + (2 * (0 + r) + 1) ≤ 2 * (k + r) + 1)
        (localCrossDiff d r 0 hr p) := by
  have hterm : ∀ (j : Fin (r - 1)) (lc rc : Bool),
      localEmbedCrossTerm hr j lc rc p =
        embedTwoCopySub k (by omega : k + (2 * (0 + r) + 1) ≤ 2 * (k + r) + 1)
          (localEmbedCrossTerm hr j lc rc p) := by
    intro j lc rc; ext ⟨σ₁, σ₂⟩ ⟨τ₁, τ₂⟩
    unfold localEmbedCrossTerm embedTwoCopySub; dsimp only
    have hcond :
        (∀ s : Fin (2 * (k + r) + 1),
          ((s.val < k + r - (r - 1) + j.val ∨ k + r - (r - 1) + j.val + r ≤ s.val) →
            σ₁ s = τ₁ s ∧ σ₂ s = τ₂ s) ∧
          ((k + r - (r - 1) + j.val ≤ s.val ∧ s.val < k + r - (r - 1) + j.val + r) →
            if (if s.val < k + r then lc else rc) then σ₁ s = τ₁ s else σ₂ s = τ₂ s)) ↔
        ((∀ s : Fin (2 * (k + r) + 1), (s.val < k ∨ k + (2 * (0 + r) + 1) ≤ s.val) →
            σ₁ s = τ₁ s ∧ σ₂ s = τ₂ s) ∧
         (∀ s : Fin (2 * (0 + r) + 1),
          ((s.val < 0 + r - (r - 1) + j.val ∨ 0 + r - (r - 1) + j.val + r ≤ s.val) →
            σ₁ ⟨k + s.val, by have := s.isLt; omega⟩ = τ₁ ⟨k + s.val, by have := s.isLt; omega⟩ ∧
            σ₂ ⟨k + s.val, by have := s.isLt; omega⟩ = τ₂ ⟨k + s.val, by have := s.isLt; omega⟩) ∧
          ((0 + r - (r - 1) + j.val ≤ s.val ∧ s.val < 0 + r - (r - 1) + j.val + r) →
            if (if s.val < 0 + r then lc else rc) then
              σ₁ ⟨k + s.val, by have := s.isLt; omega⟩ = τ₁ ⟨k + s.val, by have := s.isLt; omega⟩
            else
              σ₂ ⟨k + s.val, by have := s.isLt; omega⟩ = τ₂ ⟨k + s.val, by have := s.isLt; omega⟩))) := by
      constructor
      · intro h
        refine ⟨fun s hs => (h s).1 (by have := j.isLt; omega), fun s => ⟨fun hs =>
            (h ⟨k + s.val, by have := s.isLt; omega⟩).1 (by dsimp; omega), fun hs => ?_⟩⟩
        have h2 := (h ⟨k + s.val, by have := s.isLt; omega⟩).2 (by dsimp; omega)
        have hlt : k + s.val < k + r ↔ s.val < 0 + r := by omega
        simpa only [hlt] using h2
      · rintro ⟨hout, hin⟩ s
        by_cases hs : k ≤ s.val ∧ s.val < k + (2 * (0 + r) + 1)
        · let s' : Fin (2 * (0 + r) + 1) := ⟨s.val - k, by omega⟩
          have hs_eq : (⟨k + s'.val, by have := s'.isLt; omega⟩ : Fin (2 * (k + r) + 1)) = s :=
            Fin.ext (by dsimp [s']; omega)
          have hlt : s.val < k + r ↔ s'.val < 0 + r := by dsimp [s']; omega
          constructor
          · intro h1; have := (hin s').1 (by dsimp [s']; omega); rwa [hs_eq] at this
          · intro h2; have := (hin s').2 (by dsimp [s']; omega); rw [hs_eq] at this; simpa only [hlt] using this
        · refine ⟨fun _ => hout s (by omega), fun h2 => ?_⟩
          exfalso; have := j.isLt; omega
    by_cases h1 : ∀ s : Fin (2 * (k + r) + 1), (s.val < k ∨ k + (2 * (0 + r) + 1) ≤ s.val) →
        σ₁ s = τ₁ s ∧ σ₂ s = τ₂ s
    · rw [ite_true_eq h1]
      by_cases h2 : ∀ s : Fin (2 * (0 + r) + 1),
          ((s.val < 0 + r - (r - 1) + j.val ∨ 0 + r - (r - 1) + j.val + r ≤ s.val) →
            σ₁ ⟨k + s.val, by have := s.isLt; omega⟩ = τ₁ ⟨k + s.val, by have := s.isLt; omega⟩ ∧
            σ₂ ⟨k + s.val, by have := s.isLt; omega⟩ = τ₂ ⟨k + s.val, by have := s.isLt; omega⟩) ∧
          ((0 + r - (r - 1) + j.val ≤ s.val ∧ s.val < 0 + r - (r - 1) + j.val + r) →
            if (if s.val < 0 + r then lc else rc) then
              σ₁ ⟨k + s.val, by have := s.isLt; omega⟩ = τ₁ ⟨k + s.val, by have := s.isLt; omega⟩
            else
              σ₂ ⟨k + s.val, by have := s.isLt; omega⟩ = τ₂ ⟨k + s.val, by have := s.isLt; omega⟩)
      · rw [ite_true_eq (hcond.mpr ⟨h1, h2⟩), ite_true_eq h2]
        congr 1
        · funext i
          have hlt : k + r - (r - 1) + j.val + i.val < k + r ↔ 0 + r - (r - 1) + j.val + i.val < 0 + r := by
            have := j.isLt; have := i.isLt; omega
          have hidx : (⟨k + r - (r - 1) + j.val + i.val, by have := j.isLt; have := i.isLt; omega⟩ : Fin (2 * (k + r) + 1)) =
              ⟨k + (0 + r - (r - 1) + j.val + i.val), by have := j.isLt; have := i.isLt; omega⟩ :=
            Fin.ext (by dsimp only; have := j.isLt; have := i.isLt; omega)
          simp only [hlt, hidx]
        · funext i
          have hlt : k + r - (r - 1) + j.val + i.val < k + r ↔ 0 + r - (r - 1) + j.val + i.val < 0 + r := by
            have := j.isLt; have := i.isLt; omega
          have hidx : (⟨k + r - (r - 1) + j.val + i.val, by have := j.isLt; have := i.isLt; omega⟩ : Fin (2 * (k + r) + 1)) =
              ⟨k + (0 + r - (r - 1) + j.val + i.val), by have := j.isLt; have := i.isLt; omega⟩ :=
            Fin.ext (by dsimp only; have := j.isLt; have := i.isLt; omega)
          simp only [hlt, hidx]
      · rw [ite_false_eq (fun hc => h2 (hcond.mp hc).2), ite_false_eq h2]
    · rw [ite_false_eq (fun hc => h1 (hcond.mp hc).1), ite_false_eq h1]
  unfold localCrossDiff
  ext σ τ
  simp only [Matrix.sum_apply, Matrix.sub_apply, Matrix.add_apply]
  unfold embedTwoCopySub
  by_cases h1 : ∀ s : Fin (2 * (k + r) + 1), (s.val < k ∨ k + (2 * (0 + r) + 1) ≤ s.val) →
      σ.1 s = τ.1 s ∧ σ.2 s = τ.2 s
  · rw [ite_true_eq h1]
    simp only [Matrix.sum_apply, Matrix.sub_apply, Matrix.add_apply]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    have hft := congrFun (congrFun (hterm j false true) σ) τ
    have htf := congrFun (congrFun (hterm j true false) σ) τ
    have hff := congrFun (congrFun (hterm j false false) σ) τ
    have htt := congrFun (congrFun (hterm j true true) σ) τ
    unfold embedTwoCopySub at hft htf hff htt
    rw [ite_true_eq h1] at hft htf hff htt
    rw [hft, htf, hff, htt]
  · rw [ite_false_eq h1]
    refine Finset.sum_eq_zero (fun j _ => ?_)
    have hft := congrFun (congrFun (hterm j false true) σ) τ
    have htf := congrFun (congrFun (hterm j true false) σ) τ
    have hff := congrFun (congrFun (hterm j false false) σ) τ
    have htt := congrFun (congrFun (hterm j true true) σ) τ
    unfold embedTwoCopySub at hft htf hff htt
    rw [ite_false_eq h1] at hft htf hff htt
    rw [hft, htf, hff, htt]; ring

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

/-- **Matsui Two-Copy Half-Chain Swap Split Data (NO `D_op`, NO `hSDS`, NO `c_shift`, NO `hconj`,
NO `hπ₂_Z` assumed!):**
Packages ONLY the two-copy GNS representation `(H₂, Dom₂, Φ, K₂, π₂)` with standard local
commutator `[K₂, π₂ X] = π₂ ([H12_loc, X])` + graph-core density, PLUS the Matsui right-half swap
unitary `S` implementing `localSwapRightHalf` on local observables, and the generic irreducible
equivalent-generator scalar-shift uniqueness theorem (`hstone_twoCopy`). -/
structure MatsuiTwoCopySwapSplitData (spec : SpinChainSpec) (ω : InfiniteLineState spec.d) where
  H₂ : Type
  instNormed : NormedAddCommGroup H₂
  instInner : InnerProductSpace ℂ H₂
  Dom₂ : Submodule ℂ H₂
  Φ : H₂
  hΦ_dom : Φ ∈ Dom₂
  hΦ_norm : ‖Φ‖ = 1
  K₂ : Dom₂ →ₗ[ℂ] H₂
  hK₂_vac : K₂ ⟨Φ, hΦ_dom⟩ = 0
  hK₂_symm : ∀ u v : Dom₂, inner ℂ (u : H₂) (K₂ v) = inner ℂ (K₂ u) (v : H₂)
  π₂ : ∀ K : ℕ, TwoCopyObs spec.d (2 * K + 1) →ₗ[ℂ] (H₂ →ₗ[ℂ] H₂)
  hπ₂_dom : ∀ (K : ℕ) (Y : TwoCopyObs spec.d (2 * K + 1)) (u : H₂), u ∈ Dom₂ → π₂ K Y u ∈ Dom₂
  hπ₂_mul : ∀ (K : ℕ) (A B : TwoCopyObs spec.d (2 * K + 1)) (u : H₂),
    π₂ K (A * B) u = π₂ K A (π₂ K B u)
  hπ₂_adj : ∀ (K : ℕ) (A : TwoCopyObs spec.d (2 * K + 1)) (u v : H₂),
    inner ℂ u (π₂ K Aᴴ v) = inner ℂ (π₂ K A u) v
  hπ₂_sub : ∀ (K₁ K₂ : ℕ) (h : K₁ ≤ K₂) (Y : TwoCopyObs spec.d (2 * K₁ + 1)) (u : H₂),
    π₂ K₂ (embedTwoCopySub (K₂ - K₁) (by omega) Y) u = π₂ K₁ Y u
  hπ₂_state : ∀ (K : ℕ) (Y : TwoCopyObs spec.d (2 * K + 1)),
    inner ℂ Φ (π₂ K Y Φ) =
      twoCopyEval (tensorTwoCopy (stateDensityMatrix ω (-(K : ℤ)) (2 * K + 1))
                                 (stateDensityMatrix ω (-(K : ℤ)) (2 * K + 1))) Y
  hπ₂_bound : ∀ (K : ℕ) (Y : TwoCopyObs spec.d (2 * K + 1)), ∃ M : ℝ, 0 ≤ M ∧ ∀ u : H₂, ‖π₂ K Y u‖ ≤ M * ‖u‖
  /-- Standard infinite-volume two-copy local dynamics `[K₂, π₂ X] = π₂ ([H12_loc, X])`. -/
  hK₂_comm : ∀ (k : ℕ) (X : TwoCopyObs spec.d (2 * k + 1)) (u : Dom₂),
    let K_z := k + spec.r
    let X_loc := embedTwoCopySub spec.r (by omega : spec.r + (2 * k + 1) ≤ 2 * K_z + 1) X
    let H12 := localSumHam spec.d spec.r k spec.p
    K₂ ⟨π₂ K_z X_loc (u : H₂), hπ₂_dom K_z X_loc u.1 u.2⟩ - π₂ K_z X_loc (K₂ u) =
      π₂ K_z (H12 * X_loc - X_loc * H12) (u : H₂)
  /-- Local graph-core density for `K₂` on `Dom₂`. -/
  hcore : ∀ (v : Dom₂) (ε : ℝ), 0 < ε →
    ∃ (k : ℕ) (X : TwoCopyObs spec.d (2 * k + 1)),
      let K_z := k + spec.r
      let X_loc := embedTwoCopySub spec.r (by omega : spec.r + (2 * k + 1) ≤ 2 * K_z + 1) X
      ‖π₂ K_z X_loc Φ - (v : H₂)‖ < ε ∧
      ‖K₂ (⟨π₂ K_z X_loc Φ, hπ₂_dom K_z X_loc Φ hΦ_dom⟩ - v)‖ < ε
  /-- Matsui half-chain split right-half swap unitary `S` implementing `localSwapRightHalf`
  on local observables ONLY (ZERO generator shift assumed!). -/
  S : H₂ →ₗ[ℂ] H₂
  hS_inv : ∀ u : H₂, S (S u) = u
  hS_iso : ∀ u : H₂, ‖S u‖ = ‖u‖
  hS_adj : ∀ u v : H₂, inner ℂ u (S v) = inner ℂ (S u) v
  hS_dom : ∀ u : H₂, u ∈ Dom₂ → S u ∈ Dom₂
  hS_rep : ∀ (K : ℕ) (Y : TwoCopyObs spec.d (2 * K + 1)) (u : H₂),
    S (π₂ K Y (S u)) = π₂ K (localSwapRightHalf spec.d K * Y * localSwapRightHalf spec.d K) u
  /-- Generic irreducible equivalent-generator scalar-shift interface on `H₂` (superseded by the
  Stone orbit-differentiability + bounded Schur derivation in `Sec7_DynamicsDerivation.lean`): any
  symmetric `G : Dom₂ →ₗ[ℂ] H₂` having the EXACT SAME local commutators as `K₂` differs from `K₂`
  by a real scalar `c : ℝ`! -/
  hstone_twoCopy : ∀ (G : Dom₂ →ₗ[ℂ] H₂),
    (∀ u v : Dom₂, inner ℂ (u : H₂) (G v) = inner ℂ (G u) (v : H₂)) →
    (∀ (k : ℕ) (X : TwoCopyObs spec.d (2 * k + 1)) (u : Dom₂),
      let K_z := k + spec.r
      let X_loc := embedTwoCopySub spec.r (by omega : spec.r + (2 * k + 1) ≤ 2 * K_z + 1) X
      G ⟨π₂ K_z X_loc (u : H₂), hπ₂_dom K_z X_loc u.1 u.2⟩ - π₂ K_z X_loc (G u) =
        K₂ ⟨π₂ K_z X_loc (u : H₂), hπ₂_dom K_z X_loc u.1 u.2⟩ - π₂ K_z X_loc (K₂ u)) →
    ∃ c : ℝ, ∀ u : Dom₂, G u = K₂ u + (c : ℂ) • (u : H₂)

attribute [instance] MatsuiTwoCopySwapSplitData.instNormed MatsuiTwoCopySwapSplitData.instInner

/-- **Derivation of `TwoCopySwapCoreData` from `MatsuiTwoCopySwapSplitData`:**
Defines `D_op := π₂ spec.r (localCrossDiff spec.d spec.r 0 spec.hr spec.p)` and **PROVES**
`hSDS`, `hπ₂_Z`, symmetry and commutator matching of `G := S K₂ S - D_op`, producing `c_shift`
and `hconj` via `hstone_twoCopy` (where `twoCopy_swap_shift_eq_zero` then proves `c_shift = 0`)! -/
noncomputable def twoCopySwapCoreData_of_matsui_swap_and_stone (spec : SpinChainSpec)
    (ω : InfiniteLineState spec.d) (ms : MatsuiTwoCopySwapSplitData spec ω) :
    TwoCopySwapCoreData spec ω := by
  let D_op : ms.H₂ →ₗ[ℂ] ms.H₂ := ms.π₂ (0 + spec.r) (localCrossDiff spec.d spec.r 0 spec.hr spec.p)
  have hD_eq : ∀ (k : ℕ) (u : ms.H₂),
      D_op u = ms.π₂ (k + spec.r) (localCrossDiff spec.d spec.r k spec.hr spec.p) u := by
    intro k u
    have hsub := ms.hπ₂_sub (0 + spec.r) (k + spec.r) (by omega)
      (localCrossDiff spec.d spec.r 0 spec.hr spec.p) u
    have hdiff : k + spec.r - (0 + spec.r) = k := by omega
    have hmat : localCrossDiff spec.d spec.r k spec.hr spec.p =
        embedTwoCopySub (k + spec.r - (0 + spec.r)) (by omega)
          (localCrossDiff spec.d spec.r 0 spec.hr spec.p) := by
      have h := localCrossDiff_eq_sub (d := spec.d) (r := spec.r) (k := k) spec.hr spec.p
      ext σ τ
      rw [h]
      unfold embedTwoCopySub
      simp only [hdiff]
    rw [hmat, hsub]
  have hSDS : ∀ u : ms.H₂, ms.S (D_op (ms.S u)) = -D_op u := by
    intro u
    dsimp only [D_op]
    rw [ms.hS_rep (0 + spec.r), localSwapRightHalf_conj_crossDiff spec.hr spec.p, map_neg,
      LinearMap.neg_apply]
  have hD_adj : ∀ u v : ms.H₂, inner ℂ u (D_op v) = inner ℂ (D_op u) v := by
    intro u v
    dsimp only [D_op]
    have hDh : (localCrossDiff spec.d spec.r 0 spec.hr spec.p)ᴴ =
        localCrossDiff spec.d spec.r 0 spec.hr spec.p :=
      localCrossDiff_isHermitian spec.hr spec.hp_herm
    conv_lhs => rw [← hDh]
    exact ms.hπ₂_adj (0 + spec.r) _ u v
  have hπ₂_Z : ∀ (k : ℕ) (X : TwoCopyObs spec.d (2 * k + 1)),
      let K_z := k + spec.r
      let X_loc := embedTwoCopySub spec.r (by omega : spec.r + (2 * k + 1) ≤ 2 * K_z + 1) X
      let Z_loc := localTwoWindowZ spec.d spec.r k spec.hr spec.p X
      ms.K₂ ⟨ms.π₂ K_z X_loc ms.Φ, ms.hπ₂_dom K_z X_loc ms.Φ ms.hΦ_dom⟩ + D_op (ms.π₂ K_z X_loc ms.Φ) =
        ms.π₂ K_z Z_loc ms.Φ := by
    intro k X K_z X_loc Z_loc
    have hcomm := ms.hK₂_comm k X ⟨ms.Φ, ms.hΦ_dom⟩
    dsimp only at hcomm
    rw [ms.hK₂_vac, map_zero, sub_zero] at hcomm
    rw [hcomm, hD_eq k, ← ms.hπ₂_mul, ← LinearMap.add_apply, ← map_add]
    rfl
  let G : ms.Dom₂ →ₗ[ℂ] ms.H₂ :=
    { toFun := fun u => ms.S (ms.K₂ ⟨ms.S u.1, ms.hS_dom u.1 u.2⟩) - D_op u.1
      map_add' := fun u v => by
        have hsub : (⟨ms.S (u + v).1, ms.hS_dom (u + v).1 (u + v).2⟩ : ms.Dom₂) =
            ⟨ms.S u.1, ms.hS_dom u.1 u.2⟩ + ⟨ms.S v.1, ms.hS_dom v.1 v.2⟩ :=
          Subtype.ext (map_add ms.S u.1 v.1)
        change ms.S (ms.K₂ ⟨ms.S (u + v).1, _⟩) - D_op (u.1 + v.1) = _
        rw [hsub, map_add, map_add, map_add]; abel
      map_smul' := fun c u => by
        have hsub : (⟨ms.S (c • u).1, ms.hS_dom (c • u).1 (c • u).2⟩ : ms.Dom₂) =
            c • ⟨ms.S u.1, ms.hS_dom u.1 u.2⟩ :=
          Subtype.ext (map_smul ms.S c u.1)
        change ms.S (ms.K₂ ⟨ms.S (c • u).1, _⟩) - D_op (c • u.1) = _
        rw [hsub, map_smul, map_smul, map_smul, RingHom.id_apply, ← smul_sub] }
  have hG_symm : ∀ u v : ms.Dom₂, inner ℂ (u : ms.H₂) (G v) = inner ℂ (G u) (v : ms.H₂) := by
    intro u v
    change inner ℂ u.1 (ms.S (ms.K₂ ⟨ms.S v.1, ms.hS_dom v.1 v.2⟩) - D_op v.1) =
      inner ℂ (ms.S (ms.K₂ ⟨ms.S u.1, ms.hS_dom u.1 u.2⟩) - D_op u.1) v.1
    rw [inner_sub_right, inner_sub_left, hD_adj u.1 v.1]
    congr 1
    rw [ms.hS_adj, ms.hK₂_symm ⟨ms.S u.1, ms.hS_dom u.1 u.2⟩ ⟨ms.S v.1, ms.hS_dom v.1 v.2⟩,
      ← ms.hS_adj]
  have hG_comm : ∀ (k : ℕ) (X : TwoCopyObs spec.d (2 * k + 1)) (u : ms.Dom₂),
      let K_z := k + spec.r
      let X_loc := embedTwoCopySub spec.r (by omega : spec.r + (2 * k + 1) ≤ 2 * K_z + 1) X
      G ⟨ms.π₂ K_z X_loc u.1, ms.hπ₂_dom K_z X_loc u.1 u.2⟩ - ms.π₂ K_z X_loc (G u) =
        ms.K₂ ⟨ms.π₂ K_z X_loc u.1, ms.hπ₂_dom K_z X_loc u.1 u.2⟩ - ms.π₂ K_z X_loc (ms.K₂ u) := by
    intro k X u K_z X_loc
    rw [ms.hK₂_comm k X u]
    let S_fin := localSwapRightHalf spec.d K_z
    let H12 := localSumHam spec.d spec.r k spec.p
    let D_fin := localCrossDiff spec.d spec.r k spec.hr spec.p
    let X_sw := localSwapRightHalf spec.d k * X * localSwapRightHalf spec.d k
    let X_sw_loc := embedTwoCopySub spec.r (by omega : spec.r + (2 * k + 1) ≤ 2 * K_z + 1) X_sw
    have hS_X : S_fin * X_loc * S_fin = X_sw_loc := localSwapRightHalf_conj_embedTwoCopySub X
    have hS2 : S_fin * S_fin = 1 := localSwapRightHalf_mul_self spec.d K_z
    have hSu_X : ms.S (ms.π₂ K_z X_loc u.1) = ms.π₂ K_z X_sw_loc (ms.S u.1) := by
      have h := ms.hS_rep K_z X_loc (ms.S u.1)
      rw [ms.hS_inv u.1, hS_X] at h
      exact h
    have hSK_comm :
        ms.S (ms.K₂ ⟨ms.S (ms.π₂ K_z X_loc u.1), ms.hS_dom _ (ms.hπ₂_dom K_z X_loc u.1 u.2)⟩) -
          ms.π₂ K_z X_loc (ms.S (ms.K₂ ⟨ms.S u.1, ms.hS_dom u.1 u.2⟩)) =
        ms.π₂ K_z (S_fin * (H12 * X_sw_loc - X_sw_loc * H12) * S_fin) u.1 := by
      have hcomm_sw := ms.hK₂_comm k X_sw ⟨ms.S u.1, ms.hS_dom u.1 u.2⟩
      have hsub_eq :
          (⟨ms.S (ms.π₂ K_z X_loc u.1), ms.hS_dom _ (ms.hπ₂_dom K_z X_loc u.1 u.2)⟩ : ms.Dom₂) =
          ⟨ms.π₂ K_z X_sw_loc (ms.S u.1), ms.hπ₂_dom K_z X_sw_loc (ms.S u.1) (ms.hS_dom u.1 u.2)⟩ :=
        Subtype.ext hSu_X
      have h2 : ms.π₂ K_z X_loc (ms.S (ms.K₂ ⟨ms.S u.1, ms.hS_dom u.1 u.2⟩)) =
          ms.S (ms.π₂ K_z X_sw_loc (ms.K₂ ⟨ms.S u.1, ms.hS_dom u.1 u.2⟩)) := by
        have h := ms.hS_rep K_z X_loc (ms.K₂ ⟨ms.S u.1, ms.hS_dom u.1 u.2⟩)
        rw [hS_X] at h
        have h' := congrArg ms.S h
        rwa [ms.hS_inv] at h'
      rw [hsub_eq, h2, ← map_sub, hcomm_sw]
      have hrep := ms.hS_rep K_z (H12 * X_sw_loc - X_sw_loc * H12) u.1
      exact hrep
    have hD_comm :
        D_op (ms.π₂ K_z X_loc u.1) - ms.π₂ K_z X_loc (D_op u.1) =
          ms.π₂ K_z (D_fin * X_loc - X_loc * D_fin) u.1 := by
      rw [hD_eq k, hD_eq k, ← ms.hπ₂_mul, ← ms.hπ₂_mul, ← LinearMap.sub_apply, ← map_sub]
    change (ms.S (ms.K₂ ⟨ms.S (ms.π₂ K_z X_loc u.1), _⟩) - D_op (ms.π₂ K_z X_loc u.1)) -
        ms.π₂ K_z X_loc (ms.S (ms.K₂ ⟨ms.S u.1, _⟩) - D_op u.1) = _
    rw [map_sub]
    have hrearr :
        (ms.S (ms.K₂ ⟨ms.S (ms.π₂ K_z X_loc u.1), ms.hS_dom _ (ms.hπ₂_dom K_z X_loc u.1 u.2)⟩) -
          D_op (ms.π₂ K_z X_loc u.1)) -
        (ms.π₂ K_z X_loc (ms.S (ms.K₂ ⟨ms.S u.1, ms.hS_dom u.1 u.2⟩)) -
          ms.π₂ K_z X_loc (D_op u.1)) =
        (ms.S (ms.K₂ ⟨ms.S (ms.π₂ K_z X_loc u.1), ms.hS_dom _ (ms.hπ₂_dom K_z X_loc u.1 u.2)⟩) -
          ms.π₂ K_z X_loc (ms.S (ms.K₂ ⟨ms.S u.1, ms.hS_dom u.1 u.2⟩))) -
        (D_op (ms.π₂ K_z X_loc u.1) - ms.π₂ K_z X_loc (D_op u.1)) := by abel
    rw [hrearr, hSK_comm, hD_comm, ← LinearMap.sub_apply, ← map_sub]
    congr 2
    have hSH : S_fin * (H12 + D_fin) * S_fin = H12 :=
      localSwapRightHalf_conj_sumHam_add_crossDiff spec.hr spec.p
    have hconj_invol : ∀ M : TwoCopyObs spec.d (2 * K_z + 1), S_fin * (S_fin * M * S_fin) * S_fin = M := by
      intro M
      calc S_fin * (S_fin * M * S_fin) * S_fin
          = (S_fin * S_fin) * M * (S_fin * S_fin) := by simp only [Matrix.mul_assoc]
        _ = M := by rw [hS2, Matrix.one_mul, Matrix.mul_one]
    have hconj_mul : ∀ A B : TwoCopyObs spec.d (2 * K_z + 1),
        (S_fin * A * S_fin) * (S_fin * B * S_fin) = S_fin * (A * B) * S_fin := by
      intro A B
      calc (S_fin * A * S_fin) * (S_fin * B * S_fin)
          = S_fin * A * (S_fin * S_fin) * B * S_fin := by simp only [Matrix.mul_assoc]
        _ = S_fin * (A * B) * S_fin := by rw [hS2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    have hSH' : S_fin * H12 * S_fin = H12 + D_fin := by
      conv_lhs => rw [← hSH]
      exact hconj_invol (H12 + D_fin)
    have hSXS : S_fin * X_sw_loc * S_fin = X_loc := by
      rw [← hS_X]; exact hconj_invol X_loc
    have hm1 : S_fin * (H12 * X_sw_loc) * S_fin = (H12 + D_fin) * X_loc := by
      rw [← hconj_mul H12 X_sw_loc, hSH', hSXS]
    have hm2 : S_fin * (X_sw_loc * H12) * S_fin = X_loc * (H12 + D_fin) := by
      rw [← hconj_mul X_sw_loc H12, hSH', hSXS]
    rw [Matrix.mul_sub, Matrix.sub_mul, hm1, hm2, Matrix.add_mul, Matrix.mul_add]
    abel
  -- Generic Stone/Schur uniqueness PRODUCES `c_shift` AFTER proving matching local commutators!
  have hstone := ms.hstone_twoCopy G hG_symm hG_comm
  have hbound := ms.hπ₂_bound (0 + spec.r) (localCrossDiff spec.d spec.r 0 spec.hr spec.p)
  let c_val : ℝ := Classical.choose hstone
  exact
    { H₂ := ms.H₂
      instNormed := ms.instNormed
      instInner := ms.instInner
      Dom₂ := ms.Dom₂
      Φ := ms.Φ
      hΦ_dom := ms.hΦ_dom
      hΦ_norm := ms.hΦ_norm
      K₂ := ms.K₂
      D_op := D_op
      S := ms.S
      hK₂_vac := ms.hK₂_vac
      M_D := Classical.choose hbound
      hMD_nn := (Classical.choose_spec hbound).1
      hD_bound := (Classical.choose_spec hbound).2
      hS_inv := ms.hS_inv
      hS_iso := ms.hS_iso
      hS_dom := ms.hS_dom
      hSDS := hSDS
      c_shift := c_val
      hconj := fun u => by
        have h := Classical.choose_spec hstone u
        change ms.S (ms.K₂ ⟨ms.S u.1, ms.hS_dom u.1 u.2⟩) - D_op u.1 =
          ms.K₂ u + (c_val : ℂ) • u.1 at h
        have h' := eq_add_of_sub_eq h
        rw [add_right_comm] at h'
        exact h'
      π₂ := ms.π₂
      hπ₂_dom := ms.hπ₂_dom
      hπ₂_mul := ms.hπ₂_mul
      hπ₂_adj := ms.hπ₂_adj
      hπ₂_state := ms.hπ₂_state
      hπ₂_Z := hπ₂_Z
      hcore := ms.hcore }

/-- **Generic Stone / Schur Equivalent-Generator Scalar-Shift Uniqueness on `SingleLineGNSDomain`:**
For an irreducible GNS representation `(H_line, Dom_line, K_line, π_line)` of a pure ground state `ω`,
any symmetric domain-to-ambient operator `G : Dom_line →ₗ[ℂ] H_line` that matches `[K_line, π_line ·]`
on ALL local observables differs from `K_line` by a real scalar `b : ℝ`! -/
def IrreducibleLocalDynamicsUniqueness (spec : SpinChainSpec) (ω : InfiniteLineState spec.d)
    (gns : SingleLineGNSDomain spec ω) : Prop :=
  ∀ (G : gns.Dom_line →ₗ[ℂ] gns.H_line),
    (∀ u v : gns.Dom_line, inner ℂ (u : gns.H_line) (G v) = inner ℂ (G u) (v : gns.H_line)) →
    (∀ (a : ℤ) (len : ℕ) (P : LocalObs spec.d len) (u : gns.Dom_line),
      G ⟨gns.π_line a len P u.1, gns.hπ_dom a len P u.1 u.2⟩ - gns.π_line a len P (G u) =
        gns.K_line ⟨gns.π_line a len P u.1, gns.hπ_dom a len P u.1 u.2⟩ -
          gns.π_line a len P (gns.K_line u)) →
    ∃ b : ℝ, ∀ u : gns.Dom_line, G u = gns.K_line u + (b : ℂ) • (u : gns.H_line)

/-- **Matsui Half-Chain Split + Local Relabeling Data for Ring Insertion
(NO `b`, NO `hU_gen`, NO `hU_left`, NO `hU_right` assumed!):**
Provides ONLY the unitary `U : RingInsertAmbient ≃ₗᵢ[ℂ] H_line` from Matsui's half-chain split +
ring insertion preserving `Dom` and matching the local commutators `[U B U⁻¹, π_line P] = [K_line, π_line P]`
(where `[B, π_rev Y] = π_rev ([H₁₂, Y])` is already proved unconditionally in `ringInsertBOp_comm_revRep`).
BOTH `b` and `hU_gen` are then derived via `IrreducibleLocalDynamicsUniqueness`, and BOTH Eq. (14)
marginals (`AdmissibleEta η_rev`) are derived in `ringInsertion_derived_properties` with ZERO marginal
hypotheses! -/
structure MatsuiRingInsertionSplitData (spec : SpinChainSpec) (ω : InfiniteLineState spec.d)
    (gns : SingleLineGNSDomain spec ω)
    (m n : ℕ) (hrm : spec.r < m) (hn1 : 1 ≤ n) (hn : 16 * (m + 1) ^ 2 ≤ n)
    (g : OnSiteSymmetry spec) where
  U : RingInsertAmbient gns.H_line spec.d n ≃ₗᵢ[ℂ] gns.H_line
  hU_dom : ∀ f : RingInsertAmbient gns.H_line spec.d n,
    f ∈ ringInsertDomSubmodule spec ω gns n ↔ U f ∈ gns.Dom_line
  hU_local_comm : ∀ (a : ℤ) (len : ℕ) (P : LocalObs spec.d len) (u : gns.Dom_line),
    let G (w : gns.Dom_line) : gns.H_line :=
      U (ringInsertBOp spec ω gns m n hrm hn1 (by nlinarith) g
        ⟨U.symm w.1, (hU_dom (U.symm w.1)).mpr (by simp [w.2])⟩)
    G ⟨gns.π_line a len P u.1, gns.hπ_dom a len P u.1 u.2⟩ - gns.π_line a len P (G u) =
      gns.K_line ⟨gns.π_line a len P u.1, gns.hπ_dom a len P u.1 u.2⟩ -
        gns.π_line a len P (gns.K_line u)

/-- **Derivation of `RingInsertionEquiv` from `MatsuiRingInsertionSplitData` +
`IrreducibleLocalDynamicsUniqueness`:**
**PROVES** symmetry of `G := U ∘ B_op ∘ U⁻¹`, applies `IrreducibleLocalDynamicsUniqueness` to
**PRODUCE** `b : ℝ` and **PROVE** `hU_gen`! -/
noncomputable def ringInsertionEquiv_of_matsui_relabeling_and_stone (spec : SpinChainSpec)
    (ω : InfiniteLineState spec.d) (gns : SingleLineGNSDomain spec ω)
    (hstone : IrreducibleLocalDynamicsUniqueness spec ω gns)
    (m n : ℕ) (hrm : spec.r < m) (hn1 : 1 ≤ n) (hn : 16 * (m + 1) ^ 2 ≤ n)
    (g : OnSiteSymmetry spec)
    (ms : MatsuiRingInsertionSplitData spec ω gns m n hrm hn1 hn g) :
    RingInsertionEquiv spec ω gns m n hrm hn1 hn g := by
  let hoff : 0 + (m + (2 * m + 1) + m) ≤ n := by nlinarith
  let Uinv_dom : ∀ w : gns.Dom_line, ms.U.symm w.1 ∈ ringInsertDomSubmodule spec ω gns n :=
    fun w => (ms.hU_dom (ms.U.symm w.1)).mpr (by simp [w.2])
  let G : gns.Dom_line →ₗ[ℂ] gns.H_line :=
    { toFun := fun w => ms.U (ringInsertBOp spec ω gns m n hrm hn1 hoff g ⟨ms.U.symm w.1, Uinv_dom w⟩)
      map_add' := fun u v => by
        have hsub : (⟨ms.U.symm (u + v).1, Uinv_dom (u + v)⟩ : ringInsertDomSubmodule spec ω gns n) =
            ⟨ms.U.symm u.1, Uinv_dom u⟩ + ⟨ms.U.symm v.1, Uinv_dom v⟩ :=
          Subtype.ext (ms.U.symm.map_add u.1 v.1)
        change ms.U (ringInsertBOp spec ω gns m n hrm hn1 hoff g ⟨ms.U.symm (u + v).1, Uinv_dom (u + v)⟩) = _
        rw [hsub, map_add, ms.U.map_add]
      map_smul' := fun c u => by
        have hsub : (⟨ms.U.symm (c • u).1, Uinv_dom (c • u)⟩ : ringInsertDomSubmodule spec ω gns n) =
            c • ⟨ms.U.symm u.1, Uinv_dom u⟩ :=
          Subtype.ext (ms.U.symm.map_smul c u.1)
        change ms.U (ringInsertBOp spec ω gns m n hrm hn1 hoff g ⟨ms.U.symm (c • u).1, Uinv_dom (c • u)⟩) = _
        rw [hsub, map_smul, ms.U.map_smul, RingHom.id_apply] }
  have hG_symm : ∀ u v : gns.Dom_line, inner ℂ (u : gns.H_line) (G v) = inner ℂ (G u) (v : gns.H_line) := by
    intro u v
    change inner ℂ u.1 (ms.U (ringInsertBOp spec ω gns m n hrm hn1 hoff g ⟨ms.U.symm v.1, Uinv_dom v⟩)) =
      inner ℂ (ms.U (ringInsertBOp spec ω gns m n hrm hn1 hoff g ⟨ms.U.symm u.1, Uinv_dom u⟩)) v.1
    have h1 : inner ℂ u.1 (ms.U (ringInsertBOp spec ω gns m n hrm hn1 hoff g ⟨ms.U.symm v.1, Uinv_dom v⟩)) =
        inner ℂ (ms.U.symm u.1) (ringInsertBOp spec ω gns m n hrm hn1 hoff g ⟨ms.U.symm v.1, Uinv_dom v⟩) := by
      rw [← ms.U.inner_map_map (ms.U.symm u.1), LinearIsometryEquiv.apply_symm_apply]
    have h2 : inner ℂ (ms.U (ringInsertBOp spec ω gns m n hrm hn1 hoff g ⟨ms.U.symm u.1, Uinv_dom u⟩)) v.1 =
        inner ℂ (ringInsertBOp spec ω gns m n hrm hn1 hoff g ⟨ms.U.symm u.1, Uinv_dom u⟩) (ms.U.symm v.1) := by
      rw [← ms.U.inner_map_map _ (ms.U.symm v.1), LinearIsometryEquiv.apply_symm_apply]
    rw [h1, h2]
    exact ringInsertBOp_symm spec ω gns m n hrm hn1 hoff g ⟨ms.U.symm u.1, Uinv_dom u⟩ ⟨ms.U.symm v.1, Uinv_dom v⟩
  have hb_ex := hstone G hG_symm ms.hU_local_comm
  let b_val : ℝ := Classical.choose hb_ex
  exact
    { b := b_val
      U := ms.U
      hU_dom := ms.hU_dom
      hU_gen := fun u => by
        have h := Classical.choose_spec hb_ex ⟨ms.U u.1, (ms.hU_dom u.1).mp u.2⟩
        have hsub : (⟨ms.U.symm (ms.U u.1), Uinv_dom ⟨ms.U u.1, (ms.hU_dom u.1).mp u.2⟩⟩ :
            ringInsertDomSubmodule spec ω gns n) = u :=
          Subtype.ext (ms.U.symm_apply_apply u.1)
        change ms.U (ringInsertBOp spec ω gns m n hrm hn1 hoff g
            ⟨ms.U.symm (ms.U u.1), Uinv_dom ⟨ms.U u.1, (ms.hU_dom u.1).mp u.2⟩⟩) =
          gns.K_line ⟨ms.U u.1, (ms.hU_dom u.1).mp u.2⟩ + (b_val : ℂ) • ms.U u.1 at h
        rwa [hsub] at h }

/-- **Narrowest Matsui-Split + Generic Stone-Uniqueness Input Structure for Section 7:**
ZERO generator shifts `c` or `b`, ZERO `hSDS`, ZERO `hconj`, ZERO `hπ₂_Z`, ZERO `hU_gen`,
ZERO `hU_left`/`hU_right` assumed — ALL of them are derived in pure Mathlib above! -/
structure Sec7MatsuiSplitAndStoneInput (spec : SpinChainSpec) where
  ground_state_face :
    ∀ (ω ω₁ ω₂ : InfiniteLineState spec.d),
      IsGroundState spec ω →
      ∀ t : ℝ, 0 < t → t < 1 →
      (∀ (a : ℤ) (m : ℕ) (A : LocalObs spec.d m),
        ω.eval a m A = (t : ℂ) * ω₁.eval a m A + ((1 - t : ℝ) : ℂ) * ω₂.eval a m A) →
      IsGroundState spec ω₁ ∧ IsGroundState spec ω₂
  two_copy_matsui_split :
    ∀ (ω : InfiniteLineState spec.d),
      IsGroundState spec ω → HasUniqueGroundState spec → IsPureLineState ω →
      0 < bulkGap spec ω →
      Nonempty (MatsuiTwoCopySwapSplitData spec ω)
  ring_insertion_matsui_split :
    ∀ (ω : InfiniteLineState spec.d),
      IsGroundState spec ω → HasUniqueGroundState spec → IsPureLineState ω →
      0 < bulkGap spec ω →
      ∃ gns : SingleLineGNSDomain spec ω,
        IrreducibleLocalDynamicsUniqueness spec ω gns ∧
        ∀ (m : ℕ) (hrm : spec.r < m) (n : ℕ) (hn1 : 1 ≤ n) (hn : 16 * (m + 1) ^ 2 ≤ n)
          (g : OnSiteSymmetry spec),
          Nonempty (MatsuiRingInsertionSplitData spec ω gns m n hrm hn1 hn g)

/-- **Pure-Mathlib Reduction `Sec7MatsuiSplitAndStoneInput → Sec7GNSAndMatsuiInput`:** -/
theorem sec7GNSAndMatsuiInput_of_split_and_stone (spec : SpinChainSpec)
    (h : Sec7MatsuiSplitAndStoneInput spec) : Sec7GNSAndMatsuiInput spec :=
  { ground_state_face := h.ground_state_face
    two_copy_swap_core := fun ω hω huniq hpure hbg =>
      let ⟨ms⟩ := h.two_copy_matsui_split ω hω huniq hpure hbg
      ⟨twoCopySwapCoreData_of_matsui_swap_and_stone spec ω ms⟩
    ring_insertion_gns := fun ω hω huniq hpure hbg =>
      let ⟨gns, hstone, hsplit⟩ := h.ring_insertion_matsui_split ω hω huniq hpure hbg
      ⟨gns, fun m hrm n hn1 hn g =>
        let ⟨ms⟩ := hsplit m hrm n hn1 hn g
        ⟨ringInsertionEquiv_of_matsui_relabeling_and_stone spec ω gns hstone m n hrm hn1 hn g ms⟩⟩ }

/-- **Complete 7/7 Assembly of `UniformRCFRealization canonicalRCFEncoders rcf` from
Matsui Half-Chain Split + Local Relabeling + Generic Irreducible Generator Uniqueness
(Conditional Intermediate Result):** -/
theorem canonical_realization_of_matsui_split_and_stone (rcf : RCFDecider)
    (h : ∀ spec : SpinChainSpec, Sec7MatsuiSplitAndStoneInput spec) :
    UniformRCFRealization canonicalRCFEncoders rcf :=
  canonical_realization_of_sec7_external_inputs rcf
    (fun spec => sec7GNSAndMatsuiInput_of_split_and_stone spec (h spec))

end UniqueGroundState1DSpectralGap
