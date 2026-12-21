-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import UniqueGroundState1DSpectralGap.Proofs.Sec5_SeamFreeAlignment
public import UniqueGroundState1DSpectralGap.Proofs.Sec5_UnroundedToRounded

@[expose] public section

namespace UniqueGroundState1DSpectralGap

open scoped BigOperators Matrix ComplexOrder

/-! ## Section 5 Complete End-to-End Pure-Mathlib Chain (TeX 950–1030)

Connects `Sec5_SeamFreeAlignment` and `Sec5_UnroundedToRounded` end-to-end in **100% pure Mathlib**
(zero external axioms, zero sorries) from Li–Zou's published (90) + VI.1 (156) inputs directly
into ALL FOUR inequalities of `LiZouDisentanglingInput.truncated_periodic_circuits`:

1. **Operator-norm chain from `spec.p` (`doubledInteraction_opNorm_bound`,
   `computedUnroundedEdgeMatrix_opNorm_bound`, `vacuumFreeEdge_computedUnrounded_opNorm_bound`):**
   From `((M_p : ℂ) • 1 ± spec.p).PosSemidef` (`0 ≤ M_p`), derives:
   - `(((2 * M_p : ℝ) : ℂ) • 1 ± doubledInteraction spec).PosSemidef`,
   - `(((4 * (circ.b : ℝ) * M_p : ℝ) : ℂ) • 1 ± computedUnroundedEdgeMatrix spec circ).PosSemidef`,
   - `(((12 * (circ.b : ℝ) * M_p : ℝ) : ℂ) • 1 ± vacuumFreeEdge hD (computedUnroundedEdgeMatrix spec circ)).PosSemidef`
     (via `vacuumFreeEdge_opNorm_le_three_mul`), giving `M₀ = 12 * b * M_p = O(s)` directly from `spec.p`.
2. **Actual `K_win` compression & spectral/defect lower bounds
   (`block_compression_gap_and_defect_bounds`):**
   For `J := alignedWindowPad hdDbl w0 hw` on `L = b * Lblocks` doubled sites and any Hermitian
   `K_L` killing `|0^L⟩` with microscopic defect bound `K_L ≥ κ N_L^{micro}` and ring gap bound
   `K_L ≥ g₁ (1 - |0^L⟩⟨0^L|)`, proves on `K_win := K_L.submatrix J J`:
   - `K_win σ |0^m⟩ = 0`,
   - `((microDefectOp hdDbl L).submatrix J J - windowDefectOp hD m).PosSemidef`,
   - `(1 - microVacProj hdDbl L).submatrix J J = windowNonVacProj hD m`,
   - `((1 - θ) * g₁) ⟨ψ, R_m ψ⟩ + (θ * κ) ⟨ψ, N_m ψ⟩ ≤ ⟨ψ, K_win ψ⟩` for all `θ ∈ (0, 1)`.
3. **End-to-End Theorem (`sec5_truncated_periodic_circuit_of_lizou_90_156` &
   `sec5_truncated_periodic_circuit_of_lizou_90_156_dyadic`):**
   Chains Parts 1 & 2, `Sec5_SeamFreeAlignment.seamFree_window_compression_4m10`,
   `Sec5_UnroundedToRounded.eq13_compression_of_per_term_truncation`,
   `Sec5_UnroundedToRounded.vacuumFreeEdge_opNorm_le_three_mul`, and
   `Sec5_UnroundedToRounded.round_unrounded_circuit_of_eq13` into ONE theorem producing an actual
   algebraic `PeriodicCircuit spec` satisfying ALL FOUR inequalities of
   `LiZouDisentanglingInput.truncated_periodic_circuits`! -/

/-! ### Part 0: Small `PosSemidef` and Unitary Matrix Helpers -/

private theorem posSemidef_real_smul_e2e {ι : Type*} [Fintype ι]
    {M : Matrix ι ι ℂ} (hM : M.PosSemidef) {r : ℝ} (hr : 0 ≤ r) :
    ((r : ℂ) • M).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec] at hM ⊢
  refine ⟨?_, fun ψ => ?_⟩
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
      hM.1.eq]
  · rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    have hq := hM.2 ψ
    rw [Complex.le_def] at hq ⊢
    simp only [Complex.zero_re, Complex.zero_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero] at hq ⊢
    exact ⟨mul_nonneg hr hq.1, by rw [← hq.2, mul_zero]⟩

private theorem posSemidef_real_smul_one_e2e {ι : Type*} [Fintype ι] [DecidableEq ι]
    {r : ℝ} (hr : 0 ≤ r) :
    ((r : ℂ) • (1 : Matrix ι ι ℂ)).PosSemidef :=
  posSemidef_real_smul_e2e Matrix.PosSemidef.one hr

private theorem posSemidef_sum_e2e {α ι : Type*} [Fintype ι]
    (s : Finset α) (f : α → Matrix ι ι ℂ) (hf : ∀ x ∈ s, (f x).PosSemidef) :
    (∑ x ∈ s, f x).PosSemidef := by
  classical
  induction s using Finset.induction with
  | empty => simpa using Matrix.PosSemidef.zero
  | insert x s hx ih =>
    rw [Finset.sum_insert hx]
    exact (hf x (Finset.mem_insert_self x s)).add
      (ih (fun y hy => hf y (Finset.mem_insert_of_mem hy)))

private theorem posSemidef_diagonal_nonneg_e2e {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : ι → ℝ) (hd : ∀ σ, 0 ≤ d σ) :
    (Matrix.diagonal (fun σ : ι => (d σ : ℂ))).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun ψ => ?_⟩
  · ext σ τ
    simp only [Matrix.conjTranspose_apply, Matrix.diagonal_apply]
    by_cases h : σ = τ
    · subst h; simp
    · have h' : τ ≠ σ := Ne.symm h
      simp [h, h']
  · have hdot : star ψ ⬝ᵥ (Matrix.diagonal (fun σ : ι => (d σ : ℂ)) *ᵥ ψ) =
        ((∑ σ : ι, d σ * ‖ψ σ‖ ^ 2 : ℝ) : ℂ) := by
      simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply, Complex.ofReal_sum]
      refine Finset.sum_congr rfl (fun σ _ => ?_)
      simp only [Complex.ofReal_mul]
      have hmul : star (ψ σ) * ((d σ : ℂ) * ψ σ) = (d σ : ℂ) * (star (ψ σ) * ψ σ) := by ring
      rw [hmul, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow]
    rw [hdot, Complex.le_def]
    exact ⟨Finset.sum_nonneg (fun σ _ => mul_nonneg (hd σ) (sq_nonneg _)), rfl⟩

private theorem posSemidef_conj_by_unitary_e2e {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U M : Matrix ι ι ℂ} (hM : M.PosSemidef) :
    (U * M * Uᴴ).PosSemidef := by
  have heq : U * M * Uᴴ = (Uᴴ)ᴴ * M * Uᴴ := by rw [Matrix.conjTranspose_conjTranspose]
  rw [heq]
  exact hM.conjTranspose_mul_mul_same Uᴴ

private theorem ringGateLayer_unitary_e2e {dDbl n : ℕ} {hn : 0 < n}
    (L : RingGateLayer dDbl n hn) :
    L.unitary * L.unitaryᴴ = 1 ∧ L.unitaryᴴ * L.unitary = 1 := by
  unfold RingGateLayer.unitary
  suffices ∀ ms : List (LocalObs dDbl n),
      (∀ M ∈ ms, M * Mᴴ = 1 ∧ Mᴴ * M = 1) →
      ms.prod * ms.prodᴴ = 1 ∧ ms.prodᴴ * ms.prod = 1 from
    this _ (fun M hM => by
      obtain ⟨g, _, rfl⟩ := List.mem_map.mp hM
      exact g.mat_unitary hn)
  intro ms
  induction ms with
  | nil => intro _; simp
  | cons M tl ih =>
    intro hu
    have hM := hu M (List.mem_cons_self ..)
    have htl := ih (fun N hN => hu N (List.mem_cons_of_mem M hN))
    simp only [List.prod_cons, Matrix.conjTranspose_mul]
    constructor
    · calc M * tl.prod * (tl.prodᴴ * Mᴴ)
          = M * (tl.prod * tl.prodᴴ) * Mᴴ := by simp [Matrix.mul_assoc]
        _ = M * 1 * Mᴴ := by rw [htl.1]
        _ = 1 := by rw [Matrix.mul_one, hM.1]
    · calc tl.prodᴴ * Mᴴ * (M * tl.prod)
          = tl.prodᴴ * (Mᴴ * M) * tl.prod := by simp [Matrix.mul_assoc]
        _ = tl.prodᴴ * 1 * tl.prod := by rw [hM.2]
        _ = 1 := by rw [Matrix.mul_one, htl.2]

theorem ringCircuitUnitary_unitary {dDbl n : ℕ} {hn : 0 < n}
    (layers : List (RingGateLayer dDbl n hn)) :
    ringCircuitUnitary layers * (ringCircuitUnitary layers)ᴴ = 1 ∧
    (ringCircuitUnitary layers)ᴴ * ringCircuitUnitary layers = 1 := by
  unfold ringCircuitUnitary
  suffices ∀ (ls : List (RingGateLayer dDbl n hn)) (acc : LocalObs dDbl n),
      acc * accᴴ = 1 ∧ accᴴ * acc = 1 →
      let R := ls.foldl (fun a L => L.unitary * a) acc
      R * Rᴴ = 1 ∧ Rᴴ * R = 1 from
    this layers 1 ⟨by simp, by simp⟩
  intro ls
  induction ls with
  | nil => intro acc hacc; exact hacc
  | cons L tl ih =>
    intro acc hacc
    simp only [List.foldl_cons]
    have hL := ringGateLayer_unitary_e2e L
    refine ih (L.unitary * acc) ⟨?_, ?_⟩
    · rw [Matrix.conjTranspose_mul]
      calc L.unitary * acc * (accᴴ * L.unitaryᴴ)
          = L.unitary * (acc * accᴴ) * L.unitaryᴴ := by simp [Matrix.mul_assoc]
        _ = L.unitary * 1 * L.unitaryᴴ := by rw [hacc.1]
        _ = 1 := by rw [Matrix.mul_one, hL.1]
    · rw [Matrix.conjTranspose_mul]
      calc accᴴ * L.unitaryᴴ * (L.unitary * acc)
          = accᴴ * (L.unitaryᴴ * L.unitary) * acc := by simp [Matrix.mul_assoc]
        _ = accᴴ * 1 * acc := by rw [hL.2]
        _ = 1 := by rw [Matrix.mul_one, hacc.2]

theorem unroundedCircuitUnitaryOnRing_unitary {spec : SpinChainSpec}
    (circ : UnroundedPeriodicCircuit spec) (n : ℕ) (hn : 0 < n) (hpn : circ.period ∣ n) :
    unroundedCircuitUnitaryOnRing circ n hn * (unroundedCircuitUnitaryOnRing circ n hn)ᴴ = 1 ∧
    (unroundedCircuitUnitaryOnRing circ n hn)ᴴ * unroundedCircuitUnitaryOnRing circ n hn = 1 := by
  rw [← circ.toRingGateLayers_unitary_eq n hn hpn]
  exact ringCircuitUnitary_unitary (circ.toRingGateLayers n hn hpn)

/-! ### Part 1: Operator-Norm Chain `spec.p` → `doubledInteraction` → `computedUnroundedEdgeMatrix` → `vacuumFreeEdge` -/

/-- **Part 1a (`doubledInteraction_opNorm_bound`):**
If `‖spec.p‖ ≤ M_p` (as `PosSemidef` matrices `M_p • 1 ± spec.p ≥ 0`), then the doubled
microscopic interaction `p_dbl = p ⊗ 1 + 1 ⊗ p̄` satisfies `‖p_dbl‖ ≤ 2 * M_p`! -/
theorem doubledInteraction_opNorm_bound (spec : SpinChainSpec) {M_p : ℝ} (_hMp : 0 ≤ M_p)
    (hp_up : ((M_p : ℂ) • (1 : LocalObs spec.d spec.r) - spec.p).PosSemidef)
    (hp_lo : ((M_p : ℂ) • (1 : LocalObs spec.d spec.r) + spec.p).PosSemidef) :
    (((2 * M_p : ℝ) : ℂ) • (1 : LocalObs (spec.d * spec.d) spec.r) - doubledInteraction spec).PosSemidef ∧
    (((2 * M_p : ℝ) : ℂ) • (1 : LocalObs (spec.d * spec.d) spec.r) + doubledInteraction spec).PosSemidef := by
  let eDbl : (Fin spec.r → Fin (spec.d * spec.d)) ≃
      (Fin spec.r → Fin spec.d) × (Fin spec.r → Fin spec.d) :=
    { toFun := fun σ => (fun j => (doubledSiteEquiv spec.d (σ j)).1,
                         fun j => (doubledSiteEquiv spec.d (σ j)).2)
      invFun := fun p j => (doubledSiteEquiv spec.d).symm (p.1 j, p.2 j)
      left_inv := fun σ => by funext j; simp
      right_inv := fun p => by apply Prod.ext <;> funext j <;> simp }
  let tensorLeft (A : LocalObs spec.d spec.r) : LocalObs (spec.d * spec.d) spec.r :=
    fun σ τ => if (eDbl σ).2 = (eDbl τ).2 then A (eDbl σ).1 (eDbl τ).1 else 0
  let tensorRightConj (A : LocalObs spec.d spec.r) : LocalObs (spec.d * spec.d) spec.r :=
    fun σ τ => if (eDbl σ).1 = (eDbl τ).1 then star (A (eDbl σ).2 (eDbl τ).2) else 0
  have hLeft_psd : ∀ {A : LocalObs spec.d spec.r}, A.PosSemidef → (tensorLeft A).PosSemidef := by
    intro A hA
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun ψ => ?_⟩
    · ext σ τ
      change star (tensorLeft A τ σ) = tensorLeft A σ τ
      dsimp only [tensorLeft]
      split_ifs with h1 h2 h2
      · have hE := congrFun (congrFun hA.isHermitian.eq (eDbl σ).1) (eDbl τ).1
        simpa [Matrix.conjTranspose_apply] using hE
      · exact absurd h1.symm h2
      · exact absurd h2.symm h1
      · simp
    · have hdot : star ψ ⬝ᵥ (tensorLeft A *ᵥ ψ) =
          ∑ σ₂ : Fin spec.r → Fin spec.d,
            star (fun σ₁ => ψ (eDbl.symm (σ₁, σ₂))) ⬝ᵥ
              (A *ᵥ (fun σ₁ => ψ (eDbl.symm (σ₁, σ₂)))) := by
        simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
        rw [← eDbl.symm.sum_comp, Fintype.sum_prod_type_right]
        refine Finset.sum_congr rfl (fun σ₂ _ => Finset.sum_congr rfl (fun σ₁ _ => ?_))
        rw [← eDbl.symm.sum_comp, Fintype.sum_prod_type_right, Finset.sum_eq_single σ₂]
        · refine Finset.sum_congr rfl (fun τ₁ _ => ?_)
          simp [tensorLeft]
        · intro τ₂ _ hτ₂
          refine Finset.sum_eq_zero (fun τ₁ _ => ?_)
          simp [tensorLeft, Ne.symm hτ₂]
        · intro h; exact absurd (Finset.mem_univ σ₂) h
      rw [hdot]
      exact Finset.sum_nonneg (fun σ₂ _ => (Matrix.posSemidef_iff_dotProduct_mulVec.mp hA).2 _)
  have hRight_psd : ∀ {A : LocalObs spec.d spec.r}, A.PosSemidef → (tensorRightConj A).PosSemidef := by
    intro A hA
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun ψ => ?_⟩
    · ext σ τ
      change star (tensorRightConj A τ σ) = tensorRightConj A σ τ
      dsimp only [tensorRightConj]
      split_ifs with h1 h2 h2
      · rw [star_star]
        have hE := congrFun (congrFun hA.isHermitian.eq (eDbl τ).2) (eDbl σ).2
        simpa [Matrix.conjTranspose_apply] using hE.symm
      · exact absurd h1.symm h2
      · exact absurd h2.symm h1
      · simp
    · have hdot : star ψ ⬝ᵥ (tensorRightConj A *ᵥ ψ) =
          ∑ σ₁ : Fin spec.r → Fin spec.d,
            star (star (fun σ₂ => star (ψ (eDbl.symm (σ₁, σ₂)))) ⬝ᵥ
              (A *ᵥ (fun σ₂ => star (ψ (eDbl.symm (σ₁, σ₂)))))) := by
        simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum, star_sum, star_mul,
          star_star]
        rw [← eDbl.symm.sum_comp, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl (fun σ₁ _ => Finset.sum_congr rfl (fun σ₂ _ => ?_))
        rw [← eDbl.symm.sum_comp, Fintype.sum_prod_type, Finset.sum_eq_single σ₁]
        · refine Finset.sum_congr rfl (fun τ₂ _ => ?_)
          simp only [tensorRightConj, Equiv.apply_symm_apply, ↓reduceIte]
          ring
        · intro τ₁ _ hτ₁
          refine Finset.sum_eq_zero (fun τ₂ _ => ?_)
          simp [tensorRightConj, Ne.symm hτ₁]
        · intro h; exact absurd (Finset.mem_univ σ₁) h
      rw [hdot]
      refine Finset.sum_nonneg (fun σ₁ _ => ?_)
      have hq := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hA).2 (fun σ₂ => star (ψ (eDbl.symm (σ₁, σ₂))))
      rw [Complex.le_def] at hq ⊢
      simp only [Complex.zero_re, Complex.zero_im, Complex.star_def, Complex.conj_re,
        Complex.conj_im] at hq ⊢
      exact ⟨hq.1, by linarith [hq.2]⟩
  have hsplit_sub :
      (((2 * M_p : ℝ) : ℂ) • (1 : LocalObs (spec.d * spec.d) spec.r) - doubledInteraction spec) =
      tensorLeft ((M_p : ℂ) • 1 - spec.p) + tensorRightConj ((M_p : ℂ) • 1 - spec.p) := by
    ext σ τ
    rw [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    dsimp only [tensorLeft, tensorRightConj, doubledInteraction]
    by_cases hστ : σ = τ
    · subst hστ
      simp only [Matrix.one_apply_eq, mul_one, ↓reduceIte, Matrix.sub_apply, Matrix.smul_apply,
        smul_eq_mul, star_sub, Complex.star_def, Complex.conj_ofReal,
        Complex.ofReal_mul, Complex.ofReal_ofNat, eDbl, Equiv.coe_fn_mk]
      ring
    · have hne : (eDbl σ).1 ≠ (eDbl τ).1 ∨ (eDbl σ).2 ≠ (eDbl τ).2 := by
        by_contra hc; push Not at hc
        exact hστ (eDbl.injective (Prod.ext hc.1 hc.2))
      rw [Matrix.one_apply_ne hστ, mul_zero, zero_sub]
      rcases hne with h1 | h2
      · have h1' : (fun j => (doubledSiteEquiv spec.d (σ j)).1) ≠ (fun j => (doubledSiteEquiv spec.d (τ j)).1) := h1
        by_cases h2' : (eDbl σ).2 = (eDbl τ).2
        · have h2'' : (fun j => (doubledSiteEquiv spec.d (σ j)).2) = (fun j => (doubledSiteEquiv spec.d (τ j)).2) := h2'
          simp only [h1', h2'', ↓reduceIte, Matrix.sub_apply, Matrix.smul_apply,
            Matrix.one_apply_ne h1', smul_eq_mul, mul_zero, zero_sub, add_zero, eDbl, Equiv.coe_fn_mk]
        · have h2'' : (fun j => (doubledSiteEquiv spec.d (σ j)).2) ≠ (fun j => (doubledSiteEquiv spec.d (τ j)).2) := h2'
          simp [h1, h1', h2', h2'']
      · have h2' : (fun j => (doubledSiteEquiv spec.d (σ j)).2) ≠ (fun j => (doubledSiteEquiv spec.d (τ j)).2) := h2
        by_cases h1' : (eDbl σ).1 = (eDbl τ).1
        · have h1'' : (fun j => (doubledSiteEquiv spec.d (σ j)).1) = (fun j => (doubledSiteEquiv spec.d (τ j)).1) := h1'
          simp only [h1'', h2', ↓reduceIte, Matrix.sub_apply, Matrix.smul_apply,
            Matrix.one_apply_ne h2', smul_eq_mul, mul_zero, zero_sub, zero_add, star_neg, eDbl, Equiv.coe_fn_mk]
        · have h1'' : (fun j => (doubledSiteEquiv spec.d (σ j)).1) ≠ (fun j => (doubledSiteEquiv spec.d (τ j)).1) := h1'
          simp [h1', h1'', h2, h2']
  have hsplit_add :
      (((2 * M_p : ℝ) : ℂ) • (1 : LocalObs (spec.d * spec.d) spec.r) + doubledInteraction spec) =
      tensorLeft ((M_p : ℂ) • 1 + spec.p) + tensorRightConj ((M_p : ℂ) • 1 + spec.p) := by
    ext σ τ
    rw [Matrix.add_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    dsimp only [tensorLeft, tensorRightConj, doubledInteraction]
    by_cases hστ : σ = τ
    · subst hστ
      simp only [Matrix.one_apply_eq, mul_one, ↓reduceIte, Matrix.add_apply, Matrix.smul_apply,
        smul_eq_mul, star_add, Complex.star_def, Complex.conj_ofReal,
        Complex.ofReal_mul, Complex.ofReal_ofNat, eDbl, Equiv.coe_fn_mk]
      ring
    · have hne : (eDbl σ).1 ≠ (eDbl τ).1 ∨ (eDbl σ).2 ≠ (eDbl τ).2 := by
        by_contra hc; push Not at hc
        exact hστ (eDbl.injective (Prod.ext hc.1 hc.2))
      rw [Matrix.one_apply_ne hστ, mul_zero, zero_add]
      rcases hne with h1 | h2
      · have h1' : (fun j => (doubledSiteEquiv spec.d (σ j)).1) ≠ (fun j => (doubledSiteEquiv spec.d (τ j)).1) := h1
        by_cases h2' : (eDbl σ).2 = (eDbl τ).2
        · have h2'' : (fun j => (doubledSiteEquiv spec.d (σ j)).2) = (fun j => (doubledSiteEquiv spec.d (τ j)).2) := h2'
          simp only [h1', h2'', ↓reduceIte, Matrix.add_apply, Matrix.smul_apply,
            Matrix.one_apply_ne h1', smul_eq_mul, mul_zero, zero_add, add_zero, eDbl, Equiv.coe_fn_mk]
        · have h2'' : (fun j => (doubledSiteEquiv spec.d (σ j)).2) ≠ (fun j => (doubledSiteEquiv spec.d (τ j)).2) := h2'
          simp [h1, h1', h2', h2'']
      · have h2' : (fun j => (doubledSiteEquiv spec.d (σ j)).2) ≠ (fun j => (doubledSiteEquiv spec.d (τ j)).2) := h2
        by_cases h1' : (eDbl σ).1 = (eDbl τ).1
        · have h1'' : (fun j => (doubledSiteEquiv spec.d (σ j)).1) = (fun j => (doubledSiteEquiv spec.d (τ j)).1) := h1'
          simp only [h1'', h2', ↓reduceIte, Matrix.add_apply, Matrix.smul_apply,
            Matrix.one_apply_ne h2', smul_eq_mul, mul_zero, zero_add, eDbl, Equiv.coe_fn_mk]
        · have h1'' : (fun j => (doubledSiteEquiv spec.d (σ j)).1) ≠ (fun j => (doubledSiteEquiv spec.d (τ j)).1) := h1'
          simp [h1', h1'', h2, h2']
  exact ⟨hsplit_sub ▸ (hLeft_psd hp_up).add (hRight_psd hp_up),
         hsplit_add ▸ (hLeft_psd hp_lo).add (hRight_psd hp_lo)⟩

private theorem embedOnRing_one_e2e {d r n : ℕ} (hn : 0 < n) (x : Fin n) :
    embedOnRing hn x (1 : LocalObs d r) = (1 : LocalObs d n) := by
  ext σ τ
  unfold embedOnRing
  by_cases hστ : σ = τ
  · subst hστ; simp
  · rw [Matrix.one_apply_ne hστ]
    split_ifs with hout
    · obtain ⟨k, hk⟩ := Function.ne_iff.mp hστ
      have hex : ∃ j : Fin r, ringSite n hn x j.val = k := by
        by_contra hno; push Not at hno
        exact hk (hout k hno)
      obtain ⟨j, rfl⟩ := hex
      have hne : (fun j' : Fin r => σ (ringSite n hn x j'.val)) ≠
          (fun j' : Fin r => τ (ringSite n hn x j'.val)) := fun heq => hk (congrFun heq j)
      exact Matrix.one_apply_ne hne
    · rfl

private theorem embedOnRing_sub_e2e {d r n : ℕ} (hn : 0 < n) (x : Fin n)
    (A B : LocalObs d r) :
    embedOnRing hn x (A - B) = embedOnRing hn x A - embedOnRing hn x B := by
  ext σ τ; simp only [embedOnRing, Matrix.sub_apply]; split_ifs <;> simp

private theorem embedOnRing_add_e2e {d r n : ℕ} (hn : 0 < n) (x : Fin n)
    (A B : LocalObs d r) :
    embedOnRing hn x (A + B) = embedOnRing hn x A + embedOnRing hn x B := by
  ext σ τ; simp only [embedOnRing, Matrix.add_apply]; split_ifs <;> simp

private theorem embedOnRing_smul_e2e {d r n : ℕ} (hn : 0 < n) (x : Fin n)
    (c : ℂ) (A : LocalObs d r) :
    embedOnRing hn x (c • A) = c • embedOnRing hn x A := by
  ext σ τ; simp only [embedOnRing, Matrix.smul_apply, smul_eq_mul]; split_ifs <;> simp

/-- **Part 1b (`computedUnroundedEdgeMatrix_opNorm_bound`):**
From `((M_p : ℂ) • 1 ± spec.p).PosSemidef` (`0 ≤ M_p`), the unrounded centered two-block edge
matrix `a₀ = computedUnroundedEdgeMatrix spec circ` is Hermitian, satisfies `⟨00|a₀|00⟩ = 0`
(`a₀ (fun _ => ⟨0, hD⟩) (fun _ => ⟨0, hD⟩) = 0`), and satisfies
`(((4 * (circ.b : ℝ) * M_p : ℝ) : ℂ) • 1 ± a₀).PosSemidef`! -/
theorem computedUnroundedEdgeMatrix_opNorm_bound (spec : SpinChainSpec)
    (circ : UnroundedPeriodicCircuit spec) {M_p : ℝ} (hMp : 0 ≤ M_p)
    (hp_up : ((M_p : ℂ) • (1 : LocalObs spec.d spec.r) - spec.p).PosSemidef)
    (hp_lo : ((M_p : ℂ) • (1 : LocalObs spec.d spec.r) + spec.p).PosSemidef) :
    let hD := block_dim_pos (b := circ.b) spec.hd
    let a₀ := computedUnroundedEdgeMatrix spec circ
    a₀.IsHermitian ∧
    a₀ (fun _ => ⟨0, hD⟩) (fun _ => ⟨0, hD⟩) = 0 ∧
    ((((4 * (circ.b : ℝ) * M_p : ℝ) : ℂ) • (1 : LocalObs ((spec.d * spec.d) ^ circ.b) 2) - a₀).PosSemidef ∧
     (((4 * (circ.b : ℝ) * M_p : ℝ) : ℂ) • (1 : LocalObs ((spec.d * spec.d) ^ circ.b) 2) + a₀).PosSemidef) := by
  intro hD a₀
  let dDbl := spec.d * spec.d
  let D := dDbl ^ circ.b
  let h3b : 0 < 3 * circ.b := three_mul_b_pos_unrounded circ
  let S := (circ.layers.map (·.maxGateLen)).sum
  let U := unroundedCircuitUnitaryOnRing circ (3 * circ.b) h3b
  have hU_unit := unroundedCircuitUnitaryOnRing_unitary circ (3 * circ.b) h3b
    (dvd_trans circ.hb_dvd ⟨3, by ring⟩)
  obtain ⟨hdbl_up, hdbl_lo⟩ := doubledInteraction_opNorm_bound spec hMp hp_up hp_lo
  have hr_lt_3b : spec.r < 3 * circ.b := by have := circ.hb_support; omega
  let term (x : Fin circ.b) : LocalObs dDbl (3 * circ.b) :=
    U * embedOnRing h3b ⟨(S + x.val) % (3 * circ.b), Nat.mod_lt _ h3b⟩ (doubledInteraction spec) * Uᴴ
  have hterm_bound : ∀ x : Fin circ.b,
      (((2 * M_p : ℝ) : ℂ) • (1 : LocalObs dDbl (3 * circ.b)) - term x).PosSemidef ∧
      (((2 * M_p : ℝ) : ℂ) • (1 : LocalObs dDbl (3 * circ.b)) + term x).PosSemidef := by
    intro x
    let pos : Fin (3 * circ.b) := ⟨(S + x.val) % (3 * circ.b), Nat.mod_lt _ h3b⟩
    have hemb_up : (((2 * M_p : ℝ) : ℂ) • (1 : LocalObs dDbl (3 * circ.b)) -
        embedOnRing h3b pos (doubledInteraction spec)).PosSemidef := by
      have h := embedOnRing_posSemidef h3b hr_lt_3b pos hdbl_up
      rwa [embedOnRing_sub_e2e, embedOnRing_smul_e2e, embedOnRing_one_e2e] at h
    have hemb_lo : (((2 * M_p : ℝ) : ℂ) • (1 : LocalObs dDbl (3 * circ.b)) +
        embedOnRing h3b pos (doubledInteraction spec)).PosSemidef := by
      have h := embedOnRing_posSemidef h3b hr_lt_3b pos hdbl_lo
      rwa [embedOnRing_add_e2e, embedOnRing_smul_e2e, embedOnRing_one_e2e] at h
    constructor
    · have h := posSemidef_conj_by_unitary_e2e (U := U) hemb_up
      have heq : U * (((2 * M_p : ℝ) : ℂ) • (1 : LocalObs dDbl (3 * circ.b)) -
          embedOnRing h3b pos (doubledInteraction spec)) * Uᴴ =
          ((2 * M_p : ℝ) : ℂ) • (1 : LocalObs dDbl (3 * circ.b)) - term x := by
        rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hU_unit.1]
      rwa [heq] at h
    · have h := posSemidef_conj_by_unitary_e2e (U := U) hemb_lo
      have heq : U * (((2 * M_p : ℝ) : ℂ) • (1 : LocalObs dDbl (3 * circ.b)) +
          embedOnRing h3b pos (doubledInteraction spec)) * Uᴴ =
          ((2 * M_p : ℝ) : ℂ) • (1 : LocalObs dDbl (3 * circ.b)) + term x := by
        rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hU_unit.1]
      rwa [heq] at h
  let raw3b : LocalObs dDbl (3 * circ.b) := ∑ x : Fin circ.b, term x
  have hraw3b_up : (((2 * (circ.b : ℝ) * M_p : ℝ) : ℂ) • (1 : LocalObs dDbl (3 * circ.b)) - raw3b).PosSemidef := by
    have heq : (((2 * (circ.b : ℝ) * M_p : ℝ) : ℂ) • (1 : LocalObs dDbl (3 * circ.b)) - raw3b) =
        ∑ x : Fin circ.b, (((2 * M_p : ℝ) : ℂ) • (1 : LocalObs dDbl (3 * circ.b)) - term x) := by
      dsimp only [raw3b]
      ext σ τ
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul,
        Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_natCast]
      ring
    rw [heq]; exact posSemidef_sum_e2e Finset.univ _ (fun x _ => (hterm_bound x).1)
  have hraw3b_lo : (((2 * (circ.b : ℝ) * M_p : ℝ) : ℂ) • (1 : LocalObs dDbl (3 * circ.b)) + raw3b).PosSemidef := by
    have heq : (((2 * (circ.b : ℝ) * M_p : ℝ) : ℂ) • (1 : LocalObs dDbl (3 * circ.b)) + raw3b) =
        ∑ x : Fin circ.b, (((2 * M_p : ℝ) : ℂ) • (1 : LocalObs dDbl (3 * circ.b)) + term x) := by
      dsimp only [raw3b]
      ext σ τ
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul,
        Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_natCast]
      ring
    rw [heq]; exact posSemidef_sum_e2e Finset.univ _ (fun x _ => (hterm_bound x).2)
  let padTo3b (σ : Fin 2 → Fin D) : Fin (3 * circ.b) → Fin dDbl :=
    fun k =>
      if hk : k.val < 2 * circ.b then blockedConfigEquiv dDbl circ.b 2 σ ⟨k.val, hk⟩
      else ⟨0, Nat.mul_pos (Nat.lt_of_lt_of_le (Nat.succ_pos 1) spec.hd)
        (Nat.lt_of_lt_of_le (Nat.succ_pos 1) spec.hd)⟩
  have hpad_inj : Function.Injective padTo3b := by
    intro σ τ h
    apply (blockedConfigEquiv dDbl circ.b 2).injective
    funext k
    have hk3 : k.val < 3 * circ.b := by have := k.isLt; omega
    have hval := congrFun h ⟨k.val, hk3⟩
    simpa [padTo3b, k.isLt] using hval
  have hsub1 : (1 : LocalObs dDbl (3 * circ.b)).submatrix padTo3b padTo3b = (1 : LocalObs D 2) := by
    ext σ τ; simp [Matrix.submatrix_apply, Matrix.one_apply, hpad_inj.eq_iff]
  let rawEdge : LocalObs D 2 := raw3b.submatrix padTo3b padTo3b
  have hraw_up : (((2 * (circ.b : ℝ) * M_p : ℝ) : ℂ) • (1 : LocalObs D 2) - rawEdge).PosSemidef := by
    have h := hraw3b_up.submatrix padTo3b
    simpa [rawEdge, Matrix.submatrix_sub, Matrix.submatrix_smul, hsub1] using h
  have hraw_lo : (((2 * (circ.b : ℝ) * M_p : ℝ) : ℂ) • (1 : LocalObs D 2) + rawEdge).PosSemidef := by
    have h := hraw3b_lo.submatrix padTo3b
    simpa [rawEdge, Matrix.submatrix_add, Matrix.submatrix_smul, hsub1] using h
  -- Bound `e00 = rawEdge vac2 vac2` via `hraw_up` and `hraw_lo` on `Pi.single vac2 1`!
  let vac2 : Fin 2 → Fin D := fun _ => ⟨0, hD⟩
  let e_vac : (Fin 2 → Fin D) → ℂ := Pi.single vac2 1
  have hv_dot : star e_vac ⬝ᵥ e_vac = 1 := by simp [e_vac, dotProduct, Pi.single_apply]
  have hv_mat : star e_vac ⬝ᵥ (rawEdge *ᵥ e_vac) = rawEdge vac2 vac2 := by
    simp [e_vac, dotProduct, Matrix.mulVec, Pi.single_apply]
  have hq1 := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hraw_up).2 e_vac
  have hq2 := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hraw_lo).2 e_vac
  rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul,
    hv_dot, hv_mat, smul_eq_mul, mul_one, Complex.le_def] at hq1
  rw [Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul,
    hv_dot, hv_mat, smul_eq_mul, mul_one, Complex.le_def] at hq2
  simp only [Complex.zero_re, Complex.zero_im, Complex.sub_re, Complex.sub_im,
    Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, zero_sub, zero_add] at hq1 hq2
  have he00_im : (rawEdge vac2 vac2).im = 0 := by linarith [hq1.2, hq2.2]
  have he00_real : rawEdge vac2 vac2 = ((rawEdge vac2 vac2).re : ℂ) := by
    apply Complex.ext
    · rfl
    · simpa using he00_im
  have ha₀_eq : a₀ = rawEdge - rawEdge vac2 vac2 • (1 : LocalObs D 2) := rfl
  have ha₀_00 : a₀ vac2 vac2 = 0 := by
    rw [ha₀_eq]; change rawEdge vac2 vac2 - rawEdge vac2 vac2 * 1 = 0; ring
  have ha₀_up : (((4 * (circ.b : ℝ) * M_p : ℝ) : ℂ) • (1 : LocalObs D 2) - a₀).PosSemidef := by
    have hcomb : (((4 * (circ.b : ℝ) * M_p : ℝ) : ℂ) • (1 : LocalObs D 2) - a₀) =
        (((2 * (circ.b : ℝ) * M_p : ℝ) : ℂ) • 1 - rawEdge) +
        (((2 * (circ.b : ℝ) * M_p + (rawEdge vac2 vac2).re : ℝ) : ℂ) • 1) := by
      conv_lhs => rw [ha₀_eq, he00_real]
      ext σ τ
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
        Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_add]
      ring
    rw [hcomb]
    exact hraw_up.add (posSemidef_real_smul_one_e2e (by linarith [hq2.1]))
  have ha₀_lo : (((4 * (circ.b : ℝ) * M_p : ℝ) : ℂ) • (1 : LocalObs D 2) + a₀).PosSemidef := by
    have hcomb : (((4 * (circ.b : ℝ) * M_p : ℝ) : ℂ) • (1 : LocalObs D 2) + a₀) =
        (((2 * (circ.b : ℝ) * M_p : ℝ) : ℂ) • 1 + rawEdge) +
        (((2 * (circ.b : ℝ) * M_p - (rawEdge vac2 vac2).re : ℝ) : ℂ) • 1) := by
      conv_lhs => rw [ha₀_eq, he00_real]
      ext σ τ
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
        Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_sub]
      ring
    rw [hcomb]
    exact hraw_lo.add (posSemidef_real_smul_one_e2e (by linarith [hq1.1]))
  have ha₀_herm : a₀.IsHermitian := by
    have h1H : (((4 * (circ.b : ℝ) * M_p : ℝ) : ℂ) • (1 : LocalObs D 2)).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
        Complex.star_def, Complex.conj_ofReal]
    have h := ha₀_lo.isHermitian.sub h1H
    have heq : (((4 * (circ.b : ℝ) * M_p : ℝ) : ℂ) • (1 : LocalObs D 2) + a₀) -
        ((4 * (circ.b : ℝ) * M_p : ℝ) : ℂ) • 1 = a₀ := by abel
    rwa [heq] at h
  exact ⟨ha₀_herm, ha₀_00, ha₀_up, ha₀_lo⟩

/-- **Part 1c (`vacuumFreeEdge_computedUnrounded_opNorm_bound`):**
Combining `computedUnroundedEdgeMatrix_opNorm_bound` (`4 * b * M_p`) with
`Sec5_UnroundedToRounded.vacuumFreeEdge_opNorm_le_three_mul` (`‖j₀‖ ≤ 3 ‖a₀‖`) gives the
exact `O(s)` bound `‖j₀‖ ≤ 12 * circ.b * M_p` directly from `spec.p`! -/
theorem vacuumFreeEdge_computedUnrounded_opNorm_bound (spec : SpinChainSpec)
    (circ : UnroundedPeriodicCircuit spec) {M_p : ℝ} (hMp : 0 ≤ M_p)
    (hp_up : ((M_p : ℂ) • (1 : LocalObs spec.d spec.r) - spec.p).PosSemidef)
    (hp_lo : ((M_p : ℂ) • (1 : LocalObs spec.d spec.r) + spec.p).PosSemidef) :
    let hD := block_dim_pos (b := circ.b) spec.hd
    let j₀ := vacuumFreeEdge hD (computedUnroundedEdgeMatrix spec circ)
    (((12 * (circ.b : ℝ) * M_p : ℝ) : ℂ) • (1 : LocalObs ((spec.d * spec.d) ^ circ.b) 2) - j₀).PosSemidef ∧
    (((12 * (circ.b : ℝ) * M_p : ℝ) : ℂ) • (1 : LocalObs ((spec.d * spec.d) ^ circ.b) 2) + j₀).PosSemidef := by
  intro hD j₀
  obtain ⟨ha₀_herm, ha₀_00, ha₀_up, ha₀_lo⟩ :=
    computedUnroundedEdgeMatrix_opNorm_bound spec circ hMp hp_up hp_lo
  have h3 := vacuumFreeEdge_opNorm_le_three_mul hD ha₀_herm ha₀_00 (by positivity) ha₀_up ha₀_lo
  have h12 : (3 * (4 * (circ.b : ℝ) * M_p) : ℝ) = 12 * (circ.b : ℝ) * M_p := by ring
  simpa [j₀, h12] using h3

/-! ### Part 2: Actual `K_win` Compression & Spectral/Defect Lower Bounds -/

/-- Microscopic defect number operator `N_L^{micro}` on `L` sites of local dimension `dDbl`:
diagonal matrix counting sites `k : Fin L` where `σ k ≠ ⟨0, hdDbl⟩`. -/
-- `microDefectOp`, `microVacProj` are defined in `Defs/ExternalInputs.lean`.

private theorem finFunctionFinEquiv_symm_zero_e2e {d b : ℕ} (hd : 0 < d) :
    (finFunctionFinEquiv (m := d) (n := b)).symm ⟨0, Nat.pow_pos hd⟩ = fun _ => ⟨0, hd⟩ := by
  apply finFunctionFinEquiv.injective
  rw [Equiv.apply_symm_apply]
  apply Fin.ext
  rw [finFunctionFinEquiv_apply]; simp

/-- Compressing `1 - microVacProj` by `alignedWindowPad` equals `windowNonVacProj` identically. -/
theorem one_sub_microVacProj_submatrix_alignedWindowPad {dDbl b Lblocks m : ℕ}
    (hdDbl : 0 < dDbl) (w0 : ℕ) (hw : w0 + m ≤ Lblocks) :
    let hD : 0 < dDbl ^ b := Nat.pow_pos hdDbl
    let J := alignedWindowPad (dDbl := dDbl) (b := b) (Lblocks := Lblocks) (m := m) hdDbl w0 hw
    ((1 : LocalObs dDbl (b * Lblocks)) - microVacProj hdDbl (b * Lblocks)).submatrix J J =
      windowNonVacProj hD m := by
  intro hD J
  have hJ_inj := alignedWindowPad_injective (dDbl := dDbl) (b := b) (Lblocks := Lblocks) (m := m) hdDbl w0 hw
  have hJ_vac := alignedWindowPad_vac (dDbl := dDbl) (b := b) (Lblocks := Lblocks) (m := m) hdDbl w0 hw
  ext σ τ
  rw [Matrix.submatrix_apply, Matrix.sub_apply, Matrix.one_apply]
  dsimp only [microVacProj, windowNonVacProj]
  by_cases hστ : σ = τ
  · subst hστ
    by_cases h0 : σ = fun _ => ⟨0, hD⟩
    · subst h0
      have hJv : J (fun _ => ⟨0, hD⟩) = fun _ => ⟨0, hdDbl⟩ := hJ_vac
      simp [hJv]
    · have hJv : J σ ≠ fun _ => ⟨0, hdDbl⟩ := fun heq => h0 (hJ_inj (heq.trans hJ_vac.symm))
      simp [h0, hJv]
  · have hJne : J σ ≠ J τ := fun heq => hστ (hJ_inj heq)
    have hnot : ¬ (J σ = (fun _ => ⟨0, hdDbl⟩) ∧ J τ = (fun _ => ⟨0, hdDbl⟩)) :=
      fun ⟨h1, h2⟩ => hJne (h1.trans h2.symm)
    simp [hστ, hJne, hnot]

/-- Every excited coarse-grained block in `σ : Fin m → Fin (dDbl ^ b)` contributes at least one
excited microscopic site in `alignedWindowPad ... σ`, so
`((microDefectOp hdDbl (b * Lblocks)).submatrix J J - windowDefectOp hD m).PosSemidef`! -/
theorem microDefectOp_submatrix_ge_windowDefectOp {dDbl b Lblocks m : ℕ}
    (hdDbl : 0 < dDbl) (w0 : ℕ) (hw : w0 + m ≤ Lblocks) :
    let hD : 0 < dDbl ^ b := Nat.pow_pos hdDbl
    let J := alignedWindowPad (dDbl := dDbl) (b := b) (Lblocks := Lblocks) (m := m) hdDbl w0 hw
    ((microDefectOp hdDbl (b * Lblocks)).submatrix J J - windowDefectOp hD m).PosSemidef := by
  intro hD J
  have hJ_inj := alignedWindowPad_injective (dDbl := dDbl) (b := b) (Lblocks := Lblocks) (m := m) hdDbl w0 hw
  have hcard_le : ∀ σ : Fin m → Fin (dDbl ^ b),
      (Finset.univ.filter (fun i : Fin m => σ i ≠ ⟨0, hD⟩)).card ≤
      (Finset.univ.filter (fun k : Fin (b * Lblocks) => J σ k ≠ ⟨0, hdDbl⟩)).card := by
    intro σ
    by_cases hpos : 0 < b * Lblocks
    · have hex_sub : ∀ i : Fin m, σ i ≠ ⟨0, hD⟩ →
          ∃ r : Fin b, (finFunctionFinEquiv (m := dDbl) (n := b)).symm (σ i) r ≠ ⟨0, hdDbl⟩ := by
        intro i hi
        by_contra hall; push Not at hall
        apply hi
        apply (finFunctionFinEquiv (m := dDbl) (n := b)).symm.injective
        rw [finFunctionFinEquiv_symm_zero_e2e hdDbl]
        funext r; exact hall r
      let kOf (i : Fin m) (r : Fin b) : Fin (b * Lblocks) :=
        ⟨w0 * b + (finProdFinEquiv (i, r)).val, by
          have h1 : (finProdFinEquiv (i, r)).val < m * b := (finProdFinEquiv (i, r)).isLt
          have h2 : (w0 + m) * b ≤ Lblocks * b := Nat.mul_le_mul_right b hw
          rw [Nat.add_mul] at h2
          rw [Nat.mul_comm b Lblocks]; omega⟩
      have hJ_kOf : ∀ (i : Fin m) (r : Fin b),
          J σ (kOf i r) = (finFunctionFinEquiv (m := dDbl) (n := b)).symm (σ i) r := by
        intro i r
        dsimp only [J, alignedWindowPad, kOf]
        have hcond : w0 * b ≤ w0 * b + (finProdFinEquiv (i, r)).val ∧
            w0 * b + (finProdFinEquiv (i, r)).val < (w0 + m) * b := by
          have h1 := (finProdFinEquiv (i, r)).isLt
          rw [Nat.add_mul]; omega
        split_ifs
        have hfin : (⟨w0 * b + (finProdFinEquiv (i, r)).val - w0 * b, by
            have h1 := (finProdFinEquiv (i, r)).isLt; omega⟩ : Fin (m * b)) =
            finProdFinEquiv (i, r) := Fin.ext (by dsimp; omega)
        rw [hfin]
        simp [blockedConfigEquiv]
      let f : Fin m → Fin (b * Lblocks) := fun i =>
        if hi : σ i ≠ ⟨0, hD⟩ then kOf i (Classical.choose (hex_sub i hi))
        else ⟨0, hpos⟩
      refine Finset.card_le_card_of_injOn f ?_ ?_
      · intro i hi
        have hne : σ i ≠ ⟨0, hD⟩ := (Finset.mem_filter.mp hi).2
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
        dsimp only [f]
        split_ifs
        rw [hJ_kOf]; exact Classical.choose_spec (hex_sub i hne)
      · intro i₁ hi₁ i₂ hi₂ heq
        have h1 : σ i₁ ≠ ⟨0, hD⟩ := (Finset.mem_filter.mp hi₁).2
        have h2 : σ i₂ ≠ ⟨0, hD⟩ := (Finset.mem_filter.mp hi₂).2
        dsimp only [f] at heq
        split_ifs at heq
        have hval := congrArg Fin.val heq
        dsimp only [kOf] at hval
        have hprod : finProdFinEquiv (i₁, Classical.choose (hex_sub i₁ h1)) =
            finProdFinEquiv (i₂, Classical.choose (hex_sub i₂ h2)) := Fin.ext (by omega)
        exact (Prod.mk.inj (finProdFinEquiv.injective hprod)).1
    · have hempty : Finset.univ.filter (fun i : Fin m => σ i ≠ ⟨0, hD⟩) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro i _ hne
        have h0 : b = 0 ∨ Lblocks = 0 := Nat.mul_eq_zero.mp (by omega)
        rcases h0 with rfl | rfl
        · exact hne (Fin.ext (by
            have hlt : (σ i).val < 1 := by simpa [pow_zero] using (σ i).isLt
            dsimp; omega))
        · have hm0 : m = 0 := by omega
          exact Fin.elim0 (hm0 ▸ i)
      rw [hempty]; simp
  let d : (Fin m → Fin (dDbl ^ b)) → ℝ := fun σ =>
    ((Finset.univ.filter (fun k : Fin (b * Lblocks) => J σ k ≠ ⟨0, hdDbl⟩)).card : ℝ) -
    ((Finset.univ.filter (fun i : Fin m => σ i ≠ ⟨0, hD⟩)).card : ℝ)
  have heq : (microDefectOp hdDbl (b * Lblocks)).submatrix J J - windowDefectOp hD m =
      Matrix.diagonal (fun σ => (d σ : ℂ)) := by
    ext σ τ
    rw [Matrix.sub_apply, Matrix.submatrix_apply, Matrix.diagonal_apply]
    dsimp only [microDefectOp, windowDefectOp, d]
    by_cases h : σ = τ
    · subst h; simp [Complex.ofReal_sub, Complex.ofReal_natCast]
    · have hJne : J σ ≠ J τ := fun heq => h (hJ_inj heq)
      simp [h, hJne]
  rw [heq]
  exact posSemidef_diagonal_nonneg_e2e d (fun σ => sub_nonneg.mpr (Nat.cast_le.mpr (hcard_le σ)))

/-- **Part 2 (`block_compression_gap_and_defect_bounds`):**
For any `K_L` on `L = b * Lblocks` doubled sites killing `|0^L⟩` and satisfying the microscopic
defect bound `K_L ≥ κ N_L^{micro}` (`0 ≤ κ`) and ring gap bound `K_L ≥ g₁ (1 - |0^L⟩⟨0^L|)`,
its aligned-window compression `K_win := K_L.submatrix J J` satisfies:
1. `K_win σ |0^m⟩ = 0` for all `σ`;
2. `((microDefectOp hdDbl L).submatrix J J - windowDefectOp hD m).PosSemidef`;
3. `(1 - microVacProj hdDbl L).submatrix J J = windowNonVacProj hD m`;
4. For every `θ ∈ (0, 1)` and every `ψ` (with `ψ |0^m⟩ = 0`):
   `((1 - θ) * g₁) ⟨ψ, R_m ψ⟩ + (θ * κ) ⟨ψ, N_m ψ⟩ ≤ ⟨ψ, K_win ψ⟩`! -/
theorem block_compression_gap_and_defect_bounds {dDbl b Lblocks m : ℕ}
    (hdDbl : 0 < dDbl) (w0 : ℕ) (hw : w0 + m ≤ Lblocks)
    (K_L : LocalObs dDbl (b * Lblocks))
    (hKL_vac : ∀ σ, K_L σ (fun _ => ⟨0, hdDbl⟩) = 0)
    {κ g₁ : ℝ} (hκ : 0 ≤ κ)
    (hKL_def : (K_L - (κ : ℂ) • microDefectOp hdDbl (b * Lblocks)).PosSemidef)
    (hKL_gap : (K_L - (g₁ : ℂ) • ((1 : LocalObs dDbl (b * Lblocks)) - microVacProj hdDbl (b * Lblocks))).PosSemidef) :
    let hD : 0 < dDbl ^ b := Nat.pow_pos hdDbl
    let J := alignedWindowPad (dDbl := dDbl) (b := b) (Lblocks := Lblocks) (m := m) hdDbl w0 hw
    let K_win : LocalObs (dDbl ^ b) m := K_L.submatrix J J
    (∀ σ, K_win σ (fun _ => ⟨0, hD⟩) = 0) ∧
    ((microDefectOp hdDbl (b * Lblocks)).submatrix J J - windowDefectOp hD m).PosSemidef ∧
    (((1 : LocalObs dDbl (b * Lblocks)) - microVacProj hdDbl (b * Lblocks)).submatrix J J =
      windowNonVacProj hD m) ∧
    (∀ (θ : ℝ), 0 < θ → θ < 1 →
      ∀ (ψ : (Fin m → Fin (dDbl ^ b)) → ℂ),
        ψ (fun _ => ⟨0, hD⟩) = 0 →
        ((1 - θ) * g₁) * (star ψ ⬝ᵥ (windowNonVacProj hD m *ᵥ ψ)).re +
        (θ * κ) * (star ψ ⬝ᵥ (windowDefectOp hD m *ᵥ ψ)).re ≤
        (star ψ ⬝ᵥ (K_win *ᵥ ψ)).re) := by
  intro hD J K_win
  have hvac : ∀ σ, K_win σ (fun _ => ⟨0, hD⟩) = 0 := by
    intro σ
    dsimp only [K_win]
    rw [Matrix.submatrix_apply]
    dsimp only [J]
    rw [alignedWindowPad_vac hdDbl w0 hw]
    exact hKL_vac _
  have hdef_diff := microDefectOp_submatrix_ge_windowDefectOp (b := b) (Lblocks := Lblocks) (m := m) hdDbl w0 hw
  have hR_eq := one_sub_microVacProj_submatrix_alignedWindowPad (b := b) (Lblocks := Lblocks) (m := m) hdDbl w0 hw
  have hKwin_def : (K_win - (κ : ℂ) • windowDefectOp hD m).PosSemidef := by
    have hcomp := hKL_def.submatrix J
    have h1 : (K_win - (κ : ℂ) • (microDefectOp hdDbl (b * Lblocks)).submatrix J J).PosSemidef := by
      simpa [K_win, Matrix.submatrix_sub, Matrix.submatrix_smul] using hcomp
    have h2 : ((κ : ℂ) • ((microDefectOp hdDbl (b * Lblocks)).submatrix J J - windowDefectOp hD m)).PosSemidef :=
      posSemidef_real_smul_e2e hdef_diff hκ
    have heq : K_win - (κ : ℂ) • windowDefectOp hD m =
        (K_win - (κ : ℂ) • (microDefectOp hdDbl (b * Lblocks)).submatrix J J) +
        (κ : ℂ) • ((microDefectOp hdDbl (b * Lblocks)).submatrix J J - windowDefectOp hD m) := by
      rw [smul_sub]; abel
    rw [heq]; exact h1.add h2
  have hKwin_gap : (K_win - (g₁ : ℂ) • windowNonVacProj hD m).PosSemidef := by
    have hcomp := hKL_gap.submatrix J
    have heq : (K_L - (g₁ : ℂ) • ((1 : LocalObs dDbl (b * Lblocks)) - microVacProj hdDbl (b * Lblocks))).submatrix J J =
        K_win - (g₁ : ℂ) • windowNonVacProj hD m := by
      rw [← hR_eq]
      ext σ τ
      simp [K_win, J, Matrix.submatrix_apply, Matrix.sub_apply, Matrix.smul_apply]
    rwa [heq] at hcomp
  refine ⟨hvac, hdef_diff, hR_eq, ?_⟩
  intro θ hθ0 hθ1 ψ _
  have hq_gap := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hKwin_gap).2 ψ
  have hq_def := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hKwin_def).2 ψ
  rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
    Complex.le_def] at hq_gap hq_def
  simp only [Complex.zero_re, Complex.sub_re, Complex.re_ofReal_mul] at hq_gap hq_def
  have h1 : g₁ * (star ψ ⬝ᵥ (windowNonVacProj hD m *ᵥ ψ)).re ≤ (star ψ ⬝ᵥ (K_win *ᵥ ψ)).re := by
    linarith [hq_gap.1]
  have h2 : κ * (star ψ ⬝ᵥ (windowDefectOp hD m *ᵥ ψ)).re ≤ (star ψ ⬝ᵥ (K_win *ᵥ ψ)).re := by
    linarith [hq_def.1]
  have h3 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 1 - θ by linarith)
  have h4 := mul_le_mul_of_nonneg_left h2 (le_of_lt hθ0)
  linarith

/-! ### Part 3: End-to-End Theorem from Li–Zou (90) + VI.1 (156) to Algebraic `PeriodicCircuit` -/

/-- Helper: if `K_L = T_L * (∑ z, P z - c • 1) * T_Lᴴ` with `T_L * T_Lᴴ = 1` has zero vacuum
expectation (`K_L vac vac = 0`), then `K_L = ∑ z, (A z - A z vac vac • 1)` where
`A z = T_L * P z * T_Lᴴ`. -/
theorem centered_ring_ham_eq_sum_centered {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L : ℕ) (vac : ι) (T_L : Matrix ι ι ℂ) (hT : T_L * T_Lᴴ = 1)
    (P : Fin L → Matrix ι ι ℂ) (c : ℂ)
    (hvac : (T_L * ((∑ z : Fin L, P z) - c • (1 : Matrix ι ι ℂ)) * T_Lᴴ) vac vac = 0) :
    let A : Fin L → Matrix ι ι ℂ := fun z => T_L * P z * T_Lᴴ
    T_L * ((∑ z : Fin L, P z) - c • (1 : Matrix ι ι ℂ)) * T_Lᴴ =
      ∑ z : Fin L, (A z - A z vac vac • (1 : Matrix ι ι ℂ)) := by
  intro A
  have hexp : T_L * ((∑ z : Fin L, P z) - c • (1 : Matrix ι ι ℂ)) * T_Lᴴ =
      (∑ z : Fin L, A z) - c • (1 : Matrix ι ι ℂ) := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_sum, Finset.sum_mul,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hT]
  rw [hexp] at hvac ⊢
  have hc : c = ∑ z : Fin L, A z vac vac := by
    simp only [Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.one_apply_eq,
      smul_eq_mul, mul_one] at hvac
    exact (sub_eq_zero.mp hvac).symm
  rw [hc, Finset.sum_sub_distrib, Finset.sum_smul]

/-- **2-block seam-padding guarantee (`gate_arc_subset_twoBlockNeighborhood`):**
With `2 ≤ w0` and `w0 + m + 2 ≤ Lblocks`, any gate `g` of length `g.len ≤ b` intersecting the
1-block neighborhood `windowNeighborhood b Lblocks m w0 b = [(w0 - 1)*b, (w0 + m + 1)*b)` has its
ENTIRE support arc contained inside the 2-block neighborhood
`windowNeighborhood b Lblocks m w0 (2 * b) = [(w0 - 2)*b, (w0 + m + 2)*b)`.
Thus any exceptional seam gates supported strictly outside `[(w0 - 2)*b, (w0 + m + 2)*b)` have
ZERO overlap with all gates checked by `AgreesOnRegion` on `windowNeighborhood b Lblocks m w0 b`! -/
theorem gate_arc_subset_twoBlockNeighborhood {dDbl b Lblocks m w0 : ℕ}
    (hb : 1 ≤ b) (hw0_lo : 2 ≤ w0) (hw0_hi : w0 + m + 2 ≤ Lblocks)
    (g : RingGate dDbl (b * Lblocks)) (hglen : g.len ≤ b)
    (hhit :
      let hL : 0 < b * Lblocks := Nat.mul_pos (Nat.lt_of_lt_of_le Nat.zero_lt_one hb) (by omega)
      ¬ Disjoint (g.arc hL) (windowNeighborhood b Lblocks m w0 b)) :
    let hL : 0 < b * Lblocks := Nat.mul_pos (Nat.lt_of_lt_of_le Nat.zero_lt_one hb) (by omega)
    g.arc hL ⊆ windowNeighborhood b Lblocks m w0 (2 * b) := by
  intro hL
  rw [Finset.not_disjoint_iff] at hhit
  obtain ⟨u, huG, huN⟩ := hhit
  obtain ⟨i, rfl⟩ := (mem_ringArc_iff hL _ _ u).mp huG
  simp only [windowNeighborhood, Finset.mem_filter, Finset.mem_univ, true_and, ringSite] at huN
  intro v hv
  obtain ⟨j, rfl⟩ := (mem_ringArc_iff hL _ _ v).mp hv
  simp only [windowNeighborhood, Finset.mem_filter, Finset.mem_univ, true_and, ringSite]
  let L := b * Lblocks
  have hL_eq : Lblocks * b = L := Nat.mul_comm Lblocks b
  set a := (g.start % L + i.val) % L
  have ha_lo : w0 * b - b ≤ a := huN.1
  have ha_hi : a < (w0 + m) * b + b := huN.2
  have hL_ge : (w0 + m) * b + 2 * b ≤ L := by
    have h1 := Nat.mul_le_mul_right b hw0_hi
    rw [Nat.add_mul, hL_eq] at h1; exact h1
  have ha_ge_b : b ≤ a := by
    have h1 : 2 * b ≤ w0 * b := Nat.mul_le_mul_right b hw0_lo
    omega
  by_cases hij : i.val ≤ j.val
  · have hstep : (g.start % L + j.val) % L = (a + (j.val - i.val)) % L := by
      have : g.start % L + j.val = (g.start % L + i.val) + (j.val - i.val) := by omega
      rw [this, ← Nat.mod_add_mod]
    have hlt : a + (j.val - i.val) < L := by have := j.isLt; omega
    rw [hstep, Nat.mod_eq_of_lt hlt]
    have := j.isLt; constructor <;> omega
  · have hstep : (g.start % L + j.val) % L = a - (i.val - j.val) := by
      have h1 : ((g.start % L + j.val) % L + (i.val - j.val)) % L = a := by
        rw [Nat.mod_add_mod, show g.start % L + j.val + (i.val - j.val) = g.start % L + i.val by omega]
      set q := (g.start % L + j.val) % L
      have hqL : q < L := Nat.mod_lt _ hL
      have hd : i.val - j.val < b := by have := i.isLt; omega
      by_cases hwrap : q + (i.val - j.val) < L
      · rw [Nat.mod_eq_of_lt hwrap] at h1; omega
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h1; omega
    rw [hstep]
    have := i.isLt; constructor <;> omega

/-- **MAIN END-TO-END SECTION 5 THEOREM (`sec5_truncated_periodic_circuit_of_lizou_90_156`):**
Chains ALL FIVE pure-Mathlib components from Li–Zou (90) + VI.1 (156) directly into an actual
algebraic `PeriodicCircuit spec` satisfying ALL FOUR inequalities of
`LiZouDisentanglingInput.truncated_periodic_circuits` with `M₀ = 12 * circ₀.b * M_p` and
`δ_s = 2 * η * L` (`L = circ₀.b * (4 * m + 10)`):
1. `computedUnroundedEdgeMatrix_opNorm_bound` + `vacuumFreeEdge_opNorm_le_three_mul` (`‖j₀‖ ≤ 12 b M_p`);
2. `block_compression_gap_and_defect_bounds` (compressing `K_L` to `K_win` on `alignedWindowPad`);
3. `Sec5_SeamFreeAlignment.seamFree_window_compression_4m10` (`W_trunc = W_m(a₀)` on seam-free `V_layers`);
4. `Sec5_UnroundedToRounded.eq13_compression_of_per_term_truncation` (`‖W_m(a₀) - K_win‖ ≤ 2 η L`);
5. `Sec5_UnroundedToRounded.round_unrounded_circuit_of_eq13` (removing creation terms + Gram–Schmidt
   algebraic unitary rounding to `PeriodicCircuit spec` with arbitrary slack `t > 0`)! -/
theorem sec5_truncated_periodic_circuit_of_lizou_90_156 (spec : SpinChainSpec)
    {M_p : ℝ} (hMp : 0 ≤ M_p)
    (hp_up : ((M_p : ℂ) • (1 : LocalObs spec.d spec.r) - spec.p).PosSemidef)
    (hp_lo : ((M_p : ℂ) • (1 : LocalObs spec.d spec.r) + spec.p).PosSemidef)
    (circ₀ : UnroundedPeriodicCircuit spec)
    (m w0 : ℕ) (hm : 2 ≤ m) (hw0_lo : 1 ≤ w0) (hw0_hi : w0 + m + 1 ≤ 4 * m + 10)
    (V_layers : List (RingGateLayer (spec.d * spec.d) (circ₀.b * (4 * m + 10))
      (Nat.mul_pos (Nat.lt_of_lt_of_le Nat.zero_lt_one circ₀.hb_pos) (by omega))))
    (hlen : V_layers.length = circ₀.layers.length)
    (hagree : ∀ (ℓ : ℕ) (hℓV : ℓ < V_layers.length) (hℓc : ℓ < circ₀.layers.length),
      let hL : 0 < circ₀.b * (4 * m + 10) :=
        Nat.mul_pos (Nat.lt_of_lt_of_le Nat.zero_lt_one circ₀.hb_pos) (by omega)
      (V_layers[ℓ]).AgreesOnRegion
        ((circ₀.layers[ℓ]).toRingGateLayer hL circ₀.hPeriod (dvd_trans circ₀.hb_dvd ⟨4 * m + 10, rfl⟩))
        (windowNeighborhood circ₀.b (4 * m + 10) m w0 circ₀.b))
    (A : Fin (circ₀.b * (4 * m + 10)) → LocalObs (spec.d * spec.d) (circ₀.b * (4 * m + 10)))
    {η κ g₁ t : ℝ} (hη : 0 ≤ η) (hκ : 0 ≤ κ) (ht : 0 < t)
    (hper :
      let hL : 0 < circ₀.b * (4 * m + 10) :=
        Nat.mul_pos (Nat.lt_of_lt_of_le Nat.zero_lt_one circ₀.hb_pos) (by omega)
      let V := ringCircuitUnitary V_layers
      let B : Fin (circ₀.b * (4 * m + 10)) → LocalObs (spec.d * spec.d) (circ₀.b * (4 * m + 10)) :=
        fun z => V * embedOnRing hL z (doubledInteraction spec) * Vᴴ
      ∀ z : Fin (circ₀.b * (4 * m + 10)),
        ((η : ℂ) • (1 : LocalObs (spec.d * spec.d) (circ₀.b * (4 * m + 10))) - (A z - B z)).PosSemidef ∧
        ((η : ℂ) • (1 : LocalObs (spec.d * spec.d) (circ₀.b * (4 * m + 10))) + (A z - B z)).PosSemidef)
    (hKL_vac :
      let hdDbl : 0 < spec.d * spec.d := Nat.mul_pos (by have := spec.hd; omega) (by have := spec.hd; omega)
      let vac : Fin (circ₀.b * (4 * m + 10)) → Fin (spec.d * spec.d) := fun _ => ⟨0, hdDbl⟩
      let K_L : LocalObs (spec.d * spec.d) (circ₀.b * (4 * m + 10)) :=
        ∑ z : Fin (circ₀.b * (4 * m + 10)), (A z - A z vac vac • (1 : LocalObs (spec.d * spec.d) (circ₀.b * (4 * m + 10))))
      ∀ σ, K_L σ vac = 0)
    (hKL_def :
      let hdDbl : 0 < spec.d * spec.d := Nat.mul_pos (by have := spec.hd; omega) (by have := spec.hd; omega)
      let vac : Fin (circ₀.b * (4 * m + 10)) → Fin (spec.d * spec.d) := fun _ => ⟨0, hdDbl⟩
      let K_L : LocalObs (spec.d * spec.d) (circ₀.b * (4 * m + 10)) :=
        ∑ z : Fin (circ₀.b * (4 * m + 10)), (A z - A z vac vac • (1 : LocalObs (spec.d * spec.d) (circ₀.b * (4 * m + 10))))
      (K_L - (κ : ℂ) • microDefectOp hdDbl (circ₀.b * (4 * m + 10))).PosSemidef)
    (hKL_gap :
      let hdDbl : 0 < spec.d * spec.d := Nat.mul_pos (by have := spec.hd; omega) (by have := spec.hd; omega)
      let vac : Fin (circ₀.b * (4 * m + 10)) → Fin (spec.d * spec.d) := fun _ => ⟨0, hdDbl⟩
      let K_L : LocalObs (spec.d * spec.d) (circ₀.b * (4 * m + 10)) :=
        ∑ z : Fin (circ₀.b * (4 * m + 10)), (A z - A z vac vac • (1 : LocalObs (spec.d * spec.d) (circ₀.b * (4 * m + 10))))
      (K_L - (g₁ : ℂ) • ((1 : LocalObs (spec.d * spec.d) (circ₀.b * (4 * m + 10))) -
        microVacProj hdDbl (circ₀.b * (4 * m + 10)))).PosSemidef) :
    let L := circ₀.b * (4 * m + 10)
    let M₀ : ℝ := 12 * (circ₀.b : ℝ) * M_p
    let δ_s : ℝ := 2 * η * (L : ℝ)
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
  intro L M₀ δ_s
  let dDbl := spec.d * spec.d
  let hdDbl : 0 < dDbl := Nat.mul_pos (by have := spec.hd; omega) (by have := spec.hd; omega)
  let hD₀ : 0 < dDbl ^ circ₀.b := block_dim_pos (b := circ₀.b) spec.hd
  let hL : 0 < L := Nat.mul_pos (Nat.lt_of_lt_of_le Nat.zero_lt_one circ₀.hb_pos) (by omega)
  let vac : Fin L → Fin dDbl := fun _ => ⟨0, hdDbl⟩
  let J := alignedWindowPad (dDbl := dDbl) (b := circ₀.b) (Lblocks := 4 * m + 10) (m := m)
    hdDbl w0 (by omega)
  let V := ringCircuitUnitary V_layers
  let B : Fin L → LocalObs dDbl L := fun z => V * embedOnRing hL z (doubledInteraction spec) * Vᴴ
  let K_L : LocalObs dDbl L := ∑ z : Fin L, (A z - A z vac vac • (1 : LocalObs dDbl L))
  let B_L : LocalObs dDbl L := ∑ z : Fin L, (B z - B z vac vac • (1 : LocalObs dDbl L))
  let K_win : LocalObs (dDbl ^ circ₀.b) m := K_L.submatrix J J
  -- Step 1: `‖j₀‖ ≤ 12 * b * M_p = M₀`.
  obtain ⟨hj₀_up, hj₀_lo⟩ := vacuumFreeEdge_computedUnrounded_opNorm_bound spec circ₀ hMp hp_up hp_lo
  -- Step 2: `K_win` vacuum annihilation & spectral/defect lower bound.
  obtain ⟨hK_vac, _, _, hK_lower⟩ :=
    block_compression_gap_and_defect_bounds (dDbl := dDbl) (b := circ₀.b) (Lblocks := 4 * m + 10)
      (m := m) hdDbl w0 (by omega) K_L hKL_vac hκ hKL_def hKL_gap
  -- Step 3: Exact seam-free window compression `B_L.submatrix J J = windowOp hD₀ m hm a₀`.
  have hWtrunc_eq : B_L.submatrix J J = windowOp hD₀ m hm (computedUnroundedEdgeMatrix spec circ₀) :=
    seamFree_window_compression_4m10 circ₀ m w0 hm hw0_lo hw0_hi V_layers hlen hagree
  -- Step 4: Eq. (13) compression `((δ_s : ℂ) • 1 ± (W_m(a₀) - K_win)).PosSemidef`.
  have hJ_inj := alignedWindowPad_injective (dDbl := dDbl) (b := circ₀.b) (Lblocks := 4 * m + 10)
    (m := m) hdDbl w0 (by omega)
  have hEq13 := eq13_compression_of_per_term_truncation L vac J hJ_inj A B hη hper
  have hEq13_up : ((δ_s : ℂ) • (1 : LocalObs (dDbl ^ circ₀.b) m) -
      (windowOp hD₀ m hm (computedUnroundedEdgeMatrix spec circ₀) - K_win)).PosSemidef := by
    have h := hEq13.2
    have heq : (((2 * η * (L : ℝ) : ℝ) : ℂ) • (1 : LocalObs (dDbl ^ circ₀.b) m) +
        (K_win - B_L.submatrix J J)) =
        ((δ_s : ℂ) • (1 : LocalObs (dDbl ^ circ₀.b) m) -
        (windowOp hD₀ m hm (computedUnroundedEdgeMatrix spec circ₀) - K_win)) := by
      rw [hWtrunc_eq]; dsimp only [δ_s]; abel
    rwa [heq] at h
  have hEq13_lo : ((δ_s : ℂ) • (1 : LocalObs (dDbl ^ circ₀.b) m) +
      (windowOp hD₀ m hm (computedUnroundedEdgeMatrix spec circ₀) - K_win)).PosSemidef := by
    have h := hEq13.1
    have heq : (((2 * η * (L : ℝ) : ℝ) : ℂ) • (1 : LocalObs (dDbl ^ circ₀.b) m) -
        (K_win - B_L.submatrix J J)) =
        ((δ_s : ℂ) • (1 : LocalObs (dDbl ^ circ₀.b) m) +
        (windowOp hD₀ m hm (computedUnroundedEdgeMatrix spec circ₀) - K_win)) := by
      rw [hWtrunc_eq]; dsimp only [δ_s]; abel
    rwa [heq] at h
  -- Step 5: Remove creation terms + Gram–Schmidt algebraic unitary rounding!
  have hδ_nn : 0 ≤ δ_s := by dsimp only [δ_s]; positivity
  exact round_unrounded_circuit_of_eq13 spec circ₀ m hm hδ_nn ht K_win hK_vac
    hEq13_up hEq13_lo hj₀_up hj₀_lo hK_lower

/-- **Monotonicity / Dyadic-Scale Corollary (`sec5_truncated_periodic_circuit_of_lizou_90_156_dyadic`):**
Upgrades `M₀ = 12 * circ₀.b * M_p ≤ M_ub` (e.g. `C_M * s`) and `2 * η * L ≤ δ_ub`
(e.g. `2 * C₁ * L_est * exp(-c₁ * s)`) to match ALL FOUR inequalities of
`LiZouDisentanglingInput.truncated_periodic_circuits` verbatim! -/
theorem sec5_truncated_periodic_circuit_of_lizou_90_156_dyadic (spec : SpinChainSpec)
    {M_p : ℝ} (hMp : 0 ≤ M_p)
    (hp_up : ((M_p : ℂ) • (1 : LocalObs spec.d spec.r) - spec.p).PosSemidef)
    (hp_lo : ((M_p : ℂ) • (1 : LocalObs spec.d spec.r) + spec.p).PosSemidef)
    (circ₀ : UnroundedPeriodicCircuit spec)
    (m w0 : ℕ) (hm : 2 ≤ m) (hw0_lo : 1 ≤ w0) (hw0_hi : w0 + m + 1 ≤ 4 * m + 10)
    (V_layers : List (RingGateLayer (spec.d * spec.d) (circ₀.b * (4 * m + 10))
      (Nat.mul_pos (Nat.lt_of_lt_of_le Nat.zero_lt_one circ₀.hb_pos) (by omega))))
    (hlen : V_layers.length = circ₀.layers.length)
    (hagree : ∀ (ℓ : ℕ) (hℓV : ℓ < V_layers.length) (hℓc : ℓ < circ₀.layers.length),
      let hL : 0 < circ₀.b * (4 * m + 10) :=
        Nat.mul_pos (Nat.lt_of_lt_of_le Nat.zero_lt_one circ₀.hb_pos) (by omega)
      (V_layers[ℓ]).AgreesOnRegion
        ((circ₀.layers[ℓ]).toRingGateLayer hL circ₀.hPeriod (dvd_trans circ₀.hb_dvd ⟨4 * m + 10, rfl⟩))
        (windowNeighborhood circ₀.b (4 * m + 10) m w0 circ₀.b))
    (A : Fin (circ₀.b * (4 * m + 10)) → LocalObs (spec.d * spec.d) (circ₀.b * (4 * m + 10)))
    {η κ g₁ t M_ub δ_ub : ℝ} (hη : 0 ≤ η) (hκ : 0 ≤ κ) (ht : 0 < t)
    (hM_ub : 12 * (circ₀.b : ℝ) * M_p ≤ M_ub)
    (hδ_ub : 2 * η * ((circ₀.b * (4 * m + 10) : ℕ) : ℝ) ≤ δ_ub)
    (hper :
      let hL : 0 < circ₀.b * (4 * m + 10) :=
        Nat.mul_pos (Nat.lt_of_lt_of_le Nat.zero_lt_one circ₀.hb_pos) (by omega)
      let V := ringCircuitUnitary V_layers
      let B : Fin (circ₀.b * (4 * m + 10)) → LocalObs (spec.d * spec.d) (circ₀.b * (4 * m + 10)) :=
        fun z => V * embedOnRing hL z (doubledInteraction spec) * Vᴴ
      ∀ z : Fin (circ₀.b * (4 * m + 10)),
        ((η : ℂ) • (1 : LocalObs (spec.d * spec.d) (circ₀.b * (4 * m + 10))) - (A z - B z)).PosSemidef ∧
        ((η : ℂ) • (1 : LocalObs (spec.d * spec.d) (circ₀.b * (4 * m + 10))) + (A z - B z)).PosSemidef)
    (hKL_vac :
      let hdDbl : 0 < spec.d * spec.d := Nat.mul_pos (by have := spec.hd; omega) (by have := spec.hd; omega)
      let vac : Fin (circ₀.b * (4 * m + 10)) → Fin (spec.d * spec.d) := fun _ => ⟨0, hdDbl⟩
      let K_L : LocalObs (spec.d * spec.d) (circ₀.b * (4 * m + 10)) :=
        ∑ z : Fin (circ₀.b * (4 * m + 10)), (A z - A z vac vac • (1 : LocalObs (spec.d * spec.d) (circ₀.b * (4 * m + 10))))
      ∀ σ, K_L σ vac = 0)
    (hKL_def :
      let hdDbl : 0 < spec.d * spec.d := Nat.mul_pos (by have := spec.hd; omega) (by have := spec.hd; omega)
      let vac : Fin (circ₀.b * (4 * m + 10)) → Fin (spec.d * spec.d) := fun _ => ⟨0, hdDbl⟩
      let K_L : LocalObs (spec.d * spec.d) (circ₀.b * (4 * m + 10)) :=
        ∑ z : Fin (circ₀.b * (4 * m + 10)), (A z - A z vac vac • (1 : LocalObs (spec.d * spec.d) (circ₀.b * (4 * m + 10))))
      (K_L - (κ : ℂ) • microDefectOp hdDbl (circ₀.b * (4 * m + 10))).PosSemidef)
    (hKL_gap :
      let hdDbl : 0 < spec.d * spec.d := Nat.mul_pos (by have := spec.hd; omega) (by have := spec.hd; omega)
      let vac : Fin (circ₀.b * (4 * m + 10)) → Fin (spec.d * spec.d) := fun _ => ⟨0, hdDbl⟩
      let K_L : LocalObs (spec.d * spec.d) (circ₀.b * (4 * m + 10)) :=
        ∑ z : Fin (circ₀.b * (4 * m + 10)), (A z - A z vac vac • (1 : LocalObs (spec.d * spec.d) (circ₀.b * (4 * m + 10))))
      (K_L - (g₁ : ℂ) • ((1 : LocalObs (spec.d * spec.d) (circ₀.b * (4 * m + 10))) -
        microVacProj hdDbl (circ₀.b * (4 * m + 10)))).PosSemidef) :
    ∃ circ : PeriodicCircuit spec,
      let hD := block_dim_pos (b := circ.b) spec.hd
      let a := computedEdgeMatrix spec circ
      let j_op := vacuumFreeEdge hD a
      let z := residualVacVec hD a
      ((((M_ub + t) : ℝ) : ℂ) • (1 : LocalObs ((spec.d * spec.d) ^ circ.b) 2) - j_op).PosSemidef ∧
      ((((M_ub + t) : ℝ) : ℂ) • (1 : LocalObs ((spec.d * spec.d) ^ circ.b) 2) + j_op).PosSemidef ∧
      (∑ σ : Fin 2 → Fin ((spec.d * spec.d) ^ circ.b), ‖z σ‖ ^ 2 ≤ (δ_ub + t) ^ 2) ∧
      (∀ (θ : ℝ), 0 < θ → θ < 1 →
        ∀ (ψ : (Fin m → Fin ((spec.d * spec.d) ^ circ.b)) → ℂ),
          ψ (fun _ => ⟨0, hD⟩) = 0 →
          (((1 - θ) * g₁ - ((m : ℝ) + 2) * δ_ub - t) *
              (star ψ ⬝ᵥ (windowNonVacProj hD m *ᵥ ψ)).re +
            (θ * κ - t) *
              (star ψ ⬝ᵥ (windowDefectOp hD m *ᵥ ψ)).re) ≤
            (star ψ ⬝ᵥ (windowOp hD m hm j_op *ᵥ ψ)).re) := by
  obtain ⟨circ, hj_up, hj_lo, hz_le, hwin_lb⟩ :=
    sec5_truncated_periodic_circuit_of_lizou_90_156 spec hMp hp_up hp_lo circ₀ m w0 hm hw0_lo hw0_hi
      V_layers hlen hagree A hη hκ ht hper hKL_vac hKL_def hKL_gap
  let hD := block_dim_pos (b := circ.b) spec.hd
  let j_op := vacuumFreeEdge hD (computedEdgeMatrix spec circ)
  let M₀ : ℝ := 12 * (circ₀.b : ℝ) * M_p
  let δ₀ : ℝ := 2 * η * ((circ₀.b * (4 * m + 10) : ℕ) : ℝ)
  have hδ₀_nn : 0 ≤ δ₀ := by dsimp only [δ₀]; positivity
  refine ⟨circ, ?_, ?_, ?_, ?_⟩
  · have hcomb : (((M_ub + t : ℝ) : ℂ) • (1 : LocalObs ((spec.d * spec.d) ^ circ.b) 2) - j_op) =
        (((M₀ + t : ℝ) : ℂ) • 1 - j_op) + (((M_ub - M₀ : ℝ) : ℂ) • 1) := by
      ext σ τ
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
        Complex.ofReal_add, Complex.ofReal_sub]
      ring
    rw [hcomb]; exact hj_up.add (posSemidef_real_smul_one_e2e (by linarith))
  · have hcomb : (((M_ub + t : ℝ) : ℂ) • (1 : LocalObs ((spec.d * spec.d) ^ circ.b) 2) + j_op) =
        (((M₀ + t : ℝ) : ℂ) • 1 + j_op) + (((M_ub - M₀ : ℝ) : ℂ) • 1) := by
      ext σ τ
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
        Complex.ofReal_add, Complex.ofReal_sub]
      ring
    rw [hcomb]; exact hj_lo.add (posSemidef_real_smul_one_e2e (by linarith))
  · exact le_trans hz_le (pow_le_pow_left₀ (by linarith) (by linarith) 2)
  · intro θ hθ0 hθ1 ψ hψ0
    have hbase := hwin_lb θ hθ0 hθ1 ψ hψ0
    have hR_nn : 0 ≤ (star ψ ⬝ᵥ (windowNonVacProj hD m *ᵥ ψ)).re := by
      have h1 : star ψ ⬝ᵥ (windowNonVacProj hD m *ᵥ ψ) =
          ((∑ σ : Fin m → Fin ((spec.d * spec.d) ^ circ.b),
            if σ ≠ fun _ => ⟨0, hD⟩ then ‖ψ σ‖ ^ 2 else 0 : ℝ) : ℂ) := by
        simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Complex.ofReal_sum]
        refine Finset.sum_congr rfl (fun σ _ => ?_)
        rw [Finset.sum_eq_single σ]
        · by_cases hσ : σ = fun _ => ⟨0, hD⟩
          · simp [windowNonVacProj, hσ]
          · simp only [windowNonVacProj, hσ, ↓reduceIte, ne_eq, not_false_eq_true, and_self,
              one_mul, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow]
        · intro τ _ hτ; simp [windowNonVacProj, Ne.symm hτ]
        · intro h; exact absurd (Finset.mem_univ σ) h
      rw [h1, Complex.ofReal_re]
      exact Finset.sum_nonneg (fun σ _ => by split_ifs <;> positivity)
    have hcoeff : ((1 - θ) * g₁ - ((m : ℝ) + 2) * δ_ub - t) ≤
        ((1 - θ) * g₁ - ((m : ℝ) + 2) * δ₀ - t) := by
      have hm2 : (0 : ℝ) ≤ (m : ℝ) + 2 := by positivity
      nlinarith
    have hmul := mul_le_mul_of_nonneg_right hcoeff hR_nn
    linarith

end UniqueGroundState1DSpectralGap
