-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import UniqueGroundState1DSpectralGap.Proofs.Sec2_CommonLimit

@[expose] public section

namespace UniqueGroundState1DSpectralGap

open scoped BigOperators Matrix ComplexOrder

/-! Proves tensor decomposition and shifted compression for the doubled-ring Hamiltonian.
The main identities are `doubledRingHamiltonian_eq_tensor_sum` and `doubledGroundIsometry_compress_shifted_ham`.
Proves defect sum bounds in the physical and disentangled frames:
`doubled_defect_sum_le_of_excess_energy` and `disentangled_defect_sum_le_of_excess_energy`. -/

/-! ### Part 1: Doubled-Ring Hamiltonian & Tensor Decomposition -/

-- The twist term for the identity symmetry equals the local interaction.

private theorem twistTerm_one_eq_p (spec : SpinChainSpec) (L : ℕ) (z : Fin L) :
    twistTerm spec L z (OnSiteSymmetry.one spec) = spec.p := by
  have hU1 : twistUnitary spec.r L z (OnSiteSymmetry.one spec).U = 1 := by
    ext σ τ
    unfold twistUnitary OnSiteSymmetry.one
    dsimp only
    have hfac : ∀ j : Fin spec.r,
        (if L ≤ z.val + j.val then (1 : Matrix (Fin spec.d) (Fin spec.d) ℂ) (σ j) (τ j)
         else if σ j = τ j then 1 else 0) = if σ j = τ j then 1 else 0 := by
      intro j
      by_cases h : L ≤ z.val + j.val
      · simp only [h, ↓reduceIte, Matrix.one_apply]
      · simp only [h, ↓reduceIte]
    simp_rw [hfac]
    by_cases hστ : σ = τ
    · subst hστ; simp
    · rw [Matrix.one_apply_ne hστ]
      obtain ⟨j, hj⟩ := Function.ne_iff.mp hστ
      exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])
  unfold twistTerm
  rw [hU1, Matrix.one_mul, Matrix.conjTranspose_one, Matrix.mul_one]

/-- Untwisted ring Hamiltonian equals `∑ z : Fin L, embedOnRing hL z spec.p`. -/
theorem ringHamiltonian_one_eq_sum (spec : SpinChainSpec) (L : ℕ) (hL : 0 < L) :
    ringHamiltonian spec L hL (OnSiteSymmetry.one spec) =
      ∑ z : Fin L, embedOnRing hL z spec.p := by
  unfold ringHamiltonian
  refine Finset.sum_congr rfl (fun z _ => ?_)
  rw [twistTerm_one_eq_p]

/-- **Tensor decomposition of `doubledRingHamiltonian`:**
`H_L^{dbl} = H_L ⊗ 1 + 1 ⊗ H_Lᵀ` under `doubledRingConfigEquiv`. -/
theorem doubledRingHamiltonian_eq_tensor_sum (spec : SpinChainSpec) (L : ℕ) (hL : 0 < L)
    (σ τ : Fin L → Fin (spec.d * spec.d)) :
    let e := doubledRingConfigEquiv spec.d L
    let H_L := ringHamiltonian spec L hL (OnSiteSymmetry.one spec)
    doubledRingHamiltonian spec L hL σ τ =
      (if (e σ).2 = (e τ).2 then H_L (e σ).1 (e τ).1 else 0) +
      (if (e σ).1 = (e τ).1 then H_Lᵀ (e σ).2 (e τ).2 else 0) := by
  intro e H_L
  have hHL : H_L = ∑ z : Fin L, embedOnRing hL z spec.p := ringHamiltonian_one_eq_sum spec L hL
  have hterm : ∀ z : Fin L,
      embedOnRing hL z (doubledInteraction spec) σ τ =
      (if (e σ).2 = (e τ).2 then embedOnRing hL z spec.p (e σ).1 (e τ).1 else 0) +
      (if (e σ).1 = (e τ).1 then (embedOnRing hL z spec.p)ᵀ (e σ).2 (e τ).2 else 0) := by
    intro z
    unfold embedOnRing doubledInteraction
    have hout_iff :
        (∀ k : Fin L, (∀ j : Fin spec.r, ringSite L hL z j.val ≠ k) → σ k = τ k) ↔
        ((∀ k : Fin L, (∀ j : Fin spec.r, ringSite L hL z j.val ≠ k) → (e σ).1 k = (e τ).1 k) ∧
         (∀ k : Fin L, (∀ j : Fin spec.r, ringSite L hL z j.val ≠ k) → (e σ).2 k = (e τ).2 k)) := by
      constructor
      · intro h
        exact ⟨fun k hk => congrArg (fun x => (doubledSiteEquiv spec.d x).1) (h k hk),
               fun k hk => congrArg (fun x => (doubledSiteEquiv spec.d x).2) (h k hk)⟩
      · rintro ⟨h1, h2⟩ k hk
        apply (doubledSiteEquiv spec.d).injective
        exact Prod.ext (h1 k hk) (h2 k hk)
    have h1_eq :
        (if ∀ k : Fin L, (∀ j : Fin spec.r, ringSite L hL z j.val ≠ k) → σ k = τ k then
          if (fun j : Fin spec.r => (doubledSiteEquiv spec.d (σ (ringSite L hL z j.val))).2) =
             (fun j : Fin spec.r => (doubledSiteEquiv spec.d (τ (ringSite L hL z j.val))).2) then
            spec.p (fun j : Fin spec.r => (doubledSiteEquiv spec.d (σ (ringSite L hL z j.val))).1)
                   (fun j : Fin spec.r => (doubledSiteEquiv spec.d (τ (ringSite L hL z j.val))).1)
          else 0
        else 0) =
        (if (e σ).2 = (e τ).2 then
          if ∀ k : Fin L, (∀ j : Fin spec.r, ringSite L hL z j.val ≠ k) → (e σ).1 k = (e τ).1 k then
            spec.p (fun j : Fin spec.r => (e σ).1 (ringSite L hL z j.val))
                   (fun j : Fin spec.r => (e τ).1 (ringSite L hL z j.val))
          else 0
        else 0) := by
      by_cases h2 : (e σ).2 = (e τ).2
      · have h2_site : (fun j : Fin spec.r => (doubledSiteEquiv spec.d (σ (ringSite L hL z j.val))).2) =
            (fun j : Fin spec.r => (doubledSiteEquiv spec.d (τ (ringSite L hL z j.val))).2) := by
          funext j; exact congrFun h2 (ringSite L hL z j.val)
        have h2_out : ∀ k : Fin L, (∀ j : Fin spec.r, ringSite L hL z j.val ≠ k) → (e σ).2 k = (e τ).2 k :=
          fun k _ => congrFun h2 k
        by_cases h1 : ∀ k : Fin L, (∀ j : Fin spec.r, ringSite L hL z j.val ≠ k) → (e σ).1 k = (e τ).1 k
        · have hall := hout_iff.mpr ⟨h1, h2_out⟩
          split_ifs
          rfl
        · have hnot : ¬ ∀ k : Fin L, (∀ j : Fin spec.r, ringSite L hL z j.val ≠ k) → σ k = τ k :=
            fun hall => h1 (hout_iff.mp hall).1
          split_ifs
          rfl
      · by_cases hall : ∀ k : Fin L, (∀ j : Fin spec.r, ringSite L hL z j.val ≠ k) → σ k = τ k
        · have h2_out := (hout_iff.mp hall).2
          have h2_ne_site :
              (fun j : Fin spec.r => (doubledSiteEquiv spec.d (σ (ringSite L hL z j.val))).2) ≠
              (fun j : Fin spec.r => (doubledSiteEquiv spec.d (τ (ringSite L hL z j.val))).2) := by
            intro hsite
            apply h2; funext k
            by_cases hin : ∃ j : Fin spec.r, ringSite L hL z j.val = k
            · obtain ⟨j, rfl⟩ := hin; exact congrFun hsite j
            · push Not at hin; exact h2_out k hin
          split_ifs
          rfl
        · split_ifs
          rfl
    have h2_eq :
        (if ∀ k : Fin L, (∀ j : Fin spec.r, ringSite L hL z j.val ≠ k) → σ k = τ k then
          if (fun j : Fin spec.r => (doubledSiteEquiv spec.d (σ (ringSite L hL z j.val))).1) =
             (fun j : Fin spec.r => (doubledSiteEquiv spec.d (τ (ringSite L hL z j.val))).1) then
            star (spec.p (fun j : Fin spec.r => (doubledSiteEquiv spec.d (σ (ringSite L hL z j.val))).2)
                         (fun j : Fin spec.r => (doubledSiteEquiv spec.d (τ (ringSite L hL z j.val))).2))
          else 0
        else 0) =
        (if (e σ).1 = (e τ).1 then
          if ∀ k : Fin L, (∀ j : Fin spec.r, ringSite L hL z j.val ≠ k) → (e τ).2 k = (e σ).2 k then
            spec.p (fun j : Fin spec.r => (e τ).2 (ringSite L hL z j.val))
                   (fun j : Fin spec.r => (e σ).2 (ringSite L hL z j.val))
          else 0
        else 0) := by
      by_cases h1 : (e σ).1 = (e τ).1
      · have h1_site : (fun j : Fin spec.r => (doubledSiteEquiv spec.d (σ (ringSite L hL z j.val))).1) =
            (fun j : Fin spec.r => (doubledSiteEquiv spec.d (τ (ringSite L hL z j.val))).1) := by
          funext j; exact congrFun h1 (ringSite L hL z j.val)
        have h1_out : ∀ k : Fin L, (∀ j : Fin spec.r, ringSite L hL z j.val ≠ k) → (e σ).1 k = (e τ).1 k :=
          fun k _ => congrFun h1 k
        by_cases h2 : ∀ k : Fin L, (∀ j : Fin spec.r, ringSite L hL z j.val ≠ k) → (e τ).2 k = (e σ).2 k
        · have hall := hout_iff.mpr ⟨h1_out, fun k hk => (h2 k hk).symm⟩
          split_ifs
          have hE := congrFun (congrFun spec.hp_herm.eq
            (fun j : Fin spec.r => (e τ).2 (ringSite L hL z j.val)))
            (fun j : Fin spec.r => (e σ).2 (ringSite L hL z j.val))
          simpa [Matrix.conjTranspose_apply, e, doubledRingConfigEquiv] using hE
        · have hnot : ¬ ∀ k : Fin L, (∀ j : Fin spec.r, ringSite L hL z j.val ≠ k) → σ k = τ k :=
            fun hall => h2 (fun k hk => ((hout_iff.mp hall).2 k hk).symm)
          split_ifs
          rfl
      · by_cases hall : ∀ k : Fin L, (∀ j : Fin spec.r, ringSite L hL z j.val ≠ k) → σ k = τ k
        · have h1_out := (hout_iff.mp hall).1
          have h1_ne_site :
              (fun j : Fin spec.r => (doubledSiteEquiv spec.d (σ (ringSite L hL z j.val))).1) ≠
              (fun j : Fin spec.r => (doubledSiteEquiv spec.d (τ (ringSite L hL z j.val))).1) := by
            intro hsite
            apply h1; funext k
            by_cases hin : ∃ j : Fin spec.r, ringSite L hL z j.val = k
            · obtain ⟨j, rfl⟩ := hin; exact congrFun hsite j
            · push Not at hin; exact h1_out k hin
          split_ifs
          rfl
        · split_ifs
          rfl
    have hsplit :
        (if ∀ k : Fin L, (∀ j : Fin spec.r, ringSite L hL z j.val ≠ k) → σ k = τ k then
          (if (fun j : Fin spec.r => (doubledSiteEquiv spec.d (σ (ringSite L hL z j.val))).2) =
              (fun j : Fin spec.r => (doubledSiteEquiv spec.d (τ (ringSite L hL z j.val))).2) then
            spec.p (fun j : Fin spec.r => (doubledSiteEquiv spec.d (σ (ringSite L hL z j.val))).1)
                   (fun j : Fin spec.r => (doubledSiteEquiv spec.d (τ (ringSite L hL z j.val))).1)
          else 0) +
          (if (fun j : Fin spec.r => (doubledSiteEquiv spec.d (σ (ringSite L hL z j.val))).1) =
              (fun j : Fin spec.r => (doubledSiteEquiv spec.d (τ (ringSite L hL z j.val))).1) then
            star (spec.p (fun j : Fin spec.r => (doubledSiteEquiv spec.d (σ (ringSite L hL z j.val))).2)
                         (fun j : Fin spec.r => (doubledSiteEquiv spec.d (τ (ringSite L hL z j.val))).2))
          else 0)
        else 0) =
        (if ∀ k : Fin L, (∀ j : Fin spec.r, ringSite L hL z j.val ≠ k) → σ k = τ k then
          if (fun j : Fin spec.r => (doubledSiteEquiv spec.d (σ (ringSite L hL z j.val))).2) =
             (fun j : Fin spec.r => (doubledSiteEquiv spec.d (τ (ringSite L hL z j.val))).2) then
            spec.p (fun j : Fin spec.r => (doubledSiteEquiv spec.d (σ (ringSite L hL z j.val))).1)
                   (fun j : Fin spec.r => (doubledSiteEquiv spec.d (τ (ringSite L hL z j.val))).1)
          else 0
        else 0) +
        (if ∀ k : Fin L, (∀ j : Fin spec.r, ringSite L hL z j.val ≠ k) → σ k = τ k then
          if (fun j : Fin spec.r => (doubledSiteEquiv spec.d (σ (ringSite L hL z j.val))).1) =
             (fun j : Fin spec.r => (doubledSiteEquiv spec.d (τ (ringSite L hL z j.val))).1) then
            star (spec.p (fun j : Fin spec.r => (doubledSiteEquiv spec.d (σ (ringSite L hL z j.val))).2)
                         (fun j : Fin spec.r => (doubledSiteEquiv spec.d (τ (ringSite L hL z j.val))).2))
          else 0
        else 0) := by split_ifs <;> simp
    rw [hsplit, h1_eq, h2_eq]
    rfl
  unfold doubledRingHamiltonian
  rw [Matrix.sum_apply]
  simp_rw [hterm, Finset.sum_add_distrib]
  congr 1
  · by_cases h2 : (e σ).2 = (e τ).2
    · simp only [h2, ↓reduceIte, hHL, Matrix.sum_apply]
    · simp only [h2, ↓reduceIte, Finset.sum_const_zero]
  · by_cases h1 : (e σ).1 = (e τ).1
    · simp only [h1, ↓reduceIte, Matrix.transpose_apply, hHL, Matrix.sum_apply]
    · simp only [h1, ↓reduceIte, Finset.sum_const_zero]

/-! ### Part 2: Ground-State Doubling Isometry `V_ψ : v ↦ v ⊗ \overline{ψ}` & Exact Compression -/

-- Doubling with a unit vector gives an isometry.

/-- For any unit vector `ψ` (`star ψ ⬝ᵥ ψ = 1`), `V_ψ` is an exact isometry (`V_ψᴴ * V_ψ = 1`). -/
theorem doubledGroundIsometry_isometry {d L : ℕ} (ψ : (Fin L → Fin d) → ℂ)
    (hψ_unit : star ψ ⬝ᵥ ψ = 1) :
    (doubledGroundIsometry ψ)ᴴ * doubledGroundIsometry ψ = 1 := by
  ext τ₁ τ₂
  rw [Matrix.mul_apply]
  simp only [Matrix.conjTranspose_apply, doubledGroundIsometry]
  rw [← (doubledRingConfigEquiv d L).symm.sum_comp, Fintype.sum_prod_type]
  by_cases hτ : τ₁ = τ₂
  · subst hτ
    rw [Matrix.one_apply_eq, Finset.sum_eq_single τ₁]
    · simp only [Equiv.apply_symm_apply, ↓reduceIte, star_star]
      have hcomm : ∑ b : Fin L → Fin d, ψ b * star (ψ b) = star ψ ⬝ᵥ ψ := by
        simp only [dotProduct, Pi.star_apply]
        exact Finset.sum_congr rfl (fun b _ => mul_comm _ _)
      rw [hcomm, hψ_unit]
    · intro a _ ha
      exact Finset.sum_eq_zero (fun b _ => by simp [ha])
    · intro h; exact absurd (Finset.mem_univ τ₁) h
  · rw [Matrix.one_apply_ne hτ]
    refine Finset.sum_eq_zero (fun a _ => Finset.sum_eq_zero (fun b _ => ?_))
    by_cases ha : a = τ₁
    · subst ha; simp [hτ]
    · simp [ha]

/-- Complex-conjugating a Hermitian eigenvector `H *ᵥ ψ = E • ψ` (`E : ℝ`) gives an eigenvector
of the transpose: `Hᵀ *ᵥ star ψ = E • star ψ`. -/
theorem transpose_mulVec_star_of_isHermitian_eigenvector {ι : Type*} [Fintype ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) {E : ℝ} {ψ : ι → ℂ}
    (hψ : H *ᵥ ψ = (E : ℂ) • ψ) :
    Hᵀ *ᵥ star ψ = (E : ℂ) • star ψ := by
  ext σ
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.smul_apply, Pi.star_apply,
    smul_eq_mul]
  have hrow : ∑ τ : ι, H τ σ * star (ψ τ) = star ((H *ᵥ ψ) σ) := by
    simp only [Matrix.mulVec, dotProduct, star_sum, star_mul]
    refine Finset.sum_congr rfl (fun τ _ => ?_)
    have hE := congrFun (congrFun hH.eq τ) σ
    simp only [Matrix.conjTranspose_apply] at hE
    rw [hE, mul_comm]
  rw [hrow, hψ]
  simp [Complex.conj_ofReal]

/-- **Intertwining identity:** `H_L^{dbl} * V_ψ = V_ψ * (H_L + E • 1)` for any eigenvector `ψ`
of `H_L` with real eigenvalue `E`. -/
theorem doubledRingHamiltonian_mul_isometry (spec : SpinChainSpec) (L : ℕ) (hL : 0 < L)
    {E : ℝ} (ψ : (Fin L → Fin spec.d) → ℂ)
    (hψ_eig : ringHamiltonian spec L hL (OnSiteSymmetry.one spec) *ᵥ ψ = (E : ℂ) • ψ) :
    let H_L := ringHamiltonian spec L hL (OnSiteSymmetry.one spec)
    let V := doubledGroundIsometry ψ
    doubledRingHamiltonian spec L hL * V = V * (H_L + (E : ℂ) • (1 : LocalObs spec.d L)) := by
  intro H_L V
  have hHT_eig : H_Lᵀ *ᵥ star ψ = (E : ℂ) • star ψ :=
    transpose_mulVec_star_of_isHermitian_eigenvector
      (ringHamiltonian_isHermitian spec L hL (OnSiteSymmetry.one spec)) hψ_eig
  ext σ τ
  rw [Matrix.mul_apply, Matrix.mul_apply]
  -- Evaluate RHS: `(V * (H_L + E • 1)) σ τ = (H_L + E • 1) (e σ).1 τ * star (ψ (e σ).2)`.
  have hRHS : ∑ ρ : Fin L → Fin spec.d, V σ ρ * (H_L + (E : ℂ) • (1 : LocalObs spec.d L)) ρ τ =
      star (ψ (doubledRingConfigEquiv spec.d L σ).2) *
        (H_L (doubledRingConfigEquiv spec.d L σ).1 τ +
          if (doubledRingConfigEquiv spec.d L σ).1 = τ then (E : ℂ) else 0) := by
    rw [Finset.sum_eq_single (doubledRingConfigEquiv spec.d L σ).1]
    · simp only [V, doubledGroundIsometry, ↓reduceIte, Matrix.add_apply, Matrix.smul_apply,
        Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
    · intro ρ _ hρ; simp [V, doubledGroundIsometry, Ne.symm hρ]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hRHS, ← (doubledRingConfigEquiv spec.d L).symm.sum_comp, Fintype.sum_prod_type]
  -- Only `a = τ` survives in the sum over `(a, b)`.
  rw [Finset.sum_eq_single τ]
  · simp_rw [doubledRingHamiltonian_eq_tensor_sum spec L hL σ]
    simp only [V, doubledGroundIsometry, Equiv.apply_symm_apply, ↓reduceIte]
    simp_rw [add_mul]
    rw [Finset.sum_add_distrib]
    have h1 : ∑ b : Fin L → Fin spec.d,
        (if (doubledRingConfigEquiv spec.d L σ).2 = b then H_L (doubledRingConfigEquiv spec.d L σ).1 τ else 0) *
          star (ψ b) =
        H_L (doubledRingConfigEquiv spec.d L σ).1 τ * star (ψ (doubledRingConfigEquiv spec.d L σ).2) := by
      rw [Finset.sum_eq_single (doubledRingConfigEquiv spec.d L σ).2]
      · simp
      · intro b _ hb; simp [Ne.symm hb]
      · intro h; exact absurd (Finset.mem_univ _) h
    have h2 : ∑ b : Fin L → Fin spec.d,
        (if (doubledRingConfigEquiv spec.d L σ).1 = τ then H_Lᵀ (doubledRingConfigEquiv spec.d L σ).2 b else 0) *
          star (ψ b) =
        (if (doubledRingConfigEquiv spec.d L σ).1 = τ then (E : ℂ) else 0) *
          star (ψ (doubledRingConfigEquiv spec.d L σ).2) := by
      by_cases hστ : (doubledRingConfigEquiv spec.d L σ).1 = τ
      · simp only [hστ, ↓reduceIte]
        have heig := congrFun hHT_eig (doubledRingConfigEquiv spec.d L σ).2
        simpa [Matrix.mulVec, dotProduct, Pi.smul_apply, Pi.star_apply, smul_eq_mul] using heig
      · simp [hστ]
    change (∑ b : Fin L → Fin spec.d,
        (if (doubledRingConfigEquiv spec.d L σ).2 = b then H_L (doubledRingConfigEquiv spec.d L σ).1 τ else 0) *
          star (ψ b)) +
      (∑ b : Fin L → Fin spec.d,
        (if (doubledRingConfigEquiv spec.d L σ).1 = τ then H_Lᵀ (doubledRingConfigEquiv spec.d L σ).2 b else 0) *
          star (ψ b)) = _
    rw [h1, h2]; ring
  · intro a _ ha
    exact Finset.sum_eq_zero (fun b _ => by simp [V, doubledGroundIsometry, ha])
  · intro h; exact absurd (Finset.mem_univ τ) h

/-- **Exact Shifted-Hamiltonian Compression Identity:**
For any unit eigenvector `ψ` of `H_L` with real eigenvalue `E`,
```
  V_ψᴴ * (H_L^{dbl} - ((2 * E : ℝ) : ℂ) • 1) * V_ψ = H_L - (E : ℂ) • 1.
``` -/
theorem doubledGroundIsometry_compress_shifted_ham (spec : SpinChainSpec) (L : ℕ) (hL : 0 < L)
    {E : ℝ} (ψ : (Fin L → Fin spec.d) → ℂ)
    (hψ_unit : star ψ ⬝ᵥ ψ = 1)
    (hψ_eig : ringHamiltonian spec L hL (OnSiteSymmetry.one spec) *ᵥ ψ = (E : ℂ) • ψ) :
    let H_L := ringHamiltonian spec L hL (OnSiteSymmetry.one spec)
    let V := doubledGroundIsometry ψ
    Vᴴ * (doubledRingHamiltonian spec L hL - ((2 * E : ℝ) : ℂ) • (1 : LocalObs (spec.d * spec.d) L)) * V =
      H_L - (E : ℂ) • (1 : LocalObs spec.d L) := by
  intro H_L V
  have hiso : Vᴴ * V = 1 := doubledGroundIsometry_isometry ψ hψ_unit
  have hinter := doubledRingHamiltonian_mul_isometry spec L hL ψ hψ_eig
  calc Vᴴ * (doubledRingHamiltonian spec L hL - ((2 * E : ℝ) : ℂ) • 1) * V
      = Vᴴ * (doubledRingHamiltonian spec L hL * V) - ((2 * E : ℝ) : ℂ) • (Vᴴ * V) := by
        rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.mul_assoc]
    _ = Vᴴ * (V * (H_L + (E : ℂ) • 1)) - ((2 * E : ℝ) : ℂ) • (1 : LocalObs spec.d L) := by
        rw [hinter, hiso]
    _ = (Vᴴ * V) * (H_L + (E : ℂ) • 1) - ((2 * E : ℝ) : ℂ) • (1 : LocalObs spec.d L) := by
        rw [Matrix.mul_assoc]
    _ = (H_L + (E : ℂ) • 1) - ((2 * E : ℝ) : ℂ) • (1 : LocalObs spec.d L) := by
        rw [hiso, Matrix.one_mul]
    _ = H_L - (E : ℂ) • (1 : LocalObs spec.d L) := by
        ext σ τ
        simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
          Complex.ofReal_mul, Complex.ofReal_ofNat]
        ring

/-! ### Part 3: Pullback of Li–Zou (156) & Same-Doubled-State Tie -/

private theorem posSemidef_real_smul_sec2 {ι : Type*} [Fintype ι]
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

private theorem posSemidef_sum_sec2 {α ι : Type*} [Fintype ι]
    (s : Finset α) (f : α → Matrix ι ι ℂ) (hf : ∀ x ∈ s, (f x).PosSemidef) :
    (∑ x ∈ s, f x).PosSemidef := by
  classical
  induction s using Finset.induction with
  | empty => simpa using Matrix.PosSemidef.zero
  | insert x s hx ih =>
    rw [Finset.sum_insert hx]
    exact (hf x (Finset.mem_insert_self x s)).add
      (ih (fun y hy => hf y (Finset.mem_insert_of_mem hy)))

/-- **Pullback of Li–Zou (156) nonnegative doubled-ring defect operators onto any finite subset `F ⊆ ι`:**
Works for any finite index type `ι` (e.g. `Fin L` microscopic sites or `Fin Lblocks` grouped blocks).
Dropping `x ∉ F` via `PosSemidef` and compressing by `V_ψ` yields
`((H_L - E • 1) - κ • ∑ x ∈ F, (V_ψᴴ * Q_dbl x * V_ψ)).PosSemidef`. -/
theorem pullback_defect_bound_of_doubled_ring (spec : SpinChainSpec) (L : ℕ) (hL : 0 < L)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {E κ : ℝ} (hκ : 0 ≤ κ) (ψ : (Fin L → Fin spec.d) → ℂ)
    (hψ_unit : star ψ ⬝ᵥ ψ = 1)
    (hψ_eig : ringHamiltonian spec L hL (OnSiteSymmetry.one spec) *ᵥ ψ = (E : ℂ) • ψ)
    (Q_dbl : ι → LocalObs (spec.d * spec.d) L)
    (hQ_psd : ∀ x : ι, (Q_dbl x).PosSemidef)
    (h156 : ((doubledRingHamiltonian spec L hL - ((2 * E : ℝ) : ℂ) • (1 : LocalObs (spec.d * spec.d) L)) -
      (κ : ℂ) • (∑ x : ι, Q_dbl x)).PosSemidef)
    (F : Finset ι) :
    let H_L := ringHamiltonian spec L hL (OnSiteSymmetry.one spec)
    let V := doubledGroundIsometry ψ
    let Q_single : ι → LocalObs spec.d L := fun x => Vᴴ * Q_dbl x * V
    (∀ x : ι, (Q_single x).PosSemidef) ∧
    ((H_L - (E : ℂ) • (1 : LocalObs spec.d L)) - (κ : ℂ) • (∑ x ∈ F, Q_single x)).PosSemidef := by
  intro H_L V Q_single
  refine ⟨fun x => (hQ_psd x).conjTranspose_mul_mul_same V, ?_⟩
  have hrest_psd : ((κ : ℂ) • (∑ x ∈ Finset.univ \ F, Q_dbl x)).PosSemidef :=
    posSemidef_real_smul_sec2 (posSemidef_sum_sec2 _ _ (fun x _ => hQ_psd x)) hκ
  have hF_dbl : ((doubledRingHamiltonian spec L hL - ((2 * E : ℝ) : ℂ) • (1 : LocalObs (spec.d * spec.d) L)) -
      (κ : ℂ) • (∑ x ∈ F, Q_dbl x)).PosSemidef := by
    have hsplit_sum : ∑ x : ι, Q_dbl x = (∑ x ∈ F, Q_dbl x) + ∑ x ∈ Finset.univ \ F, Q_dbl x :=
      (Finset.sum_sdiff (Finset.subset_univ F)).symm.trans (add_comm _ _)
    have heq :
        ((doubledRingHamiltonian spec L hL - ((2 * E : ℝ) : ℂ) • (1 : LocalObs (spec.d * spec.d) L)) -
          (κ : ℂ) • (∑ x ∈ F, Q_dbl x)) =
        ((doubledRingHamiltonian spec L hL - ((2 * E : ℝ) : ℂ) • (1 : LocalObs (spec.d * spec.d) L)) -
          (κ : ℂ) • (∑ x : ι, Q_dbl x)) +
        (κ : ℂ) • (∑ x ∈ Finset.univ \ F, Q_dbl x) := by
      rw [hsplit_sum, smul_add]; abel
    rw [heq]
    exact h156.add hrest_psd
  have hcomp := hF_dbl.conjTranspose_mul_mul_same V
  have hrew :
      Vᴴ * ((doubledRingHamiltonian spec L hL - ((2 * E : ℝ) : ℂ) • (1 : LocalObs (spec.d * spec.d) L)) -
        (κ : ℂ) • (∑ x ∈ F, Q_dbl x)) * V =
      (H_L - (E : ℂ) • (1 : LocalObs spec.d L)) - (κ : ℂ) • (∑ x ∈ F, Q_single x) := by
    rw [Matrix.mul_sub, Matrix.sub_mul,
      doubledGroundIsometry_compress_shifted_ham spec L hL ψ hψ_unit hψ_eig,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul]
  rwa [hrew] at hcomp

/-- Pushing forward any density matrix `ρ` by `V_ψ` yields a doubled-ring density matrix
`η_L = V_ψ * ρ * V_ψᴴ` (`IsDensityMatrix`). -/
theorem doubledGroundState_isDensityMatrix {d L : ℕ} (ψ : (Fin L → Fin d) → ℂ)
    (hψ_unit : star ψ ⬝ᵥ ψ = 1)
    {ρ : LocalObs d L} (hρ : IsDensityMatrix ρ) :
    let V := doubledGroundIsometry ψ
    IsDensityMatrix (V * ρ * Vᴴ) := by
  intro V
  refine ⟨?_, ?_⟩
  · have heq : V * ρ * Vᴴ = (Vᴴ)ᴴ * ρ * Vᴴ := by rw [Matrix.conjTranspose_conjTranspose]
    rw [heq]
    exact hρ.1.conjTranspose_mul_mul_same Vᴴ
  · rw [Matrix.trace_mul_cycle, doubledGroundIsometry_isometry ψ hψ_unit, Matrix.one_mul, hρ.2]

/-- **Same-doubled-state tie (`densityEval_compressed_eq_doubledState`):**
Evaluating the pulled-back operator `V_ψᴴ * Q * V_ψ` in `ρ` equals evaluating `Q` in the doubled
state `η_L = V_ψ * ρ * V_ψᴴ`. -/
theorem densityEval_compressed_eq_doubledState {d L : ℕ} (ψ : (Fin L → Fin d) → ℂ)
    (ρ : LocalObs d L) (Q : LocalObs (d * d) L) :
    let V := doubledGroundIsometry ψ
    densityEval ρ (Vᴴ * Q * V) = densityEval (V * ρ * Vᴴ) Q := by
  intro V
  unfold densityEval
  calc Matrix.trace (ρ * (Vᴴ * Q * V))
      = Matrix.trace ((ρ * Vᴴ * Q) * V) := by simp [Matrix.mul_assoc]
    _ = Matrix.trace (V * (ρ * Vᴴ * Q)) := Matrix.trace_mul_comm _ _
    _ = Matrix.trace (V * ρ * Vᴴ * Q) := by simp [Matrix.mul_assoc]

/-! ### Part 4: End-to-End Corollaries — Physical & Disentangled `T`-Conjugated Frames -/

/-- **End-to-End Physical-Frame Doubled-Ring Defect Sum Bound:**
For any infinite-line ground state `σ`, any interval `[a, a + L)` (`2 * spec.r < L`), any `M_p`
bounding `spec.p`, any unit ground eigenvector `ψ` of `H_L`, any nonnegative physical-frame
doubled-ring defect family `Q_dbl` satisfying `(H_L^{dbl} - 2 E_L • 1) - κ ∑ x, Q_dbl x ≥ 0`
(`κ > 0`), and any finite subset `F : Finset (Fin L)`:
```
  ∑ x ∈ F, (densityEval (V_ψ * stateDensityMatrix σ a L * V_ψᴴ) (Q_dbl x)).re
    ≤ 6 * ((spec.r - 1 : ℕ) : ℝ) * M_p / κ.
``` -/
theorem doubled_defect_sum_le_of_excess_energy (spec : SpinChainSpec)
    (σ : InfiniteLineState spec.d) (hσ : IsGroundState spec σ)
    (a : ℤ) (L : ℕ) (hL_gt : 2 * spec.r < L)
    (M_p : ℝ) (hMp_nn : 0 ≤ M_p)
    (hMp_up : ((M_p : ℂ) • (1 : LocalObs spec.d spec.r) - spec.p).PosSemidef)
    (hMp_lo : ((M_p : ℂ) • (1 : LocalObs spec.d spec.r) + spec.p).PosSemidef)
    (ψ : (Fin L → Fin spec.d) → ℂ)
    (hψ_unit : star ψ ⬝ᵥ ψ = 1)
    (hψ_eig :
      have hL1 : 1 ≤ L := by have := spec.hr; omega
      have hL0 : 0 < L := Nat.lt_of_lt_of_le Nat.zero_lt_one hL1
      ringHamiltonian spec L hL0 (OnSiteSymmetry.one spec) *ᵥ ψ =
        ((ringGroundEnergy spec L hL1 (OnSiteSymmetry.one spec) : ℝ) : ℂ) • ψ)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Q_dbl : ι → LocalObs (spec.d * spec.d) L)
    (hQ_psd : ∀ x : ι, (Q_dbl x).PosSemidef)
    {κ : ℝ} (hκ : 0 < κ)
    (h156 :
      have hL1 : 1 ≤ L := by have := spec.hr; omega
      have hL0 : 0 < L := Nat.lt_of_lt_of_le Nat.zero_lt_one hL1
      ((doubledRingHamiltonian spec L hL0 -
        ((2 * ringGroundEnergy spec L hL1 (OnSiteSymmetry.one spec) : ℝ) : ℂ) •
          (1 : LocalObs (spec.d * spec.d) L)) -
        (κ : ℂ) • (∑ x : ι, Q_dbl x)).PosSemidef)
    (F : Finset ι) :
    let V := doubledGroundIsometry ψ
    ∑ x ∈ F, (densityEval (V * stateDensityMatrix σ a L * Vᴴ) (Q_dbl x)).re ≤
      6 * ((spec.r - 1 : ℕ) : ℝ) * M_p / κ := by
  intro V
  have hL1 : 1 ≤ L := by have := spec.hr; omega
  have hL0 : 0 < L := Nat.lt_of_lt_of_le Nat.zero_lt_one hL1
  let Q_single : ι → LocalObs spec.d L := fun x => Vᴴ * Q_dbl x * V
  have hpull := (pullback_defect_bound_of_doubled_ring spec L hL0 (le_of_lt hκ) ψ hψ_unit hψ_eig
    Q_dbl hQ_psd h156 F).2
  have hsum_eq :
      ∑ x ∈ F, (densityEval (V * stateDensityMatrix σ a L * Vᴴ) (Q_dbl x)).re =
      ∑ x ∈ F, (densityEval (stateDensityMatrix σ a L) (Q_single x)).re := by
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [← densityEval_compressed_eq_doubledState ψ (stateDensityMatrix σ a L) (Q_dbl x)]
  rw [hsum_eq]
  exact finite_defect_sum_le_of_excess_energy spec σ hσ a L hL_gt M_p hMp_nn hMp_up hMp_lo
    F Q_single hκ hpull

/-- Conjugating any doubled-ring density matrix `η` by a unitary `T` (`Tᴴ * T = 1`) preserves
`IsDensityMatrix`. -/
theorem unitary_conj_isDensityMatrix {dDbl L : ℕ} (T : LocalObs dDbl L) (hT_conj : Tᴴ * T = 1)
    {η : LocalObs dDbl L} (hη : IsDensityMatrix η) :
    IsDensityMatrix (T * η * Tᴴ) := by
  refine ⟨?_, ?_⟩
  · have heq : T * η * Tᴴ = (Tᴴ)ᴴ * η * Tᴴ := by rw [Matrix.conjTranspose_conjTranspose]
    rw [heq]
    exact hη.1.conjTranspose_mul_mul_same Tᴴ
  · rw [Matrix.trace_mul_cycle, hT_conj, Matrix.one_mul, hη.2]

/-- **Disentangled-Frame Li–Zou (156) Pullback & Excess-Energy Bound:**
Given a unitary disentangler `T` (`T * Tᴴ = 1`, `Tᴴ * T = 1`) on the `L`-site doubled ring and
nonnegative disentangled-frame defect operators `Q_dis : Fin L → LocalObs (spec.d * spec.d) L`
satisfying the actual disentangled-frame Li–Zou (156) bound
```
  (T * (H_L^{dbl} - 2 E_L • 1) * Tᴴ - κ • ∑ x, Q_dis x).PosSemidef,
```
sets `Q_dbl x := Tᴴ * Q_dis x * T`, pulls back positivity via `T`, compresses via `V_ψ`, and
proves for the disentangled doubled state `η_dis := T * (V_ψ * stateDensityMatrix σ a L * V_ψᴴ) * Tᴴ`
and every finite subset `F : Finset (Fin L)`:
```
  IsDensityMatrix η_dis ∧
  ∑ x ∈ F, (densityEval η_dis (Q_dis x)).re ≤ 6 * ((spec.r - 1 : ℕ) : ℝ) * M_p / κ.
``` -/
theorem disentangled_defect_sum_le_of_excess_energy (spec : SpinChainSpec)
    (σ : InfiniteLineState spec.d) (hσ : IsGroundState spec σ)
    (a : ℤ) (L : ℕ) (hL_gt : 2 * spec.r < L)
    (M_p : ℝ) (hMp_nn : 0 ≤ M_p)
    (hMp_up : ((M_p : ℂ) • (1 : LocalObs spec.d spec.r) - spec.p).PosSemidef)
    (hMp_lo : ((M_p : ℂ) • (1 : LocalObs spec.d spec.r) + spec.p).PosSemidef)
    (ψ : (Fin L → Fin spec.d) → ℂ)
    (hψ_unit : star ψ ⬝ᵥ ψ = 1)
    (hψ_eig :
      have hL1 : 1 ≤ L := by have := spec.hr; omega
      have hL0 : 0 < L := Nat.lt_of_lt_of_le Nat.zero_lt_one hL1
      ringHamiltonian spec L hL0 (OnSiteSymmetry.one spec) *ᵥ ψ =
        ((ringGroundEnergy spec L hL1 (OnSiteSymmetry.one spec) : ℝ) : ℂ) • ψ)
    (T : LocalObs (spec.d * spec.d) L) (hT_conj : Tᴴ * T = 1)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Q_dis : ι → LocalObs (spec.d * spec.d) L)
    (hQ_psd : ∀ x : ι, (Q_dis x).PosSemidef)
    {κ : ℝ} (hκ : 0 < κ)
    (h156_dis :
      have hL1 : 1 ≤ L := by have := spec.hr; omega
      have hL0 : 0 < L := Nat.lt_of_lt_of_le Nat.zero_lt_one hL1
      (T * (doubledRingHamiltonian spec L hL0 -
        ((2 * ringGroundEnergy spec L hL1 (OnSiteSymmetry.one spec) : ℝ) : ℂ) •
          (1 : LocalObs (spec.d * spec.d) L)) * Tᴴ -
        (κ : ℂ) • (∑ x : ι, Q_dis x)).PosSemidef)
    (F : Finset ι) :
    let V := doubledGroundIsometry ψ
    let η_dis := T * (V * stateDensityMatrix σ a L * Vᴴ) * Tᴴ
    IsDensityMatrix η_dis ∧
    ∑ x ∈ F, (densityEval η_dis (Q_dis x)).re ≤
      6 * ((spec.r - 1 : ℕ) : ℝ) * M_p / κ := by
  intro V η_dis
  have hL1 : 1 ≤ L := by have := spec.hr; omega
  have hL0 : 0 < L := Nat.lt_of_lt_of_le Nat.zero_lt_one hL1
  have hη_dens : IsDensityMatrix η_dis :=
    unitary_conj_isDensityMatrix T hT_conj
      (doubledGroundState_isDensityMatrix ψ hψ_unit (stateDensityMatrix_isDensityMatrix σ a L))
  refine ⟨hη_dens, ?_⟩
  let Q_dbl : ι → LocalObs (spec.d * spec.d) L := fun x => Tᴴ * Q_dis x * T
  have hQdbl_psd : ∀ x : ι, (Q_dbl x).PosSemidef := fun x =>
    (hQ_psd x).conjTranspose_mul_mul_same T
  have h156_phys :
      ((doubledRingHamiltonian spec L hL0 -
        ((2 * ringGroundEnergy spec L hL1 (OnSiteSymmetry.one spec) : ℝ) : ℂ) •
          (1 : LocalObs (spec.d * spec.d) L)) -
        (κ : ℂ) • (∑ x : ι, Q_dbl x)).PosSemidef := by
    have hpull := h156_dis.conjTranspose_mul_mul_same T
    have hrew :
        Tᴴ * (T * (doubledRingHamiltonian spec L hL0 -
          ((2 * ringGroundEnergy spec L hL1 (OnSiteSymmetry.one spec) : ℝ) : ℂ) •
            (1 : LocalObs (spec.d * spec.d) L)) * Tᴴ -
          (κ : ℂ) • (∑ x : ι, Q_dis x)) * T =
        (doubledRingHamiltonian spec L hL0 -
          ((2 * ringGroundEnergy spec L hL1 (OnSiteSymmetry.one spec) : ℝ) : ℂ) •
            (1 : LocalObs (spec.d * spec.d) L)) -
          (κ : ℂ) • (∑ x : ι, Q_dbl x) := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_sum, Matrix.sum_mul]
      congr 1
      calc Tᴴ * (T * (doubledRingHamiltonian spec L hL0 -
              ((2 * ringGroundEnergy spec L hL1 (OnSiteSymmetry.one spec) : ℝ) : ℂ) • 1) * Tᴴ) * T
          = (Tᴴ * T) * (doubledRingHamiltonian spec L hL0 -
              ((2 * ringGroundEnergy spec L hL1 (OnSiteSymmetry.one spec) : ℝ) : ℂ) • 1) * (Tᴴ * T) := by
            simp [Matrix.mul_assoc]
        _ = doubledRingHamiltonian spec L hL0 -
              ((2 * ringGroundEnergy spec L hL1 (OnSiteSymmetry.one spec) : ℝ) : ℂ) • 1 := by
            rw [hT_conj, Matrix.one_mul, Matrix.mul_one]
    rwa [hrew] at hpull
  have hsum_eq :
      ∑ x ∈ F, (densityEval η_dis (Q_dis x)).re =
      ∑ x ∈ F, (densityEval (V * stateDensityMatrix σ a L * Vᴴ) (Q_dbl x)).re := by
    refine Finset.sum_congr rfl (fun x _ => ?_)
    have htr : densityEval η_dis (Q_dis x) =
        densityEval (V * stateDensityMatrix σ a L * Vᴴ) (Q_dbl x) := by
      unfold densityEval
      dsimp only [η_dis, Q_dbl]
      calc Matrix.trace (T * (V * stateDensityMatrix σ a L * Vᴴ) * Tᴴ * Q_dis x)
          = Matrix.trace (T * ((V * stateDensityMatrix σ a L * Vᴴ) * Tᴴ * Q_dis x)) := by
            simp [Matrix.mul_assoc]
        _ = Matrix.trace (((V * stateDensityMatrix σ a L * Vᴴ) * Tᴴ * Q_dis x) * T) :=
            Matrix.trace_mul_comm _ _
        _ = Matrix.trace (V * stateDensityMatrix σ a L * Vᴴ * (Tᴴ * Q_dis x * T)) := by
            simp [Matrix.mul_assoc]
    rw [htr]
  rw [hsum_eq]
  exact doubled_defect_sum_le_of_excess_energy spec σ hσ a L hL_gt M_p hMp_nn hMp_up hMp_lo
    ψ hψ_unit hψ_eig Q_dbl hQdbl_psd hκ h156_phys F

end UniqueGroundState1DSpectralGap
