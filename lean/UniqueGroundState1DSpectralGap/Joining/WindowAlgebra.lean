-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import UniqueGroundState1DSpectralGap.Joining.JoinCore
public import UniqueGroundState1DSpectralGap.Proofs.Eq14_Compactness
public import UniqueGroundState1DSpectralGap.Proofs.Sec7_ThresholdLowerComplete

@[expose] public section

namespace UniqueGroundState1DSpectralGap

open scoped BigOperators Matrix ComplexOrder Kronecker
open Filter Topology

/-! # Operators on two windows: algebra, norms, product vectors -/

private def windowSiteMap {len N : ℕ} (off : ℕ) (hoff : off + len ≤ N) :
    Fin len → Fin N :=
  fun j => ⟨off + j.val, by have := j.isLt; omega⟩

private theorem windowSiteMap_injective {len N : ℕ} (off : ℕ)
    (hoff : off + len ≤ N) :
    Function.Injective (windowSiteMap off hoff) := by
  intro i j hij
  apply Fin.ext
  have h := congrArg Fin.val hij
  change off + i.val = off + j.val at h
  omega

private theorem windowSiteMap_not_mem_range {len N : ℕ} (off : ℕ)
    (hoff : off + len ≤ N) (k : Fin N) :
    k ∉ Set.range (windowSiteMap off hoff) ↔
      k.val < off ∨ off + len ≤ k.val := by
  classical
  constructor
  · intro hk
    by_contra hn
    apply hk
    refine ⟨⟨k.val - off, by omega⟩, ?_⟩
    apply Fin.ext
    dsimp only [windowSiteMap]
    omega
  · rintro hk ⟨j, hj⟩
    have h := congrArg Fin.val hj
    change off + j.val = k.val at h
    have hjlt := j.isLt
    omega

private def twoWindowSiteMap {len N : ℕ}
    (o₁ : ℕ) (h₁ : o₁ + len ≤ N) (o₂ : ℕ) (h₂ : o₂ + len ≤ N) :
    Fin len ⊕ Fin len → Fin N :=
  Sum.elim (windowSiteMap o₁ h₁) (windowSiteMap o₂ h₂)

private theorem twoWindowSiteMap_not_mem_range {len N : ℕ}
    (o₁ : ℕ) (h₁ : o₁ + len ≤ N) (o₂ : ℕ) (h₂ : o₂ + len ≤ N)
    (k : Fin N) :
    k ∉ Set.range (twoWindowSiteMap o₁ h₁ o₂ h₂) ↔
      (k.val < o₁ ∨ o₁ + len ≤ k.val) ∧
        (k.val < o₂ ∨ o₂ + len ≤ k.val) := by
  constructor
  · intro hk
    constructor
    · apply (windowSiteMap_not_mem_range o₁ h₁ k).mp
      rintro ⟨j, hj⟩
      exact hk ⟨Sum.inl j, hj⟩
    · apply (windowSiteMap_not_mem_range o₂ h₂ k).mp
      rintro ⟨j, hj⟩
      exact hk ⟨Sum.inr j, hj⟩
  · rintro ⟨hk₁, hk₂⟩ ⟨j, hj⟩
    cases j with
    | inl j =>
        exact ((windowSiteMap_not_mem_range o₁ h₁ k).mpr hk₁) ⟨j, hj⟩
    | inr j =>
        exact ((windowSiteMap_not_mem_range o₂ h₂ k).mpr hk₂) ⟨j, hj⟩

private theorem twoWindowSiteMap_injective {len N : ℕ}
    (o₁ : ℕ) (h₁ : o₁ + len ≤ N) (o₂ : ℕ) (h₂ : o₂ + len ≤ N)
    (hdisj : o₁ + len ≤ o₂) :
    Function.Injective (twoWindowSiteMap o₁ h₁ o₂ h₂) := by
  intro x y hxy
  cases x with
  | inl x =>
      cases y with
      | inl y =>
          exact congrArg Sum.inl (windowSiteMap_injective o₁ h₁ hxy)
      | inr y =>
          have h := congrArg Fin.val hxy
          change o₁ + x.val = o₂ + y.val at h
          have hx := x.isLt
          omega
  | inr x =>
      cases y with
      | inl y =>
          have h := congrArg Fin.val hxy
          change o₂ + x.val = o₁ + y.val at h
          have hy := y.isLt
          omega
      | inr y =>
          exact congrArg Sum.inr (windowSiteMap_injective o₂ h₂ hxy)

private def pairWindowSiteMap {len n n' : ℕ}
    (o₁ : ℕ) (h₁ : o₁ + len ≤ n) (o₂ : ℕ) (h₂ : o₂ + len ≤ n') :
    Fin len ⊕ Fin len → Fin n ⊕ Fin n' :=
  Sum.map (windowSiteMap o₁ h₁) (windowSiteMap o₂ h₂)

private theorem pairWindowSiteMap_injective {len n n' : ℕ}
    (o₁ : ℕ) (h₁ : o₁ + len ≤ n) (o₂ : ℕ) (h₂ : o₂ + len ≤ n') :
    Function.Injective (pairWindowSiteMap o₁ h₁ o₂ h₂) := by
  intro x y hxy
  cases x with
  | inl x =>
      cases y with
      | inl y =>
          exact congrArg Sum.inl
            (windowSiteMap_injective o₁ h₁ (Sum.inl.inj hxy))
      | inr y =>
          change Sum.inl (windowSiteMap o₁ h₁ x) =
            Sum.inr (windowSiteMap o₂ h₂ y) at hxy
          cases hxy
  | inr x =>
      cases y with
      | inl y =>
          change Sum.inr (windowSiteMap o₂ h₂ x) =
            Sum.inl (windowSiteMap o₁ h₁ y) at hxy
          cases hxy
      | inr y =>
          exact congrArg Sum.inr
            (windowSiteMap_injective o₂ h₂ (Sum.inr.inj hxy))

private theorem pairWindowSiteMap_not_mem_range_left {len n n' : ℕ}
    (o₁ : ℕ) (h₁ : o₁ + len ≤ n) (o₂ : ℕ) (h₂ : o₂ + len ≤ n')
    (k : Fin n) :
    (Sum.inl k : Fin n ⊕ Fin n') ∉
        Set.range (pairWindowSiteMap o₁ h₁ o₂ h₂) ↔
      k.val < o₁ ∨ o₁ + len ≤ k.val := by
  rw [← windowSiteMap_not_mem_range o₁ h₁ k]
  constructor
  · intro h
    rintro ⟨j, hj⟩
    exact h ⟨Sum.inl j, congrArg Sum.inl hj⟩
  · intro h
    rintro ⟨j, hj⟩
    cases j with
    | inl j =>
        exact h ⟨j, Sum.inl.inj hj⟩
    | inr j =>
        change Sum.inr (windowSiteMap o₂ h₂ j) = Sum.inl k at hj
        cases hj

private theorem pairWindowSiteMap_not_mem_range_right {len n n' : ℕ}
    (o₁ : ℕ) (h₁ : o₁ + len ≤ n) (o₂ : ℕ) (h₂ : o₂ + len ≤ n')
    (k : Fin n') :
    (Sum.inr k : Fin n ⊕ Fin n') ∉
        Set.range (pairWindowSiteMap o₁ h₁ o₂ h₂) ↔
      k.val < o₂ ∨ o₂ + len ≤ k.val := by
  rw [← windowSiteMap_not_mem_range o₂ h₂ k]
  constructor
  · intro h
    rintro ⟨j, hj⟩
    exact h ⟨Sum.inr j, congrArg Sum.inr hj⟩
  · intro h
    rintro ⟨j, hj⟩
    cases j with
    | inl j =>
        change Sum.inl (windowSiteMap o₁ h₁ j) = Sum.inr k at hj
        cases hj
    | inr j =>
        exact h ⟨j, Sum.inr.inj hj⟩

private theorem windowSubmatrix_mul {ι κ : Type*} [Fintype ι] [Fintype κ]
    (e : ι ≃ κ) (A B : Matrix κ κ ℂ) :
    (A * B).submatrix e e = A.submatrix e e * B.submatrix e e := by
  ext i j
  change (∑ k : κ, A (e i) k * B k (e j)) =
    ∑ k : ι, A (e i) (e k) * B (e k) (e j)
  exact (e.sum_comp (fun k => A (e i) k * B k (e j))).symm

private theorem windowSubmatrix_mulVec {ι κ : Type*} [Fintype ι] [Fintype κ]
    (e : ι ≃ κ) (A : Matrix κ κ ℂ) (v : ι → ℂ) :
    A.submatrix e e *ᵥ v = (A *ᵥ (v ∘ e.symm)) ∘ e := by
  ext i
  change (∑ j : ι, A (e i) (e j) * v j) =
    ∑ j : κ, A (e i) j * v (e.symm j)
  simpa only [Equiv.symm_apply_apply] using
    (e.sum_comp (fun j => A (e i) j * v (e.symm j)))

private theorem windowVecNorm_comp {ι κ : Type*} [Fintype ι] [Fintype κ]
    (e : ι ≃ κ) (v : κ → ℂ) :
    vecNorm (v ∘ e) = vecNorm v := by
  have hs : vecNorm (v ∘ e) ^ 2 = vecNorm v ^ 2 := by
    rw [vecNorm_sq, vecNorm_sq]
    change (∑ i : ι, star (v (e i)) * v (e i)).re =
      (∑ i : κ, star (v i) * v i).re
    exact congrArg Complex.re
      (e.sum_comp (fun i => star (v i) * v i))
  calc
    vecNorm (v ∘ e) = Real.sqrt (vecNorm (v ∘ e) ^ 2) :=
      (Real.sqrt_sq (show 0 ≤ vecNorm (v ∘ e) from norm_nonneg _)).symm
    _ = Real.sqrt (vecNorm v ^ 2) := congrArg Real.sqrt hs
    _ = vecNorm v :=
      Real.sqrt_sq (show 0 ≤ vecNorm v from norm_nonneg _)

private theorem windowEntrySum_submatrix {ι κ : Type*} [Fintype ι] [Fintype κ]
    (e : ι ≃ κ) (A : Matrix κ κ ℂ) :
    entrySum (A.submatrix e e) = entrySum A := by
  classical
  unfold entrySum
  simp only [Matrix.submatrix_apply]
  calc
    (∑ i : ι, ∑ j : ι, ‖A (e i) (e j)‖) =
        ∑ i : ι, ∑ j : κ, ‖A (e i) j‖ := by
      apply Finset.sum_congr rfl
      intro i _
      exact e.sum_comp (fun j => ‖A (e i) j‖)
    _ = ∑ i : κ, ∑ j : κ, ‖A i j‖ :=
      e.sum_comp (fun i => ∑ j : κ, ‖A i j‖)

private theorem embedPairWindow_siteOp {d len n n' : ℕ}
    (o₁ : ℕ) (h₁ : o₁ + len ≤ n) (o₂ : ℕ) (h₂ : o₂ + len ≤ n')
    (Y : TwoCopyObs d len) :
    embedPairWindow o₁ h₁ o₂ h₂ Y =
      (siteOp (pairWindowSiteMap o₁ h₁ o₂ h₂)
        (Y.submatrix
          (Equiv.sumArrowEquivProdArrow (Fin len) (Fin len) (Fin d))
          (Equiv.sumArrowEquivProdArrow (Fin len) (Fin len) (Fin d)))).submatrix
        (Equiv.sumArrowEquivProdArrow (Fin n) (Fin n') (Fin d)).symm
        (Equiv.sumArrowEquivProdArrow (Fin n) (Fin n') (Fin d)).symm := by
  classical
  ext σ τ
  have hcond :
      (∀ k : Fin n ⊕ Fin n',
        k ∉ Set.range (pairWindowSiteMap o₁ h₁ o₂ h₂) →
          ((Equiv.sumArrowEquivProdArrow (Fin n) (Fin n') (Fin d)).symm σ) k =
            ((Equiv.sumArrowEquivProdArrow (Fin n) (Fin n') (Fin d)).symm τ) k) ↔
      ((∀ k : Fin n, (k.val < o₁ ∨ o₁ + len ≤ k.val) → σ.1 k = τ.1 k) ∧
        (∀ k : Fin n', (k.val < o₂ ∨ o₂ + len ≤ k.val) → σ.2 k = τ.2 k)) := by
    constructor
    · intro h
      constructor
      · intro k hk
        exact h (Sum.inl k)
          ((pairWindowSiteMap_not_mem_range_left o₁ h₁ o₂ h₂ k).mpr hk)
      · intro k hk
        exact h (Sum.inr k)
          ((pairWindowSiteMap_not_mem_range_right o₁ h₁ o₂ h₂ k).mpr hk)
    · rintro ⟨hleft, hright⟩ k hk
      cases k with
      | inl k =>
          exact hleft k
            ((pairWindowSiteMap_not_mem_range_left o₁ h₁ o₂ h₂ k).mp hk)
      | inr k =>
          exact hright k
            ((pairWindowSiteMap_not_mem_range_right o₁ h₁ o₂ h₂ k).mp hk)
  simp only [embedPairWindow, Matrix.submatrix_apply, siteOp, hcond]
  rfl

private theorem embedTwoWindowsRing_siteOp {d len N : ℕ}
    (o₁ : ℕ) (h₁ : o₁ + len ≤ N) (o₂ : ℕ) (h₂ : o₂ + len ≤ N)
    (Y : TwoCopyObs d len) :
    embedTwoWindowsRing o₁ h₁ o₂ h₂ Y =
      siteOp (twoWindowSiteMap o₁ h₁ o₂ h₂)
        (Y.submatrix
          (Equiv.sumArrowEquivProdArrow (Fin len) (Fin len) (Fin d))
          (Equiv.sumArrowEquivProdArrow (Fin len) (Fin len) (Fin d))) := by
  classical
  ext σ τ
  have hcond :
      (∀ k : Fin N, k ∉ Set.range (twoWindowSiteMap o₁ h₁ o₂ h₂) →
        σ k = τ k) ↔
      (∀ k : Fin N, (k.val < o₁ ∨ o₁ + len ≤ k.val) →
        (k.val < o₂ ∨ o₂ + len ≤ k.val) → σ k = τ k) := by
    constructor
    · intro h k hk₁ hk₂
      exact h k ((twoWindowSiteMap_not_mem_range o₁ h₁ o₂ h₂ k).mpr
        ⟨hk₁, hk₂⟩)
    · intro h k hk
      obtain ⟨hk₁, hk₂⟩ :=
        (twoWindowSiteMap_not_mem_range o₁ h₁ o₂ h₂ k).mp hk
      exact h k hk₁ hk₂
  simp only [embedTwoWindowsRing, siteOp, Matrix.submatrix_apply, hcond]
  rfl

theorem embedPairWindow_mul {d len n n' : ℕ} (o₁ : ℕ) (h₁ : o₁ + len ≤ n) (o₂ : ℕ) (h₂ : o₂ + len ≤ n') (Y Y' : TwoCopyObs d len) :
    embedPairWindow o₁ h₁ o₂ h₂ (Y * Y') = embedPairWindow o₁ h₁ o₂ h₂ Y * embedPairWindow o₁ h₁ o₂ h₂ Y' := by
  classical
  simp only [embedPairWindow_siteOp, windowSubmatrix_mul,
    siteOp_mul (pairWindowSiteMap_injective o₁ h₁ o₂ h₂)]

theorem embedPairWindow_conjTranspose {d len n n' : ℕ} (o₁ : ℕ) (h₁ : o₁ + len ≤ n) (o₂ : ℕ) (h₂ : o₂ + len ≤ n')
    (Y : TwoCopyObs d len) : (embedPairWindow o₁ h₁ o₂ h₂ Y)ᴴ = embedPairWindow o₁ h₁ o₂ h₂ Yᴴ := by
  classical
  ext σ τ
  have hswap :
      ((∀ k : Fin n, (k.val < o₁ ∨ o₁ + len ≤ k.val) → τ.1 k = σ.1 k) ∧
        (∀ k : Fin n', (k.val < o₂ ∨ o₂ + len ≤ k.val) → τ.2 k = σ.2 k)) ↔
      ((∀ k : Fin n, (k.val < o₁ ∨ o₁ + len ≤ k.val) → σ.1 k = τ.1 k) ∧
        (∀ k : Fin n', (k.val < o₂ ∨ o₂ + len ≤ k.val) → σ.2 k = τ.2 k)) := by
    constructor
    · intro h
      exact ⟨fun k hk => (h.1 k hk).symm, fun k hk => (h.2 k hk).symm⟩
    · intro h
      exact ⟨fun k hk => (h.1 k hk).symm, fun k hk => (h.2 k hk).symm⟩
  simp only [Matrix.conjTranspose_apply, embedPairWindow, hswap] <;>
    split_ifs <;> simp

/-- Placing an operator on two windows does not enlarge its norm, which is at most the sum of the absolute values of its entries. -/
theorem vecNorm_embedPairWindow_le {d len n n' : ℕ} (o₁ : ℕ) (h₁ : o₁ + len ≤ n) (o₂ : ℕ) (h₂ : o₂ + len ≤ n')
    (Y : TwoCopyObs d len) (v : PairConfig d n n' → ℂ) :
    vecNorm (embedPairWindow o₁ h₁ o₂ h₂ Y *ᵥ v) ≤ entrySum Y * vecNorm v := by
  classical
  let e₁ := Equiv.sumArrowEquivProdArrow (Fin len) (Fin len) (Fin d)
  let e₂ := Equiv.sumArrowEquivProdArrow (Fin n) (Fin n') (Fin d)
  let A := Y.submatrix e₁ e₁
  have hA : ∀ w, vecNorm (A *ᵥ w) ≤ entrySum Y * vecNorm w := by
    intro w
    simpa only [A, windowEntrySum_submatrix] using
      (vecNorm_mulVec_le_entrySum A w)
  have hbound := vecNorm_siteOp_mulVec_le
    (pairWindowSiteMap_injective o₁ h₁ o₂ h₂) A hA (v ∘ e₂)
  rw [embedPairWindow_siteOp, windowSubmatrix_mulVec, windowVecNorm_comp]
  simpa only [A, e₁, e₂, windowVecNorm_comp, Equiv.symm_symm] using hbound

theorem embedTwoWindowsRing_mul {d len N : ℕ} (o₁ : ℕ) (h₁ : o₁ + len ≤ N) (o₂ : ℕ) (h₂ : o₂ + len ≤ N) (hdisj : o₁ + len ≤ o₂)
    (Y Y' : TwoCopyObs d len) :
    embedTwoWindowsRing o₁ h₁ o₂ h₂ (Y * Y') = embedTwoWindowsRing o₁ h₁ o₂ h₂ Y * embedTwoWindowsRing o₁ h₁ o₂ h₂ Y' := by
  classical
  simp only [embedTwoWindowsRing_siteOp, windowSubmatrix_mul,
    siteOp_mul (twoWindowSiteMap_injective o₁ h₁ o₂ h₂ hdisj)]

theorem embedTwoWindowsRing_conjTranspose {d len N : ℕ} (o₁ : ℕ) (h₁ : o₁ + len ≤ N) (o₂ : ℕ) (h₂ : o₂ + len ≤ N)
    (Y : TwoCopyObs d len) : (embedTwoWindowsRing o₁ h₁ o₂ h₂ Y)ᴴ = embedTwoWindowsRing o₁ h₁ o₂ h₂ Yᴴ := by
  classical
  simp only [embedTwoWindowsRing_siteOp, siteOp_conjTranspose,
    Matrix.conjTranspose_submatrix]

theorem vecNorm_embedTwoWindowsRing_le {d len N : ℕ} (o₁ : ℕ) (h₁ : o₁ + len ≤ N) (o₂ : ℕ) (h₂ : o₂ + len ≤ N)
    (hdisj : o₁ + len ≤ o₂) (Y : TwoCopyObs d len) (v : (Fin N → Fin d) → ℂ) :
    vecNorm (embedTwoWindowsRing o₁ h₁ o₂ h₂ Y *ᵥ v) ≤ entrySum Y * vecNorm v := by
  classical
  rw [embedTwoWindowsRing_siteOp]
  apply vecNorm_siteOp_mulVec_le
    (twoWindowSiteMap_injective o₁ h₁ o₂ h₂ hdisj)
  intro w
  simpa only [windowEntrySum_submatrix] using
    (vecNorm_mulVec_le_entrySum
      (Y.submatrix
        (Equiv.sumArrowEquivProdArrow (Fin len) (Fin len) (Fin d))
        (Equiv.sumArrowEquivProdArrow (Fin len) (Fin len) (Fin d))) w)

private def windowMatrixUnit {ι : Type*} [DecidableEq ι] (s t : ι) :
    Matrix ι ι ℂ :=
  fun i j => if s = i then if t = j then 1 else 0 else 0

private theorem windowMatrixUnit_entrySum {ι : Type*} [Fintype ι]
    [DecidableEq ι] (s t : ι) :
    entrySum (windowMatrixUnit s t) = 1 := by
  classical
  simp [entrySum, windowMatrixUnit, apply_ite]

private theorem windowMatrixUnit_densityEval {d len : ℕ}
    (α : LocalObs d len) (s t : Fin len → Fin d) :
    densityEval α (windowMatrixUnit s t) = α t s := by
  classical
  simp [densityEval, Matrix.trace, Matrix.diag, Matrix.mul_apply,
    windowMatrixUnit, mul_ite]

private theorem windowState_unit_norm {d : ℕ} (ω : InfiniteLineState d)
    (a : ℤ) (len : ℕ) (s t : Fin len → Fin d) :
    ‖ω.eval a len (windowMatrixUnit s t)‖ ≤ 1 := by
  rw [← densityEval_stateDensityMatrix ω a len (windowMatrixUnit s t),
    windowMatrixUnit_densityEval]
  exact densityMatrix_entry_norm_le_one
    (stateDensityMatrix_isDensityMatrix ω a len) t s

private theorem windowMatrixUnit_tensor {d len : ℕ}
    (σ τ : (Fin len → Fin d) × (Fin len → Fin d)) :
    windowMatrixUnit σ τ =
      tensorTwoCopy (windowMatrixUnit σ.1 τ.1)
        (windowMatrixUnit σ.2 τ.2) := by
  classical
  rcases σ with ⟨σ₁, σ₂⟩
  rcases τ with ⟨τ₁, τ₂⟩
  ext i j
  rcases i with ⟨i₁, i₂⟩
  rcases j with ⟨j₁, j₂⟩
  by_cases hi₁ : σ₁ = i₁ <;> by_cases hi₂ : σ₂ = i₂ <;>
    by_cases hj₁ : τ₁ = j₁ <;> by_cases hj₂ : τ₂ = j₂ <;>
      simp [windowMatrixUnit, tensorTwoCopy, Matrix.kronecker_apply,
        Prod.mk.injEq, hi₁, hi₂, hj₁, hj₂]

/-- A product operator on a pair of windows is the product of the two placed operators. -/
theorem windowPair_tensor {d len n n' : ℕ}
    (o₁ : ℕ) (h₁ : o₁ + len ≤ n)
    (o₂ : ℕ) (h₂ : o₂ + len ≤ n') (A B : LocalObs d len) :
    embedPairWindow o₁ h₁ o₂ h₂ (tensorTwoCopy A B) =
      embedRingWindow o₁ h₁ A ⊗ₖ embedRingWindow o₂ h₂ B := by
  classical
  ext σ τ
  rw [Matrix.kronecker_apply]
  unfold embedPairWindow embedRingWindow tensorTwoCopy
  by_cases hl : ∀ k : Fin n, (k.val < o₁ ∨ o₁ + len ≤ k.val) → σ.1 k = τ.1 k
  · by_cases hr : ∀ k : Fin n', (k.val < o₂ ∨ o₂ + len ≤ k.val) → σ.2 k = τ.2 k
    · rw [if_pos hl, if_pos hr, if_pos ⟨hl, hr⟩]
    · rw [if_neg hr, mul_zero, if_neg fun h => hr h.2]
  · rw [if_neg hl, zero_mul, if_neg fun h => hl h.1]

private theorem windowTensor_mulVec {ι κ : Type*}
    [Fintype ι] [Fintype κ] (A : Matrix ι ι ℂ) (B : Matrix κ κ ℂ)
    (u : ι → ℂ) (v : κ → ℂ) :
    (A ⊗ₖ B) *ᵥ vecTensor u v =
      vecTensor (A *ᵥ u) (B *ᵥ v) := by
  classical
  ext x
  rcases x with ⟨i, k⟩
  simp only [Matrix.mulVec, dotProduct, vecTensor, Matrix.kronecker_apply,
    Fintype.sum_prod_type]
  rw [Finset.sum_mul]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro l _
  ring

private theorem windowTensor_dot {ι κ : Type*}
    [Fintype ι] [Fintype κ] (u u' : ι → ℂ) (v v' : κ → ℂ) :
    star (vecTensor u v) ⬝ᵥ vecTensor u' v' =
      (star u ⬝ᵥ u') * (star v ⬝ᵥ v') := by
  classical
  simp only [dotProduct, vecTensor, Pi.star_apply, star_mul,
    Fintype.sum_prod_type]
  rw [Finset.sum_mul]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro k _
  ring

private theorem windowProduct_eval {d len : ℕ}
    (α β A B : LocalObs d len) :
    twoCopyEval (tensorTwoCopy α β) (tensorTwoCopy A B) =
      densityEval α A * densityEval β B := by
  classical
  have hmul :
      tensorTwoCopy α β * tensorTwoCopy A B =
        tensorTwoCopy (α * A) (β * B) := by
    ext σ τ
    simp only [Matrix.mul_apply, tensorTwoCopy, Matrix.kronecker_apply,
      Fintype.sum_prod_type]
    rw [Finset.sum_mul]
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  unfold twoCopyEval
  rw [hmul]
  simp only [densityEval, Matrix.trace, Matrix.diag, tensorTwoCopy,
    Matrix.kronecker_apply, Fintype.sum_prod_type]
  rw [Finset.sum_mul]
  simp only [Finset.mul_sum]

private noncomputable def windowPairLinear {d len n n' : ℕ}
    (o₁ : ℕ) (h₁ : o₁ + len ≤ n) (o₂ : ℕ) (h₂ : o₂ + len ≤ n') :
    TwoCopyObs d len →ₗ[ℂ]
      Matrix (PairConfig d n n') (PairConfig d n n') ℂ where
  toFun := embedPairWindow o₁ h₁ o₂ h₂
  map_add' := by
    intro A B
    classical
    ext σ τ
    simp only [embedPairWindow, Matrix.add_apply]
    split_ifs <;> simp
  map_smul' := by
    intro a A
    classical
    ext σ τ
    simp only [embedPairWindow, Matrix.smul_apply, smul_eq_mul]
    split_ifs <;> simp

private noncomputable def windowVectorLinear {ι : Type*} [Fintype ι]
    (u v : ι → ℂ) : Matrix ι ι ℂ →ₗ[ℂ] ℂ where
  toFun A := star u ⬝ᵥ (A *ᵥ v)
  map_add' := by
    intro A B
    simp [Matrix.mulVec, dotProduct, add_mul, mul_add,
      Finset.sum_add_distrib]
  map_smul' := by
    intro a A
    simp only [Matrix.mulVec, dotProduct, Matrix.smul_apply, smul_eq_mul,
      RingHom.id_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring

private noncomputable def windowTwoCopyLinear {d len : ℕ}
    (η : TwoCopyObs d len) : TwoCopyObs d len →ₗ[ℂ] ℂ where
  toFun := twoCopyEval η
  map_add' := twoCopyEval_add η
  map_smul' := by
    intro a A
    simpa only [smul_eq_mul, RingHom.id_apply] using
      (twoCopyEval_smul η a A)

private theorem windowLinear_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L : Matrix ι ι ℂ →ₗ[ℂ] ℂ) (b : ℝ)
    (hL : ∀ i j, ‖L (windowMatrixUnit i j)‖ ≤ b) (Y : Matrix ι ι ℂ) :
    ‖L Y‖ ≤ b * entrySum Y := by
  classical
  have hY :
      Y = ∑ i : ι, ∑ j : ι, Y i j • windowMatrixUnit i j := by
    ext i j
    simp [windowMatrixUnit, Matrix.sum_apply, Matrix.smul_apply,
      smul_eq_mul, mul_ite]
  calc
    ‖L Y‖ =
        ‖L (∑ i : ι, ∑ j : ι, Y i j • windowMatrixUnit i j)‖ :=
      congrArg (fun M => ‖L M‖) hY
    _ = ‖∑ i : ι, ∑ j : ι, Y i j * L (windowMatrixUnit i j)‖ := by
      simp only [map_sum, map_smul, smul_eq_mul]
    _ ≤ ∑ i : ι, ‖∑ j : ι, Y i j * L (windowMatrixUnit i j)‖ :=
      norm_sum_le _ _
    _ ≤ ∑ i : ι, ∑ j : ι, ‖Y i j * L (windowMatrixUnit i j)‖ := by
      apply Finset.sum_le_sum
      intro i _
      exact norm_sum_le _ _
    _ ≤ ∑ i : ι, ∑ j : ι, ‖Y i j‖ * b := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hL i j) (norm_nonneg _)
    _ = b * entrySum Y := by
      simp only [entrySum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      exact mul_comm _ _

private theorem windowScalar_estimate {a b x y c : ℂ} {t : ℝ}
    (hc : ‖c‖ ≤ 1) (ht : 0 ≤ t) (ht1 : t ≤ 1)
    (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1)
    (ha : ‖a - c * x‖ ≤ t) (hb : ‖b - y‖ ≤ t) :
    ‖a * b - c * (x * y)‖ ≤ 3 * t := by
  have hcx : ‖c * x‖ ≤ 1 := by
    calc
      ‖c * x‖ = ‖c‖ * ‖x‖ := norm_mul _ _
      _ ≤ 1 * ‖x‖ :=
        mul_le_mul_of_nonneg_right hc (norm_nonneg x)
      _ ≤ 1 := by simpa only [one_mul] using hx
  have hb' : ‖b‖ ≤ t + 1 := by
    calc
      ‖b‖ = ‖(b - y) + y‖ := by congr 1; ring
      _ ≤ ‖b - y‖ + ‖y‖ := norm_add_le _ _
      _ ≤ t + 1 := add_le_add hb hy
  calc
    ‖a * b - c * (x * y)‖ =
        ‖(a - c * x) * b + (c * x) * (b - y)‖ := by
      congr 1
      ring
    _ ≤ ‖(a - c * x) * b‖ + ‖(c * x) * (b - y)‖ :=
      norm_add_le _ _
    _ = ‖a - c * x‖ * ‖b‖ + ‖c * x‖ * ‖b - y‖ := by
      rw [norm_mul, norm_mul]
    _ ≤ t * (t + 1) + 1 * t :=
      add_le_add
        (mul_le_mul ha hb' (norm_nonneg b) ht)
        (mul_le_mul hcx hb (norm_nonneg (b - y)) (by norm_num))
    _ ≤ 3 * t := by
      nlinarith [mul_nonneg ht (sub_nonneg.mpr ht1)]

/-- **Windows of product vectors.** If a functional of the first ring is close to `c ω` in its window and the second vector looks like `ω`, then the
product looks like `c (ω ⊗ ω)` in the pair of windows. -/
theorem pair_window_close {d : ℕ} (ω : InfiniteLineState d) (K n n' : ℕ) (o₁ : ℕ) (h₁ : o₁ + (2 * K + 1) ≤ n)
    (o₂ : ℕ) (h₂ : o₂ + (2 * K + 1) ≤ n') (u u' : (Fin n → Fin d) → ℂ) (v : (Fin n' → Fin d) → ℂ) (c : ℂ) (hc : ‖c‖ ≤ 1)
    (t : ℝ) (ht : 0 ≤ t) (ht1 : t ≤ 1)
    (hu : ∀ A : LocalObs d (2 * K + 1),
      ‖star u ⬝ᵥ (embedRingWindow o₁ h₁ A *ᵥ u') - c * ω.eval (-(K : ℤ)) (2 * K + 1) A‖ ≤ t * entrySum A)
    (hv : ∀ A : LocalObs d (2 * K + 1),
      ‖star v ⬝ᵥ (embedRingWindow o₂ h₂ A *ᵥ v) - ω.eval (-(K : ℤ)) (2 * K + 1) A‖ ≤ t * entrySum A)
    (Y : TwoCopyObs d (2 * K + 1)) :
    ‖star (vecTensor u v) ⬝ᵥ (embedPairWindow o₁ h₁ o₂ h₂ Y *ᵥ vecTensor u' v) - c * twoCopyEval (prodDensity ω K) Y‖ ≤
      3 * t * entrySum Y := by
  classical
  let E := windowVectorLinear (vecTensor u v) (vecTensor u' v)
  let P := windowPairLinear (d := d) o₁ h₁ o₂ h₂
  let D := windowTwoCopyLinear (prodDensity ω K)
  let L : TwoCopyObs d (2 * K + 1) →ₗ[ℂ] ℂ := E.comp P - c • D
  change ‖L Y‖ ≤ (3 * t) * entrySum Y
  refine windowLinear_bound L (3 * t) ?_ Y
  intro σ τ
  change
    ‖star (vecTensor u v) ⬝ᵥ
        (embedPairWindow o₁ h₁ o₂ h₂ (windowMatrixUnit σ τ) *ᵥ
          vecTensor u' v) -
      c * twoCopyEval (prodDensity ω K) (windowMatrixUnit σ τ)‖ ≤
      3 * t
  simp only [windowMatrixUnit_tensor, windowPair_tensor,
    windowTensor_mulVec, windowTensor_dot, prodDensity,
    windowProduct_eval, densityEval_stateDensityMatrix]
  apply windowScalar_estimate hc ht ht1
  · exact windowState_unit_norm ω (-(K : ℤ)) (2 * K + 1) σ.1 τ.1
  · exact windowState_unit_norm ω (-(K : ℤ)) (2 * K + 1) σ.2 τ.2
  · simpa only [windowMatrixUnit_entrySum, mul_one] using
      (hu (windowMatrixUnit σ.1 τ.1))
  · simpa only [windowMatrixUnit_entrySum, mul_one] using
      (hv (windowMatrixUnit σ.2 τ.2))

end UniqueGroundState1DSpectralGap
