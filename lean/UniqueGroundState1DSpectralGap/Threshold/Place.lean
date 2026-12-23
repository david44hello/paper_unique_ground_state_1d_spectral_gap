-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import UniqueGroundState1DSpectralGap.Joining.RingGap

@[expose] public section

namespace UniqueGroundState1DSpectralGap

open scoped BigOperators Matrix ComplexOrder Kronecker

/-! # Exchange of the two copies and windows inside windows

The lower test puts the infinite line into the first copy and the finite ring into the second one. In the joined ring the order is
the other way round, so the two copies are exchanged. -/

/-- The operator with its two copies exchanged. -/
def swapCopies {d len : ℕ} (Y : TwoCopyObs d len) : TwoCopyObs d len := Y.submatrix Prod.swap Prod.swap

section Swap
variable {d len : ℕ}

theorem swapCopies_add (Y Y' : TwoCopyObs d len) : swapCopies (Y + Y') = swapCopies Y + swapCopies Y' := rfl

theorem swapCopies_sub (Y Y' : TwoCopyObs d len) : swapCopies (Y - Y') = swapCopies Y - swapCopies Y' := rfl

theorem swapCopies_smul (c : ℂ) (Y : TwoCopyObs d len) : swapCopies (c • Y) = c • swapCopies Y := rfl

theorem swapCopies_sum {ι : Type*} (s : Finset ι) (Y : ι → TwoCopyObs d len) :
    swapCopies (∑ i ∈ s, Y i) = ∑ i ∈ s, swapCopies (Y i) := by
  ext σ τ
  simp only [swapCopies, Matrix.submatrix_apply, Matrix.sum_apply]

theorem swapCopies_mul (Y Y' : TwoCopyObs d len) : swapCopies (Y * Y') = swapCopies Y * swapCopies Y' :=
  (Matrix.submatrix_mul_equiv Y Y' Prod.swap (Equiv.prodComm _ _) Prod.swap).symm

theorem swapCopies_tensorTwoCopy (A B : LocalObs d len) : swapCopies (tensorTwoCopy A B) = tensorTwoCopy B A := by
  ext σ τ
  exact mul_comm _ _

theorem swapCopies_embedTwoCopySub {N : ℕ} (o : ℕ) (h : o + len ≤ N) (Y : TwoCopyObs d len) :
    swapCopies (embedTwoCopySub o h Y) = embedTwoCopySub o h (swapCopies Y) := by
  ext σ τ
  simp only [swapCopies, Matrix.submatrix_apply, embedTwoCopySub, Prod.fst_swap, Prod.snd_swap]
  refine if_congr ?_ rfl rfl
  exact forall_congr' fun _ => imp_congr_right fun _ => and_comm

end Swap

theorem swapCopies_localSumHam (d r k : ℕ) (p : LocalObs d r) : swapCopies (localSumHam d r k p) = localSumHam d r k p := by
  simp only [localSumHam, swapCopies_add, swapCopies_tensorTwoCopy]
  exact add_comm _ _

theorem swapCopies_localEmbedCrossTerm {d r k : ℕ} (hr : 1 ≤ r) (j : Fin (r - 1)) (lc rc : Bool) (p : LocalObs d r) :
    swapCopies (localEmbedCrossTerm (k := k) hr j lc rc p) = localEmbedCrossTerm hr j (!lc) (!rc) p := by
  ext σ τ
  simp only [swapCopies, Matrix.submatrix_apply, localEmbedCrossTerm, Prod.fst_swap, Prod.snd_swap]
  have hcopy : ∀ s : ℕ, (if s < k + r then !lc else !rc) = !(if s < k + r then lc else rc) := fun s => by split_ifs <;> rfl
  have hread : ∀ (s : ℕ) {α : Type} (x y : α), (if (if s < k + r then lc else rc) = true then x else y) =
      if (if s < k + r then !lc else !rc) = true then y else x := fun s α x y => by
    rw [hcopy]; cases (if s < k + r then lc else rc) <;> rfl
  have hreadP : ∀ (s : ℕ) (x y : Prop), (if (if s < k + r then lc else rc) = true then x else y) =
      if (if s < k + r then !lc else !rc) = true then y else x := fun s x y => by
    rw [hcopy]; cases (if s < k + r then lc else rc) <;> rfl
  refine if_congr ?_ ?_ rfl
  · refine forall_congr' fun s => and_congr (imp_congr_right fun _ => and_comm) (imp_congr_right fun _ => ?_)
    rw [hreadP]
    exact Iff.rfl
  · congr 1 <;> · funext i; exact hread _ _ _

theorem swapCopies_localCrossDiff (d r k : ℕ) (hr : 1 ≤ r) (p : LocalObs d r) :
    swapCopies (localCrossDiff d r k hr p) = localCrossDiff d r k hr p := by
  simp only [localCrossDiff, swapCopies_sum, swapCopies_sub, swapCopies_add, swapCopies_localEmbedCrossTerm, Bool.not_true,
    Bool.not_false]
  refine Finset.sum_congr rfl fun j _ => ?_
  abel

theorem joinX_swapCopies (spec : SpinChainSpec) (k : ℕ) (X : TwoCopyObs spec.d (2 * k + 1)) :
    joinX spec k (swapCopies X) = swapCopies (joinX spec k X) :=
  (swapCopies_embedTwoCopySub _ _ X).symm

theorem joinZ_swapCopies (spec : SpinChainSpec) (k : ℕ) (X : TwoCopyObs spec.d (2 * k + 1)) :
    joinZ spec k (swapCopies X) = swapCopies (joinZ spec k X) := by
  unfold joinZ
  rw [swapCopies_add, swapCopies_sub, swapCopies_mul, swapCopies_mul, swapCopies_mul, swapCopies_localSumHam,
    swapCopies_localCrossDiff, joinX_swapCopies]

/-! ### Windows inside windows -/

theorem embedPairWindow_congr {d len n n' o₁ o₁' o₂ o₂' : ℕ} (e₁ : o₁ = o₁') (e₂ : o₂ = o₂') (h₁ : o₁ + len ≤ n)
    (h₁' : o₁' + len ≤ n) (h₂ : o₂ + len ≤ n') (h₂' : o₂' + len ≤ n') (Y : TwoCopyObs d len) :
    embedPairWindow o₁ h₁ o₂ h₂ Y = embedPairWindow o₁' h₁' o₂' h₂' Y := by
  subst e₁ e₂; rfl

theorem embedTwoWindowsRing_congr' {d len n o₁ o₁' o₂ o₂' : ℕ} (e₁ : o₁ = o₁') (e₂ : o₂ = o₂') (h₁ : o₁ + len ≤ n)
    (h₁' : o₁' + len ≤ n) (h₂ : o₂ + len ≤ n) (h₂' : o₂' + len ≤ n) (Y : TwoCopyObs d len) :
    embedTwoWindowsRing o₁ h₁ o₂ h₂ Y = embedTwoWindowsRing o₁' h₁' o₂' h₂' Y := by
  subst e₁ e₂; rfl

open Joinring in
theorem embedPairWindow_embedTwoCopySub {d len L n n' : ℕ} (o₁ : ℕ) (h₁ : o₁ + L ≤ n) (o₂ : ℕ) (h₂ : o₂ + L ≤ n') (o : ℕ)
    (h : o + len ≤ L) (Y : TwoCopyObs d len) :
    embedPairWindow o₁ h₁ o₂ h₂ (embedTwoCopySub o h Y) =
      embedPairWindow (o₁ + o) (by omega) (o₂ + o) (by omega) Y := by
  rw [embedPairWindow_eq, embedPairWindow_eq, embedTwoCopySub_eq]
  change win _ (pairOp _ _) = pairOp _ _
  rw [win_pairOp (pairWin_injective o₁ h₁ o₂ h₂)]
  congr 1
  funext x
  rcases x with x | x
  · exact congrArg Sum.inl (Fin.ext (by simp only [shift]; omega))
  · exact congrArg Sum.inr (Fin.ext (by simp only [shift]; omega))

open Joinring in
theorem embedTwoWindowsRing_embedTwoCopySub {d len L n : ℕ} (o₁ : ℕ) (h₁ : o₁ + L ≤ n) (o₂ : ℕ) (h₂ : o₂ + L ≤ n)
    (hsep : o₁ + L ≤ o₂) (o : ℕ) (h : o + len ≤ L) (Y : TwoCopyObs d len) :
    embedTwoWindowsRing o₁ h₁ o₂ h₂ (embedTwoCopySub o h Y) =
      embedTwoWindowsRing (o₁ + o) (by omega) (o₂ + o) (by omega) Y := by
  have hinj : Function.Injective (Sum.elim (shift o₁ h₁) (shift o₂ h₂)) := by
    refine (shift_injective o₁ h₁).sumElim (shift_injective o₂ h₂) fun i j hij => ?_
    have := congrArg Fin.val hij
    have hi := i.isLt
    simp only [shift] at this
    omega
  rw [embedTwoWindowsRing_eq, embedTwoWindowsRing_eq, embedTwoCopySub_eq]
  change siteOp _ (flat (pairOp _ _)) = _
  rw [flat_pairOp, siteOp_comp _ hinj]
  congr 1
  funext x
  rcases x with x | x
  · exact Fin.ext (by simp only [shift, pairWin, Function.comp_apply, Sum.map_inl, Sum.elim_inl]; omega)
  · exact Fin.ext (by simp only [shift, pairWin, Function.comp_apply, Sum.map_inr, Sum.elim_inr]; omega)

/-- Exchanging the copies is the same as exchanging the two windows. -/
theorem embedTwoWindowsRing_swapCopies {d len n : ℕ} (o₁ : ℕ) (h₁ : o₁ + len ≤ n) (o₂ : ℕ) (h₂ : o₂ + len ≤ n)
    (Y : TwoCopyObs d len) :
    embedTwoWindowsRing o₁ h₁ o₂ h₂ (swapCopies Y) = embedTwoWindowsRing o₂ h₂ o₁ h₁ Y := by
  ext σ τ
  simp only [embedTwoWindowsRing, swapCopies, Matrix.submatrix_apply, Prod.swap_prod_mk]
  refine if_congr ?_ rfl rfl
  exact forall_congr' fun _ => ⟨fun h a b => h b a, fun h a b => h b a⟩

/-- The window of the test: `X` at the centre of `[-2m, 2m]` is `joinX` in the middle. -/
theorem embedTwoWindow_eq_joinX (spec : SpinChainSpec) {k m : ℕ} (hkm : k ≤ m) (hrm : spec.r ≤ m)
    (X : TwoCopyObs spec.d (2 * k + 1)) :
    embedTwoWindow hkm X = embedTwoCopySub (2 * m - (k + spec.r)) (by omega) (joinX spec k X) := by
  rw [embedTwoWindow_eq_embedTwoCopySub, joinX, embedTwoCopySub_comp]
  exact embedTwoCopySub_congr (by omega) _ _ X

/-- The residual of the test is `joinZ` in the middle of the window. -/
theorem twoWindowZ_eq_joinZ (spec : SpinChainSpec) {k m : ℕ} (hkm : k ≤ m) (hrm : spec.r ≤ m)
    (X : TwoCopyObs spec.d (2 * k + 1)) :
    twoWindowZ spec.d spec.r k m spec.hr hrm hkm spec.p X =
      embedTwoCopySub (2 * m - (k + spec.r)) (by omega) (joinZ spec k X) :=
  twoWindowZ_eq_embedTwoCopySub_of_le spec.hr hkm hrm spec.p X

end UniqueGroundState1DSpectralGap
