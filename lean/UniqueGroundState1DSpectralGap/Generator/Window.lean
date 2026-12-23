-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import UniqueGroundState1DSpectralGap.Defs.RingGap
public import UniqueGroundState1DSpectralGap.Proofs.Sec3_ReconnectionMath

@[expose] public section

namespace UniqueGroundState1DSpectralGap

open scoped BigOperators Matrix ComplexOrder

/-! # The commutator does not depend on the window -/

/-- Extending configurations by a common value outside a window proves injectivity
of the window embedding. -/
private theorem window_embedSubinterval_injective {d len n : ℕ}
    (hd : 0 < d) (off : ℕ) (hbound : off + len ≤ n) :
    Function.Injective
      (fun A : LocalObs d len => embedSubinterval off hbound A) := by
  classical
  let lift (σ : Fin len → Fin d) : Fin n → Fin d := fun k =>
    if hk : off ≤ k.val ∧ k.val < off + len then
      σ ⟨k.val - off, by omega⟩
    else ⟨0, hd⟩
  have hlift (σ : Fin len → Fin d) (j : Fin len) :
      lift σ ⟨off + j.val, by omega⟩ = σ j := by
    have hin : off ≤ off + j.val ∧ off + j.val < off + len := by omega
    dsimp only [lift]
    rw [dif_pos hin]
    apply congrArg σ
    apply Fin.ext
    dsimp
    omega
  intro A B hAB
  funext σ τ
  have hout : ∀ k : Fin n,
      (k.val < off ∨ off + len ≤ k.val) → lift σ k = lift τ k := by
    intro k hk
    have hnot : ¬ (off ≤ k.val ∧ k.val < off + len) := by omega
    simp only [lift, dif_neg hnot]
  have hσ :
      (fun j : Fin len => lift σ ⟨off + j.val, by omega⟩) = σ := by
    funext j
    exact hlift σ j
  have hτ :
      (fun j : Fin len => lift τ ⟨off + j.val, by omega⟩) = τ := by
    funext j
    exact hlift τ j
  have hentry (C : LocalObs d len) :
      embedSubinterval off hbound C (lift σ) (lift τ) = C σ τ := by
    dsimp only [embedSubinterval]
    rw [if_pos hout, hσ, hτ]
  have h := congrArg (fun C : LocalObs d n => C (lift σ) (lift τ)) hAB
  exact (hentry A).symm.trans (h.trans (hentry B))

/-- The commutator with an operator that is seen in a larger window is the commutator, seen in the larger window. -/
theorem localCommutator_shiftEmbed (spec : SpinChainSpec) (l m r' : ℕ) (X : LocalObs spec.d m) :
    localCommutator spec (l + m + r') (shiftEmbed l m r' X) =
      embedSubinterval l (by omega : l + ((spec.r - 1) + m + (spec.r - 1)) ≤ (spec.r - 1) + (l + m + r') + (spec.r - 1))
        (localCommutator spec m X) := by
  let pad := spec.r - 1
  let big := pad + (l + m + r') + pad
  let small := pad + m + pad
  let n := spec.r + big + spec.r
  have hr : 1 ≤ spec.r := spec.hr
  have hd : 0 < spec.d := by
    have := spec.hd
    omega
  have hn : 0 < n := by
    dsimp only [n]
    omega
  have hB : spec.r + big ≤ n := by
    dsimp only [n]
    omega
  have hS : (spec.r + l) + small ≤ n := by
    dsimp only [n, big, small]
    omega
  let H := ringHamiltonian spec n hn (OnSiteSymmetry.one spec)
  let XB : LocalObs spec.d n :=
    embedSubinterval spec.r hB
      (shiftEmbed pad (l + m + r') pad (shiftEmbed l m r' X))
  let XS : LocalObs spec.d n :=
    embedSubinterval (spec.r + l) hS (shiftEmbed pad m pad X)
  have hXS : XB = XS := by
    dsimp only [XB, XS]
    simp only [shiftEmbed_eq_embedSubinterval, embedSubinterval_comp]
    apply embedSubinterval_congr
    omega
  have hcommB :
      H * XB - XB * H =
        embedSubinterval spec.r hB
          (localCommutator spec (l + m + r') (shiftEmbed l m r' X)) := by
    simpa only [H, XB, ← embedSubinterval_eq_embedRingWindow] using
      (embedRingWindow_localCommutator spec (l + m + r') spec.r n hn
        (by omega)
        (by
          dsimp only [n, big, pad]
          omega)
        (OnSiteSymmetry.one spec) (shiftEmbed l m r' X))
  have hcommS :
      H * XS - XS * H =
        embedSubinterval (spec.r + l) hS (localCommutator spec m X) := by
    simpa only [H, XS, ← embedSubinterval_eq_embedRingWindow] using
      (embedRingWindow_localCommutator spec m (spec.r + l) n hn
        (by omega)
        (by
          dsimp only [n, big, pad]
          omega)
        (OnSiteSymmetry.one spec) X)
  apply (window_embedSubinterval_injective hd spec.r hB)
  dsimp only
  rw [embedSubinterval_comp]
  calc
    _ = H * XB - XB * H := hcommB.symm
    _ = H * XS - XS * H := by rw [hXS]
    _ = _ := hcommS

end UniqueGroundState1DSpectralGap
