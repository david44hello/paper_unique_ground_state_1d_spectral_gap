-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import UniqueGroundState1DSpectralGap.Defs.RingGap
public import UniqueGroundState1DSpectralGap.Joining.Gns
public import UniqueGroundState1DSpectralGap.Joining.ProductState
public import Mathlib.Analysis.InnerProductSpace.LinearPMap

@[expose] public section

namespace UniqueGroundState1DSpectralGap

open scoped BigOperators Matrix ComplexOrder

/-! # Every state has a cyclic representation

The representation of one line lives on the closed subspace that the operators of the first line generate in the cyclic
representation of `ω ⊗ ω`. -/

namespace Linerep

open Joinoperator

variable {d : ℕ} {ω : InfiniteLineState d} (G : TwoCopyGns ω)

theorem embed_self {m : ℕ} (o : ℕ) (ho : o = 0) (h : o + m ≤ m) (X : LocalObs d m) : embedSubinterval o h X = X := by
  subst ho
  ext σ τ
  unfold embedSubinterval
  rw [if_pos fun k hk => absurd k.isLt (by omega)]
  have key : ∀ ρ : Fin m → Fin d, (fun j : Fin m => ρ ⟨0 + j.val, by omega⟩) = ρ := fun ρ =>
    funext fun j => congrArg ρ (Fin.ext (Nat.zero_add _))
  exact congrArg₂ X (key σ) (key τ)

/-- An operator of the first line in the window `[-K, K]`. -/
noncomputable def first (K : ℕ) (Z : LocalObs d (2 * K + 1)) : G.H →L[ℂ] G.H := G.π K (tensorTwoCopy Z 1)

theorem first_embed (K j : ℕ) (Z : LocalObs d (2 * K + 1)) :
    first G (K + j) (embedSubinterval j (by omega : j + (2 * K + 1) ≤ 2 * (K + j) + 1) Z) = first G K Z := by
  unfold first
  rw [← G.π_embed K j, embedTwoCopySub_tensorTwoCopy, embedSubinterval_one]

theorem first_place_le {K K' : ℕ} (hle : K ≤ K') {a : ℤ} {m : ℕ} (h : Fits K a m) (h' : Fits K' a m) (X : LocalObs d m) :
    first G K' (place K' a m h' X) = first G K (place K a m h X) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hle
  rw [← place_embed h j h', first_embed]

theorem fits_big (a : ℤ) (m : ℕ) : Fits (a.natAbs + m) a m := by constructor <;> omega

/-- An operator of the first line in the window `[a, a + m - 1]`. -/
noncomputable def act (a : ℤ) (m : ℕ) (X : LocalObs d m) : G.H →L[ℂ] G.H :=
  first G (a.natAbs + m) (place (a.natAbs + m) a m (fits_big a m) X)

theorem act_eq {K : ℕ} {a : ℤ} {m : ℕ} (h : Fits K a m) (X : LocalObs d m) : act G a m X = first G K (place K a m h X) := by
  have h' : Fits (K + (a.natAbs + m)) a m := by constructor <;> omega
  unfold act
  rw [← first_place_le G (Nat.le_add_right K _) h h', ← first_place_le G (Nat.le_add_left _ K) (fits_big a m) h']

theorem fits_self (K : ℕ) : Fits K (-(K : ℤ)) (2 * K + 1) := by constructor <;> omega

theorem act_self (K : ℕ) (Z : LocalObs d (2 * K + 1)) : act G (-(K : ℤ)) (2 * K + 1) Z = first G K Z := by
  rw [act_eq G (fits_self K)]
  congr 1
  exact embed_self _ (by omega) _ Z

theorem first_mul (K : ℕ) (Z Z' : LocalObs d (2 * K + 1)) : first G K (Z * Z') = first G K Z * first G K Z' := by
  unfold first
  rw [← G.π_mul, tensor_mul, Matrix.one_mul]

theorem act_add (a : ℤ) (m : ℕ) (X Y : LocalObs d m) : act G a m (X + Y) = act G a m X + act G a m Y := by
  unfold act first place
  rw [embedSubinterval_add, tensor_add_left, map_add]

theorem act_smul (a : ℤ) (m : ℕ) (c : ℂ) (X : LocalObs d m) : act G a m (c • X) = c • act G a m X := by
  unfold act first place
  rw [embedSubinterval_smul, tensor_smul_left, map_smul]

theorem act_one (a : ℤ) (m : ℕ) : act G a m 1 = 1 := by
  unfold act first
  rw [place_one, tensor_one, G.π_one]

theorem act_mul (a : ℤ) (m : ℕ) (X Y : LocalObs d m) : act G a m (X * Y) = act G a m X * act G a m Y := by
  unfold act place
  rw [embedSubinterval_mul, first_mul]

theorem act_star (a : ℤ) (m : ℕ) (X : LocalObs d m) (u v : G.H) :
    Inner.inner ℂ u (act G a m Xᴴ v) = Inner.inner ℂ (act G a m X u) v := by
  unfold act first place
  rw [← G.π_star, tensor_conjTranspose, embedSubinterval_conjTranspose, Matrix.conjTranspose_one]

theorem act_shiftEmbed (a : ℤ) (l m r : ℕ) (X : LocalObs d m) :
    act G (a - l) (l + m + r) (shiftEmbed l m r X) = act G a m X := by
  have h : Fits ((a - l).natAbs + (l + m + r)) a m := by constructor <;> omega
  rw [act_eq G (fits_big (a - l) (l + m + r)), act_eq G h, place_shift _ h]

theorem act_state (a : ℤ) (m : ℕ) (X : LocalObs d m) : Inner.inner ℂ G.Φ (act G a m X G.Φ) = ω.eval a m X := by
  unfold act first
  rw [G.π_state, eval_prodDensity_tensor, eval_place, ω.map_one, mul_one]

/-- The vectors that the first line generates. -/
noncomputable def lineSpace : Submodule ℂ G.H :=
  Submodule.span ℂ { u | ∃ (a : ℤ) (m : ℕ) (X : LocalObs d m), act G a m X G.Φ = u }

theorem act_mem_lineSpace (a : ℤ) (m : ℕ) (X : LocalObs d m) : act G a m X G.Φ ∈ lineSpace G :=
  Submodule.subset_span ⟨a, m, X, rfl⟩

theorem act_mapsTo (a : ℤ) (m : ℕ) (X : LocalObs d m) : ∀ u ∈ lineSpace G, act G a m X u ∈ lineSpace G := by
  have h : (lineSpace G).map (act G a m X).toLinearMap ≤ lineSpace G := by
    refine (Submodule.map_span_le _ _ _).mpr ?_
    rintro _ ⟨a', m', Y, rfl⟩
    have h1 : Fits ((a.natAbs + m) + (a'.natAbs + m')) a m := by constructor <;> omega
    have h2 : Fits ((a.natAbs + m) + (a'.natAbs + m')) a' m' := by constructor <;> omega
    change act G a m X (act G a' m' Y G.Φ) ∈ lineSpace G
    rw [act_eq G h1, act_eq G h2, ← ContinuousLinearMap.mul_apply, ← first_mul, ← act_self]
    exact act_mem_lineSpace G _ _ _
  exact fun u hu => h ⟨u, hu, rfl⟩

theorem act_mapsTo_closure (a : ℤ) (m : ℕ) (X : LocalObs d m) :
    ∀ u ∈ (lineSpace G).topologicalClosure, act G a m X u ∈ (lineSpace G).topologicalClosure := fun _ hu =>
  Set.MapsTo.closure (act_mapsTo G a m X) (act G a m X).continuous hu

theorem Φ_mem : G.Φ ∈ (lineSpace G).topologicalClosure := by
  refine Submodule.le_topologicalClosure _ ?_
  have h := act_mem_lineSpace G 0 0 1
  rwa [act_one] at h

/-- The action on the closed subspace. -/
noncomputable def lineAct (a : ℤ) (m : ℕ) (X : LocalObs d m) :
    (lineSpace G).topologicalClosure →L[ℂ] (lineSpace G).topologicalClosure :=
  ((act G a m X).comp (lineSpace G).topologicalClosure.subtypeL).codRestrict _ fun u => act_mapsTo_closure G a m X u u.2

theorem coe_lineAct (a : ℤ) (m : ℕ) (X : LocalObs d m) (u : (lineSpace G).topologicalClosure) :
    ((lineAct G a m X u : (lineSpace G).topologicalClosure) : G.H) = act G a m X u := rfl

end Linerep

open Linerep in
theorem exists_lineRepresentation {d : ℕ} (ω : InfiniteLineState d) : Nonempty (LineRepresentation ω) := by
  obtain ⟨G⟩ := exists_twoCopyGns ω
  have hcomplete : CompleteSpace (lineSpace G).topologicalClosure :=
    (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  refine ⟨{
    H := (lineSpace G).topologicalClosure
    complete := hcomplete
    Ω := ⟨G.Φ, Φ_mem G⟩
    π := fun a m =>
      { toFun := lineAct G a m
        map_add' := fun X Y => ContinuousLinearMap.ext fun u => Subtype.ext (by
          rw [coe_lineAct, act_add]
          rfl)
        map_smul' := fun c X => ContinuousLinearMap.ext fun u => Subtype.ext (by
          rw [coe_lineAct, act_smul]
          rfl) }
    π_one := fun a m => ContinuousLinearMap.ext fun u => Subtype.ext (by
      change ((lineAct G a m 1 u : (lineSpace G).topologicalClosure) : G.H) = u
      rw [coe_lineAct, act_one]
      rfl)
    π_mul := fun a m X Y => ContinuousLinearMap.ext fun u => Subtype.ext (by
      change ((lineAct G a m (X * Y) u : (lineSpace G).topologicalClosure) : G.H) = act G a m X (act G a m Y u)
      rw [coe_lineAct, act_mul]
      rfl)
    π_star := fun a m X u v => act_star G a m X u v
    π_shiftEmbed := fun a l m r X => ContinuousLinearMap.ext fun u => Subtype.ext (by
      change ((lineAct G (a - l) (l + m + r) (shiftEmbed l m r X) u : (lineSpace G).topologicalClosure) : G.H) = act G a m X u
      rw [coe_lineAct, act_shiftEmbed])
    π_state := fun a m X => act_state G a m X
    cyclic := fun u hu => ?_ }⟩
  have h1 : ∀ v ∈ (lineSpace G).topologicalClosure, (Inner.inner ℂ (u : G.H) v : ℂ) = 0 := by
    have h2 : (lineSpace G : Set G.H) ⊆ { v | (Inner.inner ℂ (u : G.H) v : ℂ) = 0 } := by
      intro v hv
      have h3 : lineSpace G ≤ LinearMap.ker (innerSL ℂ (u : G.H)).toLinearMap := by
        refine Submodule.span_le.mpr ?_
        rintro _ ⟨a, m, X, rfl⟩
        exact hu a m X
      exact h3 hv
    exact fun v hv => closure_minimal h2 (isClosed_eq (by fun_prop) continuous_const) hv
  exact Subtype.ext (inner_self_eq_zero.mp (h1 u u.2))

end UniqueGroundState1DSpectralGap
