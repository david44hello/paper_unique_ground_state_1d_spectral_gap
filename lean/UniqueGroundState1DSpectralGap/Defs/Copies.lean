-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import UniqueGroundState1DSpectralGap.Defs.Windows
public import UniqueGroundState1DSpectralGap.Paper.Definitions
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

@[expose] public section

namespace UniqueGroundState1DSpectralGap

open scoped BigOperators Matrix ComplexOrder
open Filter Topology

/-! This file defines reduced matrices and two-copy operators for spin chains.
It includes `vectorRingMarginal` and `doubledGroundIsometry`. It proves `localEmbedCrossTerm_bound` and `localSumHam_bound`. -/

/-! ### Part 1: Shared Pure Finite-Dimensional & Hilbert-Space Definitions (Sections 2, 3, 5) -/

/-- Partial-trace matrix `Tr_{env}(|v⟩⟨v|)` of an arbitrary ring vector `v` on `[off, off + len)`
(trace equals the sum of squared moduli of the entries `(star v ⬝ᵥ v).re`; defines a normalized
reduced density matrix when that sum equals `1`). -/
def vectorRingMarginal {d len n : ℕ} (off : ℕ) (_hbound : off + len ≤ n)
    (v : (Fin n → Fin d) → ℂ) : LocalObs d len :=
  fun σ τ =>
    ∑ env : { k : Fin n // k.val < off ∨ off + len ≤ k.val } → Fin d,
      let lift (c : Fin len → Fin d) : Fin n → Fin d := fun k =>
        if hk : off ≤ k.val ∧ k.val < off + len then c ⟨k.val - off, by omega⟩
        else env ⟨k, by omega⟩
      v (lift σ) * star (v (lift τ))

/-- `doubledGroundIsometry` sends a vector to its tensor product with the complex conjugate of a fixed vector.
Its adjoint product is the squared norm of the fixed vector times the identity.
It is an isometry when the fixed vector has norm one. -/
def doubledGroundIsometry {d L : ℕ} (ψ : (Fin L → Fin d) → ℂ) :
    Matrix (Fin L → Fin (d * d)) (Fin L → Fin d) ℂ :=
  fun σ τ =>
    if (doubledRingConfigEquiv d L σ).1 = τ then
      star (ψ (doubledRingConfigEquiv d L σ).2)
    else 0

/-- Two ring gate layers agree on a region `R : Finset (Fin n)` iff their sublists of gates
intersecting `R` are permutations of each other. -/
def RingGateLayer.AgreesOnRegion {dDbl n : ℕ} {hn : 0 < n}
    (L₁ L₂ : RingGateLayer dDbl n hn) (R : Finset (Fin n)) : Prop :=
  (L₁.gates.filter (fun g => decide (¬ Disjoint (g.arc hn) R))).Perm
    (L₂.gates.filter (fun g => decide (¬ Disjoint (g.arc hn) R)))

/-- Microscopic defect number operator `N_L^{micro}` on `L` sites of local dimension `dDbl`. -/
def microDefectOp {dDbl : ℕ} (hdDbl : 0 < dDbl) (L : ℕ) : LocalObs dDbl L :=
  let z0 : Fin dDbl := ⟨0, hdDbl⟩
  fun σ τ => if σ = τ then ((Finset.univ.filter (fun k : Fin L => σ k ≠ z0)).card : ℂ) else 0

/-- Microscopic rank-1 vacuum projection `|0^L⟩⟨0^L|` on `L` sites of local dimension `dDbl`. -/
def microVacProj {dDbl : ℕ} (hdDbl : 0 < dDbl) (L : ℕ) : LocalObs dDbl L :=
  let vac : Fin L → Fin dDbl := fun _ => ⟨0, hdDbl⟩
  fun σ τ => if σ = vac ∧ τ = vac then 1 else 0

/-! ### Part 2: Two-copy operators for Sections 3 and 7 -/

/-- Embed a two-copy observable on `len` sites into `N` sites starting at `off`. -/
def embedTwoCopySub {d len N : ℕ} (off : ℕ) (hoff : off + len ≤ N)
    (Y : TwoCopyObs d len) : TwoCopyObs d N :=
  fun σ τ =>
    if (∀ s : Fin N, (s.val < off ∨ off + len ≤ s.val) → σ.1 s = τ.1 s ∧ σ.2 s = τ.2 s) then
      Y (fun j => σ.1 ⟨off + j.val, Nat.lt_of_lt_of_le (Nat.add_lt_add_left j.isLt off) hoff⟩,
         fun j => σ.2 ⟨off + j.val, Nat.lt_of_lt_of_le (Nat.add_lt_add_left j.isLt off) hoff⟩)
        (fun j => τ.1 ⟨off + j.val, Nat.lt_of_lt_of_le (Nat.add_lt_add_left j.isLt off) hoff⟩,
         fun j => τ.2 ⟨off + j.val, Nat.lt_of_lt_of_le (Nat.add_lt_add_left j.isLt off) hoff⟩)
    else 0

/-- Tensor product of two single-copy local observables `A ⊗ B`. -/
def tensorTwoCopy {d len : ℕ} (A B : LocalObs d len) : TwoCopyObs d len :=
  fun σ τ => A σ.1 τ.1 * B σ.2 τ.2

theorem localEmbedCrossTerm_bound {r k : ℕ} (j : Fin (r - 1)) (i : Fin r) :
    (k + r) - (r - 1) + j.val + i.val < 2 * (k + r) + 1 :=
  have h1 : (k + r) - (r - 1) + j.val < k + r :=
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left j.isLt _)
      (Nat.le_of_eq (Nat.sub_add_cancel (Nat.le_trans (Nat.sub_le r 1) (Nat.le_add_left r k))))
  Nat.lt_succ_of_lt (Nat.two_mul (k + r) ▸ Nat.add_lt_add h1 (Nat.lt_of_lt_of_le i.isLt (Nat.le_add_left r k)))

/-- Single-copy crossing term embedded directly into the fixed window `[- (k+r), k+r]`
(length `2*(k+r) + 1`, midpoint `k + r`). -/
def localEmbedCrossTerm {d r k : ℕ} (_hr : 1 ≤ r) (j : Fin (r - 1))
    (leftCopy rightCopy : Bool) (p : LocalObs d r) :
    TwoCopyObs d (2 * (k + r) + 1) :=
  let start := (k + r) - (r - 1) + j.val
  let copyAt (s : ℕ) : Bool := if s < k + r then leftCopy else rightCopy
  fun σ τ =>
    if (∀ s : Fin (2 * (k + r) + 1),
          ((s.val < start ∨ start + r ≤ s.val) → σ.1 s = τ.1 s ∧ σ.2 s = τ.2 s) ∧
          ((start ≤ s.val ∧ s.val < start + r) →
            if copyAt s.val then σ.1 s = τ.1 s else σ.2 s = τ.2 s)) then
      p (fun i =>
          let pos : Fin (2 * (k + r) + 1) := ⟨start + i.val, localEmbedCrossTerm_bound j i⟩
          if copyAt pos.val then σ.2 pos else σ.1 pos)
        (fun i =>
          let pos : Fin (2 * (k + r) + 1) := ⟨start + i.val, localEmbedCrossTerm_bound j i⟩
          if copyAt pos.val then τ.2 pos else τ.1 pos)
    else 0

/-- Right-half swap configuration on `Fin (2 * K + 1)` (swapping copy 1 and copy 2 at sites `≥ K`). -/
def localSwapRightConfig {d K : ℕ}
    (σ : (Fin (2 * K + 1) → Fin d) × (Fin (2 * K + 1) → Fin d)) :
    (Fin (2 * K + 1) → Fin d) × (Fin (2 * K + 1) → Fin d) :=
  (fun s => if s.val < K then σ.1 s else σ.2 s,
   fun s => if s.val < K then σ.2 s else σ.1 s)

/-- Finite-dimensional right-half swap matrix on `TwoCopyObs d (2 * K + 1)`. -/
def localSwapRightHalf (d K : ℕ) : TwoCopyObs d (2 * K + 1) :=
  fun σ τ => if localSwapRightConfig σ = τ then 1 else 0

theorem localSumHam_bound {r k : ℕ} (t : Fin (2 * k + r)) :
    (t.val + 1) + r ≤ 2 * (k + r) + 1 :=
  Nat.le_trans (Nat.add_le_add_right (Nat.succ_le_of_lt t.isLt) r)
    (Nat.le_trans (Nat.le_of_eq ((Nat.add_assoc (2 * k) r r).trans
      ((congrArg (2 * k + ·) (Nat.two_mul r).symm).trans (Nat.mul_add 2 k r).symm)))
      (Nat.le_succ _))

/-- Local two-copy sum Hamiltonian `H12_loc` on `[- (k+r), k+r]` matching `localTwoWindowZ`. -/
def localSumHam (d r k : ℕ) (p : LocalObs d r) : TwoCopyObs d (2 * (k + r) + 1) :=
  let H_loc : LocalObs d (2 * (k + r) + 1) :=
    ∑ t : Fin (2 * k + r), embedSubinterval (t.val + 1) (localSumHam_bound t) p
  tensorTwoCopy H_loc 1 + tensorTwoCopy 1 H_loc

/-- Local two-copy crossing perturbation `D_loc` on `[- (k+r), k+r]` matching `localTwoWindowZ`. -/
def localCrossDiff (d r k : ℕ) (hr : 1 ≤ r) (p : LocalObs d r) : TwoCopyObs d (2 * (k + r) + 1) :=
  ∑ j : Fin (r - 1),
    (localEmbedCrossTerm hr j false true p + localEmbedCrossTerm hr j true false p -
     localEmbedCrossTerm hr j false false p - localEmbedCrossTerm hr j true true p)

end UniqueGroundState1DSpectralGap
