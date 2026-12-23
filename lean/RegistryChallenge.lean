-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.InnerProductSpace.LinearPMap
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Computability.PartrecCode
public import Mathlib.RingTheory.Algebraic.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# A unique ground state makes the 1D quantum spectral gap computable: the compared theorems

This file imports Mathlib only. It repeats the definitions of `Paper/Definitions.lean`, with open proofs for the few lemmas that a
definition needs, and then states the theorems of `Paper/Statements.lean` with open proofs. The library proves all of them.

Four theorems of others enter, and only as the hypotheses `ukai`, `liZou`, `tarski` and `openAI`. Their exact statements stand in
part 8. A theorem without such a hypothesis uses no outside result. Numbers in parentheses are the equations of the paper.
-/

@[expose] public section

namespace UniqueGroundState1DSpectralGap

open scoped BigOperators Matrix ComplexOrder

/-! ## 1. Chains and rings -/

/-- The matrices on `m` consecutive sites with `d` levels each. The basis vectors are the configurations `σ : Fin m → Fin d`. -/
abbrev LocalObs (d m : ℕ) : Type := Matrix (Fin m → Fin d) (Fin m → Fin d) ℂ

/-- A translation-invariant chain of finite range: `d ≥ 2` levels at each site, `p` on `r ≥ 1` sites. Formally `H = ∑ₓ τₓ p`. -/
structure SpinChainSpec where
  (d r : ℕ)
  hd : 2 ≤ d
  hr : 1 ≤ r
  p : LocalObs d r
  hp_herm : p.IsHermitian

/-- The matrix `U ⊗ ⋯ ⊗ U` on `r` sites. -/
def tensorPowerMatrix {d : ℕ} (r : ℕ) (U : Matrix (Fin d) (Fin d) ℂ) : LocalObs d r := fun σ τ => ∏ j : Fin r, U (σ j) (τ j)

/-- An on-site symmetry `g`: a unitary matrix `U` of one site with `(U ⊗ ⋯ ⊗ U) p (U ⊗ ⋯ ⊗ U)* = p`. -/
structure OnSiteSymmetry (spec : SpinChainSpec) where
  U : Matrix (Fin spec.d) (Fin spec.d) ℂ
  hU_mul_conj : U * Uᴴ = 1
  hU_conj_mul : Uᴴ * U = 1
  hU_preserves : tensorPowerMatrix spec.r U * spec.p * (tensorPowerMatrix spec.r U)ᴴ = spec.p

theorem one_preserves (spec : SpinChainSpec) :
    tensorPowerMatrix (d := spec.d) spec.r 1 * spec.p * (tensorPowerMatrix (d := spec.d) spec.r 1)ᴴ = spec.p := by sorry

/-- The trivial symmetry. It gives the rings without a twist. -/
def OnSiteSymmetry.one (spec : SpinChainSpec) : OnSiteSymmetry spec where
  U := 1
  hU_mul_conj := by simp
  hU_conj_mul := by simp
  hU_preserves := one_preserves spec

/-- The site `x + j` of a ring of `n` sites. -/
def ringSite (n : ℕ) (hn : 0 < n) (x : Fin n) (j : ℕ) : Fin n := ⟨(x.val + j) % n, Nat.mod_lt _ hn⟩

/-- For a term that starts at `x` on a ring of `n` sites: `U` on its sites behind the bond of `n - 1` and `0`, `1` on the others. -/
def twistUnitary {d : ℕ} (r n : ℕ) (x : Fin n) (U : Matrix (Fin d) (Fin d) ℂ) : LocalObs d r :=
  fun σ τ => ∏ j : Fin r, if n ≤ x.val + j.val then U (σ j) (τ j) else (if σ j = τ j then 1 else 0)

/-- The term of the interaction that starts at `x`, with the twist `g` on its part behind the bond between `n - 1` and `0`. -/
def twistTerm (spec : SpinChainSpec) (n : ℕ) (x : Fin n) (g : OnSiteSymmetry spec) : LocalObs spec.d spec.r :=
  twistUnitary spec.r n x g.U * spec.p * (twistUnitary spec.r n x g.U)ᴴ

/-- The matrix `A` on the sites `x, …, x + r - 1` of a ring of `n` sites, `1` on the others. For `n < r` it is only a convention. -/
def embedOnRing {d r n : ℕ} (hn : 0 < n) (x : Fin n) (A : LocalObs d r) : LocalObs d n := fun σ τ =>
    if ∀ k : Fin n, (∀ j : Fin r, ringSite n hn x j.val ≠ k) → σ k = τ k then
      A (fun j => σ (ringSite n hn x j.val)) (fun j => τ (ringSite n hn x j.val))
    else 0

/-- The Hamiltonian `H_{n,g}` of the ring of `n` sites with the twist `g`. It is meant for `n ≥ r`. -/
def ringHamiltonian (spec : SpinChainSpec) (n : ℕ) (hn : 0 < n) (g : OnSiteSymmetry spec) : LocalObs spec.d n :=
  ∑ x : Fin n, embedOnRing hn x (twistTerm spec n x g)

theorem ringHamiltonian_isHermitian (spec : SpinChainSpec) (n : ℕ) (hn : 0 < n)
    (g : OnSiteSymmetry spec) : (ringHamiltonian spec n hn g).IsHermitian := by sorry

theorem one_le_card_ringConfig (spec : SpinChainSpec) (n : ℕ) (hn : 1 ≤ n) : 1 ≤ Fintype.card (Fin n → Fin spec.d) := by sorry

/-- The lowest eigenvalue `E_{n,g}` of `H_{n,g}`. Mathlib lists eigenvalues with multiplicity in decreasing order. -/
noncomputable def ringGroundEnergy (spec : SpinChainSpec) (n : ℕ) (hn : 1 ≤ n) (g : OnSiteSymmetry spec) : ℝ :=
  (ringHamiltonian_isHermitian spec n (Nat.lt_of_lt_of_le Nat.zero_lt_one hn) g).eigenvalues₀ ⟨Fintype.card (Fin n → Fin spec.d) - 1,
      Nat.sub_lt (Nat.lt_of_lt_of_le Nat.zero_lt_one (one_le_card_ringConfig spec n hn)) Nat.zero_lt_one⟩

/-- The second lowest eigenvalue of `H_{n,g}`, counted with multiplicity. -/
noncomputable def ringSecondEnergy (spec : SpinChainSpec) (n : ℕ) (hn : 1 ≤ n) (g : OnSiteSymmetry spec) : ℝ :=
  (ringHamiltonian_isHermitian spec n (Nat.lt_of_lt_of_le Nat.zero_lt_one hn) g).eigenvalues₀
    ⟨Fintype.card (Fin n → Fin spec.d) - 2, Nat.sub_lt (Nat.lt_of_lt_of_le Nat.zero_lt_one (one_le_card_ringConfig spec n hn))
        (Nat.succ_pos 1)⟩

/-- The first spacing `γ_{n,g}` of the ring, counted with multiplicity. It is `0` if the ground level is degenerate. -/
noncomputable def ringGap (spec : SpinChainSpec) (n : ℕ) (hn : 1 ≤ n) (g : OnSiteSymmetry spec) : ℝ :=
  ringSecondEnergy spec n hn g - ringGroundEnergy spec n hn g

/-- The first spacing `γ_n` of the ring without a twist. -/
noncomputable def ringUntwistedGap (spec : SpinChainSpec) (n : ℕ) (hn : 1 ≤ n) : ℝ := ringGap spec n hn (OnSiteSymmetry.one spec)

/-- The spectrum of `H_{n,g} - E_{n,g}`. -/
noncomputable def ringShiftedSpectrum (spec : SpinChainSpec) (n : ℕ) (hn : 1 ≤ n) (g : OnSiteSymmetry spec) : Set ℝ :=
  Set.range (fun i => (ringHamiltonian_isHermitian spec n (Nat.lt_of_lt_of_le Nat.zero_lt_one hn) g).eigenvalues₀ i
      - ringGroundEnergy spec n hn g)

/-! ## 2. States of the infinite line and their gap -/

/-- The matrix `1 ⊗ X ⊗ 1` with `leftPad` more sites on the left and `rightPad` more sites on the right. -/
def shiftEmbed {d : ℕ} (leftPad m rightPad : ℕ) (X : LocalObs d m) : LocalObs d (leftPad + m + rightPad) := fun σ τ =>
    if ∀ k : Fin (leftPad + m + rightPad), (k.val < leftPad ∨ leftPad + m ≤ k.val) → σ k = τ k then
      X (fun j => σ ⟨leftPad + j.val, Nat.lt_of_lt_of_le (Nat.add_lt_add_left j.isLt leftPad) (Nat.le_add_right _ _)⟩)
        (fun j => τ ⟨leftPad + j.val, Nat.lt_of_lt_of_le (Nat.add_lt_add_left j.isLt leftPad) (Nat.le_add_right _ _)⟩)
    else 0

/-- The matrix `A` on the sites `offset, …, offset + r - 1` of an interval of `len` sites, times the identity on the others. -/
def embedSubinterval {d len r : ℕ} (offset : ℕ) (hoff : offset + r ≤ len) (A : LocalObs d r) : LocalObs d len := fun σ τ =>
    if ∀ k : Fin len, (k.val < offset ∨ offset + r ≤ k.val) → σ k = τ k then
      A (fun j => σ ⟨offset + j.val, Nat.lt_of_lt_of_le (Nat.add_lt_add_left j.isLt offset) hoff⟩)
        (fun j => τ ⟨offset + j.val, Nat.lt_of_lt_of_le (Nat.add_lt_add_left j.isLt offset) hoff⟩)
    else 0

/-- A state of the infinite chain: on the matrices of every window `a, …, a + m - 1` a positive linear functional with value `1` at the
identity, the same on larger windows. These are the states of the norm completion. Nothing is asked about translations. -/
structure InfiniteLineState (d : ℕ) where
  eval : (a : ℤ) → (m : ℕ) → LocalObs d m → ℂ
  map_add : ∀ a m X Y, eval a m (X + Y) = eval a m X + eval a m Y
  map_smul : ∀ a m (c : ℂ) X, eval a m (c • X) = c * eval a m X
  map_one : ∀ a m, eval a m 1 = 1
  map_conjTranspose : ∀ a m (X : LocalObs d m), eval a m Xᴴ = star (eval a m X)
  map_pos : ∀ a m (X : LocalObs d m), (eval a m (Xᴴ * X)).im = 0 ∧ 0 ≤ (eval a m (Xᴴ * X)).re
  map_shiftEmbed : ∀ (a : ℤ) (leftPad m rightPad : ℕ) (X : LocalObs d m),
    eval (a - ↑leftPad) (leftPad + m + rightPad) (shiftEmbed leftPad m rightPad X) = eval a m X

/-- The density matrix of the state on the sites `a, …, a + m - 1`. -/
def stateDensityMatrix {d : ℕ} (ω : InfiniteLineState d) (a : ℤ) (m : ℕ) : LocalObs d m := fun σ τ => ω.eval a m (Matrix.single τ σ 1)

theorem stateDensityMatrix_isHermitian {d : ℕ} (ω : InfiniteLineState d) (a : ℤ) (m : ℕ) :
    (stateDensityMatrix ω a m).IsHermitian := by sorry

theorem meetingHam_bound {r m' : ℕ} (hr : 1 ≤ r) (j : Fin (m' + r)) :
    j.val + r ≤ (r - 1) + (m' + 1) + (r - 1) := by sorry

/-- The sum of all translates of `p` that meet a window of `m` sites. It acts on the window with `r - 1` more sites on both sides. -/
def meetingHam (spec : SpinChainSpec) (m : ℕ) : LocalObs spec.d ((spec.r - 1) + m + (spec.r - 1)) := match m with
  | 0 => 0
  | m' + 1 =>
    ∑ j : Fin (m' + spec.r), embedSubinterval j.val (meetingHam_bound spec.hr j) spec.p

/-- The commutator `[H, X]` for a matrix `X` on a window of `m` sites. Only the terms of `H` that meet the window enter. -/
def localCommutator (spec : SpinChainSpec) (m : ℕ) (X : LocalObs spec.d m) : LocalObs spec.d ((spec.r - 1) + m + (spec.r - 1)) :=
  let Xe := shiftEmbed (spec.r - 1) m (spec.r - 1) X
  meetingHam spec m * Xe - Xe * meetingHam spec m

/-- The number `ω(X* [H, X])` for a matrix `X` on the sites `a, …, a + m - 1`. -/
def localEnergy (spec : SpinChainSpec) (ω : InfiniteLineState spec.d) (a : ℤ) (m : ℕ) (X : LocalObs spec.d m) : ℂ :=
  let Xe := shiftEmbed (spec.r - 1) m (spec.r - 1) X
  ω.eval (a - ↑(spec.r - 1)) ((spec.r - 1) + m + (spec.r - 1)) (Xeᴴ * localCommutator spec m X)

/-- The variance `ω(X* X) - |ω(X)|²`. -/
noncomputable def localVariance {d : ℕ} (ω : InfiniteLineState d) (a : ℤ) (m : ℕ) (X : LocalObs d m) : ℝ :=
  (ω.eval a m (Xᴴ * X)).re - ‖ω.eval a m X‖ ^ 2

/-- The number `ω(R* R)` with `R = [H, X] - lam X`, which is `‖([H, X] - lam X) Ω‖²`. -/
def localResidualSq (spec : SpinChainSpec) (ω : InfiniteLineState spec.d) (a : ℤ) (m : ℕ) (lam : ℝ) (X : LocalObs spec.d m) : ℂ :=
  let Xe := shiftEmbed (spec.r - 1) m (spec.r - 1) X
  let R := localCommutator spec m X - (lam : ℂ) • Xe
  ω.eval (a - ↑(spec.r - 1)) ((spec.r - 1) + m + (spec.r - 1)) (Rᴴ * R)

/-- A ground state: `ω(X* [H, X])` is real and at least `0` for every local `X`. -/
def IsGroundState (spec : SpinChainSpec) (ω : InfiniteLineState spec.d) : Prop := ∀ (a : ℤ) (m : ℕ) (X : LocalObs spec.d m),
    (localEnergy spec ω a m X).im = 0 ∧ 0 ≤ (localEnergy spec ω a m X).re

/-- There is exactly one ground state among all states of the infinite chain, translation invariant or not. -/
def HasUniqueGroundState (spec : SpinChainSpec) : Prop := ∃! ω : InfiniteLineState spec.d, IsGroundState spec ω

/-- The gap `γ(ω)` of (1): the infimum of `ω(X* [H, X]) / Var X` over all local `X` with `Var X > 0`. Such `X` exist because `d ≥ 2`,
and for a ground state all these numbers are at least `0`. -/
noncomputable def bulkGap (spec : SpinChainSpec) (ω : InfiniteLineState spec.d) : ℝ :=
  sInf { v : ℝ | ∃ (a : ℤ) (m : ℕ) (X : LocalObs spec.d m),
    0 < localVariance ω a m X ∧ v = (localEnergy spec ω a m X).re / localVariance ω a m X }

/-- The bulk gap of Xu et al.: the supremum of `γ(ω)` over all ground states `ω`. -/
noncomputable def xuSupGap (spec : SpinChainSpec) : ℝ :=
  sSup { v : ℝ | ∃ ω : InfiniteLineState spec.d, IsGroundState spec ω ∧ v = bulkGap spec ω }

/-- All real `lam`, written with local operators, such that for every `ε > 0` there is a local `X` with `X Ω ≠ 0` and
`‖([H, X] - lam X) Ω‖ < ε ‖X Ω‖`. If `ω` is the only ground state, this is the spectrum of its Hamiltonian `K`, by `theorem_3_1_spectrum`. -/
def gnsSpectrum (spec : SpinChainSpec) (ω : InfiniteLineState spec.d) : Set ℝ := { lam : ℝ | ∀ ε : ℝ, 0 < ε →
      ∃ (a : ℤ) (m : ℕ) (X : LocalObs spec.d m), 0 < (ω.eval a m (Xᴴ * X)).re ∧
        (localResidualSq spec ω a m lam X).re < ε ^ 2 * (ω.eval a m (Xᴴ * X)).re }

/-- A pure state: a state `μ` with `μ ≤ c ω` for some number `c` equals `ω`. -/
def IsPureLineState {d : ℕ} (ω : InfiniteLineState d) : Prop := ∀ (μ : InfiniteLineState d) (c : ℝ), 0 < c →
    (∀ (a : ℤ) (m : ℕ) (A : LocalObs d m), A.PosSemidef → (μ.eval a m A).re ≤ c * (ω.eval a m A).re) → μ = ω

/-! ## 3. The Hamiltonian of a ground state in its cyclic representation -/

/-- A cyclic representation of the local operators for the state `ω`, on the Hilbert space `H` with the cyclic vector `Ω`. The operator `X`
of the window `[a, a + m - 1]` acts as `π a m X`, and `ω(X) = ⟨Ω, X Ω⟩`. -/
structure LineRepresentation {d : ℕ} (ω : InfiniteLineState d) where
  H : Type
  [normed : NormedAddCommGroup H]
  [inner : InnerProductSpace ℂ H]
  [complete : CompleteSpace H]
  Ω : H
  π : ∀ (a : ℤ) (m : ℕ), LocalObs d m →ₗ[ℂ] (H →L[ℂ] H)
  π_one : ∀ a m, π a m 1 = 1
  π_mul : ∀ a m X Y, π a m (X * Y) = π a m X * π a m Y
  π_star : ∀ a m X (u v : H), Inner.inner ℂ u (π a m Xᴴ v) = Inner.inner ℂ (π a m X u) v
  π_shiftEmbed : ∀ (a : ℤ) (l m r : ℕ) (X : LocalObs d m), π (a - l) (l + m + r) (shiftEmbed l m r X) = π a m X
  π_state : ∀ a m X, Inner.inner ℂ Ω (π a m X Ω) = ω.eval a m X
  cyclic : ∀ u : H, (∀ a m X, Inner.inner ℂ u (π a m X Ω) = 0) → u = 0

attribute [instance] LineRepresentation.normed LineRepresentation.inner LineRepresentation.complete

/-- The vector `[H, X] Ω` for a local operator `X` of the window `[a, a + m - 1]`. -/
noncomputable def LineRepresentation.commutatorVector {spec : SpinChainSpec} {ω : InfiniteLineState spec.d}
    (R : LineRepresentation ω) (a : ℤ) (m : ℕ) (X : LocalObs spec.d m) : R.H :=
  R.π (a - ↑(spec.r - 1)) ((spec.r - 1) + m + (spec.r - 1)) (localCommutator spec m X) R.Ω

/-- `T` is the Hamiltonian of the state in the representation `R`: self-adjoint, with `T X Ω = [H, X] Ω` for every local `X`. -/
structure IsHamiltonian (spec : SpinChainSpec) {ω : InfiniteLineState spec.d} (R : LineRepresentation ω) (T : R.H →ₗ.[ℂ] R.H) : Prop where
  selfAdjoint : IsSelfAdjoint T
  apply_local : ∀ (a : ℤ) (m : ℕ) (X : LocalObs spec.d m), (R.π a m X R.Ω, R.commutatorVector a m X) ∈ T.graph

/-- The spectrum of an operator `T` with a domain: all `z` for which `T - z` has no bounded inverse. -/
def opSpectrum {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (T : H →ₗ.[ℂ] H) : Set ℂ :=
  { z | ¬ ∃ B : H →L[ℂ] H, (∀ v, ∃ h : B v ∈ T.domain, T ⟨B v, h⟩ - z • B v = v) ∧ ∀ u : T.domain, B (T u - z • (u : H)) = u }

/-- **A gapped ground state.** `0` is a simple eigenvalue of the Hamiltonian in the cyclic representation, and the rest of its
spectrum has a positive distance from `0`. The condition with `ε` says that the local vectors are a core, so the Hamiltonian `T` is
the only self-adjoint operator with `T X Ω = [H, X] Ω`. -/
def IsGappedGroundState (spec : SpinChainSpec) (ω : InfiniteLineState spec.d) : Prop :=
  IsGroundState spec ω ∧ ∃ (R : LineRepresentation ω) (T : R.H →ₗ.[ℂ] R.H), IsHamiltonian spec R T ∧
    (∀ (u : T.domain) (ε : ℝ), 0 < ε → ∃ (a : ℤ) (m : ℕ) (X : LocalObs spec.d m),
      ‖R.π a m X R.Ω - u‖ < ε ∧ ‖R.commutatorVector a m X - T u‖ < ε) ∧ (∀ u : T.domain, T u = 0 → ∃ c : ℂ, (u : R.H) = c • R.Ω) ∧
    ∃ δ : ℝ, 0 < δ ∧ ∀ z ∈ opSpectrum T, z ≠ 0 → δ ≤ ‖z‖

/-! ## 4. Rings with a product vacuum (Theorem 4.1) -/

theorem card_sites_sub_two_lt {L : ℕ} {D : Fin L → ℕ} (hcard : 2 ≤ Fintype.card ((x : Fin L) → Fin (D x))) :
    Fintype.card ((x : Fin L) → Fin (D x)) - 2 < Fintype.card ((x : Fin L) → Fin (D x)) := by sorry

theorem card_sites_sub_one_lt {L : ℕ} {D : Fin L → ℕ} (hcard : 2 ≤ Fintype.card ((x : Fin L) → Fin (D x))) :
    Fintype.card ((x : Fin L) → Fin (D x)) - 1 < Fintype.card ((x : Fin L) → Fin (D x)) := by sorry

/-- The constant `C(M, h)` of (5). -/
noncomputable def flowConstC (M h : ℝ) : ℝ := (10 : ℝ) ^ 19 * (1 + 24 / h) * (1 + 1152 * (M + 1) / h) ^ 8

/-- The matrix `A` on the neighbours `x, x + 1` of a ring of `L ≥ 2` sites whose site `y` has `D y` levels, times the identity on the others. -/
def embedEdgeGeneral {L : ℕ} (hL : 0 < L) (D : Fin L → ℕ) (x : Fin L) (A : Matrix (Fin (D x) × Fin (D (ringSite L hL x 1)))
                (Fin (D x) × Fin (D (ringSite L hL x 1))) ℂ) :
    Matrix ((y : Fin L) → Fin (D y)) ((y : Fin L) → Fin (D y)) ℂ :=
  fun σ τ => if ∀ y : Fin L, y ≠ x → y ≠ ringSite L hL x 1 → σ y = τ y then A (σ x, σ (ringSite L hL x 1)) (τ x, τ (ringSite L hL x 1))
    else 0

/-- The data of Theorem 4.1: a ring of `L ≥ 3` sites with `D x` levels at the site `x`, unit vectors `Ω_x`, self-adjoint terms `G_x`, `V_x` on
`x, x + 1` with `‖G_x‖ ≤ M`, `‖V_x‖ ≤ ε`, additive scalars `cG`, `cV`, and `k, g > 0`. By `hCard` the ring has two basis states or more. -/
structure ProductFrameRing where
  L : ℕ
  hL : 3 ≤ L
  D : Fin L → ℕ
  hD_pos : ∀ x, 1 ≤ D x
  hCard : 2 ≤ Fintype.card ((x : Fin L) → Fin (D x))
  (M ε k g cG cV : ℝ)
  hM : 0 ≤ M
  hε : 0 ≤ ε
  hk : 0 < k
  hg : 0 < g
  omegaSite : (x : Fin L) → (Fin (D x) → ℂ)
  hOmegaUnit : ∀ x, ∑ a : Fin (D x), ‖omegaSite x a‖ ^ 2 = 1
  Gterm : (x : Fin L) → Matrix (Fin (D x) × Fin (D (ringSite L (Nat.lt_of_lt_of_le (Nat.succ_pos 2) hL) x 1)))
           (Fin (D x) × Fin (D (ringSite L (Nat.lt_of_lt_of_le (Nat.succ_pos 2) hL) x 1))) ℂ
  Vterm : (x : Fin L) → Matrix (Fin (D x) × Fin (D (ringSite L (Nat.lt_of_lt_of_le (Nat.succ_pos 2) hL) x 1)))
           (Fin (D x) × Fin (D (ringSite L (Nat.lt_of_lt_of_le (Nat.succ_pos 2) hL) x 1))) ℂ
  hG_herm : ∀ x, (Gterm x).IsHermitian
  hV_herm : ∀ x, (Vterm x).IsHermitian
  hG_bound : ∀ x, ((M : ℂ) • 1 - Gterm x).PosSemidef ∧ ((M : ℂ) • 1 + Gterm x).PosSemidef
  hV_bound : ∀ x, ((ε : ℂ) • 1 - Vterm x).PosSemidef ∧ ((ε : ℂ) • 1 + Vterm x).PosSemidef

/-- The product vector `Ω = ⨂ₓ Ω_x`. -/
def ProductFrameRing.omega (P : ProductFrameRing) : ((x : Fin P.L) → Fin (P.D x)) → ℂ := fun σ => ∏ x : Fin P.L, P.omegaSite x (σ x)

/-- The projection `P = |Ω⟩⟨Ω|`. -/
def ProductFrameRing.vacProj (P : ProductFrameRing) : Matrix ((x : Fin P.L) → Fin (P.D x)) ((x : Fin P.L) → Fin (P.D x)) ℂ :=
  fun σ τ => P.omega σ * star (P.omega τ)

/-- The number of defects `N = ∑ₓ (1 - |Ω_x⟩⟨Ω_x|)`. -/
def ProductFrameRing.defectOp (P : ProductFrameRing) : Matrix ((x : Fin P.L) → Fin (P.D x)) ((x : Fin P.L) → Fin (P.D x)) ℂ :=
  ∑ x : Fin P.L, fun σ τ => if ∀ y : Fin P.L, y ≠ x → σ y = τ y then
        (if σ x = τ x then (1 : ℂ) else 0) - P.omegaSite x (σ x) * star (P.omegaSite x (τ x))
      else 0

/-- The operator `G = cG + ∑ₓ G_x`. -/
def ProductFrameRing.G (P : ProductFrameRing) : Matrix ((x : Fin P.L) → Fin (P.D x)) ((x : Fin P.L) → Fin (P.D x)) ℂ :=
  (P.cG : ℂ) • 1 + ∑ x : Fin P.L, embedEdgeGeneral (Nat.lt_of_lt_of_le (Nat.succ_pos 2) P.hL) P.D x (P.Gterm x)

/-- The operator `V = cV + ∑ₓ V_x`. -/
def ProductFrameRing.V (P : ProductFrameRing) : Matrix ((x : Fin P.L) → Fin (P.D x)) ((x : Fin P.L) → Fin (P.D x)) ℂ :=
  (P.cV : ℂ) • 1 + ∑ x : Fin P.L, embedEdgeGeneral (Nat.lt_of_lt_of_le (Nat.succ_pos 2) P.hL) P.D x (P.Vterm x)

/-- The operator `G + s V`. -/
def ProductFrameRing.H (P : ProductFrameRing) (s : ℝ) : Matrix ((x : Fin P.L) → Fin (P.D x)) ((x : Fin P.L) → Fin (P.D x)) ℂ :=
  P.G + (s : ℂ) • P.V

theorem ProductFrameRing.H_isHermitian (P : ProductFrameRing) (s : ℝ) :
    (P.H s).IsHermitian := by sorry

/-- The lowest eigenvalue of `G + s V`. -/
noncomputable def ProductFrameRing.groundEnergy (P : ProductFrameRing) (s : ℝ) : ℝ := (P.H_isHermitian s).eigenvalues₀
    ⟨Fintype.card ((x : Fin P.L) → Fin (P.D x)) - 1, card_sites_sub_one_lt P.hCard⟩

/-- The second lowest eigenvalue of `G + s V`, counted with multiplicity. -/
noncomputable def ProductFrameRing.secondEnergy (P : ProductFrameRing) (s : ℝ) : ℝ := (P.H_isHermitian s).eigenvalues₀
    ⟨Fintype.card ((x : Fin P.L) → Fin (P.D x)) - 2, card_sites_sub_two_lt P.hCard⟩

/-- The first spacing of `G + s V`, counted with multiplicity. -/
noncomputable def ProductFrameRing.gap (P : ProductFrameRing) (s : ℝ) : ℝ := P.secondEnergy s - P.groundEnergy s

/-- The hypotheses `G Ω = 0`, `G ≥ k N` and `G ≥ g (1 - P)` of Theorem 4.1. -/
structure ProductFrameRing.SatisfiesBounds (P : ProductFrameRing) : Prop where
  annihilates : P.G *ᵥ P.omega = 0
  defect_bound : (P.G - (P.k : ℂ) • P.defectOp).PosSemidef
  gap_bound : (P.G - (P.g : ℂ) • (1 - P.vacProj)).PosSemidef

/-! ## 5. The certificates -/

theorem window_edge_bound {m : ℕ} (i : Fin (m - 1)) : i.val + 2 ≤ m := by sorry

theorem window_right_bound {m : ℕ} (hm : 2 ≤ m) : (m - 1) + 1 ≤ m := by sorry

theorem block_dim_pos {d b : ℕ} (hd : 2 ≤ d) : 0 < (d * d) ^ b := by sorry

/-- The compression `l(t)` of a matrix on two blocks with the vacuum `|0⟩` on the left block. -/
def leftVacuumCompress {D : ℕ} (hD : 0 < D) (t : LocalObs D 2) : LocalObs D 1 :=
  let z0 : Fin D := ⟨0, hD⟩
  fun σ τ => t (fun i => if i = ⟨0, Nat.zero_lt_two⟩ then z0 else σ ⟨0, Nat.zero_lt_one⟩)
      (fun i => if i = ⟨0, Nat.zero_lt_two⟩ then z0 else τ ⟨0, Nat.zero_lt_one⟩)

/-- The compression `r(t)` of a matrix on two blocks with the vacuum `|0⟩` on the right block. -/
def rightVacuumCompress {D : ℕ} (hD : 0 < D) (t : LocalObs D 2) : LocalObs D 1 :=
  let z0 : Fin D := ⟨0, hD⟩
  fun σ τ => t (fun i => if i = ⟨0, Nat.zero_lt_two⟩ then σ ⟨0, Nat.zero_lt_one⟩ else z0)
      (fun i => if i = ⟨0, Nat.zero_lt_two⟩ then τ ⟨0, Nat.zero_lt_one⟩ else z0)

/-- The matrix `D(u) = |u⟩⟨0| + |0⟩⟨u|` of one block. -/
def vacColOp {D : ℕ} (hD : 0 < D) (u : Fin D → ℂ) : LocalObs D 1 :=
  let z0 : Fin D := ⟨0, hD⟩
  fun σ τ => u (σ ⟨0, Nat.zero_lt_one⟩) * (if τ ⟨0, Nat.zero_lt_one⟩ = z0 then 1 else 0) +
    (if σ ⟨0, Nat.zero_lt_one⟩ = z0 then 1 else 0) * star (u (τ ⟨0, Nat.zero_lt_one⟩))

/-- The matrix `A ⊗ 1` on two blocks. -/
def leftBlockOp {D : ℕ} (A : LocalObs D 1) : LocalObs D 2 := fun σ τ => if σ ⟨1, Nat.one_lt_two⟩ = τ ⟨1, Nat.one_lt_two⟩ then
      A (fun _ => σ ⟨0, Nat.zero_lt_two⟩) (fun _ => τ ⟨0, Nat.zero_lt_two⟩)
    else 0

/-- The matrix `1 ⊗ A` on two blocks. -/
def rightBlockOp {D : ℕ} (A : LocalObs D 1) : LocalObs D 2 := fun σ τ => if σ ⟨0, Nat.zero_lt_two⟩ = τ ⟨0, Nat.zero_lt_two⟩ then
      A (fun _ => σ ⟨1, Nat.one_lt_two⟩) (fun _ => τ ⟨1, Nat.one_lt_two⟩)
    else 0

/-- The vector `u ⊥ |0⟩` in `a |00⟩ = u ⊗ |0⟩ + |0⟩ ⊗ v + w`, for a matrix `a` with `⟨00| a |00⟩ = 0`. -/
def creationLeft {D : ℕ} (hD : 0 < D) (a : LocalObs D 2) : Fin D → ℂ :=
  let z0 : Fin D := ⟨0, hD⟩
  fun α => if α = z0 then 0 else a (fun i => if i = ⟨0, Nat.zero_lt_two⟩ then α else z0) (fun _ => z0)

/-- The matrix `a' = a - D(u) ⊗ 1 + 1 ⊗ D(u)`. -/
def shiftedEdge {D : ℕ} (hD : 0 < D) (a : LocalObs D 2) : LocalObs D 2 :=
  let Du := vacColOp hD (creationLeft hD a)
  a - leftBlockOp Du + rightBlockOp Du

/-- The vector `z = a' |00⟩`. -/
def residualVacVec {D : ℕ} (hD : 0 < D) (a : LocalObs D 2) : (Fin 2 → Fin D) → ℂ :=
  let z0 : Fin D := ⟨0, hD⟩
  fun σ => shiftedEdge hD a σ (fun _ => z0)

/-- The matrix `V_* = |z⟩⟨00| + |00⟩⟨z|`. -/
def vacPerturb {D : ℕ} (hD : 0 < D) (a : LocalObs D 2) : LocalObs D 2 :=
  let z0 : Fin D := ⟨0, hD⟩
  let z := residualVacVec hD a
  fun σ τ => z σ * (if τ = (fun _ => z0) then 1 else 0) + (if σ = (fun _ => z0) then 1 else 0) * star (z τ)

/-- The matrix `j = a' - V_*`. -/
def vacuumFreeEdge {D : ℕ} (hD : 0 < D) (a : LocalObs D 2) : LocalObs D 2 := shiftedEdge hD a - vacPerturb hD a

/-- The matrix `W_m(t) = l(t)₁ + ∑ᵢ t_{i,i+1} + r(t)_m` on a window of `m` blocks. -/
def windowOp {D : ℕ} (hD : 0 < D) (m : ℕ) (hm : 2 ≤ m) (t : LocalObs D 2) : LocalObs D m :=
  embedSubinterval 0 (Nat.le_trans (Nat.le_succ 1) hm) (leftVacuumCompress hD t) +
  (∑ i : Fin (m - 1), embedSubinterval i.val (window_edge_bound i) t) +
  embedSubinterval (m - 1) (window_right_bound hm) (rightVacuumCompress hD t)

/-- The number of defects `N_m` on a window of `m` blocks: the number of blocks that are not in the vacuum. -/
def windowDefectOp {D : ℕ} (hD : 0 < D) (m : ℕ) : LocalObs D m :=
  let z0 : Fin D := ⟨0, hD⟩
  fun σ τ => if σ = τ then ((Finset.univ.filter (fun i : Fin m => σ i ≠ z0)).card : ℂ) else 0

/-- The projection `R_m = 1 - |0^m⟩⟨0^m|`. -/
def windowNonVacProj {D : ℕ} (hD : 0 < D) (m : ℕ) : LocalObs D m :=
  let z0 : Fin D := ⟨0, hD⟩
  fun σ τ => if σ = τ ∧ σ ≠ (fun _ => z0) then 1 else 0

/-- A doubled site has `d * d` levels, the pairs of levels of its two copies. -/
def doubledSiteEquiv (d : ℕ) : Fin (d * d) ≃ Fin d × Fin d := finProdFinEquiv.symm

/-- The doubled interaction `p ⊗ 1 + 1 ⊗ p̄`. -/
def doubledInteraction (spec : SpinChainSpec) : LocalObs (spec.d * spec.d) spec.r := fun σ τ =>
    let σ₁ : Fin spec.r → Fin spec.d := fun j => (doubledSiteEquiv spec.d (σ j)).1
    let σ₂ : Fin spec.r → Fin spec.d := fun j => (doubledSiteEquiv spec.d (σ j)).2
    let τ₁ : Fin spec.r → Fin spec.d := fun j => (doubledSiteEquiv spec.d (τ j)).1
    let τ₂ : Fin spec.r → Fin spec.d := fun j => (doubledSiteEquiv spec.d (τ j)).2
    (if σ₂ = τ₂ then spec.p σ₁ τ₁ else 0) + (if σ₁ = τ₁ then star (spec.p σ₂ τ₂) else 0)

/-- A gate of a periodic circuit: a unitary matrix with algebraic entries on the sites `start, …, start + len - 1`. -/
structure AlgebraicPeriodicGate (dDbl period : ℕ) where
  (start len : ℕ)
  hLen : 1 ≤ len
  hStart : start < period
  hLenLe : len ≤ period
  U : LocalObs dDbl len
  hU_mul_conj : U * Uᴴ = 1
  hU_conj_mul : Uᴴ * U = 1
  hU_alg : ∀ σ τ, IsAlgebraic ℚ (U σ τ).re ∧ IsAlgebraic ℚ (U σ τ).im

/-- One layer of a periodic circuit: gates on disjoint sites. -/
structure PeriodicGateLayer (dDbl period : ℕ) where
  gates : List (AlgebraicPeriodicGate dDbl period)
  hDisjoint : gates.Pairwise (fun g₁ g₂ => ∀ (i : Fin g₁.len) (j : Fin g₂.len), (g₁.start + i.val) % period ≠ (g₂.start + j.val) % period)

/-- The length of the longest gate of a layer, `0` for a layer without gates. -/
def PeriodicGateLayer.maxGateLen {dDbl period : ℕ} (L : PeriodicGateLayer dDbl period) : ℕ := (L.gates.map (·.len)).foldl max 0

/-- A periodic circuit and the length `b` of a block: a multiple of the period, above `r` plus twice the sum of the longest gates. -/
structure PeriodicCircuit (spec : SpinChainSpec) where
  period : ℕ
  hPeriod : 1 ≤ period
  layers : List (PeriodicGateLayer (spec.d * spec.d) period)
  b : ℕ
  hb_pos : 1 ≤ b
  hb_dvd : period ∣ b
  hb_support : spec.r + 2 * (layers.map (·.maxGateLen)).sum < b

/-- The unitary matrix of one layer on a ring of `n` sites. The circuits below use it only if the period divides `n`. -/
def layerUnitaryOnRing {dDbl period n : ℕ} (hn : 0 < n) (_hP : 1 ≤ period) (layer : PeriodicGateLayer dDbl period) : LocalObs dDbl n :=
  layer.gates.foldl (fun acc g => (List.range (n / period)).foldl (fun acc' q =>
      acc' * embedOnRing hn ⟨(q * period + g.start) % n, Nat.mod_lt _ hn⟩ g.U) acc) 1

/-- The unitary matrix of the circuit on a ring of `n` sites, for a multiple `n` of the period. The first layer is applied first. -/
def circuitUnitaryOnRing {spec : SpinChainSpec} (circ : PeriodicCircuit spec) (n : ℕ) (hn : 0 < n) : LocalObs (spec.d * spec.d) n :=
  circ.layers.foldl (fun acc layer => layerUnitaryOnRing hn circ.hPeriod layer * acc) 1

theorem three_mul_b_pos {spec : SpinChainSpec} (circ : PeriodicCircuit spec) : 0 < 3 * circ.b := by sorry

/-- `m` blocks of `b` sites are `m * b` sites. The level `0` of a block is the configuration in which all its sites have the level `0`. -/
def blockedConfigEquiv (d b m : ℕ) : (Fin m → Fin (d ^ b)) ≃ (Fin (m * b) → Fin d) :=
  (Equiv.arrowCongr (Equiv.refl (Fin m)) (finFunctionFinEquiv (m := d) (n := b)).symm).trans
    ((Equiv.curry (Fin m) (Fin b) (Fin d)).symm.trans (Equiv.arrowCongr finProdFinEquiv (Equiv.refl (Fin d))))

/-- The matrix `a` on two blocks of `b` doubled sites: the sum of the `b` terms of the doubled interaction, conjugated with the circuit,
that belong to one pair of neighbouring blocks, minus its vacuum expectation. The conjugation takes place on a ring of `3 b` sites.
The terms start at the sites `S, …, S + b - 1`, where `S` is the sum of the longest gate lengths, so all of them stay in the first
`2 b` sites. The last `b` sites are put into the vacuum. -/
noncomputable def computedEdgeMatrix (spec : SpinChainSpec) (circ : PeriodicCircuit spec) : LocalObs ((spec.d * spec.d) ^ circ.b) 2 :=
  let dDbl := spec.d * spec.d
  let D := dDbl ^ circ.b
  let hD : 0 < D := block_dim_pos spec.hd
  let h3b : 0 < 3 * circ.b := three_mul_b_pos circ
  let S := (circ.layers.map (·.maxGateLen)).sum
  let U := circuitUnitaryOnRing circ (3 * circ.b) h3b
  let raw3b : LocalObs dDbl (3 * circ.b) := ∑ x : Fin circ.b,
      let term := embedOnRing h3b ⟨(S + x.val) % (3 * circ.b), Nat.mod_lt _ h3b⟩ (doubledInteraction spec)
      U * term * Uᴴ
  let equiv2b : (Fin 2 → Fin D) ≃ (Fin (2 * circ.b) → Fin dDbl) := blockedConfigEquiv dDbl circ.b 2
  let padTo3b (σ : Fin 2 → Fin D) : Fin (3 * circ.b) → Fin dDbl := fun k => if hk : k.val < 2 * circ.b then equiv2b σ ⟨k.val, hk⟩
      else ⟨0, Nat.mul_pos (Nat.lt_of_lt_of_le (Nat.succ_pos 1) spec.hd) (Nat.lt_of_lt_of_le (Nat.succ_pos 1) spec.hd)⟩
  let rawEdge : LocalObs D 2 := fun σ τ => raw3b (padTo3b σ) (padTo3b τ)
  let e00 : ℂ := rawEdge (fun _ => ⟨0, hD⟩) (fun _ => ⟨0, hD⟩)
  rawEdge - e00 • (1 : LocalObs D 2)

/-- **A certificate at `h > 0`,** the accepted test of Section 5: a periodic circuit with a block length `b`, a window of `m ≥ 2` blocks and
rational numbers `M, ε, k > 0` and `g > h` such that (10) and (11) hold. -/
structure WindowCertificate (spec : SpinChainSpec) (h : ℚ) where
  hh : 0 < h
  circ : PeriodicCircuit spec
  m : ℕ
  hm : 2 ≤ m
  (M ε k g : ℚ)
  hM : 0 < M
  hε : 0 < ε
  hk : 0 < k
  hg : h < g
  /-- the first part of (10), `‖j‖ < M`, written as `-M < j < M` -/
  hj_norm :
    let hD := block_dim_pos (b := circ.b) spec.hd
    let j := vacuumFreeEdge hD (computedEdgeMatrix spec circ)
    (((M : ℝ) : ℂ) • (1 : LocalObs ((spec.d * spec.d) ^ circ.b) 2) - j).PosDef ∧
    (((M : ℝ) : ℂ) • (1 : LocalObs ((spec.d * spec.d) ^ circ.b) 2) + j).PosDef
  /-- the second part of (10), `‖z‖ < ε` -/
  hz_norm :
    let hD := block_dim_pos (b := circ.b) spec.hd
    ∑ σ : Fin 2 → Fin ((spec.d * spec.d) ^ circ.b), ‖residualVacVec hD (computedEdgeMatrix spec circ) σ‖ ^ 2 < (ε : ℝ) ^ 2
  /-- the third part of (10), `ε C(M, h) < min (1, k (1 - h/g))` -/
  h_stab : (ε : ℝ) * flowConstC (M : ℝ) (h : ℝ) < min 1 ((k : ℝ) * (1 - (h : ℝ) / (g : ℝ)))
  /-- (11), `W_m(j) > g R_m + (k + 2M/m) N_m` on the vectors orthogonal to the vacuum -/
  h_window :
    let hD := block_dim_pos (b := circ.b) spec.hd
    let j := vacuumFreeEdge hD (computedEdgeMatrix spec circ)
    let diff := windowOp hD m hm j - ((g : ℝ) : ℂ) • windowNonVacProj hD m -
      ((((k : ℝ) + 2 * (M : ℝ) / (m : ℝ)) : ℝ) : ℂ) • windowDefectOp hD m
    ∀ (ψ : (Fin m → Fin ((spec.d * spec.d) ^ circ.b)) → ℂ), ψ ≠ 0 → ψ (fun _ => ⟨0, hD⟩) = 0 → 0 < (star ψ ⬝ᵥ (diff *ᵥ ψ)).re

/-- There is a certificate at `h`. -/
def HasFiniteCertificate (spec : SpinChainSpec) (h : ℚ) : Prop := Nonempty (WindowCertificate spec h)

/-! ## 6. Programs: names of an interaction, codes, sentences about real numbers -/

/-- A box `[loRe, hiRe] × [loIm, hiIm]` of complex numbers with rational corners. -/
structure RatComplexBox where
  (loRe hiRe loIm hiIm : ℚ)
  hRe : loRe ≤ hiRe
  hIm : loIm ≤ hiIm

/-- The number `z` lies in the box. -/
def RatComplexBox.Mem (B : RatComplexBox) (z : ℂ) : Prop := (B.loRe : ℝ) ≤ z.re ∧ z.re ≤ (B.hiRe : ℝ) ∧
  (B.loIm : ℝ) ≤ z.im ∧ z.im ≤ (B.hiIm : ℝ)

/-- One box for every entry of a matrix on `r` sites. -/
abbrev FiniteBoxTable (d r : ℕ) : Type := (Fin r → Fin d) → (Fin r → Fin d) → RatComplexBox

/-- A name of a matrix on `r` sites: for every `m` a table of boxes with sides of length at most `2⁻ᵐ`. -/
structure EntryName (d r : ℕ) where
  box : ℕ → FiniteBoxTable d r
  width_re : ∀ m σ τ, ((box m σ τ).hiRe - (box m σ τ).loRe : ℚ) ≤ (1 / 2 : ℚ) ^ m
  width_im : ∀ m σ τ, ((box m σ τ).hiIm - (box m σ τ).loIm : ℚ) ≤ (1 / 2 : ℚ) ^ m

/-- The boxes of the name contain the entries of the interaction of the chain. -/
def NamesInteraction (spec : SpinChainSpec) (name : EntryName spec.d spec.r) : Prop := ∀ m σ τ, (name.box m σ τ).Mem (spec.p σ τ)

/-- The code of a rational number: numerator and denominator in lowest terms, as one natural number. -/
def codeRat (q : ℚ) : ℕ := Nat.pair (Encodable.encode q.num) q.den

/-- The code of a box. -/
def codeBox (B : RatComplexBox) : ℕ := Nat.pair (Nat.pair (codeRat B.loRe) (codeRat B.hiRe)) (Nat.pair (codeRat B.loIm) (codeRat B.hiIm))

/-- The code of a table: the list of the codes of its boxes. -/
def codeBoxTable (d r : ℕ) (boxes : FiniteBoxTable d r) : List ℕ := (List.finRange (d ^ r)).flatMap (fun i =>
    (List.finRange (d ^ r)).map (fun j => codeBox (boxes (finFunctionFinEquiv.symm i) (finFunctionFinEquiv.symm j))))

/-- What a procedure has read at stage `t`: the codes of the tables of precision `2⁰, …, 2⁻ᵗ`. It gets only this, `d` and `r`. -/
def tablesRead {d r : ℕ} (name : EntryName d r) (t : ℕ) : List (List ℕ) := (List.range (t + 1)).map fun m => codeBoxTable d r (name.box m)

/-- Polynomials with rational coefficients. The variables are numbered from the innermost quantifier. -/
inductive RCFTerm : Type
  | var (k : ℕ) | const (q : ℚ) | add (t₁ t₂ : RCFTerm) | mul (t₁ t₂ : RCFTerm) | neg (t : RCFTerm)

/-- First-order formulas about real numbers. -/
inductive RCFFormula : Type
  | eq (t₁ t₂ : RCFTerm) | lt (t₁ t₂ : RCFTerm) | and (φ ψ : RCFFormula) | not (φ : RCFFormula) | existsReal (φ : RCFFormula)

/-- The value of a polynomial at given values of the variables. -/
def RCFTerm.eval (env : ℕ → ℝ) : RCFTerm → ℝ
  | .var k => env k
  | .const q => (q : ℝ)
  | .add t₁ t₂ => t₁.eval env + t₂.eval env
  | .mul t₁ t₂ => t₁.eval env * t₂.eval env
  | .neg t => -(t.eval env)

/-- The truth of a formula in `ℝ` at given values of the free variables. -/
def RCFFormula.Holds (env : ℕ → ℝ) : RCFFormula → Prop
  | .eq t₁ t₂ => t₁.eval env = t₂.eval env
  | .lt t₁ t₂ => t₁.eval env < t₂.eval env
  | .and φ ψ => φ.Holds env ∧ ψ.Holds env
  | .not φ => ¬ φ.Holds env
  | .existsReal φ => ∃ x : ℝ, φ.Holds (fun n => Nat.casesOn n x env)

/-- The code of a polynomial. -/
def codeRCFTerm : RCFTerm → ℕ
  | .var k => Nat.pair 0 k
  | .const q => Nat.pair 1 (codeRat q)
  | .add t₁ t₂ => Nat.pair 2 (Nat.pair (codeRCFTerm t₁) (codeRCFTerm t₂))
  | .mul t₁ t₂ => Nat.pair 3 (Nat.pair (codeRCFTerm t₁) (codeRCFTerm t₂))
  | .neg t => Nat.pair 4 (codeRCFTerm t)

/-- The code of a formula. -/
def codeRCFFormula : RCFFormula → ℕ
  | .eq t₁ t₂ => Nat.pair 0 (Nat.pair (codeRCFTerm t₁) (codeRCFTerm t₂))
  | .lt t₁ t₂ => Nat.pair 1 (Nat.pair (codeRCFTerm t₁) (codeRCFTerm t₂))
  | .and φ ψ => Nat.pair 2 (Nat.pair (codeRCFFormula φ) (codeRCFFormula ψ))
  | .not φ => Nat.pair 3 (codeRCFFormula φ)
  | .existsReal φ => Nat.pair 4 (codeRCFFormula φ)

/-! ## 7. The spin-one Heisenberg chain and the Ising chain -/

/-- The spin-one matrix `S^x` in the basis `|1⟩, |0⟩, |-1⟩`. -/
noncomputable def spinOneSx : Matrix (Fin 3) (Fin 3) ℂ := fun i j =>
    if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)
    else 0

/-- The spin-one matrix `S^y`. -/
noncomputable def spinOneSy : Matrix (Fin 3) (Fin 3) ℂ := fun i j => if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) then
      -Complex.I * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)
    else if (i = 1 ∧ j = 0) ∨ (i = 2 ∧ j = 1) then Complex.I * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)
    else 0

/-- The spin-one matrix `S^z`. -/
def spinOneSz : Matrix (Fin 3) (Fin 3) ℂ := fun i j => if i = 0 ∧ j = 0 then 1 else if i = 2 ∧ j = 2 then -1 else 0

/-- The three spin matrices. -/
noncomputable def spinOneGen : Fin 3 → Matrix (Fin 3) (Fin 3) ℂ
  | ⟨0, _⟩ => spinOneSx
  | ⟨1, _⟩ => spinOneSy
  | ⟨2, _⟩ => spinOneSz

/-- A spin rotation: a unitary `U` that acts on `(S^x, S^y, S^z)` as a real orthogonal matrix. All of `SU(2)` acts in this way. -/
def IsSpinOneRotation (U : Matrix (Fin 3) (Fin 3) ℂ) : Prop := U * Uᴴ = 1 ∧ Uᴴ * U = 1 ∧ ∃ R : Matrix (Fin 3) (Fin 3) ℝ,
    Rᵀ * R = 1 ∧ ∀ a : Fin 3, U * spinOneGen a * Uᴴ = ∑ b : Fin 3, (R a b : ℂ) • spinOneGen b

/-- The interaction `S^x ⊗ S^x + S^y ⊗ S^y + S^z ⊗ S^z`. -/
noncomputable def spinOneHeisenbergP : LocalObs 3 2 := fun σ τ => spinOneSx (σ ⟨0, Nat.zero_lt_two⟩) (τ ⟨0, Nat.zero_lt_two⟩) *
      spinOneSx (σ ⟨1, Nat.one_lt_two⟩) (τ ⟨1, Nat.one_lt_two⟩) + spinOneSy (σ ⟨0, Nat.zero_lt_two⟩) (τ ⟨0, Nat.zero_lt_two⟩) *
      spinOneSy (σ ⟨1, Nat.one_lt_two⟩) (τ ⟨1, Nat.one_lt_two⟩) + spinOneSz (σ ⟨0, Nat.zero_lt_two⟩) (τ ⟨0, Nat.zero_lt_two⟩) *
      spinOneSz (σ ⟨1, Nat.one_lt_two⟩) (τ ⟨1, Nat.one_lt_two⟩)

theorem spinOneHeisenbergP_isHermitian : spinOneHeisenbergP.IsHermitian := by sorry

/-- The spin-one Heisenberg antiferromagnet. -/
noncomputable def spinOneHeisenberg : SpinChainSpec where
  d := 3
  r := 2
  hd := Nat.le_succ 2
  hr := Nat.le_succ 1
  p := spinOneHeisenbergP
  hp_herm := spinOneHeisenbergP_isHermitian

/-- The interaction `1 - |00⟩⟨00| - |11⟩⟨11|` of the classical ferromagnetic Ising chain. -/
def classicalIsingP : LocalObs 2 2 := fun σ τ => if σ = τ ∧ σ ⟨0, Nat.zero_lt_two⟩ ≠ σ ⟨1, Nat.one_lt_two⟩ then 1 else 0

theorem classicalIsingP_isHermitian : classicalIsingP.IsHermitian := by sorry

/-- The classical ferromagnetic Ising chain. -/
def classicalIsingFerromagnet : SpinChainSpec where
  d := 2
  r := 2
  hd := le_rfl
  hr := Nat.le_succ 1
  p := classicalIsingP
  hp_herm := classicalIsingP_isHermitian

/-! ## 8. The theorems of others that enter as hypotheses -/

/-- **Tarski's theorem.** A computable function decides from the code of a formula whether it is true in `ℝ`, with `0` for free variables. -/
def TarskiTheorem : Prop := ∃ f : ℕ → Bool, Computable f ∧ ∀ φ : RCFFormula, f (codeRCFFormula φ) = true ↔ φ.Holds (fun _ => 0)

/-- The entropy `-∑ᵢ λᵢ log λᵢ` of a density matrix with the eigenvalues `λᵢ`. -/
noncomputable def vnEntropy {ι : Type*} [Fintype ι] [DecidableEq ι] (ρ : Matrix ι ι ℂ) (hH : ρ.IsHermitian) : ℝ :=
  -∑ i : Fin (Fintype.card ι), hH.eigenvalues₀ i * Real.log (hH.eigenvalues₀ i)

/-- **The theorem of Ukai,** arXiv:2407.12324v1, Corollary 3.2 with Proposition 4.3, for a chain of finite range with the same
number of levels at every site: the entropies of all intervals are bounded in a pure gapped ground state. -/
def UkaiTheorem : Prop := ∀ (spec : SpinChainSpec) (ω : InfiniteLineState spec.d), IsGappedGroundState spec ω → IsPureLineState ω →
    ∃ C : ℝ, ∀ (a : ℤ) (m : ℕ), vnEntropy (stateDensityMatrix ω a m) (stateDensityMatrix_isHermitian ω a m) ≤ C

/-- The sites `p, p + 1, …, p + len - 1` of a ring of `n` sites, counted modulo `n`. -/
def ringArc {n : ℕ} (hn : 0 < n) (p len : ℕ) : Finset (Fin n) :=
  Finset.univ.image (fun j : Fin len => ringSite n hn ⟨p % n, Nat.mod_lt _ hn⟩ j.val)

/-- A gate on a ring of `n` sites: a unitary matrix on the sites `start, …, start + len - 1`. -/
structure RingGate (dDbl n : ℕ) where
  (start len : ℕ)
  hLen : 1 ≤ len
  hLenLe : len ≤ n
  U : LocalObs dDbl len
  hU_mul_conj : U * Uᴴ = 1
  hU_conj_mul : Uᴴ * U = 1

/-- The sites of a gate. -/
def RingGate.arc {dDbl n : ℕ} (hn : 0 < n) (g : RingGate dDbl n) : Finset (Fin n) := ringArc hn g.start g.len

/-- The matrix of a gate on the whole ring. -/
def RingGate.mat {dDbl n : ℕ} (hn : 0 < n) (g : RingGate dDbl n) : LocalObs dDbl n := embedOnRing hn ⟨g.start % n, Nat.mod_lt _ hn⟩ g.U

/-- One layer of a circuit on a ring: gates on disjoint sites. -/
structure RingGateLayer (dDbl n : ℕ) (hn : 0 < n) where
  gates : List (RingGate dDbl n)
  hDisjoint : gates.Pairwise (fun g₁ g₂ => Disjoint (g₁.arc hn) (g₂.arc hn))

/-- The matrix of a layer. -/
def RingGateLayer.unitary {dDbl n : ℕ} {hn : 0 < n} (L : RingGateLayer dDbl n hn) : LocalObs dDbl n :=
  (L.gates.map (fun g => g.mat hn)).prod

/-- The matrix of a circuit, the first layer applied first. -/
def ringCircuitUnitary {dDbl n : ℕ} {hn : 0 < n} (layers : List (RingGateLayer dDbl n hn)) : LocalObs dDbl n :=
  layers.foldl (fun acc L => L.unitary * acc) 1

/-- A gate of a periodic circuit. Its entries are any complex numbers. -/
structure UnroundedPeriodicGate (dDbl period : ℕ) where
  (start len : ℕ)
  hLen : 1 ≤ len
  hStart : start < period
  hLenLe : len ≤ period
  U : LocalObs dDbl len
  hU_mul_conj : U * Uᴴ = 1
  hU_conj_mul : Uᴴ * U = 1

/-- One layer of a periodic circuit: gates on disjoint sites. -/
structure UnroundedPeriodicGateLayer (dDbl period : ℕ) where
  gates : List (UnroundedPeriodicGate dDbl period)
  hDisjoint : gates.Pairwise (fun g₁ g₂ => ∀ (i : Fin g₁.len) (j : Fin g₂.len), (g₁.start + i.val) % period ≠ (g₂.start + j.val) % period)

/-- The length of the longest gate of a layer, `0` for a layer without gates. -/
def UnroundedPeriodicGateLayer.maxGateLen {dDbl period : ℕ} (L : UnroundedPeriodicGateLayer dDbl period) : ℕ :=
  (L.gates.map (·.len)).foldl max 0

/-- The gates of a periodic layer on a ring whose length is a multiple of the period. -/
def UnroundedPeriodicGateLayer.toRingGates {dDbl period n : ℕ} (hn : 0 < n)
    (hpn : period ∣ n) (layer : UnroundedPeriodicGateLayer dDbl period) : List (RingGate dDbl n) :=
  layer.gates.flatMap (fun g => (List.range (n / period)).map (fun q =>
    { start := q * period + g.start, len := g.len, hLen := g.hLen, hLenLe := le_trans g.hLenLe (Nat.le_of_dvd hn hpn), U := g.U,
      hU_mul_conj := g.hU_mul_conj, hU_conj_mul := g.hU_conj_mul }))

/-- The first `seamWidth` and the last `seamWidth` sites of a ring of `L` sites. -/
def seamStrip (L seamWidth : ℕ) : Finset (Fin L) := Finset.univ.filter (fun k => k.val < seamWidth ∨ L ≤ k.val + seamWidth)

/-- A configuration of the doubled ring is a pair of configurations. -/
def doubledRingConfigEquiv (d L : ℕ) : (Fin L → Fin (d * d)) ≃ (Fin L → Fin d) × (Fin L → Fin d) where
  toFun σ := (fun k => (doubledSiteEquiv d (σ k)).1, fun k => (doubledSiteEquiv d (σ k)).2)
  invFun p k := (doubledSiteEquiv d).symm (p.1 k, p.2 k)
  left_inv σ := by funext k; simp
  right_inv p := by apply Prod.ext <;> funext k <;> simp

/-- The doubled Hamiltonian `Ĥ = H ⊗ 1 + 1 ⊗ H̄` of a ring of `L` sites without a twist. -/
def doubledRingHamiltonian (spec : SpinChainSpec) (L : ℕ) (hL : 0 < L) : LocalObs (spec.d * spec.d) L :=
  ∑ z : Fin L, embedOnRing hL z (doubledInteraction spec)

/-- The operator norm of a matrix. -/
noncomputable def opNorm {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) : ℝ := ‖(Matrix.toEuclideanLin A).toContinuousLinearMap‖

/-- The distance of two sites on a ring of `L` sites. -/
def siteDist {L : ℕ} (x y : Fin L) : ℕ := min (max x.val y.val - min x.val y.val) (L - (max x.val y.val - min x.val y.val))

/-- The sites at distance at most `n` from a set of sites. -/
def ringNbhd {L : ℕ} (X : Finset (Fin L)) (n : ℕ) : Finset (Fin L) := Finset.univ.filter fun y => ∃ x ∈ X, siteDist x y ≤ n

/-- The operator `A` acts only on the sites in `U`. -/
def ActsOn {D L : ℕ} (U : Finset (Fin L)) (A : LocalObs D L) : Prop := (∀ σ τ, (∃ x, x ∉ U ∧ σ x ≠ τ x) → A σ τ = 0) ∧
    ∀ σ τ σ' τ', (∀ x, x ∉ U → σ x = τ x) → (∀ x, x ∉ U → σ' x = τ' x) → (∀ x ∈ U, σ x = σ' x ∧ τ x = τ' x) → A σ τ = A σ' τ'

/-- The projection onto the states of the site `x` that are orthogonal to the vacuum. -/
def siteDefect {D L : ℕ} (z : Fin D) (x : Fin L) : LocalObs D L := fun σ τ => if σ = τ ∧ σ x ≠ z then 1 else 0

/-- The vacuum level of a doubled site. -/
def dblVac (spec : SpinChainSpec) : Fin (spec.d * spec.d) :=
  ⟨0, Nat.mul_pos (Nat.lt_of_lt_of_le Nat.zero_lt_two spec.hd) (Nat.lt_of_lt_of_le Nat.zero_lt_two spec.hd)⟩

/-- The doubled vector `ψ ⊗ ψ̄` of a ring. It does not change when `ψ` is multiplied by a phase. -/
def doubledVector {d L : ℕ} (ψ : (Fin L → Fin d) → ℂ) : (Fin L → Fin (d * d)) → ℂ :=
  fun σ => ψ (doubledRingConfigEquiv d L σ).1 * star (ψ (doubledRingConfigEquiv d L σ).2)

/-- **A disentangler of a chain** whose long rings have a uniform gap. Li and Zou, preprint arXiv:2611.06528v1, Supplement, Theorem V.1 with
(28) and (88), in the form (30), and Theorem VI.1 with (156). The hypotheses (86) and (87) of Theorem V.1 hold by their Proposition IV.1
and Lemma IV.2. For the ring of `L` sites with the doubled Hamiltonian `Ĥ` and the ground energy `E`:
(a) `T L` is unitary. (b) It sends the doubled ground vector to the product vacuum. (c) `T (Ĥ - 2 E) T* ≥ κ N`, where `N` counts the sites
that are not in the vacuum. (d) Conjugation with `T L` and with its inverse is exponentially local. -/
def IsDisentangler (spec : SpinChainSpec) (T : ∀ L : ℕ, LocalObs (spec.d * spec.d) L) : Prop :=
  ∃ (κ C μ : ℝ) (L₁ : ℕ), 0 < κ ∧ 0 < C ∧ 0 < μ ∧ ∀ (L : ℕ) (hL : 1 ≤ L), L₁ ≤ L → T L * (T L)ᴴ = 1 ∧ (T L)ᴴ * T L = 1 ∧
      (∀ ψ : (Fin L → Fin spec.d) → ℂ, star ψ ⬝ᵥ ψ = 1 →
        ringHamiltonian spec L hL (OnSiteSymmetry.one spec) *ᵥ ψ = (ringGroundEnergy spec L hL (OnSiteSymmetry.one spec) : ℂ) • ψ →
        T L *ᵥ doubledVector ψ = Pi.single (fun _ => dblVac spec) 1) ∧ (T L * (doubledRingHamiltonian spec L hL -
        ((2 * ringGroundEnergy spec L hL (OnSiteSymmetry.one spec) : ℝ) : ℂ) • 1) * (T L)ᴴ -
          (κ : ℂ) • ∑ x : Fin L, siteDefect (dblVac spec) x).PosSemidef ∧
      ∀ (X : Finset (Fin L)) (A : LocalObs (spec.d * spec.d) L), X.Nonempty → ActsOn X A → ∀ n : ℕ,
        (∃ B, ActsOn (ringNbhd X n) B ∧ opNorm (T L * A * (T L)ᴴ - B) ≤ C * X.card * opNorm A * Real.exp (-μ * n)) ∧
        (∃ B, ActsOn (ringNbhd X n) B ∧ opNorm ((T L)ᴴ * A * T L - B) ≤ C * X.card * opNorm A * Real.exp (-μ * n))

/-- **The truncated circuits.** Li and Zou, the same Supplement, Theorem V.1, item 3 with (90): for every scale `s = 2ᵏ r₀` there is a
circuit with period `448 s`, the same for all rings, and on every ring of at least `C_stop s` sites a circuit `V` that has the same
gates away from the seam and approximates `T L`. `V` is the inverse of their circuit `U_{L,<s}`: the adjoint gates in the reversed
order. Only rings whose length is a multiple of the period are considered. Two numbers are not in the text of Theorem V.1. The strip of
`486 s` sites on both sides of the seam is in Step 2 of its proof. The bound `C_len s`, for each gate and for the sum of the longest gates, follows
from Step 1 with Lemmas V.3 and V.4: at each scale below `s` a bounded number of layers, with gates shorter than `1048` times the scale. -/
def HasTruncatedCircuits {D : ℕ} (T : ∀ L : ℕ, LocalObs D L) : Prop := ∃ (C b : ℝ) (r₀ C_stop C_len : ℕ), 0 < C ∧ 0 < b ∧ 1 ≤ r₀ ∧
    ∀ k s : ℕ, s = 2 ^ k * r₀ → ∃ layers : List (UnroundedPeriodicGateLayer D (448 * s)), (layers.map (·.maxGateLen)).sum ≤ C_len * s ∧
        ∀ (L : ℕ) (hL : 0 < L), C_stop * s ≤ L → ∀ hper : 448 * s ∣ L,
          ∃ circuit : List (RingGateLayer D L hL), circuit.length = layers.length ∧
            (∀ (ℓ : ℕ) (h₁ : ℓ < circuit.length) (h₂ : ℓ < layers.length), (∀ g ∈ circuit[ℓ].gates, g.len ≤ C_len * s) ∧
              (circuit[ℓ].gates.filter fun g => decide (Disjoint (g.arc hL) (seamStrip L (486 * s)))).Perm
                ((layers[ℓ].toRingGates hL hper).filter fun g => decide (Disjoint (g.arc hL) (seamStrip L (486 * s))))) ∧
            ∀ (p len : ℕ) (A : LocalObs D L), ActsOn (ringArc hL p len) A →
              opNorm (T L * A * (T L)ᴴ - ringCircuitUnitary circuit * A * (ringCircuitUnitary circuit)ᴴ) ≤
                C * len * opNorm A * Real.exp (-b * s) ∧
              opNorm ((T L)ᴴ * A * T L - (ringCircuitUnitary circuit)ᴴ * A * ringCircuitUnitary circuit) ≤
                C * len * opNorm A * Real.exp (-b * s)

/-- **The theorem of Li and Zou,** a preprint, for all chains: if the rings of all large lengths have a uniform gap, the chain has a
disentangler, and the same unitaries have truncated circuits. -/
def LiZouTheorem : Prop := ∀ (spec : SpinChainSpec) (δ : ℝ) (N₀ : ℕ), 0 < δ →
    (∀ (n : ℕ) (hn : 1 ≤ n), N₀ ≤ n → δ ≤ ringUntwistedGap spec n hn) →
      ∃ T : ∀ L : ℕ, LocalObs (spec.d * spec.d) L, IsDisentangler spec T ∧ HasTruncatedCircuits T

/-- **The theorem of OpenAI on the spin-one chain,** preprint of September 24, 2026, Theorem 1.1: on every ring of even length at least
`2304` the ground level is simple, and the first spacing is larger than `(log 20) / 784`. -/
def OpenAITheorem : Prop := ∀ (L : ℕ) (h2L : 1 ≤ 2 * L), 2304 ≤ 2 * L → Real.log 20 / 784 < ringUntwistedGap spinOneHeisenberg (2 * L) h2L

/-! ## 9. The compared theorems, with open proofs -/

open Filter Topology

/-- **Theorem 1.1, the equivalence.** For every chain these are equivalent:
(1) there is exactly one ground state on the line, and its gap is positive,
(2) the rings without a twist of all large lengths have first spacings above one positive number,
(3) for some `b ≥ 1` the rings without a twist of all large lengths `b n` have first spacings above one positive number,
(4) there is a certificate at some positive rational number. -/
theorem theorem_1_1_equivalence (ukai : UkaiTheorem) (liZou : LiZouTheorem) (spec : SpinChainSpec) :
    let cond1 : Prop := ∃ ω : InfiniteLineState spec.d, IsGroundState spec ω ∧ HasUniqueGroundState spec ∧ 0 < bulkGap spec ω
    let cond2 : Prop := ∃ δ : ℝ, 0 < δ ∧ ∃ N₀ : ℕ, ∀ (n : ℕ) (hn : 1 ≤ n), N₀ ≤ n → δ ≤ ringUntwistedGap spec n hn
    let cond3 : Prop := ∃ b : ℕ, 1 ≤ b ∧ ∃ δ : ℝ, 0 < δ ∧ ∃ N₀ : ℕ, ∀ (n : ℕ) (hn : 1 ≤ b * n), N₀ ≤ n →
      δ ≤ ringUntwistedGap spec (b * n) hn
    let cond4 : Prop := ∃ h : ℚ, 0 < h ∧ HasFiniteCertificate spec h
    (cond1 ↔ cond2) ∧ (cond2 ↔ cond3) ∧ (cond3 ↔ cond4) := by sorry

/-- **Theorem 1.1, the certificate at `h`.** For a positive rational number `h` there is a certificate at `h` if and only if there is
exactly one ground state on the line and its gap is larger than `h`. -/
theorem theorem_1_1_certificate (ukai : UkaiTheorem) (liZou : LiZouTheorem) (spec : SpinChainSpec) (h : ℚ) (hh : 0 < h) :
    HasFiniteCertificate spec h ↔
      ∃ ω : InfiniteLineState spec.d, IsGroundState spec ω ∧ HasUniqueGroundState spec ∧ (h : ℝ) < bulkGap spec ω := by sorry

/-- **Theorem 1.1, the existence of a certificate is semidecidable.** One computable procedure for all chains accepts at some stage if and
only if the chain has a certificate at some positive rational number. -/
theorem theorem_1_1_semidecidable (tarski : TarskiTheorem) :
    ∃ step : (ℕ × ℕ) × List (List ℕ) → Bool, Computable step ∧
      ∀ (spec : SpinChainSpec) (name : EntryName spec.d spec.r), NamesInteraction spec name →
        ((∃ t : ℕ, step ((spec.d, spec.r), tablesRead name t) = true) ↔ ∃ h : ℚ, 0 < h ∧ HasFiniteCertificate spec h) := by sorry

/-- **Theorem 1.1, recognition.** One computable procedure for all chains accepts at some stage if and only if there is exactly one ground
state on the line and its gap is positive. Nothing is promised about the chain. -/
theorem theorem_1_1_recognition (ukai : UkaiTheorem) (liZou : LiZouTheorem) (tarski : TarskiTheorem) :
    ∃ step : (ℕ × ℕ) × List (List ℕ) → Bool, Computable step ∧
      ∀ (spec : SpinChainSpec) (name : EntryName spec.d spec.r), NamesInteraction spec name →
        ((∃ t : ℕ, step ((spec.d, spec.r), tablesRead name t) = true) ↔
          ∃ ω : InfiniteLineState spec.d, IsGroundState spec ω ∧ HasUniqueGroundState spec ∧ 0 < bulkGap spec ω) := by sorry

/-- **Convergent lower bounds (Section 6).** One computable function for all chains gives a fraction at every stage. The fractions never
decrease. They converge to the gap `γ` if there is exactly one ground state, also for `γ = 0`. Otherwise all of them are `0`. -/
theorem theorem_1_1_lower_bounds (ukai : UkaiTheorem) (liZou : LiZouTheorem) (tarski : TarskiTheorem) :
    ∃ step : (ℕ × ℕ) × List (List ℕ) → ℕ × ℕ, Computable step ∧ (∀ a, 0 < (step a).2) ∧
      ∀ (spec : SpinChainSpec) (name : EntryName spec.d spec.r), NamesInteraction spec name →
        let bound : ℕ → ℝ := fun t =>
          ((step ((spec.d, spec.r), tablesRead name t)).1 : ℝ) / ((step ((spec.d, spec.r), tablesRead name t)).2 : ℝ)
        Monotone bound ∧
        (∀ ω : InfiniteLineState spec.d, IsGroundState spec ω → HasUniqueGroundState spec →
          Tendsto bound atTop (nhds (bulkGap spec ω))) ∧
        (¬ HasUniqueGroundState spec → ∀ t : ℕ, bound t = 0) := by sorry

/-- **Theorem 1.1, the gap is computable.** One computable procedure for all chains: if there is exactly one ground state, it stops for
every rational `δ > 0`, and each fraction that it returns is within `δ` of the gap `γ`. The case `γ = 0` is included. -/
theorem theorem_1_1_gap (ukai : UkaiTheorem) (liZou : LiZouTheorem) (tarski : TarskiTheorem) :
    ∃ step : ((ℕ × ℕ) × List (List ℕ)) × ℕ → Option (ℕ × ℕ), Computable step ∧
      ∀ (spec : SpinChainSpec) (name : EntryName spec.d spec.r), NamesInteraction spec name →
        ∀ (ω : InfiniteLineState spec.d), IsGroundState spec ω → HasUniqueGroundState spec → ∀ (δ : ℚ), 0 < δ →
          (∃ (t : ℕ) (q : ℕ × ℕ), step (((spec.d, spec.r), tablesRead name t), codeRat δ) = some q) ∧
          ∀ (t : ℕ) (q : ℕ × ℕ), step (((spec.d, spec.r), tablesRead name t), codeRat δ) = some q →
            0 < q.2 ∧ |(q.1 : ℝ) / (q.2 : ℝ) - bulkGap spec ω| < (δ : ℝ) := by sorry

/-- **Theorem 1.1, the gap of a chain with computable entries.** One partial recursive function takes `d`, `r`, a program for the entries
and a rational `δ > 0`. If there is exactly one ground state, it returns a fraction within `δ` of the gap. -/
theorem theorem_1_1_gap_program (ukai : UkaiTheorem) (liZou : LiZouTheorem) (tarski : TarskiTheorem) :
    ∃ F : ((ℕ × ℕ) × Nat.Partrec.Code) × ℕ →. ℕ × ℕ, Partrec F ∧
      ∀ (spec : SpinChainSpec) (name : EntryName spec.d spec.r), NamesInteraction spec name →
        ∀ c : Nat.Partrec.Code, (∀ m, c.eval m = Part.some (Encodable.encode (codeBoxTable spec.d spec.r (name.box m)))) →
        ∀ (ω : InfiniteLineState spec.d), IsGroundState spec ω → HasUniqueGroundState spec → ∀ (δ : ℚ), 0 < δ →
          ∃ q : ℕ × ℕ, F (((spec.d, spec.r), c), codeRat δ) = Part.some q ∧
            0 < q.2 ∧ |(q.1 : ℝ) / (q.2 : ℝ) - bulkGap spec ω| < (δ : ℝ) := by sorry

/-- **Proposition 2.1.** If for some `b ≥ 1` the rings without a twist of all large lengths `b n` have a first spacing of at least `δ > 0`,
there is exactly one ground state on the line, and its gap is at least `δ`. The proof uses only the first part of `liZou`, the disentangler. -/
theorem proposition_2_1 (liZou : LiZouTheorem) (spec : SpinChainSpec) (b : ℕ) (hb : 1 ≤ b) (δ : ℝ) (hδ : 0 < δ)
    (hring : ∃ N₀ : ℕ, ∀ (n : ℕ) (hn : 1 ≤ b * n), N₀ ≤ n → δ ≤ ringUntwistedGap spec (b * n) hn) :
    ∃ ω : InfiniteLineState spec.d, IsGroundState spec ω ∧ HasUniqueGroundState spec ∧ δ ≤ bulkGap spec ω := by sorry

/-- **Theorem 3.1, positive gap.** Let `ω` be the only ground state on the line, with a gap `γ > 0`. Then, uniformly in the twist `g`,
(a) the first spacings `γ_{n,g}` converge to `γ`,
(b) the ground level of every long ring is simple, also for odd length,
(c) the distance functions of the spectra of `H_{n,g} - E_{n,g}` converge on every bounded interval to the distance function of the
spectrum of the line. Moreover
(d) `γ` is the lowest point of the spectrum of the line above `0`. -/
theorem theorem_3_1_positive_gap (ukai : UkaiTheorem) (spec : SpinChainSpec) (ω : InfiniteLineState spec.d)
    (hω : IsGroundState spec ω) (huniq : HasUniqueGroundState spec) (hpos : 0 < bulkGap spec ω) :
    (∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ (n : ℕ) (hn : 1 ≤ n), N₀ ≤ n →
      ∀ g : OnSiteSymmetry spec, |ringGap spec n hn g - bulkGap spec ω| < ε) ∧
    (∃ N₀ : ℕ, ∀ (n : ℕ) (hn : 1 ≤ n), N₀ ≤ n → ∀ g : OnSiteSymmetry spec, 0 < ringGap spec n hn g) ∧
    (∀ R : ℝ, ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ (n : ℕ) (hn : 1 ≤ n), N₀ ≤ n →
      ∀ g : OnSiteSymmetry spec, ∀ x ∈ Set.Icc (-R) R,
        |Metric.infDist x (ringShiftedSpectrum spec n hn g) - Metric.infDist x (gnsSpectrum spec ω)| < ε) ∧
    IsLeast (gnsSpectrum spec ω \ {0}) (bulkGap spec ω) := by sorry

/-- **Theorem 3.1, gap zero.** If `ω` is the only ground state on the line and its gap is `0`, the first spacings `γ_{n,g}` converge to `0`,
uniformly in the twist `g`. -/
theorem theorem_3_1_zero_gap (spec : SpinChainSpec) (ω : InfiniteLineState spec.d) (hω : IsGroundState spec ω)
    (huniq : HasUniqueGroundState spec) (hzero : bulkGap spec ω = 0) :
    ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ (n : ℕ) (hn : 1 ≤ n), N₀ ≤ n →
      ∀ g : OnSiteSymmetry spec, |ringGap spec n hn g| < ε := by sorry

/-- **The spectrum in Theorem 3.1.** Let `ω` be the only ground state on the line. It has a cyclic representation, in every cyclic
representation there is a Hamiltonian, that is a self-adjoint operator `T` with `T X Ω = [H, X] Ω` for all local `X`, and the spectrum of
every such operator is `gnsSpectrum`. -/
theorem theorem_3_1_spectrum (spec : SpinChainSpec) (ω : InfiniteLineState spec.d) (hω : IsGroundState spec ω)
    (huniq : HasUniqueGroundState spec) :
    Nonempty (LineRepresentation ω) ∧ ∀ R : LineRepresentation ω, (∃ T : R.H →ₗ.[ℂ] R.H, IsHamiltonian spec R T) ∧
      ∀ T : R.H →ₗ.[ℂ] R.H, IsHamiltonian spec R T → opSpectrum T = (fun lam : ℝ => (lam : ℂ)) '' gnsSpectrum spec ω := by sorry

/-- **Theorem 4.1.** If `G Ω = 0`, `G ≥ k N`, `G ≥ g (1 - P)`, `0 < h < g` and `ε C(M, h) < min (1, k (1 - h/g))`, then for `0 ≤ s ≤ 1`
the lowest eigenvalue of `G + s V` is simple, and the next one is higher by at least `g (1 - s ε C(M, h) / k)`, which is more than `h`. -/
theorem theorem_4_1 (P : ProductFrameRing) (hB : P.SatisfiesBounds) (h : ℝ) (hh : 0 < h) (hhg : h < P.g)
    (hsmall : P.ε * flowConstC P.M h < min 1 (P.k * (1 - h / P.g))) :
    ∀ s ∈ Set.Icc (0 : ℝ) 1,
      h < P.g * (1 - s * P.ε * flowConstC P.M h / P.k) ∧ P.g * (1 - s * P.ε * flowConstC P.M h / P.k) ≤ P.gap s ∧ 0 < P.gap s := by sorry

/-- **Proposition 5.1 (soundness).** If there is a certificate at `h`, there is exactly one ground state on the line, and its gap is larger
than `h`. -/
theorem proposition_5_1 (liZou : LiZouTheorem) (spec : SpinChainSpec) (h : ℚ) (hcert : HasFiniteCertificate spec h) :
    ∃ ω : InfiniteLineState spec.d, IsGroundState spec ω ∧ HasUniqueGroundState spec ∧ (h : ℝ) < bulkGap spec ω := by sorry

/-- **Theorem 5.2 (completeness).** If there is exactly one ground state on the line and its gap is `γ`, there is a certificate at every
rational number `h` with `0 < h < γ`. -/
theorem theorem_5_2 (ukai : UkaiTheorem) (liZou : LiZouTheorem) (spec : SpinChainSpec) (ω : InfiniteLineState spec.d)
    (hω : IsGroundState spec ω) (huniq : HasUniqueGroundState spec) (h : ℚ) (hh : 0 < h) (hlt : (h : ℝ) < bulkGap spec ω) :
    HasFiniteCertificate spec h := by sorry

/-- **Section 6, the decision under a promise.** One computable procedure for all chains and all rational `h > 0`: if there is exactly one
ground state and either `γ = 0` or `γ ≥ h`, it stops, and its answer is `true` for `γ ≥ h` and `false` for `γ = 0`. -/
theorem section_6_promise (ukai : UkaiTheorem) (liZou : LiZouTheorem) (tarski : TarskiTheorem) :
    ∃ step : ((ℕ × ℕ) × List (List ℕ)) × ℕ → Option Bool, Computable step ∧
      ∀ (spec : SpinChainSpec) (name : EntryName spec.d spec.r), NamesInteraction spec name →
        ∀ (ω : InfiniteLineState spec.d), IsGroundState spec ω → HasUniqueGroundState spec →
          ∀ (h : ℚ), 0 < h → (bulkGap spec ω = 0 ∨ (h : ℝ) ≤ bulkGap spec ω) →
            (∃ (t : ℕ) (b : Bool), step (((spec.d, spec.r), tablesRead name t), codeRat h) = some b) ∧
            ∀ (t : ℕ) (b : Bool), step (((spec.d, spec.r), tablesRead name t), codeRat h) = some b →
              (b = true ↔ (h : ℝ) ≤ bulkGap spec ω) ∧ (b = false ↔ bulkGap spec ω = 0) := by sorry

/-- **Theorem 7.1.** One computable procedure for all chains: if there is exactly one ground state, it stops for every rational `δ > 0`,
and for each number `n₀` that it returns, `|γ_{n,g} - γ| < δ` on all rings of `n ≥ n₀` sites and for all twists `g`. The case `γ = 0` is
included, and the procedure is told nothing about the symmetries. -/
theorem theorem_7_1 (ukai : UkaiTheorem) (liZou : LiZouTheorem) (tarski : TarskiTheorem) :
    ∃ step : ((ℕ × ℕ) × List (List ℕ)) × ℕ → Option ℕ, Computable step ∧
      ∀ (spec : SpinChainSpec) (name : EntryName spec.d spec.r), NamesInteraction spec name →
        ∀ (ω : InfiniteLineState spec.d), IsGroundState spec ω → HasUniqueGroundState spec → ∀ (δ : ℚ), 0 < δ →
          (∃ t n₀ : ℕ, step (((spec.d, spec.r), tablesRead name t), codeRat δ) = some n₀) ∧
          ∀ t n₀ : ℕ, step (((spec.d, spec.r), tablesRead name t), codeRat δ) = some n₀ →
            ∀ (n : ℕ) (hn : 1 ≤ n), n₀ ≤ n → ∀ g : OnSiteSymmetry spec, |ringGap spec n hn g - bulkGap spec ω| < (δ : ℝ) := by sorry

/-- **Theorem 7.1 for a chain with computable entries.** One partial recursive function takes `d`, `r`, a program for the entries and a
rational `δ > 0`. If there is exactly one ground state, it returns a number `n₀` as in `theorem_7_1`. -/
theorem theorem_7_1_program (ukai : UkaiTheorem) (liZou : LiZouTheorem) (tarski : TarskiTheorem) :
    ∃ F : ((ℕ × ℕ) × Nat.Partrec.Code) × ℕ →. ℕ, Partrec F ∧
      ∀ (spec : SpinChainSpec) (name : EntryName spec.d spec.r), NamesInteraction spec name →
        ∀ c : Nat.Partrec.Code, (∀ m, c.eval m = Part.some (Encodable.encode (codeBoxTable spec.d spec.r (name.box m)))) →
        ∀ (ω : InfiniteLineState spec.d), IsGroundState spec ω → HasUniqueGroundState spec → ∀ (δ : ℚ), 0 < δ →
          ∃ n₀ : ℕ, F (((spec.d, spec.r), c), codeRat δ) = Part.some n₀ ∧
            ∀ (n : ℕ) (hn : 1 ≤ n), n₀ ≤ n → ∀ g : OnSiteSymmetry spec, |ringGap spec n hn g - bulkGap spec ω| < (δ : ℝ) := by sorry

/-- **Section 8, the spin-one Heisenberg antiferromagnet.** There is exactly one ground state on the line among all states. Its gap `γ` is at
least `(log 20) / 784`. The first spacings of the rings converge to `γ`, uniformly in the twist, and the ground level of every long ring is
simple, also for odd length. One program computes `γ` to any rational accuracy `δ > 0`, and another one a length from which on all
first spacings are within `δ` of `γ`. -/
theorem section_8_heisenberg (ukai : UkaiTheorem) (liZou : LiZouTheorem) (tarski : TarskiTheorem) (openAI : OpenAITheorem) :
    ∃ ω : InfiniteLineState spinOneHeisenberg.d,
      IsGroundState spinOneHeisenberg ω ∧ HasUniqueGroundState spinOneHeisenberg ∧
      Real.log 20 / 784 ≤ bulkGap spinOneHeisenberg ω ∧
      (∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ (n : ℕ) (hn : 1 ≤ n), N₀ ≤ n → ∀ g : OnSiteSymmetry spinOneHeisenberg,
        |ringGap spinOneHeisenberg n hn g - bulkGap spinOneHeisenberg ω| < ε) ∧
      (∃ N₀ : ℕ, ∀ (n : ℕ) (hn : 1 ≤ n), N₀ ≤ n → ∀ g : OnSiteSymmetry spinOneHeisenberg, 0 < ringGap spinOneHeisenberg n hn g) ∧
      (∃ F : ℕ →. ℕ × ℕ, Partrec F ∧ ∀ δ : ℚ, 0 < δ → ∃ q : ℕ × ℕ, F (codeRat δ) = Part.some q ∧
        0 < q.2 ∧ |(q.1 : ℝ) / (q.2 : ℝ) - bulkGap spinOneHeisenberg ω| < (δ : ℝ)) ∧
      (∃ F : ℕ →. ℕ, Partrec F ∧ ∀ δ : ℚ, 0 < δ → ∃ n₀ : ℕ, F (codeRat δ) = Part.some n₀ ∧
        ∀ (n : ℕ) (hn : 1 ≤ n), n₀ ≤ n → ∀ g : OnSiteSymmetry spinOneHeisenberg,
          |ringGap spinOneHeisenberg n hn g - bulkGap spinOneHeisenberg ω| < (δ : ℝ)) := by sorry

/-- **Section 8, the spin matrices.** They satisfy `(S^x)² + (S^y)² + (S^z)² = 2`, and every spin rotation is an on-site symmetry of the
Heisenberg chain. So the twists in `section_8_heisenberg` contain all spin rotations. -/
theorem section_8_rotations :
    spinOneSx * spinOneSx + spinOneSy * spinOneSy + spinOneSz * spinOneSz = (2 : ℂ) • 1 ∧
    ∀ U : Matrix (Fin 3) (Fin 3) ℂ, IsSpinOneRotation U → ∃ g : OnSiteSymmetry spinOneHeisenberg, g.U = U := by sorry

/-- **Section 1, the gap of Xu et al.** If there is exactly one ground state, their bulk gap is `γ`. -/
theorem section_1_xu (spec : SpinChainSpec) (ω : InfiniteLineState spec.d) (hω : IsGroundState spec ω)
    (huniq : HasUniqueGroundState spec) : xuSupGap spec = bulkGap spec ω := by sorry

/-- **Section 1, the Ising chain.** The classical ferromagnetic Ising chain has two different uniform ground states with positive gaps, but
the first spacing of every ring of `n ≥ 2` sites is `0`. -/
theorem section_1_ising :
    (∃ ω₀ ω₁ : InfiniteLineState 2, ω₀ ≠ ω₁ ∧ (∀ a a' m X, ω₀.eval a m X = ω₀.eval a' m X ∧ ω₁.eval a m X = ω₁.eval a' m X) ∧
      IsGroundState classicalIsingFerromagnet ω₀ ∧ IsGroundState classicalIsingFerromagnet ω₁ ∧
      0 < bulkGap classicalIsingFerromagnet ω₀ ∧ 0 < bulkGap classicalIsingFerromagnet ω₁) ∧
    ∀ (n : ℕ) (hn : 2 ≤ n), ringUntwistedGap classicalIsingFerromagnet n (Nat.le_trans (Nat.le_succ 1) hn) = 0 := by sorry

end UniqueGroundState1DSpectralGap
