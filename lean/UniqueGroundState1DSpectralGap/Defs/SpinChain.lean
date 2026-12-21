-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Topology.MetricSpace.HausdorffDistance

@[expose] public section

namespace UniqueGroundState1DSpectralGap

open scoped BigOperators Matrix ComplexOrder

/-! ## Concrete 1D translation-invariant finite-range quantum spin chains -/

/-- A local observable on `m` consecutive `d`-dimensional quantum spins. -/
abbrev LocalObs (d m : ℕ) : Type :=
  Matrix (Fin m → Fin d) (Fin m → Fin d) ℂ

/-- A translation-invariant finite-range 1D quantum spin chain specified by
on-site dimension `d ≥ 2`, interaction range `r ≥ 1`, and a self-adjoint
local interaction matrix `p` on `r` consecutive spins. -/
structure SpinChainSpec where
  d : ℕ
  r : ℕ
  hd : 2 ≤ d
  hr : 1 ≤ r
  p : LocalObs d r
  hp_herm : p.IsHermitian

/-- The `r`-fold tensor power of a single-site matrix `U`. -/
def tensorPowerMatrix {d : ℕ} (r : ℕ) (U : Matrix (Fin d) (Fin d) ℂ) : LocalObs d r :=
  fun σ τ => ∏ j : Fin r, U (σ j) (τ j)

/-- An on-site symmetry unitary `g` acting identically on every site and preserving
the interaction term `p`. -/
structure OnSiteSymmetry (spec : SpinChainSpec) where
  U : Matrix (Fin spec.d) (Fin spec.d) ℂ
  hU_mul_conj : U * Uᴴ = 1
  hU_conj_mul : Uᴴ * U = 1
  hU_preserves :
    tensorPowerMatrix spec.r U * spec.p * (tensorPowerMatrix spec.r U)ᴴ = spec.p

/-- The trivial (untwisted) on-site symmetry. -/
def OnSiteSymmetry.one (spec : SpinChainSpec) : OnSiteSymmetry spec where
  U := 1
  hU_mul_conj := by simp
  hU_conj_mul := by simp
  hU_preserves := by
    have htp : tensorPowerMatrix spec.r (1 : Matrix (Fin spec.d) (Fin spec.d) ℂ) = 1 := by
      ext σ τ
      by_cases h : σ = τ
      · subst h
        simp [tensorPowerMatrix]
      · simp only [tensorPowerMatrix, Matrix.one_apply, h, ↓reduceIte]
        have ⟨j, hj⟩ : ∃ j, σ j ≠ τ j := Function.ne_iff.mp h
        exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])
    simp [htp]

/-! ## Concrete finite-volume twisted ring Hamiltonians and spectra -/

/-- Site `(x + j) mod n` on an `n`-site periodic ring. -/
def ringSite (n : ℕ) (hn : 0 < n) (x : Fin n) (j : ℕ) : Fin n :=
  ⟨(x.val + j) % n, Nat.mod_lt _ hn⟩

/-- The unitary acting as `U` on the right portion of an `r`-site term starting at `x`
that crosses the cut between site `n - 1` and site `0`, and as identity on the left portion. -/
def twistUnitary {d : ℕ} (r n : ℕ) (x : Fin n) (U : Matrix (Fin d) (Fin d) ℂ) : LocalObs d r :=
  fun σ τ =>
    ∏ j : Fin r,
      if n ≤ x.val + j.val then U (σ j) (τ j)
      else (if σ j = τ j then 1 else 0)

/-- The twisted local interaction term starting at site `x` on an `n`-site ring. -/
def twistTerm (spec : SpinChainSpec) (n : ℕ) (x : Fin n) (g : OnSiteSymmetry spec) :
    LocalObs spec.d spec.r :=
  twistUnitary spec.r n x g.U * spec.p * (twistUnitary spec.r n x g.U)ᴴ

/-- Embed an `r`-site local operator `A` at starting site `x` on an `n`-site ring. -/
def embedOnRing {d r n : ℕ} (hn : 0 < n) (x : Fin n) (A : LocalObs d r) : LocalObs d n :=
  fun σ τ =>
    if ∀ k : Fin n, (∀ j : Fin r, ringSite n hn x j.val ≠ k) → σ k = τ k then
      A (fun j => σ (ringSite n hn x j.val)) (fun j => τ (ringSite n hn x j.val))
    else 0

/-- The finite-volume twisted ring Hamiltonian `H_{n,g}` on an `n`-site ring. -/
def ringHamiltonian (spec : SpinChainSpec) (n : ℕ) (hn : 0 < n)
    (g : OnSiteSymmetry spec) : LocalObs spec.d n :=
  ∑ x : Fin n, embedOnRing hn x (twistTerm spec n x g)

theorem twistTerm_isHermitian (spec : SpinChainSpec) (n : ℕ) (x : Fin n)
    (g : OnSiteSymmetry spec) : (twistTerm spec n x g).IsHermitian := by
  unfold twistTerm
  rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, spec.hp_herm.eq, Matrix.mul_assoc]

theorem embedOnRing_isHermitian {d r n : ℕ} (hn : 0 < n) (x : Fin n)
    {A : LocalObs d r} (hA : A.IsHermitian) : (embedOnRing hn x A).IsHermitian := by
  ext σ τ
  change star (embedOnRing hn x A τ σ) = embedOnRing hn x A σ τ
  unfold embedOnRing
  split_ifs with h1 h2 h2
  · have hEntry := congrFun (congrFun hA.eq (fun j => σ (ringSite n hn x j.val)))
      (fun j => τ (ringSite n hn x j.val))
    simpa [Matrix.conjTranspose_apply] using hEntry
  · exact absurd (fun k hk => (h1 k hk).symm) h2
  · exact absurd (fun k hk => (h2 k hk).symm) h1
  · exact star_zero ℂ

theorem ringHamiltonian_isHermitian (spec : SpinChainSpec) (n : ℕ) (hn : 0 < n)
    (g : OnSiteSymmetry spec) : (ringHamiltonian spec n hn g).IsHermitian := by
  unfold ringHamiltonian
  rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
  exact Finset.sum_congr rfl (fun x _ => (embedOnRing_isHermitian hn x (twistTerm_isHermitian spec n x g)).eq)

/-- Pure term-mode cardinality lower bound `2 ≤ Fintype.card (Fin n → Fin spec.d)` for `1 ≤ n`. -/
theorem two_le_card_ringConfig (spec : SpinChainSpec) (n : ℕ) (hn : 1 ≤ n) :
    2 ≤ Fintype.card (Fin n → Fin spec.d) := by
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  exact le_trans spec.hd (Nat.le_self_pow (Nat.ne_of_gt (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)) spec.d)

theorem one_le_card_ringConfig (spec : SpinChainSpec) (n : ℕ) (hn : 1 ≤ n) :
    1 ≤ Fintype.card (Fin n → Fin spec.d) :=
  Nat.le_trans (Nat.succ_le_succ (Nat.zero_le 1)) (two_le_card_ringConfig spec n hn)

/-- The ground-state energy `E_{n,g}` of the twisted ring Hamiltonian `H_{n,g}`. -/
noncomputable def ringGroundEnergy (spec : SpinChainSpec) (n : ℕ) (hn : 1 ≤ n)
    (g : OnSiteSymmetry spec) : ℝ :=
  (ringHamiltonian_isHermitian spec n (Nat.lt_of_lt_of_le Nat.zero_lt_one hn) g).eigenvalues₀
    ⟨Fintype.card (Fin n → Fin spec.d) - 1,
      Nat.sub_lt (Nat.lt_of_lt_of_le Nat.zero_lt_one (one_le_card_ringConfig spec n hn)) Nat.zero_lt_one⟩

/-- The second-lowest eigenvalue (counted with multiplicity) of `H_{n,g}`. -/
noncomputable def ringSecondEnergy (spec : SpinChainSpec) (n : ℕ) (hn : 1 ≤ n)
    (g : OnSiteSymmetry spec) : ℝ :=
  (ringHamiltonian_isHermitian spec n (Nat.lt_of_lt_of_le Nat.zero_lt_one hn) g).eigenvalues₀
    ⟨Fintype.card (Fin n → Fin spec.d) - 2,
      Nat.sub_lt (Nat.lt_of_lt_of_le Nat.zero_lt_one (one_le_card_ringConfig spec n hn))
        (Nat.succ_pos 1)⟩

/-- The first spectral spacing `γ_{n,g}` (counted with multiplicity) of `H_{n,g}`. -/
noncomputable def ringGap (spec : SpinChainSpec) (n : ℕ) (hn : 1 ≤ n)
    (g : OnSiteSymmetry spec) : ℝ :=
  ringSecondEnergy spec n hn g - ringGroundEnergy spec n hn g

/-- The untwisted ring first spacing `γ_n = γ_{n,1}`. -/
noncomputable def ringUntwistedGap (spec : SpinChainSpec) (n : ℕ) (hn : 1 ≤ n) : ℝ :=
  ringGap spec n hn (OnSiteSymmetry.one spec)

/-- The shifted spectrum `spec(H_{n,g} - E_{n,g})` as a subset of `ℝ`. -/
noncomputable def ringShiftedSpectrum (spec : SpinChainSpec) (n : ℕ) (hn : 1 ≤ n)
    (g : OnSiteSymmetry spec) : Set ℝ :=
  Set.range (fun i =>
    (ringHamiltonian_isHermitian spec n (Nat.lt_of_lt_of_le Nat.zero_lt_one hn) g).eigenvalues₀ i
      - ringGroundEnergy spec n hn g)

/-- Nonnegativity of the first spectral spacing `γ_{n,g} ≥ 0`. -/
theorem ringGap_nonneg (spec : SpinChainSpec) (n : ℕ) (hn : 1 ≤ n)
    (g : OnSiteSymmetry spec) : 0 ≤ ringGap spec n hn g := by
  unfold ringGap ringSecondEnergy ringGroundEnergy
  have hle :
      (⟨Fintype.card (Fin n → Fin spec.d) - 2,
        Nat.sub_lt (Nat.lt_of_lt_of_le Nat.zero_lt_one (one_le_card_ringConfig spec n hn))
          (Nat.succ_pos 1)⟩ : Fin (Fintype.card (Fin n → Fin spec.d))) ≤
      ⟨Fintype.card (Fin n → Fin spec.d) - 1,
        Nat.sub_lt (Nat.lt_of_lt_of_le Nat.zero_lt_one (one_le_card_ringConfig spec n hn))
          Nat.zero_lt_one⟩ := by
    exact Nat.sub_le_sub_left (Nat.le_succ 1) _
  exact sub_nonneg.mpr
    ((ringHamiltonian_isHermitian spec n (Nat.lt_of_lt_of_le Nat.zero_lt_one hn) g).eigenvalues₀_antitone hle)

/-! ## Concrete infinite-line local observable algebra, ground states, bulk gap & GNS spectrum -/

/-- Embed an `m`-site observable into a `(leftPad + m + rightPad)`-site interval by
tensoring with the identity on the left and right padding sites. -/
def shiftEmbed {d : ℕ} (leftPad m rightPad : ℕ) (X : LocalObs d m) :
    LocalObs d (leftPad + m + rightPad) :=
  fun σ τ =>
    if ∀ k : Fin (leftPad + m + rightPad), (k.val < leftPad ∨ leftPad + m ≤ k.val) → σ k = τ k then
      X (fun j => σ ⟨leftPad + j.val,
          Nat.lt_of_lt_of_le (Nat.add_lt_add_left j.isLt leftPad) (Nat.le_add_right _ _)⟩)
        (fun j => τ ⟨leftPad + j.val,
          Nat.lt_of_lt_of_le (Nat.add_lt_add_left j.isLt leftPad) (Nat.le_add_right _ _)⟩)
    else 0

/-- Embed an `r`-site operator at offset `offset` inside a `len`-site interval (`offset + r ≤ len`). -/
def embedSubinterval {d len r : ℕ} (offset : ℕ) (hoff : offset + r ≤ len)
    (A : LocalObs d r) : LocalObs d len :=
  fun σ τ =>
    if ∀ k : Fin len, (k.val < offset ∨ offset + r ≤ k.val) → σ k = τ k then
      A (fun j => σ ⟨offset + j.val, Nat.lt_of_lt_of_le (Nat.add_lt_add_left j.isLt offset) hoff⟩)
        (fun j => τ ⟨offset + j.val, Nat.lt_of_lt_of_le (Nat.add_lt_add_left j.isLt offset) hoff⟩)
    else 0

/-- A state on the infinite-line quasi-local spin algebra, specified concretely as a
consistent family of positive unital linear functionals on all finite integer intervals `[a, a+m-1]`. -/
structure InfiniteLineState (d : ℕ) where
  eval : (a : ℤ) → (m : ℕ) → LocalObs d m → ℂ
  map_add : ∀ a m X Y, eval a m (X + Y) = eval a m X + eval a m Y
  map_smul : ∀ a m (c : ℂ) X, eval a m (c • X) = c * eval a m X
  map_one : ∀ a m, eval a m 1 = 1
  map_conjTranspose : ∀ a m (X : LocalObs d m), eval a m Xᴴ = star (eval a m X)
  map_pos : ∀ a m (X : LocalObs d m),
    (eval a m (Xᴴ * X)).im = 0 ∧ 0 ≤ (eval a m (Xᴴ * X)).re
  map_shiftEmbed : ∀ (a : ℤ) (leftPad m rightPad : ℕ) (X : LocalObs d m),
    eval (a - ↑leftPad) (leftPad + m + rightPad) (shiftEmbed leftPad m rightPad X) = eval a m X

/-- The reduced density matrix `ρ_{[a, a+m-1]}` of a state `ω` on an `m`-site interval. -/
def stateDensityMatrix {d : ℕ} (ω : InfiniteLineState d) (a : ℤ) (m : ℕ) : LocalObs d m :=
  fun σ τ => ω.eval a m (Matrix.single τ σ 1)

theorem stateDensityMatrix_isHermitian {d : ℕ} (ω : InfiniteLineState d) (a : ℤ) (m : ℕ) :
    (stateDensityMatrix ω a m).IsHermitian := by
  ext σ τ
  change star (ω.eval a m (Matrix.single σ τ 1)) = ω.eval a m (Matrix.single τ σ 1)
  rw [← ω.map_conjTranspose]
  congr 1
  ext x y
  simp [Matrix.conjTranspose_apply, Matrix.single_apply, and_comm]

/-- The finite-interval splitting overlap `p_N = σ_N(P) = ∑_j λ_j^3` of the reduced density matrix
of `ω` on `[1, N]` (Ukai eq. (13)). -/
noncomputable def intervalOverlap {d : ℕ} (ω : InfiniteLineState d) (N : ℕ) : ℝ :=
  ∑ i : Fin (Fintype.card (Fin N → Fin d)),
    ((stateDensityMatrix_isHermitian ω 1 N).eigenvalues₀ i) ^ 3

/-- The von Neumann entropy `S_j = -∑_k λ_k log λ_k` of the reduced density matrix of `ω`
on `j` consecutive sites `[1, j]`. -/
noncomputable def blockEntropy {d : ℕ} (ω : InfiniteLineState d) (j : ℕ) : ℝ :=
  - ∑ i : Fin (Fintype.card (Fin j → Fin d)),
    let lam := (stateDensityMatrix_isHermitian ω 1 j).eigenvalues₀ i
    if 0 < lam then lam * Real.log lam else 0

theorem meetingHam_bound {r m' : ℕ} (hr : 1 ≤ r) (j : Fin (m' + r)) :
    j.val + r ≤ (r - 1) + (m' + 1) + (r - 1) := by
  have hj : j.val + 1 ≤ m' + r := j.isLt
  omega

/-- Sum of all translates of `spec.p` meeting an `m`-site interval, represented on the
enlarged `((spec.r - 1) + m + (spec.r - 1))`-site interval. -/
def meetingHam (spec : SpinChainSpec) (m : ℕ) :
    LocalObs spec.d ((spec.r - 1) + m + (spec.r - 1)) :=
  match m with
  | 0 => 0
  | m' + 1 =>
    ∑ j : Fin (m' + spec.r),
      embedSubinterval j.val (meetingHam_bound spec.hr j) spec.p

/-- The formal commutator `[H, X]` for a local observable `X` on an `m`-site interval. -/
def localCommutator (spec : SpinChainSpec) (m : ℕ) (X : LocalObs spec.d m) :
    LocalObs spec.d ((spec.r - 1) + m + (spec.r - 1)) :=
  let Xe := shiftEmbed (spec.r - 1) m (spec.r - 1) X
  meetingHam spec m * Xe - Xe * meetingHam spec m

/-- The local excitation energy `ω(X^* [H, X])` for `X` supported on `[a, a + m - 1]`. -/
def localEnergy (spec : SpinChainSpec) (ω : InfiniteLineState spec.d)
    (a : ℤ) (m : ℕ) (X : LocalObs spec.d m) : ℂ :=
  let Xe := shiftEmbed (spec.r - 1) m (spec.r - 1) X
  ω.eval (a - ↑(spec.r - 1)) ((spec.r - 1) + m + (spec.r - 1)) (Xeᴴ * localCommutator spec m X)

/-- The local variance `Var_ω(X) = ω(X^* X) - |ω(X)|^2`. -/
noncomputable def localVariance {d : ℕ} (ω : InfiniteLineState d) (a : ℤ) (m : ℕ) (X : LocalObs d m) : ℝ :=
  (ω.eval a m (Xᴴ * X)).re - ‖ω.eval a m X‖ ^ 2

/-- The squared GNS residual `ω(([H, X] - λ X)^* ([H, X] - λ X))` for local `X`. -/
def localResidualSq (spec : SpinChainSpec) (ω : InfiniteLineState spec.d)
    (a : ℤ) (m : ℕ) (lam : ℝ) (X : LocalObs spec.d m) : ℂ :=
  let Xe := shiftEmbed (spec.r - 1) m (spec.r - 1) X
  let R := localCommutator spec m X - (lam : ℂ) • Xe
  ω.eval (a - ↑(spec.r - 1)) ((spec.r - 1) + m + (spec.r - 1)) (Rᴴ * R)

/-- Ground-state condition on the infinite line: `ω(X^* [H, X]) ∈ [0, ∞)` for every local `X`.
Quantifies over all states on the infinite line with no translation-invariance restriction. -/
def IsGroundState (spec : SpinChainSpec) (ω : InfiniteLineState spec.d) : Prop :=
  ∀ (a : ℤ) (m : ℕ) (X : LocalObs spec.d m),
    (localEnergy spec ω a m X).im = 0 ∧ 0 ≤ (localEnergy spec ω a m X).re

/-- Unrestricted uniqueness of the infinite-line ground state (independent of gap positivity). -/
def HasUniqueGroundState (spec : SpinChainSpec) : Prop :=
  ∃! ω : InfiniteLineState spec.d, IsGroundState spec ω

/-- The bulk spectral gap `γ(ω)` defined by the variational infimum (Eq. (1)). -/
noncomputable def bulkGap (spec : SpinChainSpec) (ω : InfiniteLineState spec.d) : ℝ :=
  sInf { v : ℝ | ∃ (a : ℤ) (m : ℕ) (X : LocalObs spec.d m),
    0 < localVariance ω a m X ∧ v = (localEnergy spec ω a m X).re / localVariance ω a m X }

/-- The Xu et al. supremum-over-ground-states bulk gap. -/
noncomputable def xuSupGap (spec : SpinChainSpec) : ℝ :=
  sSup { v : ℝ | ∃ ω : InfiniteLineState spec.d, IsGroundState spec ω ∧ v = bulkGap spec ω }

/-- The spectrum of the GNS Hamiltonian `K` of a ground state `ω`, characterized directly
via Weyl sequences in the local graph core `{X Ω}`. -/
def gnsSpectrum (spec : SpinChainSpec) (ω : InfiniteLineState spec.d) : Set ℝ :=
  { lam : ℝ | ∀ ε : ℝ, 0 < ε →
      ∃ (a : ℤ) (m : ℕ) (X : LocalObs spec.d m),
        0 < (ω.eval a m (Xᴴ * X)).re ∧
        (localResidualSq spec ω a m lam X).re < ε ^ 2 * (ω.eval a m (Xᴴ * X)).re }

/-- Blocking `b` consecutive spins into one coarse-grained site of dimension `d ^ b`
using Mathlib's explicit base-`d` encoding `finFunctionFinEquiv`, which pins block index `0`
to the all-zero microscopic configuration. -/
def blockedConfigEquiv (d b m : ℕ) : (Fin m → Fin (d ^ b)) ≃ (Fin (m * b) → Fin d) :=
  (Equiv.arrowCongr (Equiv.refl (Fin m)) (finFunctionFinEquiv (m := d) (n := b)).symm).trans
    ((Equiv.curry (Fin m) (Fin b) (Fin d)).symm.trans
      (Equiv.arrowCongr finProdFinEquiv (Equiv.refl (Fin d))))

/-- Explicit base-`d` encoding pins block code `0` to the all-zero microscopic configuration. -/
theorem blockedConfigEquiv_zero {d : ℕ} (hd : 0 < d) (b m : ℕ) :
    blockedConfigEquiv d b m (fun _ => ⟨0, Nat.pow_pos hd⟩) = fun _ => ⟨0, hd⟩ := by
  ext k
  simp [blockedConfigEquiv, finFunctionFinEquiv]

/-! ## Concrete benchmark models: Spin-1 Heisenberg AFM, Ising Ferromagnet, Trivial Gapped Chain -/

/-- Spin-1 generator `S^x` in the standard weight basis `{|1⟩, |0⟩, |-1⟩}`. -/
noncomputable def spinOneSx : Matrix (Fin 3) (Fin 3) ℂ :=
  fun i j =>
    if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then
      ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)
    else 0

/-- Spin-1 generator `S^y` in the standard weight basis `{|1⟩, |0⟩, |-1⟩}`. -/
noncomputable def spinOneSy : Matrix (Fin 3) (Fin 3) ℂ :=
  fun i j =>
    if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) then
      -Complex.I * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)
    else if (i = 1 ∧ j = 0) ∨ (i = 2 ∧ j = 1) then
      Complex.I * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)
    else 0

/-- Spin-1 generator `S^z` in the standard weight basis `{|1⟩, |0⟩, |-1⟩}`. -/
def spinOneSz : Matrix (Fin 3) (Fin 3) ℂ :=
  fun i j =>
    if i = 0 ∧ j = 0 then 1
    else if i = 2 ∧ j = 2 then -1
    else 0

/-- Indexed spin-1 generators `S^0 = S^x`, `S^1 = S^y`, `S^2 = S^z`. -/
noncomputable def spinOneGen : Fin 3 → Matrix (Fin 3) (Fin 3) ℂ
  | ⟨0, _⟩ => spinOneSx
  | ⟨1, _⟩ => spinOneSy
  | ⟨2, _⟩ => spinOneSz

/-- A spin-1 rotation unitary `U` on `ℂ³` acting on `(S^x, S^y, S^z)` by a real orthogonal
matrix `R ∈ O(3)` (`Rᵀ R = 1`). Every `SU(2)` spin-1 rotation satisfies this condition. -/
def IsSpinOneRotation (U : Matrix (Fin 3) (Fin 3) ℂ) : Prop :=
  U * Uᴴ = 1 ∧ Uᴴ * U = 1 ∧
  ∃ R : Matrix (Fin 3) (Fin 3) ℝ,
    Rᵀ * R = 1 ∧
    ∀ a : Fin 3, U * spinOneGen a * Uᴴ = ∑ b : Fin 3, (R a b : ℂ) • spinOneGen b

/-- The two-site spin-1 Heisenberg antiferromagnet interaction `p = ∑_{a=1}^3 S^a ⊗ S^a`. -/
noncomputable def spinOneHeisenbergP : LocalObs 3 2 :=
  fun σ τ =>
    spinOneSx (σ 0) (τ 0) * spinOneSx (σ 1) (τ 1) +
    spinOneSy (σ 0) (τ 0) * spinOneSy (σ 1) (τ 1) +
    spinOneSz (σ 0) (τ 0) * spinOneSz (σ 1) (τ 1)

theorem spinOneSx_isHermitian : spinOneSx.IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [spinOneSx]

theorem spinOneSy_isHermitian : spinOneSy.IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [spinOneSy]

theorem spinOneSz_isHermitian : spinOneSz.IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [spinOneSz]

theorem spinOneHeisenbergP_isHermitian : spinOneHeisenbergP.IsHermitian := by
  ext σ τ
  simp only [Matrix.conjTranspose_apply, spinOneHeisenbergP, star_add, star_mul]
  have hx0 := congrFun (congrFun spinOneSx_isHermitian.eq (σ 0)) (τ 0)
  have hx1 := congrFun (congrFun spinOneSx_isHermitian.eq (σ 1)) (τ 1)
  have hy0 := congrFun (congrFun spinOneSy_isHermitian.eq (σ 0)) (τ 0)
  have hy1 := congrFun (congrFun spinOneSy_isHermitian.eq (σ 1)) (τ 1)
  have hz0 := congrFun (congrFun spinOneSz_isHermitian.eq (σ 0)) (τ 0)
  have hz1 := congrFun (congrFun spinOneSz_isHermitian.eq (σ 1)) (τ 1)
  simp only [Matrix.conjTranspose_apply] at hx0 hx1 hy0 hy1 hz0 hz1
  rw [hx0, hx1, hy0, hy1, hz0, hz1]
  ring

/-- The concrete spin-one Heisenberg antiferromagnet (`d = 3`, `r = 2`, `p = ∑ S^a ⊗ S^a`
in the standard weight basis `{|1⟩, |0⟩, |-1⟩}`). -/
noncomputable def spinOneHeisenberg : SpinChainSpec where
  d := 3
  r := 2
  hd := Nat.le_succ 2
  hr := Nat.le_succ 1
  p := spinOneHeisenbergP
  hp_herm := spinOneHeisenbergP_isHermitian

/-- The classical ferromagnetic Ising interaction `p = 1 - |00⟩⟨00| - |11⟩⟨11|`. -/
def classicalIsingP : LocalObs 2 2 :=
  fun σ τ => if σ = τ ∧ σ 0 ≠ σ 1 then 1 else 0

theorem classicalIsingP_isHermitian : classicalIsingP.IsHermitian := by
  ext σ τ
  by_cases h : σ = τ
  · subst h; simp [classicalIsingP]
  · have h' : τ ≠ σ := Ne.symm h
    simp [classicalIsingP, h, h']

/-- The concrete classical ferromagnetic Ising chain (`d = 2`, `r = 2`), illustrating why
ground-state uniqueness cannot be omitted. -/
def classicalIsingFerromagnet : SpinChainSpec where
  d := 2
  r := 2
  hd := le_rfl
  hr := Nat.le_succ 1
  p := classicalIsingP
  hp_herm := classicalIsingP_isHermitian

/-- The non-interacting single-site gapped interaction `p = 1 - |0⟩⟨0|`. -/
def trivialGappedP : LocalObs 2 1 :=
  fun σ τ => if σ = τ ∧ σ 0 ≠ 0 then 1 else 0

theorem trivialGappedP_isHermitian : trivialGappedP.IsHermitian := by
  ext σ τ
  by_cases h : σ = τ
  · subst h; simp [trivialGappedP]
  · have h' : τ ≠ σ := Ne.symm h
    simp [trivialGappedP, h, h']

/-- The concrete non-interacting gapped chain (`d = 2`, `r = 1`, `γ = 1`). -/
def trivialGappedChain : SpinChainSpec where
  d := 2
  r := 1
  hd := le_rfl
  hr := le_rfl
  p := trivialGappedP
  hp_herm := trivialGappedP_isHermitian

end UniqueGroundState1DSpectralGap
