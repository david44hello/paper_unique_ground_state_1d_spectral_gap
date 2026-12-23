-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import UniqueGroundState1DSpectralGap.Defs.Windows
public import UniqueGroundState1DSpectralGap.Defs.Copies
public import UniqueGroundState1DSpectralGap.Defs.RingGap
public import UniqueGroundState1DSpectralGap.Paper.Definitions
public import Mathlib.LinearAlgebra.Matrix.Kronecker

@[expose] public section

/-! # Joining two rings: definitions

Two rings of `n` and `n'` sites are cut open and joined to one ring of `n + n'` sites. The first ring is cut
between the sites `q - 1` and `q`, the second one between `p - 1` and `p`. The opened second ring is inserted at the cut of the
first one. The symmetry twist of the first ring stays at its place between the last and the first site. -/

namespace UniqueGroundState1DSpectralGap

open scoped BigOperators Matrix ComplexOrder Kronecker

/-- Sum of the absolute values of all entries of a matrix. -/
noncomputable def entrySum {ι κ : Type*} [Fintype ι] [Fintype κ] (A : Matrix ι κ ℂ) : ℝ :=
  ∑ i, ∑ j, ‖A i j‖

/-- The density matrix of `ω ⊗ ω` on two copies of the window `[-K, K]`. -/
noncomputable def prodDensity {d : ℕ} (ω : InfiniteLineState d) (K : ℕ) : TwoCopyObs d (2 * K + 1) :=
  tensorTwoCopy (stateDensityMatrix ω (-(K : ℤ)) (2 * K + 1)) (stateDensityMatrix ω (-(K : ℤ)) (2 * K + 1))

/-- The local operator `X`, seen in the larger window `[-(k + r), k + r]`. -/
def joinX (spec : SpinChainSpec) (k : ℕ) (X : TwoCopyObs spec.d (2 * k + 1)) :
    TwoCopyObs spec.d (2 * (k + spec.r) + 1) :=
  embedTwoCopySub spec.r (by omega : spec.r + (2 * k + 1) ≤ 2 * (k + spec.r) + 1) X

/-- The residual `[H₁ + H₂, X] + D X`, where `D` is the change of the interaction when the two lines are crossed at the
middle of the window. -/
def joinZ (spec : SpinChainSpec) (k : ℕ) (X : TwoCopyObs spec.d (2 * k + 1)) :
    TwoCopyObs spec.d (2 * (k + spec.r) + 1) :=
  (localSumHam spec.d spec.r k spec.p * joinX spec k X - joinX spec k X * localSumHam spec.d spec.r k spec.p) +
    localCrossDiff spec.d spec.r k spec.hr spec.p * joinX spec k X

/-- `X` is a joining operator of accuracy `ε`: applied to the vector of `ω ⊗ ω` it has almost norm one and an almost vanishing
residual. -/
def IsJoinOperator (spec : SpinChainSpec) (ω : InfiniteLineState spec.d) (ε : ℝ) (k : ℕ)
    (X : TwoCopyObs spec.d (2 * k + 1)) : Prop :=
  |(twoCopyEval (prodDensity ω (k + spec.r)) ((joinX spec k X)ᴴ * joinX spec k X)).re - 1| < ε ∧
    (twoCopyEval (prodDensity ω (k + spec.r)) ((joinZ spec k X)ᴴ * joinZ spec k X)).re < ε

/-! ### Two rings side by side -/

/-- Configurations of two separate rings. -/
abbrev PairConfig (d n n' : ℕ) : Type := (Fin n → Fin d) × (Fin n' → Fin d)

/-- An operator on two windows of equal length, one in each ring. -/
def embedPairWindow {d len n n' : ℕ} (o₁ : ℕ) (h₁ : o₁ + len ≤ n) (o₂ : ℕ) (h₂ : o₂ + len ≤ n')
    (Y : TwoCopyObs d len) : Matrix (PairConfig d n n') (PairConfig d n n') ℂ :=
  fun σ τ =>
    if (∀ k : Fin n, (k.val < o₁ ∨ o₁ + len ≤ k.val) → σ.1 k = τ.1 k) ∧
        (∀ k : Fin n', (k.val < o₂ ∨ o₂ + len ≤ k.val) → σ.2 k = τ.2 k) then
      Y (fun j => σ.1 ⟨o₁ + j.val, by omega⟩, fun j => σ.2 ⟨o₂ + j.val, by omega⟩)
        (fun j => τ.1 ⟨o₁ + j.val, by omega⟩, fun j => τ.2 ⟨o₂ + j.val, by omega⟩)
    else 0

/-- An operator on two windows of equal length in one ring. The windows are meant to be disjoint. -/
def embedTwoWindowsRing {d len N : ℕ} (o₁ : ℕ) (h₁ : o₁ + len ≤ N) (o₂ : ℕ) (h₂ : o₂ + len ≤ N)
    (Y : TwoCopyObs d len) : LocalObs d N :=
  fun σ τ =>
    if ∀ k : Fin N, (k.val < o₁ ∨ o₁ + len ≤ k.val) → (k.val < o₂ ∨ o₂ + len ≤ k.val) → σ k = τ k then
      Y (fun j => σ ⟨o₁ + j.val, by omega⟩, fun j => σ ⟨o₂ + j.val, by omega⟩)
        (fun j => τ ⟨o₁ + j.val, by omega⟩, fun j => τ ⟨o₂ + j.val, by omega⟩)
    else 0

/-- The Hamiltonian of two separate rings, the first one twisted by `g`, the second one without twist. -/
def pairHamiltonian (spec : SpinChainSpec) (n : ℕ) (hn : 0 < n) (g : OnSiteSymmetry spec) (n' : ℕ) (hn' : 0 < n') :
    Matrix (PairConfig spec.d n n') (PairConfig spec.d n n') ℂ :=
  ringHamiltonian spec n hn g ⊗ₖ (1 : LocalObs spec.d n') +
    (1 : LocalObs spec.d n) ⊗ₖ ringHamiltonian spec n' hn' (OnSiteSymmetry.one spec)

/-! ### The joined ring -/

/-- The sites of the two rings as sites of the joined ring: first the sites `0, …, q - 1` of the first ring, then
`p, …, n' - 1, 0, …, p - 1` of the second ring, then `q, …, n - 1` of the first ring. -/
def joinSitesFun (n n' q p : ℕ) (hq : q ≤ n) (hp : p ≤ n') : Fin n ⊕ Fin n' → Fin (n + n')
  | Sum.inl i => if i.val < q then ⟨i.val, by omega⟩ else ⟨i.val + n', by omega⟩
  | Sum.inr j =>
    if h : p ≤ j.val then ⟨q + (j.val - p), by have := j.isLt; omega⟩
    else ⟨q + (n' - p) + j.val, by have := j.isLt; omega⟩

/-- The inverse of `joinSitesFun`. -/
def joinSitesInv (n n' q p : ℕ) (hq : q ≤ n) (hp : p ≤ n') (x : Fin (n + n')) : Fin n ⊕ Fin n' :=
  if h₁ : x.val < q then Sum.inl ⟨x.val, by omega⟩
  else if h₂ : x.val < q + (n' - p) then Sum.inr ⟨x.val - q + p, by omega⟩
  else if h₃ : x.val < q + n' then Sum.inr ⟨x.val - q - (n' - p), by omega⟩
  else Sum.inl ⟨x.val - n', by have := x.isLt; omega⟩

theorem joinSitesInv_fun (n n' q p : ℕ) (hq : q ≤ n) (hp : p ≤ n') (s : Fin n ⊕ Fin n') :
    joinSitesInv n n' q p hq hp (joinSitesFun n n' q p hq hp s) = s := by
  rcases s with ⟨i, hi⟩ | ⟨j, hj⟩
  · by_cases h : i < q
    · simp [joinSitesFun, joinSitesInv, h]
    · have h1 : ¬ i + n' < q := by omega
      have h2 : ¬ i + n' < q + (n' - p) := by omega
      simp [joinSitesFun, joinSitesInv, h, h1, h2]
  · by_cases h : p ≤ j
    · have h1 : j - p < n' - p := by omega
      simp [joinSitesFun, joinSitesInv, h, h1]
    · have h1 : ¬ q + (n' - p) + j < q := by omega
      have h3 : q + (n' - p) + j < q + n' := by omega
      have h4 : q + (n' - p) + j - q - (n' - p) = j := by omega
      simp [joinSitesFun, joinSitesInv, h, h1, h3, h4]

theorem joinSitesFun_inv (n n' q p : ℕ) (hq : q ≤ n) (hp : p ≤ n') (x : Fin (n + n')) :
    joinSitesFun n n' q p hq hp (joinSitesInv n n' q p hq hp x) = x := by
  obtain ⟨x, hx⟩ := x
  by_cases h₁ : x < q
  · simp [joinSitesFun, joinSitesInv, h₁]
  · by_cases h₂ : x < q + (n' - p)
    · have h : q + (x - q) = x := by omega
      simp [joinSitesFun, joinSitesInv, h₁, h₂, h]
    · by_cases h₃ : x < q + n'
      · have h : ¬ p ≤ x - q - (n' - p) := by omega
        have h' : q + (n' - p) + (x - q - (n' - p)) = x := by omega
        simp [joinSitesFun, joinSitesInv, h₁, h₂, h₃, h, h']
      · have h : ¬ x - n' < q := by omega
        have h' : x - n' + n' = x := by omega
        simp [joinSitesFun, joinSitesInv, h₁, h₂, h₃, h, h']

/-- `joinSitesFun` as an equivalence. -/
def joinSites (n n' q p : ℕ) (hq : q ≤ n) (hp : p ≤ n') : Fin n ⊕ Fin n' ≃ Fin (n + n') where
  toFun := joinSitesFun n n' q p hq hp
  invFun := joinSitesInv n n' q p hq hp
  left_inv := joinSitesInv_fun n n' q p hq hp
  right_inv := joinSitesFun_inv n n' q p hq hp

/-- Configurations of the joined ring as pairs of configurations of the two rings. -/
def joinConfig (d n n' q p : ℕ) (hq : q ≤ n) (hp : p ≤ n') : (Fin (n + n') → Fin d) ≃ PairConfig d n n' :=
  (Equiv.arrowCongr (joinSites n n' q p hq hp).symm (Equiv.refl (Fin d))).trans
    (Equiv.sumArrowEquivProdArrow (Fin n) (Fin n') (Fin d))

/-- An operator of the joined ring, written on pairs of configurations. -/
def onPairs {d n n' : ℕ} (q p : ℕ) (hq : q ≤ n) (hp : p ≤ n') (A : LocalObs d (n + n')) :
    Matrix (PairConfig d n n') (PairConfig d n n') ℂ :=
  A.submatrix (joinConfig d n n' q p hq hp).symm (joinConfig d n n' q p hq hp).symm

/-!
### Interval entropy bound
`UkaiBoundedEntropyInput` states a uniform interval entropy bound for pure gapped ground states.
-/

/-- `UkaiBoundedEntropyInput` states bounded interval entropies for pure gapped ground states.
It concerns finite-range spin chains with the same finite dimension at each site.
See Ayumi Ukai's preprint arXiv:2407.12324v1, Corollary 3.2 and Proposition 4.3. -/
structure UkaiBoundedEntropyInput (spec : SpinChainSpec) : Prop where
  entropy_bounded : ∀ ω : InfiniteLineState spec.d, IsGroundState spec ω → IsPureLineState ω →
    0 < bulkGap spec ω →
    ∃ C : ℝ, ∀ (a : ℤ) (m : ℕ),
      vnEntropy (stateDensityMatrix ω a m) (stateDensityMatrix_isHermitian ω a m) ≤ C

end UniqueGroundState1DSpectralGap
