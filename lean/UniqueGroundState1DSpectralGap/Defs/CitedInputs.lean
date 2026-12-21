-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import UniqueGroundState1DSpectralGap.Defs.CertificatesAndAlgorithms
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

@[expose] public section

namespace UniqueGroundState1DSpectralGap

open scoped BigOperators Matrix ComplexOrder
open Filter Topology

/-! ## Concrete finite-dimensional local-state, UCP-Choi, and two-window definitions

All definitions below are purely finite-dimensional matrix predicates and operations over `ℂ`,
shared by the paper proofs (`Proofs/`) and the narrowed external-theorem interfaces. -/

/-- A density matrix on `len` sites of dimension `d`: positive semidefinite with trace `1`. -/
def IsDensityMatrix {d len : ℕ} (α : LocalObs d len) : Prop :=
  α.PosSemidef ∧ Matrix.trace α = 1

/-- State expectation `α(A) = Tr(α A)` of an observable `A` in density matrix `α`. -/
def densityEval {d len : ℕ} (α A : LocalObs d len) : ℂ :=
  Matrix.trace (α * A)

theorem commOnI_bound {r m : ℕ} (hr : 1 ≤ r) (hrm : r ≤ m) (j : Fin (2 * m + r)) :
    (m - (r - 1) + j.val) + r ≤ m + (2 * m + 1) + m := by
  have hj := j.isLt
  omega

/-- Sum of all `r`-site translates of `p` meeting `J = [m, 3*m]` inside `I = [0, 4*m]`
(length `m + (2 * m + 1) + m = 4 * m + 1`). -/
def meetingHamOnI (d r m : ℕ) (hr : 1 ≤ r) (hrm : r ≤ m) (p : LocalObs d r) :
    LocalObs d (m + (2 * m + 1) + m) :=
  ∑ j : Fin (2 * m + r), embedSubinterval (m - (r - 1) + j.val) (commOnI_bound hr hrm j) p

/-- Formal commutator `[H_J, X]` on `I = [-2m, 2m]` for `X` supported on `J = [-m, m]`. -/
def commOnI (d r m : ℕ) (hr : 1 ≤ r) (hrm : r ≤ m) (p : LocalObs d r)
    (X : LocalObs d (2 * m + 1)) : LocalObs d (m + (2 * m + 1) + m) :=
  let Xe := shiftEmbed m (2 * m + 1) m X
  let HJ := meetingHamOnI d r m hr hrm p
  HJ * Xe - Xe * HJ

/-- Section 6 Eq. (14) finite variational condition on `I = [-2m, 2m]` at threshold `u`:
for every `X` on `J = [-m, m]`, `α(X^* [H, X])` is real and `≥ u * (α(X^* X) - |α(X)|^2)`. -/
def SatisfiesEq14 (d r m : ℕ) (hr : 1 ≤ r) (hrm : r ≤ m) (p : LocalObs d r)
    (α : LocalObs d (m + (2 * m + 1) + m)) (u : ℝ) : Prop :=
  ∀ X : LocalObs d (2 * m + 1),
    let Xe := shiftEmbed m (2 * m + 1) m X
    let E := densityEval α (Xeᴴ * commOnI d r m hr hrm p X)
    let V := (densityEval α (Xeᴴ * Xe)).re - ‖densityEval α Xe‖ ^ 2
    E.im = 0 ∧ u * V ≤ E.re

/-- A two-copy local observable on `len` sites per copy. -/
abbrev TwoCopyObs (d len : ℕ) : Type :=
  Matrix ((Fin len → Fin d) × (Fin len → Fin d)) ((Fin len → Fin d) × (Fin len → Fin d)) ℂ

/-- A two-copy density matrix: positive semidefinite with trace `1`. -/
def IsTwoCopyDensityMatrix {d len : ℕ} (η : TwoCopyObs d len) : Prop :=
  η.PosSemidef ∧ Matrix.trace η = 1

/-- Two-copy state expectation `η(A) = Tr(η A)`. -/
def twoCopyEval {d len : ℕ} (η A : TwoCopyObs d len) : ℂ :=
  Matrix.trace (η * A)

/-- First-copy reduced density matrix (partial trace over copy 2). -/
def twoCopyLeftMarginal {d len : ℕ} (η : TwoCopyObs d len) : LocalObs d len :=
  fun σ₁ τ₁ => ∑ σ₂ : Fin len → Fin d, η (σ₁, σ₂) (τ₁, σ₂)

/-- Second-copy reduced density matrix (partial trace over copy 1). -/
def twoCopyRightMarginal {d len : ℕ} (η : TwoCopyObs d len) : LocalObs d len :=
  fun σ₂ τ₂ => ∑ σ₁ : Fin len → Fin d, η (σ₁, σ₂) (σ₁, τ₂)

/-- Admissible two-copy trial state `η` for Section 7: density matrix on `I × I` whose two
marginals satisfy the finite line ground-state test (`SatisfiesEq14` at `u = 0`). -/
def AdmissibleEta (d r m : ℕ) (hr : 1 ≤ r) (hrm : r ≤ m) (p : LocalObs d r)
    (η : TwoCopyObs d (m + (2 * m + 1) + m)) : Prop :=
  IsTwoCopyDensityMatrix η ∧
  SatisfiesEq14 d r m hr hrm p (twoCopyLeftMarginal η) 0 ∧
  SatisfiesEq14 d r m hr hrm p (twoCopyRightMarginal η) 0

/-- Choi matrix for a linear map `Matrix ι ι ℂ → Matrix κ κ ℂ`. -/
abbrev ChoiMatrix (ι κ : Type) : Type :=
  Matrix (κ × ι) (κ × ι) ℂ

/-- A Choi matrix represents a unital completely positive (UCP) map iff it is positive
semidefinite and its partial trace over the input space equals the identity on `κ`. -/
def IsUCPChoi {ι κ : Type} [Fintype ι] [DecidableEq κ] (C : ChoiMatrix ι κ) : Prop :=
  C.PosSemidef ∧ ∀ a b : κ, ∑ i : ι, C (a, i) (b, i) = if a = b then 1 else 0

/-- Action of a Choi matrix `C` on an observable `A`: `(Φ_C A)_{ab} = ∑_{ij} C_{(a,i),(b,j)} A_{ij}`. -/
def applyUCPChoi {ι κ : Type} [Fintype ι] (C : ChoiMatrix ι κ) (A : Matrix ι ι ℂ) :
    Matrix κ κ ℂ :=
  fun a b => ∑ i : ι, ∑ j : ι, C (a, i) (b, j) * A i j

/-- Restriction of a configuration on `I = m + (2m + 1) + m` to the inner window `J = [m, 3m]`. -/
def midConfig {d : ℕ} (m : ℕ) (σ : Fin (m + (2 * m + 1) + m) → Fin d) :
    Fin (2 * m + 1) → Fin d :=
  fun j => σ ⟨m + j.val, by omega⟩

/-- Replace the inner window `J` of a configuration on `I` with `μ`. -/
def replaceMid {d : ℕ} (m : ℕ) (σ : Fin (m + (2 * m + 1) + m) → Fin d)
    (μ : Fin (2 * m + 1) → Fin d) : Fin (m + (2 * m + 1) + m) → Fin d :=
  fun k =>
    if hk : m ≤ k.val ∧ k.val < m + (2 * m + 1) then
      μ ⟨k.val - m, by omega⟩
    else σ k

/-- Extend a UCP channel `T` (given by its Choi matrix `C_T` on `J = 2m + 1`) by the identity
outside `J` to an endomorphism of `LocalObs d (m + (2m + 1) + m)`. -/
def extendChannelId {d m : ℕ}
    (C_T : ChoiMatrix (Fin (2 * m + 1) → Fin d) (Fin (2 * m + 1) → Fin d))
    (A : LocalObs d (m + (2 * m + 1) + m)) :
    LocalObs d (m + (2 * m + 1) + m) :=
  fun σ τ =>
    ∑ μ : Fin (2 * m + 1) → Fin d, ∑ ν : Fin (2 * m + 1) → Fin d,
      C_T (midConfig m σ, μ) (midConfig m τ, ν) * A (replaceMid m σ μ) (replaceMid m τ ν)

/-- Admissible UCP map `ν : LocalObs d I → M_2(ℂ)` (given by its Choi matrix `C_ν`) for
Section 7 at parameter `(m, l)`: each diagonal state admits no UCP channel on `J` lowering
the energy `H_J^+` by more than `l / m`. -/
def AdmissibleNu (d r m : ℕ) (hr : 1 ≤ r) (hrm : r ≤ m) (p : LocalObs d r) (l : ℝ)
    (C_ν : ChoiMatrix (Fin (m + (2 * m + 1) + m) → Fin d) (Fin 2)) : Prop :=
  IsUCPChoi C_ν ∧
  ∀ (i : Fin 2) (C_T : ChoiMatrix (Fin (2 * m + 1) → Fin d) (Fin (2 * m + 1) → Fin d)),
    IsUCPChoi C_T →
    -(l / (m : ℝ)) ≤
      (applyUCPChoi C_ν (extendChannelId C_T (meetingHamOnI d r m hr hrm p) -
        meetingHamOnI d r m hr hrm p) i i).re

/-- Product UCP map `(α ⊗ ν) : TwoCopyObs d len → M_2(ℂ)` extended linearly from
`(α ⊗ ν)(P ⊗ Q) = α(P) ν(Q)`. -/
def stateTensorChoi {d len : ℕ} (α : LocalObs d len)
    (C_ν : ChoiMatrix (Fin len → Fin d) (Fin 2))
    (Y : TwoCopyObs d len) : Matrix (Fin 2) (Fin 2) ℂ :=
  fun a b =>
    ∑ σ₁ : Fin len → Fin d, ∑ τ₁ : Fin len → Fin d,
    ∑ σ₂ : Fin len → Fin d, ∑ τ₂ : Fin len → Fin d,
      α τ₁ σ₁ * C_ν (a, σ₂) (b, τ₂) * Y (σ₁, σ₂) (τ₁, τ₂)

/-- Embed a two-copy observable on `2k + 1` sites centered into `I × I` (`k ≤ m`). -/
def embedTwoWindow {d k m : ℕ} (hkm : k ≤ m) (X : TwoCopyObs d (2 * k + 1)) :
    TwoCopyObs d (m + (2 * m + 1) + m) :=
  let pad := 2 * m - k
  fun σ τ =>
    if (∀ s : Fin (m + (2 * m + 1) + m), (s.val < pad ∨ pad + (2 * k + 1) ≤ s.val) →
          σ.1 s = τ.1 s ∧ σ.2 s = τ.2 s) then
      X (fun j => σ.1 ⟨pad + j.val, by omega⟩, fun j => σ.2 ⟨pad + j.val, by omega⟩)
        (fun j => τ.1 ⟨pad + j.val, by omega⟩, fun j => τ.2 ⟨pad + j.val, by omega⟩)
    else 0

/-- Embed a single-copy `r`-site interaction `p` across the midpoint `2m` of `I × I`,
acting on copy `leftCopy` for sites `< 2m` and on copy `rightCopy` for sites `≥ 2m`. -/
def embedCrossTerm {d r m : ℕ} (hr : 1 ≤ r) (hrm : r ≤ m) (j : Fin (r - 1))
    (leftCopy rightCopy : Bool) (p : LocalObs d r) :
    TwoCopyObs d (m + (2 * m + 1) + m) :=
  let start := 2 * m - (r - 1) + j.val
  let copyAt (s : ℕ) : Bool := if s < 2 * m then leftCopy else rightCopy
  fun σ τ =>
    if (∀ s : Fin (m + (2 * m + 1) + m),
          ((s.val < start ∨ start + r ≤ s.val) → σ.1 s = τ.1 s ∧ σ.2 s = τ.2 s) ∧
          ((start ≤ s.val ∧ s.val < start + r) →
            if copyAt s.val then σ.1 s = τ.1 s else σ.2 s = τ.2 s)) then
      p (fun i =>
          let pos : Fin (m + (2 * m + 1) + m) := ⟨start + i.val, by have := j.isLt; have := i.isLt; omega⟩
          if copyAt pos.val then σ.2 pos else σ.1 pos)
        (fun i =>
          let pos : Fin (m + (2 * m + 1) + m) := ⟨start + i.val, by have := j.isLt; have := i.isLt; omega⟩
          if copyAt pos.val then τ.2 pos else τ.1 pos)
    else 0

/-- The finite crossing interaction change `D = H_crossed - (H_1 + H_2)` supported across
the midpoint `2m` of the two windows `I × I`. -/
def twoWindowCrossDiff (d r m : ℕ) (hr : 1 ≤ r) (hrm : r ≤ m) (p : LocalObs d r) :
    TwoCopyObs d (m + (2 * m + 1) + m) :=
  ∑ j : Fin (r - 1),
    (embedCrossTerm hr hrm j false true p + embedCrossTerm hr hrm j true false p -
     embedCrossTerm hr hrm j false false p - embedCrossTerm hr hrm j true true p)

/-- Sum of `H_1 + H_2` on `I × I` where `H_1, H_2` are `meetingHamOnI`. -/
def twoWindowSumHam (d r m : ℕ) (hr : 1 ≤ r) (hrm : r ≤ m) (p : LocalObs d r) :
    TwoCopyObs d (m + (2 * m + 1) + m) :=
  let H := meetingHamOnI d r m hr hrm p
  fun σ τ =>
    (if σ.2 = τ.2 then H σ.1 τ.1 else 0) +
    (if σ.1 = τ.1 then H σ.2 τ.2 else 0)

/-- The concrete Section 7 two-window residual operator `Z = [H_1 + H_2, X] + D X` on `I × I`
for a two-window local observable `X` supported on `[-k, k]` (`k ≤ m`). -/
def twoWindowZ (d r k m : ℕ) (hr : 1 ≤ r) (hrm : r ≤ m) (hkm : k ≤ m)
    (p : LocalObs d r) (X : TwoCopyObs d (2 * k + 1)) :
    TwoCopyObs d (m + (2 * m + 1) + m) :=
  let Xe := embedTwoWindow hkm X
  let H12 := twoWindowSumHam d r m hr hrm p
  let D := twoWindowCrossDiff d r m hr hrm p
  (H12 * Xe - Xe * H12) + D * Xe

/-- Standard C*-algebra characterization of purity of an infinite-line state `ω`
(Bratteli–Robinson Vol. 1, Prop. 2.3.11 / Thm. 2.3.19): every state dominated by a positive
multiple of `ω` equals `ω`. -/
def IsPureLineState {d : ℕ} (ω : InfiniteLineState d) : Prop :=
  ∀ (μ : InfiniteLineState d) (c : ℝ), 0 < c →
    (∀ (a : ℤ) (m : ℕ) (A : LocalObs d m), A.PosSemidef →
      (μ.eval a m A).re ≤ c * (ω.eval a m A).re) →
    μ = ω

/-- An unrounded complex unitary gate (same as `AlgebraicPeriodicGate` without algebraicity). -/
structure UnroundedPeriodicGate (dDbl period : ℕ) where
  start : ℕ
  len : ℕ
  hLen : 1 ≤ len
  hStart : start < period
  hLenLe : len ≤ period
  U : LocalObs dDbl len
  hU_mul_conj : U * Uᴴ = 1
  hU_conj_mul : Uᴴ * U = 1

/-- One periodic layer of pairwise-disjoint unrounded complex unitary gates. -/
structure UnroundedPeriodicGateLayer (dDbl period : ℕ) where
  gates : List (UnroundedPeriodicGate dDbl period)
  hDisjoint :
    gates.Pairwise (fun g₁ g₂ =>
      ∀ (i : Fin g₁.len) (j : Fin g₂.len),
        (g₁.start + i.val) % period ≠ (g₂.start + j.val) % period)

def UnroundedPeriodicGateLayer.maxGateLen {dDbl period : ℕ}
    (L : UnroundedPeriodicGateLayer dDbl period) : ℕ :=
  (L.gates.map (·.len)).foldl max 0

/-- An unrounded finite periodic circuit on the doubled chain (before algebraic rounding). -/
structure UnroundedPeriodicCircuit (spec : SpinChainSpec) where
  period : ℕ
  hPeriod : 1 ≤ period
  layers : List (UnroundedPeriodicGateLayer (spec.d * spec.d) period)
  b : ℕ
  hb_pos : 1 ≤ b
  hb_dvd : period ∣ b
  hb_support : spec.r + 2 * (layers.map (·.maxGateLen)).sum < b

def unroundedLayerUnitaryOnRing {dDbl period n : ℕ} (hn : 0 < n) (_hP : 1 ≤ period)
    (layer : UnroundedPeriodicGateLayer dDbl period) : LocalObs dDbl n :=
  layer.gates.foldl (fun acc g =>
    (List.range (n / period)).foldl (fun acc' q =>
      acc' * embedOnRing hn ⟨(q * period + g.start) % n, Nat.mod_lt _ hn⟩ g.U) acc) 1

def unroundedCircuitUnitaryOnRing {spec : SpinChainSpec} (circ : UnroundedPeriodicCircuit spec)
    (n : ℕ) (hn : 0 < n) : LocalObs (spec.d * spec.d) n :=
  circ.layers.foldl (fun acc layer =>
    unroundedLayerUnitaryOnRing hn circ.hPeriod layer * acc) 1

theorem three_mul_b_pos_unrounded {spec : SpinChainSpec} (circ : UnroundedPeriodicCircuit spec) :
    0 < 3 * circ.b :=
  Nat.mul_pos (Nat.succ_pos 2) (Nat.lt_of_lt_of_le Nat.zero_lt_one circ.hb_pos)

/-- Deterministic centered two-block edge matrix `a₀` of an unrounded periodic circuit. -/
noncomputable def computedUnroundedEdgeMatrix (spec : SpinChainSpec)
    (circ : UnroundedPeriodicCircuit spec) :
    LocalObs ((spec.d * spec.d) ^ circ.b) 2 :=
  let dDbl := spec.d * spec.d
  let D := dDbl ^ circ.b
  let hD : 0 < D := block_dim_pos spec.hd
  let h3b : 0 < 3 * circ.b := three_mul_b_pos_unrounded circ
  let S := (circ.layers.map (·.maxGateLen)).sum
  let U := unroundedCircuitUnitaryOnRing circ (3 * circ.b) h3b
  let raw3b : LocalObs dDbl (3 * circ.b) :=
    ∑ x : Fin circ.b,
      let term := embedOnRing h3b ⟨(S + x.val) % (3 * circ.b), Nat.mod_lt _ h3b⟩
        (doubledInteraction spec)
      U * term * Uᴴ
  let equiv2b : (Fin 2 → Fin D) ≃ (Fin (2 * circ.b) → Fin dDbl) :=
    blockedConfigEquiv dDbl circ.b 2
  let padTo3b (σ : Fin 2 → Fin D) : Fin (3 * circ.b) → Fin dDbl :=
    fun k =>
      if hk : k.val < 2 * circ.b then equiv2b σ ⟨k.val, hk⟩
      else ⟨0, Nat.mul_pos (Nat.lt_of_lt_of_le (Nat.succ_pos 1) spec.hd)
        (Nat.lt_of_lt_of_le (Nat.succ_pos 1) spec.hd)⟩
  let rawEdge : LocalObs D 2 := fun σ τ => raw3b (padTo3b σ) (padTo3b τ)
  let e00 : ℂ := rawEdge (fun _ => ⟨0, hD⟩) (fun _ => ⟨0, hD⟩)
  rawEdge - e00 • (1 : LocalObs D 2)

/-! ## Cited external results and textbook analytic interfaces -/

/-- Cited input from Li and Zou, *Stability of energy gap of macroscopic quantum matter*,
arXiv:2611.06528v1 (2026), Supplement eq. (28), Prop. IV.1, Lemma IV.2, Thms. V.1 & VI.1,
eqs. (88)–(90), (156) (with explicit `Summable ηQ` and dyadic scales `s_j = 2^j * max 2 r₀`). -/
structure LiZouDisentanglingInput (spec : SpinChainSpec) where
  defect_disentangling :
    ∀ (b : ℕ) (_hb : 1 ≤ b) (δ : ℝ) (_hδ : 0 < δ),
      (∃ N₀ : ℕ, ∀ (n : ℕ) (hn : 1 ≤ b * n), N₀ ≤ n → δ ≤ ringUntwistedGap spec (b * n) hn) →
      ∃ (ω : InfiniteLineState spec.d),
        IsGroundState spec ω ∧
        δ ≤ bulkGap spec ω ∧
        ∀ (σ : InfiniteLineState spec.d), IsGroundState spec σ →
          ∃ (κ C₀ : ℝ) (ηQ : ℤ → ℝ),
            0 < κ ∧ 0 ≤ C₀ ∧
            (∀ x, 0 ≤ ηQ x) ∧
            (∀ F : Finset ℤ, κ * ∑ x ∈ F, ηQ x ≤ C₀) ∧
            (Summable ηQ →
             Tendsto (fun r : ℕ =>
               4 * Real.sqrt (∑' x : ℤ, if (r : ℤ) < |x| then ηQ x else 0)) atTop (nhds 0) →
              σ = ω)
  /-- Dyadic-scale algebraic `PeriodicCircuit` bounds derived from unrounded Li–Zou (90) + VI.1 (156)
  via window telescoping, mutual orthogonality, Eq. (13) compression, and Gram–Schmidt rounding. -/
  truncated_periodic_circuits :
    ∀ (ω : InfiniteLineState spec.d),
      IsGroundState spec ω →
      HasUniqueGroundState spec →
      ∀ (g₁ : ℝ), 0 < g₁ → g₁ < bulkGap spec ω →
        (∃ N₀ : ℕ, ∀ (n : ℕ) (hn : 1 ≤ n), N₀ ≤ n → g₁ ≤ ringUntwistedGap spec n hn) →
        ∃ (κ C₁ c₁ C_b C_M : ℝ) (r₀ : ℕ),
          0 < κ ∧ 0 < C₁ ∧ 0 < c₁ ∧ 1 ≤ C_b ∧ 1 ≤ C_M ∧ 2 ≤ r₀ ∧
          ∀ (j : ℕ) (t : ℝ), 0 < t →
            let s := 2 ^ j * max 2 r₀
            let m := s ^ 2
            let L_est := (C_b * (s : ℝ)) * (4 * (m : ℝ) + 10)
            let δ_s := 2 * C₁ * L_est * Real.exp (-c₁ * (s : ℝ))
            ∃ (circ : PeriodicCircuit spec),
              let hD := block_dim_pos (b := circ.b) spec.hd
              let a := computedEdgeMatrix spec circ
              let j_op := vacuumFreeEdge hD a
              let z := residualVacVec hD a
              ((((C_M * (s : ℝ) + t) : ℝ) : ℂ) • (1 : LocalObs ((spec.d * spec.d) ^ circ.b) 2) - j_op).PosSemidef ∧
              ((((C_M * (s : ℝ) + t) : ℝ) : ℂ) • (1 : LocalObs ((spec.d * spec.d) ^ circ.b) 2) + j_op).PosSemidef ∧
              (∑ σ : Fin 2 → Fin ((spec.d * spec.d) ^ circ.b), ‖z σ‖ ^ 2 ≤ (δ_s + t) ^ 2) ∧
              (∀ (θ : ℝ), 0 < θ → θ < 1 →
                ∀ (ψ : (Fin m → Fin ((spec.d * spec.d) ^ circ.b)) → ℂ),
                  ψ (fun _ => ⟨0, hD⟩) = 0 →
                  (((1 - θ) * g₁ - ((m : ℝ) + 2) * δ_s - t) *
                      (star ψ ⬝ᵥ (windowNonVacProj hD m *ᵥ ψ)).re +
                    (θ * κ - t) *
                      (star ψ ⬝ᵥ (windowDefectOp hD m *ᵥ ψ)).re) ≤
                    (star ψ ⬝ᵥ (windowOp hD m
                      (le_trans (le_trans (le_max_left 2 r₀)
                        (Nat.le_mul_of_pos_left (max 2 r₀) (Nat.pow_pos (by norm_num))))
                        (Nat.le_self_pow (Nat.succ_ne_zero 1) s)) j_op *ᵥ ψ)).re)

/-- Section 3 Ukai factorization interface (allowing endpoint probabilities `0, 1` cleanly). -/
structure UkaiFactorizationInput (spec : SpinChainSpec) where
  factorization :
    ∀ (ω : InfiniteLineState spec.d),
      IsGroundState spec ω →
      HasUniqueGroundState spec →
      0 < bulkGap spec ω →
      ∃ (C c : ℝ),
        0 < C ∧ 0 < c ∧
        (∀ N, 0 ≤ intervalOverlap ω N ∧ intervalOverlap ω N ≤ 1) ∧
        (∀ j, 0 ≤ blockEntropy ω j) ∧
        blockEntropy ω 0 = 0 ∧
        (∀ a b, blockEntropy ω (a + b) ≤ blockEntropy ω a + blockEntropy ω b) ∧
        (∀ (ℓ : ℕ),
          let ε := C * Real.exp (-c * (ℓ : ℝ))
          let w := 3 * ℓ + spec.r
          ε < 1 / 64 →
          (∀ N₀ : ℕ, ∃ N ≥ N₀, intervalOverlap ω N < ε) →
          ∃ (ωE σE : ℝ),
            0 ≤ ωE ∧ ωE ≤ 1 ∧ 0 ≤ σE ∧ σE ≤ 1 ∧
            1 - ε - Real.sqrt (2 * ε) ≤ Real.sqrt ωE ∧
            Real.sqrt σE ≤ Real.sqrt ε + ε + 2 * Real.sqrt ε ∧
            (0 < ωE → σE = 0 → False) ∧
            (ωE < 1 → σE = 1 → False) ∧
            (0 < σE → σE < 1 →
              (if ωE = 0 then 0 else ωE * Real.log (ωE / σE)) +
              (if ωE = 1 then 0 else (1 - ωE) * Real.log ((1 - ωE) / (1 - σE))) ≤
                4 * blockEntropy ω w - 2 * blockEntropy ω (2 * w)))

/-- Operator-algebraic / GNS reconnection bridge for Section 3 (positive-gap case only;
the zero-gap case `thm_3_1_twisted_ring_convergence_zero` and the upper ring bound are proved
100% unconditionally in `Proofs/Eq14_Compactness.lean`!). -/
structure ReconnectionBridgeInput (spec : SpinChainSpec) where
  reconnection_estimates :
    ∀ (ω : InfiniteLineState spec.d),
      IsGroundState spec ω →
      HasUniqueGroundState spec →
      0 < bulkGap spec ω →
      (∃ c₀ : ℝ, 0 < c₀ ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
        c₀ ≤ intervalOverlap ω N ∧ 2 * Real.sqrt (1 - intervalOverlap ω N) < 2) →
      ∃ (c_shift : ℝ) (b_shift : (n : ℕ) → (hn : 1 ≤ n) → OnSiteSymmetry spec → ℝ),
        c_shift = -c_shift ∧
        (∀ ε > 0, ∃ N₀, ∀ n (hn : 1 ≤ n), N₀ ≤ n → ∀ g : OnSiteSymmetry spec,
          c_shift - ε ≤ b_shift n hn g) ∧
        (∀ ε > 0, ∃ N₀, ∀ n (hn : 1 ≤ n), N₀ ≤ n → ∀ g : OnSiteSymmetry spec,
          b_shift n hn g ≤ c_shift + ε) ∧
        (∀ ε > 0, ∃ N₀, ∀ n (hn : 1 ≤ n), N₀ ≤ n → ∀ g : OnSiteSymmetry spec,
          b_shift n hn g + bulkGap spec ω ≤ ringGap spec n hn g + ε) ∧
        (∀ ε > 0, ∃ N₀, ∀ n (hn : 1 ≤ n), N₀ ≤ n → ∀ g : OnSiteSymmetry spec,
          ringGap spec n hn g ≤ bulkGap spec ω + ε) ∧
        (∀ R > 0, ∀ ε > 0, ∃ N₀, ∀ n (hn : 1 ≤ n), N₀ ≤ n → ∀ g : OnSiteSymmetry spec,
          ∀ lam ∈ ringShiftedSpectrum spec n hn g, lam ≤ R →
            Metric.infDist lam (gnsSpectrum spec ω) < ε) ∧
        (∀ lam ∈ gnsSpectrum spec ω, ∀ ε > 0, ∃ N₀, ∀ n (hn : 1 ≤ n), N₀ ≤ n →
          ∀ g : OnSiteSymmetry spec,
            Metric.infDist lam (ringShiftedSpectrum spec n hn g) < ε) ∧
        (0 ∈ gnsSpectrum spec ω ∧ IsClosed (gnsSpectrum spec ω) ∧
          ∀ lam ∈ gnsSpectrum spec ω, 0 ≤ lam)

/-- Soundness and completeness specification connecting the SINGLE computable uniform suite
`buildUniformAlgorithms enc rcf` to every spin chain `spec` and every valid entry name `name`. -/
structure UniformRCFRealization (enc : RCFEncoders) (rcf : RCFDecider) where
  lower_iff : ∀ (spec : SpinChainSpec) (name : EntryName spec.d spec.r),
    NamesInteraction spec name →
    ∀ h : ℚ, 0 < h →
      ((∃ t : ℕ, (buildUniformAlgorithms enc rcf).lowerTest spec.d spec.r (name.box t) h t = true) ↔
        HasFiniteCertificate spec h)
  upper_sound : ∀ (spec : SpinChainSpec) (name : EntryName spec.d spec.r),
    NamesInteraction spec name →
    ∀ (ω : InfiniteLineState spec.d), IsGroundState spec ω →
    ∀ u : ℚ, 0 < u → ∀ m : ℕ,
      (buildUniformAlgorithms enc rcf).upperTest spec.d spec.r (name.box m) u m = true →
        bulkGap spec ω < (u : ℝ)
  upper_complete : ∀ (spec : SpinChainSpec) (name : EntryName spec.d spec.r),
    NamesInteraction spec name →
    ∀ (ω : InfiniteLineState spec.d), IsGroundState spec ω → HasUniqueGroundState spec →
    ∀ u : ℚ, bulkGap spec ω < (u : ℝ) →
      ∃ m : ℕ, (buildUniformAlgorithms enc rcf).upperTest spec.d spec.r (name.box m) u m = true
  threshold_upper_sound : ∀ (spec : SpinChainSpec) (name : EntryName spec.d spec.r),
    NamesInteraction spec name →
    ∀ u : ℚ, ∀ s m₁ : ℕ,
      (buildUniformAlgorithms enc rcf).thresholdUpperTest spec.d spec.r (name.box s) u s = some m₁ →
      ∀ (n : ℕ) (hn : 1 ≤ n), 16 * (m₁ + 1) ^ 2 ≤ n → ∀ g : OnSiteSymmetry spec,
        ringGap spec n hn g < (u : ℝ)
  threshold_upper_complete : ∀ (spec : SpinChainSpec) (name : EntryName spec.d spec.r),
    NamesInteraction spec name →
    ∀ (ω : InfiniteLineState spec.d), IsGroundState spec ω → HasUniqueGroundState spec →
    ∀ u : ℚ, bulkGap spec ω < (u : ℝ) →
      ∃ s m₁ : ℕ, (buildUniformAlgorithms enc rcf).thresholdUpperTest spec.d spec.r (name.box s) u s = some m₁
  threshold_lower_witness : ∀ (spec : SpinChainSpec) (name : EntryName spec.d spec.r),
    NamesInteraction spec name →
    ∀ (ω : InfiniteLineState spec.d), IsGroundState spec ω → HasUniqueGroundState spec →
    ∀ l q : ℚ, 0 < l → l < q → (q : ℝ) < bulkGap spec ω →
    ∀ s m₂ : ℕ,
      (buildUniformAlgorithms enc rcf).thresholdLowerTest spec.d spec.r (name.box s) l q s = some m₂ →
      ∃ (a c e : ℝ), 0 < a ∧ a < 1 ∧ 1 < c ∧ 0 < e ∧
        c * (l : ℝ) + 2 * e < a * (q : ℝ) ∧
        ∀ (n : ℕ) (hn : 1 ≤ n), 16 * (m₂ + 1) ^ 2 ≤ n → ∀ g : OnSiteSymmetry spec,
          ringGap spec n hn g ≤ (l : ℝ) →
            ∃ (b normBWv : ℝ),
              -e / a ≤ b ∧
              (b + bulkGap spec ω) * a ≤ normBWv ∧
              normBWv < c * ringGap spec n hn g + e
  threshold_lower_complete : ∀ (spec : SpinChainSpec) (name : EntryName spec.d spec.r),
    NamesInteraction spec name →
    ∀ (ω : InfiniteLineState spec.d), IsGroundState spec ω → HasUniqueGroundState spec →
    ∀ l q : ℚ, 0 < l → l < q → (q : ℝ) < bulkGap spec ω →
      ∃ s m₂ : ℕ,
        (buildUniformAlgorithms enc rcf).thresholdLowerTest spec.d spec.r (name.box s) l q s = some m₂

/-- Cited input from OpenAI, *The periodic spin-one Haldane gap*, preprint (24 September 2026),
Theorem 1.1: on every even ring of length `2L ≥ 2304`, the spin-one Heisenberg antiferromagnet
has a simple ground level and first spacing strictly exceeding `(log 20) / 784`. -/
structure OpenAISpinOneEvenRingInput where
  even_ring_gap :
    ∀ (L : ℕ) (h2L : 1 ≤ 2 * L), 2304 ≤ 2 * L →
      Real.log 20 / 784 < ringUntwistedGap spinOneHeisenberg (2 * L) h2L

/-- Explicit `ProductFrameRing` constructed directly from a finite Section 5 certificate `cert`
on a ring of `L > cert.m + 1` blocks. -/
noncomputable def WindowCertificate.toProductFrameRing {spec : SpinChainSpec} {h : ℚ}
    (cert : WindowCertificate spec h) (L : ℕ) (hL : cert.m + 1 < L)
    (hj_herm : (vacuumFreeEdge (block_dim_pos (b := cert.circ.b) spec.hd)
      (computedEdgeMatrix spec cert.circ)).IsHermitian)
    (hV_herm : (vacPerturb (block_dim_pos (b := cert.circ.b) spec.hd)
      (computedEdgeMatrix spec cert.circ)).IsHermitian)
    (hV_bound :
      let Vstar := vacPerturb (block_dim_pos (b := cert.circ.b) spec.hd)
        (computedEdgeMatrix spec cert.circ)
      (((cert.ε : ℝ) : ℂ) • (1 : LocalObs ((spec.d * spec.d) ^ cert.circ.b) 2) - Vstar).PosSemidef ∧
      (((cert.ε : ℝ) : ℂ) • (1 : LocalObs ((spec.d * spec.d) ^ cert.circ.b) 2) + Vstar).PosSemidef) :
    ProductFrameRing :=
  let D₀ := (spec.d * spec.d) ^ cert.circ.b
  let hD₀ : 0 < D₀ := block_dim_pos (b := cert.circ.b) spec.hd
  let hD2 : 2 ≤ D₀ := block_dim_ge_two spec.hd cert.circ.hb_pos
  let hL3 : 3 ≤ L := three_le_of_window_ring cert.hm hL
  let pairEquiv := pairEdgeEquiv D₀
  let j := vacuumFreeEdge hD₀ (computedEdgeMatrix spec cert.circ)
  let Vstar := vacPerturb hD₀ (computedEdgeMatrix spec cert.circ)
  { L := L
    hL := hL3
    D := fun _ => D₀
    hD_pos := fun _ => Nat.le_trans (Nat.succ_le_succ (Nat.zero_le 1)) hD2
    hCard := card_block_ring_ge_two hD2 hL3
    M := (cert.M : ℝ)
    ε := (cert.ε : ℝ)
    k := (cert.k : ℝ)
    g := (cert.g : ℝ)
    cG := 0
    cV := 0
    hM := le_of_lt (Rat.cast_pos.mpr cert.hM)
    hε := le_of_lt (Rat.cast_pos.mpr cert.hε)
    hk := Rat.cast_pos.mpr cert.hk
    hg := Rat.cast_pos.mpr (lt_trans cert.hh cert.hg)
    omegaSite := fun _ α => if α = ⟨0, hD₀⟩ then 1 else 0
    hOmegaUnit := by
      intro _
      rw [Finset.sum_eq_single ⟨0, hD₀⟩]
      · simp
      · intro b _ hb; simp [hb]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    Gterm := fun _ => Matrix.reindex pairEquiv pairEquiv j
    Vterm := fun _ => Matrix.reindex pairEquiv pairEquiv Vstar
    hG_herm := fun _ => Matrix.IsHermitian.submatrix hj_herm pairEquiv.symm
    hV_herm := fun _ => Matrix.IsHermitian.submatrix hV_herm pairEquiv.symm
    hG_bound := fun _ => by
      constructor
      · have h1 := cert.hj_norm.1.posSemidef.submatrix pairEquiv.symm
        simpa [Matrix.reindex_apply, Matrix.submatrix_sub, Matrix.submatrix_smul,
          Matrix.submatrix_one_equiv] using h1
      · have h2 := cert.hj_norm.2.posSemidef.submatrix pairEquiv.symm
        simpa [Matrix.reindex_apply, Matrix.submatrix_add, Matrix.submatrix_smul,
          Matrix.submatrix_one_equiv] using h2
    hV_bound := fun _ => by
      constructor
      · have h1 := hV_bound.1.submatrix pairEquiv.symm
        simpa [Matrix.reindex_apply, Matrix.submatrix_sub, Matrix.submatrix_smul,
          Matrix.submatrix_one_equiv] using h1
      · have h2 := hV_bound.2.submatrix pairEquiv.symm
        simpa [Matrix.reindex_apply, Matrix.submatrix_add, Matrix.submatrix_smul,
          Matrix.submatrix_one_equiv] using h2 }

/-- Combined background bundle for a spin chain `spec` (discharged in `Proofs/App1_Background.lean`
from `ExternalPhysicsAndOperatorInputs spec`). -/
structure ChainBackgroundInputs (spec : SpinChainSpec) where
  liZou : LiZouDisentanglingInput spec
  ukai : UkaiFactorizationInput spec
  reconnection : ReconnectionBridgeInput spec

end UniqueGroundState1DSpectralGap
