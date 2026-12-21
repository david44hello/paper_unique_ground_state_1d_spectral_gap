-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import UniqueGroundState1DSpectralGap.Defs.SpinChain
public import Mathlib.Computability.Partrec
public import Mathlib.Data.Rat.Cast.Defs
public import Mathlib.Data.Nat.Pairing
public import Mathlib.RingTheory.Algebraic.Basic

@[expose] public section

namespace UniqueGroundState1DSpectralGap

open scoped BigOperators Matrix ComplexOrder

/-! ## Pure arithmetic helper lemmas (keeping signatures tactic-free) -/

theorem window_edge_bound {m : ℕ} (i : Fin (m - 1)) : i.val + 2 ≤ m := by
  have hi := i.isLt
  omega

theorem window_right_bound {m : ℕ} (hm : 2 ≤ m) : (m - 1) + 1 ≤ m := by
  omega

theorem block_dim_pos {d b : ℕ} (hd : 2 ≤ d) : 0 < (d * d) ^ b :=
  Nat.pow_pos (Nat.mul_pos (Nat.lt_of_lt_of_le (Nat.succ_pos 1) hd)
    (Nat.lt_of_lt_of_le (Nat.succ_pos 1) hd))

theorem block_dim_ge_two {d b : ℕ} (hd : 2 ≤ d) (hb : 1 ≤ b) : 2 ≤ (d * d) ^ b := by
  have h2 : 2 ≤ d * d := by nlinarith
  exact le_trans h2 (Nat.le_self_pow (Nat.ne_of_gt (Nat.lt_of_lt_of_le Nat.zero_lt_one hb)) _)

theorem card_sites_sub_two_lt {L : ℕ} {D : Fin L → ℕ}
    (hcard : 2 ≤ Fintype.card ((x : Fin L) → Fin (D x))) :
    Fintype.card ((x : Fin L) → Fin (D x)) - 2 < Fintype.card ((x : Fin L) → Fin (D x)) := by
  omega

theorem card_sites_sub_one_lt {L : ℕ} {D : Fin L → ℕ}
    (hcard : 2 ≤ Fintype.card ((x : Fin L) → Fin (D x))) :
    Fintype.card ((x : Fin L) → Fin (D x)) - 1 < Fintype.card ((x : Fin L) → Fin (D x)) := by
  omega

theorem card_block_ring_ge_two {D L : ℕ} (hD : 2 ≤ D) (hL : 3 ≤ L) :
    2 ≤ Fintype.card (Fin L → Fin D) := by
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  exact le_trans hD (Nat.le_self_pow (Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.succ_pos 2) hL)) _)

theorem card_block_ring_sub_two_lt {D L : ℕ} (hD : 2 ≤ D) (hL : 3 ≤ L) :
    Fintype.card (Fin L → Fin D) - 2 < Fintype.card (Fin L → Fin D) := by
  have h := card_block_ring_ge_two hD hL
  omega

theorem card_block_ring_sub_one_lt {D L : ℕ} (hD : 2 ≤ D) (hL : 3 ≤ L) :
    Fintype.card (Fin L → Fin D) - 1 < Fintype.card (Fin L → Fin D) := by
  have h := card_block_ring_ge_two hD hL
  omega

theorem three_le_of_window_ring {m L : ℕ} (hm : 2 ≤ m) (hL : m + 1 < L) : 3 ≤ L := by
  omega

/-! ## Section 4: Explicit spectral-flow constants and arbitrary-site ring stability setup -/

/-- The auxiliary constant `B(M, h) = 10^12 (1 + 24/h) (1 + 1152(M+1)/h)^8` from Section 4. -/
noncomputable def flowConstB (M h : ℝ) : ℝ :=
  (10 : ℝ) ^ 12 * (1 + 24 / h) * (1 + 1152 * (M + 1) / h) ^ 8

/-- The explicit stability constant `C(M, h) = 10^19 (1 + 24/h) (1 + 1152(M+1)/h)^8`
from Theorem 4.1 (Eq. (5)). -/
noncomputable def flowConstC (M h : ℝ) : ℝ :=
  (10 : ℝ) ^ 19 * (1 + 24 / h) * (1 + 1152 * (M + 1) / h) ^ 8

/-- Embed an edge operator supported on `{x, x + 1 mod L}` on a ring with arbitrary
finite-dimensional site spaces `D : Fin L → ℕ`. -/
def embedEdgeGeneral {L : ℕ} (hL : 0 < L) (D : Fin L → ℕ) (x : Fin L)
    (A : Matrix (Fin (D x) × Fin (D (ringSite L hL x 1)))
                (Fin (D x) × Fin (D (ringSite L hL x 1))) ℂ) :
    Matrix ((y : Fin L) → Fin (D y)) ((y : Fin L) → Fin (D y)) ℂ :=
  fun σ τ =>
    if ∀ y : Fin L, y ≠ x → y ≠ ringSite L hL x 1 → σ y = τ y then
      A (σ x, σ (ringSite L hL x 1)) (τ x, τ (ringSite L hL x 1))
    else 0

theorem embedEdgeGeneral_isHermitian {L : ℕ} (hL : 0 < L) (D : Fin L → ℕ) (x : Fin L)
    {A : Matrix (Fin (D x) × Fin (D (ringSite L hL x 1)))
                (Fin (D x) × Fin (D (ringSite L hL x 1))) ℂ}
    (hA : A.IsHermitian) : (embedEdgeGeneral hL D x A).IsHermitian := by
  ext σ τ
  change star (embedEdgeGeneral hL D x A τ σ) = embedEdgeGeneral hL D x A σ τ
  unfold embedEdgeGeneral
  split_ifs with h1 h2 h2
  · have hEntry := congrFun (congrFun hA.eq (σ x, σ (ringSite L hL x 1)))
      (τ x, τ (ringSite L hL x 1))
    simpa [Matrix.conjTranspose_apply] using hEntry
  · exact absurd (fun y hy1 hy2 => (h1 y hy1 hy2).symm) h2
  · exact absurd (fun y hy1 hy2 => (h2 y hy1 hy2).symm) h1
  · exact star_zero ℂ

/-- A nearest-neighbor perturbation problem on an `L`-site ring (`L ≥ 3`) with arbitrary
finite site dimensions `D : Fin L → ℕ` (`2 ≤ ∏ D x`), additive scalar shifts `cG, cV`,
product reference vector `Ω = ⨂_x Ω_x`, and Hermitian nearest-neighbor terms `G_x`
(`‖G_x‖ ≤ M`) and `V_x` (`‖V_x‖ ≤ ε`). -/
structure ProductFrameRing where
  L : ℕ
  hL : 3 ≤ L
  D : Fin L → ℕ
  hD_pos : ∀ x, 1 ≤ D x
  hCard : 2 ≤ Fintype.card ((x : Fin L) → Fin (D x))
  M : ℝ
  ε : ℝ
  k : ℝ
  g : ℝ
  cG : ℝ
  cV : ℝ
  hM : 0 ≤ M
  hε : 0 ≤ ε
  hk : 0 < k
  hg : 0 < g
  omegaSite : (x : Fin L) → (Fin (D x) → ℂ)
  hOmegaUnit : ∀ x, ∑ a : Fin (D x), ‖omegaSite x a‖ ^ 2 = 1
  Gterm : (x : Fin L) →
    Matrix (Fin (D x) × Fin (D (ringSite L (Nat.lt_of_lt_of_le (Nat.succ_pos 2) hL) x 1)))
           (Fin (D x) × Fin (D (ringSite L (Nat.lt_of_lt_of_le (Nat.succ_pos 2) hL) x 1))) ℂ
  Vterm : (x : Fin L) →
    Matrix (Fin (D x) × Fin (D (ringSite L (Nat.lt_of_lt_of_le (Nat.succ_pos 2) hL) x 1)))
           (Fin (D x) × Fin (D (ringSite L (Nat.lt_of_lt_of_le (Nat.succ_pos 2) hL) x 1))) ℂ
  hG_herm : ∀ x, (Gterm x).IsHermitian
  hV_herm : ∀ x, (Vterm x).IsHermitian
  hG_bound : ∀ x, ((M : ℂ) • 1 - Gterm x).PosSemidef ∧ ((M : ℂ) • 1 + Gterm x).PosSemidef
  hV_bound : ∀ x, ((ε : ℂ) • 1 - Vterm x).PosSemidef ∧ ((ε : ℂ) • 1 + Vterm x).PosSemidef

/-- The product reference vector `Ω = ⨂_x Ω_x`. -/
def ProductFrameRing.omega (P : ProductFrameRing) : ((x : Fin P.L) → Fin (P.D x)) → ℂ :=
  fun σ => ∏ x : Fin P.L, P.omegaSite x (σ x)

/-- Rank-1 projection `|Ω⟩⟨Ω|` onto the product vacuum. -/
def ProductFrameRing.vacProj (P : ProductFrameRing) :
    Matrix ((x : Fin P.L) → Fin (P.D x)) ((x : Fin P.L) → Fin (P.D x)) ℂ :=
  fun σ τ => P.omega σ * star (P.omega τ)

/-- Total defect number operator `N = ∑_x (1 - |Ω_x⟩⟨Ω_x|)`. -/
def ProductFrameRing.defectOp (P : ProductFrameRing) :
    Matrix ((x : Fin P.L) → Fin (P.D x)) ((x : Fin P.L) → Fin (P.D x)) ℂ :=
  ∑ x : Fin P.L,
    fun σ τ =>
      if ∀ y : Fin P.L, y ≠ x → σ y = τ y then
        (if σ x = τ x then (1 : ℂ) else 0) - P.omegaSite x (σ x) * star (P.omegaSite x (τ x))
      else 0

/-- Total unperturbed ring Hamiltonian `G = cG • 1 + ∑_x G_x`. -/
def ProductFrameRing.G (P : ProductFrameRing) :
    Matrix ((x : Fin P.L) → Fin (P.D x)) ((x : Fin P.L) → Fin (P.D x)) ℂ :=
  (P.cG : ℂ) • 1 +
  ∑ x : Fin P.L, embedEdgeGeneral (Nat.lt_of_lt_of_le (Nat.succ_pos 2) P.hL) P.D x (P.Gterm x)

/-- Total perturbation `V = cV • 1 + ∑_x V_x`. -/
def ProductFrameRing.V (P : ProductFrameRing) :
    Matrix ((x : Fin P.L) → Fin (P.D x)) ((x : Fin P.L) → Fin (P.D x)) ℂ :=
  (P.cV : ℂ) • 1 +
  ∑ x : Fin P.L, embedEdgeGeneral (Nat.lt_of_lt_of_le (Nat.succ_pos 2) P.hL) P.D x (P.Vterm x)

/-- Interpolated Hamiltonian `H_s = G + s V`. -/
def ProductFrameRing.H (P : ProductFrameRing) (s : ℝ) :
    Matrix ((x : Fin P.L) → Fin (P.D x)) ((x : Fin P.L) → Fin (P.D x)) ℂ :=
  P.G + (s : ℂ) • P.V

theorem ProductFrameRing.H_isHermitian (P : ProductFrameRing) (s : ℝ) :
    (P.H s).IsHermitian := by
  unfold ProductFrameRing.H ProductFrameRing.G ProductFrameRing.V
  have hGsum :
      (∑ x : Fin P.L, embedEdgeGeneral (Nat.lt_of_lt_of_le (Nat.succ_pos 2) P.hL) P.D x (P.Gterm x)).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
    exact Finset.sum_congr rfl (fun x _ => (embedEdgeGeneral_isHermitian _ P.D x (P.hG_herm x)).eq)
  have hVsum :
      (∑ x : Fin P.L, embedEdgeGeneral (Nat.lt_of_lt_of_le (Nat.succ_pos 2) P.hL) P.D x (P.Vterm x)).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
    exact Finset.sum_congr rfl (fun x _ => (embedEdgeGeneral_isHermitian _ P.D x (P.hV_herm x)).eq)
  rw [Matrix.IsHermitian, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_add, Matrix.conjTranspose_add,
    Matrix.conjTranspose_smul, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
    Complex.star_def, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_ofReal,
    hGsum.eq, hVsum.eq]

/-- Ground-state energy `e₀(s)` of `H_s = G + s V`. -/
noncomputable def ProductFrameRing.groundEnergy (P : ProductFrameRing) (s : ℝ) : ℝ :=
  (P.H_isHermitian s).eigenvalues₀
    ⟨Fintype.card ((x : Fin P.L) → Fin (P.D x)) - 1, card_sites_sub_one_lt P.hCard⟩

/-- Second-lowest eigenvalue `e₁(s)` (with multiplicity) of `H_s = G + s V`. -/
noncomputable def ProductFrameRing.secondEnergy (P : ProductFrameRing) (s : ℝ) : ℝ :=
  (P.H_isHermitian s).eigenvalues₀
    ⟨Fintype.card ((x : Fin P.L) → Fin (P.D x)) - 2, card_sites_sub_two_lt P.hCard⟩

/-- First spectral spacing `e₁(s) - e₀(s)` of `H_s = G + s V`. -/
noncomputable def ProductFrameRing.gap (P : ProductFrameRing) (s : ℝ) : ℝ :=
  P.secondEnergy s - P.groundEnergy s

/-- The structural hypotheses of Theorem 4.1 on `G`:
`G Ω = 0`, `G ≥ k N`, and `G ≥ g (1 - P)`. -/
structure ProductFrameRing.SatisfiesBounds (P : ProductFrameRing) : Prop where
  annihilates : P.G *ᵥ P.omega = 0
  defect_bound : (P.G - (P.k : ℂ) • P.defectOp).PosSemidef
  gap_bound : (P.G - (P.g : ℂ) • (1 - P.vacProj)).PosSemidef

/-! ## Section 5: Purely finite algebraic periodic circuit & window certificate (`WindowCertificate`) -/

/-- Two-block edge compression to the vacuum `|0⟩` on the left site: `l(t)`. -/
def leftVacuumCompress {D : ℕ} (hD : 0 < D) (t : LocalObs D 2) : LocalObs D 1 :=
  let z0 : Fin D := ⟨0, hD⟩
  fun σ τ => t (fun i => if i = 0 then z0 else σ 0) (fun i => if i = 0 then z0 else τ 0)

/-- Two-block edge compression to the vacuum `|0⟩` on the right site: `r(t)`. -/
def rightVacuumCompress {D : ℕ} (hD : 0 < D) (t : LocalObs D 2) : LocalObs D 1 :=
  let z0 : Fin D := ⟨0, hD⟩
  fun σ τ => t (fun i => if i = 0 then σ 0 else z0) (fun i => if i = 0 then τ 0 else z0)

/-- The vacuum-column operator `D(u) = |u⟩⟨0| + |0⟩⟨u|` on a single block of dimension `D`. -/
def vacColOp {D : ℕ} (hD : 0 < D) (u : Fin D → ℂ) : LocalObs D 1 :=
  let z0 : Fin D := ⟨0, hD⟩
  fun σ τ =>
    u (σ 0) * (if τ 0 = z0 then 1 else 0) +
    (if σ 0 = z0 then 1 else 0) * star (u (τ 0))

/-- Tensor `A ⊗ 1` on two blocks. -/
def leftBlockOp {D : ℕ} (A : LocalObs D 1) : LocalObs D 2 :=
  fun σ τ => if σ 1 = τ 1 then A (fun _ => σ 0) (fun _ => τ 0) else 0

/-- Tensor `1 ⊗ A` on two blocks. -/
def rightBlockOp {D : ℕ} (A : LocalObs D 1) : LocalObs D 2 :=
  fun σ τ => if σ 0 = τ 0 then A (fun _ => σ 1) (fun _ => τ 1) else 0

/-- The first-site creation vector `u` extracted from `a |00⟩ = u ⊗ |0⟩ + |0⟩ ⊗ v + w`. -/
def creationLeft {D : ℕ} (hD : 0 < D) (a : LocalObs D 2) : Fin D → ℂ :=
  let z0 : Fin D := ⟨0, hD⟩
  fun α => if α = z0 then 0 else a (fun i => if i = 0 then α else z0) (fun _ => z0)

/-- The shifted edge matrix `a' = a - D(u) ⊗ 1 + 1 ⊗ D(u)`. -/
def shiftedEdge {D : ℕ} (hD : 0 < D) (a : LocalObs D 2) : LocalObs D 2 :=
  let Du := vacColOp hD (creationLeft hD a)
  a - leftBlockOp Du + rightBlockOp Du

/-- The residual vacuum column vector `z = a' |00⟩`. -/
def residualVacVec {D : ℕ} (hD : 0 < D) (a : LocalObs D 2) : (Fin 2 → Fin D) → ℂ :=
  let z0 : Fin D := ⟨0, hD⟩
  fun σ => shiftedEdge hD a σ (fun _ => z0)

/-- The creation-annihilation perturbation `V_* = |z⟩⟨00| + |00⟩⟨z|`. -/
def vacPerturb {D : ℕ} (hD : 0 < D) (a : LocalObs D 2) : LocalObs D 2 :=
  let z0 : Fin D := ⟨0, hD⟩
  let z := residualVacVec hD a
  fun σ τ =>
    z σ * (if τ = (fun _ => z0) then 1 else 0) +
    (if σ = (fun _ => z0) then 1 else 0) * star (z τ)

/-- The vacuum-annihilating edge matrix `j = a' - V_*`. -/
def vacuumFreeEdge {D : ℕ} (hD : 0 < D) (a : LocalObs D 2) : LocalObs D 2 :=
  shiftedEdge hD a - vacPerturb hD a

/-- Window compression `W_m(t) = l(t)_1 + ∑_{i=1}^{m-1} t_{i,i+1} + r(t)_m` on `m ≥ 2` blocks. -/
def windowOp {D : ℕ} (hD : 0 < D) (m : ℕ) (hm : 2 ≤ m) (t : LocalObs D 2) : LocalObs D m :=
  embedSubinterval 0 (Nat.le_trans (Nat.le_succ 1) hm) (leftVacuumCompress hD t) +
  (∑ i : Fin (m - 1), embedSubinterval i.val (window_edge_bound i) t) +
  embedSubinterval (m - 1) (window_right_bound hm) (rightVacuumCompress hD t)

/-- Window defect count `N_m = ∑_{i=1}^m q_i` on `m` blocks, where `q = 1 - |0⟩⟨0|`. -/
def windowDefectOp {D : ℕ} (hD : 0 < D) (m : ℕ) : LocalObs D m :=
  let z0 : Fin D := ⟨0, hD⟩
  fun σ τ => if σ = τ then ((Finset.univ.filter (fun i : Fin m => σ i ≠ z0)).card : ℂ) else 0

/-- Window non-vacuum projection `R_m = 1 - |0^m⟩⟨0^m|` on `m` blocks. -/
def windowNonVacProj {D : ℕ} (hD : 0 < D) (m : ℕ) : LocalObs D m :=
  let z0 : Fin D := ⟨0, hD⟩
  fun σ τ => if σ = τ ∧ σ ≠ (fun _ => z0) then 1 else 0

/-- Equivalence identifying `Fin (d * d)` with `Fin d × Fin d` for doubled sites. -/
def doubledSiteEquiv (d : ℕ) : Fin (d * d) ≃ Fin d × Fin d :=
  finProdFinEquiv.symm

/-- The doubled microscopic interaction `p_dbl = p ⊗ 1 + 1 ⊗ p̄` on `r` doubled sites
indexed by `Fin (d * d)`. -/
def doubledInteraction (spec : SpinChainSpec) : LocalObs (spec.d * spec.d) spec.r :=
  fun σ τ =>
    let σ₁ : Fin spec.r → Fin spec.d := fun j => (doubledSiteEquiv spec.d (σ j)).1
    let σ₂ : Fin spec.r → Fin spec.d := fun j => (doubledSiteEquiv spec.d (σ j)).2
    let τ₁ : Fin spec.r → Fin spec.d := fun j => (doubledSiteEquiv spec.d (τ j)).1
    let τ₂ : Fin spec.r → Fin spec.d := fun j => (doubledSiteEquiv spec.d (τ j)).2
    (if σ₂ = τ₂ then spec.p σ₁ τ₁ else 0) +
    (if σ₁ = τ₁ then star (spec.p σ₂ τ₂) else 0)

/-- A single algebraic unitary gate acting on `len` consecutive doubled sites starting at `start`
within one period `[0, period)`. -/
structure AlgebraicPeriodicGate (dDbl period : ℕ) where
  start : ℕ
  len : ℕ
  hLen : 1 ≤ len
  hStart : start < period
  hLenLe : len ≤ period
  U : LocalObs dDbl len
  hU_mul_conj : U * Uᴴ = 1
  hU_conj_mul : Uᴴ * U = 1
  hU_alg : ∀ σ τ, IsAlgebraic ℚ (U σ τ).re ∧ IsAlgebraic ℚ (U σ τ).im

/-- One periodic layer of pairwise-disjoint algebraic unitary gates repeated with period `period`. -/
structure PeriodicGateLayer (dDbl period : ℕ) where
  gates : List (AlgebraicPeriodicGate dDbl period)
  hDisjoint :
    gates.Pairwise (fun g₁ g₂ =>
      ∀ (i : Fin g₁.len) (j : Fin g₂.len),
        (g₁.start + i.val) % period ≠ (g₂.start + j.val) % period)

/-- Maximum gate length in a periodic layer. -/
def PeriodicGateLayer.maxGateLen {dDbl period : ℕ} (L : PeriodicGateLayer dDbl period) : ℕ :=
  (L.gates.map (·.len)).foldl max 0

/-- A purely finite periodic finite-depth algebraic unitary circuit on the doubled chain
with compatible block width `b` (`period ∣ b` and `b > r + 2 ∑ maxGateLen`).
Contains ONLY finite gate matrices and finite integers — zero infinite quantification. -/
structure PeriodicCircuit (spec : SpinChainSpec) where
  period : ℕ
  hPeriod : 1 ≤ period
  layers : List (PeriodicGateLayer (spec.d * spec.d) period)
  b : ℕ
  hb_pos : 1 ≤ b
  hb_dvd : period ∣ b
  hb_support : spec.r + 2 * (layers.map (·.maxGateLen)).sum < b

/-- Embed one periodic gate layer on a ring of `n` doubled sites (`0 < n`, `period ∣ n`)
by multiplying all disjoint periodic translates of its gates. -/
def layerUnitaryOnRing {dDbl period n : ℕ} (hn : 0 < n) (_hP : 1 ≤ period)
    (layer : PeriodicGateLayer dDbl period) : LocalObs dDbl n :=
  layer.gates.foldl (fun acc g =>
    (List.range (n / period)).foldl (fun acc' q =>
      acc' * embedOnRing hn ⟨(q * period + g.start) % n, Nat.mod_lt _ hn⟩ g.U) acc) 1

/-- Full periodic circuit unitary on a ring of `n` doubled sites. -/
def circuitUnitaryOnRing {spec : SpinChainSpec} (circ : PeriodicCircuit spec)
    (n : ℕ) (hn : 0 < n) : LocalObs (spec.d * spec.d) n :=
  circ.layers.foldl (fun acc layer =>
    layerUnitaryOnRing hn circ.hPeriod layer * acc) 1

theorem three_mul_b_pos {spec : SpinChainSpec} (circ : PeriodicCircuit spec) :
    0 < 3 * circ.b :=
  Nat.mul_pos (Nat.succ_pos 2) (Nat.lt_of_lt_of_le Nat.zero_lt_one circ.hb_pos)

/-- Sum of translates of an edge matrix `a` on an `L`-block ring (`3 ≤ L`). -/
def blockRingSum {D L : ℕ} (hL : 3 ≤ L) (a : LocalObs D 2) : LocalObs D L :=
  ∑ x : Fin L, embedOnRing (Nat.lt_of_lt_of_le (Nat.succ_pos 2) hL) x a

/-- First spectral spacing of `blockRingSum hL a` on an `L`-block ring. -/
noncomputable def blockRingGap {D L : ℕ} (hD : 2 ≤ D) (hL : 3 ≤ L) {a : LocalObs D 2}
    (ha : (blockRingSum hL a).IsHermitian) : ℝ :=
  ha.eigenvalues₀
    ⟨Fintype.card (Fin L → Fin D) - 2, card_block_ring_sub_two_lt hD hL⟩ -
  ha.eigenvalues₀
    ⟨Fintype.card (Fin L → Fin D) - 1, card_block_ring_sub_one_lt hD hL⟩

/-- Equivalence identifying `Fin 2 → Fin D` with `Fin D × Fin D`. -/
def pairEdgeEquiv (D : ℕ) : (Fin 2 → Fin D) ≃ Fin D × Fin D where
  toFun f := (f 0, f 1)
  invFun p i := if i = 0 then p.1 else p.2
  left_inv f := by ext i; fin_cases i <;> rfl
  right_inv _ := rfl

/-- Deterministic centered two-block edge matrix `a` computed directly from `spec.p` and the
finite periodic circuit `circ` by conjugating the `b` microscopic doubled terms starting in the
first block (shifted by the support-propagation margin `S` inside a `3b`-site periodic ring),
projecting onto the two-block window `[0, 2b - 1]` (padded with reference state `|0⟩` outside),
and subtracting its `|00⟩` vacuum expectation. -/
noncomputable def computedEdgeMatrix (spec : SpinChainSpec) (circ : PeriodicCircuit spec) :
    LocalObs ((spec.d * spec.d) ^ circ.b) 2 :=
  let dDbl := spec.d * spec.d
  let D := dDbl ^ circ.b
  let hD : 0 < D := block_dim_pos spec.hd
  let h3b : 0 < 3 * circ.b := three_mul_b_pos circ
  let S := (circ.layers.map (·.maxGateLen)).sum
  let U := circuitUnitaryOnRing circ (3 * circ.b) h3b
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

/-- A purely finite Section 5 certificate for target rational lower bound `h > 0`.
Contains ONLY a finite algebraic periodic circuit `circ`, finite window length `m ≥ 2`,
finite rational parameters `(M, ε, k, g)`, and the exact strict matrix inequalities (6)–(7)
evaluated on `a = computedEdgeMatrix spec circ`. Zero infinite quantifiers and zero unknown
preparation constants appear in this certificate. -/
structure WindowCertificate (spec : SpinChainSpec) (h : ℚ) where
  hh : 0 < h
  circ : PeriodicCircuit spec
  m : ℕ
  hm : 2 ≤ m
  M : ℚ
  ε : ℚ
  k : ℚ
  g : ℚ
  hM : 0 < M
  hε : 0 < ε
  hk : 0 < k
  hg : h < g
  /-- Strict operator-norm bound `‖j‖ < M` (as two strict matrix inequalities `M I ± j > 0`). -/
  hj_norm :
    let hD := block_dim_pos (b := circ.b) spec.hd
    let j := vacuumFreeEdge hD (computedEdgeMatrix spec circ)
    (((M : ℝ) : ℂ) • (1 : LocalObs ((spec.d * spec.d) ^ circ.b) 2) - j).PosDef ∧
    (((M : ℝ) : ℂ) • (1 : LocalObs ((spec.d * spec.d) ^ circ.b) 2) + j).PosDef
  /-- Strict vacuum-column norm bound `‖z‖ < ε` (`∑ |z_σ|^2 < ε^2`). -/
  hz_norm :
    let hD := block_dim_pos (b := circ.b) spec.hd
    ∑ σ : Fin 2 → Fin ((spec.d * spec.d) ^ circ.b),
      ‖residualVacVec hD (computedEdgeMatrix spec circ) σ‖ ^ 2 < (ε : ℝ) ^ 2
  /-- Strict stability threshold condition `ε C(M, h) < min(1, k(1 - h/g))` (Eq. (10)). -/
  h_stab :
    (ε : ℝ) * flowConstC (M : ℝ) (h : ℝ) <
      min 1 ((k : ℝ) * (1 - (h : ℝ) / (g : ℝ)))
  /-- Strict finite window inequality `W_m(j) > g R_m + (k + 2M/m) N_m` on `ran R_m` (Eq. (11)). -/
  h_window :
    let hD := block_dim_pos (b := circ.b) spec.hd
    let j := vacuumFreeEdge hD (computedEdgeMatrix spec circ)
    let diff :=
      windowOp hD m hm j -
      ((g : ℝ) : ℂ) • windowNonVacProj hD m -
      ((((k : ℝ) + 2 * (M : ℝ) / (m : ℝ)) : ℝ) : ℂ) • windowDefectOp hD m
    ∀ (ψ : (Fin m → Fin ((spec.d * spec.d) ^ circ.b)) → ℂ),
      ψ ≠ 0 →
      ψ (fun _ => ⟨0, hD⟩) = 0 →
      0 < (star ψ ⬝ᵥ (diff *ᵥ ψ)).re

/-- Existence of a purely finite Section 5 certificate at rational target `h`. -/
def HasFiniteCertificate (spec : SpinChainSpec) (h : ℚ) : Prop :=
  Nonempty (WindowCertificate spec h)

/-! ## Section 6 & 7: Finite-query rational entry names, RCF syntax, and uniform algorithms -/

/-- A closed rational box `[loRe, hiRe] × [loIm, hiIm]` in `ℂ`. -/
structure RatComplexBox where
  loRe : ℚ
  hiRe : ℚ
  loIm : ℚ
  hiIm : ℚ
  hRe : loRe ≤ hiRe
  hIm : loIm ≤ hiIm

/-- Membership of a complex number in a closed rational box. -/
def RatComplexBox.Mem (B : RatComplexBox) (z : ℂ) : Prop :=
  (B.loRe : ℝ) ≤ z.re ∧ z.re ≤ (B.hiRe : ℝ) ∧
  (B.loIm : ℝ) ≤ z.im ∧ z.im ≤ (B.hiIm : ℝ)

/-- A finite table of rational entry boxes at one fixed precision level (finite input only). -/
abbrev FiniteBoxTable (d r : ℕ) : Type :=
  (Fin r → Fin d) → (Fin r → Fin d) → RatComplexBox

/-- An effective name giving certified rational approximations to the real and imaginary parts
of an `r`-site interaction matrix on `d`-dimensional spins to accuracy `2⁻ᵐ`. -/
structure EntryName (d r : ℕ) where
  box : ℕ → FiniteBoxTable d r
  width_re : ∀ m σ τ, ((box m σ τ).hiRe - (box m σ τ).loRe : ℚ) ≤ (1 / 2 : ℚ) ^ m
  width_im : ∀ m σ τ, ((box m σ τ).hiIm - (box m σ τ).loIm : ℚ) ≤ (1 / 2 : ℚ) ^ m

/-- The predicate that `name` is a valid certified rational name for `spec.p`. -/
def NamesInteraction (spec : SpinChainSpec) (name : EntryName spec.d spec.r) : Prop :=
  ∀ m σ τ, (name.box m σ τ).Mem (spec.p σ τ)

/-- Exact rational box for an integer `z : ℤ`. -/
def RatComplexBox.ofInt (z : ℤ) : RatComplexBox where
  loRe := z
  hiRe := z
  loIm := 0
  hiIm := 0
  hRe := le_rfl
  hIm := le_rfl

/-- Concrete integer entry formula for `spinOneHeisenberg` in `{|1⟩, |0⟩, |-1⟩}`. -/
def spinOneHeisenbergIntEntry (σ τ : Fin 2 → Fin 3) : ℤ :=
  let diagZ : ℤ :=
    if σ = τ then
      (if σ 0 = 0 then 1 else if σ 0 = 2 then -1 else 0) *
      (if σ 1 = 0 then 1 else if σ 1 = 2 then -1 else 0)
    else 0
  let flipXY : ℤ :=
    if (σ 0 = 0 ∧ τ 0 = 1 ∧ σ 1 = 1 ∧ τ 1 = 0) ∨
       (σ 0 = 1 ∧ τ 0 = 0 ∧ σ 1 = 0 ∧ τ 1 = 1) ∨
       (σ 0 = 0 ∧ τ 0 = 1 ∧ σ 1 = 2 ∧ τ 1 = 1) ∨
       (σ 0 = 1 ∧ τ 0 = 0 ∧ σ 1 = 1 ∧ τ 1 = 2) ∨
       (σ 0 = 1 ∧ τ 0 = 2 ∧ σ 1 = 1 ∧ τ 1 = 0) ∨
       (σ 0 = 2 ∧ τ 0 = 1 ∧ σ 1 = 0 ∧ τ 1 = 1) ∨
       (σ 0 = 1 ∧ τ 0 = 2 ∧ σ 1 = 2 ∧ τ 1 = 1) ∨
       (σ 0 = 2 ∧ τ 0 = 1 ∧ σ 1 = 1 ∧ τ 1 = 2)
    then 1 else 0
  diagZ + flipXY

/-- Certified rational entry name for `spinOneHeisenberg` (exact integer entries). -/
def spinOneHeisenbergName : EntryName 3 2 where
  box := fun _ σ τ => RatComplexBox.ofInt (spinOneHeisenbergIntEntry σ τ)
  width_re := fun m σ τ => by simp [RatComplexBox.ofInt]
  width_im := fun m σ τ => by simp [RatComplexBox.ofInt]

/-- A concrete first-order real-closed-field term over `ℚ` with de Bruijn variables. -/
inductive RCFTerm : Type
  | var : ℕ → RCFTerm
  | const : ℚ → RCFTerm
  | add : RCFTerm → RCFTerm → RCFTerm
  | mul : RCFTerm → RCFTerm → RCFTerm
  | neg : RCFTerm → RCFTerm

/-- A concrete first-order real-closed-field formula over `ℚ`. -/
inductive RCFFormula : Type
  | eq : RCFTerm → RCFTerm → RCFFormula
  | lt : RCFTerm → RCFTerm → RCFFormula
  | and : RCFFormula → RCFFormula → RCFFormula
  | not : RCFFormula → RCFFormula
  | existsReal : RCFFormula → RCFFormula

/-- Evaluation of an `RCFTerm` in a real environment. -/
def RCFTerm.eval (env : ℕ → ℝ) : RCFTerm → ℝ
  | .var k => env k
  | .const q => (q : ℝ)
  | .add t₁ t₂ => t₁.eval env + t₂.eval env
  | .mul t₁ t₂ => t₁.eval env * t₂.eval env
  | .neg t => -(t.eval env)

/-- Tarski semantics of an `RCFFormula` in `ℝ`. -/
def RCFFormula.Holds : (ℕ → ℝ) → RCFFormula → Prop
  | env, .eq t₁ t₂ => t₁.eval env = t₂.eval env
  | env, .lt t₁ t₂ => t₁.eval env < t₂.eval env
  | env, .and φ ψ => φ.Holds env ∧ ψ.Holds env
  | env, .not φ => ¬ φ.Holds env
  | env, .existsReal φ => ∃ x : ℝ, φ.Holds (fun n => match n with | 0 => x | k + 1 => env k)

/-- A real-closed-field quantifier-elimination decider (Tarski–Seidenberg theorem):
decides closed `RCFFormula` sentences purely from their rational syntax tree. -/
structure RCFDecider where
  decide : RCFFormula → Bool
  sound_complete : ∀ φ : RCFFormula, decide φ = true ↔ φ.Holds (fun _ => 0)

/-- Computable finite-query syntax encoders translating finite rational entry box tables
into closed `RCFFormula` sentences for Sections 5–7 (fixed uniformly before quantifying
over any spin chain or entry name). -/
structure RCFEncoders where
  encodeLower : (d r : ℕ) → FiniteBoxTable d r → ℚ → ℕ → RCFFormula
  encodeUpper : (d r : ℕ) → FiniteBoxTable d r → ℚ → ℕ → RCFFormula
  encodeThresholdUpper : (d r : ℕ) → FiniteBoxTable d r → ℚ → ℕ → Option (ℕ × RCFFormula)
  encodeThresholdLower : (d r : ℕ) → FiniteBoxTable d r → ℚ → ℚ → ℕ → Option (ℕ × RCFFormula)

/-- Concrete Gödel code of a rational number as a natural number. -/
def codeRat (q : ℚ) : ℕ :=
  Nat.pair (Encodable.encode q.num) q.den

/-- Concrete Gödel code of a `RatComplexBox`. -/
def codeBox (B : RatComplexBox) : ℕ :=
  Nat.pair (Nat.pair (codeRat B.loRe) (codeRat B.hiRe))
    (Nat.pair (codeRat B.loIm) (codeRat B.hiIm))

/-- Concrete canonical list encoding of a `FiniteBoxTable d r` using `finFunctionFinEquiv`. -/
def codeBoxTable (d r : ℕ) (boxes : FiniteBoxTable d r) : List ℕ :=
  (List.finRange (d ^ r)).flatMap (fun i =>
    (List.finRange (d ^ r)).map (fun j =>
      codeBox (boxes (finFunctionFinEquiv.symm i) (finFunctionFinEquiv.symm j))))

/-- Concrete Gödel code of an `RCFTerm`. -/
def codeRCFTerm : RCFTerm → ℕ
  | .var k => Nat.pair 0 k
  | .const q => Nat.pair 1 (codeRat q)
  | .add t₁ t₂ => Nat.pair 2 (Nat.pair (codeRCFTerm t₁) (codeRCFTerm t₂))
  | .mul t₁ t₂ => Nat.pair 3 (Nat.pair (codeRCFTerm t₁) (codeRCFTerm t₂))
  | .neg t => Nat.pair 4 (codeRCFTerm t)

/-- Concrete Gödel code of an `RCFFormula`. -/
def codeRCFFormula : RCFFormula → ℕ
  | .eq t₁ t₂ => Nat.pair 0 (Nat.pair (codeRCFTerm t₁) (codeRCFTerm t₂))
  | .lt t₁ t₂ => Nat.pair 1 (Nat.pair (codeRCFTerm t₁) (codeRCFTerm t₂))
  | .and φ ψ => Nat.pair 2 (Nat.pair (codeRCFFormula φ) (codeRCFFormula ψ))
  | .not φ => Nat.pair 3 (codeRCFFormula φ)
  | .existsReal φ => Nat.pair 4 (codeRCFFormula φ)

/-- Effectiveness predicate (`Mathlib.Computability.Computable`) for an `RCFDecider`:
`rcf.decide` is realized by a genuinely Turing-computable (`Partrec`) function on formula codes. -/
def IsComputableRCFDecider (rcf : RCFDecider) : Prop :=
  ∃ f : ℕ → Bool, Computable f ∧ ∀ φ : RCFFormula, rcf.decide φ = f (codeRCFFormula φ)

/-- Effectiveness predicate (`Mathlib.Computability.Computable`) for `RCFEncoders`:
all four finite-query encoders are realized by genuinely Turing-computable (`Partrec`) functions
on canonical natural-number / list-of-natural-number codes (excluding uncomputable oracles). -/
def IsComputableRCFEncoders (enc : RCFEncoders) : Prop :=
  (∃ fL : ((((ℕ × ℕ) × List ℕ) × ℕ) × ℕ) → ℕ, Computable fL ∧
    ∀ d r boxes h t,
      codeRCFFormula (enc.encodeLower d r boxes h t) =
        fL ((((d, r), codeBoxTable d r boxes), codeRat h), t)) ∧
  (∃ fU : ((((ℕ × ℕ) × List ℕ) × ℕ) × ℕ) → ℕ, Computable fU ∧
    ∀ d r boxes u m,
      codeRCFFormula (enc.encodeUpper d r boxes u m) =
        fU ((((d, r), codeBoxTable d r boxes), codeRat u), m)) ∧
  (∃ fTU : ((((ℕ × ℕ) × List ℕ) × ℕ) × ℕ) → Option (ℕ × ℕ), Computable fTU ∧
    ∀ d r boxes u t,
      (enc.encodeThresholdUpper d r boxes u t).map (fun p => (p.1, codeRCFFormula p.2)) =
        fTU ((((d, r), codeBoxTable d r boxes), codeRat u), t)) ∧
  (∃ fTL : (((((ℕ × ℕ) × List ℕ) × ℕ) × ℕ) × ℕ) → Option (ℕ × ℕ), Computable fTL ∧
    ∀ d r boxes l q t,
      (enc.encodeThresholdLower d r boxes l q t).map (fun p => (p.1, codeRCFFormula p.2)) =
        fTL (((((d, r), codeBoxTable d r boxes), codeRat l), codeRat q), t))

/-- A finite-query uniform algorithmic suite: at stage `t`, every test inspects ONLY the
finite rational enclosure table `name.box t : FiniteBoxTable d r` (never the infinite
sequence `name`, never `spec`, never `ω`, never `γ`, never symmetry groups, and never a
gap promise). -/
structure UniformAlgorithms where
  /-- Stage-`t` lower certificate test at positive rational `h` using ONLY `name.box t`. -/
  lowerTest : (d r : ℕ) → FiniteBoxTable d r → ℚ → ℕ → Bool
  /-- Stage-`m` upper certificate test at rational `u > 0` using ONLY `name.box m`. -/
  upperTest : (d r : ℕ) → FiniteBoxTable d r → ℚ → ℕ → Bool
  /-- Stage-`t` upper ring-cutoff test for bound `u` using ONLY `name.box t`. -/
  thresholdUpperTest : (d r : ℕ) → FiniteBoxTable d r → ℚ → ℕ → Option ℕ
  /-- Stage-`t` lower ring-cutoff test for `(l, q)` using ONLY `name.box t`. -/
  thresholdLowerTest : (d r : ℕ) → FiniteBoxTable d r → ℚ → ℚ → ℕ → Option ℕ

/-- The SINGLE computable uniform algorithmic suite constructed once from `(enc, rcf)`
before quantifying over any spin chain `spec` or valid entry name `name`. -/
def buildUniformAlgorithms (enc : RCFEncoders) (rcf : RCFDecider) : UniformAlgorithms where
  lowerTest := fun d r boxes h t => rcf.decide (enc.encodeLower d r boxes h t)
  upperTest := fun d r boxes u m => rcf.decide (enc.encodeUpper d r boxes u m)
  thresholdUpperTest := fun d r boxes u t =>
    match enc.encodeThresholdUpper d r boxes u t with
    | none => none
    | some (m₁, φ) => if rcf.decide φ then some m₁ else none
  thresholdLowerTest := fun d r boxes l q t =>
    match enc.encodeThresholdLower d r boxes l q t with
    | none => none
    | some (m₂, φ) => if rcf.decide φ then some m₂ else none

/-- Enumerate positive rationals `(num + 1) / (den + 1)` from `n : ℕ`. -/
def posRatEnum (n : ℕ) : ℚ :=
  let p := Nat.unpair n
  ((p.1 + 1 : ℕ) : ℚ) / ((p.2 + 1 : ℕ) : ℚ)

/-- Persistent stage-`t` lower acceptance for `h` (true if accepted at any stage `s ≤ t`). -/
def UniformAlgorithms.lowerAcceptedBy (alg : UniformAlgorithms)
    (d r : ℕ) (name : EntryName d r) (h : ℚ) (t : ℕ) : Bool :=
  (List.range (t + 1)).any (fun s => alg.lowerTest d r (name.box s) h s)

/-- Persistent stage-`t` upper acceptance for `u` (true if accepted at any stage `s ≤ t`). -/
def UniformAlgorithms.upperAcceptedBy (alg : UniformAlgorithms)
    (d r : ℕ) (name : EntryName d r) (u : ℚ) (t : ℕ) : Bool :=
  (List.range (t + 1)).any (fun s => alg.upperTest d r (name.box s) u s)

/-- Stage-`t` dovetailed semidecision for existence of a finite certificate (any `h > 0`). -/
def UniformAlgorithms.existsCertStep (alg : UniformAlgorithms)
    (d r : ℕ) (name : EntryName d r) (t : ℕ) : Bool :=
  (List.range (t + 1)).any (fun i =>
    alg.lowerAcceptedBy d r name (posRatEnum i) t)

/-- Stage-`t` running maximum of accepted positive rational lower bounds (starting at `0`).
Automatically monotone nondecreasing in `t` by construction. -/
def UniformAlgorithms.runningLower (alg : UniformAlgorithms)
    (d r : ℕ) (name : EntryName d r) (t : ℕ) : ℚ :=
  (List.range (t + 1)).foldl (fun acc i =>
    let h := posRatEnum i
    if alg.lowerAcceptedBy d r name h t then max acc h else acc) (0 : ℚ)

/-- Stage-`t` running second-largest accepted positive rational lower bound strictly below
`runningLower`. -/
def UniformAlgorithms.runningSubLower (alg : UniformAlgorithms)
    (d r : ℕ) (name : EntryName d r) (t : ℕ) : ℚ :=
  let q := alg.runningLower d r name t
  (List.range (t + 1)).foldl (fun acc i =>
    let h := posRatEnum i
    if alg.lowerAcceptedBy d r name h t && decide (h < q) then max acc h else acc) (0 : ℚ)

/-- Stage-`t` running minimum of certified positive rational upper bounds (if any found by stage `t`). -/
def UniformAlgorithms.runningUpper (alg : UniformAlgorithms)
    (d r : ℕ) (name : EntryName d r) (t : ℕ) : Option ℚ :=
  (List.range (t + 1)).foldl (fun acc i =>
    let u := posRatEnum i
    if alg.upperAcceptedBy d r name u t then
      match acc with
      | none => some u
      | some a => some (min a u)
    else acc) none

/-- Uniform gap-computation step: takes ONLY `(d, r, name, δ, t)` and returns `some q`
once the running lower and upper bounds satisfy `u - l < δ` (including `l = 0` when `γ = 0`). -/
def UniformAlgorithms.computeGapStep (alg : UniformAlgorithms)
    (d r : ℕ) (name : EntryName d r) (δ : ℚ) (t : ℕ) : Option ℚ :=
  let l := alg.runningLower d r name t
  match alg.runningUpper d r name t with
  | none => none
  | some u => if u - l < δ then some ((l + u) / 2) else none

/-- Uniform promise-decision step (Section 6, final paragraph): under uniqueness and the
promise `γ = 0 ∨ γ ≥ h` (`h > 0`), runs `computeGapStep` at tolerance `h / 2` and returns
`some false` for `γ = 0` and `some true` for `γ ≥ h`. -/
def UniformAlgorithms.promiseDecideStep (alg : UniformAlgorithms)
    (d r : ℕ) (name : EntryName d r) (h : ℚ) (t : ℕ) : Option Bool :=
  match alg.computeGapStep d r name (h / 2) t with
  | none => none
  | some q => some (decide (h / 2 ≤ q))

/-- Bracket candidate `(l₁, q, u)` certified at stage `s` for tolerance `δ`:
returns `some (0, 0, u)` if `u < δ`, or `some (l₁, q, u)` if `0 < l₁ < q` and `u - l₁ < δ`. -/
def UniformAlgorithms.bracketAt (alg : UniformAlgorithms)
    (d r : ℕ) (name : EntryName d r) (δ : ℚ) (s : ℕ) : Option (ℚ × ℚ × ℚ) :=
  let q := alg.runningLower d r name s
  let l₁ := alg.runningSubLower d r name s
  match alg.runningUpper d r name s with
  | none => none
  | some u =>
    if u < δ then some (0, 0, u)
    else if 0 < l₁ && decide (l₁ < q) && decide (u - l₁ < δ) then some (l₁, q, u)
    else none

/-- Freeze the FIRST eligible bracket `(l₁, q, u)` found at or before stage `t`.
Once found at minimal stage `s₀`, this bracket stays fixed for all `t ≥ s₀`, preventing
cutoff searches from chasing a moving bracket. -/
def UniformAlgorithms.firstFrozenBracket (alg : UniformAlgorithms)
    (d r : ℕ) (name : EntryName d r) (δ : ℚ) (t : ℕ) : Option (ℚ × ℚ × ℚ) :=
  (List.range (t + 1)).findSome? (alg.bracketAt d r name δ)

/-- Uniform effective size-threshold step (Theorem 7.1): freezes the first eligible bracket
`(l₁, q, u)` with `u - l₁ < δ` (or `u < δ` with `l₁ = 0`) and searches upper and lower cutoff
witnesses independently up to stage `t` on that fixed bracket. -/
def UniformAlgorithms.computeThresholdStep (alg : UniformAlgorithms)
    (d r : ℕ) (name : EntryName d r) (δ : ℚ) (t : ℕ) : Option ℕ :=
  match alg.firstFrozenBracket d r name δ t with
  | none => none
  | some (l₁, q, u) =>
    let upperHit := (List.range (t + 1)).findSome? (fun s =>
      alg.thresholdUpperTest d r (name.box s) u s)
    if l₁ = 0 then
      match upperHit with
      | none => none
      | some m₁ => some (16 * (m₁ + 1) ^ 2)
    else
      let lowerHit := (List.range (t + 1)).findSome? (fun s =>
        alg.thresholdLowerTest d r (name.box s) l₁ q s)
      match upperHit, lowerHit with
      | some m₁, some m₂ => some (max (16 * (m₁ + 1) ^ 2) (16 * (m₂ + 1) ^ 2))
      | _, _ => none

end UniqueGroundState1DSpectralGap
