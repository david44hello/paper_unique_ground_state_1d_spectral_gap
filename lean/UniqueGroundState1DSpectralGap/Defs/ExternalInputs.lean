-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import UniqueGroundState1DSpectralGap.Defs.CitedInputs
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Algebra.Exponential

@[expose] public section

namespace UniqueGroundState1DSpectralGap

open scoped BigOperators Matrix ComplexOrder
open Filter Topology

/-! ## Definitions-Only External Physics & Operator-Algebraic Input Interfaces

This module contains **ONLY pure definitions and external-theorem interface structures** (zero
`Proofs/` imports), shared identically by `Paper/Statements.lean`, `comparator/Challenge.lean`,
and the proof modules in `Proofs/`. All three original definition files (`Defs/SpinChain.lean`,
`Defs/CertificatesAndAlgorithms.lean`, `Defs/CitedInputs.lean`) remain 100% untouched.

### Cited External Sources
- **Section 2 (`LiZouSec2ExternalInput`):** Li–Zou `arXiv:2611.06528v1` Eqs. (88)–(90), (156);
  Bratteli–Robinson I Thm. 2.3.16 & II Prop. 5.3.19 (cf. `arXiv:2610.24154` Lemma A.8 p. 36);
  Kaplansky density & Reed–Simon I Thm. VIII.5; Spiegel et al. `arXiv:2112.13315` Prop. 1.3,
  Def. 1.4, Thm. 1.5 pp. 7–9 (norm completeness of normal states); Nachtergaele–Sims Thm. 7.1
  (7.3) p. 40 (cyclic GNS equivalence).
- **Section 5 (`LiZouSec5ExternalInput`):** Li–Zou `arXiv:2611.06528v1` pp. 38, 43, 46, 48–52,
  55–56, Thms. V.1 & VI.1, Eqs. (88)–(90), (156) (`448s`-periodic bulk + `486s` seam strip).
- **Section 3 Ukai & QIT (`UkaiAndQITExternalInput`):** Ukai `arXiv:2407.12324v1` Thm. 3.1 p. 7 &
  Eq. (13) p. 20; Watrous *Theory of Quantum Information* Ch. 5 Thm. 5.24, Eqs. (5.109)–(5.110),
  Thm. 5.35; Nachtergaele–Sims Thm. 8.3 pp. 51–52 Eqs. (8.45)–(8.48).
- **Sections 3 & 7 Matsui / GNS (`MatsuiSharedConstructiveFiniteVolInput`, `Sec7ExternalInputs`):**
  Matsui `arXiv:1109.5778v1` Cor. 1.6 p. 5 & §2 (2.1)–(2.3); Ogata–Tasaki `arXiv:1808.08740` p. 5
  Thm. 3.3 (10)–(12); Nachtergaele–Sims prose after (7.32), p. 44 after (7.38), & Thm. 5.3 p. 30
  (5.32); Pillet *Quantum Dynamical Systems* §4.8 pp. 61–62 (45)–(48); FAU `rep14.pdf` p. 117
  Def. 6.2.1 & Thm. 6.2.5 / Scrinzi Lecture 3 p. 2 Thm. 1(2) Eq. (3); Nachtergaele–Sims–Young
  *Quasi-Locality Bounds II* `arXiv:2010.15337` pp. 61–62 Eqs. (7.5)–(7.6); Reed–Simon I Thm. VIII.5. -/

/-! ### Part 1: Shared Pure Finite-Dimensional & Hilbert-Space Definitions (Sections 2, 3, 5) -/

/-- Reduced density matrix of a ring state vector `v` on the contiguous window `[off, off + len)`. -/
def vectorRingMarginal {d len n : ℕ} (off : ℕ) (_hbound : off + len ≤ n)
    (v : (Fin n → Fin d) → ℂ) : LocalObs d len :=
  fun σ τ =>
    ∑ env : { k : Fin n // k.val < off ∨ off + len ≤ k.val } → Fin d,
      let lift (c : Fin len → Fin d) : Fin n → Fin d := fun k =>
        if hk : off ≤ k.val ∧ k.val < off + len then c ⟨k.val - off, by omega⟩
        else env ⟨k, by omega⟩
      v (lift σ) * star (v (lift τ))

/-- Outer vacuum projection `P_vac₂ = 1_{ι₁} ⊗ |vac₂⟩⟨vac₂|` on `ι₁ × ι₂`. -/
def outerVacProj {ι₁ ι₂ : Type*} [DecidableEq ι₁] [DecidableEq ι₂] (vac₂ : ι₂) :
    Matrix (ι₁ × ι₂) (ι₁ × ι₂) ℂ :=
  fun a b => if a = b ∧ a.2 = vac₂ then 1 else 0

/-- Partial trace of `η` over the outer region `ι₂`. -/
def innerMarginal {ι₁ ι₂ : Type*} [Fintype ι₂] (η : Matrix (ι₁ × ι₂) (ι₁ × ι₂) ℂ) :
    Matrix ι₁ ι₁ ℂ :=
  fun x y => ∑ z : ι₂, η (x, z) (y, z)

/-- Replacement state `η_rep = (innerMarginal η) ⊗ |vac₂⟩⟨vac₂|` keeping the inner marginal
and putting the outer shell in the product vacuum `vac₂`. -/
def vacReplacementState {ι₁ ι₂ : Type*} [Fintype ι₂] [DecidableEq ι₂]
    (vac₂ : ι₂) (η : Matrix (ι₁ × ι₂) (ι₁ × ι₂) ℂ) : Matrix (ι₁ × ι₂) (ι₁ × ι₂) ℂ :=
  fun a b => if a.2 = vac₂ ∧ b.2 = vac₂ then innerMarginal η a.1 b.1 else 0

/-- Equivalence splitting a doubled-ring configuration `Fin L → Fin (d * d)` into its two copies
`(Fin L → Fin d) × (Fin L → Fin d)` via `doubledSiteEquiv`. -/
def doubledRingConfigEquiv (d L : ℕ) :
    (Fin L → Fin (d * d)) ≃ (Fin L → Fin d) × (Fin L → Fin d) where
  toFun σ := (fun k => (doubledSiteEquiv d (σ k)).1, fun k => (doubledSiteEquiv d (σ k)).2)
  invFun p k := (doubledSiteEquiv d).symm (p.1 k, p.2 k)
  left_inv σ := by funext k; simp
  right_inv p := by apply Prod.ext <;> funext k <;> simp

/-- The doubled-ring Hamiltonian `H_L^{dbl} = ∑ z : Fin L, embedOnRing hL z (doubledInteraction spec)`. -/
def doubledRingHamiltonian (spec : SpinChainSpec) (L : ℕ) (hL : 0 < L) :
    LocalObs (spec.d * spec.d) L :=
  ∑ z : Fin L, embedOnRing hL z (doubledInteraction spec)

/-- Finite-dimensional isometry `V_ψ : (Fin L → Fin d) → (Fin L → Fin (d * d))` mapping
`v ↦ v ⊗ \overline{ψ}` under `doubledRingConfigEquiv`. -/
def doubledGroundIsometry {d L : ℕ} (ψ : (Fin L → Fin d) → ℂ) :
    Matrix (Fin L → Fin (d * d)) (Fin L → Fin d) ℂ :=
  fun σ τ =>
    if (doubledRingConfigEquiv d L σ).1 = τ then
      star (ψ (doubledRingConfigEquiv d L σ).2)
    else 0

/-- Concrete single-site microscopic defect projector `Q_x = 1 - |0_x⟩⟨0_x|` on an `L`-site
ring of local dimension `dDbl` (`hdDbl : 0 < dDbl`). -/
def microSiteDefectProj {dDbl : ℕ} (hdDbl : 0 < dDbl) (L : ℕ) (x : Fin L) : LocalObs dDbl L :=
  fun σ τ => if σ = τ ∧ σ x ≠ ⟨0, hdDbl⟩ then 1 else 0

/-- Concrete grouped `b`-site block defect projector `Q_j^{blk} = 1 - |0^b_j⟩⟨0^b_j|` on a ring
of `b * Lblocks` microscopic sites, detecting at least one excited site in block `j`. -/
def microBlockDefectProj {dDbl : ℕ} (hdDbl : 0 < dDbl) (b Lblocks : ℕ) (j : Fin Lblocks) :
    LocalObs dDbl (b * Lblocks) :=
  fun σ τ =>
    if σ = τ ∧ ∃ r : Fin b,
      σ ⟨j.val * b + r.val, by
        have h1 : j.val + 1 ≤ Lblocks := j.isLt
        have h2 := Nat.mul_le_mul_right b h1
        rw [Nat.add_mul, one_mul, Nat.mul_comm Lblocks b] at h2
        have := r.isLt; omega⟩ ≠ ⟨0, hdDbl⟩
    then 1 else 0

/-- Normal density-operator ensemble expectation `∑' i, w_i ⟨ψ_i, A ψ_i⟩`. -/
noncomputable def normalEnsembleExpect {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {ι : Type*} (w : ι → ℝ) (ψ : ι → H) (A : H →L[ℂ] H) : ℂ :=
  ∑' i : ι, (w i : ℂ) * inner ℂ (ψ i) (A (ψ i))

/-- Rank-one operator `|Ω⟩⟨v|` acting as `x ↦ ⟪v, x⟫ • Ω`. -/
noncomputable def rankOneOp {H₁ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    (Ω v : H₁) : H₁ →L[ℂ] H₁ :=
  (innerSL ℂ v).smulRight Ω

/-- Rank-one smeared operator `A_f(v) = |Ω⟩⟨v| F(-K)` acting as `x ↦ ⟪v, FnegK x⟫ • Ω`. -/
noncomputable def negFreqRankOneOp {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (Ω v : H) (FnegK : H →L[ℂ] H) : H →L[ℂ] H :=
  ((innerSL ℂ v).comp FnegK).smulRight Ω

/-- Centered block index on a ring of `Lblocks` blocks corresponding to integer coordinate `x : ℤ`,
returning `some j` when `0 ≤ (Lblocks / 2 : ℤ) + x < Lblocks`. -/
def centerBlockIndex (Lblocks : ℕ) (x : ℤ) : Option (Fin Lblocks) :=
  let idx : ℤ := ((Lblocks / 2 : ℕ) : ℤ) + x
  if h : 0 ≤ idx ∧ idx < (Lblocks : ℤ) then
    some ⟨idx.toNat, by omega⟩
  else
    none

/-- Inner core configurations on `[-r, r]` for `b`-block dimension `D_blk`. -/
abbrev BlockCoreIdx (D_blk r : ℕ) : Type := Fin (2 * r + 1) → Fin D_blk

/-- Outer shell block indices `{z ∈ [-M, M] | |z| > r}` for `r ≤ M`. -/
abbrev BlockShellIdx (r M : ℕ) : Type :=
  {i : Fin (2 * M + 1) // r < ((i.val : ℤ) - (M : ℤ)).natAbs}

/-- Centered integer coordinate `z ∈ [-M, M]` of block index `i : Fin (2 * M + 1)`. -/
def boxPos (M : ℕ) (i : Fin (2 * M + 1)) : ℤ := (i.val : ℤ) - (M : ℤ)

/-- Canonical split equivalence between `[-M, M]` block configurations and `(core [-r, r]) × (shell)`. -/
def boxSplitEquiv (D_blk r M : ℕ) (hrM : r ≤ M) :
    (Fin (2 * M + 1) → Fin D_blk) ≃ BlockCoreIdx D_blk r × (BlockShellIdx r M → Fin D_blk) where
  toFun σ := (fun j => σ ⟨j.val + (M - r), by omega⟩, fun x => σ x.1)
  invFun p i :=
    if h : r < ((i.val : ℤ) - (M : ℤ)).natAbs then p.2 ⟨i, h⟩
    else p.1 ⟨i.val - (M - r), by omega⟩
  left_inv σ := by
    funext i
    have hi := i.isLt
    by_cases h : r < ((i.val : ℤ) - (M : ℤ)).natAbs
    · simp [h]
    · simp only [h, ↓reduceDIte]
      congr 1; apply Fin.ext; dsimp only; omega
  right_inv p := by
    apply Prod.ext
    · funext j
      have hj := j.isLt
      have hnot : ¬ (r < (((j.val + (M - r) : ℕ) : ℤ) - (M : ℤ)).natAbs) := by omega
      simp only [hnot, ↓reduceDIte]
      have hidx : (⟨j.val + (M - r) - (M - r), by omega⟩ : Fin (2 * r + 1)) = j :=
        Fin.ext (by dsimp only; omega)
      rw [hidx]
    · funext x
      simp [x.2]

/-- Single-block defect projection `Q_i = 1 - |vac⟩⟨vac|_i` on the centered box `[-M, M]`. -/
def boxSiteDefectProj {D_blk : ℕ} (vac : Fin D_blk) (M : ℕ) (i : Fin (2 * M + 1)) :
    Matrix (Fin (2 * M + 1) → Fin D_blk) (Fin (2 * M + 1) → Fin D_blk) ℂ :=
  Matrix.of fun σ τ => if σ = τ ∧ σ i ≠ vac then 1 else 0

/-- Exact finite-box vacuum-replacement density matrix on `[-M, M]` retaining the inner core
`[-r, r]` and replacing the outer shell `{|z| > r}` by the product vacuum `vac`. -/
noncomputable def boxVacReplacement {D_blk : ℕ} (vac : Fin D_blk) (r M : ℕ) (hrM : r ≤ M)
    (η : Matrix (Fin (2 * M + 1) → Fin D_blk) (Fin (2 * M + 1) → Fin D_blk) ℂ) :
    Matrix (Fin (2 * M + 1) → Fin D_blk) (Fin (2 * M + 1) → Fin D_blk) ℂ :=
  let e := boxSplitEquiv D_blk r M hrM
  Matrix.reindex e.symm e.symm
    (vacReplacementState (fun _ : BlockShellIdx r M => vac) (Matrix.reindex e e η))

/-- Normal state expectation `φ(A) = ∑' i, w i * ⟪ψ i, A (ψ i)⟫` on `B(H)`. -/
noncomputable def normalStateExpect {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {ι : Type*} (w : ι → ℝ) (ψ : ι → H) (A : H →L[ℂ] H) : ℂ :=
  ∑' i, (w i : ℂ) * @inner ℂ H _ (ψ i) (A (ψ i))

/-- Binary KL divergence `D_KL(p ‖ q)` matching `UkaiFactorizationInput` verbatim. -/
noncomputable def binKL (p q : ℝ) : ℝ :=
  (if p = 0 then 0 else p * Real.log (p / q)) +
  (if p = 1 then 0 else (1 - p) * Real.log ((1 - p) / (1 - q)))

/-- Von Neumann entropy of any Hermitian matrix `ρ` (matching `blockEntropy` on density matrices). -/
noncomputable def vnEntropy {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ : Matrix ι ι ℂ) (hH : ρ.IsHermitian) : ℝ :=
  -∑ i : Fin (Fintype.card ι), hH.eigenvalues₀ i * Real.log (hH.eigenvalues₀ i)

/-- Kronecker product of two matrices `ρ₁ ⊗ₖ ρ₂`. -/
def kronMatrix {ι₁ ι₂ : Type*} (ρ₁ : Matrix ι₁ ι₁ ℂ) (ρ₂ : Matrix ι₂ ι₂ ℂ) :
    Matrix (ι₁ × ι₂) (ι₁ × ι₂) ℂ :=
  fun a b => ρ₁ a.1 b.1 * ρ₂ a.2 b.2

/-- Concatenate three finite spin configurations `(σ₁, mid, σ₂)` into one configuration of length
`w₁ + gap + w₂`. -/
def concatThree {d w₁ gap w₂ : ℕ}
    (σ₁ : Fin w₁ → Fin d) (mid : Fin gap → Fin d) (σ₂ : Fin w₂ → Fin d) :
    Fin (w₁ + gap + w₂) → Fin d :=
  fun k =>
    if h1 : k.val < w₁ then σ₁ ⟨k.val, h1⟩
    else if h2 : k.val < w₁ + gap then mid ⟨k.val - w₁, by omega⟩
    else σ₂ ⟨k.val - (w₁ + gap), by omega⟩

/-- Actual two-interval reduced density matrix of `ω : InfiniteLineState d` on the disjoint pair
`[a₁, a₁ + w₁) ∪ [a₁ + w₁ + gap, a₁ + w₁ + gap + w₂)`. -/
def twoIntervalDensityMatrix {d : ℕ} (ω : InfiniteLineState d)
    (a₁ : ℤ) (w₁ gap w₂ : ℕ) :
    Matrix ((Fin w₁ → Fin d) × (Fin w₂ → Fin d))
           ((Fin w₁ → Fin d) × (Fin w₂ → Fin d)) ℂ :=
  fun σ τ =>
    ∑ mid : Fin gap → Fin d,
      stateDensityMatrix ω a₁ (w₁ + gap + w₂)
        (concatThree σ.1 mid σ.2) (concatThree τ.1 mid τ.2)

/-- Split equivalence reorganizing the two-strip configurations `(Y_N ∩ I_N) × (Y_N \ I_N)`. -/
def stripInOutEquiv (d w : ℕ) :
    ((Fin w → Fin d) × (Fin w → Fin d)) × ((Fin w → Fin d) × (Fin w → Fin d)) ≃
      ((Fin (2 * w) → Fin d) × (Fin (2 * w) → Fin d)) where
  toFun p :=
    (fun k => if hk : k.val < w then p.2.1 ⟨k.val, hk⟩ else p.1.1 ⟨k.val - w, by omega⟩,
     fun k => if hk : k.val < w then p.1.2 ⟨k.val, hk⟩ else p.2.2 ⟨k.val - w, by omega⟩)
  invFun q :=
    ((fun i => q.1 ⟨w + i.val, by omega⟩, fun i => q.2 ⟨i.val, by omega⟩),
     (fun i => q.1 ⟨i.val, by omega⟩, fun i => q.2 ⟨w + i.val, by omega⟩))
  left_inv p := by
    rcases p with ⟨⟨inL, inR⟩, ⟨outL, outR⟩⟩
    ext k
    · have h : ¬ (w + k.val < w) := by omega
      simp [h]
    · simp [k.isLt]
    · simp [k.isLt]
    · have h : ¬ (w + k.val < w) := by omega
      simp [h]
  right_inv q := by
    rcases q with ⟨qL, qR⟩
    refine Prod.ext (funext fun k => ?_) (funext fun k => ?_)
    · dsimp only; split_ifs with hk
      · rfl
      · congr 1; apply Fin.ext; dsimp only; omega
    · dsimp only; split_ifs with hk
      · rfl
      · congr 1; apply Fin.ext; dsimp only; omega

/-- Actual re-indexed density matrix of `ω` on `Y_N = (Y_N ∩ I_N) × (Y_N \ I_N)` for `2 * w < N`. -/
def stripUnionDensity {d : ℕ} (ω : InfiniteLineState d) (w N : ℕ) :
    Matrix (((Fin w → Fin d) × (Fin w → Fin d)) × ((Fin w → Fin d) × (Fin w → Fin d)))
           (((Fin w → Fin d) × (Fin w → Fin d)) × ((Fin w → Fin d) × (Fin w → Fin d))) ℂ :=
  (twoIntervalDensityMatrix ω (1 - (w : ℤ)) (2 * w) (N - 2 * w) (2 * w)).submatrix
    (stripInOutEquiv d w) (stripInOutEquiv d w)

/-- Textbook finite-dimensional quantum information inputs (Watrous, *The Theory of Quantum
Information*, Ch. 5: Thm. 5.24, Eqs. (5.109)–(5.110), Thm. 5.35, natural logarithm). -/
structure QuantumEntropyTextbookInput where
  bipartite_subadditivity :
    ∀ {ι₁ ι₂ : Type} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
      (ρ : Matrix (ι₁ × ι₂) (ι₁ × ι₂) ℂ) (hρ : ρ.PosSemidef) (_htr : Matrix.trace ρ = 1),
      let ρ₁ : Matrix ι₁ ι₁ ℂ := fun a b => ∑ y : ι₂, ρ (a, y) (b, y)
      let ρ₂ : Matrix ι₂ ι₂ ℂ := fun x y => ∑ a : ι₁, ρ (a, x) (a, y)
      ∀ (h₁ : ρ₁.IsHermitian) (h₂ : ρ₂.IsHermitian),
        vnEntropy ρ hρ.isHermitian ≤ vnEntropy ρ₁ h₁ + vnEntropy ρ₂ h₂
  binary_povm_dpi_mutual_info :
    ∀ {ι₁ ι₂ : Type} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
      (ρ : Matrix (ι₁ × ι₂) (ι₁ × ι₂) ℂ) (hρ : ρ.PosSemidef) (_htr : Matrix.trace ρ = 1)
      (E : Matrix (ι₁ × ι₂) (ι₁ × ι₂) ℂ) (_hE0 : E.PosSemidef) (_hE1 : (1 - E).PosSemidef),
      let ρ₁ : Matrix ι₁ ι₁ ℂ := fun a b => ∑ y : ι₂, ρ (a, y) (b, y)
      let ρ₂ : Matrix ι₂ ι₂ ℂ := fun x y => ∑ a : ι₁, ρ (a, x) (a, y)
      let p := (Matrix.trace (ρ * E)).re
      let q := (Matrix.trace (kronMatrix ρ₁ ρ₂ * E)).re
      ∀ (h₁ : ρ₁.IsHermitian) (h₂ : ρ₂.IsHermitian),
        (0 < p → q = 0 → False) ∧
        (p < 1 → q = 1 → False) ∧
        (0 < q → q < 1 →
          binKL p q ≤ vnEntropy ρ₁ h₁ + vnEntropy ρ₂ h₂ - vnEntropy ρ hρ.isHermitian)

/-- The arc of `len` consecutive ring sites starting at `p % n`. -/
def ringArc {n : ℕ} (hn : 0 < n) (p len : ℕ) : Finset (Fin n) :=
  Finset.univ.image (fun j : Fin len => ringSite n hn ⟨p % n, Nat.mod_lt _ hn⟩ j.val)

/-- A general unitary gate on an `n`-site ring of local dimension `dDbl`. -/
structure RingGate (dDbl n : ℕ) where
  start : ℕ
  len : ℕ
  hLen : 1 ≤ len
  hLenLe : len ≤ n
  U : LocalObs dDbl len
  hU_mul_conj : U * Uᴴ = 1
  hU_conj_mul : Uᴴ * U = 1

/-- The site arc of a ring gate. -/
def RingGate.arc {dDbl n : ℕ} (hn : 0 < n) (g : RingGate dDbl n) : Finset (Fin n) :=
  ringArc hn g.start g.len

/-- The embedded unitary matrix of a ring gate. -/
def RingGate.mat {dDbl n : ℕ} (hn : 0 < n) (g : RingGate dDbl n) : LocalObs dDbl n :=
  embedOnRing hn ⟨g.start % n, Nat.mod_lt _ hn⟩ g.U

/-- A layer of pairwise-disjoint unitary gates on an `n`-site ring. -/
structure RingGateLayer (dDbl n : ℕ) (hn : 0 < n) where
  gates : List (RingGate dDbl n)
  hDisjoint : gates.Pairwise (fun g₁ g₂ => Disjoint (g₁.arc hn) (g₂.arc hn))

/-- The product unitary of a `RingGateLayer`. -/
def RingGateLayer.unitary {dDbl n : ℕ} {hn : 0 < n} (L : RingGateLayer dDbl n hn) : LocalObs dDbl n :=
  (L.gates.map (fun g => g.mat hn)).prod

/-- Multi-layer ring circuit unitary (`layers.foldl (fun acc L => L.unitary * acc) 1`). -/
def ringCircuitUnitary {dDbl n : ℕ} {hn : 0 < n} (layers : List (RingGateLayer dDbl n hn)) :
    LocalObs dDbl n :=
  layers.foldl (fun acc L => L.unitary * acc) 1

/-- Two ring gate layers agree on a region `R : Finset (Fin n)` iff their sublists of gates
intersecting `R` are permutations of each other. -/
def RingGateLayer.AgreesOnRegion {dDbl n : ℕ} {hn : 0 < n}
    (L₁ L₂ : RingGateLayer dDbl n hn) (R : Finset (Fin n)) : Prop :=
  (L₁.gates.filter (fun g => decide (¬ Disjoint (g.arc hn) R))).Perm
    (L₂.gates.filter (fun g => decide (¬ Disjoint (g.arc hn) R)))

/-- Explicit list of ring gates obtained by tiling an `UnroundedPeriodicGateLayer` around an
`n`-site ring (`period ∣ n`). -/
def UnroundedPeriodicGateLayer.toRingGates {dDbl period n : ℕ} (hn : 0 < n)
    (hpn : period ∣ n) (layer : UnroundedPeriodicGateLayer dDbl period) : List (RingGate dDbl n) :=
  let hP_le_n : period ≤ n := Nat.le_of_dvd hn hpn
  layer.gates.flatMap (fun g =>
    (List.range (n / period)).map (fun q =>
      { start := q * period + g.start
        len := g.len
        hLen := g.hLen
        hLenLe := le_trans g.hLenLe hP_le_n
        U := g.U
        hU_mul_conj := g.hU_mul_conj
        hU_conj_mul := g.hU_conj_mul }))

/-- Microscopic defect number operator `N_L^{micro}` on `L` sites of local dimension `dDbl`. -/
def microDefectOp {dDbl : ℕ} (hdDbl : 0 < dDbl) (L : ℕ) : LocalObs dDbl L :=
  let z0 : Fin dDbl := ⟨0, hdDbl⟩
  fun σ τ => if σ = τ then ((Finset.univ.filter (fun k : Fin L => σ k ≠ z0)).card : ℂ) else 0

/-- Microscopic rank-1 vacuum projection `|0^L⟩⟨0^L|` on `L` sites of local dimension `dDbl`. -/
def microVacProj {dDbl : ℕ} (hdDbl : 0 < dDbl) (L : ℕ) : LocalObs dDbl L :=
  let vac : Fin L → Fin dDbl := fun _ => ⟨0, hdDbl⟩
  fun σ τ => if σ = vac ∧ τ = vac then 1 else 0

/-- Two-sided exceptional seam strip `[0, seamWidth) ∪ [L - seamWidth, L)` on the doubled ring
`Fin L` (Li–Zou PDF p. 50). -/
def seamStrip (L seamWidth : ℕ) : Finset (Fin L) :=
  Finset.univ.filter (fun k => k.val < seamWidth ∨ L ≤ k.val + seamWidth)

/-! ### Part 2: Narrowed External Input Structures for Sections 2, 3 (Ukai/QIT), and 5 -/

/-- **Section 2 External Inputs (`LiZouSec2ExternalInput`):**
Sources: Li–Zou `arXiv:2611.06528v1` Eqs. (88)–(90), (156); Bratteli–Robinson I Thm. 2.3.16 &
II Prop. 5.3.19 (cf. `arXiv:2610.24154` Lemma A.8 p. 36); Kaplansky density & Reed–Simon I VIII.5;
trace-class completeness of normal states.
Every paper-internal Section 2 deduction (excess energy, blocked (156) pullback preserving `κ`,
`β ∘ α = id` via `limit_left_inverse_of_uniform_bound`, finite-box vacuum-replacement tail bound
`‖η_r - θ ∘ β‖ ≤ 4 √(tail r)` via `shell_vacuum_replacement_diff_le_four_sqrt_sum`, norm-Cauchy
extension to quasi-local observables, `U_gns` cyclic transport, partial trace over copy 2, and
negative-frequency rank-one support exclusion) is PROVED in pure Mathlib in `Proofs/Sec2_*.lean`. -/
structure LiZouSec2ExternalInput (spec : SpinChainSpec) where
  disentangling_normality_data :
    ∀ (b : ℕ) (_hb : 1 ≤ b) (δ : ℝ) (_hδ : 0 < δ),
      (∃ N₀ : ℕ, ∀ (n : ℕ) (hn : 1 ≤ b * n), N₀ ≤ n → δ ≤ ringUntwistedGap spec (b * n) hn) →
      ∀ (ω : InfiniteLineState spec.d) (ψ : ℕ → ℕ) (hψ_pos : ∀ k, 1 ≤ b * ψ k)
        (vSeq : ∀ k, (Fin (b * ψ k) → Fin spec.d) → ℂ),
        StrictMono ψ →
        (∀ k, star (vSeq k) ⬝ᵥ vSeq k = 1 ∧
          ringHamiltonian spec (b * ψ k) (Nat.lt_of_lt_of_le Nat.zero_lt_one (hψ_pos k))
            (OnSiteSymmetry.one spec) *ᵥ vSeq k =
            (ringGroundEnergy spec (b * ψ k) (hψ_pos k) (OnSiteSymmetry.one spec) : ℂ) • vSeq k) →
        IsGroundState spec ω →
        δ ≤ bulkGap spec ω →
        (∀ (m : ℕ) (hm : spec.r ≤ m),
          ∃ (k₀ : ℕ) (off : ℕ → ℕ) (hoff : ∀ k, off k + (m + (2 * m + 1) + m) ≤ b * ψ (k + k₀)),
            let βSeq : ℕ → LocalObs spec.d (m + (2 * m + 1) + m) := fun k =>
              vectorRingMarginal (off k) (hoff k) (vSeq (k + k₀))
            (∀ k, IsDensityMatrix (βSeq k) ∧
              SatisfiesEq14 spec.d spec.r m spec.hr hm spec.p (βSeq k) δ) ∧
            Tendsto βSeq atTop (nhds (stateDensityMatrix ω (-(2 * (m : ℤ))) (m + (2 * m + 1) + m)))) →
        ∃ (H₁ : Type) (_ : NormedAddCommGroup H₁) (_ : InnerProductSpace ℂ H₁) (_ : CompleteSpace H₁)
          (α_idx : Type)
          (Ω : H₁) (π₁ : (a : ℤ) → (m : ℕ) → LocalObs spec.d m → (H₁ →L[ℂ] H₁))
          (FnegK : α_idx → (H₁ →L[ℂ] H₁))
          (smear : α_idx → (H₁ →L[ℂ] H₁) → (H₁ →L[ℂ] H₁)),
          ‖Ω‖ = 1 ∧
          (∀ a m A, ω.eval a m A = inner ℂ Ω (π₁ a m A Ω)) ∧
          (∀ x : H₁, (∀ a : α_idx, FnegK a x = 0) → ∃ c : ℂ, x = c • Ω) ∧
          (∀ (a : α_idx) (v : H₁), smear a (rankOneOp Ω v) = negFreqRankOneOp Ω v (FnegK a)) ∧
          (∀ (a : α_idx) (B : H₁ →L[ℂ] H₁) (BSeq : ℕ → (H₁ →L[ℂ] H₁)) (M : ℝ),
            (∀ k, ‖BSeq k‖ ≤ M) →
            (∀ x : H₁, Tendsto (fun k => BSeq k x) atTop (nhds (B x))) →
            ∃ M' : ℝ, (∀ k, ‖smear a (BSeq k)‖ ≤ M') ∧
              (∀ x : H₁, Tendsto (fun k => smear a (BSeq k) x) atTop (nhds (smear a B x)))) ∧
          (∀ v : H₁,
            ∃ (M : ℝ) (aSeq : ℕ → ℤ) (mSeq : ℕ → ℕ) (ASeq : ∀ k, LocalObs spec.d (mSeq k)),
              (∀ k, ‖π₁ (aSeq k) (mSeq k) (ASeq k)‖ ≤ M) ∧
              (∀ x : H₁, Tendsto (fun k => π₁ (aSeq k) (mSeq k) (ASeq k) x) atTop (nhds (rankOneOp Ω v x)))) ∧
          (∀ (σ : InfiniteLineState spec.d), IsGroundState spec σ →
            ∀ {ι : Type} (w' : ι → ℝ) (ψ' : ι → H₁),
              (∀ p, 0 ≤ w' p) → HasSum (fun p => w' p * ‖ψ' p‖ ^ 2) 1 →
              (∀ a m A, σ.eval a m A = normalEnsembleExpect w' ψ' (π₁ a m A)) →
              ∀ (a : α_idx) (a₀ : ℤ) (m : ℕ) (A : LocalObs spec.d m),
                normalEnsembleExpect w' ψ' (star (smear a (π₁ a₀ m A)) * smear a (π₁ a₀ m A)) = 0) ∧
          ∃ (κ : ℝ) (φ : ℕ → ℕ)
            (T_seq : ∀ k, LocalObs (spec.d * spec.d) (b * ψ (φ k)))
            (E_dbl : Type) (_ : NormedAddCommGroup E_dbl) (_ : CompleteSpace E_dbl)
            (α_seq β_seq : ℕ → E_dbl →+ E_dbl)
            (lift₁_alg : (a : ℤ) → (m : ℕ) → LocalObs spec.d m → E_dbl)
            (embed_blk : ∀ M : ℕ,
              Matrix (Fin (2 * M + 1) → Fin ((spec.d * spec.d) ^ b))
                     (Fin (2 * M + 1) → Fin ((spec.d * spec.d) ^ b)) ℂ → E_dbl)
            (H_vac H_dbl : Type)
            (_ : NormedAddCommGroup H_vac) (_ : InnerProductSpace ℂ H_vac)
            (_ : NormedAddCommGroup H_dbl) (_ : InnerProductSpace ℂ H_dbl)
            (Ω_vac : H_vac) (Ω_dbl : H_dbl)
            (ι₂ : Type)
            (π_vac : E_dbl → (H_vac →L[ℂ] H_vac))
            (π_dbl : E_dbl → (H_dbl →L[ℂ] H_dbl))
            (P : ι₂ → (H_dbl →L[ℂ] H₁))
            (lift₁ : (H₁ →L[ℂ] H₁) → (H_dbl →L[ℂ] H_dbl)),
            0 < κ ∧ StrictMono φ ∧
            (∀ k, (T_seq k)ᴴ * T_seq k = 1) ∧
            (∀ k,
              let L := b * ψ (φ k)
              let hL1 : 1 ≤ L := hψ_pos (φ k)
              let hL0 : 0 < L := Nat.lt_of_lt_of_le Nat.zero_lt_one hL1
              let hdDbl : 0 < spec.d * spec.d :=
                Nat.mul_pos (by have := spec.hd; omega) (by have := spec.hd; omega)
              (T_seq k * (doubledRingHamiltonian spec L hL0 -
                ((2 * ringGroundEnergy spec L hL1 (OnSiteSymmetry.one spec) : ℝ) : ℂ) •
                  (1 : LocalObs (spec.d * spec.d) L)) * (T_seq k)ᴴ -
                (κ : ℂ) • (∑ j : Fin (ψ (φ k)), microBlockDefectProj hdDbl b (ψ (φ k)) j)).PosSemidef) ∧
            (∀ k y, ‖α_seq k y‖ ≤ ‖y‖) ∧
            (∀ k y, ‖β_seq k y‖ ≤ ‖y‖) ∧
            -- Eventual Li–Zou (88) exponential locality + fixed-radius diagonal compactness on finite boxes
            -- (BOTH `α_seq → α` and `β_seq → β` on ALL of `E_dbl` are DERIVED via `cauchy_of_exponential_locality`!):
            (∀ M (X : Matrix (Fin (2 * M + 1) → Fin ((spec.d * spec.d) ^ b))
                             (Fin (2 * M + 1) → Fin ((spec.d * spec.d) ^ b)) ℂ),
              ∃ (E_α : ℕ → ℕ → E_dbl) (C c : ℝ), 0 ≤ C ∧ 0 < c ∧
                (∀ R, ∃ K₀ : ℕ, ∀ k ≥ K₀, ‖α_seq k (embed_blk M X) - E_α R k‖ ≤ C * Real.exp (-c * (R : ℝ))) ∧
                (∀ R, CauchySeq (E_α R))) ∧
            (∀ M (X : Matrix (Fin (2 * M + 1) → Fin ((spec.d * spec.d) ^ b))
                             (Fin (2 * M + 1) → Fin ((spec.d * spec.d) ^ b)) ℂ),
              ∃ (E_β : ℕ → ℕ → E_dbl) (C c : ℝ), 0 ≤ C ∧ 0 < c ∧
                (∀ R, ∃ K₀ : ℕ, ∀ k ≥ K₀, ‖β_seq k (embed_blk M X) - E_β R k‖ ≤ C * Real.exp (-c * (R : ℝ))) ∧
                (∀ R, CauchySeq (E_β R))) ∧
            (∀ y, Tendsto (fun k => β_seq k (α_seq k y)) atTop (nhds y)) ∧
            (∀ y, Tendsto (fun k => α_seq k (β_seq k y)) atTop (nhds y)) ∧
            (∀ y₁ y₂, π_vac (y₁ - y₂) = π_vac y₁ - π_vac y₂) ∧
            (∀ y, ‖π_vac y‖ ≤ ‖y‖) ∧
            (∀ M (X : Matrix (Fin (2 * M + 1) → Fin ((spec.d * spec.d) ^ b))
                             (Fin (2 * M + 1) → Fin ((spec.d * spec.d) ^ b)) ℂ),
              (((‖π_vac (embed_blk M X)‖ ^ 2 : ℝ) : ℂ) • (1 : Matrix _ _ ℂ) - Xᴴ * X).PosSemidef) ∧
            (∀ (r : ℕ) (y : E_dbl) (ε : ℝ), 0 < ε →
              ∃ (M : ℕ), r ≤ M ∧
                ∃ (X : Matrix (Fin (2 * M + 1) → Fin ((spec.d * spec.d) ^ b))
                              (Fin (2 * M + 1) → Fin ((spec.d * spec.d) ^ b)) ℂ),
                  ‖embed_blk M X - y‖ < ε) ∧
            (∀ a m A, π_dbl (lift₁_alg a m A) = lift₁ (π₁ a m A)) ∧
            -- Finite preparation limit of doubled ring ground state `ρ_k(y) = ⟨Ω_vac, π_vac(α_seq k y) Ω_vac⟩ → ⟨Ω_dbl, π_dbl y Ω_dbl⟩`
            -- (proves `⟨Ω_vac, π_vac(α y) Ω_vac⟩ = ⟨Ω_dbl, π_dbl y Ω_dbl⟩` by continuity + `hα_lim`!):
            (∀ y : E_dbl,
              Tendsto (fun k => inner ℂ Ω_vac (π_vac (α_seq k y) Ω_vac)) atTop
                (nhds (inner ℂ Ω_dbl (π_dbl y Ω_dbl)))) ∧
            (∀ v, HasSum (fun m => ‖P m v‖ ^ 2) (‖v‖ ^ 2)) ∧
            (∀ A v, HasSum (fun m => inner ℂ (P m v) (A (P m v))) (inner ℂ v (lift₁ A v))) ∧
            -- Given the DERIVED mutual-inverse limit automorphisms `(α, β)` of `(α_seq, β_seq)`:
            -- (1) Nachtergaele–Sims Thm. 7.1 (7.3) p. 40 cyclic GNS equivalence receiving derived
            --     `Function.Surjective α` and derived vacuum-state equality `⟨Ω_vac, π_vac(α y) Ω_vac⟩ = ⟨Ω_dbl, π_dbl y Ω_dbl⟩`;
            -- (2) rival-state fixed-test convergence & finite-box vacuum replacements:
            (∀ (α β : E_dbl → E_dbl),
              (∀ y, Tendsto (fun k => α_seq k y) atTop (nhds (α y))) →
              (∀ y, Tendsto (fun k => β_seq k y) atTop (nhds (β y))) →
              (Function.Surjective α →
               (∀ y : E_dbl, inner ℂ Ω_vac (π_vac (α y) Ω_vac) = inner ℂ Ω_dbl (π_dbl y Ω_dbl)) →
               ∃ (U_gns : H_vac ≃ₗᵢ[ℂ] H_dbl),
                 U_gns Ω_vac = Ω_dbl ∧
                 (∀ (y : E_dbl) (u : H_vac), U_gns (π_vac (α y) u) = π_dbl y (U_gns u))) ∧
              (∀ (σ : InfiniteLineState spec.d), IsGroundState spec σ →
                let hdDbl : 0 < spec.d * spec.d :=
                  Nat.mul_pos (by have := spec.hd; omega) (by have := spec.hd; omega)
                let vacBlk : Fin ((spec.d * spec.d) ^ b) := ⟨0, pow_pos hdDbl b⟩
                let qActual : ℕ → ℤ → ℝ := fun k x =>
                  match centerBlockIndex (ψ (φ k)) x with
                  | some j =>
                    let a_c : ℤ := -((b * (ψ (φ k) / 2) : ℕ) : ℤ)
                    let V := doubledGroundIsometry (vSeq (φ k))
                    let η_dis := T_seq k * (V * stateDensityMatrix σ a_c (b * ψ (φ k)) * Vᴴ) * (T_seq k)ᴴ
                    (densityEval η_dis (microBlockDefectProj hdDbl b (ψ (φ k)) j)).re
                  | none => 0
                ∃ (θ_seq : ℕ → E_dbl → ℂ) (θ : E_dbl → ℂ)
                  (η_box : ∀ M : ℕ,
                    Matrix (Fin (2 * M + 1) → Fin ((spec.d * spec.d) ^ b))
                           (Fin (2 * M + 1) → Fin ((spec.d * spec.d) ^ b)) ℂ),
                  (∀ k y₁ y₂, ‖θ_seq k y₁ - θ_seq k y₂‖ ≤ ‖y₁ - y₂‖) ∧
                  (∀ y, Tendsto (fun k => θ_seq k y) atTop (nhds (θ y))) ∧
                  (∀ a m A, θ (lift₁_alg a m A) = σ.eval a m A) ∧
                  (∀ M, (η_box M).PosSemidef ∧ Matrix.trace (η_box M) = 1) ∧
                  (∀ M X, θ (β (embed_blk M X)) = Matrix.trace (η_box M * X)) ∧
                  (∀ M (i : Fin (2 * M + 1)),
                    ∃ k₀ : ℕ, ∀ k ≥ k₀,
                      qActual k (boxPos M i) =
                        (θ_seq k (β_seq k (embed_blk M (boxSiteDefectProj vacBlk M i)))).re) ∧
                  (let ηQ : ℤ → ℝ := fun x =>
                    (θ (β (embed_blk x.natAbs
                      (boxSiteDefectProj vacBlk x.natAbs
                        ⟨(x + (x.natAbs : ℤ)).toNat, by omega⟩)))).re
                   Summable ηQ →
                   Tendsto (fun r : ℕ =>
                     4 * Real.sqrt (∑' x : ℤ, if (r : ℤ) < |x| then ηQ x else 0)) atTop (nhds 0) →
                    ∃ (w_seq : ℕ → ℕ → ℝ) (Φ_seq : ℕ → ℕ → H_vac),
                      (∀ r k, 0 ≤ w_seq r k) ∧
                      (∀ r, HasSum (fun k => w_seq r k * ‖Φ_seq r k‖ ^ 2) 1) ∧
                      (∀ (r M : ℕ) (hrM : r ≤ M)
                         (X : Matrix (Fin (2 * M + 1) → Fin ((spec.d * spec.d) ^ b))
                                     (Fin (2 * M + 1) → Fin ((spec.d * spec.d) ^ b)) ℂ),
                        normalEnsembleExpect (w_seq r) (Φ_seq r) (π_vac (embed_blk M X)) =
                          Matrix.trace (boxVacReplacement vacBlk r M hrM (η_box M) * X)) ∧
                      ((∀ ε > 0, ∃ R₀ : ℕ, ∀ r ≥ R₀, ∀ r' ≥ R₀, ∀ y : E_dbl,
                          ‖normalEnsembleExpect (w_seq r) (Φ_seq r) (π_vac y) -
                            normalEnsembleExpect (w_seq r') (Φ_seq r') (π_vac y)‖ ≤ ε * ‖π_vac y‖) →
                        ∃ (w : ℕ → ℝ) (Φ_vac : ℕ → H_vac),
                          (∀ k, 0 ≤ w k) ∧
                          HasSum (fun k => w k * ‖Φ_vac k‖ ^ 2) 1 ∧
                          (∀ y : E_dbl,
                            Tendsto (fun r => normalEnsembleExpect (w_seq r) (Φ_seq r) (π_vac y)) atTop
                              (nhds (normalEnsembleExpect w Φ_vac (π_vac y))))))))

/-- **Section 5 External Inputs (`LiZouSec5ExternalInput`):**
Sources: Li–Zou `arXiv:2611.06528v1` pp. 38, 43, 46, 48–52, 55–56, Thms. V.1 & VI.1,
Eqs. (88)–(90), (156) (`448s`-periodic bulk + `486s` two-sided seam strip).
All Section 5 paper deductions (interior-gate permutation, `AgreesOnRegion`, doubled-ring gap,
seam-free window recovery of `W_m(a₀)`, Eq. (13) compression, Gram–Schmidt algebraic rounding,
and dyadic restart) are PROVED in pure Mathlib in `Proofs/Sec5_*.lean`. -/
structure LiZouSec5ExternalInput (spec : SpinChainSpec) where
  periodic_bulk_disentanglers :
    ∀ (ω : InfiniteLineState spec.d),
      IsGroundState spec ω →
      HasUniqueGroundState spec →
      ∀ (g₁ : ℝ), 0 < g₁ → g₁ < bulkGap spec ω →
        ∀ (N₀ : ℕ), (∀ (n : ℕ) (hn : 1 ≤ n), N₀ ≤ n → g₁ ≤ ringUntwistedGap spec n hn) →
        ∃ (κ C₁ c₁ : ℝ) (q r₀ : ℕ),
          0 < κ ∧ 0 < C₁ ∧ 0 < c₁ ∧ 2 ≤ q ∧ 2 ≤ r₀ ∧
          ∀ (k : ℕ),
            let s := 2 ^ k * r₀
            let m := s ^ 2
            N₀ ≤ s →
            ∃ (circ₀ : UnroundedPeriodicCircuit spec)
              (T_L : LocalObs (spec.d * spec.d) (circ₀.b * (4 * m + 10)))
              (V_layers : List (RingGateLayer (spec.d * spec.d) (circ₀.b * (4 * m + 10))
                (Nat.mul_pos (Nat.lt_of_lt_of_le Nat.zero_lt_one circ₀.hb_pos) (by omega)))),
              let L := circ₀.b * (4 * m + 10)
              let hL : 0 < L := Nat.mul_pos (Nat.lt_of_lt_of_le Nat.zero_lt_one circ₀.hb_pos) (by omega)
              let hL1 : 1 ≤ L := Nat.succ_le_of_lt hL
              let hdDbl : 0 < spec.d * spec.d := Nat.mul_pos (by have := spec.hd; omega) (by have := spec.hd; omega)
              let vac : Fin L → Fin (spec.d * spec.d) := fun _ => ⟨0, hdDbl⟩
              let E_L := ringGroundEnergy spec L hL1 (OnSiteSymmetry.one spec)
              let K_L := T_L * (doubledRingHamiltonian spec L hL - ((2 * E_L : ℝ) : ℂ) • 1) * T_Lᴴ
              let V := ringCircuitUnitary V_layers
              circ₀.period = 448 * s ∧
              circ₀.b = q * (448 * s) ∧
              T_L * T_Lᴴ = 1 ∧ T_Lᴴ * T_L = 1 ∧
              (∀ σ, K_L σ vac = 0) ∧
              (K_L - (κ : ℂ) • microDefectOp hdDbl L).PosSemidef ∧
              V_layers.length = circ₀.layers.length ∧
              (∀ (ℓ : ℕ) (hℓV : ℓ < V_layers.length) (hℓc : ℓ < circ₀.layers.length),
                (∀ g ∈ (V_layers[ℓ]).gates, g.len ≤ circ₀.b) ∧
                (∀ g ∈ ((circ₀.layers[ℓ]).toRingGates hL
                  (dvd_trans circ₀.hb_dvd ⟨4 * m + 10, rfl⟩)), g.len ≤ circ₀.b) ∧
                ((V_layers[ℓ]).gates.filter (fun g => decide (Disjoint (g.arc hL) (seamStrip L (486 * s))))).Perm
                  (((circ₀.layers[ℓ]).toRingGates hL
                    (dvd_trans circ₀.hb_dvd ⟨4 * m + 10, rfl⟩)).filter
                      (fun g => decide (Disjoint (g.arc hL) (seamStrip L (486 * s)))))) ∧
              (∀ z : Fin L,
                let A_z := T_L * embedOnRing hL z (doubledInteraction spec) * T_Lᴴ
                let B_z := V * embedOnRing hL z (doubledInteraction spec) * Vᴴ
                let η := C₁ * Real.exp (-c₁ * (s : ℝ))
                ((η : ℂ) • (1 : LocalObs (spec.d * spec.d) L) - (A_z - B_z)).PosSemidef ∧
                ((η : ℂ) • (1 : LocalObs (spec.d * spec.d) L) + (A_z - B_z)).PosSemidef)

/-- **Section 3 Ukai & QIT External Inputs (`UkaiAndQITExternalInput`):**
Sources: Ukai `arXiv:2407.12324v1` Thm. 3.1 p. 7 & Eq. (13) p. 20; Watrous *Theory of Quantum
Information* Ch. 5 Thm. 5.24, Eqs. (5.109)–(5.110), Thm. 5.35; Nachtergaele–Sims Thm. 8.3
pp. 51–52 Eqs. (8.45)–(8.48).
All Section 3 paper deductions (translation invariance, subadditivity, Hilbert-space Ukai effect
bounds, polynomial-factor absorption, `vnEntropy` Kronecker additivity & continuity, `binKL` lower
bound & continuity, and distant-strip limit) are PROVED in pure Mathlib in `Proofs/Sec3_*.lean`. -/
structure UkaiAndQITExternalInput (spec : SpinChainSpec) where
  qit : QuantumEntropyTextbookInput
  clustering_and_ukai_factorization :
    ∀ (ω : InfiniteLineState spec.d),
      IsGroundState spec ω →
      HasUniqueGroundState spec →
      0 < bulkGap spec ω →
      ∃ (C_u c_u : ℝ), 0 < C_u ∧ 0 < c_u ∧
        (∀ w : ℕ, ∃ (r : ℕ → ℝ), (∀ N, 0 ≤ r N) ∧ Tendsto r atTop (nhds 0) ∧
          ∀ (N : ℕ), 2 * w < N →
            (∀ a b, ‖twoIntervalDensityMatrix ω 1 w (N - 2 * w) w a b -
                kronMatrix (stateDensityMatrix ω 1 w) (stateDensityMatrix ω 1 w) a b‖ ≤ r N) ∧
            (∀ a b, ‖twoIntervalDensityMatrix ω (1 - (w : ℤ)) w N w a b -
                kronMatrix (stateDensityMatrix ω 1 w) (stateDensityMatrix ω 1 w) a b‖ ≤ r N) ∧
            (∀ a b, ‖twoIntervalDensityMatrix ω (1 - (w : ℤ)) (2 * w) (N - 2 * w) (2 * w) a b -
                kronMatrix (stateDensityMatrix ω 1 (2 * w)) (stateDensityMatrix ω 1 (2 * w)) a b‖ ≤ r N)) ∧
        (∀ (ℓ : ℕ), spec.r < ℓ →
          let ε_raw := C_u * ((ℓ : ℝ) + 1) ^ 4 * Real.exp (-c_u * (ℓ : ℝ))
          let w := 3 * ℓ + spec.r
          ∀ (N : ℕ), 2 * w < N →
            ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
              (ι₁ ι₂ : Type)
              (w_ω : ι₁ → ℝ) (ψ_ω : ι₁ → H) (w_σ : ι₂ → ℝ) (ψ_σ : ι₂ → H)
              (L R B P : H →L[ℂ] H)
              (E_Y : Matrix (((Fin w → Fin spec.d) × (Fin w → Fin spec.d)) ×
                             ((Fin w → Fin spec.d) × (Fin w → Fin spec.d)))
                            (((Fin w → Fin spec.d) × (Fin w → Fin spec.d)) ×
                             ((Fin w → Fin spec.d) × (Fin w → Fin spec.d))) ℂ),
              (∀ i, 0 ≤ w_ω i) ∧ Summable (fun i => w_ω i * ‖ψ_ω i‖ ^ 2) ∧
                (∑' i, w_ω i * ‖ψ_ω i‖ ^ 2 = 1) ∧
              (∀ i, 0 ≤ w_σ i) ∧ Summable (fun i => w_σ i * ‖ψ_σ i‖ ^ 2) ∧
                (∑' i, w_σ i * ‖ψ_σ i‖ ^ 2 = 1) ∧
              L * L = L ∧ star L = L ∧ R * R = R ∧ star R = R ∧ L * R = R * L ∧
              ‖B‖ ≤ 1 ∧ P * P = P ∧ star P = P ∧
              normalStateExpect w_ω ψ_ω P = 1 ∧
              (normalStateExpect w_σ ψ_σ P).re = intervalOverlap ω N ∧
              normalStateExpect w_σ ψ_σ L = normalStateExpect w_ω ψ_ω L ∧
              normalStateExpect w_σ ψ_σ R = normalStateExpect w_ω ψ_ω R ∧
              ‖B * L * R - P‖ ≤ ε_raw ∧
              E_Y.PosSemidef ∧ (1 - E_Y).PosSemidef ∧
              (normalStateExpect w_ω ψ_ω (star B * B)).re =
                (Matrix.trace (stripUnionDensity ω w N * E_Y)).re ∧
              (normalStateExpect w_σ ψ_σ (star B * B)).re =
                (Matrix.trace (kronMatrix
                  (twoIntervalDensityMatrix ω 1 w (N - 2 * w) w)
                  (twoIntervalDensityMatrix ω (1 - (w : ℤ)) w N w) * E_Y)).re)

/-! ### Part 3: Shared Pure Definitions for Sections 3 & 7 (Matsui Split & Inserted-Ring GNS) -/

/-- Embed a two-copy observable on `len` sites into `N` sites starting at `off`. -/
def embedTwoCopySub {d len N : ℕ} (off : ℕ) (hoff : off + len ≤ N)
    (Y : TwoCopyObs d len) : TwoCopyObs d N :=
  fun σ τ =>
    if (∀ s : Fin N, (s.val < off ∨ off + len ≤ s.val) → σ.1 s = τ.1 s ∧ σ.2 s = τ.2 s) then
      Y (fun j => σ.1 ⟨off + j.val, by have := j.isLt; omega⟩,
         fun j => σ.2 ⟨off + j.val, by have := j.isLt; omega⟩)
        (fun j => τ.1 ⟨off + j.val, by have := j.isLt; omega⟩,
         fun j => τ.2 ⟨off + j.val, by have := j.isLt; omega⟩)
    else 0

/-- Tensor product of two single-copy local observables `A ⊗ B`. -/
def tensorTwoCopy {d len : ℕ} (A B : LocalObs d len) : TwoCopyObs d len :=
  fun σ τ => A σ.1 τ.1 * B σ.2 τ.2

/-- Single-copy crossing term embedded directly into the fixed window `[- (k+r), k+r]`
(length `2*(k+r) + 1`, midpoint `k + r`). -/
def localEmbedCrossTerm {d r k : ℕ} (hr : 1 ≤ r) (j : Fin (r - 1))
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
          let pos : Fin (2 * (k + r) + 1) := ⟨start + i.val, by have := j.isLt; have := i.isLt; omega⟩
          if copyAt pos.val then σ.2 pos else σ.1 pos)
        (fun i =>
          let pos : Fin (2 * (k + r) + 1) := ⟨start + i.val, by have := j.isLt; have := i.isLt; omega⟩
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

/-- Local two-copy sum Hamiltonian `H12_loc` on `[- (k+r), k+r]` matching `localTwoWindowZ`. -/
def localSumHam (d r k : ℕ) (p : LocalObs d r) : TwoCopyObs d (2 * (k + r) + 1) :=
  let H_loc : LocalObs d (2 * (k + r) + 1) :=
    ∑ t : Fin (2 * k + r), embedSubinterval (t.val + 1) (by have := t.isLt; omega) p
  tensorTwoCopy H_loc 1 + tensorTwoCopy 1 H_loc

/-- Local two-copy crossing perturbation `D_loc` on `[- (k+r), k+r]` matching `localTwoWindowZ`. -/
def localCrossDiff (d r k : ℕ) (hr : 1 ≤ r) (p : LocalObs d r) : TwoCopyObs d (2 * (k + r) + 1) :=
  ∑ j : Fin (r - 1),
    (localEmbedCrossTerm hr j false true p + localEmbedCrossTerm hr j true false p -
     localEmbedCrossTerm hr j false false p - localEmbedCrossTerm hr j true true p)

/-- The explicit ambient pre-Hilbert tensor space `H_AB = H_line ⊗ H_ring`, realized as
`PiLp 2 (fun _ : Fin n → Fin d => H_line)`. -/
abbrev RingInsertAmbient (H_line : Type) (d n : ℕ) : Type :=
  PiLp 2 (fun _ : Fin n → Fin d => H_line)

/-- Single-line GNS ambient pre-Hilbert space `H_line` with domain subspace
`Dom_line : Submodule ℂ H_line` and genuine domain-to-ambient generator `K_line : Dom_line →ₗ[ℂ] H_line`. -/
structure SingleLineGNSDomain (spec : SpinChainSpec) (ω : InfiniteLineState spec.d) where
  H_line : Type
  instNormed : NormedAddCommGroup H_line
  instInner : InnerProductSpace ℂ H_line
  Dom_line : Submodule ℂ H_line
  Ω_line : H_line
  hΩ_dom : Ω_line ∈ Dom_line
  hΩ_norm : ‖Ω_line‖ = 1
  K_line : Dom_line →ₗ[ℂ] H_line
  hK_vac : K_line ⟨Ω_line, hΩ_dom⟩ = 0
  hK_symm : ∀ u v : Dom_line, inner ℂ (u : H_line) (K_line v) = inner ℂ (K_line u) (v : H_line)
  hK_nonneg : ∀ u : Dom_line, 0 ≤ (inner ℂ (u : H_line) (K_line u)).re
  hK_gap : ∀ u : Dom_line, inner ℂ Ω_line (u : H_line) = 0 →
    bulkGap spec ω * ‖(u : H_line)‖ ^ 2 ≤ (inner ℂ (u : H_line) (K_line u)).re
  π_line : ℤ → (len : ℕ) → LocalObs spec.d len →ₗ[ℂ] (H_line →ₗ[ℂ] H_line)
  hπ_dom : ∀ (a : ℤ) (len : ℕ) (A : LocalObs spec.d len) (u : H_line),
    u ∈ Dom_line → π_line a len A u ∈ Dom_line
  hπ_mul : ∀ (a : ℤ) (len : ℕ) (A B : LocalObs spec.d len) (u : H_line),
    π_line a len (A * B) u = π_line a len A (π_line a len B u)
  hπ_one : ∀ (a : ℤ) (len : ℕ) (u : H_line), π_line a len 1 u = u
  hπ_adj : ∀ (a : ℤ) (len : ℕ) (A : LocalObs spec.d len) (u v : H_line),
    inner ℂ u (π_line a len Aᴴ v) = inner ℂ (π_line a len A u) v
  hπ_state : ∀ (a : ℤ) (len : ℕ) (A : LocalObs spec.d len),
    inner ℂ Ω_line (π_line a len A Ω_line) = ω.eval a len A
  hK_comm : ∀ (m : ℕ) (hrm : spec.r ≤ m) (P₀ : LocalObs spec.d (2 * m + 1)) (u : Dom_line),
    let len := m + (2 * m + 1) + m
    let P := shiftEmbed m (2 * m + 1) m P₀
    K_line ⟨π_line (-(2 * (m : ℤ))) len P (u : H_line), hπ_dom _ _ _ _ u.2⟩ -
      π_line (-(2 * (m : ℤ))) len P (K_line u) =
      π_line (-(2 * (m : ℤ))) len
        (meetingHamOnI spec.d spec.r m spec.hr hrm spec.p * P -
         P * meetingHamOnI spec.d spec.r m spec.hr hrm spec.p) (u : H_line)

attribute [instance] SingleLineGNSDomain.instNormed SingleLineGNSDomain.instInner

/-- The explicit domain subspace `Dom_AB = Dom(A) = Dom(B) ⊆ H_line ⊗ H_ring`. -/
def ringInsertDomSubmodule (spec : SpinChainSpec) (ω : InfiniteLineState spec.d)
    (gns : SingleLineGNSDomain spec ω) (n : ℕ) :
    Submodule ℂ (RingInsertAmbient gns.H_line spec.d n) where
  carrier := { f | ∀ σ : Fin n → Fin spec.d, f σ ∈ gns.Dom_line }
  add_mem' := fun hf hg σ => gns.Dom_line.add_mem (hf σ) (hg σ)
  zero_mem' := fun _ => gns.Dom_line.zero_mem
  smul_mem' := fun c _ hf σ => gns.Dom_line.smul_mem c (hf σ)

def ringWin {d len n : ℕ} (hoff : 0 + len ≤ n) (σ : Fin n → Fin d) : Fin len → Fin d :=
  fun j => σ ⟨j.val, by have := j.isLt; omega⟩

def ringUpd {d len n : ℕ} (_hoff : 0 + len ≤ n) (σ : Fin n → Fin d)
    (τ₂ : Fin len → Fin d) : Fin n → Fin d :=
  fun k => if hk : k.val < len then τ₂ ⟨k.val, hk⟩ else σ k

/-- First-copy slice `LocalObs d len` obtained by fixing copy-2 indices `(σ₂, τ₂)` of a `TwoCopyObs d len`. -/
def twoCopySlice1 {d len : ℕ} (Y : TwoCopyObs d len)
    (σ₂ τ₂ : Fin len → Fin d) : LocalObs d len :=
  Matrix.of (fun σ₁ τ₁ => Y (σ₁, σ₂) (τ₁, τ₂))

/-- Explicit forward two-copy `*-representation` `π_fwd` on `RingInsertAmbient gns.H_line spec.d n`. -/
noncomputable def ringInsertFwdRep (spec : SpinChainSpec) (ω : InfiniteLineState spec.d)
    (gns : SingleLineGNSDomain spec ω) (m n : ℕ)
    (hoff : 0 + (m + (2 * m + 1) + m) ≤ n) :
    TwoCopyObs spec.d (m + (2 * m + 1) + m) →ₗ[ℂ]
      (RingInsertAmbient gns.H_line spec.d n →ₗ[ℂ] RingInsertAmbient gns.H_line spec.d n) :=
  let len := m + (2 * m + 1) + m
  { toFun := fun Y =>
      { toFun := fun f =>
          WithLp.toLp 2 (fun σ : Fin n → Fin spec.d =>
            ∑ τ₂ : Fin len → Fin spec.d,
              gns.π_line (-(2 * (m : ℤ))) len (twoCopySlice1 Y (ringWin hoff σ) τ₂)
                (f (ringUpd hoff σ τ₂)))
        map_add' := fun f₁ f₂ => by
          ext σ
          change ∑ τ₂, gns.π_line _ _ _ (f₁ _ + f₂ _) = _
          simp only [map_add, Finset.sum_add_distrib]
          rfl
        map_smul' := fun c f => by
          ext σ
          change ∑ τ₂, gns.π_line _ _ _ (c • f _) = _
          simp only [map_smul, ← Finset.smul_sum]
          rfl }
    map_add' := fun Y₁ Y₂ => by
      ext f σ
      have hadd : ∀ τ₂, twoCopySlice1 (Y₁ + Y₂) (ringWin hoff σ) τ₂ =
          twoCopySlice1 Y₁ (ringWin hoff σ) τ₂ + twoCopySlice1 Y₂ (ringWin hoff σ) τ₂ :=
        fun _ => rfl
      change ∑ τ₂, gns.π_line (-(2 * (m : ℤ))) len (twoCopySlice1 (Y₁ + Y₂) (ringWin hoff σ) τ₂)
          (f (ringUpd hoff σ τ₂)) =
        (∑ τ₂, gns.π_line (-(2 * (m : ℤ))) len (twoCopySlice1 Y₁ (ringWin hoff σ) τ₂)
          (f (ringUpd hoff σ τ₂))) +
        (∑ τ₂, gns.π_line (-(2 * (m : ℤ))) len (twoCopySlice1 Y₂ (ringWin hoff σ) τ₂)
          (f (ringUpd hoff σ τ₂)))
      simp_rw [hadd, map_add, LinearMap.add_apply, Finset.sum_add_distrib]
    map_smul' := fun c Y => by
      ext f σ
      have hsm : ∀ τ₂, twoCopySlice1 (c • Y) (ringWin hoff σ) τ₂ =
          c • twoCopySlice1 Y (ringWin hoff σ) τ₂ :=
        fun _ => rfl
      change ∑ τ₂, gns.π_line (-(2 * (m : ℤ))) len (twoCopySlice1 (c • Y) (ringWin hoff σ) τ₂)
          (f (ringUpd hoff σ τ₂)) =
        c • ∑ τ₂, gns.π_line (-(2 * (m : ℤ))) len (twoCopySlice1 Y (ringWin hoff σ) τ₂)
          (f (ringUpd hoff σ τ₂))
      simp_rw [hsm, map_smul, LinearMap.smul_apply, ← Finset.smul_sum] }

/-- Explicit uncoupled domain-to-ambient operator
`A_op = K_line ⊗ 1 + 1 ⊗ (H_{n,g} - E_{n,g}) : Dom_AB →ₗ[ℂ] H_AB`. -/
noncomputable def ringInsertAOp (spec : SpinChainSpec) (ω : InfiniteLineState spec.d)
    (gns : SingleLineGNSDomain spec ω) (n : ℕ) (hn1 : 1 ≤ n) (g : OnSiteSymmetry spec) :
    ringInsertDomSubmodule spec ω gns n →ₗ[ℂ] RingInsertAmbient gns.H_line spec.d n :=
  let hn0 : 0 < n := Nat.lt_of_lt_of_le Nat.zero_lt_one hn1
  let H_shift := ringHamiltonian spec n hn0 g - (ringGroundEnergy spec n hn1 g : ℂ) • 1
  { toFun := fun f =>
      WithLp.toLp 2 (fun σ : Fin n → Fin spec.d =>
        gns.K_line ⟨f.1 σ, f.2 σ⟩ + ∑ τ : Fin n → Fin spec.d, H_shift σ τ • f.1 τ)
    map_add' := fun f₁ f₂ => by
      ext σ
      have hsub : (⟨(f₁ + f₂).1 σ, (f₁ + f₂).2 σ⟩ : gns.Dom_line) =
          ⟨f₁.1 σ, f₁.2 σ⟩ + ⟨f₂.1 σ, f₂.2 σ⟩ := Subtype.ext rfl
      change gns.K_line ⟨(f₁ + f₂).1 σ, (f₁ + f₂).2 σ⟩ +
          ∑ τ, H_shift σ τ • (f₁.1 τ + f₂.1 τ) = _
      rw [hsub, map_add]
      simp only [smul_add, Finset.sum_add_distrib]
      change _ = (gns.K_line ⟨f₁.1 σ, f₁.2 σ⟩ + ∑ τ, H_shift σ τ • f₁.1 τ) +
        (gns.K_line ⟨f₂.1 σ, f₂.2 σ⟩ + ∑ τ, H_shift σ τ • f₂.1 τ)
      abel
    map_smul' := fun c f => by
      ext σ
      have hsub : (⟨(c • f).1 σ, (c • f).2 σ⟩ : gns.Dom_line) = c • ⟨f.1 σ, f.2 σ⟩ :=
        Subtype.ext rfl
      change gns.K_line ⟨(c • f).1 σ, (c • f).2 σ⟩ + ∑ τ, H_shift σ τ • (c • f.1 τ) = _
      rw [hsub, map_smul]
      simp only [smul_comm _ c, ← Finset.smul_sum, ← smul_add]
      rfl }

/-- Explicit local crossing perturbation `D_op = π_fwd (twoWindowCrossDiff)` on `H_AB`. -/
noncomputable def ringInsertDOp (spec : SpinChainSpec) (ω : InfiniteLineState spec.d)
    (gns : SingleLineGNSDomain spec ω) (m n : ℕ) (hrm : spec.r < m)
    (hoff : 0 + (m + (2 * m + 1) + m) ≤ n) :
    RingInsertAmbient gns.H_line spec.d n →ₗ[ℂ] RingInsertAmbient gns.H_line spec.d n :=
  ringInsertFwdRep spec ω gns m n hoff (twoWindowCrossDiff spec.d spec.r m spec.hr (le_of_lt hrm) spec.p)

/-- Explicit inserted-ring domain-to-ambient operator `B_op = A_op + D_op : Dom_AB →ₗ[ℂ] H_AB`. -/
noncomputable def ringInsertBOp (spec : SpinChainSpec) (ω : InfiniteLineState spec.d)
    (gns : SingleLineGNSDomain spec ω) (m n : ℕ) (hrm : spec.r < m) (hn1 : 1 ≤ n)
    (hoff : 0 + (m + (2 * m + 1) + m) ≤ n) (g : OnSiteSymmetry spec) :
    ringInsertDomSubmodule spec ω gns n →ₗ[ℂ] RingInsertAmbient gns.H_line spec.d n :=
  ringInsertAOp spec ω gns n hn1 g +
    (ringInsertDOp spec ω gns m n hrm hoff).comp (ringInsertDomSubmodule spec ω gns n).subtype

/-- **Stone's Theorem Generator Characterization of a Strongly Continuous Unitary Group:**
Packages a strongly continuous 1-parameter unitary group `V : ℝ → (H →L[ℂ] H)` together with its
domain-to-ambient self-adjoint generator `(Dom, G)` characterized by orbit differentiability at
`t = 0` (`+i` convention: FAU `rep14.pdf` p. 117 Def. 6.2.1 & Thm. 6.2.5; Scrinzi Lecture 3 p. 2
Thm. 1(2) Eq. (3) with `t ↦ -t`). -/
structure StoneUnitaryGroup (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (Dom : Submodule ℂ H) (G : Dom →ₗ[ℂ] H) where
  V : ℝ → (H →L[ℂ] H)
  hV_zero : ∀ u : H, V 0 u = u
  hV_add : ∀ (t s : ℝ) (u : H), V (t + s) u = V t (V s u)
  hV_iso : ∀ (t : ℝ) (u : H), ‖V t u‖ = ‖u‖
  hV_cont : ∀ u : H, Continuous (fun t : ℝ => V t u)
  hstone_iff : ∀ u : H, u ∈ Dom ↔ ∃ w : H, HasDerivAt (fun t : ℝ => V t u) (Complex.I • w) 0
  hstone_val : ∀ u : Dom, HasDerivAt (fun t : ℝ => V t u.1) (Complex.I • G u) 0

/-- Explicit site-relabeling bijection `ℤ ≃ ℤ ⊕ Fin n` splicing an `n`-site ring (cut at `2 * m`)
into the infinite line `ℤ` at `0`. -/
def insertSiteEquiv (m n : ℕ) (hbound : 2 * m ≤ n) : ℤ ≃ ℤ ⊕ Fin n where
  toFun x :=
    if h0 : x < 0 then Sum.inl x
    else if h1 : x < ((n - 2 * m : ℕ) : ℤ) then
      Sum.inr ⟨2 * m + x.toNat, by omega⟩
    else if h2 : x < (n : ℤ) then
      Sum.inr ⟨x.toNat - (n - 2 * m), by omega⟩
    else Sum.inl (x - (n : ℤ))
  invFun s :=
    match s with
    | Sum.inl y => if y < 0 then y else y + (n : ℤ)
    | Sum.inr k =>
        if 2 * m ≤ k.val then ((k.val - 2 * m : ℕ) : ℤ)
        else (((n - 2 * m) + k.val : ℕ) : ℤ)
  left_inv x := by
    dsimp only
    split_ifs with h0 h1 h2
    · simp [h0]
    · have hk : 2 * m ≤ 2 * m + x.toNat := Nat.le_add_right _ _
      simp only [hk, ↓reduceIte]; omega
    · have hk : ¬ (2 * m ≤ x.toNat - (n - 2 * m)) := by omega
      simp only [hk, ↓reduceIte]; omega
    · have hy : ¬ (x - (n : ℤ) < 0) := by omega
      simp only [hy, ↓reduceIte]; omega
  right_inv s := by
    cases s with
    | inl y =>
      dsimp only
      by_cases hy : y < 0
      · simp [hy]
      · simp only [hy, ↓reduceIte]
        have h0 : ¬ (y + (n : ℤ) < 0) := by omega
        have h1 : ¬ (y + (n : ℤ) < ((n - 2 * m : ℕ) : ℤ)) := by omega
        have h2 : ¬ (y + (n : ℤ) < (n : ℤ)) := by omega
        simp [h0, h1, h2]
    | inr k =>
      dsimp only
      by_cases hk : 2 * m ≤ k.val
      · simp only [hk, ↓reduceIte]
        have h0 : ¬ (((k.val - 2 * m : ℕ) : ℤ) < 0) := by omega
        have h1 : ((k.val - 2 * m : ℕ) : ℤ) < ((n - 2 * m : ℕ) : ℤ) := by have := k.isLt; omega
        simp only [h0, h1, ↓reduceDIte, Sum.inr.injEq]
        apply Fin.ext; dsimp only; omega
      · simp only [hk, ↓reduceIte]
        have h0 : ¬ ((((n - 2 * m) + k.val : ℕ) : ℤ) < 0) := by omega
        have h1 : ¬ ((((n - 2 * m) + k.val : ℕ) : ℤ) < ((n - 2 * m : ℕ) : ℤ)) := by omega
        have h2 : (((n - 2 * m) + k.val : ℕ) : ℤ) < (n : ℤ) := by omega
        simp only [h0, h1, h2, ↓reduceDIte, Sum.inr.injEq]
        apply Fin.ext; dsimp only; omega

/-- Global `g`-twist indicator on the relabeled line `ℤ`: `true` iff `x ≥ n - 2 * m`. -/
def insertSiteTwist (m n : ℕ) (x : ℤ) : Bool :=
  decide (((n - 2 * m : ℕ) : ℤ) ≤ x)

/-- Unitary conjugation of a bounded operator `A : H₁ →L[ℂ] H₁` by `U : H₁ ≃ₗᵢ[ℂ] H₂`. -/
def conjCLM {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    (U : H₁ ≃ₗᵢ[ℂ] H₂) (A : H₁ →L[ℂ] H₁) : H₂ →L[ℂ] H₂ :=
  U.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (A.comp U.symm.toContinuousLinearEquiv.toContinuousLinearMap)

/-- Exponential `exp(A)` of a bounded operator `A : H →L[ℂ] H` on a complete complex Hilbert space. -/
noncomputable def opExp {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (A : H →L[ℂ] H) : H →L[ℂ] H :=
  NormedSpace.exp A

/-- Lift any bounded line operator `T : gns.H_line →L[ℂ] gns.H_line` to `T ⊗ 1` on
`RingInsertAmbient gns.H_line spec.d n`. -/
noncomputable def liftLineCLM (spec : SpinChainSpec) (ω : InfiniteLineState spec.d)
    (gns : SingleLineGNSDomain spec ω) (n : ℕ) (T : gns.H_line →L[ℂ] gns.H_line) :
    RingInsertAmbient gns.H_line spec.d n →L[ℂ] RingInsertAmbient gns.H_line spec.d n :=
  LinearMap.mkContinuous
    { toFun := fun f => WithLp.toLp 2 (fun σ : Fin n → Fin spec.d => T (f σ))
      map_add' := fun f₁ f₂ => by ext σ; exact map_add T (f₁ σ) (f₂ σ)
      map_smul' := fun c f => by ext σ; exact map_smul T c (f σ) }
    ‖T‖ (fun f => by
      rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
      have hle : ∑ σ, ‖T (f σ)‖ ^ 2 ≤ ‖T‖ ^ 2 * ∑ σ, ‖f σ‖ ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum (fun σ _ => ?_)
        have h1 := T.le_opNorm (f σ)
        have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
        simpa only [mul_pow] using h2
      calc Real.sqrt (∑ σ, ‖T (f σ)‖ ^ 2)
          ≤ Real.sqrt (‖T‖ ^ 2 * ∑ σ, ‖f σ‖ ^ 2) := Real.sqrt_le_sqrt hle
        _ = ‖T‖ * Real.sqrt (∑ σ, ‖f σ‖ ^ 2) := by
              rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)])

/-- Lift any finite ring matrix `M : LocalObs spec.d n` to `1 ⊗ M` on
`RingInsertAmbient gns.H_line spec.d n`. -/
noncomputable def liftRingCLM (spec : SpinChainSpec) (ω : InfiniteLineState spec.d)
    (gns : SingleLineGNSDomain spec ω) (n : ℕ) (M : LocalObs spec.d n) :
    RingInsertAmbient gns.H_line spec.d n →L[ℂ] RingInsertAmbient gns.H_line spec.d n :=
  let C : ℝ := ∑ σ : Fin n → Fin spec.d, ∑ τ : Fin n → Fin spec.d, ‖M σ τ‖
  LinearMap.mkContinuous
    { toFun := fun f => WithLp.toLp 2 (fun σ : Fin n → Fin spec.d => ∑ τ, M σ τ • f τ)
      map_add' := fun f₁ f₂ => by
        ext σ; change ∑ τ, M σ τ • (f₁ τ + f₂ τ) = _
        simp only [smul_add, Finset.sum_add_distrib]; rfl
      map_smul' := fun c f => by
        ext σ; change ∑ τ, M σ τ • (c • f τ) = _
        simp only [smul_comm _ c, ← Finset.smul_sum]; rfl }
    C (fun f => by
      have hcoord : ∀ σ : Fin n → Fin spec.d,
          ‖∑ τ, M σ τ • f τ‖ ≤ (∑ τ, ‖M σ τ‖) * ‖f‖ := fun σ => by
        calc ‖∑ τ, M σ τ • f τ‖
            ≤ ∑ τ, ‖M σ τ • f τ‖ := norm_sum_le _ _
          _ = ∑ τ, ‖M σ τ‖ * ‖f τ‖ := Finset.sum_congr rfl (fun τ _ => norm_smul _ _)
          _ ≤ ∑ τ, ‖M σ τ‖ * ‖f‖ := Finset.sum_le_sum (fun τ _ =>
                mul_le_mul_of_nonneg_left (PiLp.norm_apply_le f τ) (norm_nonneg _))
          _ = (∑ τ, ‖M σ τ‖) * ‖f‖ := (Finset.sum_mul _ _ _).symm
      rw [PiLp.norm_eq_of_L2]
      have hsq : ∑ σ, ‖∑ τ, M σ τ • f τ‖ ^ 2 ≤ (C * ‖f‖) ^ 2 := by
        have h1 : ∑ σ, ‖∑ τ, M σ τ • f τ‖ ^ 2 ≤ ∑ σ, ((∑ τ, ‖M σ τ‖) * ‖f‖) ^ 2 :=
          Finset.sum_le_sum (fun σ _ => pow_le_pow_left₀ (norm_nonneg _) (hcoord σ) 2)
        have h2 : ∑ σ, ((∑ τ, ‖M σ τ‖) * ‖f‖) ^ 2 ≤ (∑ σ, (∑ τ, ‖M σ τ‖) * ‖f‖) ^ 2 :=
          Finset.sum_sq_le_sq_sum_of_nonneg (fun σ _ =>
            mul_nonneg (Finset.sum_nonneg (fun _ _ => norm_nonneg _)) (norm_nonneg _))
        have h3 : ∑ σ, (∑ τ, ‖M σ τ‖) * ‖f‖ = C * ‖f‖ := (Finset.sum_mul _ _ _).symm
        exact le_trans h1 (h3 ▸ h2)
      have hC_nn : 0 ≤ C := Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => norm_nonneg _))
      calc Real.sqrt (∑ σ, ‖∑ τ, M σ τ • f τ‖ ^ 2)
          ≤ Real.sqrt ((C * ‖f‖) ^ 2) := Real.sqrt_le_sqrt hsq
        _ = C * ‖f‖ := Real.sqrt_sq (mul_nonneg hC_nn (norm_nonneg f)))

/-- Lift any two-copy local observable `Y : TwoCopyObs spec.d len` via `ringInsertFwdRep` to a
bounded operator on `RingInsertAmbient gns.H_line spec.d n`. -/
noncomputable def liftFwdCLM (spec : SpinChainSpec) (ω : InfiniteLineState spec.d)
    (gns : SingleLineGNSDomain spec ω) (m n : ℕ)
    (hoff : 0 + (m + (2 * m + 1) + m) ≤ n)
    (π_line_clm : ∀ (_ : ℤ) (len : ℕ), LocalObs spec.d len →ₗ[ℂ] (gns.H_line →L[ℂ] gns.H_line))
    (Y : TwoCopyObs spec.d (m + (2 * m + 1) + m)) :
    RingInsertAmbient gns.H_line spec.d n →L[ℂ] RingInsertAmbient gns.H_line spec.d n :=
  let len := m + (2 * m + 1) + m
  let M : ℝ := ∑ σ₂ : Fin len → Fin spec.d, ∑ τ₂ : Fin len → Fin spec.d,
    ‖π_line_clm (-(2 * (m : ℤ))) len (twoCopySlice1 Y σ₂ τ₂)‖
  LinearMap.mkContinuous
    { toFun := fun f =>
        WithLp.toLp 2 (fun σ : Fin n → Fin spec.d =>
          ∑ τ₂ : Fin len → Fin spec.d,
            π_line_clm (-(2 * (m : ℤ))) len (twoCopySlice1 Y (ringWin hoff σ) τ₂)
              (f (ringUpd hoff σ τ₂)))
      map_add' := fun f₁ f₂ => by
        ext σ; change ∑ τ₂, π_line_clm _ _ _ (f₁ _ + f₂ _) = _
        simp only [map_add, Finset.sum_add_distrib]; rfl
      map_smul' := fun c f => by
        ext σ; change ∑ τ₂, π_line_clm _ _ _ (c • f _) = _
        simp only [map_smul, ← Finset.smul_sum]; rfl }
    (Fintype.card (Fin n → Fin spec.d) * M) (fun f => by
      have hcoord : ∀ σ : Fin n → Fin spec.d,
          ‖∑ τ₂ : Fin len → Fin spec.d,
            π_line_clm (-(2 * (m : ℤ))) len (twoCopySlice1 Y (ringWin hoff σ) τ₂)
              (f (ringUpd hoff σ τ₂))‖ ≤ M * ‖f‖ := fun σ => by
        have h1 : ‖∑ τ₂, π_line_clm (-(2 * (m : ℤ))) len (twoCopySlice1 Y (ringWin hoff σ) τ₂)
            (f (ringUpd hoff σ τ₂))‖ ≤
            (∑ τ₂, ‖π_line_clm (-(2 * (m : ℤ))) len (twoCopySlice1 Y (ringWin hoff σ) τ₂)‖) * ‖f‖ := by
          calc ‖∑ τ₂, π_line_clm (-(2 * (m : ℤ))) len (twoCopySlice1 Y (ringWin hoff σ) τ₂)
                (f (ringUpd hoff σ τ₂))‖
              ≤ ∑ τ₂, ‖π_line_clm (-(2 * (m : ℤ))) len (twoCopySlice1 Y (ringWin hoff σ) τ₂)
                  (f (ringUpd hoff σ τ₂))‖ := norm_sum_le _ _
            _ ≤ ∑ τ₂, ‖π_line_clm (-(2 * (m : ℤ))) len (twoCopySlice1 Y (ringWin hoff σ) τ₂)‖ * ‖f‖ :=
                Finset.sum_le_sum (fun τ₂ _ => le_trans (ContinuousLinearMap.le_opNorm _ _)
                  (mul_le_mul_of_nonneg_left (PiLp.norm_apply_le f _) (norm_nonneg _)))
            _ = _ := (Finset.sum_mul _ _ _).symm
        have h2 : ∑ τ₂, ‖π_line_clm (-(2 * (m : ℤ))) len (twoCopySlice1 Y (ringWin hoff σ) τ₂)‖ ≤ M :=
          Finset.single_le_sum (f := fun σ₂ => ∑ τ₂, ‖π_line_clm (-(2 * (m : ℤ))) len (twoCopySlice1 Y σ₂ τ₂)‖)
            (fun _ _ => Finset.sum_nonneg (fun _ _ => norm_nonneg _)) (Finset.mem_univ (ringWin hoff σ))
        exact le_trans h1 (mul_le_mul_of_nonneg_right h2 (norm_nonneg f))
      rw [PiLp.norm_eq_of_L2]
      have hM_nn : 0 ≤ M := Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => norm_nonneg _))
      have hsq : ∑ σ : Fin n → Fin spec.d,
          ‖∑ τ₂ : Fin len → Fin spec.d,
            π_line_clm (-(2 * (m : ℤ))) len (twoCopySlice1 Y (ringWin hoff σ) τ₂)
              (f (ringUpd hoff σ τ₂))‖ ^ 2 ≤
          ((Fintype.card (Fin n → Fin spec.d) : ℝ) * M * ‖f‖) ^ 2 := by
        calc ∑ σ : Fin n → Fin spec.d,
              ‖∑ τ₂, π_line_clm (-(2 * (m : ℤ))) len (twoCopySlice1 Y (ringWin hoff σ) τ₂)
                (f (ringUpd hoff σ τ₂))‖ ^ 2
            ≤ ∑ _σ : Fin n → Fin spec.d, (M * ‖f‖) ^ 2 :=
              Finset.sum_le_sum (fun σ _ => pow_le_pow_left₀ (norm_nonneg _) (hcoord σ) 2)
          _ = (Fintype.card (Fin n → Fin spec.d) : ℝ) * (M * ‖f‖) ^ 2 := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          _ ≤ ((Fintype.card (Fin n → Fin spec.d) : ℝ) ^ 2) * (M * ‖f‖) ^ 2 := by
              have hcard1 : (1 : ℝ) ≤ (Fintype.card (Fin n → Fin spec.d) : ℝ) := by
                have hpos : 0 < Fintype.card (Fin n → Fin spec.d) := by
                  have hd : 0 < spec.d := by have := spec.hd; omega
                  have : Nonempty (Fin spec.d) := ⟨⟨0, hd⟩⟩
                  exact Fintype.card_pos
                exact_mod_cast hpos
              exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
          _ = ((Fintype.card (Fin n → Fin spec.d) : ℝ) * M * ‖f‖) ^ 2 := by ring
      calc Real.sqrt _ ≤ Real.sqrt (((Fintype.card (Fin n → Fin spec.d) : ℝ) * M * ‖f‖) ^ 2) :=
            Real.sqrt_le_sqrt hsq
        _ = (Fintype.card (Fin n → Fin spec.d) : ℝ) * M * ‖f‖ :=
            Real.sqrt_sq (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hM_nn) (norm_nonneg f)))

/-- Explicit single-site operator on `RingInsertAmbient gns.H_line spec.d n = H_line ⊗ H_ring`. -/
noncomputable def siteOpAB (spec : SpinChainSpec) (ω : InfiniteLineState spec.d)
    (gns : SingleLineGNSDomain spec ω) (n : ℕ) (hn0 : 0 < n)
    (π_line_clm : ∀ (_ : ℤ) (len : ℕ), LocalObs spec.d len →ₗ[ℂ] (gns.H_line →L[ℂ] gns.H_line))
    (s : ℤ ⊕ Fin n) (A : LocalObs spec.d 1) :
    RingInsertAmbient gns.H_line spec.d n →L[ℂ] RingInsertAmbient gns.H_line spec.d n :=
  match s with
  | Sum.inl y => liftLineCLM spec ω gns n (π_line_clm y 1 A)
  | Sum.inr k => liftRingCLM spec ω gns n (embedOnRing hn0 k A)

/-- Explicit finite-volume cut-and-sewn source Hamiltonian `H_B_source L` on `[-L, L] ⊕ Fin n`. -/
noncomputable def H_B_source (spec : SpinChainSpec) (ω : InfiniteLineState spec.d)
    (gns : SingleLineGNSDomain spec ω)
    (π_line_clm : ∀ (_ : ℤ) (len : ℕ), LocalObs spec.d len →ₗ[ℂ] (gns.H_line →L[ℂ] gns.H_line))
    (m n : ℕ) (hrm : spec.r < m) (hn1 : 1 ≤ n) (hn : 16 * (m + 1) ^ 2 ≤ n)
    (g : OnSiteSymmetry spec) (L : ℕ) :
    RingInsertAmbient gns.H_line spec.d n →L[ℂ] RingInsertAmbient gns.H_line spec.d n :=
  let hn0 : 0 < n := Nat.lt_of_lt_of_le Nat.zero_lt_one hn1
  let hoff : 0 + (m + (2 * m + 1) + m) ≤ n := by nlinarith
  (∑ y ∈ Finset.Icc (-(L : ℤ)) ((L : ℤ) - ((spec.r - 1 : ℕ) : ℤ)),
    liftLineCLM spec ω gns n (π_line_clm y spec.r spec.p)) +
  liftRingCLM spec ω gns n
    (ringHamiltonian spec n hn0 g - (ringGroundEnergy spec n hn1 g : ℂ) • 1) +
  liftFwdCLM spec ω gns m n hoff π_line_clm
    (twoWindowCrossDiff spec.d spec.r m spec.hr (le_of_lt hrm) spec.p)

/-- Explicit finite-volume target line Hamiltonian `H_line_target L` on `[-L, n + L]`. -/
noncomputable def H_line_target (spec : SpinChainSpec) (ω : InfiniteLineState spec.d)
    (gns : SingleLineGNSDomain spec ω)
    (π_line_clm : ∀ (_ : ℤ) (len : ℕ), LocalObs spec.d len →ₗ[ℂ] (gns.H_line →L[ℂ] gns.H_line))
    (n L : ℕ) : gns.H_line →L[ℂ] gns.H_line :=
  ∑ x ∈ Finset.Icc (-(L : ℤ)) (((n + L : ℕ) : ℤ) - ((spec.r - 1 : ℕ) : ℤ)),
    π_line_clm x spec.r spec.p

/-- **Two-Copy Swap Finite-Volume Data (`MatsuiTwoCopyFiniteVolData`):**
Sources: Matsui `arXiv:1109.5778v1` Cor. 1.6 p. 5; Nachtergaele–Sims Thm. 5.3 p. 30 (5.32) &
p. 44 after (7.38); Pillet *Quantum Dynamical Systems* §4.8 pp. 61–62 (45)–(48); FAU `rep14.pdf`
p. 117 Def. 6.2.1 & Thm. 6.2.5 / Scrinzi Lecture 3 p. 2 Thm. 1(2) Eq. (3).
ZERO `hS_dyn`, ZERO `hS_dom`, ZERO `c_shift`, ZERO `hconj` assumed — all derived in `Proofs/Sec7_DynamicsDerivation.lean`. -/
structure MatsuiTwoCopyFiniteVolData (spec : SpinChainSpec) (ω : InfiniteLineState spec.d) where
  H₂ : Type
  instNormed : NormedAddCommGroup H₂
  instInner : InnerProductSpace ℂ H₂
  instComplete : CompleteSpace H₂
  Dom₂ : Submodule ℂ H₂
  Φ : H₂
  hΦ_dom : Φ ∈ Dom₂
  hΦ_norm : ‖Φ‖ = 1
  K₂ : Dom₂ →ₗ[ℂ] H₂
  hK₂_vac : K₂ ⟨Φ, hΦ_dom⟩ = 0
  π₂ : ∀ K : ℕ, TwoCopyObs spec.d (2 * K + 1) →ₗ[ℂ] (H₂ →L[ℂ] H₂)
  hπ₂_dom : ∀ (K : ℕ) (Y : TwoCopyObs spec.d (2 * K + 1)) (u : H₂), u ∈ Dom₂ → π₂ K Y u ∈ Dom₂
  hπ₂_mul : ∀ (K : ℕ) (A B : TwoCopyObs spec.d (2 * K + 1)) (u : H₂),
    π₂ K (A * B) u = π₂ K A (π₂ K B u)
  hπ₂_adj : ∀ (K : ℕ) (A : TwoCopyObs spec.d (2 * K + 1)) (u v : H₂),
    inner ℂ u (π₂ K Aᴴ v) = inner ℂ (π₂ K A u) v
  hπ₂_sub : ∀ (K₁ K₂ : ℕ) (h : K₁ ≤ K₂) (Y : TwoCopyObs spec.d (2 * K₁ + 1)) (u : H₂),
    π₂ K₂ (embedTwoCopySub (K₂ - K₁) (by omega) Y) u = π₂ K₁ Y u
  hπ₂_state : ∀ (K : ℕ) (Y : TwoCopyObs spec.d (2 * K + 1)),
    inner ℂ Φ (π₂ K Y Φ) =
      twoCopyEval (tensorTwoCopy (stateDensityMatrix ω (-(K : ℤ)) (2 * K + 1))
                                 (stateDensityMatrix ω (-(K : ℤ)) (2 * K + 1))) Y
  hK₂_comm : ∀ (k : ℕ) (X : TwoCopyObs spec.d (2 * k + 1)) (u : Dom₂),
    let K_z := k + spec.r
    let X_loc := embedTwoCopySub spec.r (by omega : spec.r + (2 * k + 1) ≤ 2 * K_z + 1) X
    let H12 := localSumHam spec.d spec.r k spec.p
    K₂ ⟨π₂ K_z X_loc (u : H₂), hπ₂_dom K_z X_loc u.1 u.2⟩ - π₂ K_z X_loc (K₂ u) =
      π₂ K_z (H12 * X_loc - X_loc * H12) (u : H₂)
  hcore : ∀ (v : Dom₂) (ε : ℝ), 0 < ε →
    ∃ (k : ℕ) (X : TwoCopyObs spec.d (2 * k + 1)),
      let K_z := k + spec.r
      let X_loc := embedTwoCopySub spec.r (by omega : spec.r + (2 * k + 1) ≤ 2 * K_z + 1) X
      ‖π₂ K_z X_loc Φ - (v : H₂)‖ < ε ∧
      ‖K₂ (⟨π₂ K_z X_loc Φ, hπ₂_dom K_z X_loc Φ hΦ_dom⟩ - v)‖ < ε
  sgK₂ : StoneUnitaryGroup H₂ Dom₂ K₂
  sgK₂D : StoneUnitaryGroup H₂ Dom₂
    (K₂ + (π₂ (0 + spec.r) (localCrossDiff spec.d spec.r 0 spec.hr spec.p)).toLinearMap.comp Dom₂.subtype)
  S : H₂ ≃ₗᵢ[ℂ] H₂
  hS_inv : ∀ u : H₂, S (S u) = u
  hS_rep : ∀ (K : ℕ) (Y : TwoCopyObs spec.d (2 * K + 1)) (u : H₂),
    S (π₂ K Y (S u)) = π₂ K (localSwapRightHalf spec.d K * Y * localSwapRightHalf spec.d K) u
  hfin_dyn_K₂ : ∀ (t : ℝ) (K : ℕ) (Y : TwoCopyObs spec.d (2 * K + 1)) (u : H₂),
    Tendsto (fun k : ℕ =>
      let Hk := π₂ (k + spec.r) (localSumHam spec.d spec.r k spec.p)
      opExp ((Complex.I * (t : ℂ)) • Hk)
        (π₂ K Y (opExp ((-(Complex.I * (t : ℂ))) • Hk) u)))
      atTop (nhds (sgK₂.V t (π₂ K Y (sgK₂.V (-t) u))))
  hfin_dyn_K₂D : ∀ (t : ℝ) (K : ℕ) (Y : TwoCopyObs spec.d (2 * K + 1)) (u : H₂),
    Tendsto (fun k : ℕ =>
      let Hk := π₂ (k + spec.r) (localSumHam spec.d spec.r k spec.p + localCrossDiff spec.d spec.r k spec.hr spec.p)
      opExp ((Complex.I * (t : ℂ)) • Hk)
        (π₂ K Y (opExp ((-(Complex.I * (t : ℂ))) • Hk) u)))
      atTop (nhds (sgK₂D.V t (π₂ K Y (sgK₂D.V (-t) u))))
  hschur₂ : ∀ T : H₂ →L[ℂ] H₂,
    (∀ (K : ℕ) (Y : TwoCopyObs spec.d (2 * K + 1)) (u : H₂), T (π₂ K Y u) = π₂ K Y (T u)) →
    ∃ c : ℂ, ∀ u : H₂, T u = c • u

attribute [instance] MatsuiTwoCopyFiniteVolData.instNormed MatsuiTwoCopyFiniteVolData.instInner
  MatsuiTwoCopyFiniteVolData.instComplete

/-- **Constructive Matsui Ring-Insertion Finite-Volume Data (`MatsuiRingInsertionConstructiveData`):**
ZERO free `ι_AB`/`π_AB`/`relabel`/`H_B_fin`, ZERO assumed `hU_Hfin`, ZERO assumed `hU_dyn`,
ZERO assumed `hU_dom`, ZERO assumed `b`/`hU_gen`, ZERO assumed `hU_left`/`hU_right` — all derived
in pure Mathlib in `Proofs/Sec7_DynamicsDerivation.lean` & `Proofs/Sec7_ThresholdLowerBridge.lean`. -/
structure MatsuiRingInsertionConstructiveData (spec : SpinChainSpec) (ω : InfiniteLineState spec.d)
    (gns : SingleLineGNSDomain spec ω) [CompleteSpace gns.H_line]
    (sgLine : StoneUnitaryGroup gns.H_line gns.Dom_line gns.K_line)
    (π_line_clm : ∀ (_ : ℤ) (len : ℕ), LocalObs spec.d len →ₗ[ℂ] (gns.H_line →L[ℂ] gns.H_line))
    (m n : ℕ) (hrm : spec.r < m) (hn1 : 1 ≤ n) (hn : 16 * (m + 1) ^ 2 ≤ n)
    (g : OnSiteSymmetry spec) where
  sgB : StoneUnitaryGroup (RingInsertAmbient gns.H_line spec.d n)
    (ringInsertDomSubmodule spec ω gns n)
    (ringInsertBOp spec ω gns m n hrm hn1 (by nlinarith) g)
  U : RingInsertAmbient gns.H_line spec.d n ≃ₗᵢ[ℂ] gns.H_line
  hU_site : ∀ (x : ℤ) (A : LocalObs spec.d 1) (v : gns.H_line),
    let hn0 : 0 < n := Nat.lt_of_lt_of_le Nat.zero_lt_one hn1
    let hbound : 2 * m ≤ n := by nlinarith
    let rotA : LocalObs spec.d 1 :=
      if insertSiteTwist m n x then
        (tensorPowerMatrix 1 g.U)ᴴ * A * tensorPowerMatrix 1 g.U
      else A
    U (siteOpAB spec ω gns n hn0 π_line_clm (insertSiteEquiv m n hbound x) A (U.symm v)) =
      π_line_clm x 1 rotA v
  hfin_dyn_B : ∀ (t : ℝ) (s : ℤ ⊕ Fin n) (A : LocalObs spec.d 1)
      (u : RingInsertAmbient gns.H_line spec.d n),
    let hn0 : 0 < n := Nat.lt_of_lt_of_le Nat.zero_lt_one hn1
    Tendsto (fun L : ℕ =>
      let HL := H_B_source spec ω gns π_line_clm m n hrm hn1 hn g L
      opExp ((Complex.I * (t : ℂ)) • HL)
        (siteOpAB spec ω gns n hn0 π_line_clm s A
          (opExp ((-(Complex.I * (t : ℂ))) • HL) u)))
      atTop (nhds (sgB.V t (siteOpAB spec ω gns n hn0 π_line_clm s A (sgB.V (-t) u))))
  hfin_dyn_line : ∀ (t : ℝ) (x : ℤ) (A : LocalObs spec.d 1) (v : gns.H_line),
    Tendsto (fun L : ℕ =>
      let HL := H_line_target spec ω gns π_line_clm n L
      opExp ((Complex.I * (t : ℂ)) • HL)
        (π_line_clm x 1 A (opExp ((-(Complex.I * (t : ℂ))) • HL) v)))
      atTop (nhds (sgLine.V t (π_line_clm x 1 A (sgLine.V (-t) v))))

/-- **Unified Constructive Finite-Volume Shared §3 + §7 Input Bundle (ONE Shared `gns`!):**
Sources: Matsui `arXiv:1109.5778v1` Cor. 1.6 p. 5; Nachtergaele–Sims prose after (7.32), p. 44
after (7.38), & Thm. 5.3 p. 30 (5.32); Pillet *Quantum Dynamical Systems* §4.8 pp. 61–62 (45)–(48);
FAU `rep14.pdf` p. 117 Def. 6.2.1 & Thm. 6.2.5 / Scrinzi Lecture 3 p. 2 Thm. 1(2) Eq. (3);
Reed–Simon I Thm. VIII.5 (`hK_spec_dist` on the very same `gns` instance). -/
structure MatsuiSharedConstructiveFiniteVolInput (spec : SpinChainSpec) where
  ground_state_face :
    ∀ (ω ω₁ ω₂ : InfiniteLineState spec.d),
      IsGroundState spec ω →
      ∀ t : ℝ, 0 < t → t < 1 →
      (∀ (a : ℤ) (m : ℕ) (A : LocalObs spec.d m),
        ω.eval a m A = (t : ℂ) * ω₁.eval a m A + ((1 - t : ℝ) : ℂ) * ω₂.eval a m A) →
      IsGroundState spec ω₁ ∧ IsGroundState spec ω₂
  two_copy_finite_vol :
    ∀ (ω : InfiniteLineState spec.d),
      IsGroundState spec ω → HasUniqueGroundState spec → IsPureLineState ω →
      0 < bulkGap spec ω →
      Nonempty (MatsuiTwoCopyFiniteVolData spec ω)
  shared_gns_constructive :
    ∀ (ω : InfiniteLineState spec.d),
      IsGroundState spec ω → HasUniqueGroundState spec → IsPureLineState ω →
      0 < bulkGap spec ω →
      ∃ (gns : SingleLineGNSDomain spec ω) (_ : CompleteSpace gns.H_line)
        (sgLine : StoneUnitaryGroup gns.H_line gns.Dom_line gns.K_line)
        (π_line_clm : ∀ (_ : ℤ) (len : ℕ), LocalObs spec.d len →ₗ[ℂ] (gns.H_line →L[ℂ] gns.H_line)),
        (∀ a len P v, π_line_clm a len P v = gns.π_line a len P v) ∧
        (∀ (a : ℤ) (len off r' : ℕ) (hoff : off + r' ≤ len) (A : LocalObs spec.d r') (v : gns.H_line),
          π_line_clm a len (embedSubinterval off hoff A) v = π_line_clm (a + (off : ℤ)) r' A v) ∧
        (∀ T : gns.H_line →L[ℂ] gns.H_line,
          (∀ (x : ℤ) (A : LocalObs spec.d 1) (v : gns.H_line),
            T (π_line_clm x 1 A v) = π_line_clm x 1 A (T v)) →
          ∃ c : ℂ, ∀ v : gns.H_line, T v = c • v) ∧
        (∀ (lam : ℝ) (u : gns.Dom_line),
          Metric.infDist lam (gnsSpectrum spec ω) * ‖(u : gns.H_line)‖ ≤
            ‖gns.K_line u - (lam : ℂ) • (u : gns.H_line)‖) ∧
        ∀ (m : ℕ) (hrm : spec.r < m) (n : ℕ) (hn1 : 1 ≤ n) (hn : 16 * (m + 1) ^ 2 ≤ n)
          (g : OnSiteSymmetry spec),
          Nonempty (MatsuiRingInsertionConstructiveData spec ω gns sgLine π_line_clm m n hrm hn1 hn g)

/-- **Section 7 Narrowed Constructive Finite-Volume Input Bundle (`Sec7ExternalInputs`):**
Identical to `MatsuiSharedConstructiveFiniteVolInput` without the §3-only `hK_spec_dist` clause. -/
structure Sec7ExternalInputs (spec : SpinChainSpec) where
  ground_state_face :
    ∀ (ω ω₁ ω₂ : InfiniteLineState spec.d),
      IsGroundState spec ω →
      ∀ t : ℝ, 0 < t → t < 1 →
      (∀ (a : ℤ) (m : ℕ) (A : LocalObs spec.d m),
        ω.eval a m A = (t : ℂ) * ω₁.eval a m A + ((1 - t : ℝ) : ℂ) * ω₂.eval a m A) →
      IsGroundState spec ω₁ ∧ IsGroundState spec ω₂
  two_copy_finite_vol :
    ∀ (ω : InfiniteLineState spec.d),
      IsGroundState spec ω → HasUniqueGroundState spec → IsPureLineState ω →
      0 < bulkGap spec ω →
      Nonempty (MatsuiTwoCopyFiniteVolData spec ω)
  ring_insertion_constructive :
    ∀ (ω : InfiniteLineState spec.d),
      IsGroundState spec ω → HasUniqueGroundState spec → IsPureLineState ω →
      0 < bulkGap spec ω →
      ∃ (gns : SingleLineGNSDomain spec ω) (_ : CompleteSpace gns.H_line)
        (sgLine : StoneUnitaryGroup gns.H_line gns.Dom_line gns.K_line)
        (π_line_clm : ∀ (_ : ℤ) (len : ℕ), LocalObs spec.d len →ₗ[ℂ] (gns.H_line →L[ℂ] gns.H_line)),
        (∀ a len P v, π_line_clm a len P v = gns.π_line a len P v) ∧
        (∀ (a : ℤ) (len off r' : ℕ) (hoff : off + r' ≤ len) (A : LocalObs spec.d r') (v : gns.H_line),
          π_line_clm a len (embedSubinterval off hoff A) v = π_line_clm (a + (off : ℤ)) r' A v) ∧
        (∀ T : gns.H_line →L[ℂ] gns.H_line,
          (∀ (x : ℤ) (A : LocalObs spec.d 1) (v : gns.H_line),
            T (π_line_clm x 1 A v) = π_line_clm x 1 A (T v)) →
          ∃ c : ℂ, ∀ v : gns.H_line, T v = c • v) ∧
        ∀ (m : ℕ) (hrm : spec.r < m) (n : ℕ) (hn1 : 1 ≤ n) (hn : 16 * (m + 1) ^ 2 ≤ n)
          (g : OnSiteSymmetry spec),
          Nonempty (MatsuiRingInsertionConstructiveData spec ω gns sgLine π_line_clm m n hrm hn1 hn g)

/-- **Combined External Physics & Operator-Algebraic Inputs for `app_1_chain_background_inputs`:**
Bundles the four source-cited outside-theorem interfaces for Sections 2, 3 (Ukai/QIT), 3/7
(Matsui split & GNS on ONE shared `gns` instance), and 5. -/
structure ExternalPhysicsInputs (spec : SpinChainSpec) where
  sec2 : LiZouSec2ExternalInput spec
  sec5 : LiZouSec5ExternalInput spec
  sec3_ukai : UkaiAndQITExternalInput spec
  matsui : MatsuiSharedConstructiveFiniteVolInput spec

end UniqueGroundState1DSpectralGap
