-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import UniqueGroundState1DSpectralGap.Defs.RingGap
public import UniqueGroundState1DSpectralGap.Paper.Definitions
public import Mathlib.Computability.Partrec
public import Mathlib.Data.Nat.Pairing
public import Mathlib.Data.Rat.Cast.Defs
public import Mathlib.RingTheory.Algebraic.Basic

@[expose] public section

namespace UniqueGroundState1DSpectralGap

open scoped BigOperators Matrix ComplexOrder

/-! ## Pure arithmetic helper lemmas (keeping signatures tactic-free) -/

theorem block_dim_ge_two {d b : ℕ} (hd : 2 ≤ d) (hb : 1 ≤ b) : 2 ≤ (d * d) ^ b := by
  have h2 : 2 ≤ d * d := by nlinarith
  exact le_trans h2 (Nat.le_self_pow (Nat.ne_of_gt (Nat.lt_of_lt_of_le Nat.zero_lt_one hb)) _)

theorem card_block_ring_ge_two {D L : ℕ} (hD : 2 ≤ D) (hL : 3 ≤ L) :
    2 ≤ Fintype.card (Fin L → Fin D) := by
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  exact le_trans hD (Nat.le_self_pow (Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.succ_pos 2) hL)) _)

theorem card_block_ring_sub_two_lt {D L : ℕ} (hD : 2 ≤ D) (hL : 3 ≤ L) :
    Fintype.card (Fin L → Fin D) - 2 < Fintype.card (Fin L → Fin D) :=
  Nat.sub_lt (Nat.lt_of_lt_of_le (Nat.succ_pos 1) (card_block_ring_ge_two hD hL)) (Nat.succ_pos 1)

theorem card_block_ring_sub_one_lt {D L : ℕ} (hD : 2 ≤ D) (hL : 3 ≤ L) :
    Fintype.card (Fin L → Fin D) - 1 < Fintype.card (Fin L → Fin D) :=
  Nat.sub_lt (Nat.lt_of_lt_of_le (Nat.succ_pos 1) (card_block_ring_ge_two hD hL)) Nat.zero_lt_one

theorem three_le_of_window_ring {m L : ℕ} (hm : 2 ≤ m) (hL : m + 1 < L) : 3 ≤ L := by
  omega

/-! ## Section 4: Explicit spectral-flow constants and arbitrary-site ring stability setup -/

/-- The auxiliary constant `B(M, h) = 10^12 (1 + 24/h) (1 + 1152(M+1)/h)^8` from Section 4. -/
noncomputable def flowConstB (M h : ℝ) : ℝ :=
  (10 : ℝ) ^ 12 * (1 + 24 / h) * (1 + 1152 * (M + 1) / h) ^ 8

/-! ## Section 5: Purely finite algebraic periodic circuit & window certificate (`WindowCertificate`) -/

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

/-! ## Section 6 & 7: Finite-query rational entry names, RCF syntax, and uniform algorithms -/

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
  let i0 : Fin 2 := ⟨0, Nat.zero_lt_two⟩
  let i1 : Fin 2 := ⟨1, Nat.one_lt_two⟩
  let s0 : Fin 3 := ⟨0, Nat.zero_lt_succ 2⟩
  let s1 : Fin 3 := ⟨1, Nat.succ_lt_succ Nat.zero_lt_two⟩
  let s2 : Fin 3 := ⟨2, Nat.lt_succ_self 2⟩
  let diagZ : ℤ :=
    if σ = τ then
      (if σ i0 = s0 then 1 else if σ i0 = s2 then -1 else 0) *
      (if σ i1 = s0 then 1 else if σ i1 = s2 then -1 else 0)
    else 0
  let flipXY : ℤ :=
    if (σ i0 = s0 ∧ τ i0 = s1 ∧ σ i1 = s1 ∧ τ i1 = s0) ∨
       (σ i0 = s1 ∧ τ i0 = s0 ∧ σ i1 = s0 ∧ τ i1 = s1) ∨
       (σ i0 = s0 ∧ τ i0 = s1 ∧ σ i1 = s2 ∧ τ i1 = s1) ∨
       (σ i0 = s1 ∧ τ i0 = s0 ∧ σ i1 = s1 ∧ τ i1 = s2) ∨
       (σ i0 = s1 ∧ τ i0 = s2 ∧ σ i1 = s1 ∧ τ i1 = s0) ∨
       (σ i0 = s2 ∧ τ i0 = s1 ∧ σ i1 = s0 ∧ τ i1 = s1) ∨
       (σ i0 = s1 ∧ τ i0 = s2 ∧ σ i1 = s2 ∧ τ i1 = s1) ∨
       (σ i0 = s2 ∧ τ i0 = s1 ∧ σ i1 = s1 ∧ τ i1 = s2)
    then 1 else 0
  diagZ + flipXY

/-- Certified rational entry name for `spinOneHeisenberg` (exact integer entries). -/
def spinOneHeisenbergName : EntryName 3 2 where
  box := fun _ σ τ => RatComplexBox.ofInt (spinOneHeisenbergIntEntry σ τ)
  width_re := fun m σ τ => by simp [RatComplexBox.ofInt]
  width_im := fun m σ τ => by simp [RatComplexBox.ofInt]

/-- A sound and complete Boolean truth decider for `RCFFormula` syntax trees in `ℝ` with any free
variables evaluated at `0` (Tarski–Seidenberg quantifier elimination provides a sufficient
construction, though this raw structure requires only the Boolean decision function and
`sound_complete`; effective execution additionally requires `IsComputableRCFDecider`). -/
structure RCFDecider where
  decide : RCFFormula → Bool
  sound_complete : ∀ φ : RCFFormula, decide φ = true ↔ φ.Holds (fun _ => 0)

/-- Finite-query syntax encoders translating finite rational entry box tables into `RCFFormula`
syntax trees for Sections 5–7 (fixed uniformly before quantifying over any spin chain or entry
name; raw type imposes neither closedness nor computability — see `IsComputableRCFEncoders`). -/
structure RCFEncoders where
  encodeLower : (d r : ℕ) → FiniteBoxTable d r → ℚ → ℕ → RCFFormula
  encodeUpper : (d r : ℕ) → FiniteBoxTable d r → ℚ → ℕ → RCFFormula
  encodeThresholdUpper : (d r : ℕ) → FiniteBoxTable d r → ℚ → ℕ → Option (ℕ × RCFFormula)
  encodeThresholdLower : (d r : ℕ) → FiniteBoxTable d r → ℚ → ℚ → ℕ → Option (ℕ × RCFFormula)

/-- Effectiveness predicate (`Mathlib.Computability.Computable`) for an `RCFDecider`:
`rcf.decide` is realized by a computable (`Partrec`) function on formula codes. -/
def IsComputableRCFDecider (rcf : RCFDecider) : Prop :=
  ∃ f : ℕ → Bool, Computable f ∧ ∀ φ : RCFFormula, rcf.decide φ = f (codeRCFFormula φ)

/-- Effectiveness predicate (`Mathlib.Computability.Computable`) for `RCFEncoders`:
all four finite-query encoders are realized by computable (`Partrec`) functions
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

structure UniformAlgorithms where
  /-- Raw stage-`t` lower test taking a single `FiniteBoxTable d r`, rational `h`, and stage `t`. -/
  lowerTest : (d r : ℕ) → FiniteBoxTable d r → ℚ → ℕ → Bool
  /-- Raw stage-`m` upper test taking a single `FiniteBoxTable d r`, rational `u`, and stage `m`. -/
  upperTest : (d r : ℕ) → FiniteBoxTable d r → ℚ → ℕ → Bool
  /-- Raw stage-`t` upper ring-cutoff test taking a single `FiniteBoxTable d r`, rational `u`, and stage `t`. -/
  thresholdUpperTest : (d r : ℕ) → FiniteBoxTable d r → ℚ → ℕ → Option ℕ
  /-- Raw stage-`t` lower ring-cutoff test taking a single `FiniteBoxTable d r`, rationals `(l, q)`, and stage `t`. -/
  thresholdLowerTest : (d r : ℕ) → FiniteBoxTable d r → ℚ → ℚ → ℕ → Option ℕ

/-- The single uniform finite-query algorithmic suite constructed once from `(enc, rcf)` before
quantifying over any spin chain `spec` or valid entry name `name` (effective when paired with
computable `enc`, computable `rcf`, and a computable `name`). -/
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

/-- Stage-`t` dovetailed acceptance test over `posRatEnum 0 .. t` using `alg.lowerAcceptedBy`
(at a fixed stage `t`, searches `i, s ≤ t`; eventual acceptance `∃ t, existsCertStep ... t = true`
iff `∃ h > 0, HasFiniteCertificate spec h` holds when `alg = buildUniformAlgorithms enc rcf`,
`NamesInteraction spec name`, and `UniformRCFRealization.lower_iff`). -/
def UniformAlgorithms.existsCertStep (alg : UniformAlgorithms)
    (d r : ℕ) (name : EntryName d r) (t : ℕ) : Bool :=
  (List.range (t + 1)).any (fun i =>
    alg.lowerAcceptedBy d r name (posRatEnum i) t)

/-- Returns the maximum of 0 and candidates from `posRatEnum` with indices up to the given stage.
Candidates must pass `UniformAlgorithms.lowerAcceptedBy` at that stage.
The result never decreases as the stage increases. -/
def UniformAlgorithms.runningLower (alg : UniformAlgorithms)
    (d r : ℕ) (name : EntryName d r) (t : ℕ) : ℚ :=
  (List.range (t + 1)).foldl (fun acc i =>
    let h := posRatEnum i
    if alg.lowerAcceptedBy d r name h t then max acc h else acc) (0 : ℚ)

/-- Stage-`t` running maximum of the rational values `posRatEnum i` (`i ≤ t`) accepted by
`alg.lowerAcceptedBy` (stages `s ≤ t`) strictly below `alg.runningLower` (returning `0` if no
smaller accepted positive candidate exists, including when `runningLower` itself is `0`). As for
`runningLower`, lower-bound validity relative to `bulkGap spec ω` (for `IsGroundState spec ω`) is
not enforced by `UniformAlgorithms` alone; the linked acceptance semantics and certificate
soundness suffice for the submitted proof. -/
def UniformAlgorithms.runningSubLower (alg : UniformAlgorithms)
    (d r : ℕ) (name : EntryName d r) (t : ℕ) : ℚ :=
  let q := alg.runningLower d r name t
  (List.range (t + 1)).foldl (fun acc i =>
    let h := posRatEnum i
    if alg.lowerAcceptedBy d r name h t && decide (h < q) then max acc h else acc) (0 : ℚ)

/-- Stage-`t` running minimum of the rational values `posRatEnum i` (`i ≤ t`) accepted by
`alg.upperAcceptedBy` (stages `s ≤ t`), or `none` if none are accepted yet. Soundness as certified
strict upper bounds on `bulkGap spec ω` is not enforced by `UniformAlgorithms` alone; for the
submitted soundness proof, `alg = buildUniformAlgorithms enc rcf`, `NamesInteraction`,
`UniformRCFRealization.upper_sound`, and `IsGroundState spec ω` suffice (while `runningUpper`
itself depends only on `alg.upperAcceptedBy`). -/
def UniformAlgorithms.runningUpper (alg : UniformAlgorithms)
    (d r : ℕ) (name : EntryName d r) (t : ℕ) : Option ℚ :=
  (List.range (t + 1)).foldl (fun acc i =>
    let u := posRatEnum i
    if alg.upperAcceptedBy d r name u t then
      match acc with
      | none => some u
      | some a => some (min a u)
    else acc) none

/-- Uses `UniformAlgorithms.runningLower` and `UniformAlgorithms.runningUpper` at the given stage.
Returns their midpoint if an upper value exists and the width is less than the tolerance.
Otherwise returns no value. -/
def UniformAlgorithms.computeGapStep (alg : UniformAlgorithms)
    (d r : ℕ) (name : EntryName d r) (δ : ℚ) (t : ℕ) : Option ℚ :=
  let l := alg.runningLower d r name t
  match alg.runningUpper d r name t with
  | none => none
  | some u => if u - l < δ then some ((l + u) / 2) else none

/-- Stage-`s` bracket selection from `alg.runningLower`, `alg.runningSubLower`, and
`alg.runningUpper` for tolerance `δ`: checks `u < δ` first (returning `some (0, 0, u)`), and
otherwise returns `some (l₁, q, u)` when `0 < l₁ < q` and `u - l₁ < δ` (for the submitted proof,
the soundness hypotheses of `Sec7_Rate` suffice for semantic certification of returned brackets
relative to `bulkGap`; `bracketAt` itself tests rational inequalities alone). -/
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

/-- Freeze the first eligible bracket `(l₁, q, u)` found at or before stage `t`.
Once found at minimal stage `s₀`, this bracket stays fixed for all `t ≥ s₀`, preventing
cutoff searches from chasing a moving bracket. -/
def UniformAlgorithms.firstFrozenBracket (alg : UniformAlgorithms)
    (d r : ℕ) (name : EntryName d r) (δ : ℚ) (t : ℕ) : Option (ℚ × ℚ × ℚ) :=
  (List.range (t + 1)).findSome? (alg.bracketAt d r name δ)

/-- Stage-`t` search on raw `thresholdUpperTest` / `thresholdLowerTest` over `s ≤ t` for the
frozen bracket `alg.firstFrozenBracket d r name δ t`: when `l₁ = 0` it searches only
`thresholdUpperTest`; when `l₁ ≠ 0` it searches both `thresholdUpperTest` and `thresholdLowerTest`
and, when both searches succeed, returns `some (max (16 * (m₁ + 1) ^ 2) (16 * (m₂ + 1) ^ 2))`
(otherwise `none`). -/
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
