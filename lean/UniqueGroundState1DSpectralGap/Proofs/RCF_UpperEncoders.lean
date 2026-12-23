-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import UniqueGroundState1DSpectralGap.Proofs.Eq14_Compactness
public import UniqueGroundState1DSpectralGap.Proofs.RCF_Core

@[expose] public section

namespace UniqueGroundState1DSpectralGap

open scoped BigOperators Matrix ComplexOrder
open Filter Topology

/-! ## The computable encoders of the upper tests

This file defines two primitive recursive encoders of formulas, `encodeUpperCode` and `encodeThresholdUpperCode`.
The formula says that no `pHat ∈ boxes` and `α` satisfy
`(pHat.IsHermitian ∧ IsDensityMatrix α ∧ SatisfiesEq14 d r m hr hrm pHat α u)`
(returning `cFalse` / `none` when `m ≤ r ∨ u ≤ 0 ∨ d < 2 ∨ r = 0`; the Boolean decision
is performed separately by `RCFDecider.decide` in `buildUniformAlgorithms`).
This file proves (given a correct `rcf : RCFDecider` and a valid
name, with completeness also needing a unique ground state and `bulkGap spec ω < u`):
- `primrec_encodeUpperCode` & `primrec_encodeThresholdUpperCode` (code computability)
- `canonical_upper_sound`/`complete` & `canonical_threshold_upper_sound`/`complete`. -/

/-! ### Part 1: Rational positivity check & base-`d` subinterval arithmetic -/

/-- Decidable (`Primrec`) check that a `codeRat q` represents a strictly positive rational `q > 0`.
Since Mathlib encodes `Int` via `0 ↦ 0`, `(n+1 : ℤ) ↦ 2*(n+1)` (even nonzero), `-(n+1 : ℤ) ↦ 2*n+1` (odd),
`q > 0 ↔ num > 0 ↔ (encode q.num) % 2 = 0 ∧ encode q.num ≠ 0 ∧ q.den ≠ 0`. -/
def isPosRatCodeBool (qCode : ℕ) : Bool :=
  let p := Nat.unpair qCode
  decide (p.1 % 2 = 0) && decide (p.1 ≠ 0) && decide (p.2 ≠ 0)

theorem isPosRatCodeBool_codeRat (q : ℚ) : isPosRatCodeBool (codeRat q) = decide (0 < q) := by
  unfold isPosRatCodeBool codeRat
  rw [Nat.unpair_pair]
  have hden : q.den ≠ 0 := q.den_ne_zero
  simp only [hden, ne_eq, not_false_eq_true, decide_true, Bool.and_true]
  cases hnum : q.num with
  | ofNat n =>
    cases n with
    | zero =>
      have hq0 : q = 0 := Rat.num_eq_zero.mp hnum
      subst hq0
      have henc0 : Encodable.encode (0 : ℤ) = 0 := rfl
      simp [henc0]
    | succ k =>
      have hqpos : 0 < q := Rat.num_pos.mp (by rw [hnum]; exact Int.natCast_pos.mpr (Nat.succ_pos k))
      have henc : Encodable.encode (Int.ofNat (k + 1)) = 2 * (k + 1) := rfl
      rw [henc, decide_eq_true_eq.mpr hqpos]
      have hm : (2 * (k + 1)) % 2 = 0 := by omega
      have hne : 2 * (k + 1) ≠ 0 := by omega
      simp [hm, hne]
  | negSucc k =>
    have hqneg : ¬ (0 < q) := by
      intro hpos
      have := Rat.num_pos.mpr hpos
      rw [hnum] at this
      exact absurd this (by omega)
    have henc : Encodable.encode (Int.negSucc k) = 2 * k + 1 := rfl
    rw [henc, decide_eq_false hqneg]
    have hm : (2 * k + 1) % 2 ≠ 0 := by omega
    simp [hm]

theorem primrec_isPosRatCodeBool : Primrec isPosRatCodeBool := by
  have h1 : Primrec (fun n : ℕ => decide ((Nat.unpair n).1 % 2 = 0)) :=
    (Primrec.eq.comp (Primrec.nat_mod.comp (Primrec.fst.comp Primrec.unpair) (Primrec.const 2))
      (Primrec.const 0)).decide
  have h2 : Primrec (fun n : ℕ => decide ((Nat.unpair n).1 ≠ 0)) :=
    ((Primrec.eq.comp (Primrec.fst.comp Primrec.unpair) (Primrec.const 0)).not).decide
  have h3 : Primrec (fun n : ℕ => decide ((Nat.unpair n).2 ≠ 0)) :=
    ((Primrec.eq.comp (Primrec.snd.comp Primrec.unpair) (Primrec.const 0)).not).decide
  exact Primrec.and.comp (Primrec.and.comp h1 h2) h3

/-- Exact digit-extraction identity linking `finFunctionFinEquiv` to base-`d` `div`/`mod` arithmetic. -/
theorem finFunctionFinEquiv_outside_eq_iff {d len off r : ℕ} (hd : 0 < d) (hoff : off + r ≤ len)
    (a b : Fin (d ^ len)) :
    (∀ k : Fin len, (k.val < off ∨ off + r ≤ k.val) →
      finFunctionFinEquiv.symm a k = finFunctionFinEquiv.symm b k) ↔
    (a.val % d ^ off = b.val % d ^ off ∧ a.val / d ^ (off + r) = b.val / d ^ (off + r)) := by
  have hdig : ∀ (x : ℕ) (k : ℕ), x < d ^ len →
      (x % d ^ off = ∑ i : Fin off, ((x / d ^ i.val) % d) * d ^ i.val) ∧
      (x / d ^ (off + r) = ∑ i : Fin (len - (off + r)), ((x / d ^ (off + r + i.val)) % d) * d ^ i.val) := by
    intro x _ hx
    have hrep : ∀ (n m : ℕ), m < d ^ n →
        m = ∑ i : Fin n, ((m / d ^ i.val) % d) * d ^ i.val := by
      intro n
      induction n with
      | zero => intro m hm; simp at hm; simp [hm]
      | succ n ih =>
        intro m hm
        rw [Fin.sum_univ_succ]
        simp only [Fin.val_zero, pow_zero, Nat.div_one, mul_one, Fin.val_succ, pow_succ']
        have hlt : m / d < d ^ n := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hm)
        have hstep := ih (m / d) hlt
        have hmul : ∑ i : Fin n, (m / (d * d ^ i.val) % d) * (d * d ^ i.val) =
            d * ∑ i : Fin n, ((m / d) / d ^ i.val % d) * d ^ i.val := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun i _ => ?_)
          rw [Nat.div_div_eq_div_mul]; ring
        rw [hmul, ← hstep, add_comm]
        exact (Nat.div_add_mod m d).symm
    constructor
    · have hlt : x % d ^ off < d ^ off := Nat.mod_lt _ (Nat.pow_pos hd)
      have h1 := hrep off (x % d ^ off) hlt
      rw [h1]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      have hdiv_mod : (x % d ^ off) / d ^ i.val % d = (x / d ^ i.val) % d := by
        have hpow : d ^ off = d ^ i.val * (d * d ^ (off - i.val - 1)) := by
          rw [← pow_succ', ← pow_add]; congr 1; omega
        have h1' : (x % (d ^ i.val * (d * d ^ (off - i.val - 1)))) / d ^ i.val =
            (x / d ^ i.val) % (d * d ^ (off - i.val - 1)) := by
          rw [Nat.mod_mul_right_div_self]
        rw [hpow, h1', Nat.mod_mul_right_mod]
      rw [hdiv_mod]
    · have hlt : x / d ^ (off + r) < d ^ (len - (off + r)) := by
        rw [Nat.div_lt_iff_lt_mul (Nat.pow_pos hd), ← pow_add]
        have heq : len - (off + r) + (off + r) = len := by omega
        rwa [heq]
      have h1 := hrep (len - (off + r)) (x / d ^ (off + r)) hlt
      rw [h1]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Nat.div_div_eq_div_mul, ← pow_add]
  constructor
  · intro hall
    have ha := hdig a.val 0 a.isLt
    have hb := hdig b.val 0 b.isLt
    constructor
    · rw [ha.1, hb.1]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      have hi := hall ⟨i.val, by omega⟩ (Or.inl i.isLt)
      have hval : a.val / d ^ i.val % d = b.val / d ^ i.val % d := congrArg Fin.val hi
      rw [hval]
    · rw [ha.2, hb.2]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      have hi := hall ⟨off + r + i.val, by have := i.isLt; have := hoff; omega⟩ (Or.inr (by dsimp; omega))
      have hval : a.val / d ^ (off + r + i.val) % d = b.val / d ^ (off + r + i.val) % d := congrArg Fin.val hi
      rw [hval]
  · rintro ⟨hlo, hhi⟩ k hk
    apply Fin.ext
    change a.val / d ^ k.val % d = b.val / d ^ k.val % d
    rcases hk with hkl | hkr
    · have hpow : d ^ off = d ^ k.val * (d * d ^ (off - k.val - 1)) := by
        rw [← pow_succ', ← pow_add]; congr 1; omega
      have extract : ∀ x : ℕ, (x % d ^ off) / d ^ k.val % d = x / d ^ k.val % d := fun x => by
        rw [hpow, Nat.mod_mul_right_div_self, Nat.mod_mul_right_mod]
      rw [← extract a.val, ← extract b.val, hlo]
    · have hk_eq : k.val = (off + r) + (k.val - (off + r)) := by omega
      rw [hk_eq, pow_add, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, hhi]

theorem finFunctionFinEquiv_subinterval_slice {d len off r : ℕ} (hd : 0 < d) (hoff : off + r ≤ len)
    (a : Fin (d ^ len)) :
    (finFunctionFinEquiv (fun j : Fin r =>
      finFunctionFinEquiv.symm a ⟨off + j.val, by omega⟩) : ℕ) = (a.val / d ^ off) % d ^ r := by
  have hrep : ∀ (n m : ℕ), m < d ^ n →
      ∑ i : Fin n, ((m / d ^ i.val) % d) * d ^ i.val = m := by
    intro n
    induction n with
    | zero => intro m hm; simp at hm; simp [hm]
    | succ n ih =>
      intro m hm
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, pow_zero, Nat.div_one, mul_one, Fin.val_succ, pow_succ']
      have hlt : m / d < d ^ n := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hm)
      have hmul : ∑ i : Fin n, (m / (d * d ^ i.val) % d) * (d * d ^ i.val) =
          d * ∑ i : Fin n, ((m / d) / d ^ i.val % d) * d ^ i.val := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [Nat.div_div_eq_div_mul]; ring
      rw [hmul, ih (m / d) hlt, add_comm]
      exact Nat.div_add_mod m d
  rw [finFunctionFinEquiv_apply]
  have hlt : (a.val / d ^ off) % d ^ r < d ^ r := Nat.mod_lt _ (Nat.pow_pos hd)
  rw [← hrep r ((a.val / d ^ off) % d ^ r) hlt]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  change (a.val / d ^ (off + j.val) % d) * d ^ j.val = ((a.val / d ^ off) % d ^ r / d ^ j.val % d) * d ^ j.val
  have hpow : d ^ r = d ^ j.val * (d * d ^ (r - j.val - 1)) := by
    rw [← pow_succ', ← pow_add]; congr 1; omega
  have h1 : ((a.val / d ^ off) % d ^ r) / d ^ j.val % d = (a.val / d ^ off) / d ^ j.val % d := by
    rw [hpow, Nat.mod_mul_right_div_self, Nat.mod_mul_right_mod]
  rw [h1, Nat.div_div_eq_div_mul, ← pow_add]

/-! ### Part 2: `Primrec` box-table lookup & `encodeUpperCode` / `encodeThresholdUpperCode` -/

theorem codeBoxTable_getD (d r : ℕ) (boxes : FiniteBoxTable d r) (i j : Fin (d ^ r)) (defVal : ℕ) :
    (codeBoxTable d r boxes).getD (i.val * d ^ r + j.val) defVal =
      codeBox (boxes (finFunctionFinEquiv.symm i) (finFunctionFinEquiv.symm j)) := by
  unfold codeBoxTable
  have hlen : ∀ (a : Fin (d ^ r)),
      ((List.finRange (d ^ r)).map (fun j' =>
        codeBox (boxes (finFunctionFinEquiv.symm a) (finFunctionFinEquiv.symm j')))).length = d ^ r := by
    intro a; simp
  have hget : ∀ (L : List (Fin (d ^ r))) (f : Fin (d ^ r) → List ℕ) (K : ℕ),
      (∀ x ∈ L, (f x).length = K) →
      ∀ (p : ℕ) (hp : p < L.length) (q : ℕ) (hq : q < K),
        (L.flatMap f).getD (p * K + q) defVal = (f L[p]).getD q defVal := by
    intro L f K hK
    induction L with
    | nil => intro p hp; simp at hp
    | cons x xs ih =>
      intro p hp q hq
      rw [List.flatMap_cons]
      have hfx : (f x).length = K := hK x (List.mem_cons_self ..)
      cases p with
      | zero =>
        simp only [zero_mul, zero_add, List.getElem_cons_zero]
        rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
          List.getElem?_append_left (by omega)]
      | succ p' =>
        simp only [List.getElem_cons_succ]
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [hfx]; nlinarith)]
        have hsub : (p' + 1) * K + q - (f x).length = p' * K + q := by rw [hfx]; ring_nf; omega
        rw [hsub, ← List.getD_eq_getElem?_getD]
        exact ih (fun y hy => hK y (List.mem_cons_of_mem _ hy)) p' (by simpa using hp) q hq
  have h1 := hget (List.finRange (d ^ r))
    (fun a => (List.finRange (d ^ r)).map (fun b =>
      codeBox (boxes (finFunctionFinEquiv.symm a) (finFunctionFinEquiv.symm b))))
    (d ^ r) (fun a _ => hlen a) i.val (by simpa using i.isLt) j.val j.isLt
  rw [h1]
  simp [List.getD_eq_getElem?_getD, j.isLt]

/-- Entry `(a, b)` of `embedSubinterval off hoff M` in base-`d` index coordinates. -/
def cEmbedEntry (d off r : ℕ) (M : ℕ → ℕ → CxCode) (a b : ℕ) : CxCode :=
  if decide (a % d ^ off = b % d ^ off) && decide (a / d ^ (off + r) = b / d ^ (off + r)) then
    M ((a / d ^ off) % d ^ r) ((b / d ^ off) % d ^ r)
  else cxZero

/-- Matrix entry `(a, b)` of `A * B` for `N × N` coded matrices. -/
def cMatMulEntry (N : ℕ) (A B : ℕ → ℕ → CxCode) (a b : ℕ) : CxCode :=
  cxSumList ((List.range N).map (fun k => cxMul (A a k) (B k b)))

/-- Trace `Tr(A * B)` for `N × N` coded matrices. -/
def cDensityEval (N : ℕ) (α A : ℕ → ℕ → CxCode) : CxCode :=
  cxSumList ((List.range N).flatMap (fun a => (List.range N).map (fun b => cxMul (α a b) (A b a))))

/-- Concrete `Primrec` Eq. (14) infeasibility formula code `encodeUpperCode`. -/
def encodeUpperCode (inp : ((((ℕ × ℕ) × List ℕ) × ℕ) × ℕ)) : ℕ :=
  let d := inp.1.1.1.1
  let r := inp.1.1.1.2
  let boxList := inp.1.1.2
  let uCode := inp.1.2
  let m := inp.2
  if decide (2 ≤ d) && decide (1 ≤ r) && decide (r < m) && isPosRatCodeBool uCode then
    let Nr := d ^ r
    let lenI := m + (2 * m + 1) + m
    let NI := d ^ lenI
    let NJ := d ^ (2 * m + 1)
    let offP := 0
    let offA := 2 * (Nr * Nr)
    let depth2 := offA + 2 * (NI * NI)
    let offX := depth2
    let depth3 := offX + 2 * (NJ * NJ)
    let pAt (dep a b : ℕ) : CxCode := cxVarAt dep offP (a * Nr + b)
    let aAt (dep a b : ℕ) : CxCode := cxVarAt dep offA (a * NI + b)
    let xAt (dep a b : ℕ) : CxCode := cxVarAt dep offX (a * NJ + b)
    let xeAt (a b : ℕ) : CxCode := cEmbedEntry d m (2 * m + 1) (xAt depth3) a b
    let xeHAt (a b : ℕ) : CxCode := cxConj (xeAt b a)
    let hjAt (a b : ℕ) : CxCode :=
      cxSumList ((List.range (2 * m + r)).map (fun j =>
        cEmbedEntry d (m - (r - 1) + j) r (pAt depth3) a b))
    let commAt (a b : ℕ) : CxCode :=
      cxSub (cMatMulEntry NI hjAt xeAt a b) (cMatMulEntry NI xeAt hjAt a b)
    let xeHCommAt (a b : ℕ) : CxCode := cMatMulEntry NI xeHAt commAt a b
    let xeHXeAt (a b : ℕ) : CxCode := cMatMulEntry NI xeHAt xeAt a b
    let eVal : CxCode := cDensityEval NI (aAt depth3) xeHCommAt
    let xxVal : CxCode := cDensityEval NI (aAt depth3) xeHXeAt
    let xVal : CxCode := cDensityEval NI (aAt depth3) xeAt
    let varTerm : ℕ := cSub xxVal.1 (cxNormSq xVal)
    let eq14ForX : ℕ := cAnd (cEq eVal.2 cZero) (cLe (cMul (cConst uCode) varTerm) eVal.1)
    let trA : CxCode := cxSumList ((List.range NI).map (fun i => aAt depth2 i i))
    let body : ℕ :=
      cAnd (cInBoxTable Nr depth2 offP boxList)
        (cAnd (cIsHermitian Nr (pAt depth2))
          (cAnd (cPosSemidef NI depth2 aAt)
            (cAnd (cAnd (cEq trA.1 cOne) (cEq trA.2 cZero))
              (cForallN (2 * (NJ * NJ)) eq14ForX))))
    cNot (cExistsN (2 * (Nr * Nr)) (cExistsN (2 * (NI * NI)) body))
  else cFalse

/-- Concrete `Primrec` upper-threshold encoder code returning `some (m, encodeUpperCode ...)`
when `2 ≤ d ∧ 1 ≤ r ∧ r < m ∧ 0 < u`, else `none`. -/
def encodeThresholdUpperCode (inp : ((((ℕ × ℕ) × List ℕ) × ℕ) × ℕ)) : Option (ℕ × ℕ) :=
  let d := inp.1.1.1.1
  let r := inp.1.1.1.2
  let uCode := inp.1.2
  let m := inp.2
  if decide (2 ≤ d) && decide (1 ≤ r) && decide (r < m) && isPosRatCodeBool uCode then
    some (m, encodeUpperCode inp)
  else none

/-- Concrete upper & upper-threshold encoders (decoded from the `ℕ`-code level). -/
def canonicalEncodeUpper (d r : ℕ) (boxes : FiniteBoxTable d r) (u : ℚ) (m : ℕ) : RCFFormula :=
  decodeRCFFormula (encodeUpperCode ((((d, r), codeBoxTable d r boxes), codeRat u), m))

def canonicalEncodeThresholdUpper (d r : ℕ) (boxes : FiniteBoxTable d r) (u : ℚ) (m : ℕ) :
    Option (ℕ × RCFFormula) :=
  (encodeThresholdUpperCode ((((d, r), codeBoxTable d r boxes), codeRat u), m)).map
    (fun p => (p.1, decodeRCFFormula p.2))

/-! ### Part 3: Validity (`ValidFormulaCode`) & exact Tarski semantics of `encodeUpperCode` -/

theorem validCx_cEmbedEntry {d off r : ℕ} {M : ℕ → ℕ → CxCode}
    (hM : ∀ a b, ValidCxCode (M a b)) (a b : ℕ) :
    ValidCxCode (cEmbedEntry d off r M a b) := by
  unfold cEmbedEntry; split_ifs
  · exact hM _ _
  · exact validCx_cxZero

theorem validCx_cMatMulEntry {N : ℕ} {A B : ℕ → ℕ → CxCode}
    (hA : ∀ a b, ValidCxCode (A a b)) (hB : ∀ a b, ValidCxCode (B a b)) (a b : ℕ) :
    ValidCxCode (cMatMulEntry N A B a b) := by
  refine validCx_cxSumList (fun z hz => ?_)
  rw [List.mem_map] at hz; rcases hz with ⟨k, _, rfl⟩
  exact validCx_cxMul (hA a k) (hB k b)

theorem validCx_cDensityEval {N : ℕ} {α A : ℕ → ℕ → CxCode}
    (hα : ∀ a b, ValidCxCode (α a b)) (hA : ∀ a b, ValidCxCode (A a b)) :
    ValidCxCode (cDensityEval N α A) := by
  refine validCx_cxSumList (fun z hz => ?_)
  rw [List.mem_flatMap] at hz; rcases hz with ⟨a, _, hz⟩
  rw [List.mem_map] at hz; rcases hz with ⟨b, _, rfl⟩
  exact validCx_cxMul (hα a b) (hA b a)

theorem validFormula_cIsHermitian {N : ℕ} {M : ℕ → ℕ → CxCode}
    (hM : ∀ a b, ValidCxCode (M a b)) : ValidFormulaCode (cIsHermitian N M) := by
  refine validFormula_cAndList (fun f hf => ?_)
  rw [List.mem_flatMap] at hf; rcases hf with ⟨i, _, hf⟩
  rw [List.mem_map] at hf; rcases hf with ⟨j, _, rfl⟩
  exact validFormula_cAnd (validFormula_cEq (hM i j).1 (hM j i).1)
    (validFormula_cEq (hM i j).2 (validTerm_cNeg (hM j i).2))

theorem validFormula_cPosSemidef {N depth : ℕ} {M : ℕ → ℕ → ℕ → CxCode}
    (hM : ∀ dep a b, ValidCxCode (M dep a b)) : ValidFormulaCode (cPosSemidef N depth M) := by
  refine validFormula_cAnd (validFormula_cIsHermitian (hM depth))
    (validFormula_cForallN _ (validFormula_cLe validTerm_cZero ?_))
  refine (validCx_cxSumList (fun z hz => ?_)).1
  rw [List.mem_flatMap] at hz; rcases hz with ⟨i, _, hz⟩
  rw [List.mem_map] at hz; rcases hz with ⟨j, _, rfl⟩
  exact validCx_cxMul (validCx_cxConj ⟨validTerm_cVar _, validTerm_cVar _⟩)
    (validCx_cxMul (hM _ i j) ⟨validTerm_cVar _, validTerm_cVar _⟩)

theorem validFormula_cInBoxTable (d r depth off : ℕ) (boxes : FiniteBoxTable d r) :
    ValidFormulaCode (cInBoxTable (d ^ r) depth off (codeBoxTable d r boxes)) := by
  refine validFormula_cAndList (fun f hf => ?_)
  rw [List.mem_flatMap] at hf; rcases hf with ⟨i, hi, hf⟩
  rw [List.mem_map] at hf; rcases hf with ⟨j, hj, rfl⟩
  rw [List.mem_range] at hi hj
  have hget := codeBoxTable_getD d r boxes ⟨i, hi⟩ ⟨j, hj⟩ (codeBox (RatComplexBox.ofInt 0))
  dsimp only at hget ⊢
  rw [hget]
  simp only [codeBox, Nat.unpair_pair]
  exact validFormula_cAnd
    (validFormula_cAnd
      (validFormula_cLe (validTerm_cConst (validRatCode_codeRat _)) (validTerm_cVar _))
      (validFormula_cLe (validTerm_cVar _) (validTerm_cConst (validRatCode_codeRat _))))
    (validFormula_cAnd
      (validFormula_cLe (validTerm_cConst (validRatCode_codeRat _)) (validTerm_cVar _))
      (validFormula_cLe (validTerm_cVar _) (validTerm_cConst (validRatCode_codeRat _))))

theorem encodeUpperCode_valid (d r : ℕ) (boxes : FiniteBoxTable d r) (u : ℚ) (m : ℕ) :
    ValidFormulaCode (encodeUpperCode ((((d, r), codeBoxTable d r boxes), codeRat u), m)) := by
  unfold encodeUpperCode
  dsimp only
  split_ifs
  · let Nr := d ^ r
    let lenI := m + (2 * m + 1) + m
    let NI := d ^ lenI
    let NJ := d ^ (2 * m + 1)
    let offA := 2 * (Nr * Nr)
    let depth2 := offA + 2 * (NI * NI)
    let depth3 := depth2 + 2 * (NJ * NJ)
    have hvar : ∀ dep off idx, ValidCxCode (cxVarAt dep off idx) := fun _ _ _ =>
      ⟨validTerm_cVar _, validTerm_cVar _⟩
    refine validFormula_cNot (validFormula_cExistsN _ (validFormula_cExistsN _ ?_))
    refine validFormula_cAnd (validFormula_cInBoxTable d r depth2 0 boxes)
      (validFormula_cAnd (validFormula_cIsHermitian (fun a b => hvar depth2 0 (a * Nr + b)))
        (validFormula_cAnd (validFormula_cPosSemidef (fun dep a b => hvar dep offA (a * NI + b)))
          (validFormula_cAnd
            (validFormula_cAnd
              (validFormula_cEq (validCx_cxSumList (fun z hz => by
                rw [List.mem_map] at hz; rcases hz with ⟨i, _, rfl⟩; exact hvar depth2 offA (i * NI + i))).1 validTerm_cOne)
              (validFormula_cEq (validCx_cxSumList (fun z hz => by
                rw [List.mem_map] at hz; rcases hz with ⟨i, _, rfl⟩; exact hvar depth2 offA (i * NI + i))).2 validTerm_cZero))
            (validFormula_cForallN _ ?_))))
    let xAt (a b : ℕ) : CxCode := cxVarAt depth3 depth2 (a * NJ + b)
    let xeAt (a b : ℕ) : CxCode := cEmbedEntry d m (2 * m + 1) xAt a b
    let xeHAt (a b : ℕ) : CxCode := cxConj (xeAt b a)
    let hjAt (a b : ℕ) : CxCode :=
      cxSumList ((List.range (2 * m + r)).map (fun j =>
        cEmbedEntry d (m - (r - 1) + j) r (fun i k => cxVarAt depth3 0 (i * Nr + k)) a b))
    let commAt (a b : ℕ) : CxCode :=
      cxSub (cMatMulEntry NI hjAt xeAt a b) (cMatMulEntry NI xeAt hjAt a b)
    have hxe : ∀ a b, ValidCxCode (xeAt a b) :=
      fun a b => validCx_cEmbedEntry (fun i j => hvar depth3 depth2 (i * NJ + j)) a b
    have hxeH : ∀ a b, ValidCxCode (xeHAt a b) := fun a b => validCx_cxConj (hxe b a)
    have hhj : ∀ a b, ValidCxCode (hjAt a b) := fun a b =>
      validCx_cxSumList (fun z hz => by
        rw [List.mem_map] at hz; rcases hz with ⟨j, _, rfl⟩
        exact validCx_cEmbedEntry (fun i k => hvar depth3 0 (i * Nr + k)) a b)
    have hcomm : ∀ a b, ValidCxCode (commAt a b) := fun a b =>
      validCx_cxSub (validCx_cMatMulEntry hhj hxe a b) (validCx_cMatMulEntry hxe hhj a b)
    have heVal : ValidCxCode (cDensityEval NI (fun a b => cxVarAt depth3 offA (a * NI + b))
        (fun a b => cMatMulEntry NI xeHAt commAt a b)) :=
      validCx_cDensityEval (fun a b => hvar depth3 offA (a * NI + b)) (fun a b => validCx_cMatMulEntry hxeH hcomm a b)
    have hxxVal : ValidCxCode (cDensityEval NI (fun a b => cxVarAt depth3 offA (a * NI + b))
        (fun a b => cMatMulEntry NI xeHAt xeAt a b)) :=
      validCx_cDensityEval (fun a b => hvar depth3 offA (a * NI + b)) (fun a b => validCx_cMatMulEntry hxeH hxe a b)
    have hxVal : ValidCxCode (cDensityEval NI (fun a b => cxVarAt depth3 offA (a * NI + b)) xeAt) :=
      validCx_cDensityEval (fun a b => hvar depth3 offA (a * NI + b)) hxe
    exact validFormula_cAnd (validFormula_cEq heVal.2 validTerm_cZero)
      (validFormula_cLe (validTerm_cMul (validTerm_cConst (validRatCode_codeRat u))
        (validTerm_cSub hxxVal.1 (validTerm_cxNormSq hxVal))) heVal.1)
  · exact validFormula_cFalse

theorem codeRCFFormula_canonicalEncodeUpper (d r : ℕ) (boxes : FiniteBoxTable d r) (u : ℚ) (m : ℕ) :
    codeRCFFormula (canonicalEncodeUpper d r boxes u m) =
      encodeUpperCode ((((d, r), codeBoxTable d r boxes), codeRat u), m) :=
  encodeUpperCode_valid d r boxes u m

theorem codeRCFFormula_canonicalEncodeThresholdUpper (d r : ℕ) (boxes : FiniteBoxTable d r) (u : ℚ) (m : ℕ) :
    (canonicalEncodeThresholdUpper d r boxes u m).map (fun p => (p.1, codeRCFFormula p.2)) =
      encodeThresholdUpperCode ((((d, r), codeBoxTable d r boxes), codeRat u), m) := by
  unfold canonicalEncodeThresholdUpper encodeThresholdUpperCode
  dsimp only
  split_ifs
  · simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, true_and]
    exact encodeUpperCode_valid d r boxes u m
  · rfl

/-- Exact Tarski semantics of `canonicalEncodeUpper`: holds iff `2 ≤ d ∧ 1 ≤ r ∧ r < m ∧ 0 < u`
and no Hermitian `pHat ∈ boxes` and density matrix `α` satisfy Eq. (14) at `u`. -/
theorem canonicalEncodeUpper_holds_iff (d r : ℕ) (boxes : FiniteBoxTable d r) (u : ℚ) (m : ℕ) :
    (canonicalEncodeUpper d r boxes u m).Holds (fun _ => 0) ↔
      ∃ (hd : 2 ≤ d) (hr : 1 ≤ r) (hrm : r < m) (_hu : 0 < u),
        ¬ ∃ (pHat : LocalObs d r) (α : LocalObs d (m + (2 * m + 1) + m)),
          (∀ σ τ, (boxes σ τ).Mem (pHat σ τ)) ∧
          pHat.IsHermitian ∧
          IsDensityMatrix α ∧
          SatisfiesEq14 d r m hr (le_of_lt hrm) pHat α (u : ℝ) := by
  change holdsCode (fun _ => 0) (encodeUpperCode ((((d, r), codeBoxTable d r boxes), codeRat u), m)) ↔ _
  unfold encodeUpperCode
  dsimp only
  rw [isPosRatCodeBool_codeRat]
  by_cases hguard : (2 ≤ d ∧ 1 ≤ r ∧ r < m ∧ 0 < u)
  · rcases hguard with ⟨hd, hr, hrm, hu⟩
    have hd0 : 0 < d := by omega
    have hcond : (decide (2 ≤ d) && decide (1 ≤ r) && decide (r < m) && decide (0 < u)) = true := by
      simp [hd, hr, hrm, hu]
    rw [if_pos hcond]
    simp only [holdsCode_cNot, holdsCode_cExistsN]
    refine ⟨fun h => ⟨hd, hr, hrm, hu, ?_⟩, fun ⟨_, _, _, _, h⟩ => ?_⟩
    · -- Forward: RCF infeasibility implies mathematical infeasibility.
      rintro ⟨pHat, α, hmem, hpH, hαD, h14⟩
      apply h
      -- Pack `pHat` into `vp : Fin (2 * d^r * d^r) → ℝ` and `α` into `va : Fin (2 * d^lenI * d^lenI) → ℝ`.
      let Nr := d ^ r
      let lenI := m + (2 * m + 1) + m
      let NI := d ^ lenI
      let NJ := d ^ (2 * m + 1)
      let vp : Fin (2 * (Nr * Nr)) → ℝ := fun idx =>
        let flat := idx.val / 2
        let i : Fin Nr := ⟨flat / Nr, Nat.div_lt_of_lt_mul (by dsimp only [flat]; have := idx.isLt; omega)⟩
        let j : Fin Nr := ⟨flat % Nr, Nat.mod_lt _ (Nat.pow_pos hd0)⟩
        let z := pHat (finFunctionFinEquiv.symm i) (finFunctionFinEquiv.symm j)
        if idx.val % 2 = 0 then z.re else z.im
      let va : Fin (2 * (NI * NI)) → ℝ := fun idx =>
        let flat := idx.val / 2
        let i : Fin NI := ⟨flat / NI, Nat.div_lt_of_lt_mul (by dsimp only [flat]; have := idx.isLt; omega)⟩
        let j : Fin NI := ⟨flat % NI, Nat.mod_lt _ (Nat.pow_pos hd0)⟩
        let z := α (finFunctionFinEquiv.symm i) (finFunctionFinEquiv.symm j)
        if idx.val % 2 = 0 then z.re else z.im
      refine ⟨vp, va, ?_⟩
      let env2 := prependVec va (prependVec vp (fun _ => 0))
      have hp_eval : ∀ (i j : Fin Nr),
          evalCx env2 (cxVarAt (2 * (Nr * Nr) + 2 * (NI * NI)) 0 (i.val * Nr + j.val)) =
            pHat (finFunctionFinEquiv.symm i) (finFunctionFinEquiv.symm j) := by
        intro i j
        have hlt : 0 + (2 * (i.val * Nr + j.val) + 1) < 2 * (Nr * Nr) := by
          have hi := i.isLt; have hj := j.isLt; nlinarith
        rw [evalCx_cxVarAt_outer hlt va (prependVec vp (fun _ => 0))]
        have h1 := evalCx_cxVarAt_prepend (base := 0) (N := Nr * Nr) vp (fun _ => 0)
          ⟨i.val * Nr + j.val, by have := i.isLt; have := j.isLt; nlinarith⟩
        simp only [zero_add] at h1
        rw [h1]
        apply Complex.ext <;>
        · dsimp only [vp]
          have hdiv1 : (2 * (i.val * Nr + j.val)) / 2 = i.val * Nr + j.val := by omega
          have hdiv2 : (2 * (i.val * Nr + j.val) + 1) / 2 = i.val * Nr + j.val := by omega
          have hmod1 : (2 * (i.val * Nr + j.val)) % 2 = 0 := by omega
          have hmod2 : (2 * (i.val * Nr + j.val) + 1) % 2 = 1 := by omega
          have hq : (i.val * Nr + j.val) / Nr = i.val := by
            rw [mul_comm i.val Nr, Nat.mul_add_div (Nat.pow_pos hd0), Nat.div_eq_of_lt j.isLt, add_zero]
          have hrm' : (i.val * Nr + j.val) % Nr = j.val := by
            rw [mul_comm i.val Nr, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
          simp [hdiv1, hdiv2, hmod1, hmod2, hq, hrm']
      have ha_eval : ∀ (i j : Fin NI),
          evalCx env2 (cxVarAt (2 * (Nr * Nr) + 2 * (NI * NI)) (2 * (Nr * Nr)) (i.val * NI + j.val)) =
            α (finFunctionFinEquiv.symm i) (finFunctionFinEquiv.symm j) := by
        intro i j
        have h1 := evalCx_cxVarAt_prepend (base := 2 * (Nr * Nr)) (N := NI * NI) va (prependVec vp (fun _ => 0))
          ⟨i.val * NI + j.val, by have := i.isLt; have := j.isLt; nlinarith⟩
        rw [h1]
        apply Complex.ext <;>
        · dsimp only [va]
          have hdiv1 : (2 * (i.val * NI + j.val)) / 2 = i.val * NI + j.val := by omega
          have hdiv2 : (2 * (i.val * NI + j.val) + 1) / 2 = i.val * NI + j.val := by omega
          have hmod1 : (2 * (i.val * NI + j.val)) % 2 = 0 := by omega
          have hmod2 : (2 * (i.val * NI + j.val) + 1) % 2 = 1 := by omega
          have hq : (i.val * NI + j.val) / NI = i.val := by
            rw [mul_comm i.val NI, Nat.mul_add_div (Nat.pow_pos hd0), Nat.div_eq_of_lt j.isLt, add_zero]
          have hrm' : (i.val * NI + j.val) % NI = j.val := by
            rw [mul_comm i.val NI, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
          simp [hdiv1, hdiv2, hmod1, hmod2, hq, hrm']
      simp only [holdsCode_cAnd]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · -- Box membership
        unfold cInBoxTable
        rw [holdsCode_cAndList]
        intro f hf
        rw [List.mem_flatMap] at hf; rcases hf with ⟨i, hi, hf⟩
        rw [List.mem_map] at hf; rcases hf with ⟨j, hj, rfl⟩
        rw [List.mem_range] at hi hj
        have hget := codeBoxTable_getD d r boxes ⟨i, hi⟩ ⟨j, hj⟩ (codeBox (RatComplexBox.ofInt 0))
        dsimp only at hget ⊢
        rw [hget]
        simp only [codeBox, Nat.unpair_pair, holdsCode_cAnd, holdsCode_cLe, evalTerm_cConst,
          decodeRatCode_codeRat]
        have hpe := hp_eval ⟨i, hi⟩ ⟨j, hj⟩
        have hre : evalTerm env2 (cxVarAt (2 * (Nr * Nr) + 2 * (NI * NI)) 0 (i * Nr + j)).1 =
            (pHat (finFunctionFinEquiv.symm ⟨i, hi⟩) (finFunctionFinEquiv.symm ⟨j, hj⟩)).re := by
          have := congrArg Complex.re hpe; simpa [evalCx] using this
        have him : evalTerm env2 (cxVarAt (2 * (Nr * Nr) + 2 * (NI * NI)) 0 (i * Nr + j)).2 =
            (pHat (finFunctionFinEquiv.symm ⟨i, hi⟩) (finFunctionFinEquiv.symm ⟨j, hj⟩)).im := by
          have := congrArg Complex.im hpe; simpa [evalCx] using this
        rw [hre, him]
        have hm := hmem (finFunctionFinEquiv.symm ⟨i, hi⟩) (finFunctionFinEquiv.symm ⟨j, hj⟩)
        exact ⟨⟨hm.1, hm.2.1⟩, ⟨hm.2.2.1, hm.2.2.2⟩⟩
      · -- `pHat` Hermitian
        rw [holdsCode_cIsHermitian]
        ext i j
        have h1 := hp_eval i j; have h2 := hp_eval j i
        change star (evalCx env2 _) = evalCx env2 _
        rw [h1, h2]
        have := congrFun (congrFun hpH.eq (finFunctionFinEquiv.symm i)) (finFunctionFinEquiv.symm j)
        simpa [Matrix.conjTranspose_apply] using this
      · -- `α.PosSemidef`
        rw [holdsCode_cPosSemidef]
        · have heqM : Matrix.of (fun i j : Fin NI =>
              evalCx env2 (cxVarAt (2 * (Nr * Nr) + 2 * (NI * NI)) (2 * (Nr * Nr)) (i.val * NI + j.val))) =
              Matrix.reindex finFunctionFinEquiv finFunctionFinEquiv α := by
            ext i j; simp [ha_eval i j, Matrix.reindex_apply]
          rw [heqM]
          exact hαD.1.submatrix finFunctionFinEquiv.symm
        · intro v i j
          exact evalCx_cxVarAt_outer (by have := i.isLt; have := j.isLt; nlinarith) v env2
      · -- `Matrix.trace α = 1`
        simp only [holdsCode_cAnd, holdsCode_cEq, evalTerm_cOne, evalTerm_cZero]
        have htr : evalCx env2 (cxSumList ((List.range NI).map (fun i =>
            cxVarAt (2 * (Nr * Nr) + 2 * (NI * NI)) (2 * (Nr * Nr)) (i * NI + i)))) = 1 := by
          rw [evalCx_cxSumList, List.map_map, list_map_range_sum]
          simp only [Function.comp_def]
          have h1 : ∑ i : Fin NI, evalCx env2
              (cxVarAt (2 * (Nr * Nr) + 2 * (NI * NI)) (2 * (Nr * Nr)) (i.val * NI + i.val)) =
              ∑ i : Fin NI, α (finFunctionFinEquiv.symm i) (finFunctionFinEquiv.symm i) :=
            Finset.sum_congr rfl (fun i _ => ha_eval i i)
          rw [h1, Equiv.sum_comp finFunctionFinEquiv.symm (fun σ => α σ σ)]
          exact hαD.2
        have hre := congrArg Complex.re htr
        have him := congrArg Complex.im htr
        simpa [evalCx] using ⟨hre, him⟩
      · -- `∀ X, SatisfiesEq14`
        rw [holdsCode_cForallN]
        intro vx
        let X : LocalObs d (2 * m + 1) := fun σ τ =>
          let i := finFunctionFinEquiv σ
          let j := finFunctionFinEquiv τ
          let flat := i.val * NJ + j.val
          have hflat : flat < d ^ (2 * m + 1) * d ^ (2 * m + 1) := by
            have hi : i.val + 1 ≤ d ^ (2 * m + 1) := i.isLt
            have hj : j.val < d ^ (2 * m + 1) := j.isLt
            calc i.val * d ^ (2 * m + 1) + j.val
                < i.val * d ^ (2 * m + 1) + d ^ (2 * m + 1) := Nat.add_lt_add_left hj _
              _ = (i.val + 1) * d ^ (2 * m + 1) := (Nat.succ_mul i.val _).symm
              _ ≤ d ^ (2 * m + 1) * d ^ (2 * m + 1) := Nat.mul_le_mul_right _ hi
          ⟨vx ⟨2 * flat, by omega⟩, vx ⟨2 * flat + 1, by omega⟩⟩
        let env3 := prependVec vx env2
        have hp3 : ∀ i j : Fin Nr,
            evalCx env3 (cxVarAt (2 * (Nr * Nr) + 2 * (NI * NI) + 2 * (NJ * NJ)) 0 (i.val * Nr + j.val)) =
              pHat (finFunctionFinEquiv.symm i) (finFunctionFinEquiv.symm j) := fun i j => by
          rw [evalCx_cxVarAt_outer (by have := i.isLt; have := j.isLt; nlinarith) vx env2]
          exact hp_eval i j
        have ha3 : ∀ i j : Fin NI,
            evalCx env3 (cxVarAt (2 * (Nr * Nr) + 2 * (NI * NI) + 2 * (NJ * NJ)) (2 * (Nr * Nr)) (i.val * NI + j.val)) =
              α (finFunctionFinEquiv.symm i) (finFunctionFinEquiv.symm j) := fun i j => by
          rw [evalCx_cxVarAt_outer (by have := i.isLt; have := j.isLt; nlinarith) vx env2]
          exact ha_eval i j
        have hx3 : ∀ i j : Fin NJ,
            evalCx env3 (cxVarAt (2 * (Nr * Nr) + 2 * (NI * NI) + 2 * (NJ * NJ)) (2 * (Nr * Nr) + 2 * (NI * NI)) (i.val * NJ + j.val)) =
              X (finFunctionFinEquiv.symm i) (finFunctionFinEquiv.symm j) := fun i j => by
          have h1 := evalCx_cxVarAt_prepend (base := 2 * (Nr * Nr) + 2 * (NI * NI)) (N := NJ * NJ) vx env2
            ⟨i.val * NJ + j.val, by have := i.isLt; have := j.isLt; nlinarith⟩
          rw [h1]
          dsimp only [X]
          simp only [Equiv.apply_symm_apply]
        have hembed_eval : ∀ {off lenSub : ℕ} (hoff : off + lenSub ≤ lenI)
            (M : ℕ → ℕ → CxCode) (A : LocalObs d lenSub),
            (∀ i j : Fin (d ^ lenSub), evalCx env3 (M i.val j.val) =
              A (finFunctionFinEquiv.symm i) (finFunctionFinEquiv.symm j)) →
            ∀ a b : Fin NI, evalCx env3 (cEmbedEntry d off lenSub M a.val b.val) =
              embedSubinterval off hoff A (finFunctionFinEquiv.symm a) (finFunctionFinEquiv.symm b) := by
          intro off lenSub hoff M A hMA a b
          unfold cEmbedEntry embedSubinterval
          have hiff := finFunctionFinEquiv_outside_eq_iff hd0 hoff a b
          by_cases hc : a.val % d ^ off = b.val % d ^ off ∧ a.val / d ^ (off + lenSub) = b.val / d ^ (off + lenSub)
          · rw [if_pos (by simp [hc.1, hc.2]), if_pos (hiff.mpr hc)]
            have ha_lt : (a.val / d ^ off) % d ^ lenSub < d ^ lenSub := Nat.mod_lt _ (Nat.pow_pos hd0)
            have hb_lt : (b.val / d ^ off) % d ^ lenSub < d ^ lenSub := Nat.mod_lt _ (Nat.pow_pos hd0)
            rw [hMA ⟨_, ha_lt⟩ ⟨_, hb_lt⟩]
            congr 1
            · apply finFunctionFinEquiv.injective; rw [Equiv.apply_symm_apply]
              apply Fin.ext; exact (finFunctionFinEquiv_subinterval_slice hd0 hoff a).symm
            · apply finFunctionFinEquiv.injective; rw [Equiv.apply_symm_apply]
              apply Fin.ext; exact (finFunctionFinEquiv_subinterval_slice hd0 hoff b).symm
          · have hbf : (decide (a.val % d ^ off = b.val % d ^ off) &&
                decide (a.val / d ^ (off + lenSub) = b.val / d ^ (off + lenSub))) = false := by
              by_cases h1 : a.val % d ^ off = b.val % d ^ off
              · have h2 : a.val / d ^ (off + lenSub) ≠ b.val / d ^ (off + lenSub) := fun h2 => hc ⟨h1, h2⟩
                simp [h1, h2]
              · simp [h1]
            rw [if_neg (by simp [hbf]), if_neg (fun h => hc (hiff.mp h)), evalCx_cxZero]
        have hmul_eval : ∀ (M1 M2 : ℕ → ℕ → CxCode) (A1 A2 : LocalObs d lenI),
            (∀ a b : Fin NI, evalCx env3 (M1 a.val b.val) = A1 (finFunctionFinEquiv.symm a) (finFunctionFinEquiv.symm b)) →
            (∀ a b : Fin NI, evalCx env3 (M2 a.val b.val) = A2 (finFunctionFinEquiv.symm a) (finFunctionFinEquiv.symm b)) →
            ∀ a b : Fin NI, evalCx env3 (cMatMulEntry NI M1 M2 a.val b.val) =
              (A1 * A2) (finFunctionFinEquiv.symm a) (finFunctionFinEquiv.symm b) := by
          intro M1 M2 A1 A2 h1 h2 a b
          unfold cMatMulEntry
          rw [evalCx_cxSumList, List.map_map, list_map_range_sum, Matrix.mul_apply,
            ← Equiv.sum_comp finFunctionFinEquiv.symm]
          refine Finset.sum_congr rfl (fun k _ => ?_)
          simp only [Function.comp_def, evalCx_cxMul, h1 a k, h2 k b]
        have hdens_eval : ∀ (M : ℕ → ℕ → CxCode) (A : LocalObs d lenI),
            (∀ a b : Fin NI, evalCx env3 (M a.val b.val) = A (finFunctionFinEquiv.symm a) (finFunctionFinEquiv.symm b)) →
            evalCx env3 (cDensityEval NI (fun a b => cxVarAt (2 * (Nr * Nr) + 2 * (NI * NI) + 2 * (NJ * NJ)) (2 * (Nr * Nr)) (a * NI + b)) M) =
              densityEval α A := by
          intro M A hM
          unfold cDensityEval densityEval Matrix.trace Matrix.diag
          rw [evalCx_cxSumList, List.map_flatMap]
          have hsum := list_flatMap_range_sum NI (fun a b =>
            evalCx env3 (cxMul (cxVarAt (2 * (Nr * Nr) + 2 * (NI * NI) + 2 * (NJ * NJ)) (2 * (Nr * Nr)) (a * NI + b)) (M b a)))
          simp only [List.map_map, Function.comp_def] at hsum ⊢
          rw [hsum, ← Equiv.sum_comp finFunctionFinEquiv.symm]
          refine Finset.sum_congr rfl (fun a _ => ?_)
          rw [Matrix.mul_apply, ← Equiv.sum_comp finFunctionFinEquiv.symm]
          refine Finset.sum_congr rfl (fun b _ => by rw [evalCx_cxMul, ha3 a b, hM b a])
        -- Match `xeAt` to `shiftEmbed m (2*m+1) m X`, `hjAt` to `meetingHamOnI`, `commAt` to `commOnI`
        let dep3 := 2 * (Nr * Nr) + 2 * (NI * NI) + 2 * (NJ * NJ)
        let offX := 2 * (Nr * Nr) + 2 * (NI * NI)
        let xeAt (a b : ℕ) : CxCode := cEmbedEntry d m (2 * m + 1) (fun i j => cxVarAt dep3 offX (i * NJ + j)) a b
        let xeHAt (a b : ℕ) : CxCode := cxConj (xeAt b a)
        let hjAt (a b : ℕ) : CxCode := cxSumList ((List.range (2 * m + r)).map (fun j =>
          cEmbedEntry d (m - (r - 1) + j) r (fun i k => cxVarAt dep3 0 (i * Nr + k)) a b))
        let commAt (a b : ℕ) : CxCode := cxSub (cMatMulEntry NI hjAt xeAt a b) (cMatMulEntry NI xeAt hjAt a b)
        have hxe_eval : ∀ a b : Fin NI,
            evalCx env3 (xeAt a.val b.val) =
              shiftEmbed m (2 * m + 1) m X (finFunctionFinEquiv.symm a) (finFunctionFinEquiv.symm b) := by
          intro a b
          rw [shiftEmbed_eq_embedSubinterval]
          exact hembed_eval (by omega) _ X hx3 a b
        have hxeH_eval : ∀ a b : Fin NI,
            evalCx env3 (xeHAt a.val b.val) =
              (shiftEmbed m (2 * m + 1) m X)ᴴ (finFunctionFinEquiv.symm a) (finFunctionFinEquiv.symm b) := by
          intro a b
          rw [evalCx_cxConj, hxe_eval b a]; rfl
        have hhj_eval : ∀ a b : Fin NI,
            evalCx env3 (hjAt a.val b.val) =
              meetingHamOnI d r m hr (le_of_lt hrm) pHat (finFunctionFinEquiv.symm a) (finFunctionFinEquiv.symm b) := by
          intro a b
          rw [evalCx_cxSumList, List.map_map, list_map_range_sum, meetingHamOnI, Matrix.sum_apply]
          refine Finset.sum_congr rfl (fun j _ => ?_)
          exact hembed_eval (commOnI_bound hr (le_of_lt hrm) j) _ pHat hp3 a b
        have hcomm_eval : ∀ a b : Fin NI,
            evalCx env3 (commAt a.val b.val) =
              commOnI d r m hr (le_of_lt hrm) pHat X (finFunctionFinEquiv.symm a) (finFunctionFinEquiv.symm b) := by
          intro a b
          rw [evalCx_cxSub, hmul_eval _ _ _ _ hhj_eval hxe_eval a b,
            hmul_eval _ _ _ _ hxe_eval hhj_eval a b]
          rfl
        have hE_eq := hdens_eval _ _ (hmul_eval _ _ _ _ hxeH_eval hcomm_eval)
        have hXX_eq := hdens_eval _ _ (hmul_eval _ _ _ _ hxeH_eval hxe_eval)
        have hX_eq := hdens_eval _ _ hxe_eval
        have h14X := h14 X
        simp only [holdsCode_cAnd, holdsCode_cEq, holdsCode_cLe, evalTerm_cZero, evalTerm_cMul,
          evalTerm_cConst, decodeRatCode_codeRat, evalTerm_cSub, evalTerm_cxNormSq]
        have hE_re : evalTerm env3 (cDensityEval NI (fun a b => cxVarAt dep3 (2 * (Nr * Nr)) (a * NI + b))
            (cMatMulEntry NI xeHAt commAt)).1 = (densityEval α ((shiftEmbed m (2 * m + 1) m X)ᴴ *
            commOnI d r m hr (le_of_lt hrm) pHat X)).re := by
          have := congrArg Complex.re hE_eq; simpa [evalCx] using this
        have hE_im : evalTerm env3 (cDensityEval NI (fun a b => cxVarAt dep3 (2 * (Nr * Nr)) (a * NI + b))
            (cMatMulEntry NI xeHAt commAt)).2 = (densityEval α ((shiftEmbed m (2 * m + 1) m X)ᴴ *
            commOnI d r m hr (le_of_lt hrm) pHat X)).im := by
          have := congrArg Complex.im hE_eq; simpa [evalCx] using this
        have hXX_re : evalTerm env3 (cDensityEval NI (fun a b => cxVarAt dep3 (2 * (Nr * Nr)) (a * NI + b))
            (cMatMulEntry NI xeHAt xeAt)).1 = (densityEval α ((shiftEmbed m (2 * m + 1) m X)ᴴ *
            shiftEmbed m (2 * m + 1) m X)).re := by
          have := congrArg Complex.re hXX_eq; simpa [evalCx] using this
        change evalTerm env3 (cDensityEval NI (fun a b => cxVarAt dep3 (2 * (Nr * Nr)) (a * NI + b))
            (cMatMulEntry NI xeHAt commAt)).2 = 0 ∧ _
        rw [hE_im, hE_re, hXX_re, hX_eq]
        exact h14X
    · -- Converse: mathematical infeasibility implies RCF infeasibility.
      rintro ⟨vp, va, hbody⟩
      apply h
      let Nr := d ^ r
      let lenI := m + (2 * m + 1) + m
      let NI := d ^ lenI
      let NJ := d ^ (2 * m + 1)
      let env2 := prependVec va (prependVec vp (fun _ => 0))
      let pHat : LocalObs d r := fun σ τ =>
        evalCx env2 (cxVarAt (2 * (Nr * Nr) + 2 * (NI * NI)) 0
          ((finFunctionFinEquiv σ).val * Nr + (finFunctionFinEquiv τ).val))
      let α : LocalObs d lenI := fun σ τ =>
        evalCx env2 (cxVarAt (2 * (Nr * Nr) + 2 * (NI * NI)) (2 * (Nr * Nr))
          ((finFunctionFinEquiv σ).val * NI + (finFunctionFinEquiv τ).val))
      simp only [holdsCode_cAnd] at hbody
      rcases hbody with ⟨hbox, hpH_c, hαP_c, htr_c, h14_c⟩
      have hp_eval : ∀ i j : Fin Nr,
          evalCx env2 (cxVarAt (2 * (Nr * Nr) + 2 * (NI * NI)) 0 (i.val * Nr + j.val)) =
            pHat (finFunctionFinEquiv.symm i) (finFunctionFinEquiv.symm j) := fun i j => by
        dsimp only [pHat]; rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      have ha_eval : ∀ i j : Fin NI,
          evalCx env2 (cxVarAt (2 * (Nr * Nr) + 2 * (NI * NI)) (2 * (Nr * Nr)) (i.val * NI + j.val)) =
            α (finFunctionFinEquiv.symm i) (finFunctionFinEquiv.symm j) := fun i j => by
        dsimp only [α]; rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      refine ⟨pHat, α, ?_, ?_, ?_, ?_⟩
      · -- `pHat ∈ boxes`
        intro σ τ
        unfold cInBoxTable at hbox
        rw [holdsCode_cAndList] at hbox
        let i := finFunctionFinEquiv σ
        let j := finFunctionFinEquiv τ
        have hmem := hbox _ (List.mem_flatMap.mpr ⟨i.val, List.mem_range.mpr i.isLt,
          List.mem_map.mpr ⟨j.val, List.mem_range.mpr j.isLt, rfl⟩⟩)
        have hget := codeBoxTable_getD d r boxes i j (codeBox (RatComplexBox.ofInt 0))
        dsimp only at hget hmem
        rw [hget] at hmem
        dsimp only [i, j] at hmem
        simp only [codeBox, Nat.unpair_pair, holdsCode_cAnd, holdsCode_cLe, evalTerm_cConst,
          decodeRatCode_codeRat, Equiv.symm_apply_apply] at hmem
        dsimp only [RatComplexBox.Mem, pHat, evalCx]
        exact ⟨hmem.1.1, hmem.1.2, hmem.2.1, hmem.2.2⟩
      · -- `pHat.IsHermitian`
        rw [holdsCode_cIsHermitian] at hpH_c
        ext σ τ
        have h1 := congrFun (congrFun hpH_c.eq (finFunctionFinEquiv σ)) (finFunctionFinEquiv τ)
        change star (pHat τ σ) = pHat σ τ
        simpa [Matrix.conjTranspose_apply, pHat] using h1
      · -- `IsDensityMatrix α`
        constructor
        · rw [holdsCode_cPosSemidef] at hαP_c
          · have hsub := hαP_c.submatrix finFunctionFinEquiv
            have heqA : Matrix.submatrix (Matrix.of fun i j : Fin NI =>
                evalCx env2 (cxVarAt (2 * (Nr * Nr) + 2 * (NI * NI)) (2 * (Nr * Nr)) (i.val * NI + j.val)))
                finFunctionFinEquiv finFunctionFinEquiv = α := by ext σ τ; rfl
            rwa [heqA] at hsub
          · intro v i j
            exact evalCx_cxVarAt_outer (by have := i.isLt; have := j.isLt; nlinarith) v env2
        · simp only [holdsCode_cAnd, holdsCode_cEq, evalTerm_cOne, evalTerm_cZero] at htr_c
          have htr_cx : evalCx env2 (cxSumList ((List.range NI).map (fun i =>
              cxVarAt (2 * (Nr * Nr) + 2 * (NI * NI)) (2 * (Nr * Nr)) (i * NI + i)))) = 1 := by
            apply Complex.ext
            · simpa [evalCx] using htr_c.1
            · simpa [evalCx] using htr_c.2
          rw [evalCx_cxSumList, List.map_map, list_map_range_sum] at htr_cx
          have hsum : ∑ i : Fin NI, α (finFunctionFinEquiv.symm i) (finFunctionFinEquiv.symm i) = 1 := by
            simpa [ha_eval] using htr_cx
          rwa [Equiv.sum_comp finFunctionFinEquiv.symm (fun σ => α σ σ)] at hsum
      · -- `SatisfiesEq14`
        rw [holdsCode_cForallN] at h14_c
        intro X
        let vx : Fin (2 * (NJ * NJ)) → ℝ := fun idx =>
          let flat := idx.val / 2
          let i : Fin NJ := ⟨flat / NJ, Nat.div_lt_of_lt_mul (by dsimp only [flat]; have := idx.isLt; omega)⟩
          let j : Fin NJ := ⟨flat % NJ, Nat.mod_lt _ (Nat.pow_pos hd0)⟩
          let z := X (finFunctionFinEquiv.symm i) (finFunctionFinEquiv.symm j)
          if idx.val % 2 = 0 then z.re else z.im
        have hstep := h14_c vx
        let env3 := prependVec vx env2
        have hp3 : ∀ i j : Fin Nr,
            evalCx env3 (cxVarAt (2 * (Nr * Nr) + 2 * (NI * NI) + 2 * (NJ * NJ)) 0 (i.val * Nr + j.val)) =
              pHat (finFunctionFinEquiv.symm i) (finFunctionFinEquiv.symm j) := fun i j => by
          rw [evalCx_cxVarAt_outer (by have := i.isLt; have := j.isLt; nlinarith) vx env2]
          exact hp_eval i j
        have ha3 : ∀ i j : Fin NI,
            evalCx env3 (cxVarAt (2 * (Nr * Nr) + 2 * (NI * NI) + 2 * (NJ * NJ)) (2 * (Nr * Nr)) (i.val * NI + j.val)) =
              α (finFunctionFinEquiv.symm i) (finFunctionFinEquiv.symm j) := fun i j => by
          rw [evalCx_cxVarAt_outer (by have := i.isLt; have := j.isLt; nlinarith) vx env2]
          exact ha_eval i j
        have hx3 : ∀ i j : Fin NJ,
            evalCx env3 (cxVarAt (2 * (Nr * Nr) + 2 * (NI * NI) + 2 * (NJ * NJ)) (2 * (Nr * Nr) + 2 * (NI * NI)) (i.val * NJ + j.val)) =
              X (finFunctionFinEquiv.symm i) (finFunctionFinEquiv.symm j) := fun i j => by
          have h1 := evalCx_cxVarAt_prepend (base := 2 * (Nr * Nr) + 2 * (NI * NI)) (N := NJ * NJ) vx env2
            ⟨i.val * NJ + j.val, by have := i.isLt; have := j.isLt; nlinarith⟩
          rw [h1]
          apply Complex.ext <;>
          · dsimp only [vx]
            have hdiv1 : (2 * (i.val * NJ + j.val)) / 2 = i.val * NJ + j.val := by omega
            have hdiv2 : (2 * (i.val * NJ + j.val) + 1) / 2 = i.val * NJ + j.val := by omega
            have hmod1 : (2 * (i.val * NJ + j.val)) % 2 = 0 := by omega
            have hmod2 : (2 * (i.val * NJ + j.val) + 1) % 2 = 1 := by omega
            have hq : (i.val * NJ + j.val) / NJ = i.val := by
              rw [mul_comm i.val NJ, Nat.mul_add_div (Nat.pow_pos hd0), Nat.div_eq_of_lt j.isLt, add_zero]
            have hrm' : (i.val * NJ + j.val) % NJ = j.val := by
              rw [mul_comm i.val NJ, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
            simp [hdiv1, hdiv2, hmod1, hmod2, hq, hrm']
        have hembed_eval : ∀ {off lenSub : ℕ} (hoff : off + lenSub ≤ lenI)
            (M : ℕ → ℕ → CxCode) (A : LocalObs d lenSub),
            (∀ i j : Fin (d ^ lenSub), evalCx env3 (M i.val j.val) =
              A (finFunctionFinEquiv.symm i) (finFunctionFinEquiv.symm j)) →
            ∀ a b : Fin NI, evalCx env3 (cEmbedEntry d off lenSub M a.val b.val) =
              embedSubinterval off hoff A (finFunctionFinEquiv.symm a) (finFunctionFinEquiv.symm b) := by
          intro off lenSub hoff M A hMA a b
          unfold cEmbedEntry embedSubinterval
          have hiff := finFunctionFinEquiv_outside_eq_iff hd0 hoff a b
          by_cases hc : a.val % d ^ off = b.val % d ^ off ∧ a.val / d ^ (off + lenSub) = b.val / d ^ (off + lenSub)
          · rw [if_pos (by simp [hc.1, hc.2]), if_pos (hiff.mpr hc)]
            have ha_lt : (a.val / d ^ off) % d ^ lenSub < d ^ lenSub := Nat.mod_lt _ (Nat.pow_pos hd0)
            have hb_lt : (b.val / d ^ off) % d ^ lenSub < d ^ lenSub := Nat.mod_lt _ (Nat.pow_pos hd0)
            rw [hMA ⟨_, ha_lt⟩ ⟨_, hb_lt⟩]
            congr 1
            · apply finFunctionFinEquiv.injective; rw [Equiv.apply_symm_apply]
              apply Fin.ext; exact (finFunctionFinEquiv_subinterval_slice hd0 hoff a).symm
            · apply finFunctionFinEquiv.injective; rw [Equiv.apply_symm_apply]
              apply Fin.ext; exact (finFunctionFinEquiv_subinterval_slice hd0 hoff b).symm
          · have hbf : (decide (a.val % d ^ off = b.val % d ^ off) &&
                decide (a.val / d ^ (off + lenSub) = b.val / d ^ (off + lenSub))) = false := by
              by_cases h1 : a.val % d ^ off = b.val % d ^ off
              · have h2 : a.val / d ^ (off + lenSub) ≠ b.val / d ^ (off + lenSub) := fun h2 => hc ⟨h1, h2⟩
                simp [h1, h2]
              · simp [h1]
            rw [if_neg (by simp [hbf]), if_neg (fun h => hc (hiff.mp h)), evalCx_cxZero]
        have hmul_eval : ∀ (M1 M2 : ℕ → ℕ → CxCode) (A1 A2 : LocalObs d lenI),
            (∀ a b : Fin NI, evalCx env3 (M1 a.val b.val) = A1 (finFunctionFinEquiv.symm a) (finFunctionFinEquiv.symm b)) →
            (∀ a b : Fin NI, evalCx env3 (M2 a.val b.val) = A2 (finFunctionFinEquiv.symm a) (finFunctionFinEquiv.symm b)) →
            ∀ a b : Fin NI, evalCx env3 (cMatMulEntry NI M1 M2 a.val b.val) =
              (A1 * A2) (finFunctionFinEquiv.symm a) (finFunctionFinEquiv.symm b) := by
          intro M1 M2 A1 A2 h1 h2 a b
          unfold cMatMulEntry
          rw [evalCx_cxSumList, List.map_map, list_map_range_sum, Matrix.mul_apply,
            ← Equiv.sum_comp finFunctionFinEquiv.symm]
          refine Finset.sum_congr rfl (fun k _ => ?_)
          simp only [Function.comp_def, evalCx_cxMul, h1 a k, h2 k b]
        have hdens_eval : ∀ (M : ℕ → ℕ → CxCode) (A : LocalObs d lenI),
            (∀ a b : Fin NI, evalCx env3 (M a.val b.val) = A (finFunctionFinEquiv.symm a) (finFunctionFinEquiv.symm b)) →
            evalCx env3 (cDensityEval NI (fun a b => cxVarAt (2 * (Nr * Nr) + 2 * (NI * NI) + 2 * (NJ * NJ)) (2 * (Nr * Nr)) (a * NI + b)) M) =
              densityEval α A := by
          intro M A hM
          unfold cDensityEval densityEval Matrix.trace Matrix.diag
          rw [evalCx_cxSumList, List.map_flatMap]
          have hsum := list_flatMap_range_sum NI (fun a b =>
            evalCx env3 (cxMul (cxVarAt (2 * (Nr * Nr) + 2 * (NI * NI) + 2 * (NJ * NJ)) (2 * (Nr * Nr)) (a * NI + b)) (M b a)))
          simp only [List.map_map, Function.comp_def] at hsum ⊢
          rw [hsum, ← Equiv.sum_comp finFunctionFinEquiv.symm]
          refine Finset.sum_congr rfl (fun a _ => ?_)
          rw [Matrix.mul_apply, ← Equiv.sum_comp finFunctionFinEquiv.symm]
          refine Finset.sum_congr rfl (fun b _ => by rw [evalCx_cxMul, ha3 a b, hM b a])
        let dep3 := 2 * (Nr * Nr) + 2 * (NI * NI) + 2 * (NJ * NJ)
        let offX := 2 * (Nr * Nr) + 2 * (NI * NI)
        let xeAt (a b : ℕ) : CxCode := cEmbedEntry d m (2 * m + 1) (fun i j => cxVarAt dep3 offX (i * NJ + j)) a b
        let xeHAt (a b : ℕ) : CxCode := cxConj (xeAt b a)
        let hjAt (a b : ℕ) : CxCode := cxSumList ((List.range (2 * m + r)).map (fun j =>
          cEmbedEntry d (m - (r - 1) + j) r (fun i k => cxVarAt dep3 0 (i * Nr + k)) a b))
        let commAt (a b : ℕ) : CxCode := cxSub (cMatMulEntry NI hjAt xeAt a b) (cMatMulEntry NI xeAt hjAt a b)
        have hxe_eval : ∀ a b : Fin NI,
            evalCx env3 (xeAt a.val b.val) =
              shiftEmbed m (2 * m + 1) m X (finFunctionFinEquiv.symm a) (finFunctionFinEquiv.symm b) := by
          intro a b; rw [shiftEmbed_eq_embedSubinterval]; exact hembed_eval (by omega) _ X hx3 a b
        have hxeH_eval : ∀ a b : Fin NI,
            evalCx env3 (xeHAt a.val b.val) =
              (shiftEmbed m (2 * m + 1) m X)ᴴ (finFunctionFinEquiv.symm a) (finFunctionFinEquiv.symm b) := by
          intro a b; rw [evalCx_cxConj, hxe_eval b a]; rfl
        have hhj_eval : ∀ a b : Fin NI,
            evalCx env3 (hjAt a.val b.val) =
              meetingHamOnI d r m hr (le_of_lt hrm) pHat (finFunctionFinEquiv.symm a) (finFunctionFinEquiv.symm b) := by
          intro a b
          rw [evalCx_cxSumList, List.map_map, list_map_range_sum, meetingHamOnI, Matrix.sum_apply]
          exact Finset.sum_congr rfl (fun j _ => hembed_eval (commOnI_bound hr (le_of_lt hrm) j) _ pHat hp3 a b)
        have hcomm_eval : ∀ a b : Fin NI,
            evalCx env3 (commAt a.val b.val) =
              commOnI d r m hr (le_of_lt hrm) pHat X (finFunctionFinEquiv.symm a) (finFunctionFinEquiv.symm b) := by
          intro a b
          rw [evalCx_cxSub, hmul_eval _ _ _ _ hhj_eval hxe_eval a b,
            hmul_eval _ _ _ _ hxe_eval hhj_eval a b]; rfl
        have hE_eq := hdens_eval _ _ (hmul_eval _ _ _ _ hxeH_eval hcomm_eval)
        have hXX_eq := hdens_eval _ _ (hmul_eval _ _ _ _ hxeH_eval hxe_eval)
        have hX_eq := hdens_eval _ _ hxe_eval
        simp only [holdsCode_cAnd, holdsCode_cEq, holdsCode_cLe, evalTerm_cZero, evalTerm_cMul,
          evalTerm_cConst, decodeRatCode_codeRat, evalTerm_cSub, evalTerm_cxNormSq] at hstep
        have hE_re : evalTerm env3 (cDensityEval NI (fun a b => cxVarAt dep3 (2 * (Nr * Nr)) (a * NI + b))
            (cMatMulEntry NI xeHAt commAt)).1 = (densityEval α ((shiftEmbed m (2 * m + 1) m X)ᴴ *
            commOnI d r m hr (le_of_lt hrm) pHat X)).re := by
          have := congrArg Complex.re hE_eq; simpa [evalCx] using this
        have hE_im : evalTerm env3 (cDensityEval NI (fun a b => cxVarAt dep3 (2 * (Nr * Nr)) (a * NI + b))
            (cMatMulEntry NI xeHAt commAt)).2 = (densityEval α ((shiftEmbed m (2 * m + 1) m X)ᴴ *
            commOnI d r m hr (le_of_lt hrm) pHat X)).im := by
          have := congrArg Complex.im hE_eq; simpa [evalCx] using this
        have hXX_re : evalTerm env3 (cDensityEval NI (fun a b => cxVarAt dep3 (2 * (Nr * Nr)) (a * NI + b))
            (cMatMulEntry NI xeHAt xeAt)).1 = (densityEval α ((shiftEmbed m (2 * m + 1) m X)ᴴ *
            shiftEmbed m (2 * m + 1) m X)).re := by
          have := congrArg Complex.re hXX_eq; simpa [evalCx] using this
        change evalTerm env3 (cDensityEval NI (fun a b => cxVarAt dep3 (2 * (Nr * Nr)) (a * NI + b))
            (cMatMulEntry NI xeHAt commAt)).2 = 0 ∧ _ at hstep
        rw [hE_im, hE_re, hXX_re, hX_eq] at hstep
        exact hstep
  · have hcond : (decide (2 ≤ d) && decide (1 ≤ r) && decide (r < m) && decide (0 < u)) = false := by
      cases h1 : decide (2 ≤ d) <;> cases h2 : decide (1 ≤ r) <;>
        cases h3 : decide (r < m) <;> cases h4 : decide (0 < u)
      all_goals try rfl
      exact absurd ⟨of_decide_eq_true h1, of_decide_eq_true h2, of_decide_eq_true h3, of_decide_eq_true h4⟩ hguard
    rw [if_neg (by simp [hcond])]
    simp only [holdsCode_cFalse, false_iff]
    rintro ⟨hd, hr, hrm, hu, _⟩
    exact hguard ⟨hd, hr, hrm, hu⟩

/-! ### Part 4: Four Semantic Upper & Upper-Threshold Deductions (given `rcf : RCFDecider`, zero physics inputs) -/

/-- Helper: any sequence `pSeq m ∈ name.box m` converges to `spec.p` when `NamesInteraction spec name`. -/
theorem box_seq_tendsto_spec_p (spec : SpinChainSpec) (name : EntryName spec.d spec.r)
    (hname : NamesInteraction spec name)
    (pSeq : ℕ → LocalObs spec.d spec.r)
    (hp : ∀ m, ∀ σ τ, (name.box m σ τ).Mem (pSeq m σ τ)) :
    Tendsto pSeq atTop (nhds spec.p) := by
  refine tendsto_pi_nhds.mpr (fun σ => tendsto_pi_nhds.mpr (fun τ => ?_))
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hpow : Tendsto (fun m : ℕ => (2 : ℝ) * ((1 / 2 : ℝ) ^ m)) atTop (nhds 0) := by
    have h1 : Tendsto (fun m : ℕ => (1 / 2 : ℝ) ^ m) atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa using h1.const_mul 2
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hpow) ε hε
  refine ⟨N, fun m hm => ?_⟩
  have h1 := hp m σ τ
  have h2 := hname m σ τ
  have hwre : ((name.box m σ τ).hiRe : ℝ) - ((name.box m σ τ).loRe : ℝ) ≤ (1 / 2 : ℝ) ^ m := by
    have hq := name.width_re m σ τ
    have hqR : (((name.box m σ τ).hiRe - (name.box m σ τ).loRe : ℚ) : ℝ) ≤ (((1 / 2 : ℚ) ^ m : ℚ) : ℝ) := by
      exact_mod_cast hq
    simpa using hqR
  have hwim : ((name.box m σ τ).hiIm : ℝ) - ((name.box m σ τ).loIm : ℝ) ≤ (1 / 2 : ℝ) ^ m := by
    have hq := name.width_im m σ τ
    have hqR : (((name.box m σ τ).hiIm - (name.box m σ τ).loIm : ℚ) : ℝ) ≤ (((1 / 2 : ℚ) ^ m : ℚ) : ℝ) := by
      exact_mod_cast hq
    simpa using hqR
  have hdre : |(pSeq m σ τ - spec.p σ τ).re| ≤ (1 / 2 : ℝ) ^ m := by
    rw [Complex.sub_re, abs_le]; constructor <;> linarith [h1.1, h1.2.1, h2.1, h2.2.1]
  have hdim : |(pSeq m σ τ - spec.p σ τ).im| ≤ (1 / 2 : ℝ) ^ m := by
    rw [Complex.sub_im, abs_le]; constructor <;> linarith [h1.2.2.1, h1.2.2.2, h2.2.2.1, h2.2.2.2]
  have hnorm_le : ‖pSeq m σ τ - spec.p σ τ‖ ≤ |(pSeq m σ τ - spec.p σ τ).re| + |(pSeq m σ τ - spec.p σ τ).im| :=
    Complex.norm_le_abs_re_add_abs_im _
  have hlt : (2 : ℝ) * ((1 / 2 : ℝ) ^ m) < ε := by
    have h0 := hN m hm
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h0
    exact h0
  rw [dist_eq_norm]
  linarith

/-- **Semantic `upper_sound`** (given `rcf : RCFDecider`, zero physics inputs). -/
theorem canonical_upper_sound (rcf : RCFDecider)
    (spec : SpinChainSpec) (name : EntryName spec.d spec.r) (hname : NamesInteraction spec name)
    (ω : InfiniteLineState spec.d) (hω : IsGroundState spec ω)
    (u : ℚ) (_hu : 0 < u) (m : ℕ)
    (hacc : rcf.decide (canonicalEncodeUpper spec.d spec.r (name.box m) u m) = true) :
    bulkGap spec ω < (u : ℝ) := by
  have hholds := (rcf.sound_complete _).mp hacc
  obtain ⟨_hd, _hr, hrm, _hu', hinf⟩ := (canonicalEncodeUpper_holds_iff _ _ _ _ _).mp hholds
  by_contra hge
  push Not at hge
  apply hinf
  refine ⟨spec.p, stateDensityMatrix ω (-(2 * (m : ℤ))) (m + (2 * m + 1) + m),
    hname m, spec.hp_herm, stateDensityMatrix_isDensityMatrix ω _ _,
    line_state_satisfies_eq14 spec ω hω (u : ℝ) hge m (le_of_lt hrm)⟩

/-- **Semantic `upper_complete`** (given `rcf : RCFDecider`, a valid name, a unique ground state, and `bulkGap spec ω < u`). -/
theorem canonical_upper_complete (rcf : RCFDecider)
    (spec : SpinChainSpec) (name : EntryName spec.d spec.r) (hname : NamesInteraction spec name)
    (ω : InfiniteLineState spec.d) (hω : IsGroundState spec ω) (huniq : HasUniqueGroundState spec)
    (u : ℚ) (hlt : bulkGap spec ω < (u : ℝ)) :
    ∃ m : ℕ, rcf.decide (canonicalEncodeUpper spec.d spec.r (name.box m) u m) = true := by
  have hgap_nn : 0 ≤ bulkGap spec ω := by
    unfold bulkGap
    exact Real.sInf_nonneg (fun v hv => by
      rcases hv with ⟨a, len, X, hvar, rfl⟩
      exact div_nonneg (hω a len X).2 (le_of_lt hvar))
  have hu_posR : (0 : ℝ) < (u : ℝ) := lt_of_le_of_lt hgap_nn hlt
  have hu_pos : 0 < u := by exact_mod_cast hu_posR
  by_contra hno
  push Not at hno
  have hex : ∀ k : ℕ,
      ∃ (pHat : LocalObs spec.d spec.r)
        (α : LocalObs spec.d ((spec.r + 1 + k) + (2 * (spec.r + 1 + k) + 1) + (spec.r + 1 + k))),
        (∀ σ τ, (name.box (spec.r + 1 + k) σ τ).Mem (pHat σ τ)) ∧
        IsDensityMatrix α ∧
        SatisfiesEq14 spec.d spec.r (spec.r + 1 + k) spec.hr (by omega) pHat α (u : ℝ) := by
    intro k
    have hfalse : ¬ (canonicalEncodeUpper spec.d spec.r (name.box (spec.r + 1 + k)) u (spec.r + 1 + k)).Holds (fun _ => 0) := by
      intro hholds
      exact hno (spec.r + 1 + k) ((rcf.sound_complete _).mpr hholds)
    rw [canonicalEncodeUpper_holds_iff] at hfalse
    have hnot_inf : ¬ (¬ ∃ (pHat : LocalObs spec.d spec.r)
        (α : LocalObs spec.d ((spec.r + 1 + k) + (2 * (spec.r + 1 + k) + 1) + (spec.r + 1 + k))),
        (∀ σ τ, (name.box (spec.r + 1 + k) σ τ).Mem (pHat σ τ)) ∧
        pHat.IsHermitian ∧ IsDensityMatrix α ∧
        SatisfiesEq14 spec.d spec.r (spec.r + 1 + k) spec.hr (by omega) pHat α (u : ℝ)) :=
      fun hinf => hfalse ⟨spec.hd, spec.hr, by omega, hu_pos, hinf⟩
    push Not at hnot_inf
    rcases hnot_inf with ⟨pHat, α, hmem, _hpH, hαD, h14⟩
    exact ⟨pHat, α, hmem, hαD, h14⟩
  choose pSeq αSeq hp_mem hα_dens hα_eq14 using hex
  let mSeq : ℕ → ℕ := fun k => spec.r + 1 + k
  have hm_top : Tendsto mSeq atTop atTop :=
    tendsto_atTop_mono (fun k => by dsimp only [mSeq]; omega : ∀ k, k ≤ mSeq k) tendsto_id
  have hp_lim : Tendsto pSeq atTop (nhds spec.p) := by
    have hfull := box_seq_tendsto_spec_p spec name hname
      (fun m => if hm : spec.r + 1 ≤ m then pSeq (m - (spec.r + 1)) else spec.p)
      (fun m σ τ => by
        by_cases hm : spec.r + 1 ≤ m
        · simp only [hm, ↓reduceDIte]
          have h1 := hp_mem (m - (spec.r + 1)) σ τ
          have heq : spec.r + 1 + (m - (spec.r + 1)) = m := by omega
          rwa [heq] at h1
        · simp only [hm, ↓reduceDIte]; exact hname m σ τ)
    have hcomp := hfull.comp hm_top
    refine hcomp.congr (fun k => ?_)
    have hk : spec.r + 1 ≤ mSeq k := by dsimp only [mSeq]; omega
    simp only [Function.comp_apply, dif_pos hk]
    dsimp only [mSeq]
    rw [Nat.add_sub_cancel_left]
  obtain ⟨ω₀, hω₀, hgap_ge⟩ := diagonal_compactness_eq14 spec (u : ℝ) (le_of_lt hu_posR)
    mSeq (fun k => by dsimp only [mSeq]; omega) hm_top pSeq hp_lim αSeq hα_dens hα_eq14
  obtain ⟨ω', _, hunique⟩ := huniq
  have heq : ω₀ = ω := (hunique ω₀ hω₀).trans (hunique ω hω).symm
  rw [heq] at hgap_ge
  linarith

/-- **Semantic `threshold_upper_sound`** (given `rcf : RCFDecider`, zero physics inputs). -/
theorem canonical_threshold_upper_sound (rcf : RCFDecider)
    (spec : SpinChainSpec) (name : EntryName spec.d spec.r) (hname : NamesInteraction spec name)
    (u : ℚ) (s m₁ : ℕ)
    (hacc : (match canonicalEncodeThresholdUpper spec.d spec.r (name.box s) u s with
      | none => none
      | some (m', φ) => if rcf.decide φ then some m' else none) = some m₁)
    (n : ℕ) (hn : 1 ≤ n) (hsize : 16 * (m₁ + 1) ^ 2 ≤ n) (g : OnSiteSymmetry spec) :
    ringGap spec n hn g < (u : ℝ) := by
  unfold canonicalEncodeThresholdUpper encodeThresholdUpperCode at hacc
  dsimp only at hacc
  rw [isPosRatCodeBool_codeRat] at hacc
  by_cases hguard : (decide (2 ≤ spec.d) && decide (1 ≤ spec.r) && decide (spec.r < s) && decide (0 < u)) = true
  · rw [if_pos hguard] at hacc
    simp only [Option.map_some] at hacc
    split_ifs at hacc with hdec
    · simp only [Option.some.injEq] at hacc
      subst hacc
      have hholds := (rcf.sound_complete _).mp hdec
      obtain ⟨_hd, _hr, hrm, _hu, hinf⟩ := (canonicalEncodeUpper_holds_iff _ _ _ _ _).mp hholds
      by_contra hge
      push Not at hge
      have hsize' : s + (2 * s + 1) + s + 2 * spec.r ≤ n := by nlinarith
      obtain ⟨α, hα_dens, hα_eq14⟩ :=
        ring_marginal_satisfies_eq14 spec s (le_of_lt hrm) n hn hsize' g (u : ℝ) hge
      exact hinf ⟨spec.p, α, hname s, spec.hp_herm, hα_dens, hα_eq14⟩
  · rw [if_neg hguard] at hacc
    simp at hacc

/-- **Semantic `threshold_upper_complete`** (given `rcf : RCFDecider`, a valid name, a unique ground state, and `bulkGap spec ω < u`). -/
theorem canonical_threshold_upper_complete (rcf : RCFDecider)
    (spec : SpinChainSpec) (name : EntryName spec.d spec.r) (hname : NamesInteraction spec name)
    (ω : InfiniteLineState spec.d) (hω : IsGroundState spec ω) (huniq : HasUniqueGroundState spec)
    (u : ℚ) (hlt : bulkGap spec ω < (u : ℝ)) :
    ∃ s m₁ : ℕ,
      (match canonicalEncodeThresholdUpper spec.d spec.r (name.box s) u s with
        | none => none
        | some (m', φ) => if rcf.decide φ then some m' else none) = some m₁ := by
  obtain ⟨m, hm⟩ := canonical_upper_complete rcf spec name hname ω hω huniq u hlt
  have hholds := (rcf.sound_complete _).mp hm
  obtain ⟨hd, hr, hrm, hu, _⟩ := (canonicalEncodeUpper_holds_iff _ _ _ _ _).mp hholds
  refine ⟨m, m, ?_⟩
  unfold canonicalEncodeThresholdUpper encodeThresholdUpperCode
  dsimp only
  rw [isPosRatCodeBool_codeRat]
  have hcond : (decide (2 ≤ spec.d) && decide (1 ≤ spec.r) && decide (spec.r < m) && decide (0 < u)) = true := by
    simp [hd, hr, hrm, hu]
  rw [if_pos hcond]
  simp only [Option.map_some]
  change (if rcf.decide (canonicalEncodeUpper spec.d spec.r (name.box m) u m) then some m else none) = some m
  rw [hm]
  rfl

/-! ### Part 5: `Primrec` / `Computable` proofs for `encodeUpperCode` and `encodeThresholdUpperCode` -/

theorem primrec_cVarAt : Primrec₂ cVarAt :=
  primrec_cVar.comp (Primrec.nat_sub.comp (Primrec.nat_sub.comp Primrec.fst (Primrec.const 1)) Primrec.snd)

theorem primrec_cxVarAt : Primrec (fun p : (ℕ × ℕ) × ℕ => cxVarAt p.1.1 p.1.2 p.2) := by
  have hd : Primrec (fun p : (ℕ × ℕ) × ℕ => p.1.1) := Primrec.fst.comp Primrec.fst
  have hoff : Primrec (fun p : (ℕ × ℕ) × ℕ => p.1.2) := Primrec.snd.comp Primrec.fst
  have h2i : Primrec (fun p : (ℕ × ℕ) × ℕ => 2 * p.2) := Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd
  exact Primrec.pair
    (primrec_cVarAt.comp hd (Primrec.nat_add.comp hoff h2i))
    (primrec_cVarAt.comp hd (Primrec.nat_add.comp hoff (Primrec.nat_add.comp h2i (Primrec.const 1))))

theorem primrec_nat_pow : Primrec₂ (fun a b : ℕ => a ^ b) := by
  have h := Primrec.nat_rec' (f := fun p : ℕ × ℕ => p.2) Primrec.snd (Primrec.const 1)
    (show Primrec₂ (fun (p : ℕ × ℕ) (q : ℕ × ℕ) => q.2 * p.1) from
      Primrec.nat_mul.comp (Primrec.snd.comp Primrec.snd) (Primrec.fst.comp Primrec.fst))
  exact h.of_eq (fun p => by
    induction p.2 with
    | zero => rfl
    | succ k ih => simp only [Nat.pow_succ, ← ih])

theorem primrec_cEmbedEntry {α : Type*} [Primcodable α]
    {fd foff fr : α → ℕ} {fM : α → ℕ → ℕ → CxCode}
    (hd : Primrec fd) (hoff : Primrec foff) (hr : Primrec fr)
    (hM : Primrec (fun p : α × (ℕ × ℕ) => fM p.1 p.2.1 p.2.2)) :
    Primrec (fun p : α × (ℕ × ℕ) => cEmbedEntry (fd p.1) (foff p.1) (fr p.1) (fM p.1) p.2.1 p.2.2) := by
  have hd1 : Primrec (fun p : α × (ℕ × ℕ) => fd p.1) := hd.comp Primrec.fst
  have hoff1 : Primrec (fun p : α × (ℕ × ℕ) => foff p.1) := hoff.comp Primrec.fst
  have hr1 : Primrec (fun p : α × (ℕ × ℕ) => fr p.1) := hr.comp Primrec.fst
  have ha : Primrec (fun p : α × (ℕ × ℕ) => p.2.1) := Primrec.fst.comp Primrec.snd
  have hb : Primrec (fun p : α × (ℕ × ℕ) => p.2.2) := Primrec.snd.comp Primrec.snd
  have hpowOff : Primrec (fun p : α × (ℕ × ℕ) => fd p.1 ^ foff p.1) := primrec_nat_pow.comp hd1 hoff1
  have hpowOR : Primrec (fun p : α × (ℕ × ℕ) => fd p.1 ^ (foff p.1 + fr p.1)) :=
    primrec_nat_pow.comp hd1 (Primrec.nat_add.comp hoff1 hr1)
  have hpowR : Primrec (fun p : α × (ℕ × ℕ) => fd p.1 ^ fr p.1) := primrec_nat_pow.comp hd1 hr1
  have hc1 : PrimrecPred (fun p : α × (ℕ × ℕ) => p.2.1 % (fd p.1 ^ foff p.1) = p.2.2 % (fd p.1 ^ foff p.1)) :=
    Primrec.eq.comp (Primrec.nat_mod.comp ha hpowOff) (Primrec.nat_mod.comp hb hpowOff)
  have hc2 : PrimrecPred (fun p : α × (ℕ × ℕ) => p.2.1 / (fd p.1 ^ (foff p.1 + fr p.1)) = p.2.2 / (fd p.1 ^ (foff p.1 + fr p.1))) :=
    Primrec.eq.comp (Primrec.nat_div.comp ha hpowOR) (Primrec.nat_div.comp hb hpowOR)
  have hcond : PrimrecPred (fun p : α × (ℕ × ℕ) =>
      (decide (p.2.1 % (fd p.1 ^ foff p.1) = p.2.2 % (fd p.1 ^ foff p.1)) &&
       decide (p.2.1 / (fd p.1 ^ (foff p.1 + fr p.1)) = p.2.2 / (fd p.1 ^ (foff p.1 + fr p.1)))) = true) :=
    Primrec.eq.comp (Primrec.and.comp hc1.decide hc2.decide) (Primrec.const true)
  have hMsub : Primrec (fun p : α × (ℕ × ℕ) =>
      fM p.1 ((p.2.1 / fd p.1 ^ foff p.1) % fd p.1 ^ fr p.1) ((p.2.2 / fd p.1 ^ foff p.1) % fd p.1 ^ fr p.1)) :=
    hM.comp (Primrec.pair Primrec.fst
      (Primrec.pair (Primrec.nat_mod.comp (Primrec.nat_div.comp ha hpowOff) hpowR)
        (Primrec.nat_mod.comp (Primrec.nat_div.comp hb hpowOff) hpowR)))
  exact Primrec.ite hcond hMsub (Primrec.const cxZero)

theorem primrec_cMatMulEntry {α : Type*} [Primcodable α]
    {fN : α → ℕ} {fA fB : α → ℕ → ℕ → CxCode}
    (hN : Primrec fN)
    (hA : Primrec (fun p : α × (ℕ × ℕ) => fA p.1 p.2.1 p.2.2))
    (hB : Primrec (fun p : α × (ℕ × ℕ) => fB p.1 p.2.1 p.2.2)) :
    Primrec (fun p : α × (ℕ × ℕ) => cMatMulEntry (fN p.1) (fA p.1) (fB p.1) p.2.1 p.2.2) := by
  have hmap : Primrec (fun p : α × (ℕ × ℕ) =>
      (List.range (fN p.1)).map (fun k => cxMul (fA p.1 p.2.1 k) (fB p.1 k p.2.2))) :=
    Primrec.list_map (Primrec.list_range.comp (hN.comp Primrec.fst))
      (show Primrec₂ (fun (p : α × (ℕ × ℕ)) (k : ℕ) => cxMul (fA p.1 p.2.1 k) (fB p.1 k p.2.2)) from
        primrec_cxMul.comp
          (hA.comp (Primrec.pair (Primrec.fst.comp Primrec.fst)
            (Primrec.pair (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)) Primrec.snd)))
          (hB.comp (Primrec.pair (Primrec.fst.comp Primrec.fst)
            (Primrec.pair Primrec.snd (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))))))
  exact primrec_cxSumList.comp hmap

theorem primrec_cDensityEval {α : Type*} [Primcodable α]
    {fN : α → ℕ} {fα fA : α → ℕ → ℕ → CxCode}
    (hN : Primrec fN)
    (hα : Primrec (fun p : α × (ℕ × ℕ) => fα p.1 p.2.1 p.2.2))
    (hA : Primrec (fun p : α × (ℕ × ℕ) => fA p.1 p.2.1 p.2.2)) :
    Primrec (fun x : α => cDensityEval (fN x) (fα x) (fA x)) := by
  have hinner : Primrec₂ (fun (x : α) (a : ℕ) =>
      (List.range (fN x)).map (fun b => cxMul (fα x a b) (fA x b a))) :=
    Primrec.list_map (Primrec.list_range.comp (hN.comp Primrec.fst))
      (show Primrec₂ (fun (p : α × ℕ) (b : ℕ) => cxMul (fα p.1 p.2 b) (fA p.1 b p.2)) from
        primrec_cxMul.comp
          (hα.comp (Primrec.pair (Primrec.fst.comp Primrec.fst) (Primrec.pair (Primrec.snd.comp Primrec.fst) Primrec.snd)))
          (hA.comp (Primrec.pair (Primrec.fst.comp Primrec.fst) (Primrec.pair Primrec.snd (Primrec.snd.comp Primrec.fst)))))
  exact primrec_cxSumList.comp (Primrec.list_flatMap (Primrec.list_range.comp hN) hinner)

theorem primrec_cIsHermitian {α : Type*} [Primcodable α]
    {fN : α → ℕ} {fM : α → ℕ → ℕ → CxCode}
    (hN : Primrec fN)
    (hM : Primrec (fun p : α × (ℕ × ℕ) => fM p.1 p.2.1 p.2.2)) :
    Primrec (fun x : α => cIsHermitian (fN x) (fM x)) := by
  have hinner : Primrec₂ (fun (x : α) (i : ℕ) =>
      (List.range (fN x)).map (fun j =>
        cAnd (cEq (fM x i j).1 (fM x j i).1) (cEq (fM x i j).2 (cNeg (fM x j i).2)))) :=
    Primrec.list_map (Primrec.list_range.comp (hN.comp Primrec.fst))
      (show Primrec₂ (fun (p : α × ℕ) (j : ℕ) =>
          cAnd (cEq (fM p.1 p.2 j).1 (fM p.1 j p.2).1) (cEq (fM p.1 p.2 j).2 (cNeg (fM p.1 j p.2).2))) from
        let hMij := hM.comp (Primrec.pair (Primrec.fst.comp Primrec.fst) (Primrec.pair (Primrec.snd.comp Primrec.fst) Primrec.snd))
        let hMji := hM.comp (Primrec.pair (Primrec.fst.comp Primrec.fst) (Primrec.pair Primrec.snd (Primrec.snd.comp Primrec.fst)))
        primrec_cAnd.comp
          (primrec_cEq.comp (Primrec.fst.comp hMij) (Primrec.fst.comp hMji))
          (primrec_cEq.comp (Primrec.snd.comp hMij) (primrec_cNeg.comp (Primrec.snd.comp hMji))))
  exact primrec_cAndList.comp (Primrec.list_flatMap (Primrec.list_range.comp hN) hinner)

theorem primrec_cPosSemidef {α : Type*} [Primcodable α]
    {fN fdep : α → ℕ} {fM : α → ℕ → ℕ → ℕ → CxCode}
    (hN : Primrec fN) (hdep : Primrec fdep)
    (hM : Primrec (fun p : (α × ℕ) × (ℕ × ℕ) => fM p.1.1 p.1.2 p.2.1 p.2.2)) :
    Primrec (fun x : α => cPosSemidef (fN x) (fdep x) (fM x)) := by
  have hH : Primrec (fun x : α => cIsHermitian (fN x) (fM x (fdep x))) :=
    primrec_cIsHermitian hN (hM.comp (Primrec.pair (Primrec.pair Primrec.fst (hdep.comp Primrec.fst)) Primrec.snd))
  have hQ : Primrec (fun x : α => cQuadRe (fN x) (fdep x + 2 * fN x) (fdep x) (fM x (fdep x + 2 * fN x))) := by
    have hdep' : Primrec (fun x : α => fdep x + 2 * fN x) :=
      Primrec.nat_add.comp hdep (Primrec.nat_mul.comp (Primrec.const 2) hN)
    have hinner : Primrec₂ (fun (x : α) (i : ℕ) =>
        (List.range (fN x)).map (fun j =>
          cxMul (cxConj (cxVarAt (fdep x + 2 * fN x) (fdep x) i))
            (cxMul (fM x (fdep x + 2 * fN x) i j) (cxVarAt (fdep x + 2 * fN x) (fdep x) j)))) :=
      Primrec.list_map (Primrec.list_range.comp (hN.comp Primrec.fst))
        (show Primrec₂ (fun (p : α × ℕ) (j : ℕ) =>
            cxMul (cxConj (cxVarAt (fdep p.1 + 2 * fN p.1) (fdep p.1) p.2))
              (cxMul (fM p.1 (fdep p.1 + 2 * fN p.1) p.2 j) (cxVarAt (fdep p.1 + 2 * fN p.1) (fdep p.1) j))) from
          let hx := Primrec.fst.comp Primrec.fst
          let hi := Primrec.snd.comp Primrec.fst
          let hj := Primrec.snd
          let hvi := primrec_cxVarAt.comp (Primrec.pair (Primrec.pair (hdep'.comp hx) (hdep.comp hx)) hi)
          let hvj := primrec_cxVarAt.comp (Primrec.pair (Primrec.pair (hdep'.comp hx) (hdep.comp hx)) hj)
          let hMij := hM.comp (Primrec.pair (Primrec.pair hx (hdep'.comp hx)) (Primrec.pair hi hj))
          primrec_cxMul.comp (primrec_cxConj.comp hvi) (primrec_cxMul.comp hMij hvj))
    exact Primrec.fst.comp (primrec_cxSumList.comp (Primrec.list_flatMap (Primrec.list_range.comp hN) hinner))
  exact primrec_cAnd.comp hH
    (primrec_cForallN.comp (Primrec.nat_mul.comp (Primrec.const 2) hN)
      (primrec_cLe.comp (Primrec.const cZero) hQ))

theorem primrec_cInBoxTable {α : Type*} [Primcodable α]
    {fN fdep foff : α → ℕ} {fbox : α → List ℕ}
    (hN : Primrec fN) (hdep : Primrec fdep) (hoff : Primrec foff) (hbox : Primrec fbox) :
    Primrec (fun x : α => cInBoxTable (fN x) (fdep x) (foff x) (fbox x)) := by
  have hinner : Primrec₂ (fun (x : α) (i : ℕ) =>
      (List.range (fN x)).map (fun j =>
        let bCode := (fbox x).getD (i * fN x + j) (codeBox (RatComplexBox.ofInt 0))
        let rePair := (Nat.unpair bCode).1
        let imPair := (Nat.unpair bCode).2
        let z := cxVarAt (fdep x) (foff x) (i * fN x + j)
        cAnd (cAnd (cLe (cConst (Nat.unpair rePair).1) z.1) (cLe z.1 (cConst (Nat.unpair rePair).2)))
             (cAnd (cLe (cConst (Nat.unpair imPair).1) z.2) (cLe z.2 (cConst (Nat.unpair imPair).2))))) :=
    Primrec.list_map (Primrec.list_range.comp (hN.comp Primrec.fst))
      (show Primrec₂ (fun (p : α × ℕ) (j : ℕ) =>
          let bCode := (fbox p.1).getD (p.2 * fN p.1 + j) (codeBox (RatComplexBox.ofInt 0))
          let rePair := (Nat.unpair bCode).1
          let imPair := (Nat.unpair bCode).2
          let z := cxVarAt (fdep p.1) (foff p.1) (p.2 * fN p.1 + j)
          cAnd (cAnd (cLe (cConst (Nat.unpair rePair).1) z.1) (cLe z.1 (cConst (Nat.unpair rePair).2)))
               (cAnd (cLe (cConst (Nat.unpair imPair).1) z.2) (cLe z.2 (cConst (Nat.unpair imPair).2)))) from
        let hx := Primrec.fst.comp Primrec.fst
        let hi := Primrec.snd.comp Primrec.fst
        let hj := Primrec.snd
        let hidx := Primrec.nat_add.comp (Primrec.nat_mul.comp hi (hN.comp hx)) hj
        let hb := (Primrec.list_getD (codeBox (RatComplexBox.ofInt 0))).comp (hbox.comp hx) hidx
        let hre := Primrec.fst.comp (Primrec.unpair.comp hb)
        let him := Primrec.snd.comp (Primrec.unpair.comp hb)
        let hz := primrec_cxVarAt.comp (Primrec.pair (Primrec.pair (hdep.comp hx) (hoff.comp hx)) hidx)
        primrec_cAnd.comp
          (primrec_cAnd.comp
            (primrec_cLe.comp (primrec_cConst.comp (Primrec.fst.comp (Primrec.unpair.comp hre))) (Primrec.fst.comp hz))
            (primrec_cLe.comp (Primrec.fst.comp hz) (primrec_cConst.comp (Primrec.snd.comp (Primrec.unpair.comp hre)))))
          (primrec_cAnd.comp
            (primrec_cLe.comp (primrec_cConst.comp (Primrec.fst.comp (Primrec.unpair.comp him))) (Primrec.snd.comp hz))
            (primrec_cLe.comp (Primrec.snd.comp hz) (primrec_cConst.comp (Primrec.snd.comp (Primrec.unpair.comp him))))))
  exact primrec_cAndList.comp (Primrec.list_flatMap (Primrec.list_range.comp hN) hinner)

/-- Helper `Primrec` lemmas for the named subcomponents of `encodeUpperCode`,
working on a single packed `meta : ℕ = Nat.pair (Nat.pair d r) (Nat.pair uCode m)` so
`Primcodable` instance resolution stays shallow and instant. -/
private def uD (k : ℕ) : ℕ := (Nat.unpair (Nat.unpair k).1).1
private def uR (k : ℕ) : ℕ := (Nat.unpair (Nat.unpair k).1).2
private def uCode (k : ℕ) : ℕ := (Nat.unpair (Nat.unpair k).2).1
private def uM (k : ℕ) : ℕ := (Nat.unpair (Nat.unpair k).2).2
private def uNr (k : ℕ) : ℕ := uD k ^ uR k
private def uNI (k : ℕ) : ℕ := uD k ^ (uM k + (2 * uM k + 1) + uM k)
private def uNJ (k : ℕ) : ℕ := uD k ^ (2 * uM k + 1)
private def uOffA (k : ℕ) : ℕ := 2 * (uNr k * uNr k)
private def uDep2 (k : ℕ) : ℕ := uOffA k + 2 * (uNI k * uNI k)
private def uDep3 (k : ℕ) : ℕ := uDep2 k + 2 * (uNJ k * uNJ k)

private def uPAt3 (k a b : ℕ) : CxCode := cxVarAt (uDep3 k) 0 (a * uNr k + b)
private def uAAt3 (k a b : ℕ) : CxCode := cxVarAt (uDep3 k) (uOffA k) (a * uNI k + b)
private def uXAt3 (k a b : ℕ) : CxCode := cxVarAt (uDep3 k) (uDep2 k) (a * uNJ k + b)
private def uXeAt (k a b : ℕ) : CxCode := cEmbedEntry (uD k) (uM k) (2 * uM k + 1) (uXAt3 k) a b
private def uXeHAt (k a b : ℕ) : CxCode := cxConj (uXeAt k b a)
private def uHjAt (k a b : ℕ) : CxCode :=
  cxSumList ((List.range (2 * uM k + uR k)).map (fun j =>
    cEmbedEntry (uD k) (uM k - (uR k - 1) + j) (uR k) (uPAt3 k) a b))
private def uCommAt (k a b : ℕ) : CxCode :=
  cxSub (cMatMulEntry (uNI k) (uHjAt k) (uXeAt k) a b) (cMatMulEntry (uNI k) (uXeAt k) (uHjAt k) a b)

private theorem primrec_uD : Primrec uD :=
  Primrec.fst.comp (Primrec.unpair.comp (Primrec.fst.comp Primrec.unpair))
private theorem primrec_uR : Primrec uR :=
  Primrec.snd.comp (Primrec.unpair.comp (Primrec.fst.comp Primrec.unpair))
private theorem primrec_uCode : Primrec uCode :=
  Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair))
private theorem primrec_uM : Primrec uM :=
  Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair))
private theorem primrec_uNr : Primrec uNr := primrec_nat_pow.comp primrec_uD primrec_uR
private theorem primrec_uNI : Primrec uNI :=
  primrec_nat_pow.comp primrec_uD
    (Primrec.nat_add.comp (Primrec.nat_add.comp primrec_uM
      (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) primrec_uM) (Primrec.const 1))) primrec_uM)
private theorem primrec_uNJ : Primrec uNJ :=
  primrec_nat_pow.comp primrec_uD
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) primrec_uM) (Primrec.const 1))
private theorem primrec_uOffA : Primrec uOffA :=
  Primrec.nat_mul.comp (Primrec.const 2) (Primrec.nat_mul.comp primrec_uNr primrec_uNr)
private theorem primrec_uDep2 : Primrec uDep2 :=
  Primrec.nat_add.comp primrec_uOffA
    (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.nat_mul.comp primrec_uNI primrec_uNI))
private theorem primrec_uDep3 : Primrec uDep3 :=
  Primrec.nat_add.comp primrec_uDep2
    (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.nat_mul.comp primrec_uNJ primrec_uNJ))

private theorem primrec_uPAt3 : Primrec (fun p : ℕ × (ℕ × ℕ) => uPAt3 p.1 p.2.1 p.2.2) :=
  (primrec_cxVarAt.comp (Primrec.pair (Primrec.pair (primrec_uDep3.comp Primrec.fst) (Primrec.const 0))
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.fst.comp Primrec.snd) (primrec_uNr.comp Primrec.fst))
      (Primrec.snd.comp Primrec.snd)))).of_eq (fun _ => rfl)

private theorem primrec_uAAt3 : Primrec (fun p : ℕ × (ℕ × ℕ) => uAAt3 p.1 p.2.1 p.2.2) :=
  (primrec_cxVarAt.comp (Primrec.pair (Primrec.pair (primrec_uDep3.comp Primrec.fst) (primrec_uOffA.comp Primrec.fst))
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.fst.comp Primrec.snd) (primrec_uNI.comp Primrec.fst))
      (Primrec.snd.comp Primrec.snd)))).of_eq (fun _ => rfl)

private theorem primrec_uXAt3 : Primrec (fun p : ℕ × (ℕ × ℕ) => uXAt3 p.1 p.2.1 p.2.2) :=
  (primrec_cxVarAt.comp (Primrec.pair (Primrec.pair (primrec_uDep3.comp Primrec.fst) (primrec_uDep2.comp Primrec.fst))
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.fst.comp Primrec.snd) (primrec_uNJ.comp Primrec.fst))
      (Primrec.snd.comp Primrec.snd)))).of_eq (fun _ => rfl)

private theorem primrec_uXeAt : Primrec (fun p : ℕ × (ℕ × ℕ) => uXeAt p.1 p.2.1 p.2.2) :=
  (primrec_cEmbedEntry primrec_uD primrec_uM
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) primrec_uM) (Primrec.const 1))
    primrec_uXAt3).of_eq (fun _ => rfl)

private theorem primrec_uXeHAt : Primrec (fun p : ℕ × (ℕ × ℕ) => uXeHAt p.1 p.2.1 p.2.2) :=
  (primrec_cxConj.comp (primrec_uXeAt.comp
    (Primrec.pair Primrec.fst (Primrec.pair (Primrec.snd.comp Primrec.snd) (Primrec.fst.comp Primrec.snd))))).of_eq (fun _ => rfl)

private theorem primrec_uHjAt : Primrec (fun p : ℕ × (ℕ × ℕ) => uHjAt p.1 p.2.1 p.2.2) := by
  have hM : Primrec (fun q : (ℕ × ℕ) × (ℕ × ℕ) => uPAt3 q.1.1 q.2.1 q.2.2) :=
    (primrec_uPAt3.comp (Primrec.pair (Primrec.fst.comp Primrec.fst) Primrec.snd)).of_eq (fun _ => rfl)
  have hstep : Primrec (fun q : (ℕ × ℕ) × (ℕ × ℕ) =>
      cEmbedEntry (uD q.1.1) (uM q.1.1 - (uR q.1.1 - 1) + q.1.2) (uR q.1.1) (uPAt3 q.1.1) q.2.1 q.2.2) :=
    (primrec_cEmbedEntry (fM := fun (q : ℕ × ℕ) a b => uPAt3 q.1 a b)
      (primrec_uD.comp Primrec.fst)
      (Primrec.nat_add.comp
        (Primrec.nat_sub.comp (primrec_uM.comp Primrec.fst) (Primrec.nat_sub.comp (primrec_uR.comp Primrec.fst) (Primrec.const 1)))
        Primrec.snd)
      (primrec_uR.comp Primrec.fst) hM).of_eq (fun _ => rfl)
  exact (primrec_cxSumList.comp (Primrec.list_map
    (Primrec.list_range.comp (Primrec.nat_add.comp
      (Primrec.nat_mul.comp (Primrec.const 2) (primrec_uM.comp Primrec.fst)) (primrec_uR.comp Primrec.fst)))
    (show Primrec₂ (fun (p : ℕ × (ℕ × ℕ)) (j : ℕ) =>
        cEmbedEntry (uD p.1) (uM p.1 - (uR p.1 - 1) + j) (uR p.1) (uPAt3 p.1) p.2.1 p.2.2) from
      (hstep.comp (Primrec.pair (Primrec.pair (Primrec.fst.comp Primrec.fst) Primrec.snd) (Primrec.snd.comp Primrec.fst))).of_eq (fun _ => rfl)))).of_eq (fun _ => rfl)

private theorem primrec_uCommAt : Primrec (fun p : ℕ × (ℕ × ℕ) => uCommAt p.1 p.2.1 p.2.2) :=
  (primrec_cxSub.comp
    (primrec_cMatMulEntry primrec_uNI primrec_uHjAt primrec_uXeAt)
    (primrec_cMatMulEntry primrec_uNI primrec_uXeAt primrec_uHjAt)).of_eq (fun _ => rfl)

private def uEq14 (k : ℕ) : ℕ :=
  let heV := cDensityEval (uNI k) (uAAt3 k) (cMatMulEntry (uNI k) (uXeHAt k) (uCommAt k))
  let hxxV := cDensityEval (uNI k) (uAAt3 k) (cMatMulEntry (uNI k) (uXeHAt k) (uXeAt k))
  let hxV := cDensityEval (uNI k) (uAAt3 k) (uXeAt k)
  cAnd (cEq heV.2 cZero) (cLe (cMul (cConst (uCode k)) (cSub hxxV.1 (cxNormSq hxV))) heV.1)

private theorem primrec_uEq14 : Primrec uEq14 := by
  have hxeHComm : Primrec (fun p : ℕ × (ℕ × ℕ) => cMatMulEntry (uNI p.1) (uXeHAt p.1) (uCommAt p.1) p.2.1 p.2.2) :=
    primrec_cMatMulEntry primrec_uNI primrec_uXeHAt primrec_uCommAt
  have hxeHXe : Primrec (fun p : ℕ × (ℕ × ℕ) => cMatMulEntry (uNI p.1) (uXeHAt p.1) (uXeAt p.1) p.2.1 p.2.2) :=
    primrec_cMatMulEntry primrec_uNI primrec_uXeHAt primrec_uXeAt
  have heVal : Primrec (fun k : ℕ => cDensityEval (uNI k) (uAAt3 k) (cMatMulEntry (uNI k) (uXeHAt k) (uCommAt k))) :=
    primrec_cDensityEval primrec_uNI primrec_uAAt3 hxeHComm
  have hxxVal : Primrec (fun k : ℕ => cDensityEval (uNI k) (uAAt3 k) (cMatMulEntry (uNI k) (uXeHAt k) (uXeAt k))) :=
    primrec_cDensityEval primrec_uNI primrec_uAAt3 hxeHXe
  have hxVal : Primrec (fun k : ℕ => cDensityEval (uNI k) (uAAt3 k) (uXeAt k)) :=
    primrec_cDensityEval primrec_uNI primrec_uAAt3 primrec_uXeAt
  exact (primrec_cAnd.comp
    (primrec_cEq.comp (Primrec.snd.comp heVal) (Primrec.const cZero))
    (primrec_cLe.comp
      (primrec_cMul.comp (primrec_cConst.comp primrec_uCode)
        (primrec_cSub.comp (Primrec.fst.comp hxxVal) (primrec_cxNormSq.comp hxVal)))
      (Primrec.fst.comp heVal))).of_eq (fun _ => rfl)

private def uHaPosF (k : ℕ) : ℕ :=
  cPosSemidef (uNI k) (uDep2 k) (fun dep a b => cxVarAt dep (uOffA k) (a * uNI k + b))

set_option maxHeartbeats 800000 in
private theorem primrec_uHaPosF : Primrec uHaPosF := by
  have haM : Primrec (fun p : (ℕ × ℕ) × (ℕ × ℕ) => cxVarAt p.1.2 (uOffA p.1.1) (p.2.1 * uNI p.1.1 + p.2.2)) :=
    (primrec_cxVarAt.comp (Primrec.pair (Primrec.pair (Primrec.snd.comp Primrec.fst) (primrec_uOffA.comp (Primrec.fst.comp Primrec.fst)))
      (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.fst.comp Primrec.snd) (primrec_uNI.comp (Primrec.fst.comp Primrec.fst)))
        (Primrec.snd.comp Primrec.snd)))).of_eq (fun _ => rfl)
  exact (primrec_cPosSemidef primrec_uNI primrec_uDep2 haM).of_eq (fun _ => rfl)

private def uRestFormula (k : ℕ) : ℕ :=
  let trA := cxSumList ((List.range (uNI k)).map (fun i => cxVarAt (uDep2 k) (uOffA k) (i * uNI k + i)))
  cAnd (cIsHermitian (uNr k) (fun a b => cxVarAt (uDep2 k) 0 (a * uNr k + b)))
    (cAnd (uHaPosF k)
      (cAnd (cAnd (cEq trA.1 cOne) (cEq trA.2 cZero))
        (cForallN (2 * (uNJ k * uNJ k)) (uEq14 k))))

set_option maxHeartbeats 800000 in
private theorem primrec_uRestFormula : Primrec uRestFormula := by
  have hpM : Primrec (fun p : ℕ × (ℕ × ℕ) => cxVarAt (uDep2 p.1) 0 (p.2.1 * uNr p.1 + p.2.2)) :=
    (primrec_cxVarAt.comp (Primrec.pair (Primrec.pair (primrec_uDep2.comp Primrec.fst) (Primrec.const 0))
      (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.fst.comp Primrec.snd) (primrec_uNr.comp Primrec.fst))
        (Primrec.snd.comp Primrec.snd)))).of_eq (fun _ => rfl)
  have hpHermF := primrec_cIsHermitian (fM := fun k a b => cxVarAt (uDep2 k) 0 (a * uNr k + b)) primrec_uNr hpM
  have htrA : Primrec (fun k : ℕ =>
      cxSumList ((List.range (uNI k)).map (fun i => cxVarAt (uDep2 k) (uOffA k) (i * uNI k + i)))) :=
    (primrec_cxSumList.comp (Primrec.list_map (Primrec.list_range.comp primrec_uNI)
      (show Primrec₂ (fun (k : ℕ) (i : ℕ) => cxVarAt (uDep2 k) (uOffA k) (i * uNI k + i)) from
        (primrec_cxVarAt.comp (Primrec.pair (Primrec.pair (primrec_uDep2.comp Primrec.fst) (primrec_uOffA.comp Primrec.fst))
          (Primrec.nat_add.comp (Primrec.nat_mul.comp Primrec.snd (primrec_uNI.comp Primrec.fst)) Primrec.snd))).of_eq (fun _ => rfl)))).of_eq (fun _ => rfl)
  have htrF := primrec_cAnd.comp
    (primrec_cEq.comp (Primrec.fst.comp htrA) (Primrec.const cOne))
    (primrec_cEq.comp (Primrec.snd.comp htrA) (Primrec.const cZero))
  have h2NJ2 := Primrec.nat_mul.comp (Primrec.const 2) (Primrec.nat_mul.comp primrec_uNJ primrec_uNJ)
  exact (primrec_cAnd.comp hpHermF
    (primrec_cAnd.comp primrec_uHaPosF (primrec_cAnd.comp htrF (primrec_cForallN.comp h2NJ2 primrec_uEq14)))).of_eq (fun _ => rfl)

private def encodeUpperPacked (p : ℕ × List ℕ) : ℕ :=
  let k := p.1
  if decide (2 ≤ uD k) && decide (1 ≤ uR k) && decide (uR k < uM k) && isPosRatCodeBool (uCode k) then
    cNot (cExistsN (uOffA k) (cExistsN (2 * (uNI k * uNI k))
      (cAnd (cInBoxTable (uNr k) (uDep2 k) 0 p.2) (uRestFormula k))))
  else cFalse

private theorem primrec_encodeUpperPacked : Primrec encodeUpperPacked := by
  have hk : Primrec (fun p : ℕ × List ℕ => p.1) := Primrec.fst
  have hguard : PrimrecPred (fun p : ℕ × List ℕ =>
      (decide (2 ≤ uD p.1) && decide (1 ≤ uR p.1) && decide (uR p.1 < uM p.1) && isPosRatCodeBool (uCode p.1)) = true) :=
    Primrec.eq.comp
      (Primrec.and.comp
        (Primrec.and.comp
          (Primrec.and.comp
            (Primrec.nat_le.comp (Primrec.const 2) (primrec_uD.comp hk)).decide
            (Primrec.nat_le.comp (Primrec.const 1) (primrec_uR.comp hk)).decide)
          (Primrec.nat_lt.comp (primrec_uR.comp hk) (primrec_uM.comp hk)).decide)
        (primrec_isPosRatCodeBool.comp (primrec_uCode.comp hk)))
      (Primrec.const true)
  have hboxF := primrec_cInBoxTable (primrec_uNr.comp hk) (primrec_uDep2.comp hk) (Primrec.const 0) Primrec.snd
  have h2NI2 := Primrec.nat_mul.comp (Primrec.const 2) (Primrec.nat_mul.comp (primrec_uNI.comp hk) (primrec_uNI.comp hk))
  have hmain := primrec_cNot.comp (primrec_cExistsN.comp (primrec_uOffA.comp hk)
    (primrec_cExistsN.comp h2NI2 (primrec_cAnd.comp hboxF (primrec_uRestFormula.comp hk))))
  exact (Primrec.ite hguard hmain (Primrec.const cFalse)).of_eq (fun _ => rfl)

private def packUpperInp (x : ((((ℕ × ℕ) × List ℕ) × ℕ) × ℕ)) : ℕ × List ℕ :=
  (Nat.pair (Nat.pair x.1.1.1.1 x.1.1.1.2) (Nat.pair x.1.2 x.2), x.1.1.2)

private theorem primrec_packUpperInp : Primrec packUpperInp := by
  have h1 : Primrec (fun x : ((((ℕ × ℕ) × List ℕ) × ℕ) × ℕ) => x.1.1) := Primrec.fst.comp Primrec.fst
  have h11 : Primrec (fun x : ((((ℕ × ℕ) × List ℕ) × ℕ) × ℕ) => x.1.1.1) := Primrec.fst.comp h1
  have hd : Primrec (fun x : ((((ℕ × ℕ) × List ℕ) × ℕ) × ℕ) => x.1.1.1.1) := Primrec.fst.comp h11
  have hr : Primrec (fun x : ((((ℕ × ℕ) × List ℕ) × ℕ) × ℕ) => x.1.1.1.2) := Primrec.snd.comp h11
  have hbox : Primrec (fun x : ((((ℕ × ℕ) × List ℕ) × ℕ) × ℕ) => x.1.1.2) := Primrec.snd.comp h1
  have hu : Primrec (fun x : ((((ℕ × ℕ) × List ℕ) × ℕ) × ℕ) => x.1.2) := Primrec.snd.comp Primrec.fst
  have hm : Primrec (fun x : ((((ℕ × ℕ) × List ℕ) × ℕ) × ℕ) => x.2) := Primrec.snd
  have hp1 : Primrec (fun x : ((((ℕ × ℕ) × List ℕ) × ℕ) × ℕ) => Nat.pair x.1.1.1.1 x.1.1.1.2) :=
    Primrec₂.natPair.comp hd hr
  have hp2 : Primrec (fun x : ((((ℕ × ℕ) × List ℕ) × ℕ) × ℕ) => Nat.pair x.1.2 x.2) :=
    Primrec₂.natPair.comp hu hm
  exact (Primrec.pair (Primrec₂.natPair.comp hp1 hp2) hbox).of_eq (fun _ => rfl)

set_option maxHeartbeats 800000 in
private theorem encodeUpperPacked_packUpperInp (x : ((((ℕ × ℕ) × List ℕ) × ℕ) × ℕ)) :
    encodeUpperPacked (packUpperInp x) = encodeUpperCode x := by
  have huD : uD (packUpperInp x).1 = x.1.1.1.1 := by simp [packUpperInp, uD]
  have huR : uR (packUpperInp x).1 = x.1.1.1.2 := by simp [packUpperInp, uR]
  have huC : uCode (packUpperInp x).1 = x.1.2 := by simp [packUpperInp, uCode]
  have huM : uM (packUpperInp x).1 = x.2 := by simp [packUpperInp, uM]
  unfold encodeUpperPacked encodeUpperCode uRestFormula uHaPosF uEq14 uCommAt uHjAt uXeHAt uXeAt
    uXAt3 uAAt3 uPAt3 uDep3 uDep2 uOffA uNJ uNI uNr
  simp only [huD, huR, huC, huM]
  rfl

/-- **Computability (`Primrec`, hence `Computable`) of `encodeUpperCode`.** -/
theorem primrec_encodeUpperCode : Primrec encodeUpperCode :=
  (primrec_encodeUpperPacked.comp primrec_packUpperInp).of_eq encodeUpperPacked_packUpperInp

/-- **Computability (`Primrec`, hence `Computable`) of `encodeThresholdUpperCode`.** -/
theorem primrec_encodeThresholdUpperCode : Primrec encodeThresholdUpperCode := by
  let Inp := ((((ℕ × ℕ) × List ℕ) × ℕ) × ℕ)
  have hd : Primrec (fun x : Inp => x.1.1.1.1) := (Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))).of_eq (fun _ => rfl)
  have hr : Primrec (fun x : Inp => x.1.1.1.2) := (Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))).of_eq (fun _ => rfl)
  have hu : Primrec (fun x : Inp => x.1.2) := (Primrec.snd.comp Primrec.fst).of_eq (fun _ => rfl)
  have hm : Primrec (fun x : Inp => x.2) := Primrec.snd
  have hguard : PrimrecPred (fun x : Inp =>
      (decide (2 ≤ x.1.1.1.1) && decide (1 ≤ x.1.1.1.2) && decide (x.1.1.1.2 < x.2) && isPosRatCodeBool x.1.2) = true) :=
    Primrec.eq.comp
      (Primrec.and.comp
        (Primrec.and.comp
          (Primrec.and.comp
            (Primrec.nat_le.comp (Primrec.const 2) hd).decide
            (Primrec.nat_le.comp (Primrec.const 1) hr).decide)
          (Primrec.nat_lt.comp hr hm).decide)
        (primrec_isPosRatCodeBool.comp hu))
      (Primrec.const true)
  exact (Primrec.ite hguard
    (Primrec.option_some.comp (Primrec.pair hm primrec_encodeUpperCode))
    (Primrec.const none)).of_eq (fun _ => rfl)

end UniqueGroundState1DSpectralGap
