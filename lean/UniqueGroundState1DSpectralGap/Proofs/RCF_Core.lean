-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import UniqueGroundState1DSpectralGap.Defs.Windows
public import Mathlib.Computability.Primrec.List
public import Mathlib.Data.Rat.Encodable

@[expose] public section

namespace UniqueGroundState1DSpectralGap

open scoped BigOperators Matrix ComplexOrder

/-! ## Primitive recursive codes of formulas, and their truth in `ℝ`

Builds `RCFTerm` and `RCFFormula` directly at the `ℕ`-code level (`codeRCFTerm` / `codeRCFFormula`)
so that:
1. Every encoder is defined once as a primitive recursive (`Primrec`, hence `Computable`) function
   producing valid `ℕ` formula codes, then decoded via `decodeRCFFormula`;
2. `codeRCFFormula (decodeRCFFormula c) = c` holds for every valid code `c`, discharging
   `IsComputableRCFEncoders` directly via `Primrec.to_comp`;
3. Top-down variable indexing (`cVarAt depth id = cVar (depth - 1 - id)`) eliminates all de Bruijn
   shifting, and finite matrix predicates (`cIsHermitian`, `cPosSemidef`, `cPosDef`, `cInBoxTable`)
   have exact Tarski-semantics iff lemmas. -/

/-! ### Part 1: Rational & RCF code constructors and decoders -/

def cVar (k : ℕ) : ℕ := Nat.pair 0 k
def cConst (qCode : ℕ) : ℕ := Nat.pair 1 qCode
def cAdd (a b : ℕ) : ℕ := Nat.pair 2 (Nat.pair a b)
def cMul (a b : ℕ) : ℕ := Nat.pair 3 (Nat.pair a b)
def cNeg (a : ℕ) : ℕ := Nat.pair 4 a
def cSub (a b : ℕ) : ℕ := cAdd a (cNeg b)

def cEq (a b : ℕ) : ℕ := Nat.pair 0 (Nat.pair a b)
def cLt (a b : ℕ) : ℕ := Nat.pair 1 (Nat.pair a b)
def cAnd (a b : ℕ) : ℕ := Nat.pair 2 (Nat.pair a b)
def cNot (a : ℕ) : ℕ := Nat.pair 3 a
def cExists (a : ℕ) : ℕ := Nat.pair 4 a

def cZero : ℕ := cConst (codeRat 0)
def cOne : ℕ := cConst (codeRat 1)
def cTrue : ℕ := cEq cZero cZero
def cFalse : ℕ := cEq cZero cOne
def cLe (a b : ℕ) : ℕ := cNot (cLt b a)
def cOr (a b : ℕ) : ℕ := cNot (cAnd (cNot a) (cNot b))
def cImp (a b : ℕ) : ℕ := cOr (cNot a) b
def cForall (a : ℕ) : ℕ := cNot (cExists (cNot a))

def cExistsN (n body : ℕ) : ℕ := Nat.rec body (fun _ acc => cExists acc) n
def cForallN (n body : ℕ) : ℕ := Nat.rec body (fun _ acc => cForall acc) n
def cSumList (ts : List ℕ) : ℕ := ts.foldl cAdd cZero
def cAndList (fs : List ℕ) : ℕ := fs.foldl cAnd cTrue

/-- Encode a natural number as a `codeRat (n : ℚ)` directly via `Primrec` arithmetic. -/
def codeNatRat (n : ℕ) : ℕ := Nat.pair (Encodable.encode (n : ℤ)) 1

theorem codeNatRat_eq (n : ℕ) : codeNatRat n = codeRat (n : ℚ) := by
  simp [codeNatRat, codeRat]

/-- Decode a rational Gödel code `codeRat q` back to `q : ℚ`. -/
def decodeRatCode (n : ℕ) : ℚ :=
  let p := Nat.unpair n
  let z : ℤ := (Encodable.decode (α := ℤ) p.1).getD 0
  if p.2 = 0 then 0 else (z : ℚ) / (p.2 : ℚ)

theorem decodeRatCode_codeRat (q : ℚ) : decodeRatCode (codeRat q) = q := by
  unfold decodeRatCode codeRat
  rw [Nat.unpair_pair]
  simp only [Encodable.encodek, Option.getD_some, Rat.den_ne_zero, ↓reduceIte, Rat.num_div_den]

/-- Helper for well-founded recursion on Cantor pairing codes: `tag ≥ 1 → body < Nat.pair tag body`. -/
theorem right_lt_pair_of_pos {tag body : ℕ} (ht : 1 ≤ tag) :
    body < Nat.pair tag body := by
  rw [Nat.pair]
  split_ifs with h
  · have hb2 : 2 ≤ body := by omega
    nlinarith
  · nlinarith

theorem unpair_right_lt_of_left_pos {n : ℕ} (ht : 1 ≤ n.unpair.1) :
    n.unpair.2 < n := by
  have h := right_lt_pair_of_pos (body := n.unpair.2) ht
  rwa [Nat.pair_unpair] at h

/-- Well-founded decoder `ℕ → RCFTerm` inverting `codeRCFTerm`. -/
def decodeRCFTerm (n : ℕ) : RCFTerm :=
  let p := Nat.unpair n
  if h0 : p.1 = 0 then .var p.2
  else if h1 : p.1 = 1 then .const (decodeRatCode p.2)
  else if h2 : p.1 = 2 then
    let q := Nat.unpair p.2
    have hlt : p.2 < n := unpair_right_lt_of_left_pos (by dsimp only [p] at h2; omega)
    have hq1 : q.1 < n := lt_of_le_of_lt (Nat.unpair_left_le p.2) hlt
    have hq2 : q.2 < n := lt_of_le_of_lt (Nat.unpair_right_le p.2) hlt
    .add (decodeRCFTerm q.1) (decodeRCFTerm q.2)
  else if h3 : p.1 = 3 then
    let q := Nat.unpair p.2
    have hlt : p.2 < n := unpair_right_lt_of_left_pos (by dsimp only [p] at h3; omega)
    have hq1 : q.1 < n := lt_of_le_of_lt (Nat.unpair_left_le p.2) hlt
    have hq2 : q.2 < n := lt_of_le_of_lt (Nat.unpair_right_le p.2) hlt
    .mul (decodeRCFTerm q.1) (decodeRCFTerm q.2)
  else if h4 : p.1 = 4 then
    have hlt : p.2 < n := unpair_right_lt_of_left_pos (by dsimp only [p] at h4; omega)
    .neg (decodeRCFTerm p.2)
  else .const 0
termination_by n

/-- Well-founded decoder `ℕ → RCFFormula` inverting `codeRCFFormula`. -/
def decodeRCFFormula (n : ℕ) : RCFFormula :=
  let p := Nat.unpair n
  if h0 : p.1 = 0 then
    let q := Nat.unpair p.2
    .eq (decodeRCFTerm q.1) (decodeRCFTerm q.2)
  else if h1 : p.1 = 1 then
    let q := Nat.unpair p.2
    .lt (decodeRCFTerm q.1) (decodeRCFTerm q.2)
  else if h2 : p.1 = 2 then
    let q := Nat.unpair p.2
    have hlt : p.2 < n := unpair_right_lt_of_left_pos (by dsimp only [p] at h2; omega)
    have hq1 : q.1 < n := lt_of_le_of_lt (Nat.unpair_left_le p.2) hlt
    have hq2 : q.2 < n := lt_of_le_of_lt (Nat.unpair_right_le p.2) hlt
    .and (decodeRCFFormula q.1) (decodeRCFFormula q.2)
  else if h3 : p.1 = 3 then
    have hlt : p.2 < n := unpair_right_lt_of_left_pos (by dsimp only [p] at h3; omega)
    .not (decodeRCFFormula p.2)
  else if h4 : p.1 = 4 then
    have hlt : p.2 < n := unpair_right_lt_of_left_pos (by dsimp only [p] at h4; omega)
    .existsReal (decodeRCFFormula p.2)
  else .eq (.const 0) (.const 1)
termination_by n

@[simp] theorem decodeRCFTerm_cVar (k : ℕ) : decodeRCFTerm (cVar k) = .var k := by
  rw [decodeRCFTerm]; simp [cVar]

@[simp] theorem decodeRCFTerm_cConst (qCode : ℕ) :
    decodeRCFTerm (cConst qCode) = .const (decodeRatCode qCode) := by
  rw [decodeRCFTerm]; simp [cConst]

@[simp] theorem decodeRCFTerm_cAdd (a b : ℕ) :
    decodeRCFTerm (cAdd a b) = .add (decodeRCFTerm a) (decodeRCFTerm b) := by
  rw [decodeRCFTerm]; simp [cAdd]

@[simp] theorem decodeRCFTerm_cMul (a b : ℕ) :
    decodeRCFTerm (cMul a b) = .mul (decodeRCFTerm a) (decodeRCFTerm b) := by
  rw [decodeRCFTerm]; simp [cMul]

@[simp] theorem decodeRCFTerm_cNeg (a : ℕ) :
    decodeRCFTerm (cNeg a) = .neg (decodeRCFTerm a) := by
  rw [decodeRCFTerm]; simp [cNeg]

@[simp] theorem decodeRCFFormula_cEq (a b : ℕ) :
    decodeRCFFormula (cEq a b) = .eq (decodeRCFTerm a) (decodeRCFTerm b) := by
  rw [decodeRCFFormula]; simp [cEq]

@[simp] theorem decodeRCFFormula_cLt (a b : ℕ) :
    decodeRCFFormula (cLt a b) = .lt (decodeRCFTerm a) (decodeRCFTerm b) := by
  rw [decodeRCFFormula]; simp [cLt]

@[simp] theorem decodeRCFFormula_cAnd (a b : ℕ) :
    decodeRCFFormula (cAnd a b) = .and (decodeRCFFormula a) (decodeRCFFormula b) := by
  rw [decodeRCFFormula]; simp [cAnd]

@[simp] theorem decodeRCFFormula_cNot (a : ℕ) :
    decodeRCFFormula (cNot a) = .not (decodeRCFFormula a) := by
  rw [decodeRCFFormula]; simp [cNot]

@[simp] theorem decodeRCFFormula_cExists (a : ℕ) :
    decodeRCFFormula (cExists a) = .existsReal (decodeRCFFormula a) := by
  rw [decodeRCFFormula]; simp [cExists]

/-! ### Part 2: Code validity (`codeRCFTerm (decodeRCFTerm c) = c` / `codeRCFFormula (decodeRCFFormula c) = c`) -/

def ValidRatCode (q : ℕ) : Prop := ∃ r : ℚ, q = codeRat r
def ValidTermCode (c : ℕ) : Prop := codeRCFTerm (decodeRCFTerm c) = c
def ValidFormulaCode (c : ℕ) : Prop := codeRCFFormula (decodeRCFFormula c) = c

theorem validRatCode_codeRat (r : ℚ) : ValidRatCode (codeRat r) := ⟨r, rfl⟩
theorem validRatCode_codeNatRat (n : ℕ) : ValidRatCode (codeNatRat n) := ⟨n, codeNatRat_eq n⟩

theorem validTerm_cVar (k : ℕ) : ValidTermCode (cVar k) := by
  rw [ValidTermCode, decodeRCFTerm_cVar, codeRCFTerm, cVar]

theorem validTerm_cConst {q : ℕ} (hq : ValidRatCode q) : ValidTermCode (cConst q) := by
  rcases hq with ⟨r, rfl⟩
  rw [ValidTermCode, decodeRCFTerm_cConst, decodeRatCode_codeRat, codeRCFTerm, cConst]

theorem validTerm_cAdd {a b : ℕ} (ha : ValidTermCode a) (hb : ValidTermCode b) :
    ValidTermCode (cAdd a b) := by
  rw [ValidTermCode, decodeRCFTerm_cAdd, codeRCFTerm, ha, hb, cAdd]

theorem validTerm_cMul {a b : ℕ} (ha : ValidTermCode a) (hb : ValidTermCode b) :
    ValidTermCode (cMul a b) := by
  rw [ValidTermCode, decodeRCFTerm_cMul, codeRCFTerm, ha, hb, cMul]

theorem validTerm_cNeg {a : ℕ} (ha : ValidTermCode a) : ValidTermCode (cNeg a) := by
  rw [ValidTermCode, decodeRCFTerm_cNeg, codeRCFTerm, ha, cNeg]

theorem validTerm_cSub {a b : ℕ} (ha : ValidTermCode a) (hb : ValidTermCode b) :
    ValidTermCode (cSub a b) :=
  validTerm_cAdd ha (validTerm_cNeg hb)

theorem validTerm_cZero : ValidTermCode cZero := validTerm_cConst (validRatCode_codeRat 0)
theorem validTerm_cOne : ValidTermCode cOne := validTerm_cConst (validRatCode_codeRat 1)

theorem validTerm_cSumList {ts : List ℕ} (hts : ∀ t ∈ ts, ValidTermCode t) :
    ValidTermCode (cSumList ts) := by
  unfold cSumList
  suffices ∀ (xs : List ℕ) (acc : ℕ), ValidTermCode acc → (∀ t ∈ xs, ValidTermCode t) →
      ValidTermCode (xs.foldl cAdd acc) from this ts cZero validTerm_cZero hts
  intro xs
  induction xs with
  | nil => intro acc hacc _; exact hacc
  | cons x xs ih =>
    intro acc hacc hmem
    exact ih (cAdd acc x) (validTerm_cAdd hacc (hmem x (List.mem_cons_self ..)))
      (fun t ht => hmem t (List.mem_cons_of_mem _ ht))

theorem validFormula_cEq {a b : ℕ} (ha : ValidTermCode a) (hb : ValidTermCode b) :
    ValidFormulaCode (cEq a b) := by
  rw [ValidFormulaCode, decodeRCFFormula_cEq, codeRCFFormula, ha, hb, cEq]

theorem validFormula_cLt {a b : ℕ} (ha : ValidTermCode a) (hb : ValidTermCode b) :
    ValidFormulaCode (cLt a b) := by
  rw [ValidFormulaCode, decodeRCFFormula_cLt, codeRCFFormula, ha, hb, cLt]

theorem validFormula_cAnd {a b : ℕ} (ha : ValidFormulaCode a) (hb : ValidFormulaCode b) :
    ValidFormulaCode (cAnd a b) := by
  rw [ValidFormulaCode, decodeRCFFormula_cAnd, codeRCFFormula, ha, hb, cAnd]

theorem validFormula_cNot {a : ℕ} (ha : ValidFormulaCode a) : ValidFormulaCode (cNot a) := by
  rw [ValidFormulaCode, decodeRCFFormula_cNot, codeRCFFormula, ha, cNot]

theorem validFormula_cExists {a : ℕ} (ha : ValidFormulaCode a) : ValidFormulaCode (cExists a) := by
  rw [ValidFormulaCode, decodeRCFFormula_cExists, codeRCFFormula, ha, cExists]

theorem validFormula_cTrue : ValidFormulaCode cTrue := validFormula_cEq validTerm_cZero validTerm_cZero
theorem validFormula_cFalse : ValidFormulaCode cFalse := validFormula_cEq validTerm_cZero validTerm_cOne
theorem validFormula_cLe {a b : ℕ} (ha : ValidTermCode a) (hb : ValidTermCode b) :
    ValidFormulaCode (cLe a b) := validFormula_cNot (validFormula_cLt hb ha)
theorem validFormula_cOr {a b : ℕ} (ha : ValidFormulaCode a) (hb : ValidFormulaCode b) :
    ValidFormulaCode (cOr a b) := validFormula_cNot (validFormula_cAnd (validFormula_cNot ha) (validFormula_cNot hb))
theorem validFormula_cImp {a b : ℕ} (ha : ValidFormulaCode a) (hb : ValidFormulaCode b) :
    ValidFormulaCode (cImp a b) := validFormula_cOr (validFormula_cNot ha) hb
theorem validFormula_cForall {a : ℕ} (ha : ValidFormulaCode a) : ValidFormulaCode (cForall a) :=
  validFormula_cNot (validFormula_cExists (validFormula_cNot ha))

theorem validFormula_cExistsN (n : ℕ) {body : ℕ} (hb : ValidFormulaCode body) :
    ValidFormulaCode (cExistsN n body) := by
  induction n with
  | zero => exact hb
  | succ k ih => exact validFormula_cExists ih

theorem validFormula_cForallN (n : ℕ) {body : ℕ} (hb : ValidFormulaCode body) :
    ValidFormulaCode (cForallN n body) := by
  induction n with
  | zero => exact hb
  | succ k ih => exact validFormula_cForall ih

theorem validFormula_cAndList {fs : List ℕ} (hfs : ∀ f ∈ fs, ValidFormulaCode f) :
    ValidFormulaCode (cAndList fs) := by
  unfold cAndList
  suffices ∀ (xs : List ℕ) (acc : ℕ), ValidFormulaCode acc → (∀ f ∈ xs, ValidFormulaCode f) →
      ValidFormulaCode (xs.foldl cAnd acc) from this fs cTrue validFormula_cTrue hfs
  intro xs
  induction xs with
  | nil => intro acc hacc _; exact hacc
  | cons x xs ih =>
    intro acc hacc hmem
    exact ih (cAnd acc x) (validFormula_cAnd hacc (hmem x (List.mem_cons_self ..)))
      (fun f hf => hmem f (List.mem_cons_of_mem _ hf))

/-! ### Part 3: `Primrec` lemmas for all code combinators -/

theorem primrec_cVar : Primrec cVar :=
  Primrec₂.natPair.comp (Primrec.const 0) Primrec.id

theorem primrec_cConst : Primrec cConst :=
  Primrec₂.natPair.comp (Primrec.const 1) Primrec.id

theorem primrec_cAdd : Primrec₂ cAdd :=
  Primrec₂.natPair.comp (Primrec.const 2) (Primrec₂.natPair.comp Primrec.fst Primrec.snd)

theorem primrec_cMul : Primrec₂ cMul :=
  Primrec₂.natPair.comp (Primrec.const 3) (Primrec₂.natPair.comp Primrec.fst Primrec.snd)

theorem primrec_cNeg : Primrec cNeg :=
  Primrec₂.natPair.comp (Primrec.const 4) Primrec.id

theorem primrec_cSub : Primrec₂ cSub :=
  primrec_cAdd.comp Primrec.fst (primrec_cNeg.comp Primrec.snd)

theorem primrec_cEq : Primrec₂ cEq :=
  Primrec₂.natPair.comp (Primrec.const 0) (Primrec₂.natPair.comp Primrec.fst Primrec.snd)

theorem primrec_cLt : Primrec₂ cLt :=
  Primrec₂.natPair.comp (Primrec.const 1) (Primrec₂.natPair.comp Primrec.fst Primrec.snd)

theorem primrec_cAnd : Primrec₂ cAnd :=
  Primrec₂.natPair.comp (Primrec.const 2) (Primrec₂.natPair.comp Primrec.fst Primrec.snd)

theorem primrec_cNot : Primrec cNot :=
  Primrec₂.natPair.comp (Primrec.const 3) Primrec.id

theorem primrec_cExists : Primrec cExists :=
  Primrec₂.natPair.comp (Primrec.const 4) Primrec.id

theorem primrec_cLe : Primrec₂ cLe :=
  primrec_cNot.comp (primrec_cLt.comp Primrec.snd Primrec.fst)

theorem primrec_cOr : Primrec₂ cOr :=
  primrec_cNot.comp (primrec_cAnd.comp (primrec_cNot.comp Primrec.fst) (primrec_cNot.comp Primrec.snd))

theorem primrec_cImp : Primrec₂ cImp :=
  primrec_cOr.comp (primrec_cNot.comp Primrec.fst) Primrec.snd

theorem primrec_cForall : Primrec cForall :=
  primrec_cNot.comp (primrec_cExists.comp (primrec_cNot.comp Primrec.id))

theorem primrec_cExistsN : Primrec₂ cExistsN :=
  Primrec.nat_rec' Primrec.fst Primrec.snd
    (show Primrec₂ (fun (_ : ℕ × ℕ) (p : ℕ × ℕ) => cExists p.2) from
      primrec_cExists.comp (Primrec.snd.comp Primrec.snd))

theorem primrec_cForallN : Primrec₂ cForallN :=
  Primrec.nat_rec' Primrec.fst Primrec.snd
    (show Primrec₂ (fun (_ : ℕ × ℕ) (p : ℕ × ℕ) => cForall p.2) from
      primrec_cForall.comp (Primrec.snd.comp Primrec.snd))

theorem primrec_cSumList : Primrec cSumList :=
  Primrec.list_foldl Primrec.id (Primrec.const cZero)
    (show Primrec₂ (fun (_ : List ℕ) (p : ℕ × ℕ) => cAdd p.1 p.2) from
      primrec_cAdd.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))

theorem primrec_cAndList : Primrec cAndList :=
  Primrec.list_foldl Primrec.id (Primrec.const cTrue)
    (show Primrec₂ (fun (_ : List ℕ) (p : ℕ × ℕ) => cAnd p.1 p.2) from
      primrec_cAnd.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))

theorem primrec_codeNatRat : Primrec codeNatRat := by
  have henc : Primrec (fun n : ℕ => Encodable.encode (n : ℤ)) :=
    Primrec.of_eq (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id) (fun n => by
      simp [Encodable.encode]; rfl)
  exact Primrec₂.natPair.comp henc (Primrec.const 1)

/-! ### Part 4: Complex term pairs & Tarski semantics helpers -/

abbrev CxCode : Type := ℕ × ℕ

def cxZero : CxCode := (cZero, cZero)
def cxOne : CxCode := (cOne, cZero)
def cxAdd (z w : CxCode) : CxCode := (cAdd z.1 w.1, cAdd z.2 w.2)
def cxSub (z w : CxCode) : CxCode := (cSub z.1 w.1, cSub z.2 w.2)
def cxMul (z w : CxCode) : CxCode :=
  (cSub (cMul z.1 w.1) (cMul z.2 w.2), cAdd (cMul z.1 w.2) (cMul z.2 w.1))
def cxConj (z : CxCode) : CxCode := (z.1, cNeg z.2)
def cxNormSq (z : CxCode) : ℕ := cAdd (cMul z.1 z.1) (cMul z.2 z.2)
def cxSumList (zs : List CxCode) : CxCode := zs.foldl cxAdd cxZero

def ValidCxCode (z : CxCode) : Prop := ValidTermCode z.1 ∧ ValidTermCode z.2

noncomputable def evalTerm (env : ℕ → ℝ) (c : ℕ) : ℝ := (decodeRCFTerm c).eval env
noncomputable def evalCx (env : ℕ → ℝ) (z : CxCode) : ℂ := ⟨evalTerm env z.1, evalTerm env z.2⟩
def holdsCode (env : ℕ → ℝ) (c : ℕ) : Prop := (decodeRCFFormula c).Holds env

@[simp] theorem evalTerm_cVar (env : ℕ → ℝ) (k : ℕ) : evalTerm env (cVar k) = env k := by
  simp [evalTerm, RCFTerm.eval]

@[simp] theorem evalTerm_cConst (env : ℕ → ℝ) (q : ℕ) :
    evalTerm env (cConst q) = (decodeRatCode q : ℝ) := by
  simp [evalTerm, RCFTerm.eval]

@[simp] theorem evalTerm_cZero (env : ℕ → ℝ) : evalTerm env cZero = 0 := by
  simp [cZero, decodeRatCode_codeRat]

@[simp] theorem evalTerm_cOne (env : ℕ → ℝ) : evalTerm env cOne = 1 := by
  simp [cOne, decodeRatCode_codeRat]

@[simp] theorem evalTerm_cAdd (env : ℕ → ℝ) (a b : ℕ) :
    evalTerm env (cAdd a b) = evalTerm env a + evalTerm env b := by
  simp [evalTerm, RCFTerm.eval]

@[simp] theorem evalTerm_cMul (env : ℕ → ℝ) (a b : ℕ) :
    evalTerm env (cMul a b) = evalTerm env a * evalTerm env b := by
  simp [evalTerm, RCFTerm.eval]

@[simp] theorem evalTerm_cNeg (env : ℕ → ℝ) (a : ℕ) :
    evalTerm env (cNeg a) = -evalTerm env a := by
  simp [evalTerm, RCFTerm.eval]

@[simp] theorem evalTerm_cSub (env : ℕ → ℝ) (a b : ℕ) :
    evalTerm env (cSub a b) = evalTerm env a - evalTerm env b := by
  simp [cSub, sub_eq_add_neg]

theorem evalTerm_cSumList (env : ℕ → ℝ) (ts : List ℕ) :
    evalTerm env (cSumList ts) = (ts.map (evalTerm env)).sum := by
  unfold cSumList
  suffices ∀ acc, evalTerm env (ts.foldl cAdd acc) = evalTerm env acc + (ts.map (evalTerm env)).sum by
    simpa using this cZero
  induction ts with
  | nil => intro acc; simp
  | cons x xs ih =>
    intro acc
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih, evalTerm_cAdd]
    ring

@[simp] theorem evalCx_cxZero (env : ℕ → ℝ) : evalCx env cxZero = 0 := by
  apply Complex.ext <;> simp [evalCx, cxZero]

@[simp] theorem evalCx_cxOne (env : ℕ → ℝ) : evalCx env cxOne = 1 := by
  apply Complex.ext <;> simp [evalCx, cxOne]

@[simp] theorem evalCx_cxAdd (env : ℕ → ℝ) (z w : CxCode) :
    evalCx env (cxAdd z w) = evalCx env z + evalCx env w := by
  apply Complex.ext <;> simp [evalCx, cxAdd]

@[simp] theorem evalCx_cxSub (env : ℕ → ℝ) (z w : CxCode) :
    evalCx env (cxSub z w) = evalCx env z - evalCx env w := by
  apply Complex.ext <;> simp [evalCx, cxSub]

@[simp] theorem evalCx_cxMul (env : ℕ → ℝ) (z w : CxCode) :
    evalCx env (cxMul z w) = evalCx env z * evalCx env w := by
  apply Complex.ext <;> simp [evalCx, cxMul]

@[simp] theorem evalCx_cxConj (env : ℕ → ℝ) (z : CxCode) :
    evalCx env (cxConj z) = star (evalCx env z) := by
  apply Complex.ext <;> simp [evalCx, cxConj, Complex.star_def]

@[simp] theorem evalTerm_cxNormSq (env : ℕ → ℝ) (z : CxCode) :
    evalTerm env (cxNormSq z) = ‖evalCx env z‖ ^ 2 := by
  rw [cxNormSq, evalTerm_cAdd, evalTerm_cMul, evalTerm_cMul, Complex.sq_norm, Complex.normSq_apply]
  simp [evalCx]

theorem evalCx_cxSumList (env : ℕ → ℝ) (zs : List CxCode) :
    evalCx env (cxSumList zs) = (zs.map (evalCx env)).sum := by
  unfold cxSumList
  suffices ∀ acc, evalCx env (zs.foldl cxAdd acc) = evalCx env acc + (zs.map (evalCx env)).sum by
    simpa using this cxZero
  induction zs with
  | nil => intro acc; simp
  | cons x xs ih =>
    intro acc
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih, evalCx_cxAdd]
    ring

@[simp] theorem holdsCode_cEq (env : ℕ → ℝ) (a b : ℕ) :
    holdsCode env (cEq a b) ↔ evalTerm env a = evalTerm env b := by
  simp [holdsCode, evalTerm, RCFFormula.Holds]

@[simp] theorem holdsCode_cLt (env : ℕ → ℝ) (a b : ℕ) :
    holdsCode env (cLt a b) ↔ evalTerm env a < evalTerm env b := by
  simp [holdsCode, evalTerm, RCFFormula.Holds]

@[simp] theorem holdsCode_cAnd (env : ℕ → ℝ) (a b : ℕ) :
    holdsCode env (cAnd a b) ↔ holdsCode env a ∧ holdsCode env b := by
  simp [holdsCode, RCFFormula.Holds]

@[simp] theorem holdsCode_cNot (env : ℕ → ℝ) (a : ℕ) :
    holdsCode env (cNot a) ↔ ¬ holdsCode env a := by
  simp [holdsCode, RCFFormula.Holds]

@[simp] theorem holdsCode_cExists (env : ℕ → ℝ) (a : ℕ) :
    holdsCode env (cExists a) ↔
      ∃ x : ℝ, holdsCode (fun n => match n with | 0 => x | k + 1 => env k) a := by
  rw [holdsCode, decodeRCFFormula_cExists, RCFFormula.Holds]
  exact exists_congr (fun x => by
    have hfun : (fun n => Nat.casesOn n x env) = (fun n => match n with | 0 => x | k + 1 => env k) := by
      funext n; cases n <;> rfl
    rw [hfun]; rfl)

@[simp] theorem holdsCode_cTrue (env : ℕ → ℝ) : holdsCode env cTrue := by
  simp [cTrue]

@[simp] theorem holdsCode_cFalse (env : ℕ → ℝ) : ¬ holdsCode env cFalse := by
  simp [cFalse]

@[simp] theorem holdsCode_cLe (env : ℕ → ℝ) (a b : ℕ) :
    holdsCode env (cLe a b) ↔ evalTerm env a ≤ evalTerm env b := by
  simp [cLe]

@[simp] theorem holdsCode_cOr (env : ℕ → ℝ) (a b : ℕ) :
    holdsCode env (cOr a b) ↔ holdsCode env a ∨ holdsCode env b := by
  simp [cOr]; tauto

@[simp] theorem holdsCode_cImp (env : ℕ → ℝ) (a b : ℕ) :
    holdsCode env (cImp a b) ↔ (holdsCode env a → holdsCode env b) := by
  simp [cImp]; tauto

@[simp] theorem holdsCode_cForall (env : ℕ → ℝ) (a : ℕ) :
    holdsCode env (cForall a) ↔
      ∀ x : ℝ, holdsCode (fun n => match n with | 0 => x | k + 1 => env k) a := by
  simp [cForall, not_exists, not_not]

theorem holdsCode_cAndList (env : ℕ → ℝ) (fs : List ℕ) :
    holdsCode env (cAndList fs) ↔ ∀ f ∈ fs, holdsCode env f := by
  unfold cAndList
  suffices ∀ acc, holdsCode env (fs.foldl cAnd acc) ↔ holdsCode env acc ∧ ∀ f ∈ fs, holdsCode env f by
    simpa using this cTrue
  induction fs with
  | nil => intro acc; simp
  | cons x xs ih =>
    intro acc
    simp only [List.foldl_cons, ih, holdsCode_cAnd, List.mem_cons, forall_eq_or_imp]
    tauto

/-- Prepend a block `v : Fin n → ℝ` onto an environment `env` in top-down order:
`prependVec v env (n - 1 - i) = v i` and `prependVec v env (n + k) = env k`. -/
def prependVec {n : ℕ} (v : Fin n → ℝ) (env : ℕ → ℝ) : ℕ → ℝ :=
  fun k => if hk : k < n then v ⟨n - 1 - k, by omega⟩ else env (k - n)

theorem prependVec_zero (v : Fin 0 → ℝ) (env : ℕ → ℝ) : prependVec v env = env := by
  ext k; simp [prependVec]

theorem prependVec_succ {n : ℕ} (v : Fin (n + 1) → ℝ) (env : ℕ → ℝ) :
    prependVec v env =
      prependVec (fun i : Fin n => v ⟨i.val + 1, by omega⟩)
        (fun k => match k with | 0 => v 0 | j + 1 => env j) := by
  ext k
  unfold prependVec
  by_cases hk : k < n
  · have hk1 : k < n + 1 := by omega
    simp only [hk, hk1, ↓reduceDIte]
    congr 1; apply Fin.ext; dsimp; omega
  · by_cases hkn : k = n
    · subst hkn
      simp only [lt_irrefl, ↓reduceDIte, Nat.lt_succ_self, Nat.sub_self]
      congr 1; apply Fin.ext; dsimp; omega
    · have hgt : n + 1 ≤ k := by omega
      have h1 : ¬ (k < n + 1) := by omega
      simp only [hk, h1, ↓reduceDIte]
      cases hsub : k - n with
      | zero => omega
      | succ j =>
        have : k - (n + 1) = j := by omega
        rw [this]

theorem holdsCode_cExistsN (n : ℕ) (body : ℕ) (env : ℕ → ℝ) :
    holdsCode env (cExistsN n body) ↔ ∃ v : Fin n → ℝ, holdsCode (prependVec v env) body := by
  induction n generalizing env with
  | zero =>
    simp only [cExistsN, prependVec_zero]
    exact ⟨fun h => ⟨Fin.elim0, h⟩, fun ⟨_, h⟩ => h⟩
  | succ k ih =>
    change holdsCode env (cExists (cExistsN k body)) ↔ _
    rw [holdsCode_cExists]
    constructor
    · rintro ⟨x, hx⟩
      obtain ⟨v, hv⟩ := (ih _).mp hx
      refine ⟨fun i => if hi : i.val = 0 then x else v ⟨i.val - 1, by omega⟩, ?_⟩
      rw [prependVec_succ]
      have h1 : (fun i : Fin k => if h : i.val + 1 = 0 then x else v ⟨i.val + 1 - 1, by omega⟩) = v := by
        ext i; simp
      simpa [h1] using hv
    · rintro ⟨v, hv⟩
      rw [prependVec_succ] at hv
      exact ⟨v 0, (ih _).mpr ⟨fun i => v ⟨i.val + 1, by omega⟩, hv⟩⟩

theorem holdsCode_cForallN (n : ℕ) (body : ℕ) (env : ℕ → ℝ) :
    holdsCode env (cForallN n body) ↔ ∀ v : Fin n → ℝ, holdsCode (prependVec v env) body := by
  induction n generalizing env with
  | zero =>
    simp only [cForallN, prependVec_zero]
    exact ⟨fun h _ => h, fun h => h Fin.elim0⟩
  | succ k ih =>
    change holdsCode env (cForall (cForallN k body)) ↔ _
    rw [holdsCode_cForall]
    constructor
    · intro h v
      rw [prependVec_succ]
      exact (ih _).mp (h (v 0)) (fun i => v ⟨i.val + 1, by omega⟩)
    · intro h x
      rw [ih]
      intro v
      let w : Fin (k + 1) → ℝ := fun i => if hi : i.val = 0 then x else v ⟨i.val - 1, by omega⟩
      have hw := h w
      rw [prependVec_succ] at hw
      have h1 : (fun i : Fin k => w ⟨i.val + 1, by omega⟩) = v := by
        ext i; simp [w]
      have h0 : w 0 = x := by simp [w]
      simpa [h1, h0] using hw

/-- Top-down variable accessor: at quantifier depth `depth`, variable `id < depth` has de Bruijn
index `depth - 1 - id`. -/
def cVarAt (depth id : ℕ) : ℕ := cVar (depth - 1 - id)

theorem evalTerm_cVarAt_prepend {base n : ℕ} (v : Fin n → ℝ) (env : ℕ → ℝ)
    (i : Fin n) :
    evalTerm (prependVec v env) (cVarAt (base + n) (base + i.val)) = v i := by
  unfold cVarAt
  rw [evalTerm_cVar, prependVec]
  have hlt : base + n - 1 - (base + i.val) < n := by have := i.isLt; omega
  rw [dif_pos hlt]
  congr 1; apply Fin.ext; dsimp; omega

theorem evalTerm_cVarAt_outer {base n id : ℕ} (hid : id < base) (v : Fin n → ℝ) (env : ℕ → ℝ) :
    evalTerm (prependVec v env) (cVarAt (base + n) id) = evalTerm env (cVarAt base id) := by
  unfold cVarAt
  rw [evalTerm_cVar, evalTerm_cVar, prependVec]
  have hge : ¬ (base + n - 1 - id < n) := by omega
  rw [dif_neg hge]
  congr 1; omega

/-- Complex variable accessor for block starting at real variable `offset` (2 real vars per complex). -/
def cxVarAt (depth offset idx : ℕ) : CxCode :=
  (cVarAt depth (offset + 2 * idx), cVarAt depth (offset + (2 * idx + 1)))

theorem evalCx_cxVarAt_prepend {base N : ℕ} (v : Fin (2 * N) → ℝ) (env : ℕ → ℝ) (i : Fin N) :
    evalCx (prependVec v env) (cxVarAt (base + 2 * N) base i.val) =
      ⟨v ⟨2 * i.val, by omega⟩, v ⟨2 * i.val + 1, by omega⟩⟩ := by
  apply Complex.ext
  · simpa [evalCx, cxVarAt] using evalTerm_cVarAt_prepend (base := base) v env ⟨2 * i.val, by omega⟩
  · simpa [evalCx, cxVarAt] using evalTerm_cVarAt_prepend (base := base) v env ⟨2 * i.val + 1, by omega⟩

theorem evalCx_cxVarAt_outer {base n offset idx : ℕ} (h : offset + (2 * idx + 1) < base)
    (v : Fin n → ℝ) (env : ℕ → ℝ) :
    evalCx (prependVec v env) (cxVarAt (base + n) offset idx) =
      evalCx env (cxVarAt base offset idx) := by
  apply Complex.ext
  · exact evalTerm_cVarAt_outer (by omega) v env
  · exact evalTerm_cVarAt_outer h v env

/-! ### Part 5: `Primrec` matrix Hermiticity, `PosSemidef`, `PosDef`, and box enclosure formulas -/

/-- `Primrec` complex combinators. -/
theorem primrec_cxAdd : Primrec₂ cxAdd :=
  Primrec.pair
    (primrec_cAdd.comp (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.snd))
    (primrec_cAdd.comp (Primrec.snd.comp Primrec.fst) (Primrec.snd.comp Primrec.snd))

theorem primrec_cxSub : Primrec₂ cxSub :=
  Primrec.pair
    (primrec_cSub.comp (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.snd))
    (primrec_cSub.comp (Primrec.snd.comp Primrec.fst) (Primrec.snd.comp Primrec.snd))

theorem primrec_cxMul : Primrec₂ cxMul :=
  Primrec.pair
    (primrec_cSub.comp
      (primrec_cMul.comp (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.snd))
      (primrec_cMul.comp (Primrec.snd.comp Primrec.fst) (Primrec.snd.comp Primrec.snd)))
    (primrec_cAdd.comp
      (primrec_cMul.comp (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.snd))
      (primrec_cMul.comp (Primrec.snd.comp Primrec.fst) (Primrec.fst.comp Primrec.snd)))

theorem primrec_cxConj : Primrec cxConj :=
  Primrec.pair Primrec.fst (primrec_cNeg.comp Primrec.snd)

theorem primrec_cxNormSq : Primrec cxNormSq :=
  primrec_cAdd.comp
    (primrec_cMul.comp Primrec.fst Primrec.fst)
    (primrec_cMul.comp Primrec.snd Primrec.snd)

theorem primrec_cxSumList : Primrec cxSumList :=
  Primrec.list_foldl Primrec.id (Primrec.const cxZero)
    (show Primrec₂ (fun (_ : List CxCode) (p : CxCode × CxCode) => cxAdd p.1 p.2) from
      primrec_cxAdd.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))

theorem validCx_cxZero : ValidCxCode cxZero := ⟨validTerm_cZero, validTerm_cZero⟩
theorem validCx_cxOne : ValidCxCode cxOne := ⟨validTerm_cOne, validTerm_cZero⟩
theorem validCx_cxAdd {z w : CxCode} (hz : ValidCxCode z) (hw : ValidCxCode w) :
    ValidCxCode (cxAdd z w) := ⟨validTerm_cAdd hz.1 hw.1, validTerm_cAdd hz.2 hw.2⟩
theorem validCx_cxSub {z w : CxCode} (hz : ValidCxCode z) (hw : ValidCxCode w) :
    ValidCxCode (cxSub z w) := ⟨validTerm_cSub hz.1 hw.1, validTerm_cSub hz.2 hw.2⟩
theorem validCx_cxMul {z w : CxCode} (hz : ValidCxCode z) (hw : ValidCxCode w) :
    ValidCxCode (cxMul z w) :=
  ⟨validTerm_cSub (validTerm_cMul hz.1 hw.1) (validTerm_cMul hz.2 hw.2),
   validTerm_cAdd (validTerm_cMul hz.1 hw.2) (validTerm_cMul hz.2 hw.1)⟩
theorem validCx_cxConj {z : CxCode} (hz : ValidCxCode z) : ValidCxCode (cxConj z) :=
  ⟨hz.1, validTerm_cNeg hz.2⟩
theorem validTerm_cxNormSq {z : CxCode} (hz : ValidCxCode z) : ValidTermCode (cxNormSq z) :=
  validTerm_cAdd (validTerm_cMul hz.1 hz.1) (validTerm_cMul hz.2 hz.2)

theorem validCx_cxSumList {zs : List CxCode} (hzs : ∀ z ∈ zs, ValidCxCode z) :
    ValidCxCode (cxSumList zs) := by
  unfold cxSumList
  suffices ∀ (xs : List CxCode) (acc : CxCode), ValidCxCode acc → (∀ z ∈ xs, ValidCxCode z) →
      ValidCxCode (xs.foldl cxAdd acc) from this zs cxZero validCx_cxZero hzs
  intro xs
  induction xs with
  | nil => intro acc hacc _; exact hacc
  | cons x xs ih =>
    intro acc hacc hmem
    exact ih (cxAdd acc x) (validCx_cxAdd hacc (hmem x (List.mem_cons_self ..)))
      (fun z hz => hmem z (List.mem_cons_of_mem _ hz))

/-- Hermiticity formula for an `N × N` matrix `M : ℕ → ℕ → CxCode`. -/
def cIsHermitian (N : ℕ) (M : ℕ → ℕ → CxCode) : ℕ :=
  cAndList ((List.range N).flatMap (fun i =>
    (List.range N).map (fun j =>
      cAnd (cEq (M i j).1 (M j i).1) (cEq (M i j).2 (cNeg (M j i).2)))))

/-- Quadratic form `(star v ⬝ᵥ (M *ᵥ v)).re` for vector `v` at `(depth, vOff)` of length `N`. -/
def cQuadRe (N depth vOff : ℕ) (M : ℕ → ℕ → CxCode) : ℕ :=
  (cxSumList ((List.range N).flatMap (fun i =>
    (List.range N).map (fun j =>
      cxMul (cxConj (cxVarAt depth vOff i)) (cxMul (M i j) (cxVarAt depth vOff j)))))).1

/-- `PosSemidef` formula for an `N × N` matrix whose entries at depth `depth` are given by `M depth`:
`IsHermitian ∧ ∀ v ∈ ℂ^N, 0 ≤ (star v ⬝ᵥ (M *ᵥ v)).re`. -/
def cPosSemidef (N depth : ℕ) (M : ℕ → ℕ → ℕ → CxCode) : ℕ :=
  cAnd (cIsHermitian N (M depth))
    (cForallN (2 * N) (cLe cZero (cQuadRe N (depth + 2 * N) depth (M (depth + 2 * N)))))

/-- `PosDef` formula for an `N × N` matrix:
`IsHermitian ∧ ∀ v ∈ ℂ^N, (0 < ∑ |v_i|^2 → 0 < (star v ⬝ᵥ (M *ᵥ v)).re)`. -/
def cPosDef (N depth : ℕ) (M : ℕ → ℕ → ℕ → CxCode) : ℕ :=
  cAnd (cIsHermitian N (M depth))
    (cForallN (2 * N)
      (cImp (cLt cZero (cSumList ((List.range N).map (fun i => cxNormSq (cxVarAt (depth + 2 * N) depth i)))))
        (cLt cZero (cQuadRe N (depth + 2 * N) depth (M (depth + 2 * N))))))

/-- Box-enclosure membership formula for an `N × N` complex matrix at `(depth, mOff)` inside
a coded box table `boxList : List ℕ` (length `N * N`, entry `i * N + j = codeBox B`). -/
def cInBoxTable (N depth mOff : ℕ) (boxList : List ℕ) : ℕ :=
  cAndList ((List.range N).flatMap (fun i =>
    (List.range N).map (fun j =>
      let bCode := boxList.getD (i * N + j) (codeBox (RatComplexBox.ofInt 0))
      let rePair := (Nat.unpair bCode).1
      let imPair := (Nat.unpair bCode).2
      let z := cxVarAt depth mOff (i * N + j)
      cAnd (cAnd (cLe (cConst (Nat.unpair rePair).1) z.1) (cLe z.1 (cConst (Nat.unpair rePair).2)))
           (cAnd (cLe (cConst (Nat.unpair imPair).1) z.2) (cLe z.2 (cConst (Nat.unpair imPair).2))))))

/-- Semantic equivalence: `cIsHermitian` holds iff the evaluated `Fin N × Fin N` matrix is Hermitian. -/
theorem holdsCode_cIsHermitian (N : ℕ) (M : ℕ → ℕ → CxCode) (env : ℕ → ℝ) :
    holdsCode env (cIsHermitian N M) ↔
      (Matrix.of (fun i j : Fin N => evalCx env (M i.val j.val))).IsHermitian := by
  unfold cIsHermitian
  rw [holdsCode_cAndList]
  simp only [List.mem_flatMap, List.mem_map, List.mem_range]
  constructor
  · intro h
    ext i j
    have hij := h _ ⟨i.val, i.isLt, j.val, j.isLt, rfl⟩
    simp only [holdsCode_cAnd, holdsCode_cEq, evalTerm_cNeg] at hij
    change star (evalCx env (M j.val i.val)) = evalCx env (M i.val j.val)
    apply Complex.ext
    · simpa [evalCx] using hij.1.symm
    · have h2 : -evalTerm env (M j.val i.val).2 = evalTerm env (M i.val j.val).2 := hij.2.symm
      simpa [evalCx] using h2
  · intro hH f ⟨i, hi, j, hj, hf⟩
    subst hf
    have hij := congrFun (congrFun hH.eq ⟨i, hi⟩) ⟨j, hj⟩
    simp only [Matrix.conjTranspose_apply, Matrix.of_apply] at hij
    simp only [holdsCode_cAnd, holdsCode_cEq, evalTerm_cNeg]
    constructor
    · have := congrArg Complex.re hij; simpa [evalCx, Complex.star_def] using this.symm
    · have := congrArg Complex.im hij; simpa [evalCx, Complex.star_def] using this.symm

/-- Helper: `List.sum` over `(List.range N).map f` equals `∑ i : Fin N, f i.val`. -/
theorem list_map_range_sum {α : Type*} [AddCommMonoid α] (N : ℕ) (f : ℕ → α) :
    ((List.range N).map f).sum = ∑ i : Fin N, f i.val := by
  induction N with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
      ih, Fin.sum_univ_castSucc]
    rfl

theorem list_flatMap_range_sum {α : Type*} [AddCommMonoid α] (N : ℕ) (f : ℕ → ℕ → α) :
    (((List.range N).flatMap (fun i => (List.range N).map (fun j => f i j)))).sum =
      ∑ i : Fin N, ∑ j : Fin N, f i.val j.val := by
  have hgen : ∀ (L : List ℕ) (g : ℕ → List α), (L.flatMap g).sum = (L.map (fun i => (g i).sum)).sum := by
    intro L g
    induction L with
    | nil => simp
    | cons x xs ih => simp [List.flatMap_cons, List.sum_append, ih]
  rw [hgen, list_map_range_sum]
  exact Finset.sum_congr rfl (fun i _ => list_map_range_sum N (f i.val))

private theorem star_quad_of_isHermitian {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ}
    (hH : A.IsHermitian) (w : Fin N → ℂ) :
    star (star w ⬝ᵥ (A *ᵥ w)) = star w ⬝ᵥ (A *ᵥ w) := by
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum, star_sum, star_mul', star_star]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  have hij := congrFun (congrFun hH.eq i) j
  simp only [Matrix.conjTranspose_apply] at hij
  rw [hij]; ring

/-- Semantic equivalence: `cPosSemidef` holds iff the evaluated `Fin N × Fin N` matrix is `PosSemidef`. -/
theorem holdsCode_cPosSemidef (N depth : ℕ) (M : ℕ → ℕ → ℕ → CxCode) (env : ℕ → ℝ)
    (hshift : ∀ (v : Fin (2 * N) → ℝ) (i j : Fin N),
      evalCx (prependVec v env) (M (depth + 2 * N) i.val j.val) = evalCx env (M depth i.val j.val)) :
    holdsCode env (cPosSemidef N depth M) ↔
      (Matrix.of (fun i j : Fin N => evalCx env (M depth i.val j.val))).PosSemidef := by
  let A : Matrix (Fin N) (Fin N) ℂ := Matrix.of (fun i j => evalCx env (M depth i.val j.val))
  unfold cPosSemidef
  rw [holdsCode_cAnd, holdsCode_cIsHermitian, holdsCode_cForallN, Matrix.posSemidef_iff_dotProduct_mulVec]
  refine and_congr_right fun hH => ?_
  have hquad_eval : ∀ (v : Fin (2 * N) → ℝ),
      let w : Fin N → ℂ := fun i => ⟨v ⟨2 * i.val, by omega⟩, v ⟨2 * i.val + 1, by omega⟩⟩
      evalTerm (prependVec v env) (cQuadRe N (depth + 2 * N) depth (M (depth + 2 * N))) =
        (star w ⬝ᵥ (A *ᵥ w)).re := by
    intro v w
    unfold cQuadRe
    have hcx : evalCx (prependVec v env) (cxSumList ((List.range N).flatMap (fun i =>
        (List.range N).map (fun j =>
          cxMul (cxConj (cxVarAt (depth + 2 * N) depth i))
            (cxMul (M (depth + 2 * N) i j) (cxVarAt (depth + 2 * N) depth j)))))) =
        star w ⬝ᵥ (A *ᵥ w) := by
      rw [evalCx_cxSumList, List.map_flatMap]
      have hmap : ((List.range N).flatMap (fun i =>
          ((List.range N).map (fun j =>
            cxMul (cxConj (cxVarAt (depth + 2 * N) depth i))
              (cxMul (M (depth + 2 * N) i j) (cxVarAt (depth + 2 * N) depth j)))).map
            (evalCx (prependVec v env)))).sum =
          ∑ i : Fin N, ∑ j : Fin N,
            evalCx (prependVec v env)
              (cxMul (cxConj (cxVarAt (depth + 2 * N) depth i.val))
                (cxMul (M (depth + 2 * N) i.val j.val) (cxVarAt (depth + 2 * N) depth j.val))) := by
        simpa [List.map_map, Function.comp_def] using
          list_flatMap_range_sum N (fun i j => evalCx (prependVec v env)
            (cxMul (cxConj (cxVarAt (depth + 2 * N) depth i))
              (cxMul (M (depth + 2 * N) i j) (cxVarAt (depth + 2 * N) depth j))))
      rw [hmap]
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
      simp only [evalCx_cxMul, evalCx_cxConj, evalCx_cxVarAt_prepend, hshift v i j, A, w, Matrix.of_apply]
    have hre := congrArg Complex.re hcx
    simpa [evalCx] using hre
  -- Bijection between `Fin (2 * N) → ℝ` and `Fin N → ℂ`.
  constructor
  · intro hall w
    let v : Fin (2 * N) → ℝ := fun k =>
      if k.val % 2 = 0 then (w ⟨k.val / 2, by omega⟩).re else (w ⟨k.val / 2, by omega⟩).im
    have hw_eq : (fun i : Fin N => (⟨v ⟨2 * i.val, by omega⟩, v ⟨2 * i.val + 1, by omega⟩⟩ : ℂ)) = w := by
      ext i
      apply Complex.ext
      · simp [v]
      · simp [v, Nat.mul_add_div (by norm_num : 0 < 2)]
    have hv := hall v
    simp only [holdsCode_cLe, evalTerm_cZero] at hv
    rw [hquad_eval v, hw_eq] at hv
    have him : (star w ⬝ᵥ (A *ᵥ w)).im = 0 := by
      have hself := star_quad_of_isHermitian hH w
      have := congrArg Complex.im hself
      simp only [Complex.star_def, Complex.conj_im] at this
      linarith
    rw [Complex.le_def]
    exact ⟨hv, him.symm⟩
  · intro hall v
    simp only [holdsCode_cLe, evalTerm_cZero]
    rw [hquad_eval v]
    exact (Complex.le_def.mp (hall _)).1

/-- Semantic equivalence: `cPosDef` holds iff the evaluated `Fin N × Fin N` matrix is `PosDef`. -/
theorem holdsCode_cPosDef (N depth : ℕ) (M : ℕ → ℕ → ℕ → CxCode) (env : ℕ → ℝ)
    (hshift : ∀ (v : Fin (2 * N) → ℝ) (i j : Fin N),
      evalCx (prependVec v env) (M (depth + 2 * N) i.val j.val) = evalCx env (M depth i.val j.val)) :
    holdsCode env (cPosDef N depth M) ↔
      (Matrix.of (fun i j : Fin N => evalCx env (M depth i.val j.val))).PosDef := by
  let A : Matrix (Fin N) (Fin N) ℂ := Matrix.of (fun i j => evalCx env (M depth i.val j.val))
  unfold cPosDef
  rw [holdsCode_cAnd, holdsCode_cIsHermitian, holdsCode_cForallN, Matrix.posDef_iff_dotProduct_mulVec]
  refine and_congr_right fun hH => ?_
  have hnorm_eval : ∀ (v : Fin (2 * N) → ℝ),
      let w : Fin N → ℂ := fun i => ⟨v ⟨2 * i.val, by omega⟩, v ⟨2 * i.val + 1, by omega⟩⟩
      evalTerm (prependVec v env)
        (cSumList ((List.range N).map (fun i => cxNormSq (cxVarAt (depth + 2 * N) depth i)))) =
        ∑ i : Fin N, ‖w i‖ ^ 2 := by
    intro v w
    rw [evalTerm_cSumList, List.map_map, list_map_range_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    simp [Function.comp_def, evalTerm_cxNormSq, evalCx_cxVarAt_prepend, w]
  have hquad_eval : ∀ (v : Fin (2 * N) → ℝ),
      let w : Fin N → ℂ := fun i => ⟨v ⟨2 * i.val, by omega⟩, v ⟨2 * i.val + 1, by omega⟩⟩
      evalTerm (prependVec v env) (cQuadRe N (depth + 2 * N) depth (M (depth + 2 * N))) =
        (star w ⬝ᵥ (A *ᵥ w)).re := by
    intro v w
    unfold cQuadRe
    have hcx : evalCx (prependVec v env) (cxSumList ((List.range N).flatMap (fun i =>
        (List.range N).map (fun j =>
          cxMul (cxConj (cxVarAt (depth + 2 * N) depth i))
            (cxMul (M (depth + 2 * N) i j) (cxVarAt (depth + 2 * N) depth j)))))) =
        star w ⬝ᵥ (A *ᵥ w) := by
      rw [evalCx_cxSumList, List.map_flatMap]
      have hmap := list_flatMap_range_sum N (fun i j => evalCx (prependVec v env)
        (cxMul (cxConj (cxVarAt (depth + 2 * N) depth i))
          (cxMul (M (depth + 2 * N) i j) (cxVarAt (depth + 2 * N) depth j))))
      simp only [List.map_map, Function.comp_def] at hmap ⊢
      rw [hmap]
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
      simp only [evalCx_cxMul, evalCx_cxConj, evalCx_cxVarAt_prepend, hshift v i j, A, w, Matrix.of_apply]
    have hre := congrArg Complex.re hcx
    simpa [evalCx] using hre
  constructor
  · intro hall w hw_ne
    let v : Fin (2 * N) → ℝ := fun k =>
      if k.val % 2 = 0 then (w ⟨k.val / 2, by omega⟩).re else (w ⟨k.val / 2, by omega⟩).im
    have hw_eq : (fun i : Fin N => (⟨v ⟨2 * i.val, by omega⟩, v ⟨2 * i.val + 1, by omega⟩⟩ : ℂ)) = w := by
      ext i
      apply Complex.ext
      · simp [v]
      · simp [v, Nat.mul_add_div (by norm_num : 0 < 2)]
    have hv := hall v
    simp only [holdsCode_cImp, holdsCode_cLt, evalTerm_cZero] at hv
    rw [hnorm_eval v, hquad_eval v, hw_eq] at hv
    have hpos_norm : 0 < ∑ i : Fin N, ‖w i‖ ^ 2 := by
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hw_ne
      exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨i, Finset.mem_univ i, sq_pos_of_pos (norm_pos_iff.mpr hi)⟩
    have hre_pos := hv hpos_norm
    have him : (star w ⬝ᵥ (A *ᵥ w)).im = 0 := by
      have hself := star_quad_of_isHermitian hH w
      have := congrArg Complex.im hself
      simp only [Complex.star_def, Complex.conj_im] at this
      linarith
    rw [Complex.lt_def]
    exact ⟨hre_pos, him.symm⟩
  · intro hall v
    simp only [holdsCode_cImp, holdsCode_cLt, evalTerm_cZero]
    rw [hnorm_eval v, hquad_eval v]
    intro hpos_norm
    let w : Fin N → ℂ := fun i => ⟨v ⟨2 * i.val, by omega⟩, v ⟨2 * i.val + 1, by omega⟩⟩
    have hw_ne : w ≠ 0 := by
      intro h0
      have : ∑ i : Fin N, ‖w i‖ ^ 2 = 0 := by simp [h0]
      linarith
    have hlt := hall hw_ne
    exact (Complex.lt_def.mp hlt).1

end UniqueGroundState1DSpectralGap
