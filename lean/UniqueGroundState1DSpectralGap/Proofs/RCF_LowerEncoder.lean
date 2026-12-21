-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import UniqueGroundState1DSpectralGap.Proofs.RCF_Core
public import UniqueGroundState1DSpectralGap.Proofs.Sec5_Rounding
public import Mathlib.Topology.Compactness.Compact

@[expose] public section

namespace UniqueGroundState1DSpectralGap

open scoped BigOperators Matrix ComplexOrder
open Filter Topology

/-! ## Unconditional Pure-Mathlib Computable Lower-Certificate RCF Encoder

Defines a concrete, primitive-recursive (`Primrec`, hence `Computable`) RCF encoder
`encodeLowerCode` / `canonicalEncodeLower` deciding existence of a finite Section 5
window certificate (`HasFiniteCertificate spec h`), and proves **100% unconditionally
in pure Mathlib (zero external inputs)**:
1. `validFormula_encodeLowerCode`: `ValidFormulaCode (encodeLowerCode ...)`.
2. `primrec_encodeLowerCode`: `Primrec encodeLowerCode` (hence `Computable`).
3. `canonical_lower_iff`: for every `spec`, `name` with `NamesInteraction spec name`,
   and `h : ℚ` (`0 < h`),
   `(∃ t, rcf.decide (canonicalEncodeLower spec.d spec.r (name.box t) h t) = true) ↔
    HasFiniteCertificate spec h`. -/

/-! ### Part 1: Packed `ℕ`-level `Primrec` combinators, `flatGrid`, rational checks & pattern decoding -/

/-- Packed complex term code `Nat.pair re im : ℕ` for shallow `Primrec` matrix operations. -/
abbrev PkCx : Type := ℕ
/-- Flat row-major `N × N` matrix of packed complex term codes (`List ℕ`). -/
abbrev MatCode : Type := List ℕ

/-- Reusable 2D rectangle flattening helper (keeps `Primrec` proofs O(1) without `whnf` blowup). -/
def flatRect {α : Type*} (M N : ℕ) (f : ℕ → ℕ → α) : List α :=
  (List.range M).flatMap (fun a => (List.range N).map (fun b => f a b))

/-- Reusable `N × N` square grid flattening helper. -/
def flatGrid {α : Type*} (N : ℕ) (f : ℕ → ℕ → α) : List α :=
  flatRect N N f

theorem primrec_flatRect {α β : Type*} [Primcodable α] [Primcodable β]
    {fM fN : α → ℕ} {fE : α → ℕ → ℕ → β}
    (hM : Primrec fM) (hN : Primrec fN)
    (hE : Primrec (fun p : α × (ℕ × ℕ) => fE p.1 p.2.1 p.2.2)) :
    Primrec (fun x : α => flatRect (fM x) (fN x) (fE x)) :=
  Primrec.list_flatMap (Primrec.list_range.comp hM)
    (Primrec.list_map (Primrec.list_range.comp (hN.comp Primrec.fst))
      (hE.comp (Primrec.pair (Primrec.fst.comp Primrec.fst)
        (Primrec.pair (Primrec.snd.comp Primrec.fst) Primrec.snd))))

theorem primrec_flatGrid {α β : Type*} [Primcodable α] [Primcodable β]
    {fN : α → ℕ} {fE : α → ℕ → ℕ → β}
    (hN : Primrec fN)
    (hE : Primrec (fun p : α × (ℕ × ℕ) => fE p.1 p.2.1 p.2.2)) :
    Primrec (fun x : α => flatGrid (fN x) (fE x)) :=
  primrec_flatRect hN hN hE

theorem mem_flatRect {α : Type*} {M N : ℕ} {f : ℕ → ℕ → α} {x : α} :
    x ∈ flatRect M N f ↔ ∃ a < M, ∃ b < N, f a b = x := by
  simp [flatRect]

theorem mem_flatGrid {α : Type*} {N : ℕ} {f : ℕ → ℕ → α} {x : α} :
    x ∈ flatGrid N f ↔ ∃ a < N, ∃ b < N, f a b = x :=
  mem_flatRect

theorem flatGrid_getD {α : Type*} (N : ℕ) (f : ℕ → ℕ → α) (d : α) {a b : ℕ}
    (ha : a < N) (hb : b < N) :
    (flatGrid N f).getD (a * N + b) d = f a b := by
  have haux : ∀ (M : ℕ), a < M →
      ((List.range M).flatMap (fun i => (List.range N).map (fun j => f i j))).getD (a * N + b) d = f a b := by
    intro M
    induction M with
    | zero => omega
    | succ k ih =>
      intro hak
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
      have hlen : ((List.range k).flatMap (fun i => (List.range N).map (fun j => f i j))).length = k * N := by
        clear ih hak
        induction k with
        | zero => simp
        | succ m ihm =>
          rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.length_append, ihm,
            List.length_map, List.length_range, Nat.succ_mul]
      by_cases hlt : a < k
      · have hidx : a * N + b < ((List.range k).flatMap (fun i => (List.range N).map (fun j => f i j))).length := by
          rw [hlen]; nlinarith
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hidx, ← List.getD_eq_getElem?_getD]
        exact ih hlt
      · have haeq : a = k := by omega
        subst haeq
        have hle : ((List.range a).flatMap (fun i => (List.range N).map (fun j => f i j))).length ≤ a * N + b := by
          rw [hlen]; omega
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_right hle, hlen, Nat.add_sub_cancel_left]
        rw [List.getElem?_map, List.getElem?_range hb]
        simp
  exact haux N ha

def pkCx (z : CxCode) : PkCx := Nat.pair z.1 z.2
def upkCx (c : PkCx) : CxCode := Nat.unpair c

@[simp] theorem upkCx_pkCx (z : CxCode) : upkCx (pkCx z) = z := Nat.unpair_pair z.1 z.2
@[simp] theorem pkCx_upkCx (c : PkCx) : pkCx (upkCx c) = c := Nat.pair_unpair c

def pkZero : PkCx := pkCx cxZero
def pkOne : PkCx := pkCx cxOne
def pkAdd (a b : PkCx) : PkCx := pkCx (cxAdd (upkCx a) (upkCx b))
def pkSub (a b : PkCx) : PkCx := pkCx (cxSub (upkCx a) (upkCx b))
def pkMul (a b : PkCx) : PkCx := pkCx (cxMul (upkCx a) (upkCx b))
def pkConj (a : PkCx) : PkCx := pkCx (cxConj (upkCx a))
def pkNormSq (a : PkCx) : ℕ := cxNormSq (upkCx a)
def pkScale (rTerm : ℕ) (a : PkCx) : PkCx :=
  Nat.pair (cMul rTerm (Nat.unpair a).1) (cMul rTerm (Nat.unpair a).2)
def pkSumList (zs : List PkCx) : PkCx := zs.foldl pkAdd pkZero

def natListSum (xs : List ℕ) : ℕ := xs.foldl Nat.add 0
def boolListAll (bs : List Bool) : Bool := bs.foldl Bool.and true
def boolListAny (bs : List Bool) : Bool := bs.foldl Bool.or false

theorem natListSum_eq (xs : List ℕ) : natListSum xs = xs.sum := by
  unfold natListSum
  suffices ∀ acc, xs.foldl Nat.add acc = acc + xs.sum by simpa using this 0
  induction xs with
  | nil => intro acc; simp
  | cons x xs ih => intro acc; simp [List.foldl_cons, ih, Nat.add_assoc]

theorem boolListAll_eq (bs : List Bool) : boolListAll bs = bs.all id := by
  unfold boolListAll
  suffices ∀ acc, bs.foldl Bool.and acc = (acc && bs.all id) by simpa using this true
  induction bs with
  | nil => intro acc; simp
  | cons b bs ih => intro acc; simp [List.foldl_cons, ih, Bool.and_assoc]

theorem boolListAny_eq (bs : List Bool) : boolListAny bs = bs.any id := by
  unfold boolListAny
  suffices ∀ acc, bs.foldl Bool.or acc = (acc || bs.any id) by simpa using this false
  induction bs with
  | nil => intro acc; simp
  | cons b bs ih => intro acc; simp [List.foldl_cons, ih, Bool.or_assoc]

theorem primrec_natPow : Primrec₂ (fun a b : ℕ => a ^ b) := by
  have h := Primrec.nat_rec' (f := fun p : ℕ × ℕ => p.2) Primrec.snd (Primrec.const 1)
    (show Primrec₂ (fun (p : ℕ × ℕ) (q : ℕ × ℕ) => q.2 * p.1) from
      Primrec.nat_mul.comp (Primrec.snd.comp Primrec.snd) (Primrec.fst.comp Primrec.fst))
  exact h.of_eq (fun p => by
    induction p.2 with
    | zero => rfl
    | succ k ih => simp only [Nat.pow_succ, ← ih])

theorem primrec_natListSum : Primrec natListSum :=
  Primrec.list_foldl Primrec.id (Primrec.const 0)
    (show Primrec₂ (fun (_ : List ℕ) (p : ℕ × ℕ) => p.1 + p.2) from
      Primrec.nat_add.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))

theorem primrec_boolListAll : Primrec boolListAll :=
  Primrec.list_foldl Primrec.id (Primrec.const true)
    (show Primrec₂ (fun (_ : List Bool) (p : Bool × Bool) => p.1 && p.2) from
      Primrec.and.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))

theorem primrec_boolListAny : Primrec boolListAny :=
  Primrec.list_foldl Primrec.id (Primrec.const false)
    (show Primrec₂ (fun (_ : List Bool) (p : Bool × Bool) => p.1 || p.2) from
      Primrec.or.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))

theorem primrec_pkCx : Primrec pkCx := Primrec₂.natPair.comp Primrec.fst Primrec.snd
theorem primrec_upkCx : Primrec upkCx := Primrec.unpair
theorem primrec_pkAdd : Primrec₂ pkAdd :=
  primrec_pkCx.comp (primrec_cxAdd.comp (primrec_upkCx.comp Primrec.fst) (primrec_upkCx.comp Primrec.snd))
theorem primrec_pkSub : Primrec₂ pkSub :=
  primrec_pkCx.comp (primrec_cxSub.comp (primrec_upkCx.comp Primrec.fst) (primrec_upkCx.comp Primrec.snd))
theorem primrec_pkMul : Primrec₂ pkMul :=
  primrec_pkCx.comp (primrec_cxMul.comp (primrec_upkCx.comp Primrec.fst) (primrec_upkCx.comp Primrec.snd))
theorem primrec_pkConj : Primrec pkConj :=
  primrec_pkCx.comp (primrec_cxConj.comp primrec_upkCx)
theorem primrec_pkNormSq : Primrec pkNormSq :=
  primrec_cxNormSq.comp primrec_upkCx
theorem primrec_pkScale : Primrec₂ pkScale :=
  Primrec₂.natPair.comp
    (primrec_cMul.comp Primrec.fst (Primrec.fst.comp (Primrec.unpair.comp Primrec.snd)))
    (primrec_cMul.comp Primrec.fst (Primrec.snd.comp (Primrec.unpair.comp Primrec.snd)))
theorem primrec_pkSumList : Primrec pkSumList :=
  Primrec.list_foldl Primrec.id (Primrec.const pkZero)
    (show Primrec₂ (fun (_ : List PkCx) (p : PkCx × PkCx) => pkAdd p.1 p.2) from
      primrec_pkAdd.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))

theorem primrec_cVarAt' : Primrec₂ cVarAt :=
  primrec_cVar.comp (Primrec.nat_sub.comp (Primrec.nat_sub.comp Primrec.fst (Primrec.const 1)) Primrec.snd)

def pkVarAt (depth offset idx : ℕ) : PkCx := pkCx (cxVarAt depth offset idx)

theorem primrec_pkVarAt : Primrec (fun p : (ℕ × ℕ) × ℕ => pkVarAt p.1.1 p.1.2 p.2) := by
  have hd : Primrec (fun p : (ℕ × ℕ) × ℕ => p.1.1) := Primrec.fst.comp Primrec.fst
  have ho : Primrec (fun p : (ℕ × ℕ) × ℕ => p.1.2) := Primrec.snd.comp Primrec.fst
  have h2 : Primrec (fun p : (ℕ × ℕ) × ℕ => 2 * p.2) := Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd
  exact Primrec₂.natPair.comp
    (primrec_cVarAt'.comp hd (Primrec.nat_add.comp ho h2))
    (primrec_cVarAt'.comp hd (Primrec.nat_add.comp ho (Primrec.nat_add.comp h2 (Primrec.const 1))))

/-- Decidable (`Primrec`) positivity check for a `codeRat q`. -/
def isPosRatCode (qCode : ℕ) : Bool :=
  let p := Nat.unpair qCode
  decide (p.1 % 2 = 0) && decide (p.1 ≠ 0) && decide (p.2 ≠ 0)

theorem isPosRatCode_codeRat (q : ℚ) : isPosRatCode (codeRat q) = decide (0 < q) := by
  unfold isPosRatCode codeRat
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
      intro hpos; have := Rat.num_pos.mpr hpos; rw [hnum] at this; exact absurd this (by omega)
    have henc : Encodable.encode (Int.negSucc k) = 2 * k + 1 := rfl
    rw [henc, decide_eq_false hqneg]
    have hm : (2 * k + 1) % 2 ≠ 0 := by omega
    simp

theorem primrec_isPosRatCode : Primrec isPosRatCode :=
  Primrec.and.comp
    (Primrec.and.comp
      (Primrec.eq.comp (Primrec.nat_mod.comp (Primrec.fst.comp Primrec.unpair) (Primrec.const 2))
        (Primrec.const 0)).decide
      ((Primrec.eq.comp (Primrec.fst.comp Primrec.unpair) (Primrec.const 0)).not).decide)
    ((Primrec.eq.comp (Primrec.snd.comp Primrec.unpair) (Primrec.const 0)).not).decide

/-- Decidable (`Primrec`) coprimality test on positive naturals `a, b`. -/
def isCoprimeBool (a b : ℕ) : Bool :=
  boolListAll ((List.range (a + 1)).map (fun d =>
    decide (d < 2) || decide (a % d ≠ 0) || decide (b % d ≠ 0)))

theorem isCoprimeBool_eq_true_iff {a b : ℕ} (ha : 1 ≤ a) :
    isCoprimeBool a b = true ↔ Nat.Coprime a b := by
  unfold isCoprimeBool
  rw [boolListAll_eq, List.all_map, List.all_eq_true]
  simp only [Function.comp_def, id_eq, List.mem_range, Bool.or_eq_true, decide_eq_true_eq]
  constructor
  · intro hall
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    have hpos : 0 < Nat.gcd a b := Nat.gcd_pos_of_pos_left b (by omega)
    have hle : Nat.gcd a b ≤ a := Nat.gcd_le_left b (by omega)
    have hge2 : 2 ≤ Nat.gcd a b := by omega
    have h1 := hall (Nat.gcd a b) (by omega)
    have hd1 : a % Nat.gcd a b = 0 := Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_left a b)
    have hd2 : b % Nat.gcd a b = 0 := Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_right a b)
    rcases h1 with (hlt | hna) | hnb
    · omega
    · exact hna hd1
    · exact hnb hd2
  · intro hcop d hd
    by_cases h2 : d < 2
    · exact Or.inl (Or.inl h2)
    · by_cases ha0 : a % d = 0
      · by_cases hb0 : b % d = 0
        · exfalso
          have hdvd : d ∣ Nat.gcd a b := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero ha0) (Nat.dvd_of_mod_eq_zero hb0)
          rw [hcop.gcd_eq_one] at hdvd
          have := Nat.le_of_dvd Nat.zero_lt_one hdvd
          omega
        · exact Or.inr hb0
      · exact Or.inl (Or.inr ha0)

theorem primrec_isCoprimeBool : Primrec₂ isCoprimeBool := by
  have hmap : Primrec (fun p : ℕ × ℕ => (List.range (p.1 + 1)).map (fun d =>
      decide (d < 2) || decide (p.1 % d ≠ 0) || decide (p.2 % d ≠ 0))) :=
    Primrec.list_map (Primrec.list_range.comp (Primrec.succ.comp Primrec.fst))
      (show Primrec₂ (fun (p : ℕ × ℕ) (d : ℕ) =>
          decide (d < 2) || decide (p.1 % d ≠ 0) || decide (p.2 % d ≠ 0)) from
        Primrec.or.comp
          (Primrec.or.comp
            (Primrec.nat_lt.comp Primrec.snd (Primrec.const 2)).decide
            ((Primrec.eq.comp (Primrec.nat_mod.comp (Primrec.fst.comp Primrec.fst) Primrec.snd) (Primrec.const 0)).not).decide)
          ((Primrec.eq.comp (Primrec.nat_mod.comp (Primrec.snd.comp Primrec.fst) Primrec.snd) (Primrec.const 0)).not).decide)
  exact primrec_boolListAll.comp hmap

/-- Positive rational Gödel code from raw `(num_minus_1, den_minus_1)` pair code. -/
def posRatNum (p : ℕ) : ℕ := (Nat.unpair p).1 + 1
def posRatDen (p : ℕ) : ℕ := (Nat.unpair p).2 + 1
def posRatCode (p : ℕ) : ℕ := Nat.pair (2 * posRatNum p) (posRatDen p)

theorem posRatCode_valid_of_coprime {p : ℕ} (hcop : Nat.Coprime (posRatNum p) (posRatDen p)) :
    posRatCode p = codeRat ((posRatNum p : ℚ) / (posRatDen p : ℚ)) := by
  set a := posRatNum p
  set b := posRatDen p
  have ha : 0 < a := Nat.succ_pos _
  have hb : 0 < b := Nat.succ_pos _
  set q : ℚ := (a : ℚ) / (b : ℚ)
  have hq_pos : 0 < q := div_pos (Nat.cast_pos.mpr ha) (Nat.cast_pos.mpr hb)
  have hnum_pos : 0 < q.num := Rat.num_pos.mpr hq_pos
  set n := q.num.toNat
  have hn_cast : (n : ℤ) = q.num := Int.toNat_of_nonneg (le_of_lt hnum_pos)
  have hq_eq : ((q.num : ℚ) / (q.den : ℚ)) = (a : ℚ) / (b : ℚ) := by
    rw [Rat.num_div_den]
  have hcrossQ : ((n * b : ℕ) : ℚ) = ((a * q.den : ℕ) : ℚ) := by
    have hb0 : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hb)
    have hqd0 : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_ne_zero
    have h1 : (q.num : ℚ) * (b : ℚ) = (a : ℚ) * (q.den : ℚ) := by
      have := (div_eq_div_iff hqd0 hb0).mp hq_eq
      exact this
    push_cast
    have h2 : (n : ℚ) = (q.num : ℚ) := by exact_mod_cast hn_cast
    rw [h2]; exact h1
  have hcross : n * b = a * q.den := Nat.cast_injective hcrossQ
  have hcop_nq : Nat.Coprime n q.den := by
    have hred := q.reduced
    have habs : q.num.natAbs = n := by
      have h1 : (q.num.natAbs : ℤ) = q.num := Int.natAbs_of_nonneg (le_of_lt hnum_pos)
      omega
    rwa [habs] at hred
  have hb_dvd : b ∣ q.den := hcop.symm.dvd_of_dvd_mul_left ⟨n, by linarith⟩
  have hqd_dvd : q.den ∣ b := hcop_nq.symm.dvd_of_dvd_mul_left ⟨a, by linarith⟩
  have hden : q.den = b := Nat.dvd_antisymm hqd_dvd hb_dvd
  have hn_eq : n = a := Nat.eq_of_mul_eq_mul_right hb (by rw [hcross, hden])
  have hnum : q.num = (a : ℤ) := by rw [← hn_cast, hn_eq]
  rw [codeRat, hnum, hden, posRatCode]
  have henc : Encodable.encode (a : ℤ) = 2 * a := rfl
  rw [henc]

theorem decodeRatCode_posRatCode_of_coprime {p : ℕ} (hcop : Nat.Coprime (posRatNum p) (posRatDen p)) :
    decodeRatCode (posRatCode p) = (posRatNum p : ℚ) / (posRatDen p : ℚ) := by
  rw [posRatCode_valid_of_coprime hcop, decodeRatCode_codeRat]

theorem validRatCode_posRatCode_of_coprime {p : ℕ} (hcop : Nat.Coprime (posRatNum p) (posRatDen p)) :
    ValidRatCode (posRatCode p) :=
  ⟨(posRatNum p : ℚ) / (posRatDen p : ℚ), posRatCode_valid_of_coprime hcop⟩

/-- Exact natural-number check of `h < g ∧ ε * flowConstC M h < min 1 (k * (1 - h / g))`
for positive rationals `h = hN / hD`, `M = mN / mD`, `ε = eN / eD`, `k = kN / kD`, `g = gN / gD`. -/
def stabCheckNat (hN hD mN mD eN eD kN kD gN gD : ℕ) : Bool :=
  let lhs := eN * (10 ^ 19) * (hN + 24 * hD) * (hN * mD + 1152 * (mN + mD) * hD) ^ 8
  let den := eD * (hN ^ 9) * (mD ^ 8)
  decide (hN * gD < gN * hD) &&
  decide (lhs < den) &&
  decide (lhs * kD * gN * hD < kN * (gN * hD - hN * gD) * den)

theorem stabCheckNat_eq_true_iff {hN hD mN mD eN eD kN kD gN gD : ℕ}
    (hhN : 0 < hN) (hhD : 0 < hD) (hmD : 0 < mD) (heD : 0 < eD) (hkD : 0 < kD) (hgN : 0 < gN) (hgD : 0 < gD) :
    stabCheckNat hN hD mN mD eN eD kN kD gN gD = true ↔
      ((hN : ℝ) / (hD : ℝ) < (gN : ℝ) / (gD : ℝ) ∧
       ((eN : ℝ) / (eD : ℝ)) * flowConstC ((mN : ℝ) / (mD : ℝ)) ((hN : ℝ) / (hD : ℝ)) <
         min 1 (((kN : ℝ) / (kD : ℝ)) * (1 - ((hN : ℝ) / (hD : ℝ)) / ((gN : ℝ) / (gD : ℝ))))) := by
  have hhNR : (0 : ℝ) < hN := Nat.cast_pos.mpr hhN
  have hhDR : (0 : ℝ) < hD := Nat.cast_pos.mpr hhD
  have hmDR : (0 : ℝ) < mD := Nat.cast_pos.mpr hmD
  have heDR : (0 : ℝ) < eD := Nat.cast_pos.mpr heD
  have hkDR : (0 : ℝ) < kD := Nat.cast_pos.mpr hkD
  have hgNR : (0 : ℝ) < gN := Nat.cast_pos.mpr hgN
  have hgDR : (0 : ℝ) < gD := Nat.cast_pos.mpr hgD
  let lhs : ℕ := eN * (10 ^ 19) * (hN + 24 * hD) * (hN * mD + 1152 * (mN + mD) * hD) ^ 8
  let den : ℕ := eD * (hN ^ 9) * (mD ^ 8)
  have hden_pos : (0 : ℝ) < (den : ℝ) := by dsimp only [den]; positivity
  have hflow_eq : ((eN : ℝ) / (eD : ℝ)) * flowConstC ((mN : ℝ) / (mD : ℝ)) ((hN : ℝ) / (hD : ℝ)) =
      (lhs : ℝ) / (den : ℝ) := by
    unfold flowConstC
    dsimp only [lhs, den]
    push_cast
    field_simp [ne_of_gt hhNR, ne_of_gt hhDR, ne_of_gt hmDR, ne_of_gt heDR]
    ring
  unfold stabCheckNat
  simp only [Bool.and_eq_true, decide_eq_true_eq, lt_min_iff, hflow_eq]
  change ((hN * gD < gN * hD ∧ lhs < den) ∧ lhs * kD * gN * hD < kN * (gN * hD - hN * gD) * den) ↔ _
  have hlt_hg : (hN * gD < gN * hD) ↔ ((hN : ℝ) / (hD : ℝ) < (gN : ℝ) / (gD : ℝ)) := by
    rw [div_lt_div_iff₀ hhDR hgDR]
    exact_mod_cast Iff.rfl
  have hlt_1 : (lhs < den) ↔ ((lhs : ℝ) / (den : ℝ) < 1) := by
    rw [div_lt_one hden_pos]
    exact_mod_cast Iff.rfl
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    have h1R := hlt_hg.mp h1
    have h2R := hlt_1.mp h2
    refine ⟨h1R, h2R, ?_⟩
    have hsub : (1 : ℝ) - ((hN : ℝ) / (hD : ℝ)) / ((gN : ℝ) / (gD : ℝ)) =
        (((gN * hD - hN * gD : ℕ) : ℝ)) / ((gN : ℝ) * (hD : ℝ)) := by
      have hle : hN * gD ≤ gN * hD := le_of_lt h1
      rw [Nat.cast_sub hle]
      push_cast
      field_simp [ne_of_gt hhDR, ne_of_gt hgNR, ne_of_gt hgDR]
    rw [hsub, div_mul_div_comm, div_lt_div_iff₀ hden_pos (by positivity)]
    have h3R : ((lhs * kD * gN * hD : ℕ) : ℝ) < ((kN * (gN * hD - hN * gD) * den : ℕ) : ℝ) := by
      exact_mod_cast h3
    push_cast at h3R
    linarith
  · rintro ⟨h1R, h2R, h3R⟩
    have h1 := hlt_hg.mpr h1R
    have h2 := hlt_1.mpr h2R
    refine ⟨⟨h1, h2⟩, ?_⟩
    have hsub : (1 : ℝ) - ((hN : ℝ) / (hD : ℝ)) / ((gN : ℝ) / (gD : ℝ)) =
        (((gN * hD - hN * gD : ℕ) : ℝ)) / ((gN : ℝ) * (hD : ℝ)) := by
      have hle : hN * gD ≤ gN * hD := le_of_lt h1
      rw [Nat.cast_sub hle]
      push_cast
      field_simp [ne_of_gt hhDR, ne_of_gt hgNR, ne_of_gt hgDR]
    rw [hsub, div_mul_div_comm, div_lt_div_iff₀ hden_pos (by positivity)] at h3R
    have h3R' : ((lhs * kD * gN * hD : ℕ) : ℝ) < ((kN * (gN * hD - hN * gD) * den : ℕ) : ℝ) := by
      push_cast; linarith
    exact_mod_cast h3R'

/-! ### Part 2: Packed pattern decoding (`period, b, m, M, ε, k, g, layerSpecs`) & syntactic guard -/

def lD (k : ℕ) : ℕ := (Nat.unpair (Nat.unpair k).1).1
def lR (k : ℕ) : ℕ := (Nat.unpair (Nat.unpair k).1).2
def lHCode (k : ℕ) : ℕ := (Nat.unpair (Nat.unpair k).2).1
def lT (k : ℕ) : ℕ := (Nat.unpair (Nat.unpair k).2).2
def lPat (k : ℕ) : ℕ := (Nat.unpair (lT k)).1
def lLeft (k : ℕ) : ℕ := (Nat.unpair (lPat k)).1
def lRight (k : ℕ) : ℕ := (Nat.unpair (lPat k)).2
def lPeriod (k : ℕ) : ℕ := (Nat.unpair (lLeft k)).1
def lB (k : ℕ) : ℕ := (Nat.unpair (Nat.unpair (lLeft k)).2).1
def lM (k : ℕ) : ℕ := (Nat.unpair (Nat.unpair (lLeft k)).2).2
def lRats (k : ℕ) : ℕ := (Nat.unpair (lRight k)).1
def lLsCode (k : ℕ) : ℕ := (Nat.unpair (lRight k)).2
def lPM (k : ℕ) : ℕ := (Nat.unpair (lRats k)).1
def lPE (k : ℕ) : ℕ := (Nat.unpair (Nat.unpair (lRats k)).2).1
def lPK (k : ℕ) : ℕ := (Nat.unpair (Nat.unpair (Nat.unpair (lRats k)).2).2).1
def lPG (k : ℕ) : ℕ := (Nat.unpair (Nat.unpair (Nat.unpair (lRats k)).2).2).2
def lLayers (k : ℕ) : List (List (ℕ × ℕ)) :=
  (Encodable.decode (α := List (List (ℕ × ℕ))) (lLsCode k)).getD []

def lDDbl (k : ℕ) : ℕ := lD k * lD k
def lNr (k : ℕ) : ℕ := lD k ^ lR k
def lBlockD (k : ℕ) : ℕ := lDDbl k ^ lB k
def lD2 (k : ℕ) : ℕ := lBlockD k * lBlockD k
def lDm (k : ℕ) : ℕ := lBlockD k ^ lM k
def lN3 (k : ℕ) : ℕ := lDDbl k ^ (3 * lB k)

def layerMaxGateLen (L : List (ℕ × ℕ)) : ℕ := (L.map Prod.snd).foldl max 0
def layersMargin (ls : List (List (ℕ × ℕ))) : ℕ := natListSum (ls.map layerMaxGateLen)

def gateNumVars (dDbl : ℕ) (g : ℕ × ℕ) : ℕ := 2 * (dDbl ^ g.2 * dDbl ^ g.2)
def layerNumVars (dDbl : ℕ) (L : List (ℕ × ℕ)) : ℕ := natListSum (L.map (gateNumVars dDbl))
def totalCircuitVars (dDbl : ℕ) (ls : List (List (ℕ × ℕ))) : ℕ :=
  natListSum (ls.map (layerNumVars dDbl))

def gateVarOffset (dDbl : ℕ) (ls : List (List (ℕ × ℕ))) (li gi : ℕ) : ℕ :=
  natListSum ((List.range li).map (fun i => layerNumVars dDbl (ls.getD i []))) +
  natListSum ((List.range gi).map (fun j => gateNumVars dDbl ((ls.getD li []).getD j (0, 0))))

def lTotalU (k : ℕ) : ℕ := totalCircuitVars (lDDbl k) (lLayers k)
def lDepth2 (k : ℕ) : ℕ := lTotalU k + 2 * (lNr k * lNr k)

def gatePairDisjBool (period : ℕ) (g1 g2 : ℕ × ℕ) : Bool :=
  boolListAll (flatRect g1.2 g2.2 (fun a b => decide ((g1.1 + a) % period ≠ (g2.1 + b) % period)))

def layerDisjEntry (period : ℕ) (L : List (ℕ × ℕ)) (i j : ℕ) : Bool :=
  decide (j ≤ i) || gatePairDisjBool period (L.getD i (0, 0)) (L.getD j (0, 0))

def layerValidBool (period : ℕ) (L : List (ℕ × ℕ)) : Bool :=
  boolListAll (L.map (fun g => decide (1 ≤ g.2) && decide (g.1 < period) && decide (g.2 ≤ period))) &&
  boolListAll (flatGrid L.length (layerDisjEntry period L))

def lowerGuardBool (k : ℕ) : Bool :=
  let hN := (Nat.unpair (lHCode k)).1 / 2
  let hD := (Nat.unpair (lHCode k)).2
  decide (2 ≤ lD k) && decide (1 ≤ lR k) && isPosRatCode (lHCode k) &&
  decide (1 ≤ lPeriod k) && decide (1 ≤ lB k) && decide (lB k % lPeriod k = 0) &&
  decide (2 ≤ lM k) &&
  decide (lR k + 2 * layersMargin (lLayers k) < lB k) &&
  boolListAll ((lLayers k).map (layerValidBool (lPeriod k))) &&
  isCoprimeBool (posRatNum (lPM k)) (posRatDen (lPM k)) &&
  isCoprimeBool (posRatNum (lPE k)) (posRatDen (lPE k)) &&
  isCoprimeBool (posRatNum (lPK k)) (posRatDen (lPK k)) &&
  isCoprimeBool (posRatNum (lPG k)) (posRatDen (lPG k)) &&
  stabCheckNat hN hD
    (posRatNum (lPM k)) (posRatDen (lPM k))
    (posRatNum (lPE k)) (posRatDen (lPE k))
    (posRatNum (lPK k)) (posRatDen (lPK k))
    (posRatNum (lPG k)) (posRatDen (lPG k))

/-! ### Part 3: Flat `MatCode := List ℕ` matrix algebra (using `flatGrid` + named entry functions) -/

def matGet (N : ℕ) (M : MatCode) (a b : ℕ) : PkCx := M.getD (a * N + b) pkZero

def matIdEntry (a b : ℕ) : PkCx := if a = b then pkOne else pkZero
def matId (N : ℕ) : MatCode := flatGrid N matIdEntry

def matMulEntry (N : ℕ) (A B : MatCode) (a b : ℕ) : PkCx :=
  pkSumList ((List.range N).map (fun k => pkMul (matGet N A a k) (matGet N B k b)))
def matMul (N : ℕ) (A B : MatCode) : MatCode := flatGrid N (matMulEntry N A B)

def matConjTransEntry (N : ℕ) (A : MatCode) (a b : ℕ) : PkCx := pkConj (matGet N A b a)
def matConjTrans (N : ℕ) (A : MatCode) : MatCode := flatGrid N (matConjTransEntry N A)

def matAddEntry (N : ℕ) (A B : MatCode) (a b : ℕ) : PkCx := pkAdd (matGet N A a b) (matGet N B a b)
def matAdd (N : ℕ) (A B : MatCode) : MatCode := flatGrid N (matAddEntry N A B)

def matSubEntry (N : ℕ) (A B : MatCode) (a b : ℕ) : PkCx := pkSub (matGet N A a b) (matGet N B a b)
def matSub (N : ℕ) (A B : MatCode) : MatCode := flatGrid N (matSubEntry N A B)

def matVarEntry (N dep off a b : ℕ) : PkCx := pkVarAt dep off (a * N + b)
def matVar (N dep off : ℕ) : MatCode := flatGrid N (matVarEntry N dep off)

def ringSubIdx (dDbl n x len a : ℕ) : ℕ :=
  natListSum ((List.range len).map (fun j => ((a / dDbl ^ ((x + j) % n)) % dDbl) * dDbl ^ j))

def ringSiteHit (n x len k : ℕ) : Bool :=
  boolListAny ((List.range len).map (fun j => decide ((x + j) % n = k)))

def ringDigitEq (dDbl a b k : ℕ) : Bool :=
  decide ((a / dDbl ^ k) % dDbl = (b / dDbl ^ k) % dDbl)

def ringOutsideEq (dDbl n x len a b : ℕ) : Bool :=
  boolListAll ((List.range n).map (fun k => ringSiteHit n x len k || ringDigitEq dDbl a b k))

def matEmbedRingEntry (dDbl n x len : ℕ) (G : MatCode) (a b : ℕ) : PkCx :=
  if ringOutsideEq dDbl n x len a b then
    matGet (dDbl ^ len) G (ringSubIdx dDbl n x len a) (ringSubIdx dDbl n x len b)
  else pkZero

def matEmbedRing (dDbl n x len : ℕ) (G : MatCode) : MatCode :=
  flatGrid (dDbl ^ n) (matEmbedRingEntry dDbl n x len G)

def layerGateFold (dDbl period n dep : ℕ) (ls : List (List (ℕ × ℕ))) (li : ℕ) (acc : MatCode) (gi : ℕ) : MatCode :=
  let g := (ls.getD li []).getD gi (0, 0)
  let off := gateVarOffset dDbl ls li gi
  let G := matVar (dDbl ^ g.2) dep off
  (List.range (n / period)).foldl (fun acc' q =>
    matMul (dDbl ^ n) acc' (matEmbedRing dDbl n ((q * period + g.1) % n) g.2 G)) acc

def layerMatCode (dDbl period n dep : ℕ) (ls : List (List (ℕ × ℕ))) (li : ℕ) : MatCode :=
  (List.range (ls.getD li []).length).foldl (layerGateFold dDbl period n dep ls li) (matId (dDbl ^ n))

def circuitMatCode (dDbl period n dep : ℕ) (ls : List (List (ℕ × ℕ))) : MatCode :=
  (List.range ls.length).foldl (fun acc li =>
    matMul (dDbl ^ n) (layerMatCode dDbl period n dep ls li) acc) (matId (dDbl ^ n))

def dblProj1 (d r a : ℕ) : ℕ :=
  natListSum ((List.range r).map (fun j => (((a / (d * d) ^ j) % (d * d)) / d) * d ^ j))

def dblProj2 (d r a : ℕ) : ℕ :=
  natListSum ((List.range r).map (fun j => (((a / (d * d) ^ j) % (d * d)) % d) * d ^ j))

def doubledIntEntry (d r dep offP a b : ℕ) : PkCx :=
  let Nr := d ^ r
  let a1 := dblProj1 d r a
  let a2 := dblProj2 d r a
  let b1 := dblProj1 d r b
  let b2 := dblProj2 d r b
  pkAdd (if a2 = b2 then pkVarAt dep offP (a1 * Nr + b1) else pkZero)
        (if a1 = b1 then pkConj (pkVarAt dep offP (a2 * Nr + b2)) else pkZero)

def doubledIntMatCode (d r dep offP : ℕ) : MatCode :=
  flatGrid ((d * d) ^ r) (doubledIntEntry d r dep offP)

def raw3bMatCode (k dep : ℕ) : MatCode :=
  let dDbl := lDDbl k
  let b := lB k
  let n := 3 * b
  let N3 := lN3 k
  let S := layersMargin (lLayers k)
  let U := circuitMatCode dDbl (lPeriod k) n dep (lLayers k)
  let UH := matConjTrans N3 U
  let pDbl := doubledIntMatCode (lD k) (lR k) dep (lTotalU k)
  (List.range b).foldl (fun acc x =>
    let term := matEmbedRing dDbl n ((S + x) % n) (lR k) pDbl
    matAdd N3 acc (matMul N3 (matMul N3 U term) UH)) (List.replicate (N3 * N3) pkZero)

def edgeMatEntry (N3 : ℕ) (raw3b : MatCode) (a b : ℕ) : PkCx :=
  let raw := matGet N3 raw3b a b
  if a = b then pkSub raw (matGet N3 raw3b 0 0) else raw

def edgeMatCode (k dep : ℕ) : MatCode :=
  flatGrid (lD2 k) (edgeMatEntry (lN3 k) (raw3bMatCode k dep))

def shiftedEdgeUAt (D : ℕ) (aMat : MatCode) (α : ℕ) : PkCx :=
  if α = 0 then pkZero else matGet (D * D) aMat α 0

def shiftedEdgeDuAt (D : ℕ) (aMat : MatCode) (α β : ℕ) : PkCx :=
  pkAdd (if β = 0 then shiftedEdgeUAt D aMat α else pkZero)
        (if α = 0 then pkConj (shiftedEdgeUAt D aMat β) else pkZero)

def shiftedEdgeEntry (D : ℕ) (aMat : MatCode) (a b : ℕ) : PkCx :=
  let leftOp := if a / D = b / D then shiftedEdgeDuAt D aMat (a % D) (b % D) else pkZero
  let rightOp := if a % D = b % D then shiftedEdgeDuAt D aMat (a / D) (b / D) else pkZero
  pkAdd (pkSub (matGet (D * D) aMat a b) leftOp) rightOp

def shiftedEdgeMatCode (D : ℕ) (aMat : MatCode) : MatCode :=
  flatGrid (D * D) (shiftedEdgeEntry D aMat)

def vacFreeEdgeEntry (D : ℕ) (sMat : MatCode) (a b : ℕ) : PkCx :=
  let D2 := D * D
  let vp := pkAdd (if b = 0 then matGet D2 sMat a 0 else pkZero)
                  (if a = 0 then pkConj (matGet D2 sMat b 0) else pkZero)
  pkSub (matGet D2 sMat a b) vp

def vacFreeEdgeMatCode (D : ℕ) (sMat : MatCode) : MatCode :=
  flatGrid (D * D) (vacFreeEdgeEntry D sMat)

def matEmbedSubEntry (D off len : ℕ) (M : MatCode) (a b : ℕ) : PkCx :=
  if decide (a % D ^ off = b % D ^ off) && decide (a / D ^ (off + len) = b / D ^ (off + len)) then
    matGet (D ^ len) M ((a / D ^ off) % D ^ len) ((b / D ^ off) % D ^ len)
  else pkZero

def matEmbedSub (D m off len : ℕ) (M : MatCode) : MatCode :=
  flatGrid (D ^ m) (matEmbedSubEntry D off len M)

def leftCompressMatCode (D : ℕ) (jMat : MatCode) : MatCode :=
  flatGrid D (fun a b => matGet (D * D) jMat (a * D) (b * D))

def rightCompressMatCode (D : ℕ) (jMat : MatCode) : MatCode :=
  flatGrid D (fun a b => matGet (D * D) jMat a b)

def windowOpMatCode (D m : ℕ) (jMat : MatCode) : MatCode :=
  let Dm := D ^ m
  let wMid := (List.range (m - 1)).foldl (fun acc i =>
    matAdd Dm acc (matEmbedSub D m i 2 jMat)) (List.replicate (Dm * Dm) pkZero)
  matAdd Dm (matAdd Dm (matEmbedSub D m 0 1 (leftCompressMatCode D jMat)) wMid)
    (matEmbedSub D m (m - 1) 1 (rightCompressMatCode D jMat))

def defectCountAt (D m a : ℕ) : ℕ :=
  natListSum ((List.range m).map (fun i => if (a / D ^ i) % D = 0 then 0 else 1))

def scaledWindowDiffEntry (k : ℕ) (wMat : MatCode) (a b : ℕ) : PkCx :=
  let D := lBlockD k
  let m := lM k
  let Dm := lDm k
  let cM := cConst (codeNatRat m)
  let cMg := cMul cM (cConst (posRatCode (lPG k)))
  let cMk2M := cAdd (cMul cM (cConst (posRatCode (lPK k))))
    (cMul (cConst (codeNatRat 2)) (cConst (posRatCode (lPM k))))
  let base := pkScale cM (matGet Dm wMat a b)
  if a = b then
    let rTerm := if a = 0 then cZero else cMg
    let nTerm := cMul cMk2M (cConst (codeNatRat (defectCountAt D m a)))
    pkSub base (Nat.pair (cAdd rTerm nTerm) cZero)
  else base

def scaledWindowDiffMatCode (k dep : ℕ) : MatCode :=
  let D := lBlockD k
  let jMat := vacFreeEdgeMatCode D (shiftedEdgeMatCode D (edgeMatCode k dep))
  let wMat := windowOpMatCode D (lM k) jMat
  flatGrid (lDm k) (scaledWindowDiffEntry k wMat)

def cMatEqIdEntry (N : ℕ) (P : MatCode) (a b : ℕ) : ℕ :=
  let z := upkCx (matGet N P a b)
  let tgt := if a = b then cOne else cZero
  cAnd (cEq z.1 tgt) (cEq z.2 cZero)

def cMatEqId (N : ℕ) (P : MatCode) : ℕ :=
  cAndList (flatGrid N (cMatEqIdEntry N P))

def cMatUnitary (N : ℕ) (A : MatCode) : ℕ :=
  let AH := matConjTrans N A
  cAnd (cMatEqId N (matMul N A AH)) (cMatEqId N (matMul N AH A))

def cGateUnitaryAt (k li gi : ℕ) : ℕ :=
  let ls := lLayers k
  let dDbl := lDDbl k
  let g := (ls.getD li []).getD gi (0, 0)
  let Ng := dDbl ^ g.2
  cMatUnitary Ng (matVar Ng (lTotalU k) (gateVarOffset dDbl ls li gi))

def cAllGatesUnitary (k : ℕ) : ℕ :=
  cAndList ((List.range (lLayers k).length).flatMap (fun li =>
    (List.range ((lLayers k).getD li []).length).map (fun gi => cGateUnitaryAt k li gi)))

def mDiagSubEntry (k : ℕ) (jMat : MatCode) (a b : ℕ) : PkCx :=
  let mDiag := if a = b then Nat.pair (cConst (posRatCode (lPM k))) cZero else pkZero
  pkSub mDiag (matGet (lD2 k) jMat a b)

def mDiagAddEntry (k : ℕ) (jMat : MatCode) (a b : ℕ) : PkCx :=
  let mDiag := if a = b then Nat.pair (cConst (posRatCode (lPM k))) cZero else pkZero
  pkAdd mDiag (matGet (lD2 k) jMat a b)

def mSubJMatCode (k dep : ℕ) : MatCode :=
  let D := lBlockD k
  flatGrid (lD2 k) (mDiagSubEntry k (vacFreeEdgeMatCode D (shiftedEdgeMatCode D (edgeMatCode k dep))))

def mAddJMatCode (k dep : ℕ) : MatCode :=
  let D := lBlockD k
  flatGrid (lD2 k) (mDiagAddEntry k (vacFreeEdgeMatCode D (shiftedEdgeMatCode D (edgeMatCode k dep))))

def lowerInnerFormula (k : ℕ) : ℕ :=
  let D := lBlockD k
  let D2 := lD2 k
  let Dm := lDm k
  let dep2 := lDepth2 k
  let cErat := cConst (posRatCode (lPE k))
  let fPosMinus := cPosDef D2 dep2 (fun dep a b => upkCx (matGet D2 (mSubJMatCode k dep) a b))
  let fPosPlus := cPosDef D2 dep2 (fun dep a b => upkCx (matGet D2 (mAddJMatCode k dep) a b))
  let sMat2 := shiftedEdgeMatCode D (edgeMatCode k dep2)
  let fZNorm := cLt (cSumList ((List.range D2).map (fun a => pkNormSq (matGet D2 sMat2 a 0))))
    (cMul cErat cErat)
  let depW := dep2 + 2 * Dm
  let diffW := scaledWindowDiffMatCode k depW
  let psi0 := upkCx (pkVarAt depW dep2 0)
  let fPsi0 := cAnd (cEq psi0.1 cZero) (cEq psi0.2 cZero)
  let fPsiPos := cLt cZero (cSumList ((List.range Dm).map (fun a => pkNormSq (pkVarAt depW dep2 a))))
  let fQuad := cQuadRe Dm depW dep2 (fun a b => upkCx (matGet Dm diffW a b))
  let fWindow := cForallN (2 * Dm) (cImp (cAnd fPsi0 fPsiPos) (cLt cZero fQuad))
  cAnd fPosMinus (cAnd fPosPlus (cAnd fZNorm fWindow))

def encodeLowerPacked (p : ℕ × List ℕ) : ℕ :=
  let k := p.1
  if lowerGuardBool k then
    let dep2 := lDepth2 k
    let Nr := lNr k
    let offP := lTotalU k
    let fPrem := cAnd (cInBoxTable Nr dep2 offP p.2)
      (cIsHermitian Nr (fun a b => cxVarAt dep2 offP (a * Nr + b)))
    let fForallP := cForallN (2 * (Nr * Nr)) (cImp fPrem (lowerInnerFormula k))
    cExistsN (lTotalU k) (cAnd (cAllGatesUnitary k) fForallP)
  else cFalse

def encodeLowerCode (inp : ((((ℕ × ℕ) × List ℕ) × ℕ) × ℕ)) : ℕ :=
  encodeLowerPacked (Nat.pair (Nat.pair inp.1.1.1.1 inp.1.1.1.2) (Nat.pair inp.1.2 inp.2), inp.1.1.2)

def canonicalEncodeLower (d r : ℕ) (boxes : FiniteBoxTable d r) (h : ℚ) (t : ℕ) : RCFFormula :=
  decodeRCFFormula (encodeLowerCode ((((d, r), codeBoxTable d r boxes), codeRat h), t))

/-! ### Part 4: Fast `Primrec` proof of `encodeLowerCode` (via `primrec_flatGrid` + `pComp`) -/

private theorem pId {α : Type*} [Primcodable α] : Primrec (fun x : α => x) := Primrec.id
private theorem pFst {α β : Type*} [Primcodable α] [Primcodable β] : Primrec (fun p : α × β => p.1) := Primrec.fst
private theorem pSnd {α β : Type*} [Primcodable α] [Primcodable β] : Primrec (fun p : α × β => p.2) := Primrec.snd
private theorem pComp {α β γ : Type*} [Primcodable α] [Primcodable β] [Primcodable γ]
    {f : β → γ} {g : α → β} (hf : Primrec f) (hg : Primrec g) :
    Primrec (fun x => f (g x)) :=
  hf.comp hg
private theorem pCompPair3 {α β₁ β₂ β₃ γ : Type*}
    [Primcodable α] [Primcodable β₁] [Primcodable β₂] [Primcodable β₃] [Primcodable γ]
    {F : β₁ → β₂ → β₃ → γ} {g₁ : α → β₁} {g₂ : α → β₂} {g₃ : α → β₃}
    (hF : Primrec (fun q : (β₁ × β₂) × β₃ => F q.1.1 q.1.2 q.2))
    (h₁ : Primrec g₁) (h₂ : Primrec g₂) (h₃ : Primrec g₃) :
    Primrec (fun x => F (g₁ x) (g₂ x) (g₃ x)) :=
  (hF.comp (Primrec.pair (Primrec.pair h₁ h₂) h₃)).of_eq (fun _ => rfl)
private theorem pCompPair4 {α β₁ β₂ β₃ β₄ γ : Type*}
    [Primcodable α] [Primcodable β₁] [Primcodable β₂] [Primcodable β₃] [Primcodable β₄] [Primcodable γ]
    {F : β₁ → β₂ → β₃ → β₄ → γ} {g₁ : α → β₁} {g₂ : α → β₂} {g₃ : α → β₃} {g₄ : α → β₄}
    (hF : Primrec (fun q : (β₁ × β₂) × (β₃ × β₄) => F q.1.1 q.1.2 q.2.1 q.2.2))
    (h₁ : Primrec g₁) (h₂ : Primrec g₂) (h₃ : Primrec g₃) (h₄ : Primrec g₄) :
    Primrec (fun x => F (g₁ x) (g₂ x) (g₃ x) (g₄ x)) :=
  (hF.comp (Primrec.pair (Primrec.pair h₁ h₂) (Primrec.pair h₃ h₄))).of_eq (fun _ => rfl)

private theorem primrec_lD : Primrec lD :=
  Primrec.fst.comp (Primrec.unpair.comp (Primrec.fst.comp Primrec.unpair))
private theorem primrec_lR : Primrec lR :=
  Primrec.snd.comp (Primrec.unpair.comp (Primrec.fst.comp Primrec.unpair))
private theorem primrec_lHCode : Primrec lHCode :=
  Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair))
private theorem primrec_lT : Primrec lT :=
  Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair))
private theorem primrec_lPat : Primrec lPat := Primrec.fst.comp (Primrec.unpair.comp primrec_lT)
private theorem primrec_lLeft : Primrec lLeft := Primrec.fst.comp (Primrec.unpair.comp primrec_lPat)
private theorem primrec_lRight : Primrec lRight := Primrec.snd.comp (Primrec.unpair.comp primrec_lPat)
private theorem primrec_lPeriod : Primrec lPeriod := Primrec.fst.comp (Primrec.unpair.comp primrec_lLeft)
private theorem primrec_lB : Primrec lB :=
  Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp (Primrec.unpair.comp primrec_lLeft)))
private theorem primrec_lM : Primrec lM :=
  Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp (Primrec.unpair.comp primrec_lLeft)))
private theorem primrec_lRats : Primrec lRats := Primrec.fst.comp (Primrec.unpair.comp primrec_lRight)
private theorem primrec_lLsCode : Primrec lLsCode := Primrec.snd.comp (Primrec.unpair.comp primrec_lRight)
private theorem primrec_lPM : Primrec lPM := Primrec.fst.comp (Primrec.unpair.comp primrec_lRats)
private theorem primrec_lPE : Primrec lPE :=
  Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp (Primrec.unpair.comp primrec_lRats)))
private theorem primrec_lPK : Primrec lPK :=
  Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp (Primrec.unpair.comp primrec_lRats)))))
private theorem primrec_lPG : Primrec lPG :=
  Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp (Primrec.unpair.comp primrec_lRats)))))
private theorem primrec_lLayers : Primrec lLayers :=
  (Primrec.option_getD.comp Primrec.decode (Primrec.const ([] : List (List (ℕ × ℕ))))).comp primrec_lLsCode

private theorem primrec_lDDbl : Primrec lDDbl := Primrec.nat_mul.comp primrec_lD primrec_lD
private theorem primrec_lNr : Primrec lNr := primrec_natPow.comp primrec_lD primrec_lR
private theorem primrec_lBlockD : Primrec lBlockD := primrec_natPow.comp primrec_lDDbl primrec_lB
private theorem primrec_lD2 : Primrec lD2 := Primrec.nat_mul.comp primrec_lBlockD primrec_lBlockD
private theorem primrec_lDm : Primrec lDm := primrec_natPow.comp primrec_lBlockD primrec_lM
private theorem primrec_lN3 : Primrec lN3 :=
  primrec_natPow.comp primrec_lDDbl (Primrec.nat_mul.comp (Primrec.const 3) primrec_lB)

private theorem primrec_posRatNum : Primrec posRatNum :=
  Primrec.succ.comp (Primrec.fst.comp Primrec.unpair)
private theorem primrec_posRatDen : Primrec posRatDen :=
  Primrec.succ.comp (Primrec.snd.comp Primrec.unpair)
private theorem primrec_posRatCode : Primrec posRatCode :=
  Primrec₂.natPair.comp (Primrec.nat_mul.comp (Primrec.const 2) primrec_posRatNum) primrec_posRatDen

private theorem primrec_layerMaxGateLen : Primrec layerMaxGateLen := by
  have hmax : Primrec₂ (max : ℕ → ℕ → ℕ) :=
    Primrec.ite (Primrec.nat_le.comp Primrec.fst Primrec.snd) Primrec.snd Primrec.fst
  have hmap : Primrec (fun L : List (ℕ × ℕ) => L.map Prod.snd) :=
    Primrec.list_map Primrec.id (show Primrec₂ (fun (_ : List (ℕ × ℕ)) (g : ℕ × ℕ) => g.2) from
      Primrec.snd.comp Primrec.snd)
  exact (Primrec.list_foldl hmap (Primrec.const 0)
    (show Primrec₂ (fun (_ : List (ℕ × ℕ)) (p : ℕ × ℕ) => max p.1 p.2) from
      hmax.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))).of_eq (fun _ => rfl)

private theorem primrec_layersMargin : Primrec layersMargin :=
  (primrec_natListSum.comp (Primrec.list_map (Primrec.id (α := List (List (ℕ × ℕ))))
    (show Primrec₂ (fun (_ : List (List (ℕ × ℕ))) (L : List (ℕ × ℕ)) => layerMaxGateLen L) from
      primrec_layerMaxGateLen.comp Primrec.snd))).of_eq (fun _ => rfl)

private theorem primrec_gateNumVars : Primrec₂ gateNumVars := by
  have hp : Primrec (fun p : ℕ × (ℕ × ℕ) => p.1 ^ p.2.2) :=
    primrec_natPow.comp Primrec.fst (Primrec.snd.comp Primrec.snd)
  exact Primrec.nat_mul.comp (Primrec.const 2) (Primrec.nat_mul.comp hp hp)

private theorem primrec_layerNumVars : Primrec₂ layerNumVars :=
  primrec_natListSum.comp (Primrec.list_map Primrec.snd
    (primrec_gateNumVars.comp (Primrec.fst.comp Primrec.fst) Primrec.snd))

private theorem primrec_totalCircuitVars : Primrec₂ totalCircuitVars :=
  primrec_natListSum.comp (Primrec.list_map Primrec.snd
    (primrec_layerNumVars.comp (Primrec.fst.comp Primrec.fst) Primrec.snd))

private theorem primrec_gateVarOffset :
    Primrec (fun p : (ℕ × List (List (ℕ × ℕ))) × (ℕ × ℕ) =>
      gateVarOffset p.1.1 p.1.2 p.2.1 p.2.2) := by
  have hd : Primrec (fun p : (ℕ × List (List (ℕ × ℕ))) × (ℕ × ℕ) => p.1.1) := Primrec.fst.comp Primrec.fst
  have hls : Primrec (fun p : (ℕ × List (List (ℕ × ℕ))) × (ℕ × ℕ) => p.1.2) := Primrec.snd.comp Primrec.fst
  have hli : Primrec (fun p : (ℕ × List (List (ℕ × ℕ))) × (ℕ × ℕ) => p.2.1) := Primrec.fst.comp Primrec.snd
  have hgi : Primrec (fun p : (ℕ × List (List (ℕ × ℕ))) × (ℕ × ℕ) => p.2.2) := Primrec.snd.comp Primrec.snd
  have hL : Primrec (fun p : (ℕ × List (List (ℕ × ℕ))) × (ℕ × ℕ) => p.1.2.getD p.2.1 []) :=
    (Primrec.list_getD ([] : List (ℕ × ℕ))).comp hls hli
  have h1 : Primrec (fun p : (ℕ × List (List (ℕ × ℕ))) × (ℕ × ℕ) =>
      natListSum ((List.range p.2.1).map (fun i => layerNumVars p.1.1 (p.1.2.getD i [])))) :=
    primrec_natListSum.comp (Primrec.list_map (Primrec.list_range.comp hli)
      (primrec_layerNumVars.comp (hd.comp Primrec.fst)
        ((Primrec.list_getD ([] : List (ℕ × ℕ))).comp (hls.comp Primrec.fst) Primrec.snd)))
  have h2 : Primrec (fun p : (ℕ × List (List (ℕ × ℕ))) × (ℕ × ℕ) =>
      natListSum ((List.range p.2.2).map (fun j => gateNumVars p.1.1 ((p.1.2.getD p.2.1 []).getD j (0, 0))))) :=
    primrec_natListSum.comp (Primrec.list_map (Primrec.list_range.comp hgi)
      (primrec_gateNumVars.comp (hd.comp Primrec.fst)
        ((Primrec.list_getD (0, 0)).comp (hL.comp Primrec.fst) Primrec.snd)))
  exact Primrec.nat_add.comp h1 h2

private theorem primrec_lTotalU : Primrec lTotalU :=
  primrec_totalCircuitVars.comp primrec_lDDbl primrec_lLayers

private theorem primrec_lDepth2 : Primrec lDepth2 :=
  Primrec.nat_add.comp primrec_lTotalU
    (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.nat_mul.comp primrec_lNr primrec_lNr))

private theorem primrec_gatePairDisjBool :
    Primrec (fun p : (ℕ × (ℕ × ℕ)) × (ℕ × ℕ) => gatePairDisjBool p.1.1 p.1.2 p.2) := by
  let P := (ℕ × (ℕ × ℕ)) × (ℕ × ℕ)
  have hM : Primrec (fun p : P => p.1.2.2) := Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
  have hN : Primrec (fun p : P => p.2.2) := Primrec.snd.comp Primrec.snd
  have hE : Primrec (fun q : P × (ℕ × ℕ) =>
      decide ((q.1.1.2.1 + q.2.1) % q.1.1.1 ≠ (q.1.2.1 + q.2.2) % q.1.1.1)) := by
    have hP : Primrec (fun q : P × (ℕ × ℕ) => q.1.1.1) := Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
    have hs1 : Primrec (fun q : P × (ℕ × ℕ) => q.1.1.2.1) :=
      Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
    have hs2 : Primrec (fun q : P × (ℕ × ℕ) => q.1.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
    exact ((Primrec.eq.comp
      (Primrec.nat_mod.comp (Primrec.nat_add.comp hs1 (Primrec.fst.comp Primrec.snd)) hP)
      (Primrec.nat_mod.comp (Primrec.nat_add.comp hs2 (Primrec.snd.comp Primrec.snd)) hP)).not).decide
  exact primrec_boolListAll.comp (primrec_flatRect hM hN hE)

private theorem primrec_layerDisjEntry :
    Primrec (fun q : (ℕ × List (ℕ × ℕ)) × (ℕ × ℕ) => layerDisjEntry q.1.1 q.1.2 q.2.1 q.2.2) := by
  let Q := (ℕ × List (ℕ × ℕ)) × (ℕ × ℕ)
  have hP : Primrec (fun q : Q => q.1.1) := Primrec.fst.comp Primrec.fst
  have hL : Primrec (fun q : Q => q.1.2) := Primrec.snd.comp Primrec.fst
  have hi : Primrec (fun q : Q => q.2.1) := Primrec.fst.comp Primrec.snd
  have hj : Primrec (fun q : Q => q.2.2) := Primrec.snd.comp Primrec.snd
  have h1 : Primrec (fun q : Q => decide (q.2.2 ≤ q.2.1)) := (Primrec.nat_le.comp hj hi).decide
  have hg1 : Primrec (fun q : Q => q.1.2.getD q.2.1 (0, 0)) := (Primrec.list_getD (0, 0)).comp hL hi
  have hg2 : Primrec (fun q : Q => q.1.2.getD q.2.2 (0, 0)) := (Primrec.list_getD (0, 0)).comp hL hj
  have h2 : Primrec (fun q : Q => gatePairDisjBool q.1.1 (q.1.2.getD q.2.1 (0, 0)) (q.1.2.getD q.2.2 (0, 0))) :=
    (primrec_gatePairDisjBool.comp (Primrec.pair (Primrec.pair hP hg1) hg2)).of_eq (fun _ => rfl)
  exact (Primrec.or.comp h1 h2).of_eq (fun _ => rfl)

private theorem primrec_layerValidBool : Primrec₂ layerValidBool := by
  have h1 : Primrec₂ (fun (period : ℕ) (L : List (ℕ × ℕ)) =>
      boolListAll (L.map (fun g => decide (1 ≤ g.2) && decide (g.1 < period) && decide (g.2 ≤ period)))) :=
    primrec_boolListAll.comp (Primrec.list_map Primrec.snd
      (Primrec.and.comp
        (Primrec.and.comp
          (Primrec.nat_le.comp (Primrec.const 1) (Primrec.snd.comp Primrec.snd)).decide
          (Primrec.nat_lt.comp (Primrec.fst.comp Primrec.snd) (Primrec.fst.comp Primrec.fst)).decide)
        (Primrec.nat_le.comp (Primrec.snd.comp Primrec.snd) (Primrec.fst.comp Primrec.fst)).decide))
  have h2 : Primrec₂ (fun (period : ℕ) (L : List (ℕ × ℕ)) =>
      boolListAll (flatGrid L.length (layerDisjEntry period L))) :=
    primrec_boolListAll.comp (primrec_flatGrid (Primrec.list_length.comp Primrec.snd) primrec_layerDisjEntry)
  exact Primrec.and.comp h1 h2

private theorem primrec_lowerGuardBool : Primrec lowerGuardBool := by
  have hhN : Primrec (fun k => (Nat.unpair (lHCode k)).1 / 2) :=
    Primrec.nat_div.comp (Primrec.fst.comp (Primrec.unpair.comp primrec_lHCode)) (Primrec.const 2)
  have hhD : Primrec (fun k => (Nat.unpair (lHCode k)).2) :=
    Primrec.snd.comp (Primrec.unpair.comp primrec_lHCode)
  have hmN := primrec_posRatNum.comp primrec_lPM
  have hmD := primrec_posRatDen.comp primrec_lPM
  have heN := primrec_posRatNum.comp primrec_lPE
  have heD := primrec_posRatDen.comp primrec_lPE
  have hkN := primrec_posRatNum.comp primrec_lPK
  have hkD := primrec_posRatDen.comp primrec_lPK
  have hgN := primrec_posRatNum.comp primrec_lPG
  have hgD := primrec_posRatDen.comp primrec_lPG
  have h1 : Primrec (fun k => decide (2 ≤ lD k) && decide (1 ≤ lR k) && isPosRatCode (lHCode k)) :=
    Primrec.and.comp
      (Primrec.and.comp
        (Primrec.nat_le.comp (Primrec.const 2) primrec_lD).decide
        (Primrec.nat_le.comp (Primrec.const 1) primrec_lR).decide)
      (primrec_isPosRatCode.comp primrec_lHCode)
  have h2 : Primrec (fun k => decide (1 ≤ lPeriod k) && decide (1 ≤ lB k) && decide (lB k % lPeriod k = 0) && decide (2 ≤ lM k)) :=
    Primrec.and.comp
      (Primrec.and.comp
        (Primrec.and.comp
          (Primrec.nat_le.comp (Primrec.const 1) primrec_lPeriod).decide
          (Primrec.nat_le.comp (Primrec.const 1) primrec_lB).decide)
        (Primrec.eq.comp (Primrec.nat_mod.comp primrec_lB primrec_lPeriod) (Primrec.const 0)).decide)
      (Primrec.nat_le.comp (Primrec.const 2) primrec_lM).decide
  have h3 : Primrec (fun k => decide (lR k + 2 * layersMargin (lLayers k) < lB k) &&
      boolListAll ((lLayers k).map (layerValidBool (lPeriod k)))) :=
    Primrec.and.comp
      (Primrec.nat_lt.comp
        (Primrec.nat_add.comp primrec_lR
          (Primrec.nat_mul.comp (Primrec.const 2) (primrec_layersMargin.comp primrec_lLayers)))
        primrec_lB).decide
      (primrec_boolListAll.comp (Primrec.list_map primrec_lLayers
        (primrec_layerValidBool.comp (primrec_lPeriod.comp Primrec.fst) Primrec.snd)))
  have h4 : Primrec (fun k =>
      isCoprimeBool (posRatNum (lPM k)) (posRatDen (lPM k)) &&
      isCoprimeBool (posRatNum (lPE k)) (posRatDen (lPE k)) &&
      isCoprimeBool (posRatNum (lPK k)) (posRatDen (lPK k)) &&
      isCoprimeBool (posRatNum (lPG k)) (posRatDen (lPG k))) :=
    Primrec.and.comp
      (Primrec.and.comp
        (Primrec.and.comp
          (primrec_isCoprimeBool.comp hmN hmD)
          (primrec_isCoprimeBool.comp heN heD))
        (primrec_isCoprimeBool.comp hkN hkD))
      (primrec_isCoprimeBool.comp hgN hgD)
  have hlhs : Primrec (fun k =>
      posRatNum (lPE k) * (10 ^ 19) * ((Nat.unpair (lHCode k)).1 / 2 + 24 * (Nat.unpair (lHCode k)).2) *
        ((Nat.unpair (lHCode k)).1 / 2 * posRatDen (lPM k) +
          1152 * (posRatNum (lPM k) + posRatDen (lPM k)) * (Nat.unpair (lHCode k)).2) ^ 8) :=
    Primrec.nat_mul.comp
      (Primrec.nat_mul.comp
        (Primrec.nat_mul.comp heN (Primrec.const (10 ^ 19)))
        (Primrec.nat_add.comp hhN (Primrec.nat_mul.comp (Primrec.const 24) hhD)))
      (primrec_natPow.comp
        (Primrec.nat_add.comp
          (Primrec.nat_mul.comp hhN hmD)
          (Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.const 1152) (Primrec.nat_add.comp hmN hmD)) hhD))
        (Primrec.const 8))
  have hden : Primrec (fun k =>
      posRatDen (lPE k) * (((Nat.unpair (lHCode k)).1 / 2) ^ 9) * (posRatDen (lPM k) ^ 8)) :=
    Primrec.nat_mul.comp
      (Primrec.nat_mul.comp heD (primrec_natPow.comp hhN (Primrec.const 9)))
      (primrec_natPow.comp hmD (Primrec.const 8))
  have h5 : Primrec (fun k => stabCheckNat
      ((Nat.unpair (lHCode k)).1 / 2) (Nat.unpair (lHCode k)).2
      (posRatNum (lPM k)) (posRatDen (lPM k))
      (posRatNum (lPE k)) (posRatDen (lPE k))
      (posRatNum (lPK k)) (posRatDen (lPK k))
      (posRatNum (lPG k)) (posRatDen (lPG k))) :=
    Primrec.and.comp
      (Primrec.and.comp
        (Primrec.nat_lt.comp (Primrec.nat_mul.comp hhN hgD) (Primrec.nat_mul.comp hgN hhD)).decide
        (Primrec.nat_lt.comp hlhs hden).decide)
      (Primrec.nat_lt.comp
        (Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.nat_mul.comp hlhs hkD) hgN) hhD)
        (Primrec.nat_mul.comp
          (Primrec.nat_mul.comp hkN
            (Primrec.nat_sub.comp (Primrec.nat_mul.comp hgN hhD) (Primrec.nat_mul.comp hhN hgD)))
          hden)).decide
  exact (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp h1 h2) h3) h4) h5).of_eq
    (fun k => by simp [lowerGuardBool, Bool.and_assoc])

private theorem primrec_matGet :
    Primrec (fun p : (ℕ × MatCode) × (ℕ × ℕ) => matGet p.1.1 p.1.2 p.2.1 p.2.2) :=
  (Primrec.list_getD pkZero).comp
    (Primrec.snd.comp Primrec.fst)
    (Primrec.nat_add.comp
      (Primrec.nat_mul.comp (Primrec.fst.comp Primrec.snd) (Primrec.fst.comp Primrec.fst))
      (Primrec.snd.comp Primrec.snd))

private theorem primrec_matId : Primrec matId :=
  primrec_flatGrid Primrec.id
    (Primrec.ite (Primrec.eq.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))
      (Primrec.const pkOne) (Primrec.const pkZero))

private theorem primrec_matMulEntry :
    Primrec (fun q : ((ℕ × MatCode) × MatCode) × (ℕ × ℕ) =>
      matMulEntry q.1.1.1 q.1.1.2 q.1.2 q.2.1 q.2.2) := by
  let Q := ((ℕ × MatCode) × MatCode) × (ℕ × ℕ)
  have hN : Primrec (fun q : Q => q.1.1.1) := Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  have hA : Primrec (fun q : Q => q.1.1.2) := Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have hB : Primrec (fun q : Q => q.1.2) := Primrec.snd.comp Primrec.fst
  have ha : Primrec (fun q : Q => q.2.1) := Primrec.fst.comp Primrec.snd
  have hb : Primrec (fun q : Q => q.2.2) := Primrec.snd.comp Primrec.snd
  have h1 : Primrec₂ (fun (q : Q) (k : ℕ) => matGet q.1.1.1 q.1.1.2 q.2.1 k) :=
    (primrec_matGet.comp (Primrec.pair
      (Primrec.pair (hN.comp Primrec.fst) (hA.comp Primrec.fst))
      (Primrec.pair (ha.comp Primrec.fst) Primrec.snd))).of_eq (fun _ => rfl)
  have h2 : Primrec₂ (fun (q : Q) (k : ℕ) => matGet q.1.1.1 q.1.2 k q.2.2) :=
    (primrec_matGet.comp (Primrec.pair
      (Primrec.pair (hN.comp Primrec.fst) (hB.comp Primrec.fst))
      (Primrec.pair Primrec.snd (hb.comp Primrec.fst)))).of_eq (fun _ => rfl)
  have hprod : Primrec₂ (fun (q : Q) (k : ℕ) => pkMul (matGet q.1.1.1 q.1.1.2 q.2.1 k) (matGet q.1.1.1 q.1.2 k q.2.2)) :=
    (primrec_pkMul.comp h1 h2).of_eq (fun _ => rfl)
  exact (primrec_pkSumList.comp (Primrec.list_map (Primrec.list_range.comp hN) hprod)).of_eq (fun _ => rfl)

private theorem primrec_matMul :
    Primrec (fun p : (ℕ × MatCode) × MatCode => matMul p.1.1 p.1.2 p.2) :=
  primrec_flatGrid (Primrec.fst.comp Primrec.fst) primrec_matMulEntry

private theorem primrec_matConjTrans : Primrec₂ matConjTrans :=
  primrec_flatGrid Primrec.fst
    (primrec_pkConj.comp (primrec_matGet.comp
      (Primrec.pair Primrec.fst
        (Primrec.pair (Primrec.snd.comp Primrec.snd) (Primrec.fst.comp Primrec.snd)))))

private theorem primrec_matAdd :
    Primrec (fun p : (ℕ × MatCode) × MatCode => matAdd p.1.1 p.1.2 p.2) :=
  primrec_flatGrid (Primrec.fst.comp Primrec.fst)
    (primrec_pkAdd.comp
      (primrec_matGet.comp (Primrec.pair (Primrec.fst.comp Primrec.fst) Primrec.snd))
      (primrec_matGet.comp (Primrec.pair
        (Primrec.pair (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)) (Primrec.snd.comp Primrec.fst))
        Primrec.snd)))

private theorem primrec_matSub :
    Primrec (fun p : (ℕ × MatCode) × MatCode => matSub p.1.1 p.1.2 p.2) :=
  primrec_flatGrid (Primrec.fst.comp Primrec.fst)
    (primrec_pkSub.comp
      (primrec_matGet.comp (Primrec.pair (Primrec.fst.comp Primrec.fst) Primrec.snd))
      (primrec_matGet.comp (Primrec.pair
        (Primrec.pair (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)) (Primrec.snd.comp Primrec.fst))
        Primrec.snd)))

private theorem primrec_matVar :
    Primrec (fun p : (ℕ × ℕ) × ℕ => matVar p.1.1 p.1.2 p.2) :=
  primrec_flatGrid (Primrec.fst.comp Primrec.fst)
    (primrec_pkVarAt.comp (Primrec.pair
      (Primrec.pair (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)) (Primrec.snd.comp Primrec.fst))
      (Primrec.nat_add.comp
        (Primrec.nat_mul.comp (Primrec.fst.comp Primrec.snd) (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
        (Primrec.snd.comp Primrec.snd))))

private theorem primrec_ringSubIdx :
    Primrec (fun q : (ℕ × ℕ) × ℕ =>
      let u1 := Nat.unpair q.1.1; let u2 := Nat.unpair q.1.2
      ringSubIdx u1.1 u1.2 u2.1 u2.2 q.2) := by
  let Q := (ℕ × ℕ) × ℕ
  have hd : Primrec (fun q : Q => (Nat.unpair q.1.1).1) := Primrec.fst.comp (Primrec.unpair.comp (Primrec.fst.comp Primrec.fst))
  have hn : Primrec (fun q : Q => (Nat.unpair q.1.1).2) := Primrec.snd.comp (Primrec.unpair.comp (Primrec.fst.comp Primrec.fst))
  have hx : Primrec (fun q : Q => (Nat.unpair q.1.2).1) := Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.fst))
  have hlen : Primrec (fun q : Q => (Nat.unpair q.1.2).2) := Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.fst))
  exact primrec_natListSum.comp (Primrec.list_map (Primrec.list_range.comp hlen)
    (let hq := Primrec.fst
     let hj := Primrec.snd
     let hsite := Primrec.nat_mod.comp (Primrec.nat_add.comp (hx.comp hq) hj) (hn.comp hq)
     let hdig := Primrec.nat_mod.comp
       (Primrec.nat_div.comp (Primrec.snd.comp hq) (primrec_natPow.comp (hd.comp hq) hsite))
       (hd.comp hq)
     Primrec.nat_mul.comp hdig (primrec_natPow.comp (hd.comp hq) hj)))

private theorem primrec_ringSiteHit :
    Primrec (fun q : (ℕ × ℕ) × (ℕ × ℕ) => ringSiteHit q.1.1 q.1.2 q.2.1 q.2.2) := by
  let Q := (ℕ × ℕ) × (ℕ × ℕ)
  have hn : Primrec (fun q : Q => q.1.1) := pComp pFst pFst
  have hx : Primrec (fun q : Q => q.1.2) := pComp pSnd pFst
  have hlen : Primrec (fun q : Q => q.2.1) := pComp pFst pSnd
  have hk : Primrec (fun q : Q => q.2.2) := pComp pSnd pSnd
  have hitem : Primrec₂ (fun (q : Q) (j : ℕ) => decide ((q.1.2 + j) % q.1.1 = q.2.2)) :=
    (Primrec.eq.comp
      (Primrec.nat_mod.comp (Primrec.nat_add.comp (pComp hx pFst) pSnd) (pComp hn pFst))
      (pComp hk pFst)).decide
  exact pComp primrec_boolListAny (Primrec.list_map (pComp Primrec.list_range hlen) hitem)

private theorem primrec_ringDigitEq :
    Primrec (fun q : (ℕ × ℕ) × (ℕ × ℕ) => ringDigitEq q.1.1 q.1.2 q.2.1 q.2.2) := by
  let Q := (ℕ × ℕ) × (ℕ × ℕ)
  have hd : Primrec (fun q : Q => q.1.1) := pComp pFst pFst
  have ha : Primrec (fun q : Q => q.1.2) := pComp pSnd pFst
  have hb : Primrec (fun q : Q => q.2.1) := pComp pFst pSnd
  have hk : Primrec (fun q : Q => q.2.2) := pComp pSnd pSnd
  have hpow : Primrec (fun q : Q => q.1.1 ^ q.2.2) := primrec_natPow.comp hd hk
  exact (Primrec.eq.comp
    (Primrec.nat_mod.comp (Primrec.nat_div.comp ha hpow) hd)
    (Primrec.nat_mod.comp (Primrec.nat_div.comp hb hpow) hd)).decide

private theorem primrec_ringOutsideEq :
    Primrec (fun q : (ℕ × ℕ) × (ℕ × ℕ) =>
      ringOutsideEq (Nat.unpair q.1.1).1 (Nat.unpair q.1.1).2 (Nat.unpair q.1.2).1 (Nat.unpair q.1.2).2 q.2.1 q.2.2) := by
  let Q := (ℕ × ℕ) × (ℕ × ℕ)
  have hu1Q : Primrec (fun q : Q => Nat.unpair q.1.1) := pComp Primrec.unpair (pComp pFst pFst)
  have hn : Primrec (fun q : Q => (Nat.unpair q.1.1).2) := pComp pSnd hu1Q
  have hq1R : Primrec (fun r : Q × ℕ => r.1.1) := pComp pFst pFst
  have hu1R : Primrec (fun r : Q × ℕ => Nat.unpair r.1.1.1) := pComp Primrec.unpair (pComp pFst hq1R)
  have hu2R : Primrec (fun r : Q × ℕ => Nat.unpair r.1.1.2) := pComp Primrec.unpair (pComp pSnd hq1R)
  have hdR : Primrec (fun r : Q × ℕ => (Nat.unpair r.1.1.1).1) := pComp pFst hu1R
  have hnR : Primrec (fun r : Q × ℕ => (Nat.unpair r.1.1.1).2) := pComp pSnd hu1R
  have hxR : Primrec (fun r : Q × ℕ => (Nat.unpair r.1.1.2).1) := pComp pFst hu2R
  have hlenR : Primrec (fun r : Q × ℕ => (Nat.unpair r.1.1.2).2) := pComp pSnd hu2R
  have haR : Primrec (fun r : Q × ℕ => r.1.2.1) := pComp pFst (pComp pSnd pFst)
  have hbR : Primrec (fun r : Q × ℕ => r.1.2.2) := pComp pSnd (pComp pSnd pFst)
  have hhit : Primrec₂ (fun (q : Q) (k : ℕ) =>
      ringSiteHit (Nat.unpair q.1.1).2 (Nat.unpair q.1.2).1 (Nat.unpair q.1.2).2 k) :=
    pCompPair4 primrec_ringSiteHit hnR hxR hlenR pSnd
  have hdig : Primrec₂ (fun (q : Q) (k : ℕ) =>
      ringDigitEq (Nat.unpair q.1.1).1 q.2.1 q.2.2 k) :=
    pCompPair4 primrec_ringDigitEq hdR haR hbR pSnd
  have hbody : Primrec₂ (fun (q : Q) (k : ℕ) =>
      ringSiteHit (Nat.unpair q.1.1).2 (Nat.unpair q.1.2).1 (Nat.unpair q.1.2).2 k ||
      ringDigitEq (Nat.unpair q.1.1).1 q.2.1 q.2.2 k) :=
    Primrec.or.comp hhit hdig
  exact pComp primrec_boolListAll (Primrec.list_map (pComp Primrec.list_range hn) hbody)

private theorem primrec_matEmbedRingEntry :
    Primrec (fun q : ((ℕ × ℕ) × MatCode) × (ℕ × ℕ) =>
      let u1 := Nat.unpair q.1.1.1; let u2 := Nat.unpair q.1.1.2
      matEmbedRingEntry u1.1 u1.2 u2.1 u2.2 q.1.2 q.2.1 q.2.2) := by
  let Q := ((ℕ × ℕ) × MatCode) × (ℕ × ℕ)
  have h1 : Primrec (fun q : Q => q.1.1) := Primrec.fst.comp Primrec.fst
  have hG : Primrec (fun q : Q => q.1.2) := Primrec.snd.comp Primrec.fst
  have hd : Primrec (fun q : Q => (Nat.unpair q.1.1.1).1) := Primrec.fst.comp (Primrec.unpair.comp (Primrec.fst.comp h1))
  have hlen : Primrec (fun q : Q => (Nat.unpair q.1.1.2).2) := Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp h1))
  have hout : Primrec (fun q : Q =>
      let u1 := Nat.unpair q.1.1.1; let u2 := Nat.unpair q.1.1.2
      ringOutsideEq u1.1 u1.2 u2.1 u2.2 q.2.1 q.2.2) :=
    (primrec_ringOutsideEq.comp (Primrec.pair h1 Primrec.snd)).of_eq (fun _ => rfl)
  have hsA : Primrec (fun q : Q =>
      let u1 := Nat.unpair q.1.1.1; let u2 := Nat.unpair q.1.1.2
      ringSubIdx u1.1 u1.2 u2.1 u2.2 q.2.1) :=
    (primrec_ringSubIdx.comp (Primrec.pair h1 (Primrec.fst.comp Primrec.snd))).of_eq (fun _ => rfl)
  have hsB : Primrec (fun q : Q =>
      let u1 := Nat.unpair q.1.1.1; let u2 := Nat.unpair q.1.1.2
      ringSubIdx u1.1 u1.2 u2.1 u2.2 q.2.2) :=
    (primrec_ringSubIdx.comp (Primrec.pair h1 (Primrec.snd.comp Primrec.snd))).of_eq (fun _ => rfl)
  have hget : Primrec (fun q : Q =>
      let u1 := Nat.unpair q.1.1.1; let u2 := Nat.unpair q.1.1.2
      matGet (u1.1 ^ u2.2) q.1.2 (ringSubIdx u1.1 u1.2 u2.1 u2.2 q.2.1) (ringSubIdx u1.1 u1.2 u2.1 u2.2 q.2.2)) :=
    (primrec_matGet.comp (Primrec.pair (Primrec.pair (primrec_natPow.comp hd hlen) hG) (Primrec.pair hsA hsB))).of_eq (fun _ => rfl)
  exact (Primrec.ite (Primrec.eq.comp hout (Primrec.const true)) hget (Primrec.const pkZero)).of_eq (fun _ => rfl)

private theorem primrec_matEmbedRing :
    Primrec (fun p : (ℕ × ℕ) × MatCode =>
      let u1 := Nat.unpair p.1.1; let u2 := Nat.unpair p.1.2
      matEmbedRing u1.1 u1.2 u2.1 u2.2 p.2) :=
  primrec_flatGrid
    (primrec_natPow.comp
      (Primrec.fst.comp (Primrec.unpair.comp (Primrec.fst.comp Primrec.fst)))
      (Primrec.snd.comp (Primrec.unpair.comp (Primrec.fst.comp Primrec.fst))))
    primrec_matEmbedRingEntry

private theorem primrec_layerGateFold :
    Primrec₂ (fun (p : (ℕ × ℕ) × ℕ) (acc_gi : MatCode × ℕ) =>
      layerGateFold (lDDbl p.1.1) (lPeriod p.1.1) (3 * lB p.1.1) p.1.2 (lLayers p.1.1) p.2 acc_gi.1 acc_gi.2) := by
  let Q := ((ℕ × ℕ) × ℕ) × (MatCode × ℕ)
  have hk : Primrec (fun q : Q => q.1.1.1) := Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  have hdep : Primrec (fun q : Q => q.1.1.2) := Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have hli : Primrec (fun q : Q => q.1.2) := Primrec.snd.comp Primrec.fst
  have hacc : Primrec (fun q : Q => q.2.1) := Primrec.fst.comp Primrec.snd
  have hgi : Primrec (fun q : Q => q.2.2) := Primrec.snd.comp Primrec.snd
  have hL : Primrec (fun q : Q => (lLayers q.1.1.1).getD q.1.2 []) :=
    ((Primrec.list_getD ([] : List (ℕ × ℕ))).comp (primrec_lLayers.comp hk) hli).of_eq (fun _ => rfl)
  have hg : Primrec (fun q : Q => ((lLayers q.1.1.1).getD q.1.2 []).getD q.2.2 (0, 0)) :=
    ((Primrec.list_getD (0, 0)).comp hL hgi).of_eq (fun _ => rfl)
  have hoff : Primrec (fun q : Q => gateVarOffset (lDDbl q.1.1.1) (lLayers q.1.1.1) q.1.2 q.2.2) :=
    (primrec_gateVarOffset.comp (Primrec.pair
      (Primrec.pair (primrec_lDDbl.comp hk) (primrec_lLayers.comp hk))
      (Primrec.pair hli hgi))).of_eq (fun _ => rfl)
  have hG : Primrec (fun q : Q =>
      matVar (lDDbl q.1.1.1 ^ (((lLayers q.1.1.1).getD q.1.2 []).getD q.2.2 (0, 0)).2)
        q.1.1.2 (gateVarOffset (lDDbl q.1.1.1) (lLayers q.1.1.1) q.1.2 q.2.2)) :=
    (primrec_matVar.comp (Primrec.pair
      (Primrec.pair (primrec_natPow.comp (primrec_lDDbl.comp hk) (Primrec.snd.comp hg)) hdep)
      hoff)).of_eq (fun _ => rfl)
  have hcnt : Primrec (fun q : Q => (3 * lB q.1.1.1) / lPeriod q.1.1.1) :=
    (Primrec.nat_div.comp (Primrec.nat_mul.comp (Primrec.const 3) (primrec_lB.comp hk)) (primrec_lPeriod.comp hk)).of_eq (fun _ => rfl)
  have hN : Primrec (fun q : Q => lDDbl q.1.1.1 ^ (3 * lB q.1.1.1)) :=
    (primrec_natPow.comp (primrec_lDDbl.comp hk) (Primrec.nat_mul.comp (Primrec.const 3) (primrec_lB.comp hk))).of_eq (fun _ => rfl)
  have hstep : Primrec₂ (fun (q : Q) (acc_r : MatCode × ℕ) =>
      matMul (lDDbl q.1.1.1 ^ (3 * lB q.1.1.1)) acc_r.1
        (matEmbedRing (lDDbl q.1.1.1) (3 * lB q.1.1.1)
          ((acc_r.2 * lPeriod q.1.1.1 + (((lLayers q.1.1.1).getD q.1.2 []).getD q.2.2 (0, 0)).1) % (3 * lB q.1.1.1))
          (((lLayers q.1.1.1).getD q.1.2 []).getD q.2.2 (0, 0)).2
          (matVar (lDDbl q.1.1.1 ^ (((lLayers q.1.1.1).getD q.1.2 []).getD q.2.2 (0, 0)).2)
            q.1.1.2 (gateVarOffset (lDDbl q.1.1.1) (lLayers q.1.1.1) q.1.2 q.2.2)))) := by
    let R := Q × (MatCode × ℕ)
    have hq : Primrec (fun r : R => r.1) := Primrec.fst
    have hacc' : Primrec (fun r : R => r.2.1) := Primrec.fst.comp Primrec.snd
    have hr : Primrec (fun r : R => r.2.2) := Primrec.snd.comp Primrec.snd
    have hn3 : Primrec (fun r : R => 3 * lB r.1.1.1.1) :=
      (Primrec.nat_mul.comp (Primrec.const 3) (primrec_lB.comp (hk.comp hq))).of_eq (fun _ => rfl)
    have hxSite : Primrec (fun r : R =>
        (r.2.2 * lPeriod r.1.1.1.1 + (((lLayers r.1.1.1.1).getD r.1.1.2 []).getD r.1.2.2 (0, 0)).1) % (3 * lB r.1.1.1.1)) :=
      (Primrec.nat_mod.comp
        (Primrec.nat_add.comp (Primrec.nat_mul.comp hr (primrec_lPeriod.comp (hk.comp hq)))
          (Primrec.fst.comp (hg.comp hq)))
        hn3).of_eq (fun _ => rfl)
    have hemb : Primrec (fun r : R =>
        matEmbedRing (lDDbl r.1.1.1.1) (3 * lB r.1.1.1.1)
          ((r.2.2 * lPeriod r.1.1.1.1 + (((lLayers r.1.1.1.1).getD r.1.1.2 []).getD r.1.2.2 (0, 0)).1) % (3 * lB r.1.1.1.1))
          (((lLayers r.1.1.1.1).getD r.1.1.2 []).getD r.1.2.2 (0, 0)).2
          (matVar (lDDbl r.1.1.1.1 ^ (((lLayers r.1.1.1.1).getD r.1.1.2 []).getD r.1.2.2 (0, 0)).2)
            r.1.1.1.2 (gateVarOffset (lDDbl r.1.1.1.1) (lLayers r.1.1.1.1) r.1.1.2 r.1.2.2))) :=
      (primrec_matEmbedRing.comp (Primrec.pair
        (Primrec.pair
          (Primrec₂.natPair.comp (primrec_lDDbl.comp (hk.comp hq)) hn3)
          (Primrec₂.natPair.comp hxSite (Primrec.snd.comp (hg.comp hq))))
        (hG.comp hq))).of_eq (fun r => by dsimp only [Function.comp_def]; simp only [Nat.unpair_pair])
    exact (primrec_matMul.comp (Primrec.pair (Primrec.pair (hN.comp hq) hacc') hemb)).of_eq
      (fun _ => by dsimp only [Function.comp_def])
  exact (Primrec.list_foldl (Primrec.list_range.comp hcnt) hacc hstep).of_eq
    (fun _ => by dsimp only [Function.comp_def, layerGateFold])

private theorem primrec_layerMatCode :
    Primrec (fun p : (ℕ × ℕ) × ℕ =>
      layerMatCode (lDDbl p.1.1) (lPeriod p.1.1) (3 * lB p.1.1) p.1.2 (lLayers p.1.1) p.2) := by
  let P := (ℕ × ℕ) × ℕ
  have hk : Primrec (fun p : P => p.1.1) := Primrec.fst.comp Primrec.fst
  have hL : Primrec (fun p : P => (lLayers p.1.1).getD p.2 []) :=
    ((Primrec.list_getD ([] : List (ℕ × ℕ))).comp (primrec_lLayers.comp hk) Primrec.snd).of_eq (fun _ => rfl)
  have hN : Primrec (fun p : P => lDDbl p.1.1 ^ (3 * lB p.1.1)) :=
    (primrec_natPow.comp (primrec_lDDbl.comp hk) (Primrec.nat_mul.comp (Primrec.const 3) (primrec_lB.comp hk))).of_eq (fun _ => rfl)
  exact (Primrec.list_foldl (Primrec.list_range.comp (Primrec.list_length.comp hL))
    (primrec_matId.comp hN) primrec_layerGateFold).of_eq (fun _ => rfl)

private theorem primrec_circuitMatCode :
    Primrec (fun p : ℕ × ℕ => circuitMatCode (lDDbl p.1) (lPeriod p.1) (3 * lB p.1) p.2 (lLayers p.1)) := by
  have hN : Primrec (fun p : ℕ × ℕ => lDDbl p.1 ^ (3 * lB p.1)) :=
    (primrec_natPow.comp (primrec_lDDbl.comp Primrec.fst)
      (Primrec.nat_mul.comp (Primrec.const 3) (primrec_lB.comp Primrec.fst))).of_eq (fun _ => rfl)
  have hstep : Primrec₂ (fun (p : ℕ × ℕ) (acc_li : MatCode × ℕ) =>
      matMul (lDDbl p.1 ^ (3 * lB p.1))
        (layerMatCode (lDDbl p.1) (lPeriod p.1) (3 * lB p.1) p.2 (lLayers p.1) acc_li.2) acc_li.1) :=
    (primrec_matMul.comp (Primrec.pair
      (Primrec.pair (hN.comp Primrec.fst)
        (primrec_layerMatCode.comp (Primrec.pair Primrec.fst (Primrec.snd.comp Primrec.snd))))
      (Primrec.fst.comp Primrec.snd))).of_eq (fun _ => rfl)
  exact (Primrec.list_foldl (Primrec.list_range.comp (Primrec.list_length.comp (primrec_lLayers.comp Primrec.fst)))
    (primrec_matId.comp hN) hstep).of_eq (fun _ => rfl)

private theorem primrec_dblProj1 :
    Primrec (fun q : (ℕ × ℕ) × ℕ => dblProj1 q.1.1 q.1.2 q.2) := by
  let Q := (ℕ × ℕ) × ℕ
  have hd : Primrec (fun q : Q => q.1.1) := Primrec.fst.comp Primrec.fst
  have hr : Primrec (fun q : Q => q.1.2) := Primrec.snd.comp Primrec.fst
  have hdDbl : Primrec (fun q : Q => q.1.1 * q.1.1) := Primrec.nat_mul.comp hd hd
  exact primrec_natListSum.comp (Primrec.list_map (Primrec.list_range.comp hr)
    (Primrec.nat_mul.comp
      (Primrec.nat_div.comp
        (Primrec.nat_mod.comp
          (Primrec.nat_div.comp (Primrec.snd.comp Primrec.fst)
            (primrec_natPow.comp (hdDbl.comp Primrec.fst) Primrec.snd))
          (hdDbl.comp Primrec.fst))
        (hd.comp Primrec.fst))
      (primrec_natPow.comp (hd.comp Primrec.fst) Primrec.snd)))

private theorem primrec_dblProj2 :
    Primrec (fun q : (ℕ × ℕ) × ℕ => dblProj2 q.1.1 q.1.2 q.2) := by
  let Q := (ℕ × ℕ) × ℕ
  have hd : Primrec (fun q : Q => q.1.1) := Primrec.fst.comp Primrec.fst
  have hr : Primrec (fun q : Q => q.1.2) := Primrec.snd.comp Primrec.fst
  have hdDbl : Primrec (fun q : Q => q.1.1 * q.1.1) := Primrec.nat_mul.comp hd hd
  exact primrec_natListSum.comp (Primrec.list_map (Primrec.list_range.comp hr)
    (Primrec.nat_mul.comp
      (Primrec.nat_mod.comp
        (Primrec.nat_mod.comp
          (Primrec.nat_div.comp (Primrec.snd.comp Primrec.fst)
            (primrec_natPow.comp (hdDbl.comp Primrec.fst) Primrec.snd))
          (hdDbl.comp Primrec.fst))
        (hd.comp Primrec.fst))
      (primrec_natPow.comp (hd.comp Primrec.fst) Primrec.snd)))

private theorem primrec_doubledIntEntry :
    Primrec (fun q : ((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ) =>
      doubledIntEntry q.1.1.1 q.1.1.2 q.1.2.1 q.1.2.2 q.2.1 q.2.2) := by
  let Q := ((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ)
  have hdr : Primrec (fun q : Q => q.1.1) := Primrec.fst.comp Primrec.fst
  have hdo : Primrec (fun q : Q => q.1.2) := Primrec.snd.comp Primrec.fst
  have hNr : Primrec (fun q : Q => q.1.1.1 ^ q.1.1.2) :=
    (primrec_natPow.comp (Primrec.fst.comp hdr) (Primrec.snd.comp hdr)).of_eq (fun _ => rfl)
  have ha1 : Primrec (fun q : Q => dblProj1 q.1.1.1 q.1.1.2 q.2.1) :=
    (primrec_dblProj1.comp (Primrec.pair hdr (Primrec.fst.comp Primrec.snd))).of_eq (fun _ => rfl)
  have ha2 : Primrec (fun q : Q => dblProj2 q.1.1.1 q.1.1.2 q.2.1) :=
    (primrec_dblProj2.comp (Primrec.pair hdr (Primrec.fst.comp Primrec.snd))).of_eq (fun _ => rfl)
  have hb1 : Primrec (fun q : Q => dblProj1 q.1.1.1 q.1.1.2 q.2.2) :=
    (primrec_dblProj1.comp (Primrec.pair hdr (Primrec.snd.comp Primrec.snd))).of_eq (fun _ => rfl)
  have hb2 : Primrec (fun q : Q => dblProj2 q.1.1.1 q.1.1.2 q.2.2) :=
    (primrec_dblProj2.comp (Primrec.pair hdr (Primrec.snd.comp Primrec.snd))).of_eq (fun _ => rfl)
  have ht1 : Primrec (fun q : Q =>
      if dblProj2 q.1.1.1 q.1.1.2 q.2.1 = dblProj2 q.1.1.1 q.1.1.2 q.2.2
      then pkVarAt q.1.2.1 q.1.2.2 (dblProj1 q.1.1.1 q.1.1.2 q.2.1 * (q.1.1.1 ^ q.1.1.2) + dblProj1 q.1.1.1 q.1.1.2 q.2.2)
      else pkZero) :=
    (Primrec.ite (Primrec.eq.comp ha2 hb2)
      (primrec_pkVarAt.comp (Primrec.pair hdo (Primrec.nat_add.comp (Primrec.nat_mul.comp ha1 hNr) hb1)))
      (Primrec.const pkZero)).of_eq (fun _ => rfl)
  have ht2 : Primrec (fun q : Q =>
      if dblProj1 q.1.1.1 q.1.1.2 q.2.1 = dblProj1 q.1.1.1 q.1.1.2 q.2.2
      then pkConj (pkVarAt q.1.2.1 q.1.2.2 (dblProj2 q.1.1.1 q.1.1.2 q.2.1 * (q.1.1.1 ^ q.1.1.2) + dblProj2 q.1.1.1 q.1.1.2 q.2.2))
      else pkZero) :=
    (Primrec.ite (Primrec.eq.comp ha1 hb1)
      (primrec_pkConj.comp (primrec_pkVarAt.comp
        (Primrec.pair hdo (Primrec.nat_add.comp (Primrec.nat_mul.comp ha2 hNr) hb2))))
      (Primrec.const pkZero)).of_eq (fun _ => rfl)
  exact (primrec_pkAdd.comp ht1 ht2).of_eq (fun _ => rfl)

private theorem primrec_doubledIntMatCode :
    Primrec (fun p : (ℕ × ℕ) × (ℕ × ℕ) => doubledIntMatCode p.1.1 p.1.2 p.2.1 p.2.2) :=
  (primrec_flatGrid
    (primrec_natPow.comp (Primrec.nat_mul.comp (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.fst))
      (Primrec.snd.comp Primrec.fst))
    primrec_doubledIntEntry).of_eq (fun _ => rfl)

private theorem primrec_list_replicate_zero : Primrec (fun n : ℕ => List.replicate n pkZero) :=
  (Primrec.list_map (Primrec.list_range.comp Primrec.id)
    (show Primrec₂ (fun (_ : ℕ) (_ : ℕ) => pkZero) from Primrec.const pkZero)).of_eq (fun n => by
    induction n with
    | zero => rfl
    | succ k _ => simp [List.range_succ, List.replicate_succ'])

private theorem primrec_raw3bMatCode : Primrec₂ raw3bMatCode := by
  let P := ℕ × ℕ
  have hU : Primrec (fun p : P => circuitMatCode (lDDbl p.1) (lPeriod p.1) (3 * lB p.1) p.2 (lLayers p.1)) :=
    primrec_circuitMatCode
  have hN3 : Primrec (fun p : P => lN3 p.1) := (primrec_lN3.comp Primrec.fst).of_eq (fun _ => rfl)
  have hUH : Primrec (fun p : P => matConjTrans (lN3 p.1) (circuitMatCode (lDDbl p.1) (lPeriod p.1) (3 * lB p.1) p.2 (lLayers p.1))) :=
    (primrec_matConjTrans.comp hN3 hU).of_eq (fun _ => rfl)
  have hpDbl : Primrec (fun p : P => doubledIntMatCode (lD p.1) (lR p.1) p.2 (lTotalU p.1)) :=
    (primrec_doubledIntMatCode.comp (Primrec.pair
      (Primrec.pair (primrec_lD.comp Primrec.fst) (primrec_lR.comp Primrec.fst))
      (Primrec.pair Primrec.snd (primrec_lTotalU.comp Primrec.fst)))).of_eq (fun _ => rfl)
  have hinit : Primrec (fun p : P => List.replicate (lN3 p.1 * lN3 p.1) pkZero) :=
    (primrec_list_replicate_zero.comp (Primrec.nat_mul.comp hN3 hN3)).of_eq (fun _ => rfl)
  have hstep : Primrec₂ (fun (p : P) (acc_x : MatCode × ℕ) =>
      let term := matEmbedRing (lDDbl p.1) (3 * lB p.1) ((layersMargin (lLayers p.1) + acc_x.2) % (3 * lB p.1)) (lR p.1)
        (doubledIntMatCode (lD p.1) (lR p.1) p.2 (lTotalU p.1))
      matAdd (lN3 p.1) acc_x.1 (matMul (lN3 p.1) (matMul (lN3 p.1)
        (circuitMatCode (lDDbl p.1) (lPeriod p.1) (3 * lB p.1) p.2 (lLayers p.1)) term)
        (matConjTrans (lN3 p.1) (circuitMatCode (lDDbl p.1) (lPeriod p.1) (3 * lB p.1) p.2 (lLayers p.1))))) := by
    let R := P × (MatCode × ℕ)
    have hp : Primrec (fun r : R => r.1) := Primrec.fst
    have hacc : Primrec (fun r : R => r.2.1) := Primrec.fst.comp Primrec.snd
    have hx : Primrec (fun r : R => r.2.2) := Primrec.snd.comp Primrec.snd
    have hn3 : Primrec (fun r : R => 3 * lB r.1.1) :=
      (Primrec.nat_mul.comp (Primrec.const 3) (primrec_lB.comp (Primrec.fst.comp hp))).of_eq (fun _ => rfl)
    have hS : Primrec (fun r : R => layersMargin (lLayers r.1.1)) :=
      (primrec_layersMargin.comp (primrec_lLayers.comp (Primrec.fst.comp hp))).of_eq (fun _ => rfl)
    have hterm : Primrec (fun r : R =>
        matEmbedRing (lDDbl r.1.1) (3 * lB r.1.1) ((layersMargin (lLayers r.1.1) + r.2.2) % (3 * lB r.1.1)) (lR r.1.1)
          (doubledIntMatCode (lD r.1.1) (lR r.1.1) r.1.2 (lTotalU r.1.1))) :=
      (primrec_matEmbedRing.comp (Primrec.pair
        (Primrec.pair
          (Primrec₂.natPair.comp (primrec_lDDbl.comp (Primrec.fst.comp hp)) hn3)
          (Primrec₂.natPair.comp (Primrec.nat_mod.comp (Primrec.nat_add.comp hS hx) hn3) (primrec_lR.comp (Primrec.fst.comp hp))))
        (hpDbl.comp hp))).of_eq (fun r => by dsimp only [Function.comp_def]; simp only [Nat.unpair_pair])
    have hUt : Primrec (fun r : R =>
        matMul (lN3 r.1.1) (circuitMatCode (lDDbl r.1.1) (lPeriod r.1.1) (3 * lB r.1.1) r.1.2 (lLayers r.1.1))
          (matEmbedRing (lDDbl r.1.1) (3 * lB r.1.1) ((layersMargin (lLayers r.1.1) + r.2.2) % (3 * lB r.1.1)) (lR r.1.1)
            (doubledIntMatCode (lD r.1.1) (lR r.1.1) r.1.2 (lTotalU r.1.1)))) :=
      (primrec_matMul.comp (Primrec.pair (Primrec.pair (hN3.comp hp) (hU.comp hp)) hterm)).of_eq
        (fun _ => by dsimp only [Function.comp_def])
    have hUtU : Primrec (fun r : R =>
        matMul (lN3 r.1.1)
          (matMul (lN3 r.1.1) (circuitMatCode (lDDbl r.1.1) (lPeriod r.1.1) (3 * lB r.1.1) r.1.2 (lLayers r.1.1))
            (matEmbedRing (lDDbl r.1.1) (3 * lB r.1.1) ((layersMargin (lLayers r.1.1) + r.2.2) % (3 * lB r.1.1)) (lR r.1.1)
              (doubledIntMatCode (lD r.1.1) (lR r.1.1) r.1.2 (lTotalU r.1.1))))
          (matConjTrans (lN3 r.1.1) (circuitMatCode (lDDbl r.1.1) (lPeriod r.1.1) (3 * lB r.1.1) r.1.2 (lLayers r.1.1)))) :=
      (primrec_matMul.comp (Primrec.pair (Primrec.pair (hN3.comp hp) hUt) (hUH.comp hp))).of_eq
        (fun _ => by dsimp only [Function.comp_def])
    exact (primrec_matAdd.comp (Primrec.pair (Primrec.pair (hN3.comp hp) hacc) hUtU)).of_eq
      (fun _ => by dsimp only [Function.comp_def])
  exact (Primrec.list_foldl (Primrec.list_range.comp (primrec_lB.comp Primrec.fst)) hinit hstep).of_eq
    (fun _ => by dsimp only [Function.comp_def, raw3bMatCode])

private theorem primrec_edgeMatEntry :
    Primrec (fun q : (ℕ × MatCode) × (ℕ × ℕ) => edgeMatEntry q.1.1 q.1.2 q.2.1 q.2.2) :=
  let hraw := primrec_matGet
  let he00 := primrec_matGet.comp (Primrec.pair Primrec.fst (Primrec.const (0, 0)))
  (Primrec.ite (Primrec.eq.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))
    (primrec_pkSub.comp hraw he00) hraw).of_eq (fun _ => by dsimp only [Function.comp_def, edgeMatEntry])

private theorem primrec_edgeMatCode : Primrec₂ edgeMatCode := by
  have hN : Primrec (fun p : ℕ × ℕ => lD2 p.1) := pComp primrec_lD2 pFst
  have hN3 : Primrec (fun q : (ℕ × ℕ) × (ℕ × ℕ) => lN3 q.1.1) := pComp primrec_lN3 (pComp pFst pFst)
  have hraw : Primrec (fun q : (ℕ × ℕ) × (ℕ × ℕ) => raw3bMatCode q.1.1 q.1.2) :=
    primrec_raw3bMatCode.comp (pComp pFst pFst) (pComp pSnd pFst)
  have hE : Primrec (fun q : (ℕ × ℕ) × (ℕ × ℕ) => edgeMatEntry (lN3 q.1.1) (raw3bMatCode q.1.1 q.1.2) q.2.1 q.2.2) :=
    pCompPair4 primrec_edgeMatEntry hN3 hraw (pComp pFst pSnd) (pComp pSnd pSnd)
  exact primrec_flatGrid hN hE

private theorem primrec_shiftedEdgeUAt :
    Primrec (fun q : (ℕ × MatCode) × ℕ => shiftedEdgeUAt q.1.1 q.1.2 q.2) :=
  Primrec.ite (Primrec.eq.comp Primrec.snd (Primrec.const 0)) (Primrec.const pkZero)
    (primrec_matGet.comp (Primrec.pair
      (Primrec.pair (Primrec.nat_mul.comp (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.fst))
        (Primrec.snd.comp Primrec.fst))
      (Primrec.pair Primrec.snd (Primrec.const 0))))

private theorem primrec_shiftedEdgeDuAt :
    Primrec (fun q : (ℕ × MatCode) × (ℕ × ℕ) => shiftedEdgeDuAt q.1.1 q.1.2 q.2.1 q.2.2) :=
  primrec_pkAdd.comp
    (Primrec.ite (Primrec.eq.comp (Primrec.snd.comp Primrec.snd) (Primrec.const 0))
      (primrec_shiftedEdgeUAt.comp (Primrec.pair Primrec.fst (Primrec.fst.comp Primrec.snd)))
      (Primrec.const pkZero))
    (Primrec.ite (Primrec.eq.comp (Primrec.fst.comp Primrec.snd) (Primrec.const 0))
      (primrec_pkConj.comp (primrec_shiftedEdgeUAt.comp (Primrec.pair Primrec.fst (Primrec.snd.comp Primrec.snd))))
      (Primrec.const pkZero))

private theorem primrec_shiftedEdgeEntry :
    Primrec (fun q : (ℕ × MatCode) × (ℕ × ℕ) => shiftedEdgeEntry q.1.1 q.1.2 q.2.1 q.2.2) := by
  let Q := (ℕ × MatCode) × (ℕ × ℕ)
  have hD : Primrec (fun q : Q => q.1.1) := Primrec.fst.comp Primrec.fst
  have ha : Primrec (fun q : Q => q.2.1) := Primrec.fst.comp Primrec.snd
  have hb : Primrec (fun q : Q => q.2.2) := Primrec.snd.comp Primrec.snd
  have hBase := primrec_matGet.comp (Primrec.pair
    (Primrec.pair (Primrec.nat_mul.comp hD hD) (Primrec.snd.comp Primrec.fst)) Primrec.snd)
  have hL := Primrec.ite (Primrec.eq.comp (Primrec.nat_div.comp ha hD) (Primrec.nat_div.comp hb hD))
    (primrec_shiftedEdgeDuAt.comp (Primrec.pair Primrec.fst
      (Primrec.pair (Primrec.nat_mod.comp ha hD) (Primrec.nat_mod.comp hb hD))))
    (Primrec.const pkZero)
  have hR := Primrec.ite (Primrec.eq.comp (Primrec.nat_mod.comp ha hD) (Primrec.nat_mod.comp hb hD))
    (primrec_shiftedEdgeDuAt.comp (Primrec.pair Primrec.fst
      (Primrec.pair (Primrec.nat_div.comp ha hD) (Primrec.nat_div.comp hb hD))))
    (Primrec.const pkZero)
  exact primrec_pkAdd.comp (primrec_pkSub.comp hBase hL) hR

private theorem primrec_shiftedEdgeMatCode : Primrec₂ shiftedEdgeMatCode :=
  primrec_flatGrid (Primrec.nat_mul.comp Primrec.fst Primrec.fst) primrec_shiftedEdgeEntry

private theorem primrec_vacFreeEdgeEntry :
    Primrec (fun q : (ℕ × MatCode) × (ℕ × ℕ) => vacFreeEdgeEntry q.1.1 q.1.2 q.2.1 q.2.2) := by
  let Q := (ℕ × MatCode) × (ℕ × ℕ)
  have hD2 : Primrec (fun q : Q => q.1.1 * q.1.1) :=
    Primrec.nat_mul.comp (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.fst)
  have hS : Primrec (fun q : Q => q.1.2) := Primrec.snd.comp Primrec.fst
  have ha : Primrec (fun q : Q => q.2.1) := Primrec.fst.comp Primrec.snd
  have hb : Primrec (fun q : Q => q.2.2) := Primrec.snd.comp Primrec.snd
  have hBase := primrec_matGet.comp (Primrec.pair (Primrec.pair hD2 hS) Primrec.snd)
  have hza := primrec_matGet.comp (Primrec.pair (Primrec.pair hD2 hS) (Primrec.pair ha (Primrec.const 0)))
  have hzb := primrec_matGet.comp (Primrec.pair (Primrec.pair hD2 hS) (Primrec.pair hb (Primrec.const 0)))
  have hvp := primrec_pkAdd.comp
    (Primrec.ite (Primrec.eq.comp hb (Primrec.const 0)) hza (Primrec.const pkZero))
    (Primrec.ite (Primrec.eq.comp ha (Primrec.const 0)) (primrec_pkConj.comp hzb) (Primrec.const pkZero))
  exact primrec_pkSub.comp hBase hvp

private theorem primrec_vacFreeEdgeMatCode : Primrec₂ vacFreeEdgeMatCode :=
  primrec_flatGrid (Primrec.nat_mul.comp Primrec.fst Primrec.fst) primrec_vacFreeEdgeEntry

private theorem primrec_matEmbedSubEntry :
    Primrec (fun q : ((ℕ × (ℕ × ℕ)) × MatCode) × (ℕ × ℕ) =>
      matEmbedSubEntry q.1.1.1 q.1.1.2.1 q.1.1.2.2 q.1.2 q.2.1 q.2.2) := by
  let Q := ((ℕ × (ℕ × ℕ)) × MatCode) × (ℕ × ℕ)
  have hD : Primrec (fun q : Q => q.1.1.1) := Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  have hoff : Primrec (fun q : Q => q.1.1.2.1) := Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
  have hlen : Primrec (fun q : Q => q.1.1.2.2) := Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
  have hM : Primrec (fun q : Q => q.1.2) := Primrec.snd.comp Primrec.fst
  have ha : Primrec (fun q : Q => q.2.1) := Primrec.fst.comp Primrec.snd
  have hb : Primrec (fun q : Q => q.2.2) := Primrec.snd.comp Primrec.snd
  have hpowO := primrec_natPow.comp hD hoff
  have hpowOL := primrec_natPow.comp hD (Primrec.nat_add.comp hoff hlen)
  have hDl := primrec_natPow.comp hD hlen
  have hc1 := (Primrec.eq.comp (Primrec.nat_mod.comp ha hpowO) (Primrec.nat_mod.comp hb hpowO)).decide
  have hc2 := (Primrec.eq.comp (Primrec.nat_div.comp ha hpowOL) (Primrec.nat_div.comp hb hpowOL)).decide
  exact Primrec.ite (Primrec.eq.comp (Primrec.and.comp hc1 hc2) (Primrec.const true))
    (primrec_matGet.comp (Primrec.pair (Primrec.pair hDl hM)
      (Primrec.pair (Primrec.nat_mod.comp (Primrec.nat_div.comp ha hpowO) hDl)
        (Primrec.nat_mod.comp (Primrec.nat_div.comp hb hpowO) hDl))))
    (Primrec.const pkZero)

private theorem primrec_matEmbedSub :
    Primrec (fun p : (ℕ × ℕ) × MatCode =>
      let u1 := Nat.unpair p.1.1; let u2 := Nat.unpair p.1.2
      matEmbedSub u1.1 u1.2 u2.1 u2.2 p.2) := by
  let P := (ℕ × ℕ) × MatCode
  have hD : Primrec (fun p : P => (Nat.unpair p.1.1).1) := Primrec.fst.comp (Primrec.unpair.comp (Primrec.fst.comp Primrec.fst))
  have hm : Primrec (fun p : P => (Nat.unpair p.1.1).2) := Primrec.snd.comp (Primrec.unpair.comp (Primrec.fst.comp Primrec.fst))
  have hoff : Primrec (fun p : P => (Nat.unpair p.1.2).1) := Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.fst))
  have hlen : Primrec (fun p : P => (Nat.unpair p.1.2).2) := Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.fst))
  exact primrec_flatGrid (primrec_natPow.comp hD hm)
    (primrec_matEmbedSubEntry.comp (Primrec.pair
      (Primrec.pair (Primrec.pair (hD.comp Primrec.fst) (Primrec.pair (hoff.comp Primrec.fst) (hlen.comp Primrec.fst)))
        (Primrec.snd.comp Primrec.fst))
      Primrec.snd))

private theorem primrec_leftCompressMatCode : Primrec₂ leftCompressMatCode :=
  primrec_flatGrid Primrec.fst
    (primrec_matGet.comp (Primrec.pair
      (Primrec.pair (Primrec.nat_mul.comp (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.fst))
        (Primrec.snd.comp Primrec.fst))
      (Primrec.pair
        (Primrec.nat_mul.comp (Primrec.fst.comp Primrec.snd) (Primrec.fst.comp Primrec.fst))
        (Primrec.nat_mul.comp (Primrec.snd.comp Primrec.snd) (Primrec.fst.comp Primrec.fst)))))

private theorem primrec_rightCompressMatCode : Primrec₂ rightCompressMatCode :=
  primrec_flatGrid Primrec.fst
    (primrec_matGet.comp (Primrec.pair
      (Primrec.pair (Primrec.nat_mul.comp (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.fst))
        (Primrec.snd.comp Primrec.fst))
      Primrec.snd))

private theorem primrec_windowOpMatCode :
    Primrec (fun p : (ℕ × ℕ) × MatCode => windowOpMatCode p.1.1 p.1.2 p.2) := by
  let P := (ℕ × ℕ) × MatCode
  have hD : Primrec (fun p : P => p.1.1) := Primrec.fst.comp Primrec.fst
  have hm : Primrec (fun p : P => p.1.2) := Primrec.snd.comp Primrec.fst
  have hj : Primrec (fun p : P => p.2) := Primrec.snd
  have hDm : Primrec (fun p : P => p.1.1 ^ p.1.2) := (primrec_natPow.comp hD hm).of_eq (fun _ => rfl)
  have hstep : Primrec₂ (fun (p : P) (acc_i : MatCode × ℕ) =>
      matAdd (p.1.1 ^ p.1.2) acc_i.1 (matEmbedSub p.1.1 p.1.2 acc_i.2 2 p.2)) :=
    (primrec_matAdd.comp (Primrec.pair
      (Primrec.pair (hDm.comp Primrec.fst) (Primrec.fst.comp Primrec.snd))
      (primrec_matEmbedSub.comp (Primrec.pair
        (Primrec.pair (Primrec₂.natPair.comp (hD.comp Primrec.fst) (hm.comp Primrec.fst))
          (Primrec₂.natPair.comp (Primrec.snd.comp Primrec.snd) (Primrec.const 2)))
        (hj.comp Primrec.fst))))).of_eq (fun r => by simp only [Nat.unpair_pair])
  have hwMid : Primrec (fun p : P =>
      (List.range (p.1.2 - 1)).foldl (fun acc i => matAdd (p.1.1 ^ p.1.2) acc (matEmbedSub p.1.1 p.1.2 i 2 p.2))
        (List.replicate ((p.1.1 ^ p.1.2) * (p.1.1 ^ p.1.2)) pkZero)) :=
    (Primrec.list_foldl (Primrec.list_range.comp (Primrec.nat_sub.comp hm (Primrec.const 1)))
      (primrec_list_replicate_zero.comp (Primrec.nat_mul.comp hDm hDm)) hstep).of_eq (fun _ => by dsimp only [Function.comp_def])
  have hL : Primrec (fun p : P => matEmbedSub p.1.1 p.1.2 0 1 (leftCompressMatCode p.1.1 p.2)) :=
    (primrec_matEmbedSub.comp (Primrec.pair
      (Primrec.pair (Primrec₂.natPair.comp hD hm) (Primrec.const (Nat.pair 0 1)))
      (primrec_leftCompressMatCode.comp hD hj))).of_eq (fun p => by simp only [Nat.unpair_pair])
  have hR : Primrec (fun p : P => matEmbedSub p.1.1 p.1.2 (p.1.2 - 1) 1 (rightCompressMatCode p.1.1 p.2)) :=
    (primrec_matEmbedSub.comp (Primrec.pair
      (Primrec.pair (Primrec₂.natPair.comp hD hm)
        (Primrec₂.natPair.comp (Primrec.nat_sub.comp hm (Primrec.const 1)) (Primrec.const 1)))
      (primrec_rightCompressMatCode.comp hD hj))).of_eq (fun p => by simp only [Nat.unpair_pair])
  exact (primrec_matAdd.comp (Primrec.pair (Primrec.pair hDm (primrec_matAdd.comp (Primrec.pair (Primrec.pair hDm hL) hwMid))) hR)).of_eq
    (fun _ => by dsimp only [Function.comp_def, windowOpMatCode])

private theorem primrec_defectCountAt :
    Primrec (fun q : (ℕ × ℕ) × ℕ => defectCountAt q.1.1 q.1.2 q.2) := by
  let Q := (ℕ × ℕ) × ℕ
  have hD : Primrec (fun q : Q => q.1.1) := Primrec.fst.comp Primrec.fst
  have hm : Primrec (fun q : Q => q.1.2) := Primrec.snd.comp Primrec.fst
  have hitem : Primrec₂ (fun (q : Q) (i : ℕ) => if (q.2 / q.1.1 ^ i) % q.1.1 = 0 then 0 else 1) :=
    (Primrec.ite
      (Primrec.eq.comp
        (Primrec.nat_mod.comp
          (Primrec.nat_div.comp (Primrec.snd.comp Primrec.fst)
            (primrec_natPow.comp (hD.comp Primrec.fst) Primrec.snd))
          (hD.comp Primrec.fst))
        (Primrec.const 0))
      (Primrec.const 0) (Primrec.const 1)).of_eq (fun _ => rfl)
  exact (primrec_natListSum.comp (Primrec.list_map (Primrec.list_range.comp hm) hitem)).of_eq (fun _ => rfl)

private theorem primrec_scaledWindowDiffEntry :
    Primrec (fun q : (ℕ × MatCode) × (ℕ × ℕ) => scaledWindowDiffEntry q.1.1 q.1.2 q.2.1 q.2.2) := by
  let Q := (ℕ × MatCode) × (ℕ × ℕ)
  have hk : Primrec (fun q : Q => q.1.1) := pComp pFst pFst
  have hw : Primrec (fun q : Q => q.1.2) := pComp pSnd pFst
  have ha : Primrec (fun q : Q => q.2.1) := pComp pFst pSnd
  have hb : Primrec (fun q : Q => q.2.2) := pComp pSnd pSnd
  have hM : Primrec (fun q : Q => lM q.1.1) := pComp primrec_lM hk
  have hD : Primrec (fun q : Q => lBlockD q.1.1) := pComp primrec_lBlockD hk
  have hDm : Primrec (fun q : Q => lDm q.1.1) := pComp primrec_lDm hk
  have hcM : Primrec (fun q : Q => cConst (codeNatRat (lM q.1.1))) :=
    pComp primrec_cConst (pComp primrec_codeNatRat hM)
  have hcG : Primrec (fun q : Q => cConst (posRatCode (lPG q.1.1))) :=
    pComp primrec_cConst (pComp primrec_posRatCode (pComp primrec_lPG hk))
  have hcK : Primrec (fun q : Q => cConst (posRatCode (lPK q.1.1))) :=
    pComp primrec_cConst (pComp primrec_posRatCode (pComp primrec_lPK hk))
  have hcPM : Primrec (fun q : Q => cConst (posRatCode (lPM q.1.1))) :=
    pComp primrec_cConst (pComp primrec_posRatCode (pComp primrec_lPM hk))
  have hcMg := primrec_cMul.comp hcM hcG
  have hcMk2M := primrec_cAdd.comp (primrec_cMul.comp hcM hcK)
    (primrec_cMul.comp (Primrec.const (cConst (codeNatRat 2))) hcPM)
  have hget : Primrec (fun q : Q => matGet (lDm q.1.1) q.1.2 q.2.1 q.2.2) :=
    pCompPair4 primrec_matGet hDm hw ha hb
  have hbase := primrec_pkScale.comp hcM hget
  have hdef : Primrec (fun q : Q => defectCountAt (lBlockD q.1.1) (lM q.1.1) q.2.1) :=
    pCompPair3 primrec_defectCountAt hD hM ha
  have hcDef : Primrec (fun q : Q => cConst (codeNatRat (defectCountAt (lBlockD q.1.1) (lM q.1.1) q.2.1))) :=
    pComp primrec_cConst (pComp primrec_codeNatRat hdef)
  have hrT := Primrec.ite (Primrec.eq.comp ha (Primrec.const 0)) (Primrec.const cZero) hcMg
  have hnT := primrec_cMul.comp hcMk2M hcDef
  have hdiag := Primrec₂.natPair.comp (primrec_cAdd.comp hrT hnT) (Primrec.const cZero)
  have hsub := primrec_pkSub.comp hbase hdiag
  exact Primrec.ite (Primrec.eq.comp ha hb) hsub hbase

private theorem primrec_scaledWindowDiffMatCode : Primrec₂ scaledWindowDiffMatCode := by
  have hN : Primrec (fun p : ℕ × ℕ => lDm p.1) := pComp primrec_lDm pFst
  have hD : Primrec (fun p : ℕ × ℕ => lBlockD p.1) := pComp primrec_lBlockD pFst
  have hM : Primrec (fun p : ℕ × ℕ => lM p.1) := pComp primrec_lM pFst
  have hjMat : Primrec₂ (fun k dep =>
      vacFreeEdgeMatCode (lBlockD k) (shiftedEdgeMatCode (lBlockD k) (edgeMatCode k dep))) :=
    primrec_vacFreeEdgeMatCode.comp hD (primrec_shiftedEdgeMatCode.comp hD primrec_edgeMatCode)
  have hwMat : Primrec₂ (fun k dep =>
      windowOpMatCode (lBlockD k) (lM k)
        (vacFreeEdgeMatCode (lBlockD k) (shiftedEdgeMatCode (lBlockD k) (edgeMatCode k dep)))) :=
    pCompPair3 primrec_windowOpMatCode hD hM hjMat
  have hwQ : Primrec (fun q : (ℕ × ℕ) × (ℕ × ℕ) =>
      windowOpMatCode (lBlockD q.1.1) (lM q.1.1)
        (vacFreeEdgeMatCode (lBlockD q.1.1) (shiftedEdgeMatCode (lBlockD q.1.1) (edgeMatCode q.1.1 q.1.2)))) :=
    hwMat.comp (pComp pFst pFst) (pComp pSnd pFst)
  have hE : Primrec (fun q : (ℕ × ℕ) × (ℕ × ℕ) =>
      scaledWindowDiffEntry q.1.1
        (windowOpMatCode (lBlockD q.1.1) (lM q.1.1)
          (vacFreeEdgeMatCode (lBlockD q.1.1) (shiftedEdgeMatCode (lBlockD q.1.1) (edgeMatCode q.1.1 q.1.2))))
        q.2.1 q.2.2) :=
    pCompPair4 primrec_scaledWindowDiffEntry (pComp pFst pFst) hwQ (pComp pFst pSnd) (pComp pSnd pSnd)
  exact primrec_flatGrid hN hE

private theorem primrec_cMatEqIdEntry :
    Primrec (fun q : (ℕ × MatCode) × (ℕ × ℕ) => cMatEqIdEntry q.1.1 q.1.2 q.2.1 q.2.2) := by
  let Q := (ℕ × MatCode) × (ℕ × ℕ)
  have hz : Primrec (fun q : Q => upkCx (matGet q.1.1 q.1.2 q.2.1 q.2.2)) :=
    (primrec_upkCx.comp primrec_matGet).of_eq (fun _ => rfl)
  have htgt : Primrec (fun q : Q => if q.2.1 = q.2.2 then cOne else cZero) :=
    (Primrec.ite (Primrec.eq.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))
      (Primrec.const cOne) (Primrec.const cZero)).of_eq (fun _ => rfl)
  exact (primrec_cAnd.comp
    (primrec_cEq.comp (Primrec.fst.comp hz) htgt)
    (primrec_cEq.comp (Primrec.snd.comp hz) (Primrec.const cZero))).of_eq (fun _ => rfl)

private theorem primrec_cMatEqId : Primrec₂ cMatEqId :=
  (primrec_cAndList.comp (primrec_flatGrid Primrec.fst primrec_cMatEqIdEntry)).of_eq (fun _ => rfl)

private theorem primrec_cMatUnitary : Primrec₂ cMatUnitary := by
  have hAH : Primrec (fun p : ℕ × MatCode => matConjTrans p.1 p.2) := primrec_matConjTrans
  have hP1 : Primrec (fun p : ℕ × MatCode => matMul p.1 p.2 (matConjTrans p.1 p.2)) :=
    (primrec_matMul.comp (Primrec.pair Primrec.id hAH)).of_eq (fun _ => rfl)
  have hP2 : Primrec (fun p : ℕ × MatCode => matMul p.1 (matConjTrans p.1 p.2) p.2) :=
    (primrec_matMul.comp (Primrec.pair (Primrec.pair Primrec.fst hAH) Primrec.snd)).of_eq (fun _ => rfl)
  exact (primrec_cAnd.comp (primrec_cMatEqId.comp Primrec.fst hP1) (primrec_cMatEqId.comp Primrec.fst hP2)).of_eq (fun _ => rfl)

private theorem primrec_cGateUnitaryAt :
    Primrec₂ (fun (p : ℕ × ℕ) (gi : ℕ) => cGateUnitaryAt p.1 p.2 gi) := by
  let Q := (ℕ × ℕ) × ℕ
  have hk : Primrec (fun q : Q => q.1.1) := Primrec.fst.comp Primrec.fst
  have hli : Primrec (fun q : Q => q.1.2) := Primrec.snd.comp Primrec.fst
  have hgi : Primrec (fun q : Q => q.2) := Primrec.snd
  have hg : Primrec (fun q : Q => ((lLayers q.1.1).getD q.1.2 []).getD q.2 (0, 0)) :=
    ((Primrec.list_getD (0, 0)).comp
      ((Primrec.list_getD ([] : List (ℕ × ℕ))).comp (primrec_lLayers.comp hk) hli) hgi).of_eq
      (fun _ => by dsimp only [Function.comp_def])
  have hNg : Primrec (fun q : Q => lDDbl q.1.1 ^ (((lLayers q.1.1).getD q.1.2 []).getD q.2 (0, 0)).2) :=
    (primrec_natPow.comp (primrec_lDDbl.comp hk) (Primrec.snd.comp hg)).of_eq
      (fun _ => by dsimp only [Function.comp_def])
  have hoff : Primrec (fun q : Q => gateVarOffset (lDDbl q.1.1) (lLayers q.1.1) q.1.2 q.2) :=
    (primrec_gateVarOffset.comp (Primrec.pair
      (Primrec.pair (primrec_lDDbl.comp hk) (primrec_lLayers.comp hk)) (Primrec.pair hli hgi))).of_eq
      (fun _ => by dsimp only [Function.comp_def])
  have hmv : Primrec (fun q : Q =>
      matVar (lDDbl q.1.1 ^ (((lLayers q.1.1).getD q.1.2 []).getD q.2 (0, 0)).2)
        (lTotalU q.1.1) (gateVarOffset (lDDbl q.1.1) (lLayers q.1.1) q.1.2 q.2)) :=
    (primrec_matVar.comp (Primrec.pair (Primrec.pair hNg (primrec_lTotalU.comp hk)) hoff)).of_eq
      (fun _ => by dsimp only [Function.comp_def])
  exact (primrec_cMatUnitary.comp hNg hmv).of_eq (fun _ => by dsimp only [Function.comp_def, cGateUnitaryAt])

private theorem primrec_cAllGatesUnitary : Primrec cAllGatesUnitary := by
  have hrow : Primrec₂ (fun (k : ℕ) (li : ℕ) =>
      (List.range ((lLayers k).getD li []).length).map (fun gi => cGateUnitaryAt k li gi)) :=
    Primrec.list_map
      (Primrec.list_range.comp (Primrec.list_length.comp
        ((Primrec.list_getD ([] : List (ℕ × ℕ))).comp (primrec_lLayers.comp Primrec.fst) Primrec.snd)))
      primrec_cGateUnitaryAt
  exact primrec_cAndList.comp (Primrec.list_flatMap
    (Primrec.list_range.comp (Primrec.list_length.comp primrec_lLayers)) hrow)

private theorem primrec_cIsHermitianMat {fN : ℕ → ℕ} {fM : ℕ → MatCode}
    (hN : Primrec fN) (hM : Primrec fM) :
    Primrec (fun k : ℕ => cIsHermitian (fN k) (fun a b => upkCx (matGet (fN k) (fM k) a b))) := by
  let Q := ℕ × (ℕ × ℕ)
  have hMij : Primrec (fun q : Q => upkCx (matGet (fN q.1) (fM q.1) q.2.1 q.2.2)) :=
    (primrec_upkCx.comp (primrec_matGet.comp (Primrec.pair
      (Primrec.pair (hN.comp Primrec.fst) (hM.comp Primrec.fst)) Primrec.snd))).of_eq (fun _ => rfl)
  have hMji : Primrec (fun q : Q => upkCx (matGet (fN q.1) (fM q.1) q.2.2 q.2.1)) :=
    (primrec_upkCx.comp (primrec_matGet.comp (Primrec.pair
      (Primrec.pair (hN.comp Primrec.fst) (hM.comp Primrec.fst))
      (Primrec.pair (Primrec.snd.comp Primrec.snd) (Primrec.fst.comp Primrec.snd))))).of_eq (fun _ => rfl)
  have hE : Primrec (fun q : Q =>
      let Mij := upkCx (matGet (fN q.1) (fM q.1) q.2.1 q.2.2)
      let Mji := upkCx (matGet (fN q.1) (fM q.1) q.2.2 q.2.1)
      cAnd (cEq Mij.1 Mji.1) (cEq Mij.2 (cNeg Mji.2))) :=
    (primrec_cAnd.comp
      (primrec_cEq.comp (Primrec.fst.comp hMij) (Primrec.fst.comp hMji))
      (primrec_cEq.comp (Primrec.snd.comp hMij) (primrec_cNeg.comp (Primrec.snd.comp hMji)))).of_eq (fun _ => rfl)
  exact (primrec_cAndList.comp (primrec_flatGrid hN hE)).of_eq (fun _ => rfl)

private theorem primrec_cQuadReMat {fN fdep foff : ℕ → ℕ} {fM : ℕ → MatCode}
    (hN : Primrec fN) (hdep : Primrec fdep) (hoff : Primrec foff) (hM : Primrec fM) :
    Primrec (fun k : ℕ => cQuadRe (fN k) (fdep k) (foff k) (fun a b => upkCx (matGet (fN k) (fM k) a b))) := by
  let Q := ℕ × (ℕ × ℕ)
  have hvi : Primrec (fun q : Q => cxVarAt (fdep q.1) (foff q.1) q.2.1) :=
    (pComp primrec_upkCx (pCompPair3 primrec_pkVarAt (pComp hdep pFst) (pComp hoff pFst) (pComp pFst pSnd))).of_eq
      (fun q => by simp [pkVarAt])
  have hvj : Primrec (fun q : Q => cxVarAt (fdep q.1) (foff q.1) q.2.2) :=
    (pComp primrec_upkCx (pCompPair3 primrec_pkVarAt (pComp hdep pFst) (pComp hoff pFst) (pComp pSnd pSnd))).of_eq
      (fun q => by simp [pkVarAt])
  have hMij : Primrec (fun q : Q => upkCx (matGet (fN q.1) (fM q.1) q.2.1 q.2.2)) :=
    pComp primrec_upkCx (pCompPair4 primrec_matGet (pComp hN pFst) (pComp hM pFst) (pComp pFst pSnd) (pComp pSnd pSnd))
  have hE : Primrec (fun q : Q =>
      cxMul (cxConj (cxVarAt (fdep q.1) (foff q.1) q.2.1))
        (cxMul (upkCx (matGet (fN q.1) (fM q.1) q.2.1 q.2.2)) (cxVarAt (fdep q.1) (foff q.1) q.2.2))) :=
    primrec_cxMul.comp (pComp primrec_cxConj hvi) (primrec_cxMul.comp hMij hvj)
  have hfg : Primrec (fun k : ℕ => flatGrid (fN k) (fun a b =>
      cxMul (cxConj (cxVarAt (fdep k) (foff k) a))
        (cxMul (upkCx (matGet (fN k) (fM k) a b)) (cxVarAt (fdep k) (foff k) b)))) :=
    primrec_flatGrid hN hE
  exact (pComp pFst (pComp primrec_cxSumList hfg)).of_eq (fun k => by rw [cQuadRe, flatGrid, flatRect])

private theorem primrec_cPosDefMat {fN fdep : ℕ → ℕ} {fMat : ℕ → ℕ → MatCode}
    (hN : Primrec fN) (hdep : Primrec fdep) (hMat : Primrec₂ fMat) :
    Primrec (fun k : ℕ => cPosDef (fN k) (fdep k) (fun dep a b => upkCx (matGet (fN k) (fMat k dep) a b))) := by
  have hdep' : Primrec (fun k => fdep k + 2 * fN k) :=
    (Primrec.nat_add.comp hdep (Primrec.nat_mul.comp (Primrec.const 2) hN)).of_eq (fun _ => rfl)
  have hH : Primrec (fun k => cIsHermitian (fN k) (fun a b => upkCx (matGet (fN k) (fMat k (fdep k)) a b))) :=
    primrec_cIsHermitianMat hN ((hMat.comp Primrec.id hdep).of_eq (fun _ => rfl))
  have hNorm : Primrec (fun k => cSumList ((List.range (fN k)).map (fun i => cxNormSq (cxVarAt (fdep k + 2 * fN k) (fdep k) i)))) :=
    (primrec_cSumList.comp (Primrec.list_map (Primrec.list_range.comp hN)
      (show Primrec₂ (fun (k : ℕ) (i : ℕ) => cxNormSq (cxVarAt (fdep k + 2 * fN k) (fdep k) i)) from
        (primrec_pkNormSq.comp (primrec_pkVarAt.comp
          (Primrec.pair (Primrec.pair (hdep'.comp Primrec.fst) (hdep.comp Primrec.fst)) Primrec.snd))).of_eq
          (fun _ => by simp [pkNormSq, pkVarAt])))).of_eq (fun _ => rfl)
  have hQuad : Primrec (fun k => cQuadRe (fN k) (fdep k + 2 * fN k) (fdep k)
      (fun a b => upkCx (matGet (fN k) (fMat k (fdep k + 2 * fN k)) a b))) :=
    primrec_cQuadReMat hN hdep' hdep ((hMat.comp Primrec.id hdep').of_eq (fun _ => rfl))
  exact (primrec_cAnd.comp hH
    (primrec_cForallN.comp (Primrec.nat_mul.comp (Primrec.const 2) hN)
      (primrec_cImp.comp (primrec_cLt.comp (Primrec.const cZero) hNorm)
        (primrec_cLt.comp (Primrec.const cZero) hQuad)))).of_eq (fun _ => rfl)

private theorem primrec_mDiagSubEntry :
    Primrec (fun q : (ℕ × MatCode) × (ℕ × ℕ) => mDiagSubEntry q.1.1 q.1.2 q.2.1 q.2.2) := by
  let Q := (ℕ × MatCode) × (ℕ × ℕ)
  have hk : Primrec (fun q : Q => q.1.1) := Primrec.fst.comp Primrec.fst
  have hmDiag : Primrec (fun q : Q => if q.2.1 = q.2.2 then Nat.pair (cConst (posRatCode (lPM q.1.1))) cZero else pkZero) :=
    (Primrec.ite (Primrec.eq.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))
      (Primrec₂.natPair.comp (primrec_cConst.comp (primrec_posRatCode.comp (primrec_lPM.comp hk))) (Primrec.const cZero))
      (Primrec.const pkZero)).of_eq (fun _ => rfl)
  have hj : Primrec (fun q : Q => matGet (lD2 q.1.1) q.1.2 q.2.1 q.2.2) :=
    (primrec_matGet.comp (Primrec.pair (Primrec.pair (primrec_lD2.comp hk) (Primrec.snd.comp Primrec.fst)) Primrec.snd)).of_eq (fun _ => rfl)
  exact (primrec_pkSub.comp hmDiag hj).of_eq (fun _ => rfl)

private theorem primrec_mDiagAddEntry :
    Primrec (fun q : (ℕ × MatCode) × (ℕ × ℕ) => mDiagAddEntry q.1.1 q.1.2 q.2.1 q.2.2) := by
  let Q := (ℕ × MatCode) × (ℕ × ℕ)
  have hk : Primrec (fun q : Q => q.1.1) := Primrec.fst.comp Primrec.fst
  have hmDiag : Primrec (fun q : Q => if q.2.1 = q.2.2 then Nat.pair (cConst (posRatCode (lPM q.1.1))) cZero else pkZero) :=
    (Primrec.ite (Primrec.eq.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))
      (Primrec₂.natPair.comp (primrec_cConst.comp (primrec_posRatCode.comp (primrec_lPM.comp hk))) (Primrec.const cZero))
      (Primrec.const pkZero)).of_eq (fun _ => rfl)
  have hj : Primrec (fun q : Q => matGet (lD2 q.1.1) q.1.2 q.2.1 q.2.2) :=
    (primrec_matGet.comp (Primrec.pair (Primrec.pair (primrec_lD2.comp hk) (Primrec.snd.comp Primrec.fst)) Primrec.snd)).of_eq (fun _ => rfl)
  exact (primrec_pkAdd.comp hmDiag hj).of_eq (fun _ => rfl)

private theorem primrec_mSubJMatCode : Primrec₂ mSubJMatCode := by
  have hN : Primrec (fun p : ℕ × ℕ => lD2 p.1) := pComp primrec_lD2 pFst
  have hD : Primrec (fun p : ℕ × ℕ => lBlockD p.1) := pComp primrec_lBlockD pFst
  have hj : Primrec₂ (fun k dep =>
      vacFreeEdgeMatCode (lBlockD k) (shiftedEdgeMatCode (lBlockD k) (edgeMatCode k dep))) :=
    primrec_vacFreeEdgeMatCode.comp hD (primrec_shiftedEdgeMatCode.comp hD primrec_edgeMatCode)
  have hjQ : Primrec (fun q : (ℕ × ℕ) × (ℕ × ℕ) =>
      vacFreeEdgeMatCode (lBlockD q.1.1) (shiftedEdgeMatCode (lBlockD q.1.1) (edgeMatCode q.1.1 q.1.2))) :=
    hj.comp (pComp pFst pFst) (pComp pSnd pFst)
  have hE : Primrec (fun q : (ℕ × ℕ) × (ℕ × ℕ) =>
      mDiagSubEntry q.1.1 (vacFreeEdgeMatCode (lBlockD q.1.1) (shiftedEdgeMatCode (lBlockD q.1.1) (edgeMatCode q.1.1 q.1.2)))
        q.2.1 q.2.2) :=
    pCompPair4 primrec_mDiagSubEntry (pComp pFst pFst) hjQ (pComp pFst pSnd) (pComp pSnd pSnd)
  exact primrec_flatGrid hN hE

private theorem primrec_mAddJMatCode : Primrec₂ mAddJMatCode := by
  have hN : Primrec (fun p : ℕ × ℕ => lD2 p.1) := pComp primrec_lD2 pFst
  have hD : Primrec (fun p : ℕ × ℕ => lBlockD p.1) := pComp primrec_lBlockD pFst
  have hj : Primrec₂ (fun k dep =>
      vacFreeEdgeMatCode (lBlockD k) (shiftedEdgeMatCode (lBlockD k) (edgeMatCode k dep))) :=
    primrec_vacFreeEdgeMatCode.comp hD (primrec_shiftedEdgeMatCode.comp hD primrec_edgeMatCode)
  have hjQ : Primrec (fun q : (ℕ × ℕ) × (ℕ × ℕ) =>
      vacFreeEdgeMatCode (lBlockD q.1.1) (shiftedEdgeMatCode (lBlockD q.1.1) (edgeMatCode q.1.1 q.1.2))) :=
    hj.comp (pComp pFst pFst) (pComp pSnd pFst)
  have hE : Primrec (fun q : (ℕ × ℕ) × (ℕ × ℕ) =>
      mDiagAddEntry q.1.1 (vacFreeEdgeMatCode (lBlockD q.1.1) (shiftedEdgeMatCode (lBlockD q.1.1) (edgeMatCode q.1.1 q.1.2)))
        q.2.1 q.2.2) :=
    pCompPair4 primrec_mDiagAddEntry (pComp pFst pFst) hjQ (pComp pFst pSnd) (pComp pSnd pSnd)
  exact primrec_flatGrid hN hE

private theorem primrec_lowerInnerFormula : Primrec lowerInnerFormula := by
  have hfMinus := primrec_cPosDefMat primrec_lD2 primrec_lDepth2 primrec_mSubJMatCode
  have hfPlus := primrec_cPosDefMat primrec_lD2 primrec_lDepth2 primrec_mAddJMatCode
  have hsMat2 : Primrec (fun k => shiftedEdgeMatCode (lBlockD k) (edgeMatCode k (lDepth2 k))) :=
    primrec_shiftedEdgeMatCode.comp primrec_lBlockD (primrec_edgeMatCode.comp pId primrec_lDepth2)
  have hsMat2' : Primrec (fun p : ℕ × ℕ => shiftedEdgeMatCode (lBlockD p.1) (edgeMatCode p.1 (lDepth2 p.1))) :=
    pComp (f := fun k => shiftedEdgeMatCode (lBlockD k) (edgeMatCode k (lDepth2 k))) hsMat2 pFst
  have hD2' : Primrec (fun p : ℕ × ℕ => lD2 p.1) := pComp primrec_lD2 pFst
  have hfZ : Primrec (fun k =>
      cLt (cSumList ((List.range (lD2 k)).map (fun a => pkNormSq (matGet (lD2 k)
        (shiftedEdgeMatCode (lBlockD k) (edgeMatCode k (lDepth2 k))) a 0))))
        (cMul (cConst (posRatCode (lPE k))) (cConst (posRatCode (lPE k))))) :=
    primrec_cLt.comp
      (pComp primrec_cSumList (Primrec.list_map (pComp Primrec.list_range primrec_lD2)
        (show Primrec₂ (fun (k : ℕ) (a : ℕ) =>
            pkNormSq (matGet (lD2 k) (shiftedEdgeMatCode (lBlockD k) (edgeMatCode k (lDepth2 k))) a 0)) from
          pComp primrec_pkNormSq (pCompPair4 primrec_matGet hD2' hsMat2' pSnd (Primrec.const 0)))))
      (primrec_cMul.comp
        (pComp primrec_cConst (pComp primrec_posRatCode primrec_lPE))
        (pComp primrec_cConst (pComp primrec_posRatCode primrec_lPE)))
  have hdepW : Primrec (fun k => lDepth2 k + 2 * lDm k) :=
    Primrec.nat_add.comp primrec_lDepth2 (Primrec.nat_mul.comp (Primrec.const 2) primrec_lDm)
  have hdepW' : Primrec (fun p : ℕ × ℕ => lDepth2 p.1 + 2 * lDm p.1) :=
    Primrec.nat_add.comp (pComp primrec_lDepth2 pFst) (Primrec.nat_mul.comp (Primrec.const 2) (pComp primrec_lDm pFst))
  have hdiffW : Primrec (fun k => scaledWindowDiffMatCode k (lDepth2 k + 2 * lDm k)) :=
    primrec_scaledWindowDiffMatCode.comp pId hdepW
  have hpsi0 : Primrec (fun k => upkCx (pkVarAt (lDepth2 k + 2 * lDm k) (lDepth2 k) 0)) :=
    pComp primrec_upkCx (pCompPair3 primrec_pkVarAt hdepW primrec_lDepth2 (Primrec.const 0))
  have hfPsi0 : Primrec (fun k =>
      let psi0 := upkCx (pkVarAt (lDepth2 k + 2 * lDm k) (lDepth2 k) 0)
      cAnd (cEq psi0.1 cZero) (cEq psi0.2 cZero)) :=
    primrec_cAnd.comp
      (primrec_cEq.comp (pComp pFst hpsi0) (Primrec.const cZero))
      (primrec_cEq.comp (pComp pSnd hpsi0) (Primrec.const cZero))
  have hfPsiPos : Primrec (fun k =>
      cLt cZero (cSumList ((List.range (lDm k)).map (fun a => pkNormSq (pkVarAt (lDepth2 k + 2 * lDm k) (lDepth2 k) a))))) :=
    primrec_cLt.comp (Primrec.const cZero)
      (pComp primrec_cSumList (Primrec.list_map (pComp Primrec.list_range primrec_lDm)
        (show Primrec₂ (fun (k : ℕ) (a : ℕ) => pkNormSq (pkVarAt (lDepth2 k + 2 * lDm k) (lDepth2 k) a)) from
          pComp primrec_pkNormSq (pCompPair3 primrec_pkVarAt hdepW' (pComp primrec_lDepth2 pFst) pSnd))))
  have hfQuad := primrec_cQuadReMat primrec_lDm hdepW primrec_lDepth2 hdiffW
  have hfWin := primrec_cForallN.comp (Primrec.nat_mul.comp (Primrec.const 2) primrec_lDm)
    (primrec_cImp.comp (primrec_cAnd.comp hfPsi0 hfPsiPos) (primrec_cLt.comp (Primrec.const cZero) hfQuad))
  exact (primrec_cAnd.comp hfMinus (primrec_cAnd.comp hfPlus (primrec_cAnd.comp hfZ hfWin))).of_eq
    (fun k => by rw [lowerInnerFormula])

private theorem primrec_cInBoxTable' :
    Primrec (fun p : ℕ × List ℕ => cInBoxTable (lNr p.1) (lDepth2 p.1) (lTotalU p.1) p.2) := by
  let Q := (ℕ × List ℕ) × (ℕ × ℕ)
  have hN : Primrec (fun p : ℕ × List ℕ => lNr p.1) := pComp primrec_lNr pFst
  have hk : Primrec (fun q : Q => q.1.1) := pComp pFst pFst
  have hidx : Primrec (fun q : Q => q.2.1 * lNr q.1.1 + q.2.2) :=
    Primrec.nat_add.comp (Primrec.nat_mul.comp (pComp pFst pSnd) (pComp primrec_lNr hk)) (pComp pSnd pSnd)
  have hb : Primrec (fun q : Q => q.1.2.getD (q.2.1 * lNr q.1.1 + q.2.2) (codeBox (RatComplexBox.ofInt 0))) :=
    (Primrec.list_getD (codeBox (RatComplexBox.ofInt 0))).comp (pComp pSnd pFst) hidx
  have hre : Primrec (fun q : Q => (Nat.unpair (q.1.2.getD (q.2.1 * lNr q.1.1 + q.2.2) (codeBox (RatComplexBox.ofInt 0)))).1) :=
    pComp pFst (pComp Primrec.unpair hb)
  have him : Primrec (fun q : Q => (Nat.unpair (q.1.2.getD (q.2.1 * lNr q.1.1 + q.2.2) (codeBox (RatComplexBox.ofInt 0)))).2) :=
    pComp pSnd (pComp Primrec.unpair hb)
  have hre1 := pComp primrec_cConst (pComp pFst (pComp Primrec.unpair hre))
  have hre2 := pComp primrec_cConst (pComp pSnd (pComp Primrec.unpair hre))
  have him1 := pComp primrec_cConst (pComp pFst (pComp Primrec.unpair him))
  have him2 := pComp primrec_cConst (pComp pSnd (pComp Primrec.unpair him))
  have hz : Primrec (fun q : Q => cxVarAt (lDepth2 q.1.1) (lTotalU q.1.1) (q.2.1 * lNr q.1.1 + q.2.2)) :=
    (pComp primrec_upkCx (pComp primrec_pkVarAt
      (Primrec.pair (Primrec.pair (pComp primrec_lDepth2 hk) (pComp primrec_lTotalU hk)) hidx))).of_eq
      (fun q => by simp [pkVarAt])
  have hE : Primrec (fun q : Q =>
      let bCode := q.1.2.getD (q.2.1 * lNr q.1.1 + q.2.2) (codeBox (RatComplexBox.ofInt 0))
      let rePair := (Nat.unpair bCode).1
      let imPair := (Nat.unpair bCode).2
      let z := cxVarAt (lDepth2 q.1.1) (lTotalU q.1.1) (q.2.1 * lNr q.1.1 + q.2.2)
      cAnd (cAnd (cLe (cConst (Nat.unpair rePair).1) z.1) (cLe z.1 (cConst (Nat.unpair rePair).2)))
           (cAnd (cLe (cConst (Nat.unpair imPair).1) z.2) (cLe z.2 (cConst (Nat.unpair imPair).2)))) :=
    primrec_cAnd.comp
      (primrec_cAnd.comp (primrec_cLe.comp hre1 (pComp pFst hz)) (primrec_cLe.comp (pComp pFst hz) hre2))
      (primrec_cAnd.comp (primrec_cLe.comp him1 (pComp pSnd hz)) (primrec_cLe.comp (pComp pSnd hz) him2))
  exact pComp primrec_cAndList (primrec_flatGrid hN hE)

private theorem primrec_cIsHermitianP :
    Primrec (fun k : ℕ => cIsHermitian (lNr k) (fun a b => cxVarAt (lDepth2 k) (lTotalU k) (a * lNr k + b))) := by
  let Q := ℕ × (ℕ × ℕ)
  have hk : Primrec (fun q : Q => q.1) := pFst
  have hi : Primrec (fun q : Q => q.2.1) := pComp pFst pSnd
  have hj : Primrec (fun q : Q => q.2.2) := pComp pSnd pSnd
  have hMij : Primrec (fun q : Q => cxVarAt (lDepth2 q.1) (lTotalU q.1) (q.2.1 * lNr q.1 + q.2.2)) :=
    (pComp primrec_upkCx (pComp primrec_pkVarAt
      (Primrec.pair (Primrec.pair (pComp primrec_lDepth2 hk) (pComp primrec_lTotalU hk))
        (Primrec.nat_add.comp (Primrec.nat_mul.comp hi (pComp primrec_lNr hk)) hj)))).of_eq
      (fun q => by simp [pkVarAt])
  have hMji : Primrec (fun q : Q => cxVarAt (lDepth2 q.1) (lTotalU q.1) (q.2.2 * lNr q.1 + q.2.1)) :=
    (pComp primrec_upkCx (pComp primrec_pkVarAt
      (Primrec.pair (Primrec.pair (pComp primrec_lDepth2 hk) (pComp primrec_lTotalU hk))
        (Primrec.nat_add.comp (Primrec.nat_mul.comp hj (pComp primrec_lNr hk)) hi)))).of_eq
      (fun q => by simp [pkVarAt])
  have hE : Primrec (fun q : Q =>
      let Mij := cxVarAt (lDepth2 q.1) (lTotalU q.1) (q.2.1 * lNr q.1 + q.2.2)
      let Mji := cxVarAt (lDepth2 q.1) (lTotalU q.1) (q.2.2 * lNr q.1 + q.2.1)
      cAnd (cEq Mij.1 Mji.1) (cEq Mij.2 (cNeg Mji.2))) :=
    primrec_cAnd.comp
      (primrec_cEq.comp (pComp pFst hMij) (pComp pFst hMji))
      (primrec_cEq.comp (pComp pSnd hMij) (pComp primrec_cNeg (pComp pSnd hMji)))
  exact pComp primrec_cAndList (primrec_flatGrid primrec_lNr hE)

private theorem primrec_encodeLowerPacked : Primrec encodeLowerPacked := by
  have hk : Primrec (fun p : ℕ × List ℕ => p.1) := Primrec.fst
  have hguard : PrimrecPred (fun p : ℕ × List ℕ => lowerGuardBool p.1 = true) :=
    (Primrec.eq.comp (primrec_lowerGuardBool.comp hk) (Primrec.const true)).of_eq (fun _ => Iff.rfl)
  have hfPrem : Primrec (fun p : ℕ × List ℕ =>
      cAnd (cInBoxTable (lNr p.1) (lDepth2 p.1) (lTotalU p.1) p.2)
        (cIsHermitian (lNr p.1) (fun a b => cxVarAt (lDepth2 p.1) (lTotalU p.1) (a * lNr p.1 + b)))) :=
    (primrec_cAnd.comp primrec_cInBoxTable' (primrec_cIsHermitianP.comp hk)).of_eq
      (fun _ => by dsimp only [Function.comp_def])
  have h2Nr2 : Primrec (fun p : ℕ × List ℕ => 2 * (lNr p.1 * lNr p.1)) :=
    (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.nat_mul.comp (primrec_lNr.comp hk) (primrec_lNr.comp hk))).of_eq
      (fun _ => by dsimp only [Function.comp_def])
  have hfForallP : Primrec (fun p : ℕ × List ℕ =>
      cForallN (2 * (lNr p.1 * lNr p.1))
        (cImp (cAnd (cInBoxTable (lNr p.1) (lDepth2 p.1) (lTotalU p.1) p.2)
          (cIsHermitian (lNr p.1) (fun a b => cxVarAt (lDepth2 p.1) (lTotalU p.1) (a * lNr p.1 + b))))
          (lowerInnerFormula p.1))) :=
    (primrec_cForallN.comp h2Nr2 (primrec_cImp.comp hfPrem (primrec_lowerInnerFormula.comp hk))).of_eq
      (fun _ => by dsimp only [Function.comp_def])
  have hmain : Primrec (fun p : ℕ × List ℕ =>
      cExistsN (lTotalU p.1) (cAnd (cAllGatesUnitary p.1)
        (cForallN (2 * (lNr p.1 * lNr p.1))
          (cImp (cAnd (cInBoxTable (lNr p.1) (lDepth2 p.1) (lTotalU p.1) p.2)
            (cIsHermitian (lNr p.1) (fun a b => cxVarAt (lDepth2 p.1) (lTotalU p.1) (a * lNr p.1 + b))))
            (lowerInnerFormula p.1))))) :=
    (primrec_cExistsN.comp (primrec_lTotalU.comp hk)
      (primrec_cAnd.comp (primrec_cAllGatesUnitary.comp hk) hfForallP)).of_eq
      (fun _ => by dsimp only [Function.comp_def])
  exact (Primrec.ite hguard hmain (Primrec.const cFalse)).of_eq
    (fun _ => by dsimp only [Function.comp_def, encodeLowerPacked])

/-- **Genuine Turing computability (`Primrec`, hence `Computable`) of `encodeLowerCode`!** -/
theorem primrec_encodeLowerCode : Primrec encodeLowerCode := by
  let Inp := ((((ℕ × ℕ) × List ℕ) × ℕ) × ℕ)
  have hpack : Primrec (fun x : Inp =>
      (Nat.pair (Nat.pair x.1.1.1.1 x.1.1.1.2) (Nat.pair x.1.2 x.2), x.1.1.2)) :=
    Primrec.pair
      (Primrec₂.natPair.comp
        (Primrec₂.natPair.comp
          (Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
          (Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))))
        (Primrec₂.natPair.comp (Primrec.snd.comp Primrec.fst) Primrec.snd))
      (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
  exact primrec_encodeLowerPacked.comp hpack

/-! ### Part 5: Formula-code validity (`validFormula_encodeLowerCode`) -/

def ValidPkCx (c : PkCx) : Prop := ValidCxCode (upkCx c)
def ValidMatCode (M : MatCode) : Prop := ∀ c ∈ M, ValidPkCx c

private theorem validPkCx_pkCx {z : CxCode} (hz : ValidCxCode z) : ValidPkCx (pkCx z) := by
  unfold ValidPkCx; rwa [upkCx_pkCx]
private theorem validPkCx_pair {a b : ℕ} (ha : ValidTermCode a) (hb : ValidTermCode b) :
    ValidPkCx (Nat.pair a b) := validPkCx_pkCx (z := (a, b)) ⟨ha, hb⟩

private theorem validPkCx_pkZero : ValidPkCx pkZero := validPkCx_pkCx validCx_cxZero
private theorem validPkCx_pkOne : ValidPkCx pkOne := validPkCx_pkCx validCx_cxOne
private theorem validPkCx_pkAdd {a b : PkCx} (ha : ValidPkCx a) (hb : ValidPkCx b) :
    ValidPkCx (pkAdd a b) := validPkCx_pkCx (validCx_cxAdd ha hb)
private theorem validPkCx_pkSub {a b : PkCx} (ha : ValidPkCx a) (hb : ValidPkCx b) :
    ValidPkCx (pkSub a b) := validPkCx_pkCx (validCx_cxSub ha hb)
private theorem validPkCx_pkMul {a b : PkCx} (ha : ValidPkCx a) (hb : ValidPkCx b) :
    ValidPkCx (pkMul a b) := validPkCx_pkCx (validCx_cxMul ha hb)
private theorem validPkCx_pkConj {a : PkCx} (ha : ValidPkCx a) :
    ValidPkCx (pkConj a) := validPkCx_pkCx (validCx_cxConj ha)
private theorem validTerm_pkNormSq {a : PkCx} (ha : ValidPkCx a) :
    ValidTermCode (pkNormSq a) := validTerm_cxNormSq ha
private theorem validPkCx_pkScale {rTerm : ℕ} {a : PkCx} (hr : ValidTermCode rTerm) (ha : ValidPkCx a) :
    ValidPkCx (pkScale rTerm a) := by
  unfold ValidPkCx pkScale upkCx
  rw [Nat.unpair_pair]
  exact ⟨validTerm_cMul hr ha.1, validTerm_cMul hr ha.2⟩

private theorem validPkCx_pkSumList {zs : List PkCx} (hzs : ∀ z ∈ zs, ValidPkCx z) :
    ValidPkCx (pkSumList zs) := by
  unfold pkSumList
  suffices ∀ (xs : List PkCx) (acc : PkCx), ValidPkCx acc → (∀ z ∈ xs, ValidPkCx z) →
      ValidPkCx (xs.foldl pkAdd acc) from this zs pkZero validPkCx_pkZero hzs
  intro xs
  induction xs with
  | nil => intro acc hacc _; exact hacc
  | cons x xs ih =>
    intro acc hacc hmem
    exact ih (pkAdd acc x) (validPkCx_pkAdd hacc (hmem x (List.mem_cons_self ..)))
      (fun z hz => hmem z (List.mem_cons_of_mem _ hz))

private theorem validCx_cxVarAt (depth offset idx : ℕ) : ValidCxCode (cxVarAt depth offset idx) :=
  ⟨validTerm_cVar _, validTerm_cVar _⟩

private theorem validPkCx_pkVarAt (depth offset idx : ℕ) : ValidPkCx (pkVarAt depth offset idx) :=
  validPkCx_pkCx (validCx_cxVarAt depth offset idx)

private theorem validPkCx_matGet {N : ℕ} {M : MatCode} (hM : ValidMatCode M) (a b : ℕ) :
    ValidPkCx (matGet N M a b) := by
  unfold matGet
  rw [List.getD_eq_getElem?_getD]
  cases h : M[a * N + b]? with
  | none => exact validPkCx_pkZero
  | some c => exact hM c (List.mem_of_getElem? h)

private theorem validMat_flatGrid {N : ℕ} {f : ℕ → ℕ → PkCx}
    (hf : ∀ a < N, ∀ b < N, ValidPkCx (f a b)) : ValidMatCode (flatGrid N f) := by
  intro c hc
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_flatGrid.mp hc
  exact hf a ha b hb

private theorem validMat_replicate_zero (n : ℕ) : ValidMatCode (List.replicate n pkZero) := by
  intro c hc
  rw [List.mem_replicate] at hc
  rw [hc.2]
  exact validPkCx_pkZero

private theorem validMat_matId (N : ℕ) : ValidMatCode (matId N) :=
  validMat_flatGrid (fun a _ b _ => by
    unfold matIdEntry; split_ifs
    · exact validPkCx_pkOne
    · exact validPkCx_pkZero)

private theorem validMat_matMul {N : ℕ} {A B : MatCode} (hA : ValidMatCode A) (hB : ValidMatCode B) :
    ValidMatCode (matMul N A B) :=
  validMat_flatGrid (fun a _ b _ => validPkCx_pkSumList (fun z hz => by
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hz
    exact validPkCx_pkMul (validPkCx_matGet hA a k) (validPkCx_matGet hB k b)))

private theorem validMat_matConjTrans {N : ℕ} {A : MatCode} (hA : ValidMatCode A) :
    ValidMatCode (matConjTrans N A) :=
  validMat_flatGrid (fun a _ b _ => validPkCx_pkConj (validPkCx_matGet hA b a))

private theorem validMat_matAdd {N : ℕ} {A B : MatCode} (hA : ValidMatCode A) (hB : ValidMatCode B) :
    ValidMatCode (matAdd N A B) :=
  validMat_flatGrid (fun a _ b _ => validPkCx_pkAdd (validPkCx_matGet hA a b) (validPkCx_matGet hB a b))

private theorem validMat_matVar (N dep off : ℕ) : ValidMatCode (matVar N dep off) :=
  validMat_flatGrid (fun a _ b _ => validPkCx_pkVarAt dep off (a * N + b))

private theorem validMat_matEmbedRing {dDbl n x len : ℕ} {G : MatCode} (hG : ValidMatCode G) :
    ValidMatCode (matEmbedRing dDbl n x len G) :=
  validMat_flatGrid (fun a _ b _ => by
    unfold matEmbedRingEntry; split_ifs
    · exact validPkCx_matGet hG _ _
    · exact validPkCx_pkZero)

private theorem validMat_layerMatCode (dDbl period n dep : ℕ) (ls : List (List (ℕ × ℕ))) (li : ℕ) :
    ValidMatCode (layerMatCode dDbl period n dep ls li) := by
  unfold layerMatCode
  suffices ∀ (xs : List ℕ) (acc : MatCode), ValidMatCode acc →
      ValidMatCode (xs.foldl (layerGateFold dDbl period n dep ls li) acc) from
    this _ (matId (dDbl ^ n)) (validMat_matId _)
  intro xs
  induction xs with
  | nil => intro acc hacc; exact hacc
  | cons gi gis ih =>
    intro acc hacc
    refine ih _ ?_
    unfold layerGateFold
    suffices ∀ (qs : List ℕ) (acc' : MatCode), ValidMatCode acc' →
        ValidMatCode (qs.foldl (fun acc' q =>
          matMul (dDbl ^ n) acc'
            (matEmbedRing dDbl n ((q * period + ((ls.getD li []).getD gi (0, 0)).1) % n)
              ((ls.getD li []).getD gi (0, 0)).2
              (matVar (dDbl ^ ((ls.getD li []).getD gi (0, 0)).2) dep (gateVarOffset dDbl ls li gi)))) acc') from
      this _ acc hacc
    intro qs
    induction qs with
    | nil => intro acc' hacc'; exact hacc'
    | cons q qs' ihq =>
      intro acc' hacc'
      exact ihq _ (validMat_matMul hacc' (validMat_matEmbedRing (validMat_matVar _ _ _)))

private theorem validMat_circuitMatCode (dDbl period n dep : ℕ) (ls : List (List (ℕ × ℕ))) :
    ValidMatCode (circuitMatCode dDbl period n dep ls) := by
  unfold circuitMatCode
  suffices ∀ (xs : List ℕ) (acc : MatCode), ValidMatCode acc →
      ValidMatCode (xs.foldl (fun acc li => matMul (dDbl ^ n) (layerMatCode dDbl period n dep ls li) acc) acc) from
    this _ (matId (dDbl ^ n)) (validMat_matId _)
  intro xs
  induction xs with
  | nil => intro acc hacc; exact hacc
  | cons li lis ih =>
    intro acc hacc
    exact ih _ (validMat_matMul (validMat_layerMatCode dDbl period n dep ls li) hacc)

private theorem validMat_doubledIntMatCode (d r dep offP : ℕ) :
    ValidMatCode (doubledIntMatCode d r dep offP) :=
  validMat_flatGrid (fun a _ b _ => by
    unfold doubledIntEntry
    refine validPkCx_pkAdd ?_ ?_
    · split_ifs
      · exact validPkCx_pkVarAt _ _ _
      · exact validPkCx_pkZero
    · split_ifs
      · exact validPkCx_pkConj (validPkCx_pkVarAt _ _ _)
      · exact validPkCx_pkZero)

private theorem validMat_raw3bMatCode (k dep : ℕ) : ValidMatCode (raw3bMatCode k dep) := by
  have hfold : ∀ (dDbl n N3 S r : ℕ) (U UH pDbl : MatCode),
      ValidMatCode U → ValidMatCode UH → ValidMatCode pDbl →
      ∀ (xs : List ℕ) (acc : MatCode), ValidMatCode acc →
      ValidMatCode (xs.foldl (fun acc x =>
        matAdd N3 acc (matMul N3 (matMul N3 U (matEmbedRing dDbl n ((S + x) % n) r pDbl)) UH)) acc) := by
    intro dDbl n N3 S r U UH pDbl hU hUH hp xs
    induction xs with
    | nil => intro acc hacc; exact hacc
    | cons x xs ih =>
      intro acc hacc
      exact ih _ (validMat_matAdd hacc (validMat_matMul (validMat_matMul hU (validMat_matEmbedRing hp)) hUH))
  unfold raw3bMatCode
  have hU := validMat_circuitMatCode (lDDbl k) (lPeriod k) (3 * lB k) dep (lLayers k)
  exact hfold _ _ _ _ _ _ _ _ hU (validMat_matConjTrans hU)
    (validMat_doubledIntMatCode (lD k) (lR k) dep (lTotalU k)) _ _ (validMat_replicate_zero _)

private theorem validMat_edgeMatCode (k dep : ℕ) : ValidMatCode (edgeMatCode k dep) :=
  validMat_flatGrid (fun a _ b _ => by
    unfold edgeMatEntry
    have hraw := validMat_raw3bMatCode k dep
    split_ifs
    · exact validPkCx_pkSub (validPkCx_matGet hraw a b) (validPkCx_matGet hraw 0 0)
    · exact validPkCx_matGet hraw a b)

private theorem validMat_shiftedEdgeMatCode {D : ℕ} {aMat : MatCode} (ha : ValidMatCode aMat) :
    ValidMatCode (shiftedEdgeMatCode D aMat) := by
  have hu : ∀ α, ValidPkCx (shiftedEdgeUAt D aMat α) := fun α => by
    unfold shiftedEdgeUAt; split_ifs
    · exact validPkCx_pkZero
    · exact validPkCx_matGet ha α 0
  have hdu : ∀ α β, ValidPkCx (shiftedEdgeDuAt D aMat α β) := fun α β => by
    unfold shiftedEdgeDuAt
    refine validPkCx_pkAdd ?_ ?_
    · split_ifs; exact hu α; exact validPkCx_pkZero
    · split_ifs; exact validPkCx_pkConj (hu β); exact validPkCx_pkZero
  refine validMat_flatGrid (fun a _ b _ => ?_)
  unfold shiftedEdgeEntry
  refine validPkCx_pkAdd (validPkCx_pkSub (validPkCx_matGet ha a b) ?_) ?_
  · split_ifs; exact hdu (a % D) (b % D); exact validPkCx_pkZero
  · split_ifs; exact hdu (a / D) (b / D); exact validPkCx_pkZero

private theorem validMat_vacFreeEdgeMatCode {D : ℕ} {sMat : MatCode} (hs : ValidMatCode sMat) :
    ValidMatCode (vacFreeEdgeMatCode D sMat) :=
  validMat_flatGrid (fun a _ b _ => by
    unfold vacFreeEdgeEntry
    refine validPkCx_pkSub (validPkCx_matGet hs a b) (validPkCx_pkAdd ?_ ?_)
    · split_ifs; exact validPkCx_matGet hs a 0; exact validPkCx_pkZero
    · split_ifs; exact validPkCx_pkConj (validPkCx_matGet hs b 0); exact validPkCx_pkZero)

private theorem validMat_matEmbedSub {D m off len : ℕ} {M : MatCode} (hM : ValidMatCode M) :
    ValidMatCode (matEmbedSub D m off len M) :=
  validMat_flatGrid (fun a _ b _ => by
    unfold matEmbedSubEntry; split_ifs
    · exact validPkCx_matGet hM _ _
    · exact validPkCx_pkZero)

private theorem validMat_windowOpMatCode {D m : ℕ} {jMat : MatCode} (hj : ValidMatCode jMat) :
    ValidMatCode (windowOpMatCode D m jMat) := by
  unfold windowOpMatCode
  have hL : ValidMatCode (leftCompressMatCode D jMat) :=
    validMat_flatGrid (fun a _ b _ => validPkCx_matGet hj (a * D) (b * D))
  have hR : ValidMatCode (rightCompressMatCode D jMat) :=
    validMat_flatGrid (fun a _ b _ => validPkCx_matGet hj a b)
  have hMid : ValidMatCode ((List.range (m - 1)).foldl (fun acc i =>
      matAdd (D ^ m) acc (matEmbedSub D m i 2 jMat)) (List.replicate (D ^ m * D ^ m) pkZero)) := by
    suffices ∀ (xs : List ℕ) (acc : MatCode), ValidMatCode acc →
        ValidMatCode (xs.foldl (fun acc i => matAdd (D ^ m) acc (matEmbedSub D m i 2 jMat)) acc) from
      this _ _ (validMat_replicate_zero _)
    intro xs
    induction xs with
    | nil => intro acc hacc; exact hacc
    | cons i is ih => intro acc hacc; exact ih _ (validMat_matAdd hacc (validMat_matEmbedSub hj))
  exact validMat_matAdd (validMat_matAdd (validMat_matEmbedSub hL) hMid) (validMat_matEmbedSub hR)

private theorem validMat_scaledWindowDiffMatCode {k dep : ℕ}
    (hM : ValidRatCode (posRatCode (lPM k)))
    (hK : ValidRatCode (posRatCode (lPK k)))
    (hG : ValidRatCode (posRatCode (lPG k))) :
    ValidMatCode (scaledWindowDiffMatCode k dep) := by
  have hgen : ∀ (wMat : MatCode), ValidMatCode wMat →
      ValidMatCode (flatGrid (lDm k) (scaledWindowDiffEntry k wMat)) := by
    intro wMat hw
    refine validMat_flatGrid (fun a _ b _ => ?_)
    unfold scaledWindowDiffEntry
    have hcM : ValidTermCode (cConst (codeNatRat (lM k))) := validTerm_cConst (validRatCode_codeNatRat _)
    have hcMg : ValidTermCode (cMul (cConst (codeNatRat (lM k))) (cConst (posRatCode (lPG k)))) :=
      validTerm_cMul hcM (validTerm_cConst hG)
    have hcMk2M : ValidTermCode (cAdd (cMul (cConst (codeNatRat (lM k))) (cConst (posRatCode (lPK k))))
        (cMul (cConst (codeNatRat 2)) (cConst (posRatCode (lPM k))))) :=
      validTerm_cAdd (validTerm_cMul hcM (validTerm_cConst hK))
        (validTerm_cMul (validTerm_cConst (validRatCode_codeNatRat 2)) (validTerm_cConst hM))
    have hbase := validPkCx_pkScale hcM (validPkCx_matGet (N := lDm k) hw a b)
    by_cases hab : a = b
    · rw [if_pos hab]
      refine validPkCx_pkSub hbase (validPkCx_pair ?_ validTerm_cZero)
      refine validTerm_cAdd ?_ (validTerm_cMul hcMk2M (validTerm_cConst (validRatCode_codeNatRat _)))
      by_cases ha0 : a = 0
      · rw [if_pos ha0]; exact validTerm_cZero
      · rw [if_neg ha0]; exact hcMg
    · rw [if_neg hab]
      exact hbase
  unfold scaledWindowDiffMatCode
  exact hgen _ (validMat_windowOpMatCode (D := lBlockD k) (m := lM k)
    (validMat_vacFreeEdgeMatCode (D := lBlockD k)
      (validMat_shiftedEdgeMatCode (D := lBlockD k) (validMat_edgeMatCode k dep))))

private theorem validMat_mSubJMatCode {k dep : ℕ} (hM : ValidRatCode (posRatCode (lPM k))) :
    ValidMatCode (mSubJMatCode k dep) := by
  have hgen : ∀ (jMat : MatCode), ValidMatCode jMat →
      ValidMatCode (flatGrid (lD2 k) (mDiagSubEntry k jMat)) := by
    intro jMat hj
    refine validMat_flatGrid (fun a _ b _ => ?_)
    unfold mDiagSubEntry
    refine validPkCx_pkSub ?_ (validPkCx_matGet (N := lD2 k) hj a b)
    split_ifs
    · exact validPkCx_pair (validTerm_cConst hM) validTerm_cZero
    · exact validPkCx_pkZero
  unfold mSubJMatCode
  exact hgen _ (validMat_vacFreeEdgeMatCode (D := lBlockD k)
    (validMat_shiftedEdgeMatCode (D := lBlockD k) (validMat_edgeMatCode k dep)))

private theorem validMat_mAddJMatCode {k dep : ℕ} (hM : ValidRatCode (posRatCode (lPM k))) :
    ValidMatCode (mAddJMatCode k dep) := by
  have hgen : ∀ (jMat : MatCode), ValidMatCode jMat →
      ValidMatCode (flatGrid (lD2 k) (mDiagAddEntry k jMat)) := by
    intro jMat hj
    refine validMat_flatGrid (fun a _ b _ => ?_)
    unfold mDiagAddEntry
    refine validPkCx_pkAdd ?_ (validPkCx_matGet (N := lD2 k) hj a b)
    split_ifs
    · exact validPkCx_pair (validTerm_cConst hM) validTerm_cZero
    · exact validPkCx_pkZero
  unfold mAddJMatCode
  exact hgen _ (validMat_vacFreeEdgeMatCode (D := lBlockD k)
    (validMat_shiftedEdgeMatCode (D := lBlockD k) (validMat_edgeMatCode k dep)))

private theorem validFormula_cIsHermitian {N : ℕ} {M : ℕ → ℕ → CxCode}
    (hM : ∀ i < N, ∀ j < N, ValidCxCode (M i j)) : ValidFormulaCode (cIsHermitian N M) := by
  unfold cIsHermitian
  refine validFormula_cAndList (fun f hf => ?_)
  simp only [List.mem_flatMap, List.mem_map, List.mem_range] at hf
  obtain ⟨i, hi, j, hj, rfl⟩ := hf
  have h1 := hM i hi j hj
  have h2 := hM j hj i hi
  exact validFormula_cAnd (validFormula_cEq h1.1 h2.1) (validFormula_cEq h1.2 (validTerm_cNeg h2.2))

private theorem validTerm_cQuadRe {N dep off : ℕ} {M : ℕ → ℕ → CxCode}
    (hM : ∀ i < N, ∀ j < N, ValidCxCode (M i j)) : ValidTermCode (cQuadRe N dep off M) := by
  unfold cQuadRe
  refine (validCx_cxSumList (fun z hz => ?_)).1
  simp only [List.mem_flatMap, List.mem_map, List.mem_range] at hz
  obtain ⟨i, hi, j, hj, rfl⟩ := hz
  exact validCx_cxMul (validCx_cxConj (validCx_cxVarAt dep off i))
    (validCx_cxMul (hM i hi j hj) (validCx_cxVarAt dep off j))

private theorem validFormula_cPosDef {N dep : ℕ} {M : ℕ → ℕ → ℕ → CxCode}
    (hM : ∀ d i, i < N → ∀ j, j < N → ValidCxCode (M d i j)) :
    ValidFormulaCode (cPosDef N dep M) := by
  unfold cPosDef
  refine validFormula_cAnd (validFormula_cIsHermitian (fun i hi j hj => hM dep i hi j hj))
    (validFormula_cForallN (2 * N) (validFormula_cImp
      (validFormula_cLt validTerm_cZero (validTerm_cSumList (fun t ht => by
        obtain ⟨i, _, rfl⟩ := List.mem_map.mp ht
        exact validTerm_cxNormSq (validCx_cxVarAt _ _ i))))
      (validFormula_cLt validTerm_cZero (validTerm_cQuadRe (fun i hi j hj => hM (dep + 2 * N) i hi j hj)))))

private theorem validFormula_cMatUnitary {N : ℕ} {A : MatCode} (hA : ValidMatCode A) :
    ValidFormulaCode (cMatUnitary N A) := by
  have heqId : ∀ {P : MatCode}, ValidMatCode P → ValidFormulaCode (cMatEqId N P) := by
    intro P hP
    unfold cMatEqId
    refine validFormula_cAndList (fun f hf => ?_)
    obtain ⟨a, _, b, _, rfl⟩ := mem_flatGrid.mp hf
    unfold cMatEqIdEntry
    have hz : ValidCxCode (upkCx (matGet N P a b)) := validPkCx_matGet hP a b
    refine validFormula_cAnd (validFormula_cEq hz.1 ?_) (validFormula_cEq hz.2 validTerm_cZero)
    split_ifs
    · exact validTerm_cOne
    · exact validTerm_cZero
  unfold cMatUnitary
  exact validFormula_cAnd (heqId (validMat_matMul hA (validMat_matConjTrans hA)))
    (heqId (validMat_matMul (validMat_matConjTrans hA) hA))

private theorem validFormula_cAllGatesUnitary (k : ℕ) : ValidFormulaCode (cAllGatesUnitary k) := by
  unfold cAllGatesUnitary
  refine validFormula_cAndList (fun f hf => ?_)
  simp only [List.mem_flatMap, List.mem_map, List.mem_range] at hf
  obtain ⟨li, _, gi, _, rfl⟩ := hf
  exact validFormula_cMatUnitary (validMat_matVar _ _ _)

private theorem validFormula_cInBoxTable_codeBoxTable (d r dep off : ℕ) (boxes : FiniteBoxTable d r) :
    ValidFormulaCode (cInBoxTable (d ^ r) dep off (codeBoxTable d r boxes)) := by
  have hmem : ∀ c ∈ codeBoxTable d r boxes, ∃ B : RatComplexBox, c = codeBox B := by
    intro c hc
    unfold codeBoxTable at hc
    simp only [List.mem_flatMap, List.mem_map, List.mem_finRange, true_and] at hc
    obtain ⟨i, j, rfl⟩ := hc
    exact ⟨_, rfl⟩
  unfold cInBoxTable
  refine validFormula_cAndList (fun f hf => ?_)
  simp only [List.mem_flatMap, List.mem_map, List.mem_range] at hf
  obtain ⟨i, _, j, _, rfl⟩ := hf
  have hB : ∃ B : RatComplexBox,
      (codeBoxTable d r boxes).getD (i * d ^ r + j) (codeBox (RatComplexBox.ofInt 0)) = codeBox B := by
    rw [List.getD_eq_getElem?_getD]
    cases hget : (codeBoxTable d r boxes)[i * d ^ r + j]? with
    | none => exact ⟨RatComplexBox.ofInt 0, rfl⟩
    | some c => exact hmem c (List.mem_of_getElem? hget)
  obtain ⟨B, hBeq⟩ := hB
  rw [hBeq]
  simp only [codeBox, Nat.unpair_pair]
  have hz := validCx_cxVarAt dep off (i * d ^ r + j)
  exact validFormula_cAnd
    (validFormula_cAnd
      (validFormula_cLe (validTerm_cConst (validRatCode_codeRat B.loRe)) hz.1)
      (validFormula_cLe hz.1 (validTerm_cConst (validRatCode_codeRat B.hiRe))))
    (validFormula_cAnd
      (validFormula_cLe (validTerm_cConst (validRatCode_codeRat B.loIm)) hz.2)
      (validFormula_cLe hz.2 (validTerm_cConst (validRatCode_codeRat B.hiIm))))

/-- **Formula-code validity of `encodeLowerCode`** on all valid inputs. -/
theorem validFormula_encodeLowerCode (d r : ℕ) (boxes : FiniteBoxTable d r) (h : ℚ) (t : ℕ) :
    ValidFormulaCode (encodeLowerCode ((((d, r), codeBoxTable d r boxes), codeRat h), t)) := by
  unfold encodeLowerCode encodeLowerPacked
  set k := Nat.pair (Nat.pair d r) (Nat.pair (codeRat h) t)
  dsimp only
  split_ifs with hguard
  · have hD_eq : lD k = d := by simp [k, lD]
    have hR_eq : lR k = r := by simp [k, lR]
    have hNr_eq : lNr k = d ^ r := by simp [lNr, hD_eq, hR_eq]
    -- Extract the 4 coprimality checks from `lowerGuardBool k = true`!
    unfold lowerGuardBool at hguard
    simp only [Bool.and_eq_true] at hguard
    have hcopM : Nat.Coprime (posRatNum (lPM k)) (posRatDen (lPM k)) :=
      (isCoprimeBool_eq_true_iff (Nat.succ_pos _)).mp hguard.1.1.1.1.2
    have hcopE : Nat.Coprime (posRatNum (lPE k)) (posRatDen (lPE k)) :=
      (isCoprimeBool_eq_true_iff (Nat.succ_pos _)).mp hguard.1.1.1.2
    have hcopK : Nat.Coprime (posRatNum (lPK k)) (posRatDen (lPK k)) :=
      (isCoprimeBool_eq_true_iff (Nat.succ_pos _)).mp hguard.1.1.2
    have hcopG : Nat.Coprime (posRatNum (lPG k)) (posRatDen (lPG k)) :=
      (isCoprimeBool_eq_true_iff (Nat.succ_pos _)).mp hguard.1.2
    have hvrM := validRatCode_posRatCode_of_coprime hcopM
    have hvrE := validRatCode_posRatCode_of_coprime hcopE
    have hvrK := validRatCode_posRatCode_of_coprime hcopK
    have hvrG := validRatCode_posRatCode_of_coprime hcopG
    refine validFormula_cExistsN _ (validFormula_cAnd (validFormula_cAllGatesUnitary k)
      (validFormula_cForallN _ (validFormula_cImp ?_ ?_)))
    · refine validFormula_cAnd ?_ (validFormula_cIsHermitian (fun _ _ _ _ => validCx_cxVarAt _ _ _))
      rw [hNr_eq]
      exact validFormula_cInBoxTable_codeBoxTable d r (lDepth2 k) (lTotalU k) boxes
    · unfold lowerInnerFormula
      refine validFormula_cAnd
        (validFormula_cPosDef (fun dep i _ j _ => validPkCx_matGet (validMat_mSubJMatCode hvrM) i j))
        (validFormula_cAnd
          (validFormula_cPosDef (fun dep i _ j _ => validPkCx_matGet (validMat_mAddJMatCode hvrM) i j))
          (validFormula_cAnd ?_ ?_))
      · refine validFormula_cLt (validTerm_cSumList (fun t ht => ?_))
          (validTerm_cMul (validTerm_cConst hvrE) (validTerm_cConst hvrE))
        obtain ⟨a, _, rfl⟩ := List.mem_map.mp ht
        exact validTerm_pkNormSq (validPkCx_matGet
          (validMat_shiftedEdgeMatCode (validMat_edgeMatCode k (lDepth2 k))) a 0)
      · refine validFormula_cForallN _ (validFormula_cImp (validFormula_cAnd ?_ ?_) ?_)
        · have h0 := validPkCx_pkVarAt (lDepth2 k + 2 * lDm k) (lDepth2 k) 0
          exact validFormula_cAnd (validFormula_cEq h0.1 validTerm_cZero) (validFormula_cEq h0.2 validTerm_cZero)
        · refine validFormula_cLt validTerm_cZero (validTerm_cSumList (fun t ht => ?_))
          obtain ⟨a, _, rfl⟩ := List.mem_map.mp ht
          exact validTerm_pkNormSq (validPkCx_pkVarAt _ _ a)
        · exact validFormula_cLt validTerm_cZero (validTerm_cQuadRe (fun i _ j _ =>
            validPkCx_matGet (validMat_scaledWindowDiffMatCode hvrM hvrK hvrG) i j))
  · exact validFormula_cFalse

/-- Exact round-trip code equality for `canonicalEncodeLower`. -/
theorem codeRCFFormula_canonicalEncodeLower (d r : ℕ) (boxes : FiniteBoxTable d r) (h : ℚ) (t : ℕ) :
    codeRCFFormula (canonicalEncodeLower d r boxes h t) =
      encodeLowerCode ((((d, r), codeBoxTable d r boxes), codeRat h), t) :=
  validFormula_encodeLowerCode d r boxes h t

/-! ### Part 6: Exact Matrix Evaluation, `finFunctionFinEquiv` Bridge & Tarski Semantics -/

noncomputable def evalPkCx (env : ℕ → ℝ) (c : PkCx) : ℂ := evalCx env (upkCx c)

@[simp] theorem evalPkCx_pkCx (env : ℕ → ℝ) (z : CxCode) : evalPkCx env (pkCx z) = evalCx env z := by
  simp [evalPkCx]
@[simp] theorem evalPkCx_pkZero (env : ℕ → ℝ) : evalPkCx env pkZero = 0 := by simp [pkZero]
@[simp] theorem evalPkCx_pkOne (env : ℕ → ℝ) : evalPkCx env pkOne = 1 := by simp [pkOne]
@[simp] theorem evalPkCx_pkAdd (env : ℕ → ℝ) (a b : PkCx) :
    evalPkCx env (pkAdd a b) = evalPkCx env a + evalPkCx env b := by simp [pkAdd, evalPkCx]
@[simp] theorem evalPkCx_pkSub (env : ℕ → ℝ) (a b : PkCx) :
    evalPkCx env (pkSub a b) = evalPkCx env a - evalPkCx env b := by simp [pkSub, evalPkCx]
@[simp] theorem evalPkCx_pkMul (env : ℕ → ℝ) (a b : PkCx) :
    evalPkCx env (pkMul a b) = evalPkCx env a * evalPkCx env b := by simp [pkMul, evalPkCx]
@[simp] theorem evalPkCx_pkConj (env : ℕ → ℝ) (a : PkCx) :
    evalPkCx env (pkConj a) = star (evalPkCx env a) := by simp [pkConj, evalPkCx]
@[simp] theorem evalTerm_pkNormSq (env : ℕ → ℝ) (a : PkCx) :
    evalTerm env (pkNormSq a) = ‖evalPkCx env a‖ ^ 2 := by simp [pkNormSq, evalPkCx]
@[simp] theorem evalPkCx_pkScale (env : ℕ → ℝ) (rTerm : ℕ) (a : PkCx) :
    evalPkCx env (pkScale rTerm a) = ((evalTerm env rTerm : ℝ) : ℂ) * evalPkCx env a := by
  apply Complex.ext <;> simp [evalPkCx, pkScale, evalCx, upkCx]
@[simp] theorem evalPkCx_pkVarAt (env : ℕ → ℝ) (dep off idx : ℕ) :
    evalPkCx env (pkVarAt dep off idx) = evalCx env (cxVarAt dep off idx) := by simp [pkVarAt]

theorem evalPkCx_pkSumList (env : ℕ → ℝ) (zs : List PkCx) :
    evalPkCx env (pkSumList zs) = (zs.map (evalPkCx env)).sum := by
  unfold pkSumList
  suffices ∀ acc, evalPkCx env (zs.foldl pkAdd acc) = evalPkCx env acc + (zs.map (evalPkCx env)).sum by
    simpa using this pkZero
  induction zs with
  | nil => intro acc; simp
  | cons x xs ih =>
    intro acc
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih, evalPkCx_pkAdd]
    ring

/-- Evaluate a flat `N × N` `MatCode` to a concrete `Matrix (Fin N) (Fin N) ℂ`. -/
noncomputable def evalMat (env : ℕ → ℝ) (N : ℕ) (M : MatCode) : Matrix (Fin N) (Fin N) ℂ :=
  fun a b => evalPkCx env (matGet N M a.val b.val)

theorem evalMat_flatGrid (env : ℕ → ℝ) (N : ℕ) (f : ℕ → ℕ → PkCx) (a b : Fin N) :
    evalMat env N (flatGrid N f) a b = evalPkCx env (f a.val b.val) := by
  simp only [evalMat, matGet, flatGrid_getD N f pkZero a.isLt b.isLt]

theorem evalMat_replicate_zero (env : ℕ → ℝ) (N : ℕ) :
    evalMat env N (List.replicate (N * N) pkZero) = 0 := by
  ext a b
  unfold evalMat matGet
  rw [List.getD_eq_getElem?_getD]
  have hlt : a.val * N + b.val < N * N := by
    have ha := a.isLt; have hb := b.isLt; nlinarith
  rw [List.getElem?_replicate, if_pos hlt]
  simp

theorem evalMat_matId (env : ℕ → ℝ) (N : ℕ) : evalMat env N (matId N) = 1 := by
  ext a b
  rw [matId, evalMat_flatGrid]
  unfold matIdEntry
  by_cases h : a = b
  · subst h; simp
  · have hne : a.val ≠ b.val := fun hv => h (Fin.ext hv)
    simp [h, hne]

theorem evalMat_matMul (env : ℕ → ℝ) (N : ℕ) (A B : MatCode) :
    evalMat env N (matMul N A B) = evalMat env N A * evalMat env N B := by
  ext a b
  rw [matMul, evalMat_flatGrid, matMulEntry, evalPkCx_pkSumList, List.map_map, list_map_range_sum]
  simp [Matrix.mul_apply, evalMat, Function.comp_def]

theorem evalMat_matConjTrans (env : ℕ → ℝ) (N : ℕ) (A : MatCode) :
    evalMat env N (matConjTrans N A) = (evalMat env N A)ᴴ := by
  ext a b
  rw [matConjTrans, evalMat_flatGrid, matConjTransEntry, evalPkCx_pkConj]
  rfl

theorem evalMat_matAdd (env : ℕ → ℝ) (N : ℕ) (A B : MatCode) :
    evalMat env N (matAdd N A B) = evalMat env N A + evalMat env N B := by
  ext a b
  rw [matAdd, evalMat_flatGrid, matAddEntry, evalPkCx_pkAdd]
  rfl

theorem evalMat_matSub (env : ℕ → ℝ) (N : ℕ) (A B : MatCode) :
    evalMat env N (matSub N A B) = evalMat env N A - evalMat env N B := by
  ext a b
  rw [matSub, evalMat_flatGrid, matSubEntry, evalPkCx_pkSub]
  rfl

theorem holdsCode_cMatEqId (env : ℕ → ℝ) (N : ℕ) (P : MatCode) :
    holdsCode env (cMatEqId N P) ↔ evalMat env N P = 1 := by
  unfold cMatEqId
  rw [holdsCode_cAndList]
  constructor
  · intro hall
    ext a b
    have hmem : cMatEqIdEntry N P a.val b.val ∈ flatGrid N (cMatEqIdEntry N P) :=
      mem_flatGrid.mpr ⟨a.val, a.isLt, b.val, b.isLt, rfl⟩
    have h := hall _ hmem
    unfold cMatEqIdEntry at h
    simp only [holdsCode_cAnd, holdsCode_cEq, evalTerm_cZero] at h
    apply Complex.ext
    · by_cases hab : a = b
      · subst hab; simpa [evalMat, evalPkCx, evalCx] using h.1
      · have hne : a.val ≠ b.val := fun hv => hab (Fin.ext hv)
        simpa [evalMat, evalPkCx, evalCx, hab, hne] using h.1
    · by_cases hab : a = b
      · subst hab; simpa [evalMat, evalPkCx, evalCx] using h.2
      · simpa [evalMat, evalPkCx, evalCx, hab] using h.2
  · intro h1 f hf
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_flatGrid.mp hf
    have he := congrFun (congrFun h1 ⟨a, ha⟩) ⟨b, hb⟩
    unfold cMatEqIdEntry
    simp only [holdsCode_cAnd, holdsCode_cEq, evalTerm_cZero]
    by_cases hab : a = b
    · subst hab
      rw [Matrix.one_apply_eq] at he
      rw [if_pos rfl]
      have hre := congrArg Complex.re he
      have him := congrArg Complex.im he
      simp [evalMat, evalPkCx, evalCx] at hre him ⊢
      exact ⟨hre, him⟩
    · have hfne : (⟨a, ha⟩ : Fin N) ≠ ⟨b, hb⟩ := fun h => hab (congrArg Fin.val h)
      rw [Matrix.one_apply_ne hfne] at he
      rw [if_neg hab]
      have hre := congrArg Complex.re he
      have him := congrArg Complex.im he
      simp [evalMat, evalPkCx, evalCx] at hre him ⊢
      exact ⟨hre, him⟩

theorem holdsCode_cMatUnitary (env : ℕ → ℝ) (N : ℕ) (A : MatCode) :
    holdsCode env (cMatUnitary N A) ↔
      evalMat env N A * (evalMat env N A)ᴴ = 1 ∧ (evalMat env N A)ᴴ * evalMat env N A = 1 := by
  unfold cMatUnitary
  rw [holdsCode_cAnd, holdsCode_cMatEqId, holdsCode_cMatEqId,
    evalMat_matMul, evalMat_matMul, evalMat_matConjTrans]

/-- Base-`d` digit extraction for `finFunctionFinEquiv.symm`. -/
theorem finFunctionFinEquiv_symm_val {d n : ℕ} (a : Fin (d ^ n)) (k : Fin n) :
    (finFunctionFinEquiv.symm a k).val = (a.val / d ^ k.val) % d := by
  have hd : 0 < d := by
    by_contra h0
    have hd0 : d = 0 := by omega
    have hn0 : n ≠ 0 := fun h => by subst h; exact Fin.elim0 k
    have hpow : d ^ n = 0 := by rw [hd0]; exact zero_pow hn0
    have := a.isLt; omega
  let f : Fin n → Fin d := finFunctionFinEquiv.symm a
  have ha_eq : a.val = ∑ i : Fin n, (f i).val * d ^ i.val := by
    rw [← finFunctionFinEquiv_apply f]
    simp [f]
  -- Split `Fin n` into `{i | i.val < k.val}`, `{k}`, and `{i | k.val < i.val}`.
  let S_lo : Finset (Fin n) := Finset.univ.filter (fun i => i.val < k.val)
  let S_hi : Finset (Fin n) := Finset.univ.filter (fun i => k.val < i.val)
  have hpart : ∑ i : Fin n, (f i).val * d ^ i.val =
      (∑ i ∈ S_lo, (f i).val * d ^ i.val) + (f k).val * d ^ k.val +
      (∑ i ∈ S_hi, (f i).val * d ^ i.val) := by
    have h1 : Finset.univ = insert k (S_lo ∪ S_hi) := by
      ext i; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_union, Finset.mem_filter,
        true_and, S_lo, S_hi, true_iff]
      rcases lt_trichotomy i.val k.val with h | h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (Or.inr h)
    have hk_not : k ∉ S_lo ∪ S_hi := by
      simp [S_lo, S_hi]
    have hdisj : Disjoint S_lo S_hi := Finset.disjoint_left.mpr (fun i h1 h2 => by
      simp only [Finset.mem_filter, S_lo, S_hi] at h1 h2; omega)
    rw [h1, Finset.sum_insert hk_not, Finset.sum_union hdisj]
    ring
  have hlo_lt : ∑ i ∈ S_lo, (f i).val * d ^ i.val < d ^ k.val := by
    have hgen : ∀ (m : ℕ), m ≤ n →
        ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < m), (f i).val * d ^ i.val < d ^ m := by
      intro m
      induction m with
      | zero => intro _; simp
      | succ m' ih =>
        intro hm'
        let S' := Finset.univ.filter (fun i : Fin n => i.val < m')
        let km : Fin n := ⟨m', by omega⟩
        have hS : Finset.univ.filter (fun i : Fin n => i.val < m' + 1) = insert km S' := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, S', km, Fin.ext_iff]
          omega
        have hkm_not : km ∉ S' := by simp [S', km]
        rw [hS, Finset.sum_insert hkm_not]
        have hih := ih (by omega)
        have hfm : (f km).val + 1 ≤ d := (f km).isLt
        calc (f km).val * d ^ m' + ∑ i ∈ S', (f i).val * d ^ i.val
            < (f km).val * d ^ m' + d ^ m' := Nat.add_lt_add_left hih _
          _ = ((f km).val + 1) * d ^ m' := by ring
          _ ≤ d * d ^ m' := Nat.mul_le_mul_right _ hfm
          _ = d ^ (m' + 1) := by rw [pow_succ']
    exact hgen k.val (le_of_lt k.isLt)
  have hhi_eq : ∑ i ∈ S_hi, (f i).val * d ^ i.val =
      (∑ i ∈ S_hi, (f i).val * d ^ (i.val - (k.val + 1))) * d * d ^ k.val := by
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun i hi => ?_)
    have hilt : k.val < i.val := (Finset.mem_filter.mp hi).2
    have hexp : i.val = (i.val - (k.val + 1)) + 1 + k.val := by omega
    conv_lhs => rw [hexp, pow_add, pow_add, pow_one]
    ring
  rw [ha_eq, hpart, hhi_eq]
  set lo := ∑ i ∈ S_lo, (f i).val * d ^ i.val
  set hi := ∑ i ∈ S_hi, (f i).val * d ^ (i.val - (k.val + 1))
  have hrew : lo + (f k).val * d ^ k.val + hi * d * d ^ k.val =
      lo + ((f k).val + hi * d) * d ^ k.val := by ring
  rw [hrew, Nat.add_mul_div_right _ _ (Nat.pow_pos hd), Nat.div_eq_of_lt hlo_lt, zero_add,
    Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (f k).isLt]

/-- Base-`d` `ringSubIdx` matches `finFunctionFinEquiv` of the restricted ring configuration. -/
theorem ringSubIdx_eq {dDbl n x len : ℕ} (hn : 0 < n) (hx : x < n) (a : Fin (dDbl ^ n)) :
    ringSubIdx dDbl n x len a.val =
      (finFunctionFinEquiv (fun j : Fin len =>
        finFunctionFinEquiv.symm a (ringSite n hn ⟨x, hx⟩ j.val))).val := by
  unfold ringSubIdx
  rw [natListSum_eq, list_map_range_sum, finFunctionFinEquiv_apply]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [finFunctionFinEquiv_symm_val]
  rfl

/-- `ringOutsideEq` matches the `embedOnRing` outside-agreement condition. -/
theorem ringOutsideEq_eq_true_iff {dDbl n x len : ℕ} (hn : 0 < n) (hx : x < n)
    (a b : Fin (dDbl ^ n)) :
    ringOutsideEq dDbl n x len a.val b.val = true ↔
      (∀ k : Fin n, (∀ j : Fin len, ringSite n hn ⟨x, hx⟩ j.val ≠ k) →
        finFunctionFinEquiv.symm a k = finFunctionFinEquiv.symm b k) := by
  unfold ringOutsideEq ringSiteHit ringDigitEq
  rw [boolListAll_eq, List.all_map, List.all_eq_true]
  simp only [Function.comp_def, id_eq, List.mem_range, Bool.or_eq_true, boolListAny_eq,
    List.any_map, List.any_eq_true, decide_eq_true_eq]
  constructor
  · intro hall k hnone
    rcases hall k.val k.isLt with ⟨j, hj, hhit⟩ | hdig
    · exfalso
      exact hnone ⟨j, hj⟩ (Fin.ext hhit)
    · apply Fin.ext
      rw [finFunctionFinEquiv_symm_val, finFunctionFinEquiv_symm_val]
      exact hdig
  · intro hall k hk
    by_cases hex : ∃ j < len, (x + j) % n = k
    · exact Or.inl hex
    · right
      have hnone : ∀ j : Fin len, ringSite n hn ⟨x, hx⟩ j.val ≠ ⟨k, hk⟩ := fun j heq =>
        hex ⟨j.val, j.isLt, congrArg Fin.val heq⟩
      have heq := congrArg Fin.val (hall ⟨k, hk⟩ hnone)
      rwa [finFunctionFinEquiv_symm_val, finFunctionFinEquiv_symm_val] at heq

/-- Exact matrix evaluation of `matEmbedRing` via `finFunctionFinEquiv`. -/
theorem evalMat_matEmbedRing (env : ℕ → ℝ) {dDbl n x len : ℕ} (hn : 0 < n) (hx : x < n)
    (G : MatCode) :
    evalMat env (dDbl ^ n) (matEmbedRing dDbl n x len G) =
      Matrix.reindex finFunctionFinEquiv finFunctionFinEquiv
        (embedOnRing hn ⟨x, hx⟩
          (Matrix.reindex finFunctionFinEquiv.symm finFunctionFinEquiv.symm
            (evalMat env (dDbl ^ len) G))) := by
  ext a b
  rw [matEmbedRing, evalMat_flatGrid, matEmbedRingEntry]
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm]
  unfold embedOnRing
  by_cases hout : ∀ k : Fin n, (∀ j : Fin len, ringSite n hn ⟨x, hx⟩ j.val ≠ k) →
      finFunctionFinEquiv.symm a k = finFunctionFinEquiv.symm b k
  · rw [if_pos ((ringOutsideEq_eq_true_iff hn hx a b).mpr hout), if_pos hout]
    simp only [ringSubIdx_eq hn hx a, ringSubIdx_eq hn hx b]
    rfl
  · have hfalse : ringOutsideEq dDbl n x len a.val b.val = false := by
      cases h : ringOutsideEq dDbl n x len a.val b.val
      · rfl
      · exact absurd ((ringOutsideEq_eq_true_iff hn hx a b).mp h) hout
    rw [hfalse, if_neg (by simp), if_neg hout, evalPkCx_pkZero]

/-- `doubledInteraction` as an explicit function of an arbitrary interaction matrix `pHat`. -/
def doubledInteractionOf {d r : ℕ} (pHat : LocalObs d r) : LocalObs (d * d) r :=
  fun σ τ =>
    let σ₁ : Fin r → Fin d := fun j => (doubledSiteEquiv d (σ j)).1
    let σ₂ : Fin r → Fin d := fun j => (doubledSiteEquiv d (σ j)).2
    let τ₁ : Fin r → Fin d := fun j => (doubledSiteEquiv d (τ j)).1
    let τ₂ : Fin r → Fin d := fun j => (doubledSiteEquiv d (τ j)).2
    (if σ₂ = τ₂ then pHat σ₁ τ₁ else 0) +
    (if σ₁ = τ₁ then star (pHat σ₂ τ₂) else 0)

theorem doubledInteractionOf_spec (spec : SpinChainSpec) :
    doubledInteractionOf spec.p = doubledInteraction spec := rfl

theorem dblProj1_eq {d r : ℕ} (a : Fin ((d * d) ^ r)) :
    dblProj1 d r a.val =
      (finFunctionFinEquiv (fun j : Fin r => (doubledSiteEquiv d (finFunctionFinEquiv.symm a j)).1)).val := by
  unfold dblProj1
  rw [natListSum_eq, list_map_range_sum, finFunctionFinEquiv_apply]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  have hdig := finFunctionFinEquiv_symm_val a j
  simp only [doubledSiteEquiv, finProdFinEquiv_symm_apply, Fin.divNat, hdig]

theorem dblProj2_eq {d r : ℕ} (a : Fin ((d * d) ^ r)) :
    dblProj2 d r a.val =
      (finFunctionFinEquiv (fun j : Fin r => (doubledSiteEquiv d (finFunctionFinEquiv.symm a j)).2)).val := by
  unfold dblProj2
  rw [natListSum_eq, list_map_range_sum, finFunctionFinEquiv_apply]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  have hdig := finFunctionFinEquiv_symm_val a j
  simp only [doubledSiteEquiv, finProdFinEquiv_symm_apply, Fin.modNat, hdig]

/-- Exact evaluation of `doubledIntMatCode`. -/
theorem evalMat_doubledIntMatCode (env : ℕ → ℝ) (d r dep offP : ℕ) :
    let pHat : LocalObs d r := fun σ τ =>
      evalCx env (cxVarAt dep offP ((finFunctionFinEquiv σ).val * d ^ r + (finFunctionFinEquiv τ).val))
    evalMat env ((d * d) ^ r) (doubledIntMatCode d r dep offP) =
      Matrix.reindex finFunctionFinEquiv finFunctionFinEquiv (doubledInteractionOf pHat) := by
  intro pHat
  ext a b
  rw [doubledIntMatCode, evalMat_flatGrid, doubledIntEntry]
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, doubledInteractionOf, evalPkCx_pkAdd]
  set σ₁ : Fin r → Fin d := fun j => (doubledSiteEquiv d (finFunctionFinEquiv.symm a j)).1
  set σ₂ : Fin r → Fin d := fun j => (doubledSiteEquiv d (finFunctionFinEquiv.symm a j)).2
  set τ₁ : Fin r → Fin d := fun j => (doubledSiteEquiv d (finFunctionFinEquiv.symm b j)).1
  set τ₂ : Fin r → Fin d := fun j => (doubledSiteEquiv d (finFunctionFinEquiv.symm b j)).2
  rw [dblProj1_eq a, dblProj2_eq a, dblProj1_eq b, dblProj2_eq b]
  have hEq1 : ((finFunctionFinEquiv σ₁).val = (finFunctionFinEquiv τ₁).val) ↔ σ₁ = τ₁ := by
    rw [← Fin.ext_iff, Equiv.apply_eq_iff_eq]
  have hEq2 : ((finFunctionFinEquiv σ₂).val = (finFunctionFinEquiv τ₂).val) ↔ σ₂ = τ₂ := by
    rw [← Fin.ext_iff, Equiv.apply_eq_iff_eq]
  congr 1
  · by_cases h : σ₂ = τ₂
    · rw [if_pos (hEq2.mpr h), if_pos h, evalPkCx_pkVarAt]
    · rw [if_neg (mt hEq2.mp h), if_neg h, evalPkCx_pkZero]
  · by_cases h : σ₁ = τ₁
    · rw [if_pos (hEq1.mpr h), if_pos h, evalPkCx_pkConj, evalPkCx_pkVarAt]
    · rw [if_neg (mt hEq1.mp h), if_neg h, evalPkCx_pkZero]

/-- Generic layer unitary on a ring built from arbitrary gate matrices `gateU li gi`. -/
def layerUnitaryOf {dDbl period n : ℕ} (hn : 0 < n) (ls : List (List (ℕ × ℕ))) (li : ℕ)
    (gateU : ∀ (li gi : ℕ), LocalObs dDbl ((ls.getD li []).getD gi (0, 0)).2) : LocalObs dDbl n :=
  (List.range (ls.getD li []).length).foldl (fun acc gi =>
    let g := (ls.getD li []).getD gi (0, 0)
    (List.range (n / period)).foldl (fun acc' q =>
      acc' * embedOnRing hn ⟨(q * period + g.1) % n, Nat.mod_lt _ hn⟩ (gateU li gi)) acc) 1

/-- Generic circuit unitary on a ring built from arbitrary gate matrices `gateU li gi`. -/
def circuitUnitaryOf {dDbl period n : ℕ} (hn : 0 < n) (ls : List (List (ℕ × ℕ)))
    (gateU : ∀ (li gi : ℕ), LocalObs dDbl ((ls.getD li []).getD gi (0, 0)).2) : LocalObs dDbl n :=
  (List.range ls.length).foldl (fun acc li =>
    layerUnitaryOf (period := period) hn ls li gateU * acc) 1

/-- Generic centered two-block edge matrix `a(gateU, pHat)` matching `computedEdgeMatrix`. -/
def computedEdgeOf {d r period b : ℕ} (hd : 2 ≤ d) (hb : 1 ≤ b) (ls : List (List (ℕ × ℕ)))
    (gateU : ∀ (li gi : ℕ), LocalObs (d * d) ((ls.getD li []).getD gi (0, 0)).2)
    (pHat : LocalObs d r) : LocalObs ((d * d) ^ b) 2 :=
  let dDbl := d * d
  let D := dDbl ^ b
  let hD : 0 < D := block_dim_pos hd
  let h3b : 0 < 3 * b := Nat.mul_pos (Nat.succ_pos 2) (Nat.lt_of_lt_of_le Nat.zero_lt_one hb)
  let S := layersMargin ls
  let U := circuitUnitaryOf (period := period) h3b ls gateU
  let raw3b : LocalObs dDbl (3 * b) :=
    ∑ x : Fin b,
      let term := embedOnRing h3b ⟨(S + x.val) % (3 * b), Nat.mod_lt _ h3b⟩ (doubledInteractionOf pHat)
      U * term * Uᴴ
  let equiv2b : (Fin 2 → Fin D) ≃ (Fin (2 * b) → Fin dDbl) := blockedConfigEquiv dDbl b 2
  let padTo3b (σ : Fin 2 → Fin D) : Fin (3 * b) → Fin dDbl :=
    fun k =>
      if hk : k.val < 2 * b then equiv2b σ ⟨k.val, hk⟩
      else ⟨0, Nat.mul_pos (Nat.lt_of_lt_of_le (Nat.succ_pos 1) hd)
        (Nat.lt_of_lt_of_le (Nat.succ_pos 1) hd)⟩
  let rawEdge : LocalObs D 2 := fun σ τ => raw3b (padTo3b σ) (padTo3b τ)
  let e00 : ℂ := rawEdge (fun _ => ⟨0, hD⟩) (fun _ => ⟨0, hD⟩)
  rawEdge - e00 • (1 : LocalObs D 2)

/-- Gate matrix extracted from an RCF environment `env` at `(dep, ls, li, gi)`. -/
noncomputable def envGateMat (env : ℕ → ℝ) (dDbl dep : ℕ) (ls : List (List (ℕ × ℕ))) (li gi : ℕ) :
    LocalObs dDbl ((ls.getD li []).getD gi (0, 0)).2 :=
  let g := (ls.getD li []).getD gi (0, 0)
  Matrix.reindex finFunctionFinEquiv.symm finFunctionFinEquiv.symm
    (evalMat env (dDbl ^ g.2) (matVar (dDbl ^ g.2) dep (gateVarOffset dDbl ls li gi)))

theorem evalMat_layerMatCode (env : ℕ → ℝ) {dDbl period n dep : ℕ} (hn : 0 < n)
    (ls : List (List (ℕ × ℕ))) (li : ℕ) :
    evalMat env (dDbl ^ n) (layerMatCode dDbl period n dep ls li) =
      Matrix.reindex finFunctionFinEquiv finFunctionFinEquiv
        (layerUnitaryOf (period := period) hn ls li (envGateMat env dDbl dep ls)) := by
  unfold layerMatCode layerUnitaryOf
  suffices ∀ (xs : List ℕ) (accC : MatCode) (accM : LocalObs dDbl n),
      evalMat env (dDbl ^ n) accC = Matrix.reindex finFunctionFinEquiv finFunctionFinEquiv accM →
      evalMat env (dDbl ^ n) (xs.foldl (layerGateFold dDbl period n dep ls li) accC) =
        Matrix.reindex finFunctionFinEquiv finFunctionFinEquiv
          (xs.foldl (fun acc gi =>
            let g := (ls.getD li []).getD gi (0, 0)
            (List.range (n / period)).foldl (fun acc' q =>
              acc' * embedOnRing hn ⟨(q * period + g.1) % n, Nat.mod_lt _ hn⟩
                (envGateMat env dDbl dep ls li gi)) acc) accM) by
    refine this _ (matId (dDbl ^ n)) 1 ?_
    rw [evalMat_matId, Matrix.reindex_apply, Matrix.submatrix_one_equiv]
  intro xs
  induction xs with
  | nil => intro accC accM h; exact h
  | cons gi gis ih =>
    intro accC accM h
    refine ih _ _ ?_
    unfold layerGateFold
    set g := (ls.getD li []).getD gi (0, 0)
    suffices ∀ (qs : List ℕ) (aC : MatCode) (aM : LocalObs dDbl n),
        evalMat env (dDbl ^ n) aC = Matrix.reindex finFunctionFinEquiv finFunctionFinEquiv aM →
        evalMat env (dDbl ^ n) (qs.foldl (fun acc' q =>
          matMul (dDbl ^ n) acc'
            (matEmbedRing dDbl n ((q * period + g.1) % n) g.2
              (matVar (dDbl ^ g.2) dep (gateVarOffset dDbl ls li gi)))) aC) =
          Matrix.reindex finFunctionFinEquiv finFunctionFinEquiv
            (qs.foldl (fun acc' q =>
              acc' * embedOnRing hn ⟨(q * period + g.1) % n, Nat.mod_lt _ hn⟩
                (envGateMat env dDbl dep ls li gi)) aM) from
      this _ accC accM h
    intro qs
    induction qs with
    | nil => intro aC aM ha; exact ha
    | cons q qs' ihq =>
      intro aC aM ha
      refine ihq _ _ ?_
      rw [evalMat_matMul, ha, evalMat_matEmbedRing env hn (Nat.mod_lt _ hn)]
      simp only [Matrix.reindex_apply, Matrix.submatrix_mul_equiv, envGateMat]
      dsimp only [g]

theorem evalMat_circuitMatCode (env : ℕ → ℝ) {dDbl period n dep : ℕ} (hn : 0 < n)
    (ls : List (List (ℕ × ℕ))) :
    evalMat env (dDbl ^ n) (circuitMatCode dDbl period n dep ls) =
      Matrix.reindex finFunctionFinEquiv finFunctionFinEquiv
        (circuitUnitaryOf (period := period) hn ls (envGateMat env dDbl dep ls)) := by
  unfold circuitMatCode circuitUnitaryOf
  suffices ∀ (xs : List ℕ) (accC : MatCode) (accM : LocalObs dDbl n),
      evalMat env (dDbl ^ n) accC = Matrix.reindex finFunctionFinEquiv finFunctionFinEquiv accM →
      evalMat env (dDbl ^ n) (xs.foldl (fun acc li =>
        matMul (dDbl ^ n) (layerMatCode dDbl period n dep ls li) acc) accC) =
        Matrix.reindex finFunctionFinEquiv finFunctionFinEquiv
          (xs.foldl (fun acc li =>
            layerUnitaryOf (period := period) hn ls li (envGateMat env dDbl dep ls) * acc) accM) by
    refine this _ (matId (dDbl ^ n)) 1 ?_
    rw [evalMat_matId, Matrix.reindex_apply, Matrix.submatrix_one_equiv]
  intro xs
  induction xs with
  | nil => intro accC accM h; exact h
  | cons li lis ih =>
    intro accC accM h
    refine ih _ _ ?_
    rw [evalMat_matMul, evalMat_layerMatCode env hn ls li, h]
    simp only [Matrix.reindex_apply, Matrix.submatrix_mul_equiv]

/-- Exact little-endian identity: `finFunctionFinEquiv (padTo3b σ) = finFunctionFinEquiv σ`! -/
theorem finFunctionFinEquiv_padTo3b {dDbl b : ℕ} (hd : 0 < dDbl)
    (σ : Fin 2 → Fin (dDbl ^ b)) :
    let padTo3b (τ : Fin 2 → Fin (dDbl ^ b)) : Fin (3 * b) → Fin dDbl :=
      fun k => if hk : k.val < 2 * b then blockedConfigEquiv dDbl b 2 τ ⟨k.val, hk⟩ else ⟨0, hd⟩
    (finFunctionFinEquiv (padTo3b σ)).val = (finFunctionFinEquiv σ).val := by
  intro padTo3b
  rw [finFunctionFinEquiv_apply, finFunctionFinEquiv_apply]
  have hsplit : ∑ k : Fin (3 * b), (padTo3b σ k).val * dDbl ^ k.val =
      ∑ k : Fin (2 * b), (blockedConfigEquiv dDbl b 2 σ k).val * dDbl ^ k.val := by
    have h1 : ∑ k : Fin (3 * b), (padTo3b σ k).val * dDbl ^ k.val =
        ∑ k ∈ Finset.univ.filter (fun k : Fin (3 * b) => k.val < 2 * b), (padTo3b σ k).val * dDbl ^ k.val := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) (fun k _ hk => ?_)
      have hge : ¬ (k.val < 2 * b) := fun h => hk (Finset.mem_filter.mpr ⟨Finset.mem_univ k, h⟩)
      simp [padTo3b, hge]
    rw [h1]
    refine Finset.sum_bij (fun k hk => ⟨k.val, (Finset.mem_filter.mp hk).2⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun k₁ _ k₂ _ heq => Fin.ext (congrArg (fun x : Fin (2 * b) => x.val) heq))
      (fun k _ => ⟨⟨k.val, by have := k.isLt; omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.isLt⟩, Fin.ext rfl⟩)
      (fun k hk => by
        have hlt : k.val < 2 * b := (Finset.mem_filter.mp hk).2
        simp [padTo3b, hlt])
  rw [hsplit]
  rw [← Equiv.sum_comp finProdFinEquiv]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  have hi_val : (σ i).val = ∑ j : Fin b, (finFunctionFinEquiv.symm (σ i) j).val * dDbl ^ j.val := by
    rw [← finFunctionFinEquiv_apply (finFunctionFinEquiv.symm (σ i))]
    simp
  rw [hi_val, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  have hbc : blockedConfigEquiv dDbl b 2 σ (finProdFinEquiv (i, j)) = finFunctionFinEquiv.symm (σ i) j := by
    simp [blockedConfigEquiv]
  rw [hbc]
  have hfp : (finProdFinEquiv (i, j)).val = i.val * b + j.val := by
    simp [finProdFinEquiv]; ring
  rw [hfp, pow_add, pow_mul]
  ring

private theorem evalMat_raw3bFold (env : ℕ → ℝ) {dDbl n S r : ℕ} (hn : 0 < n)
    (U_C pDbl_C : MatCode) (U_M : LocalObs dDbl n) (pDbl_M : LocalObs dDbl r)
    (hU : evalMat env (dDbl ^ n) U_C = Matrix.reindex finFunctionFinEquiv finFunctionFinEquiv U_M)
    (hp : evalMat env (dDbl ^ r) pDbl_C = Matrix.reindex finFunctionFinEquiv finFunctionFinEquiv pDbl_M)
    (m : ℕ) :
    evalMat env (dDbl ^ n) ((List.range m).foldl (fun acc x =>
      matAdd (dDbl ^ n) acc (matMul (dDbl ^ n) (matMul (dDbl ^ n) U_C
        (matEmbedRing dDbl n ((S + x) % n) r pDbl_C)) (matConjTrans (dDbl ^ n) U_C)))
      (List.replicate (dDbl ^ n * dDbl ^ n) pkZero)) =
    Matrix.reindex finFunctionFinEquiv finFunctionFinEquiv
      (∑ x : Fin m,
        U_M * embedOnRing hn ⟨(S + x.val) % n, Nat.mod_lt _ hn⟩ pDbl_M * U_Mᴴ) := by
  induction m with
  | zero =>
    simp [evalMat_replicate_zero, Matrix.reindex_apply]
  | succ m' ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
      evalMat_matAdd, ih, evalMat_matMul, evalMat_matMul, evalMat_matConjTrans,
      hU, evalMat_matEmbedRing env hn (Nat.mod_lt _ hn), hp, Fin.sum_univ_castSucc]
    ext a b
    simp only [Matrix.add_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
      Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, Matrix.submatrix_submatrix,
      Equiv.symm_symm, Equiv.symm_comp_self, Matrix.submatrix_id_id]
    rfl

private theorem list_getD_eq_getElem {α : Type} (L : List α) (d : α) {i : ℕ} (hi : i < L.length) :
    L.getD i d = L[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl

private theorem computedEdgeOf_apply {d r period b : ℕ} (hd : 2 ≤ d) (hb : 1 ≤ b)
    (ls : List (List (ℕ × ℕ)))
    (gateU : ∀ (li gi : ℕ), LocalObs (d * d) ((ls.getD li []).getD gi (0, 0)).2)
    (pHat : LocalObs d r) (σ τ : Fin 2 → Fin ((d * d) ^ b)) :
    let hD : 0 < (d * d) ^ b := block_dim_pos hd
    let hdDbl : 0 < d * d := Nat.mul_pos (Nat.lt_of_lt_of_le (Nat.succ_pos 1) hd) (Nat.lt_of_lt_of_le (Nat.succ_pos 1) hd)
    let h3b : 0 < 3 * b := Nat.mul_pos (Nat.succ_pos 2) (Nat.lt_of_lt_of_le Nat.zero_lt_one hb)
    let U := circuitUnitaryOf (period := period) h3b ls gateU
    let raw3b : LocalObs (d * d) (3 * b) :=
      ∑ x : Fin b, U * embedOnRing h3b ⟨(layersMargin ls + x.val) % (3 * b), Nat.mod_lt _ h3b⟩ (doubledInteractionOf pHat) * Uᴴ
    let pad (s : Fin 2 → Fin ((d * d) ^ b)) : Fin (3 * b) → Fin (d * d) :=
      fun j => if hj : j.val < 2 * b then blockedConfigEquiv (d * d) b 2 s ⟨j.val, hj⟩ else ⟨0, hdDbl⟩
    computedEdgeOf (period := period) hd hb ls gateU pHat σ τ =
      if σ = τ then raw3b (pad σ) (pad σ) - raw3b (pad (fun _ => ⟨0, hD⟩)) (pad (fun _ => ⟨0, hD⟩))
      else raw3b (pad σ) (pad τ) := by
  unfold computedEdgeOf
  dsimp only
  change _ - _ * (1 : LocalObs ((d * d) ^ b) 2) σ τ = _
  by_cases h : σ = τ
  · subst h; rw [if_pos rfl, Matrix.one_apply_eq, mul_one]
  · rw [if_neg h, Matrix.one_apply_ne h, mul_zero, sub_zero]

/-- Exact evaluation of `edgeMatCode` as `computedEdgeOf`! -/
theorem evalMat_edgeMatCode (env : ℕ → ℝ) (k dep : ℕ)
    (hd : 2 ≤ lD k) (hb : 1 ≤ lB k) :
    let pHat : LocalObs (lD k) (lR k) := fun σ τ =>
      evalCx env (cxVarAt dep (lTotalU k) ((finFunctionFinEquiv σ).val * lD k ^ lR k + (finFunctionFinEquiv τ).val))
    evalMat env (lD2 k) (edgeMatCode k dep) =
      Matrix.reindex (finFunctionFinEquiv.trans (finCongr (sq (lBlockD k))))
        (finFunctionFinEquiv.trans (finCongr (sq (lBlockD k))))
        (computedEdgeOf (period := lPeriod k) hd hb (lLayers k) (envGateMat env (lD k * lD k) dep (lLayers k)) pHat) := by
  intro pHat
  have h3b : 0 < 3 * lB k := Nat.mul_pos (Nat.succ_pos 2) (Nat.lt_of_lt_of_le Nat.zero_lt_one hb)
  have hdDbl : 0 < lD k * lD k := Nat.mul_pos (by omega) (by omega)
  have hD : 0 < (lD k * lD k) ^ lB k := Nat.pow_pos hdDbl
  let U := circuitUnitaryOf (dDbl := lD k * lD k) (period := lPeriod k) h3b (lLayers k)
    (envGateMat env (lD k * lD k) dep (lLayers k))
  let Mraw : LocalObs (lD k * lD k) (3 * lB k) :=
    ∑ x : Fin (lB k), U * embedOnRing h3b ⟨(layersMargin (lLayers k) + x.val) % (3 * lB k), Nat.mod_lt _ h3b⟩
      (doubledInteractionOf pHat) * Uᴴ
  have hraw3b : evalMat env ((lD k * lD k) ^ (3 * lB k)) (raw3bMatCode k dep) =
      Matrix.reindex finFunctionFinEquiv finFunctionFinEquiv Mraw := by
    unfold raw3bMatCode
    exact evalMat_raw3bFold env (dDbl := lD k * lD k) h3b _ _ _ _
      (evalMat_circuitMatCode env (dDbl := lD k * lD k) h3b (lLayers k))
      (evalMat_doubledIntMatCode env (lD k) (lR k) dep (lTotalU k)) (lB k)
  ext a b
  have hsq : ((lD k * lD k) ^ lB k) ^ 2 = lD2 k := sq (lBlockD k)
  have hD2_le : lD2 k ≤ (lD k * lD k) ^ (3 * lB k) := by
    have : ((lD k * lD k) ^ lB k) ^ 2 = (lD k * lD k) ^ (2 * lB k) := by rw [← pow_mul, Nat.mul_comm (lB k) 2]
    calc lD2 k = ((lD k * lD k) ^ lB k) ^ 2 := hsq.symm
      _ = (lD k * lD k) ^ (2 * lB k) := this
      _ ≤ (lD k * lD k) ^ (3 * lB k) := Nat.pow_le_pow_right hdDbl (by omega)
  let a2 : Fin (((lD k * lD k) ^ lB k) ^ 2) := Fin.cast hsq.symm a
  let b2 : Fin (((lD k * lD k) ^ lB k) ^ 2) := Fin.cast hsq.symm b
  let a3 : Fin ((lD k * lD k) ^ (3 * lB k)) := ⟨a.val, lt_of_lt_of_le a.isLt hD2_le⟩
  let b3 : Fin ((lD k * lD k) ^ (3 * lB k)) := ⟨b.val, lt_of_lt_of_le b.isLt hD2_le⟩
  let z3 : Fin ((lD k * lD k) ^ (3 * lB k)) := ⟨0, Nat.pow_pos hdDbl⟩
  have hpadA : finFunctionFinEquiv.symm a3 =
      fun j : Fin (3 * lB k) =>
        if hj : j.val < 2 * lB k then blockedConfigEquiv (lD k * lD k) (lB k) 2 (finFunctionFinEquiv.symm a2) ⟨j.val, hj⟩
        else ⟨0, hdDbl⟩ := by
    apply finFunctionFinEquiv.injective; apply Fin.ext
    rw [Equiv.apply_symm_apply, finFunctionFinEquiv_padTo3b hdDbl]; simp [a3, a2]
  have hpadB : finFunctionFinEquiv.symm b3 =
      fun j : Fin (3 * lB k) =>
        if hj : j.val < 2 * lB k then blockedConfigEquiv (lD k * lD k) (lB k) 2 (finFunctionFinEquiv.symm b2) ⟨j.val, hj⟩
        else ⟨0, hdDbl⟩ := by
    apply finFunctionFinEquiv.injective; apply Fin.ext
    rw [Equiv.apply_symm_apply, finFunctionFinEquiv_padTo3b hdDbl]; simp [b3, b2]
  have hpad0 : finFunctionFinEquiv.symm z3 =
      fun j : Fin (3 * lB k) =>
        if hj : j.val < 2 * lB k then blockedConfigEquiv (lD k * lD k) (lB k) 2 (fun _ => ⟨0, hD⟩) ⟨j.val, hj⟩
        else ⟨0, hdDbl⟩ := by
    apply finFunctionFinEquiv.injective; apply Fin.ext
    rw [Equiv.apply_symm_apply, finFunctionFinEquiv_padTo3b hdDbl]; simp [z3]
  have hraw_ab : evalPkCx env (matGet (lN3 k) (raw3bMatCode k dep) a.val b.val) =
      (evalMat env ((lD k * lD k) ^ (3 * lB k)) (raw3bMatCode k dep)) a3 b3 := rfl
  have hraw_00 : evalPkCx env (matGet (lN3 k) (raw3bMatCode k dep) 0 0) =
      (evalMat env ((lD k * lD k) ^ (3 * lB k)) (raw3bMatCode k dep)) z3 z3 := rfl
  rw [edgeMatCode, evalMat_flatGrid, edgeMatEntry]
  change _ = computedEdgeOf (period := lPeriod k) hd hb (lLayers k)
    (envGateMat env (lD k * lD k) dep (lLayers k)) pHat (finFunctionFinEquiv.symm a2) (finFunctionFinEquiv.symm b2)
  rw [computedEdgeOf_apply]
  by_cases hab : a = b
  · subst hab
    rw [if_pos rfl, if_pos rfl, evalPkCx_pkSub, hraw_ab, hraw_00, hraw3b]
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply]
    rw [hpadA, hpad0]
  · have hne : a.val ≠ b.val := fun h => hab (Fin.ext h)
    have hfne : finFunctionFinEquiv.symm a2 ≠ finFunctionFinEquiv.symm b2 := by
      intro h; apply hne
      have := congrArg (fun f => (finFunctionFinEquiv f).val) h
      simpa [a2, b2] using this
    rw [if_neg hne, if_neg hfne, hraw_ab, hraw3b]
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply]
    rw [hpadA, hpadB]

/-! ### Part 6b: `shiftedEdge`, `vacFreeEdge`, `windowOp`, `scaledWindowDiff`, and `cInBoxTable` Semantics -/

private theorem finFunctionFinEquiv_two_val {D : ℕ} (σ : Fin 2 → Fin D) :
    (finFunctionFinEquiv σ).val = (σ 0).val + (σ 1).val * D := by
  rw [finFunctionFinEquiv_apply, Fin.sum_univ_two]
  simp [pow_zero, pow_one]

private theorem finFunctionFinEquiv_symm_two_0 {D : ℕ} (a : Fin (D ^ 2)) :
    (finFunctionFinEquiv.symm a 0).val = a.val % D := by
  rw [finFunctionFinEquiv_symm_val]; simp

private theorem finFunctionFinEquiv_symm_two_1 {D : ℕ} (a : Fin (D ^ 2)) :
    (finFunctionFinEquiv.symm a 1).val = a.val / D := by
  rw [finFunctionFinEquiv_symm_val]
  have hlt : a.val / D < D := Nat.div_lt_of_lt_mul (by simpa [sq] using a.isLt)
  simpa [pow_one] using Nat.mod_eq_of_lt hlt

theorem evalMat_shiftedEdgeMatCode (env : ℕ → ℝ) {D : ℕ} (hD : 0 < D) (aMat : MatCode)
    (aOp : LocalObs D 2)
    (ha : evalMat env (D * D) aMat =
      Matrix.reindex (finFunctionFinEquiv.trans (finCongr (sq D)))
        (finFunctionFinEquiv.trans (finCongr (sq D))) aOp) :
    evalMat env (D * D) (shiftedEdgeMatCode D aMat) =
      Matrix.reindex (finFunctionFinEquiv.trans (finCongr (sq D)))
        (finFunctionFinEquiv.trans (finCongr (sq D))) (shiftedEdge hD aOp) := by
  have hsq : D ^ 2 = D * D := sq D
  have ha_get : ∀ (x y : Fin (D * D)),
      evalPkCx env (matGet (D * D) aMat x.val y.val) =
        aOp (finFunctionFinEquiv.symm (Fin.cast hsq.symm x))
            (finFunctionFinEquiv.symm (Fin.cast hsq.symm y)) := by
    intro x y
    have h := congrFun (congrFun ha x) y
    simpa [evalMat, Matrix.reindex_apply, Matrix.submatrix_apply] using h
  have hu_eq : ∀ α : Fin D,
      evalPkCx env (shiftedEdgeUAt D aMat α.val) = creationLeft hD aOp α := by
    intro α
    unfold shiftedEdgeUAt creationLeft
    by_cases h0 : α.val = 0
    · have hfeq : α = ⟨0, hD⟩ := Fin.ext h0
      rw [if_pos h0, if_pos hfeq, evalPkCx_pkZero]
    · have hfne : α ≠ ⟨0, hD⟩ := fun h => h0 (congrArg Fin.val h)
      rw [if_neg h0, if_neg hfne]
      have hαlt : α.val < D * D := lt_of_lt_of_le α.isLt (Nat.le_mul_of_pos_right D hD)
      have hzlt : 0 < D * D := Nat.mul_pos hD hD
      rw [ha_get ⟨α.val, hαlt⟩ ⟨0, hzlt⟩]
      congr 1
      · funext i; fin_cases i
        · apply Fin.ext
          change (finFunctionFinEquiv.symm (⟨α.val, _⟩ : Fin (D ^ 2)) 0).val = α.val
          rw [finFunctionFinEquiv_symm_two_0]; exact Nat.mod_eq_of_lt α.isLt
        · apply Fin.ext
          change (finFunctionFinEquiv.symm (⟨α.val, _⟩ : Fin (D ^ 2)) 1).val = 0
          rw [finFunctionFinEquiv_symm_two_1]; exact Nat.div_eq_of_lt α.isLt
      · funext i; apply Fin.ext
        change (finFunctionFinEquiv.symm (⟨0, _⟩ : Fin (D ^ 2)) i).val = 0
        rw [finFunctionFinEquiv_symm_val]; simp
  have hdu_eq : ∀ α β : Fin D,
      evalPkCx env (shiftedEdgeDuAt D aMat α.val β.val) =
        vacColOp hD (creationLeft hD aOp) (fun _ => α) (fun _ => β) := by
    intro α β
    unfold shiftedEdgeDuAt vacColOp
    rw [evalPkCx_pkAdd]
    congr 1
    · by_cases hβ : β.val = 0
      · have hfeq : β = ⟨0, hD⟩ := Fin.ext hβ
        rw [if_pos hβ, if_pos hfeq, mul_one, hu_eq α]
      · have hfne : β ≠ ⟨0, hD⟩ := fun h => hβ (congrArg Fin.val h)
        rw [if_neg hβ, if_neg hfne, mul_zero, evalPkCx_pkZero]
    · by_cases hα : α.val = 0
      · have hfeq : α = ⟨0, hD⟩ := Fin.ext hα
        rw [if_pos hα, if_pos hfeq, one_mul, evalPkCx_pkConj, hu_eq β]
      · have hfne : α ≠ ⟨0, hD⟩ := fun h => hα (congrArg Fin.val h)
        rw [if_neg hα, if_neg hfne, zero_mul, evalPkCx_pkZero]
  ext a b
  rw [shiftedEdgeMatCode, evalMat_flatGrid, shiftedEdgeEntry]
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, shiftedEdge, Matrix.add_apply,
    Matrix.sub_apply, evalPkCx_pkAdd, evalPkCx_pkSub, leftBlockOp, rightBlockOp]
  set σ := finFunctionFinEquiv.symm (Fin.cast hsq.symm a)
  set τ := finFunctionFinEquiv.symm (Fin.cast hsq.symm b)
  have hσ0 : (σ 0).val = a.val % D := finFunctionFinEquiv_symm_two_0 (Fin.cast hsq.symm a)
  have hσ1 : (σ 1).val = a.val / D := finFunctionFinEquiv_symm_two_1 (Fin.cast hsq.symm a)
  have hτ0 : (τ 0).val = b.val % D := finFunctionFinEquiv_symm_two_0 (Fin.cast hsq.symm b)
  have hτ1 : (τ 1).val = b.val / D := finFunctionFinEquiv_symm_two_1 (Fin.cast hsq.symm b)
  have hbase : evalPkCx env (matGet (D * D) aMat a.val b.val) = aOp σ τ := ha_get a b
  have hL : evalPkCx env (if a.val / D = b.val / D then shiftedEdgeDuAt D aMat (a.val % D) (b.val % D) else pkZero) =
      if σ 1 = τ 1 then vacColOp hD (creationLeft hD aOp) (fun _ => σ 0) (fun _ => τ 0) else 0 := by
    by_cases h1 : σ 1 = τ 1
    · have hv : a.val / D = b.val / D := by rw [← hσ1, ← hτ1, h1]
      rw [if_pos hv, if_pos h1, ← hσ0, ← hτ0, hdu_eq (σ 0) (τ 0)]
    · have hv : a.val / D ≠ b.val / D := fun h => h1 (Fin.ext (by rw [hσ1, hτ1, h]))
      rw [if_neg hv, if_neg h1, evalPkCx_pkZero]
  have hR : evalPkCx env (if a.val % D = b.val % D then shiftedEdgeDuAt D aMat (a.val / D) (b.val / D) else pkZero) =
      if σ 0 = τ 0 then vacColOp hD (creationLeft hD aOp) (fun _ => σ 1) (fun _ => τ 1) else 0 := by
    by_cases h0 : σ 0 = τ 0
    · have hv : a.val % D = b.val % D := by rw [← hσ0, ← hτ0, h0]
      rw [if_pos hv, if_pos h0, ← hσ1, ← hτ1, hdu_eq (σ 1) (τ 1)]
    · have hv : a.val % D ≠ b.val % D := fun h => h0 (Fin.ext (by rw [hσ0, hτ0, h]))
      rw [if_neg hv, if_neg h0, evalPkCx_pkZero]
  rw [hbase, hL, hR]
  rfl

theorem evalMat_vacFreeEdgeMatCode (env : ℕ → ℝ) {D : ℕ} (hD : 0 < D) (sMat : MatCode)
    (aOp : LocalObs D 2)
    (hs : evalMat env (D * D) sMat =
      Matrix.reindex (finFunctionFinEquiv.trans (finCongr (sq D)))
        (finFunctionFinEquiv.trans (finCongr (sq D))) (shiftedEdge hD aOp)) :
    evalMat env (D * D) (vacFreeEdgeMatCode D sMat) =
      Matrix.reindex (finFunctionFinEquiv.trans (finCongr (sq D)))
        (finFunctionFinEquiv.trans (finCongr (sq D))) (vacuumFreeEdge hD aOp) := by
  have hsq : D ^ 2 = D * D := sq D
  have hs_get : ∀ (x y : Fin (D * D)),
      evalPkCx env (matGet (D * D) sMat x.val y.val) =
        shiftedEdge hD aOp (finFunctionFinEquiv.symm (Fin.cast hsq.symm x))
            (finFunctionFinEquiv.symm (Fin.cast hsq.symm y)) := by
    intro x y
    have h := congrFun (congrFun hs x) y
    simpa [evalMat, Matrix.reindex_apply, Matrix.submatrix_apply] using h
  have hz0_eq : finFunctionFinEquiv.symm (⟨0, Nat.pow_pos hD⟩ : Fin (D ^ 2)) = fun _ => ⟨0, hD⟩ := by
    funext i; apply Fin.ext; rw [finFunctionFinEquiv_symm_val]; simp
  ext a b
  rw [vacFreeEdgeMatCode, evalMat_flatGrid, vacFreeEdgeEntry]
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_trans_apply, finCongr_symm,
    vacuumFreeEdge, Matrix.sub_apply, vacPerturb, residualVacVec, evalPkCx_pkSub, evalPkCx_pkAdd]
  set σ := finFunctionFinEquiv.symm (Fin.cast hsq.symm a)
  set τ := finFunctionFinEquiv.symm (Fin.cast hsq.symm b)
  change evalPkCx env (matGet (D * D) sMat a.val b.val) -
      (evalPkCx env (if b.val = 0 then matGet (D * D) sMat a.val 0 else pkZero) +
       evalPkCx env (if a.val = 0 then pkConj (matGet (D * D) sMat b.val 0) else pkZero)) =
      shiftedEdge hD aOp σ τ -
      (shiftedEdge hD aOp σ (fun _ => ⟨0, hD⟩) * (if τ = fun _ => ⟨0, hD⟩ then 1 else 0) +
       (if σ = fun _ => ⟨0, hD⟩ then 1 else 0) * star (shiftedEdge hD aOp τ (fun _ => ⟨0, hD⟩)))
  have hbase : evalPkCx env (matGet (D * D) sMat a.val b.val) = shiftedEdge hD aOp σ τ := hs_get a b
  have hza : evalPkCx env (matGet (D * D) sMat a.val 0) = shiftedEdge hD aOp σ (fun _ => ⟨0, hD⟩) := by
    have hz : 0 < D * D := Nat.mul_pos hD hD
    simpa [σ, hz0_eq] using hs_get a ⟨0, hz⟩
  have hzb : evalPkCx env (matGet (D * D) sMat b.val 0) = shiftedEdge hD aOp τ (fun _ => ⟨0, hD⟩) := by
    have hz : 0 < D * D := Nat.mul_pos hD hD
    simpa [τ, hz0_eq] using hs_get b ⟨0, hz⟩
  have hτ0_iff : (b.val = 0) ↔ (τ = fun _ => ⟨0, hD⟩) := by
    constructor
    · intro hb0
      have hcast : Fin.cast hsq.symm b = ⟨0, Nat.pow_pos hD⟩ := Fin.ext hb0
      simpa [τ, hcast] using hz0_eq
    · intro hτ0
      have := congrArg (fun f => (finFunctionFinEquiv f).val) hτ0
      simpa [τ, finFunctionFinEquiv_apply] using this
  have hσ0_iff : (a.val = 0) ↔ (σ = fun _ => ⟨0, hD⟩) := by
    constructor
    · intro ha0
      have hcast : Fin.cast hsq.symm a = ⟨0, Nat.pow_pos hD⟩ := Fin.ext ha0
      simpa [σ, hcast] using hz0_eq
    · intro hσ0
      have := congrArg (fun f => (finFunctionFinEquiv f).val) hσ0
      simpa [σ, finFunctionFinEquiv_apply] using this
  rw [hbase]
  congr 1; congr 1
  · by_cases hb0 : b.val = 0
    · rw [if_pos hb0, if_pos (hτ0_iff.mp hb0), mul_one, hza]
    · rw [if_neg hb0, if_neg (mt hτ0_iff.mpr hb0), mul_zero, evalPkCx_pkZero]
  · by_cases ha0 : a.val = 0
    · rw [if_pos ha0, if_pos (hσ0_iff.mp ha0), one_mul, evalPkCx_pkConj, hzb]
    · rw [if_neg ha0, if_neg (mt hσ0_iff.mpr ha0), zero_mul, evalPkCx_pkZero]

/-- Base-`D` split criterion for `matEmbedSub` vs `embedSubinterval`. -/
theorem evalMat_matEmbedSub (env : ℕ → ℝ) {D m off len : ℕ} (hD : 0 < D)
    (hoff : off + len ≤ m) (M_C : MatCode) (M_Op : LocalObs D len)
    (hM : evalMat env (D ^ len) M_C = Matrix.reindex finFunctionFinEquiv finFunctionFinEquiv M_Op) :
    evalMat env (D ^ m) (matEmbedSub D m off len M_C) =
      Matrix.reindex finFunctionFinEquiv finFunctionFinEquiv (embedSubinterval off hoff M_Op) := by
  have hsub_val : ∀ (a : Fin (D ^ m)),
      (a.val / D ^ off) % D ^ len =
        (finFunctionFinEquiv (fun j : Fin len =>
          finFunctionFinEquiv.symm a ⟨off + j.val, Nat.lt_of_lt_of_le (Nat.add_lt_add_left j.isLt off) hoff⟩)).val := by
    intro a
    set f := finFunctionFinEquiv.symm a
    have ha_eq : a.val = ∑ i : Fin m, (f i).val * D ^ i.val := by
      rw [← finFunctionFinEquiv_apply f]; simp [f]
    -- Split `a.val` into `i < off`, `off ≤ i < off + len`, `off + len ≤ i`.
    let S1 := Finset.univ.filter (fun i : Fin m => i.val < off)
    let S2 := Finset.univ.filter (fun i : Fin m => off ≤ i.val ∧ i.val < off + len)
    let S3 := Finset.univ.filter (fun i : Fin m => off + len ≤ i.val)
    have hlo_lt : ∑ i ∈ S1, (f i).val * D ^ i.val < D ^ off := by
      have hgen : ∀ (k : ℕ), k ≤ m →
          ∑ i ∈ Finset.univ.filter (fun i : Fin m => i.val < k), (f i).val * D ^ i.val < D ^ k := by
        intro k; induction k with
        | zero => intro _; simp
        | succ k' ih =>
          intro hk'
          let S' := Finset.univ.filter (fun i : Fin m => i.val < k')
          let kk : Fin m := ⟨k', by omega⟩
          have hS : Finset.univ.filter (fun i : Fin m => i.val < k' + 1) = insert kk S' := by
            ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, S', kk, Fin.ext_iff]; omega
          rw [hS, Finset.sum_insert (by simp [S', kk])]
          calc (f kk).val * D ^ k' + ∑ i ∈ S', (f i).val * D ^ i.val
              < (f kk).val * D ^ k' + D ^ k' := Nat.add_lt_add_left (ih (by omega)) _
            _ = ((f kk).val + 1) * D ^ k' := by ring
            _ ≤ D * D ^ k' := Nat.mul_le_mul_right _ (f kk).isLt
            _ = D ^ (k' + 1) := by rw [pow_succ']
      exact hgen off (by omega)
    let mid := ∑ j : Fin len, (f ⟨off + j.val, Nat.lt_of_lt_of_le (Nat.add_lt_add_left j.isLt off) hoff⟩).val * D ^ j.val
    have hmid_lt : mid < D ^ len := by
      have h := (finFunctionFinEquiv (fun j : Fin len =>
        f ⟨off + j.val, Nat.lt_of_lt_of_le (Nat.add_lt_add_left j.isLt off) hoff⟩)).isLt
      rwa [finFunctionFinEquiv_apply] at h
    have hS2 : ∑ i ∈ S2, (f i).val * D ^ i.val = mid * D ^ off := by
      dsimp only [mid]
      rw [Finset.sum_mul]
      refine Finset.sum_bij (fun i hi => ⟨i.val - off, by
          have := (Finset.mem_filter.mp hi).2; omega⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun i₁ h1 i₂ h2 heq => by
          have := (Finset.mem_filter.mp h1).2
          have := (Finset.mem_filter.mp h2).2
          have hv := congrArg Fin.val heq
          dsimp only at hv
          exact Fin.ext (by omega))
        (fun j _ => ⟨⟨off + j.val, Nat.lt_of_lt_of_le (Nat.add_lt_add_left j.isLt off) hoff⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; have := j.isLt; omega⟩,
          Fin.ext (by simp)⟩)
        (fun i hi => by
          have h2 := (Finset.mem_filter.mp hi).2
          have hfin : (⟨off + (i.val - off), Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by omega : i.val - off < len) off) hoff⟩ : Fin m) = i :=
            Fin.ext (by dsimp only; omega)
          rw [hfin, mul_assoc, ← pow_add, Nat.sub_add_cancel h2.1])
    have hS3 : ∑ i ∈ S3, (f i).val * D ^ i.val =
        (∑ i ∈ S3, (f i).val * D ^ (i.val - (off + len))) * D ^ len * D ^ off := by
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun i hi => ?_)
      have h3 := (Finset.mem_filter.mp hi).2
      have hexp : i.val = (i.val - (off + len)) + len + off := by omega
      conv_lhs => rw [hexp, pow_add, pow_add]
      ring
    have hpart : ∑ i : Fin m, (f i).val * D ^ i.val =
        (∑ i ∈ S1, (f i).val * D ^ i.val) + (∑ i ∈ S2, (f i).val * D ^ i.val) + (∑ i ∈ S3, (f i).val * D ^ i.val) := by
      have hunion : Finset.univ = (S1 ∪ S2) ∪ S3 := by
        ext i; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, S1, S2, S3, true_iff]; omega
      have hd12 : Disjoint S1 S2 := Finset.disjoint_left.mpr (fun i h1 h2 => by
        simp only [Finset.mem_filter, S1, S2] at h1 h2; omega)
      have hd123 : Disjoint (S1 ∪ S2) S3 := Finset.disjoint_left.mpr (fun i h12 h3 => by
        simp only [Finset.mem_union, Finset.mem_filter, S1, S2, S3] at h12 h3; omega)
      rw [hunion, Finset.sum_union hd123, Finset.sum_union hd12]
    rw [ha_eq, hpart, hS2, hS3, finFunctionFinEquiv_apply]
    set lo := ∑ i ∈ S1, (f i).val * D ^ i.val
    set hi := ∑ i ∈ S3, (f i).val * D ^ (i.val - (off + len))
    have hrew : lo + mid * D ^ off + hi * D ^ len * D ^ off = lo + (mid + hi * D ^ len) * D ^ off := by ring
    rw [hrew, Nat.add_mul_div_right _ _ (Nat.pow_pos hD), Nat.div_eq_of_lt hlo_lt, zero_add,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hmid_lt]
  have hout_iff : ∀ (a b : Fin (D ^ m)),
      (a.val % D ^ off = b.val % D ^ off ∧ a.val / D ^ (off + len) = b.val / D ^ (off + len)) ↔
      (∀ k : Fin m, (k.val < off ∨ off + len ≤ k.val) →
        finFunctionFinEquiv.symm a k = finFunctionFinEquiv.symm b k) := by
    intro a b
    have hmod_div : ∀ (x : Fin (D ^ m)) (k : Fin m), k.val < off →
        ((x.val % D ^ off) / D ^ k.val) % D = (x.val / D ^ k.val) % D := by
      intro x k hk
      have hdiv : D ^ (k.val + 1) ∣ D ^ off := pow_dvd_pow D (by omega)
      have hmod1 : (x.val % D ^ off) % D ^ (k.val + 1) = x.val % D ^ (k.val + 1) :=
        Nat.mod_mod_of_dvd x.val hdiv
      have hstep : ∀ y : ℕ, (y / D ^ k.val) % D = (y % D ^ (k.val + 1)) / D ^ k.val := by
        intro y
        rw [pow_succ, Nat.mod_mul_right_div_self]
      rw [hstep, hstep, hmod1]
    have hhi_div : ∀ (x : Fin (D ^ m)) (k : Fin m), off + len ≤ k.val →
        ((x.val / D ^ (off + len)) / D ^ (k.val - (off + len))) % D = (x.val / D ^ k.val) % D := by
      intro x k hk
      rw [Nat.div_div_eq_div_mul, ← pow_add, Nat.add_sub_cancel' hk]
    constructor
    · rintro ⟨h1, h2⟩ k hk
      apply Fin.ext
      rw [finFunctionFinEquiv_symm_val, finFunctionFinEquiv_symm_val]
      rcases hk with hlt | hge
      · rw [← hmod_div a k hlt, ← hmod_div b k hlt, h1]
      · rw [← hhi_div a k hge, ← hhi_div b k hge, h2]
    · intro hall
      -- Express `x % D^off` and `x / D^(off+len)` directly from digits!
      have hsplit_all : ∀ (x : Fin (D ^ m)),
          x.val % D ^ off = ∑ i ∈ Finset.univ.filter (fun i : Fin m => i.val < off), (finFunctionFinEquiv.symm x i).val * D ^ i.val ∧
          x.val / D ^ (off + len) = ∑ i ∈ Finset.univ.filter (fun i : Fin m => off + len ≤ i.val), (finFunctionFinEquiv.symm x i).val * D ^ (i.val - (off + len)) := by
        intro x
        set f := finFunctionFinEquiv.symm x
        have hx_eq : x.val = ∑ i : Fin m, (f i).val * D ^ i.val := by
          rw [← finFunctionFinEquiv_apply f]; simp [f]
        have hlt_gen : ∀ (k : ℕ), k ≤ m →
            ∑ i ∈ Finset.univ.filter (fun i : Fin m => i.val < k), (f i).val * D ^ i.val < D ^ k := by
          intro k; induction k with
          | zero => intro _; simp
          | succ k' ih =>
            intro hk'
            let S' := Finset.univ.filter (fun i : Fin m => i.val < k')
            let kk : Fin m := ⟨k', by omega⟩
            have hS : Finset.univ.filter (fun i : Fin m => i.val < k' + 1) = insert kk S' := by
              ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, S', kk, Fin.ext_iff]; omega
            rw [hS, Finset.sum_insert (by simp [S', kk])]
            calc (f kk).val * D ^ k' + ∑ i ∈ S', (f i).val * D ^ i.val
                < (f kk).val * D ^ k' + D ^ k' := Nat.add_lt_add_left (ih (by omega)) _
              _ = ((f kk).val + 1) * D ^ k' := by ring
              _ ≤ D * D ^ k' := Nat.mul_le_mul_right _ (f kk).isLt
              _ = D ^ (k' + 1) := by rw [pow_succ']
        constructor
        · let L := Finset.univ.filter (fun i : Fin m => i.val < off)
          let R := Finset.univ.filter (fun i : Fin m => off ≤ i.val)
          have hu : Finset.univ = L ∪ R := by ext i; simp [L, R]; omega
          have hd : Disjoint L R := Finset.disjoint_left.mpr (fun i h1 h2 => by simp [L, R] at h1 h2; omega)
          have hR : ∑ i ∈ R, (f i).val * D ^ i.val = (∑ i ∈ R, (f i).val * D ^ (i.val - off)) * D ^ off := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl (fun i hi => ?_)
            have hge := (Finset.mem_filter.mp hi).2
            rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hge]
          conv_lhs => rw [hx_eq, hu, Finset.sum_union hd, hR]
          rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (hlt_gen off (by omega))]
        · let L := Finset.univ.filter (fun i : Fin m => i.val < off + len)
          let R := Finset.univ.filter (fun i : Fin m => off + len ≤ i.val)
          have hu : Finset.univ = L ∪ R := by ext i; simp [L, R]; omega
          have hd : Disjoint L R := Finset.disjoint_left.mpr (fun i h1 h2 => by simp [L, R] at h1 h2; omega)
          have hR : ∑ i ∈ R, (f i).val * D ^ i.val = (∑ i ∈ R, (f i).val * D ^ (i.val - (off + len))) * D ^ (off + len) := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl (fun i hi => ?_)
            have hge := (Finset.mem_filter.mp hi).2
            rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hge]
          conv_lhs => rw [hx_eq, hu, Finset.sum_union hd, hR]
          rw [Nat.add_mul_div_right _ _ (Nat.pow_pos hD),
            Nat.div_eq_of_lt (hlt_gen (off + len) hoff), zero_add]
      obtain ⟨ha1, ha2⟩ := hsplit_all a
      obtain ⟨hb1, hb2⟩ := hsplit_all b
      constructor
      · rw [ha1, hb1]
        refine Finset.sum_congr rfl (fun i hi => ?_)
        rw [hall i (Or.inl (Finset.mem_filter.mp hi).2)]
      · rw [ha2, hb2]
        refine Finset.sum_congr rfl (fun i hi => ?_)
        rw [hall i (Or.inr (Finset.mem_filter.mp hi).2)]
  ext a b
  rw [matEmbedSub, evalMat_flatGrid, matEmbedSubEntry]
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, embedSubinterval]
  by_cases hout : ∀ k : Fin m, (k.val < off ∨ off + len ≤ k.val) →
      finFunctionFinEquiv.symm a k = finFunctionFinEquiv.symm b k
  · obtain ⟨h1, h2⟩ := (hout_iff a b).mpr hout
    rw [if_pos (by simp [h1, h2]), if_pos hout]
    have hget := congrFun (congrFun hM (finFunctionFinEquiv (fun j : Fin len =>
      finFunctionFinEquiv.symm a ⟨off + j.val, Nat.lt_of_lt_of_le (Nat.add_lt_add_left j.isLt off) hoff⟩)))
      (finFunctionFinEquiv (fun j : Fin len =>
        finFunctionFinEquiv.symm b ⟨off + j.val, Nat.lt_of_lt_of_le (Nat.add_lt_add_left j.isLt off) hoff⟩))
    simp only [evalMat, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply] at hget
    rw [hsub_val a, hsub_val b]
    exact hget
  · have hnot : ¬ (decide (a.val % D ^ off = b.val % D ^ off) &&
        decide (a.val / D ^ (off + len) = b.val / D ^ (off + len))) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact mt (hout_iff a b).mp hout
    rw [if_neg hnot, if_neg hout, evalPkCx_pkZero]

theorem evalMat_windowOpMatCode (env : ℕ → ℝ) {D m : ℕ} (hD : 0 < D) (hm : 2 ≤ m)
    (jMat : MatCode) (jOp : LocalObs D 2)
    (hj : evalMat env (D * D) jMat =
      Matrix.reindex (finFunctionFinEquiv.trans (finCongr (sq D)))
        (finFunctionFinEquiv.trans (finCongr (sq D))) jOp) :
    evalMat env (D ^ m) (windowOpMatCode D m jMat) =
      Matrix.reindex finFunctionFinEquiv finFunctionFinEquiv (windowOp hD m hm jOp) := by
  have hsq : D ^ 2 = D * D := sq D
  have hj2 : evalMat env (D ^ 2) jMat = Matrix.reindex finFunctionFinEquiv finFunctionFinEquiv jOp := by
    ext a b
    have h := congrFun (congrFun hj (Fin.cast hsq a)) (Fin.cast hsq b)
    simpa [evalMat, matGet, hsq, Matrix.reindex_apply, Matrix.submatrix_apply] using h
  have hL : evalMat env (D ^ 1) (leftCompressMatCode D jMat) =
      Matrix.reindex finFunctionFinEquiv finFunctionFinEquiv (leftVacuumCompress hD jOp) := by
    ext a b
    have ha1 : a.val < D := by simpa [pow_one] using a.isLt
    have hb1 : b.val < D := by simpa [pow_one] using b.isLt
    have h1 : evalMat env (D ^ 1) (leftCompressMatCode D jMat) a b =
        evalPkCx env (matGet (D * D) jMat (a.val * D) (b.val * D)) := by
      simpa [evalMat, matGet, pow_one, leftCompressMatCode] using
        congrArg (evalPkCx env) (flatGrid_getD D (fun x y => matGet (D * D) jMat (x * D) (y * D)) pkZero ha1 hb1)
    rw [h1]
    have ha2 : a.val * D < D * D := Nat.mul_lt_mul_of_pos_right ha1 hD
    have hb2 : b.val * D < D * D := Nat.mul_lt_mul_of_pos_right hb1 hD
    have hget := congrFun (congrFun hj ⟨a.val * D, ha2⟩) ⟨b.val * D, hb2⟩
    simp only [evalMat, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_trans_apply,
      leftVacuumCompress] at hget ⊢
    rw [hget]
    have harg : ∀ (x : Fin (D ^ 1)) (hx1 : x.val < D) (hx2 : x.val * D < D * D),
        finFunctionFinEquiv.symm ((finCongr (sq D)).symm ⟨x.val * D, hx2⟩) =
          fun i : Fin 2 => if i = 0 then ⟨0, hD⟩ else finFunctionFinEquiv.symm x 0 := by
      intro x hx1 hx2
      funext i; fin_cases i
      · apply Fin.ext
        change (finFunctionFinEquiv.symm (⟨x.val * D, _⟩ : Fin (D ^ 2)) 0).val = 0
        rw [finFunctionFinEquiv_symm_two_0]; simp
      · apply Fin.ext
        change (finFunctionFinEquiv.symm (⟨x.val * D, _⟩ : Fin (D ^ 2)) 1).val = (finFunctionFinEquiv.symm x 0).val
        rw [finFunctionFinEquiv_symm_two_1, Nat.mul_div_cancel _ hD, finFunctionFinEquiv_symm_val]
        simp [Nat.mod_eq_of_lt hx1]
    rw [harg a ha1 ha2, harg b hb1 hb2]
    rfl
  have hR : evalMat env (D ^ 1) (rightCompressMatCode D jMat) =
      Matrix.reindex finFunctionFinEquiv finFunctionFinEquiv (rightVacuumCompress hD jOp) := by
    ext a b
    have ha1 : a.val < D := by simpa [pow_one] using a.isLt
    have hb1 : b.val < D := by simpa [pow_one] using b.isLt
    have h1 : evalMat env (D ^ 1) (rightCompressMatCode D jMat) a b =
        evalPkCx env (matGet (D * D) jMat a.val b.val) := by
      simpa [evalMat, matGet, pow_one, rightCompressMatCode] using
        congrArg (evalPkCx env) (flatGrid_getD D (fun x y => matGet (D * D) jMat x y) pkZero ha1 hb1)
    rw [h1]
    have ha2 : a.val < D * D := lt_of_lt_of_le ha1 (Nat.le_mul_of_pos_right D hD)
    have hb2 : b.val < D * D := lt_of_lt_of_le hb1 (Nat.le_mul_of_pos_right D hD)
    have hget := congrFun (congrFun hj ⟨a.val, ha2⟩) ⟨b.val, hb2⟩
    simp only [evalMat, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_trans_apply,
      rightVacuumCompress] at hget ⊢
    rw [hget]
    have harg : ∀ (x : Fin (D ^ 1)) (hx1 : x.val < D) (hx2 : x.val < D * D),
        finFunctionFinEquiv.symm ((finCongr (sq D)).symm ⟨x.val, hx2⟩) =
          fun i : Fin 2 => if i = 0 then finFunctionFinEquiv.symm x 0 else ⟨0, hD⟩ := by
      intro x hx1 hx2
      funext i; fin_cases i
      · apply Fin.ext
        change (finFunctionFinEquiv.symm (⟨x.val, _⟩ : Fin (D ^ 2)) 0).val = (finFunctionFinEquiv.symm x 0).val
        rw [finFunctionFinEquiv_symm_two_0, finFunctionFinEquiv_symm_val]
        simp [Nat.mod_eq_of_lt hx1]
      · apply Fin.ext
        change (finFunctionFinEquiv.symm (⟨x.val, _⟩ : Fin (D ^ 2)) 1).val = 0
        rw [finFunctionFinEquiv_symm_two_1]
        exact Nat.div_eq_of_lt hx1
    rw [harg a ha1 ha2, harg b hb1 hb2]
    rfl
  have hMid : ∀ (k : ℕ) (hk : k ≤ m - 1),
      evalMat env (D ^ m) ((List.range k).foldl (fun acc i =>
        matAdd (D ^ m) acc (matEmbedSub D m i 2 jMat)) (List.replicate (D ^ m * D ^ m) pkZero)) =
      Matrix.reindex finFunctionFinEquiv finFunctionFinEquiv
        (∑ i : Fin k, embedSubinterval i.val (by have := i.isLt; omega : i.val + 2 ≤ m) jOp) := by
    intro k
    induction k with
    | zero => intro _; simp [evalMat_replicate_zero, Matrix.reindex_apply]
    | succ k' ih =>
      intro hk
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
        evalMat_matAdd, ih (by omega),
        evalMat_matEmbedSub env hD (by omega : k' + 2 ≤ m) jMat jOp hj2, Fin.sum_univ_castSucc]
      ext a b
      simp [Matrix.reindex_apply, Matrix.submatrix_apply]
  unfold windowOpMatCode windowOp
  rw [evalMat_matAdd, evalMat_matAdd,
    evalMat_matEmbedSub env hD (Nat.le_trans (Nat.le_succ 1) hm) _ _ hL,
    hMid (m - 1) le_rfl,
    evalMat_matEmbedSub env hD (window_right_bound hm) _ _ hR]
  ext a b
  simp only [Matrix.add_apply, Matrix.reindex_apply, Matrix.submatrix_apply]

theorem defectCountAt_eq {D m : ℕ} (hD : 0 < D) (a : Fin (D ^ m)) :
    defectCountAt D m a.val =
      (Finset.univ.filter (fun i : Fin m => finFunctionFinEquiv.symm a i ≠ ⟨0, hD⟩)).card := by
  unfold defectCountAt
  rw [natListSum_eq, list_map_range_sum]
  rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  have hdig := finFunctionFinEquiv_symm_val a i
  by_cases h0 : finFunctionFinEquiv.symm a i = ⟨0, hD⟩
  · have hv : (a.val / D ^ i.val) % D = 0 := by rw [← hdig, h0]
    rw [if_pos hv, if_neg (not_not.mpr h0)]
  · have hv : (a.val / D ^ i.val) % D ≠ 0 := fun h => h0 (Fin.ext (by rw [hdig, h]))
    rw [if_neg hv, if_pos h0]

theorem evalMat_scaledWindowDiffMatCode (env : ℕ → ℝ) (k dep : ℕ)
    (hd : 2 ≤ lD k) (hb : 1 ≤ lB k) (hm : 2 ≤ lM k)
    (hcopM : Nat.Coprime (posRatNum (lPM k)) (posRatDen (lPM k)))
    (hcopK : Nat.Coprime (posRatNum (lPK k)) (posRatDen (lPK k)))
    (hcopG : Nat.Coprime (posRatNum (lPG k)) (posRatDen (lPG k))) :
    let hD : 0 < lBlockD k := block_dim_pos hd
    let pHat : LocalObs (lD k) (lR k) := fun σ τ =>
      evalCx env (cxVarAt dep (lTotalU k) ((finFunctionFinEquiv σ).val * lD k ^ lR k + (finFunctionFinEquiv τ).val))
    let aOp := computedEdgeOf (period := lPeriod k) hd hb (lLayers k) (envGateMat env (lD k * lD k) dep (lLayers k)) pHat
    let jOp := vacuumFreeEdge hD aOp
    let Mval : ℝ := ((posRatNum (lPM k) : ℚ) / (posRatDen (lPM k) : ℚ) : ℚ)
    let Kval : ℝ := ((posRatNum (lPK k) : ℚ) / (posRatDen (lPK k) : ℚ) : ℚ)
    let Gval : ℝ := ((posRatNum (lPG k) : ℚ) / (posRatDen (lPG k) : ℚ) : ℚ)
    evalMat env (lDm k) (scaledWindowDiffMatCode k dep) =
      Matrix.reindex finFunctionFinEquiv finFunctionFinEquiv
        (((lM k : ℝ) : ℂ) • (windowOp hD (lM k) hm jOp -
          (Gval : ℂ) • windowNonVacProj hD (lM k) -
          (((Kval + 2 * Mval / (lM k : ℝ)) : ℝ) : ℂ) • windowDefectOp hD (lM k))) := by
  intro hD pHat aOp jOp Mval Kval Gval
  have hEdge := evalMat_edgeMatCode env k dep hd hb
  have hEdge' : evalMat env (lBlockD k * lBlockD k) (edgeMatCode k dep) =
      Matrix.reindex (finFunctionFinEquiv.trans (finCongr (sq (lBlockD k))))
        (finFunctionFinEquiv.trans (finCongr (sq (lBlockD k)))) aOp :=
    evalMat_edgeMatCode env k dep hd hb
  have hShift := evalMat_shiftedEdgeMatCode env hD (edgeMatCode k dep) aOp hEdge'
  have hVac := evalMat_vacFreeEdgeMatCode env hD _ aOp hShift
  have hWin := evalMat_windowOpMatCode env hD hm _ jOp hVac
  have hm_ne : ((lM k : ℝ) : ℂ) ≠ 0 := by
    have : (0 : ℝ) < (lM k : ℝ) := Nat.cast_pos.mpr (by omega)
    exact Complex.ofReal_ne_zero.mpr (ne_of_gt this)
  have hdecM : (decodeRatCode (posRatCode (lPM k)) : ℝ) = Mval := by
    rw [decodeRatCode_posRatCode_of_coprime hcopM]
  have hdecK : (decodeRatCode (posRatCode (lPK k)) : ℝ) = Kval := by
    rw [decodeRatCode_posRatCode_of_coprime hcopK]
  have hdecG : (decodeRatCode (posRatCode (lPG k)) : ℝ) = Gval := by
    rw [decodeRatCode_posRatCode_of_coprime hcopG]
  have hdecNat : ∀ n : ℕ, (decodeRatCode (codeNatRat n) : ℝ) = (n : ℝ) := by
    intro n; rw [codeNatRat_eq, decodeRatCode_codeRat]; simp
  change evalMat env (lBlockD k ^ lM k) (scaledWindowDiffMatCode k dep) = _
  ext a b
  rw [scaledWindowDiffMatCode, show lDm k = lBlockD k ^ lM k from rfl, evalMat_flatGrid, scaledWindowDiffEntry]
  have hw_ab : evalPkCx env (matGet (lDm k) (windowOpMatCode (lBlockD k) (lM k)
      (vacFreeEdgeMatCode (lBlockD k) (shiftedEdgeMatCode (lBlockD k) (edgeMatCode k dep)))) a.val b.val) =
      windowOp hD (lM k) hm jOp (finFunctionFinEquiv.symm a) (finFunctionFinEquiv.symm b) := by
    have h := congrFun (congrFun hWin a) b
    simpa [evalMat, Matrix.reindex_apply, Matrix.submatrix_apply, lDm] using h
  have ha0_iff : (a.val = 0) ↔ (finFunctionFinEquiv.symm a = fun _ => ⟨0, hD⟩) := by
    constructor
    · intro h0
      funext i; apply Fin.ext; rw [finFunctionFinEquiv_symm_val, h0]; simp
    · intro hf
      have := congrArg (fun g => (finFunctionFinEquiv g).val) hf
      simpa [finFunctionFinEquiv_apply] using this
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
  simp only [windowNonVacProj, windowDefectOp]
  by_cases hab : a = b
  · subst hab
    rw [if_pos rfl, evalPkCx_pkSub, evalPkCx_pkScale, hw_ab]
    simp only [evalTerm_cConst, hdecNat, evalPkCx, upkCx, Nat.unpair_pair, evalCx,
      evalTerm_cAdd, evalTerm_cMul, evalTerm_cZero, hdecM, hdecK,
      defectCountAt_eq hD a, if_true, true_and]
    have hmR_ne : (lM k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    set w0 := windowOp hD (lM k) hm jOp (finFunctionFinEquiv.symm a) (finFunctionFinEquiv.symm a)
    set mR : ℝ := (lM k : ℝ)
    set cR : ℝ := ((Finset.univ.filter (fun i : Fin (lM k) => finFunctionFinEquiv.symm a i ≠ ⟨0, hD⟩)).card : ℝ)
    by_cases ha0 : a.val = 0
    · rw [if_pos ha0, if_neg (not_not.mpr (ha0_iff.mp ha0))]
      simp only [evalTerm_cZero, zero_add, mul_zero, sub_zero]
      apply Complex.ext
      · simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          Complex.natCast_re, Complex.natCast_im, zero_mul, mul_zero, sub_zero, Nat.cast_ofNat]
        field_simp [hmR_ne]; ring
      · simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.natCast_re, Complex.natCast_im, zero_mul, mul_zero, sub_zero, add_zero]
    · rw [if_neg ha0, if_pos (mt ha0_iff.mpr ha0)]
      simp only [evalTerm_cMul, evalTerm_cConst, hdecNat, hdecG, mul_one]
      apply Complex.ext
      · simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          Complex.natCast_re, Complex.natCast_im, zero_mul, mul_zero, sub_zero, Nat.cast_ofNat]
        field_simp [hmR_ne]; ring
      · simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.natCast_re, Complex.natCast_im, zero_mul, mul_zero, sub_zero, add_zero]
  · have hne : a.val ≠ b.val := fun h => hab (Fin.ext h)
    have hfne : finFunctionFinEquiv.symm a ≠ finFunctionFinEquiv.symm b := fun h =>
      hab (finFunctionFinEquiv.symm.injective h)
    rw [if_neg hne, evalPkCx_pkScale, hw_ab, if_neg (fun h => hfne h.1), if_neg hfne]
    simp only [evalTerm_cConst, hdecNat, mul_zero, sub_zero]

private theorem codeBoxTable_getD (d r : ℕ) (boxes : FiniteBoxTable d r) (i j : Fin (d ^ r)) :
    (codeBoxTable d r boxes).getD (i.val * d ^ r + j.val) (codeBox (RatComplexBox.ofInt 0)) =
      codeBox (boxes (finFunctionFinEquiv.symm i) (finFunctionFinEquiv.symm j)) := by
  have hmap : ∀ {α : Type} (n : ℕ) (d0 : α) (g : Fin n → α),
      (List.finRange n).map g = (List.range n).map (fun b => if hb : b < n then g ⟨b, hb⟩ else d0) := by
    intro α n d0 g
    refine List.ext_getElem (by simp) (fun k h1 h2 => ?_)
    have hk : k < n := by simpa using h1
    simp [hk]
  have hflat : ∀ {α β : Type} (L : List α) (f : α → List β), L.flatMap f = (L.map f).flatten := by
    intro α β L f; induction L with | nil => rfl | cons x xs ih => simp [ih]
  have hfr : ∀ {α : Type} (n : ℕ) (f : Fin n → List α),
      (List.finRange n).flatMap f = (List.range n).flatMap (fun a => if ha : a < n then f ⟨a, ha⟩ else []) := by
    intro α n f
    rw [hflat, hflat, hmap n [] f]
  have hcb : codeBoxTable d r boxes =
      flatGrid (d ^ r) (fun a b =>
        if ha : a < d ^ r then if hb : b < d ^ r then
          codeBox (boxes (finFunctionFinEquiv.symm ⟨a, ha⟩) (finFunctionFinEquiv.symm ⟨b, hb⟩))
        else 0 else 0) := by
    unfold codeBoxTable flatGrid flatRect
    rw [hfr]
    refine List.flatMap_congr (fun a ha => ?_)
    have halt : a < d ^ r := List.mem_range.mp ha
    rw [dif_pos halt, hmap (d ^ r) 0]
    refine List.map_congr_left (fun b _ => ?_)
    dsimp only
    rw [dif_pos halt]
  rw [hcb, flatGrid_getD (d ^ r) _ _ i.isLt j.isLt, dif_pos i.isLt, dif_pos j.isLt]

/-- Exact Tarski semantics of `cInBoxTable` on `codeBoxTable d r boxes`! -/
theorem holdsCode_cInBoxTable_codeBoxTable (d r dep off : ℕ) (boxes : FiniteBoxTable d r)
    (env : ℕ → ℝ) :
    let pHat : LocalObs d r := fun σ τ =>
      evalCx env (cxVarAt dep off ((finFunctionFinEquiv σ).val * d ^ r + (finFunctionFinEquiv τ).val))
    holdsCode env (cInBoxTable (d ^ r) dep off (codeBoxTable d r boxes)) ↔
      ∀ σ τ : Fin r → Fin d, (boxes σ τ).Mem (pHat σ τ) := by
  intro pHat
  unfold cInBoxTable
  rw [holdsCode_cAndList]
  simp only [List.mem_flatMap, List.mem_map, List.mem_range]
  constructor
  · intro hall σ τ
    let i := finFunctionFinEquiv σ
    let j := finFunctionFinEquiv τ
    have hf := hall _ ⟨i.val, i.isLt, j.val, j.isLt, rfl⟩
    rw [codeBoxTable_getD d r boxes i j] at hf
    have hi' : finFunctionFinEquiv.symm i = σ := Equiv.symm_apply_apply _ σ
    have hj' : finFunctionFinEquiv.symm j = τ := Equiv.symm_apply_apply _ τ
    rw [hi', hj'] at hf
    simp only [codeBox, Nat.unpair_pair, holdsCode_cAnd, holdsCode_cLe, evalTerm_cConst,
      decodeRatCode_codeRat] at hf
    exact ⟨hf.1.1, hf.1.2, hf.2.1, hf.2.2⟩
  · intro hall f ⟨i, hi, j, hj, hfeq⟩
    subst hfeq
    rw [codeBoxTable_getD d r boxes ⟨i, hi⟩ ⟨j, hj⟩]
    simp only [codeBox, Nat.unpair_pair, holdsCode_cAnd, holdsCode_cLe, evalTerm_cConst,
      decodeRatCode_codeRat]
    have hmem := hall (finFunctionFinEquiv.symm ⟨i, hi⟩) (finFunctionFinEquiv.symm ⟨j, hj⟩)
    simp only [RatComplexBox.Mem, pHat, evalCx, Equiv.apply_symm_apply] at hmem
    exact ⟨⟨hmem.1, hmem.2.1⟩, ⟨hmem.2.2.1, hmem.2.2.2⟩⟩

/-- Variable-offset bound: every gate's variable block fits strictly below `totalCircuitVars`. -/
theorem gateVarOffset_add_le (dDbl : ℕ) (ls : List (List (ℕ × ℕ))) {li gi : ℕ}
    (hli : li < ls.length) (hgi : gi < (ls.getD li []).length) :
    gateVarOffset dDbl ls li gi + gateNumVars dDbl ((ls.getD li []).getD gi (0, 0)) ≤
      totalCircuitVars dDbl ls := by
  have hsum_range : ∀ {α : Type} (L : List α) (d : α) (f : α → ℕ) (idx : ℕ), idx < L.length →
      natListSum ((List.range idx).map (fun i => f (L.getD i d))) + f (L.getD idx d) ≤
        natListSum (L.map f) := by
    intro α L d f idx hidx
    rw [natListSum_eq, natListSum_eq]
    induction L generalizing idx with
    | nil => simp at hidx
    | cons x xs ih =>
      cases idx with
      | zero => simp
      | succ k =>
        have hk : k < xs.length := by simpa using hidx
        have hrange : ((List.range (k + 1)).map (fun i => f ((x :: xs).getD i d))).sum =
            f x + ((List.range k).map (fun i => f (xs.getD i d))).sum := by
          rw [List.range_succ_eq_map, List.map_cons, List.map_map, List.sum_cons]
          simp [Function.comp_def]
        rw [hrange, List.map_cons, List.sum_cons]
        have hih := ih k hk
        simp only [List.getD_cons_succ]
        omega
  unfold gateVarOffset totalCircuitVars
  have h1 := hsum_range ls [] (layerNumVars dDbl) li hli
  have h2 := hsum_range (ls.getD li []) (0, 0) (gateNumVars dDbl) gi hgi
  change natListSum ((List.range gi).map (fun i => gateNumVars dDbl ((ls.getD li []).getD i (0, 0)))) +
      gateNumVars dDbl ((ls.getD li []).getD gi (0, 0)) ≤ layerNumVars dDbl (ls.getD li []) at h2
  omega

/-- Prepending variables leaves `envGateMat` invariant whenever `dep = lTotalU k` (all gate indices `< lTotalU k`). -/
theorem envGateMat_prepend {dDbl base n : ℕ} (ls : List (List (ℕ × ℕ)))
    (hbase : totalCircuitVars dDbl ls ≤ base) (v : Fin n → ℝ) (env : ℕ → ℝ)
    {li gi : ℕ} (hli : li < ls.length) (hgi : gi < (ls.getD li []).length) :
    envGateMat (prependVec v env) dDbl (base + n) ls li gi =
      envGateMat env dDbl base ls li gi := by
  ext σ τ
  unfold envGateMat
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
    matVar, evalMat_flatGrid, matVarEntry, evalPkCx_pkVarAt]
  have hle := gateVarOffset_add_le dDbl ls hli hgi
  have hidx : (finFunctionFinEquiv σ).val * dDbl ^ ((ls.getD li []).getD gi (0, 0)).2 +
      (finFunctionFinEquiv τ).val <
      dDbl ^ ((ls.getD li []).getD gi (0, 0)).2 * dDbl ^ ((ls.getD li []).getD gi (0, 0)).2 := by
    have h1 := (finFunctionFinEquiv σ).isLt
    have h2 := (finFunctionFinEquiv τ).isLt
    nlinarith
  have hlt : gateVarOffset dDbl ls li gi +
      (2 * ((finFunctionFinEquiv σ).val * dDbl ^ ((ls.getD li []).getD gi (0, 0)).2 +
        (finFunctionFinEquiv τ).val) + 1) < base := by
    unfold gateNumVars at hle
    omega
  exact evalCx_cxVarAt_outer hlt v env

/-! ### Part 7: Gate-vector bijection, Hermiticity, Compact-Sphere Openness & `canonicalEncodeLower_holds_iff` -/

private theorem layerValidBool_eq_true_iff (period : ℕ) (L : List (ℕ × ℕ)) :
    layerValidBool period L = true ↔
      (∀ g ∈ L, 1 ≤ g.2 ∧ g.1 < period ∧ g.2 ≤ period) ∧
      L.Pairwise (fun g₁ g₂ =>
        ∀ (a : Fin g₁.2) (b : Fin g₂.2), (g₁.1 + a.val) % period ≠ (g₂.1 + b.val) % period) := by
  unfold layerValidBool
  rw [Bool.and_eq_true, boolListAll_eq, boolListAll_eq, List.all_map, List.all_eq_true, List.all_eq_true]
  simp only [Function.comp_def, id_eq, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun g hg => by have := h1 g hg; exact ⟨this.1.1, this.1.2, this.2⟩, ?_⟩
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij a b
    have hmem : layerDisjEntry period L i j ∈ flatGrid L.length (layerDisjEntry period L) :=
      mem_flatGrid.mpr ⟨i, hi, j, hj, rfl⟩
    have hdisj := h2 _ hmem
    unfold layerDisjEntry at hdisj
    rw [Bool.or_eq_true, decide_eq_true_eq] at hdisj
    rcases hdisj with hle | hpair
    · omega
    · unfold gatePairDisjBool at hpair
      rw [boolListAll_eq, List.all_eq_true] at hpair
      have hgi : L.getD i (0, 0) = L[i] := list_getD_eq_getElem L (0, 0) hi
      have hgj : L.getD j (0, 0) = L[j] := list_getD_eq_getElem L (0, 0) hj
      have ha_lt : a.val < (L.getD i (0, 0)).2 := by rw [hgi]; exact a.isLt
      have hb_lt : b.val < (L.getD j (0, 0)).2 := by rw [hgj]; exact b.isLt
      have hm2 : decide (((L.getD i (0, 0)).1 + a.val) % period ≠ ((L.getD j (0, 0)).1 + b.val) % period) ∈
          flatRect (L.getD i (0, 0)).2 (L.getD j (0, 0)).2
            (fun x y => decide (((L.getD i (0, 0)).1 + x) % period ≠ ((L.getD j (0, 0)).1 + y) % period)) :=
        mem_flatRect.mpr ⟨a.val, ha_lt, b.val, hb_lt, rfl⟩
      have hv := hpair _ hm2
      simp only [id_eq, decide_eq_true_eq, hgi, hgj] at hv
      exact hv
  · rintro ⟨h1, h2⟩
    refine ⟨fun g hg => by have := h1 g hg; exact ⟨⟨this.1, this.2.1⟩, this.2.2⟩, ?_⟩
    intro b hb
    obtain ⟨i, hi, j, hj, rfl⟩ := mem_flatGrid.mp hb
    unfold layerDisjEntry
    rw [Bool.or_eq_true, decide_eq_true_eq]
    by_cases hle : j ≤ i
    · exact Or.inl hle
    · right
      have hij : i < j := by omega
      rw [List.pairwise_iff_getElem] at h2
      have hdisj := h2 i j hi hj hij
      have hgi : L.getD i (0, 0) = L[i] := list_getD_eq_getElem L (0, 0) hi
      have hgj : L.getD j (0, 0) = L[j] := list_getD_eq_getElem L (0, 0) hj
      unfold gatePairDisjBool
      rw [boolListAll_eq, List.all_eq_true]
      intro c hc
      obtain ⟨x, hx, y, hy, rfl⟩ := mem_flatRect.mp hc
      simp only [id_eq, decide_eq_true_eq, hgi, hgj] at hx hy ⊢
      exact hdisj ⟨x, hx⟩ ⟨y, hy⟩

private theorem posDef_reindex_iff {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (e : ι ≃ κ) (A : Matrix ι ι ℂ) :
    (Matrix.reindex e e A).PosDef ↔ A.PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec, Matrix.posDef_iff_dotProduct_mulVec]
  have hH : (Matrix.reindex e e A).IsHermitian ↔ A.IsHermitian := by
    constructor
    · intro h; ext i j
      have := congrFun (congrFun h.eq (e i)) (e j)
      simpa [Matrix.conjTranspose_apply, Matrix.reindex_apply, Matrix.submatrix_apply] using this
    · intro h; ext i j
      have := congrFun (congrFun h.eq (e.symm i)) (e.symm j)
      simpa [Matrix.conjTranspose_apply, Matrix.reindex_apply, Matrix.submatrix_apply] using this
  refine and_congr hH ?_
  have hquad : ∀ v : κ → ℂ,
      star v ⬝ᵥ (Matrix.reindex e e A *ᵥ v) = star (v ∘ e) ⬝ᵥ (A *ᵥ (v ∘ e)) := by
    intro v
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum,
      Matrix.reindex_apply, Matrix.submatrix_apply, Function.comp_apply]
    rw [← Equiv.sum_comp e]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [← Equiv.sum_comp e]
    refine Finset.sum_congr rfl (fun j _ => by simp)
  constructor
  · intro hall w hw
    have hne : w ∘ e.symm ≠ 0 := by
      intro h0; apply hw; funext i
      have := congrFun h0 (e i); simpa using this
    have h1 := hall hne
    rw [hquad (w ∘ e.symm)] at h1
    have hcomp : (w ∘ e.symm) ∘ e = w := by funext i; simp
    rwa [hcomp] at h1
  · intro hall v hv
    rw [hquad v]
    refine hall (fun h0 => hv ?_)
    funext k; have := congrFun h0 (e.symm k); simpa using this

private theorem isHermitian_doubledInteractionOf {d r : ℕ} {pHat : LocalObs d r}
    (hp : pHat.IsHermitian) : (doubledInteractionOf pHat).IsHermitian := by
  ext σ τ
  change star (doubledInteractionOf pHat τ σ) = doubledInteractionOf pHat σ τ
  unfold doubledInteractionOf
  simp only [star_add]
  congr 1
  · by_cases h : (fun j => (doubledSiteEquiv d (σ j)).2) = (fun j => (doubledSiteEquiv d (τ j)).2)
    · rw [if_pos h.symm, if_pos h]
      have := congrFun (congrFun hp.eq (fun j => (doubledSiteEquiv d (σ j)).1))
        (fun j => (doubledSiteEquiv d (τ j)).1)
      simpa [Matrix.conjTranspose_apply] using this
    · rw [if_neg (Ne.symm h), if_neg h, star_zero]
  · by_cases h : (fun j => (doubledSiteEquiv d (σ j)).1) = (fun j => (doubledSiteEquiv d (τ j)).1)
    · rw [if_pos h.symm, if_pos h, star_star]
      have := congrFun (congrFun hp.eq (fun j => (doubledSiteEquiv d (τ j)).2))
        (fun j => (doubledSiteEquiv d (σ j)).2)
      simpa [Matrix.conjTranspose_apply] using this.symm
    · rw [if_neg (Ne.symm h), if_neg h, star_zero]

private theorem isHermitian_computedEdgeOf {d r period b : ℕ} (hd : 2 ≤ d) (hb : 1 ≤ b)
    (ls : List (List (ℕ × ℕ)))
    (gateU : ∀ (li gi : ℕ), LocalObs (d * d) ((ls.getD li []).getD gi (0, 0)).2)
    {pHat : LocalObs d r} (hp : pHat.IsHermitian) :
    (computedEdgeOf (period := period) hd hb ls gateU pHat).IsHermitian := by
  have h3b : 0 < 3 * b := Nat.mul_pos (Nat.succ_pos 2) (Nat.lt_of_lt_of_le Nat.zero_lt_one hb)
  let U := circuitUnitaryOf (period := period) h3b ls gateU
  let raw3b : LocalObs (d * d) (3 * b) :=
    ∑ x : Fin b, U * embedOnRing h3b ⟨(layersMargin ls + x.val) % (3 * b), Nat.mod_lt _ h3b⟩ (doubledInteractionOf pHat) * Uᴴ
  have hraw3b : raw3b.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    have ht := embedOnRing_isHermitian h3b ⟨(layersMargin ls + x.val) % (3 * b), Nat.mod_lt _ h3b⟩
      (isHermitian_doubledInteractionOf hp)
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      ht.eq, Matrix.mul_assoc]
  have hdDbl : 0 < d * d := Nat.mul_pos (by omega) (by omega)
  have hD : 0 < (d * d) ^ b := block_dim_pos hd
  let pad (s : Fin 2 → Fin ((d * d) ^ b)) : Fin (3 * b) → Fin (d * d) :=
    fun j => if hj : j.val < 2 * b then blockedConfigEquiv (d * d) b 2 s ⟨j.val, hj⟩ else ⟨0, hdDbl⟩
  ext σ τ
  change star (computedEdgeOf (period := period) hd hb ls gateU pHat τ σ) =
    computedEdgeOf (period := period) hd hb ls gateU pHat σ τ
  rw [computedEdgeOf_apply, computedEdgeOf_apply]
  by_cases h : σ = τ
  · subst h
    rw [if_pos rfl, star_sub]
    have h1 := congrFun (congrFun hraw3b.eq (pad σ)) (pad σ)
    have h0 := congrFun (congrFun hraw3b.eq (pad (fun _ => ⟨0, hD⟩))) (pad (fun _ => ⟨0, hD⟩))
    simp only [Matrix.conjTranspose_apply] at h1 h0
    exact congrArg₂ (· - ·) h1 h0
  · rw [if_neg (Ne.symm h), if_neg h]
    have h1 := congrFun (congrFun hraw3b.eq (pad σ)) (pad τ)
    simpa [Matrix.conjTranspose_apply] using h1

private theorem isHermitian_shiftedEdge {D : ℕ} (hD : 0 < D) {a : LocalObs D 2}
    (ha : a.IsHermitian) : (shiftedEdge hD a).IsHermitian := by
  have hDu : (vacColOp hD (creationLeft hD a)).IsHermitian := by
    ext σ τ
    change star (vacColOp hD (creationLeft hD a) τ σ) = vacColOp hD (creationLeft hD a) σ τ
    unfold vacColOp
    by_cases h1 : σ 0 = ⟨0, hD⟩ <;> by_cases h2 : τ 0 = ⟨0, hD⟩ <;> simp [h1, h2, add_comm]
  have hL : (leftBlockOp (vacColOp hD (creationLeft hD a))).IsHermitian := by
    ext σ τ
    simp only [Matrix.conjTranspose_apply, leftBlockOp]
    by_cases h : σ 1 = τ 1
    · rw [if_pos h.symm, if_pos h]
      have := congrFun (congrFun hDu.eq (fun _ => σ 0)) (fun _ => τ 0)
      simpa [Matrix.conjTranspose_apply] using this
    · rw [if_neg (Ne.symm h), if_neg h, star_zero]
  have hR : (rightBlockOp (vacColOp hD (creationLeft hD a))).IsHermitian := by
    ext σ τ
    simp only [Matrix.conjTranspose_apply, rightBlockOp]
    by_cases h : σ 0 = τ 0
    · rw [if_pos h.symm, if_pos h]
      have := congrFun (congrFun hDu.eq (fun _ => σ 1)) (fun _ => τ 1)
      simpa [Matrix.conjTranspose_apply] using this
    · rw [if_neg (Ne.symm h), if_neg h, star_zero]
  unfold shiftedEdge
  rw [Matrix.IsHermitian, Matrix.conjTranspose_add, Matrix.conjTranspose_sub, ha.eq, hL.eq, hR.eq]

private theorem isHermitian_vacuumFreeEdge {D : ℕ} (hD : 0 < D) {a : LocalObs D 2}
    (ha : a.IsHermitian) : (vacuumFreeEdge hD a).IsHermitian := by
  have hs := isHermitian_shiftedEdge hD ha
  have hvp : (vacPerturb hD a).IsHermitian := by
    ext σ τ
    change star (vacPerturb hD a τ σ) = vacPerturb hD a σ τ
    unfold vacPerturb
    by_cases h1 : σ = fun _ => ⟨0, hD⟩ <;> by_cases h2 : τ = fun _ => ⟨0, hD⟩ <;> simp [h1, h2, add_comm]
  unfold vacuumFreeEdge
  rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, hs.eq, hvp.eq]

/-- **Compact-unit-sphere openness** for strict positivity of a continuous Hermitian quadratic form
restricted to a closed positively-homogeneous cone `P` (handles `M I ± j > 0` AND `W_m(j) > ...` on `ψ 0 = 0`)! -/
private theorem isOpen_forall_quad_pos {α ι : Type*} [TopologicalSpace α] [Fintype ι]
    (A : α → Matrix ι ι ℂ) (hA : ∀ i j, Continuous (fun x => A x i j))
    (P : (ι → ℂ) → Prop) (hP_closed : IsClosed {v : ι → ℂ | P v})
    (hP_scale : ∀ (c : ℝ), 0 < c → ∀ v, P v → P ((c : ℂ) • v)) :
    IsOpen {x : α | ∀ v : ι → ℂ, v ≠ 0 → P v → 0 < (star v ⬝ᵥ (A x *ᵥ v)).re} := by
  let K : Set (ι → ℂ) := {v | P v ∧ ∑ i : ι, ‖v i‖ ^ 2 = 1}
  have hK_closed : IsClosed K :=
    hP_closed.inter (isClosed_eq
      (continuous_finset_sum _ (fun i _ => (continuous_norm.comp (continuous_apply i)).pow 2))
      continuous_const)
  have hK_sub : K ⊆ Metric.closedBall (0 : ι → ℂ) 1 := by
    intro v hv
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    have hle : ‖v i‖ ^ 2 ≤ 1 := by
      calc ‖v i‖ ^ 2 ≤ ∑ j : ι, ‖v j‖ ^ 2 :=
            Finset.single_le_sum (f := fun j => ‖v j‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
        _ = 1 := hv.2
    nlinarith [norm_nonneg (v i)]
  have hK_compact : IsCompact K :=
    (isCompact_closedBall (0 : ι → ℂ) 1).of_isClosed_subset hK_closed hK_sub
  let qFun : α × (ι → ℂ) → ℝ := fun p => (star p.2 ⬝ᵥ (A p.1 *ᵥ p.2)).re
  have hq_cont : Continuous qFun := by
    have hcx : Continuous (fun p : α × (ι → ℂ) => star p.2 ⬝ᵥ (A p.1 *ᵥ p.2)) := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
      refine continuous_finset_sum _ (fun i _ => continuous_finset_sum _ (fun j _ => ?_))
      exact (continuous_star.comp ((continuous_apply i).comp continuous_snd)).mul
        (((hA i j).comp continuous_fst).mul ((continuous_apply j).comp continuous_snd))
    exact Complex.continuous_re.comp hcx
  rw [isOpen_iff_mem_nhds]
  intro x₀ hx₀
  have hpos_K : ∀ v ∈ K, 0 < qFun (x₀, v) := by
    intro v hv
    have hv_ne : v ≠ 0 := by
      intro h0; have : ∑ i : ι, ‖v i‖ ^ 2 = 0 := by simp [h0]
      linarith [hv.2]
    exact hx₀ v hv_ne hv.1
  have hnhds : ∀ v ∈ K, ∃ U ∈ nhds x₀, ∃ V ∈ nhds v, ∀ x ∈ U, ∀ w ∈ V, 0 < qFun (x, w) := by
    intro v hv
    have hmem : qFun ⁻¹' Set.Ioi 0 ∈ nhds (x₀, v) :=
      hq_cont.continuousAt.preimage_mem_nhds (Ioi_mem_nhds (hpos_K v hv))
    rw [nhds_prod_eq, Filter.mem_prod_iff] at hmem
    obtain ⟨U, hU, V, hV, hUV⟩ := hmem
    exact ⟨U, hU, V, hV, fun x hx w hw => hUV ⟨hx, hw⟩⟩
  choose U hU V hV hUV using hnhds
  have hK_cov : K ⊆ ⋃ v : K, interior (V v.1 v.2) :=
    fun v hv => Set.mem_iUnion.mpr ⟨⟨v, hv⟩, mem_interior_iff_mem_nhds.mpr (hV v hv)⟩
  obtain ⟨t, ht_sub⟩ := hK_compact.elim_finite_subcover (fun v : K => interior (V v.1 v.2))
    (fun _ => isOpen_interior) hK_cov
  let U0 : Set α := ⋂ v ∈ t, U v.1 v.2
  have hU0_mem : U0 ∈ nhds x₀ := by
    rw [Filter.biInter_finset_mem]
    intro v _
    exact hU v.1 v.2
  refine Filter.mem_of_superset hU0_mem (fun x hx v hv_ne hvP => ?_)
  set s : ℝ := Real.sqrt (∑ i : ι, ‖v i‖ ^ 2)
  have hsum_pos : 0 < ∑ i : ι, ‖v i‖ ^ 2 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hv_ne
    exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨i, Finset.mem_univ i, sq_pos_of_pos (norm_pos_iff.mpr hi)⟩
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hsum_pos
  let w : ι → ℂ := ((s⁻¹ : ℝ) : ℂ) • v
  have hwK : w ∈ K := by
    refine ⟨hP_scale s⁻¹ (inv_pos.mpr hs_pos) v hvP, ?_⟩
    have hnorm : ∀ i, ‖w i‖ ^ 2 = (s ^ 2)⁻¹ * ‖v i‖ ^ 2 := by
      intro i
      simp only [w, Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hs_pos)]
      ring
    simp_rw [hnorm, ← Finset.mul_sum]
    have hsq : s ^ 2 = ∑ i : ι, ‖v i‖ ^ 2 := Real.sq_sqrt (le_of_lt hsum_pos)
    rw [hsq, inv_mul_cancel₀ (ne_of_gt hsum_pos)]
  have hw_cov := ht_sub hwK
  simp only [Set.mem_iUnion] at hw_cov
  obtain ⟨u, hu_t, hwu⟩ := hw_cov
  have hq_w : 0 < qFun (x, w) :=
    hUV u.1 u.2 x (Set.mem_iInter₂.mp hx u hu_t) w (interior_subset hwu)
  have hscale : qFun (x, w) = (s⁻¹) ^ 2 * qFun (x, v) := by
    dsimp only [qFun, w]
    have hcx : star (((s⁻¹ : ℝ) : ℂ) • v) ⬝ᵥ (A x *ᵥ (((s⁻¹ : ℝ) : ℂ) • v)) =
        (((s⁻¹ : ℝ) ^ 2 : ℝ) : ℂ) * (star v ⬝ᵥ (A x *ᵥ v)) := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Pi.smul_apply, smul_eq_mul,
        star_mul, Complex.star_def, Complex.conj_ofReal, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
      push_cast; ring
    rw [hcx, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rw [hscale] at hq_w
  exact pos_of_mul_pos_right hq_w (sq_nonneg _)

/-- Entrywise continuity of `computedEdgeOf`, `shiftedEdge`, `vacuumFreeEdge`, `windowOp`,
and openness of the strict Section 5 certificate inequalities in `(vU, pHat)`! -/
private theorem strict_cert_ineqs_open {d r period b m : ℕ}
    (hd : 2 ≤ d) (hb : 1 ≤ b) (hm : 2 ≤ m)
    (ls : List (List (ℕ × ℕ))) (M ε kVal gVal : ℝ) :
    let hD : 0 < (d * d) ^ b := block_dim_pos hd
    let P := (Fin (totalCircuitVars (d * d) ls) → ℝ) × ((Fin r → Fin d) → (Fin r → Fin d) → ℂ)
    IsOpen {x : P |
      let gateU := envGateMat (prependVec x.1 (fun _ => 0)) (d * d) (totalCircuitVars (d * d) ls) ls
      let aOp := computedEdgeOf (period := period) hd hb ls gateU (Matrix.of x.2)
      let jOp := vacuumFreeEdge hD aOp
      let zVec := residualVacVec hD aOp
      let diff := windowOp hD m hm jOp - (gVal : ℂ) • windowNonVacProj hD m -
        (((kVal + 2 * M / (m : ℝ)) : ℝ) : ℂ) • windowDefectOp hD m
      (∀ v : (Fin 2 → Fin ((d * d) ^ b)) → ℂ, v ≠ 0 →
        0 < (star v ⬝ᵥ (((M : ℂ) • 1 - jOp) *ᵥ v)).re) ∧
      (∀ v : (Fin 2 → Fin ((d * d) ^ b)) → ℂ, v ≠ 0 →
        0 < (star v ⬝ᵥ (((M : ℂ) • 1 + jOp) *ᵥ v)).re) ∧
      (∑ σ : Fin 2 → Fin ((d * d) ^ b), ‖zVec σ‖ ^ 2 < ε ^ 2) ∧
      (∀ ψ : (Fin m → Fin ((d * d) ^ b)) → ℂ, ψ ≠ 0 → ψ (fun _ => ⟨0, hD⟩) = 0 →
        0 < (star ψ ⬝ᵥ (diff *ᵥ ψ)).re)} := by
  intro hD P
  have h3b : 0 < 3 * b := Nat.mul_pos (Nat.succ_pos 2) (Nat.lt_of_lt_of_le Nat.zero_lt_one hb)
  -- Helper: matrix product of entrywise-continuous families is entrywise-continuous.
  have hcont_mul : ∀ {ι : Type} [Fintype ι] {A B : P → Matrix ι ι ℂ},
      (∀ σ τ, Continuous (fun x => A x σ τ)) → (∀ σ τ, Continuous (fun x => B x σ τ)) →
      ∀ σ τ, Continuous (fun x => (A x * B x) σ τ) := by
    intro ι _ A B hA hB σ τ
    simp only [Matrix.mul_apply]
    exact continuous_finset_sum _ (fun k _ => (hA σ k).mul (hB k τ))
  have hcont_embRing : ∀ {dDbl len n : ℕ} (hn : 0 < n) (pos : Fin n) {A : P → LocalObs dDbl len},
      (∀ σ τ, Continuous (fun x => A x σ τ)) →
      ∀ σ τ, Continuous (fun x => embedOnRing hn pos (A x) σ τ) := by
    intro dDbl len n hn pos A hA σ τ
    unfold embedOnRing
    split_ifs
    · exact hA _ _
    · exact continuous_const
  -- 1. Continuity of `envGateMat` in `x.1`
  have hcont_gate : ∀ li gi σ τ,
      Continuous (fun x : P => envGateMat (prependVec x.1 (fun _ => 0)) (d * d) (totalCircuitVars (d * d) ls) ls li gi σ τ) := by
    intro li gi σ τ
    unfold envGateMat
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, matVar, evalMat_flatGrid, matVarEntry,
      evalPkCx_pkVarAt, evalCx, cxVarAt, cVarAt, evalTerm_cVar, prependVec]
    have hmk : ∀ (f g : P → ℝ), Continuous f → Continuous g → Continuous (fun x => (⟨f x, g x⟩ : ℂ)) := by
      intro f g hf hg
      have heq : (fun x => (⟨f x, g x⟩ : ℂ)) = fun x => (f x : ℂ) + (g x : ℂ) * Complex.I := by
        funext x; apply Complex.ext <;> simp
      rw [heq]
      exact (Complex.continuous_ofReal.comp hf).add ((Complex.continuous_ofReal.comp hg).mul continuous_const)
    exact hmk _ _ (by split_ifs; exact (continuous_apply _).comp continuous_fst; exact continuous_const)
      (by split_ifs; exact (continuous_apply _).comp continuous_fst; exact continuous_const)
  -- 2. Continuity of `layerUnitaryOf` and `circuitUnitaryOf`
  have hcont_layer : ∀ li σ τ,
      Continuous (fun x : P => layerUnitaryOf (period := period) h3b ls li
        (envGateMat (prependVec x.1 (fun _ => 0)) (d * d) (totalCircuitVars (d * d) ls) ls) σ τ) := by
    intro li
    unfold layerUnitaryOf
    suffices ∀ (xs : List ℕ) (acc : P → LocalObs (d * d) (3 * b)),
        (∀ σ τ, Continuous (fun x => acc x σ τ)) →
        ∀ σ τ, Continuous (fun x => (xs.foldl (fun a gi =>
          let g := (ls.getD li []).getD gi (0, 0)
          (List.range ((3 * b) / period)).foldl (fun a' q =>
            a' * embedOnRing h3b ⟨(q * period + g.1) % (3 * b), Nat.mod_lt _ h3b⟩
              (envGateMat (prependVec x.1 (fun _ => 0)) (d * d) (totalCircuitVars (d * d) ls) ls li gi)) a) (acc x)) σ τ) from
      this _ (fun _ => 1) (fun _ _ => continuous_const)
    intro xs
    induction xs with
    | nil => intro acc hacc; exact hacc
    | cons gi gis ih =>
      intro acc hacc
      refine ih _ ?_
      set g := (ls.getD li []).getD gi (0, 0)
      suffices ∀ (qs : List ℕ) (acc' : P → LocalObs (d * d) (3 * b)),
          (∀ σ τ, Continuous (fun x => acc' x σ τ)) →
          ∀ σ τ, Continuous (fun x => (qs.foldl (fun a' q =>
            a' * embedOnRing h3b ⟨(q * period + g.1) % (3 * b), Nat.mod_lt _ h3b⟩
              (envGateMat (prependVec x.1 (fun _ => 0)) (d * d) (totalCircuitVars (d * d) ls) ls li gi)) (acc' x)) σ τ) from
        this _ acc hacc
      intro qs
      induction qs with
      | nil => intro acc' hacc'; exact hacc'
      | cons q qs' ihq =>
        intro acc' hacc'
        exact ihq (fun x => acc' x * embedOnRing h3b ⟨(q * period + g.1) % (3 * b), Nat.mod_lt _ h3b⟩
            (envGateMat (prependVec x.1 (fun _ => 0)) (d * d) (totalCircuitVars (d * d) ls) ls li gi))
          (hcont_mul hacc' (hcont_embRing h3b _ (hcont_gate li gi)))
  have hcont_circ : ∀ σ τ,
      Continuous (fun x : P => circuitUnitaryOf (period := period) h3b ls
        (envGateMat (prependVec x.1 (fun _ => 0)) (d * d) (totalCircuitVars (d * d) ls) ls) σ τ) := by
    unfold circuitUnitaryOf
    suffices ∀ (xs : List ℕ) (acc : P → LocalObs (d * d) (3 * b)),
        (∀ σ τ, Continuous (fun x => acc x σ τ)) →
        ∀ σ τ, Continuous (fun x => (xs.foldl (fun a li =>
          layerUnitaryOf (period := period) h3b ls li
            (envGateMat (prependVec x.1 (fun _ => 0)) (d * d) (totalCircuitVars (d * d) ls) ls) * a) (acc x)) σ τ) from
      this _ (fun _ => 1) (fun _ _ => continuous_const)
    intro xs
    induction xs with
    | nil => intro acc hacc; exact hacc
    | cons li lis ih =>
      intro acc hacc
      exact ih (fun x => layerUnitaryOf (period := period) h3b ls li
          (envGateMat (prependVec x.1 (fun _ => 0)) (d * d) (totalCircuitVars (d * d) ls) ls) * acc x)
        (hcont_mul (hcont_layer li) hacc)
  -- 3. Continuity of `doubledInteractionOf` and `computedEdgeOf`
  have hcont_pDbl : ∀ σ τ, Continuous (fun x : P => doubledInteractionOf (Matrix.of x.2) σ τ) := by
    intro σ τ
    unfold doubledInteractionOf
    refine Continuous.add ?_ ?_
    · split_ifs
      · exact (continuous_apply _).comp ((continuous_apply _).comp continuous_snd)
      · exact continuous_const
    · split_ifs
      · exact continuous_star.comp ((continuous_apply _).comp ((continuous_apply _).comp continuous_snd))
      · exact continuous_const
  let aFun : P → LocalObs ((d * d) ^ b) 2 := fun x =>
    computedEdgeOf (period := period) hd hb ls
      (envGateMat (prependVec x.1 (fun _ => 0)) (d * d) (totalCircuitVars (d * d) ls) ls) (Matrix.of x.2)
  have hcont_a : ∀ σ τ, Continuous (fun x => aFun x σ τ) := by
    intro σ τ
    have hcont_raw3b : ∀ u v, Continuous (fun x : P =>
        (∑ idx : Fin b,
          circuitUnitaryOf (period := period) h3b ls
            (envGateMat (prependVec x.1 (fun _ => 0)) (d * d) (totalCircuitVars (d * d) ls) ls) *
          embedOnRing h3b ⟨(layersMargin ls + idx.val) % (3 * b), Nat.mod_lt _ h3b⟩
            (doubledInteractionOf (Matrix.of x.2)) *
          (circuitUnitaryOf (period := period) h3b ls
            (envGateMat (prependVec x.1 (fun _ => 0)) (d * d) (totalCircuitVars (d * d) ls) ls))ᴴ) u v) := by
      intro u v
      simp only [Matrix.sum_apply]
      refine continuous_finset_sum _ (fun idx _ => ?_)
      have hUH : ∀ p q, Continuous (fun x : P =>
          (circuitUnitaryOf (period := period) h3b ls
            (envGateMat (prependVec x.1 (fun _ => 0)) (d * d) (totalCircuitVars (d * d) ls) ls))ᴴ p q) :=
        fun p q => continuous_star.comp (hcont_circ q p)
      exact hcont_mul (hcont_mul hcont_circ (hcont_embRing h3b _ hcont_pDbl)) hUH u v
    dsimp only [aFun]
    simp_rw [computedEdgeOf_apply]
    split_ifs
    · exact (hcont_raw3b _ _).sub (hcont_raw3b _ _)
    · exact hcont_raw3b _ _
  -- 4. Continuity of `shiftedEdge`, `residualVacVec`, `vacuumFreeEdge`, `windowOp`, `diff`
  have hcont_shift : ∀ σ τ, Continuous (fun x => shiftedEdge hD (aFun x) σ τ) := by
    have hcont_u : ∀ α, Continuous (fun x => creationLeft hD (aFun x) α) := fun α => by
      unfold creationLeft; split_ifs; exact continuous_const; exact hcont_a _ _
    have hcont_du : ∀ σ τ, Continuous (fun x => vacColOp hD (creationLeft hD (aFun x)) σ τ) := fun σ τ => by
      unfold vacColOp
      exact ((hcont_u _).mul continuous_const).add (continuous_const.mul (continuous_star.comp (hcont_u _)))
    intro σ τ
    unfold shiftedEdge
    simp only [Matrix.add_apply, Matrix.sub_apply]
    unfold leftBlockOp rightBlockOp
    refine ((hcont_a σ τ).sub ?_).add ?_
    · split_ifs; exact hcont_du _ _; exact continuous_const
    · split_ifs; exact hcont_du _ _; exact continuous_const
  have hcont_vac : ∀ σ τ, Continuous (fun x => vacuumFreeEdge hD (aFun x) σ τ) := by
    intro σ τ
    unfold vacuumFreeEdge
    simp only [Matrix.sub_apply]
    unfold vacPerturb residualVacVec
    exact (hcont_shift σ τ).sub (((hcont_shift σ _).mul continuous_const).add
      (continuous_const.mul (continuous_star.comp (hcont_shift τ _))))
  have hcont_embSub : ∀ {len off : ℕ} (hoff : off + len ≤ m) {A : P → LocalObs ((d * d) ^ b) len},
      (∀ σ τ, Continuous (fun x => A x σ τ)) →
      ∀ σ τ, Continuous (fun x => embedSubinterval off hoff (A x) σ τ) := by
    intro len off hoff A hA σ τ
    unfold embedSubinterval; split_ifs; exact hA _ _; exact continuous_const
  have hcont_win : ∀ σ τ, Continuous (fun x => windowOp hD m hm (vacuumFreeEdge hD (aFun x)) σ τ) := by
    intro σ τ
    unfold windowOp
    simp only [Matrix.add_apply, Matrix.sum_apply]
    refine ((hcont_embSub _ (fun s t => hcont_vac _ _) σ τ).add
      (continuous_finset_sum _ (fun i _ => hcont_embSub (window_edge_bound i) hcont_vac σ τ))).add
      (hcont_embSub _ (fun s t => hcont_vac _ _) σ τ)
  -- 5. Combine the 4 open sets via `isOpen_forall_quad_pos` and `isOpen_lt`!
  have hO1 : IsOpen {x : P | ∀ v : (Fin 2 → Fin ((d * d) ^ b)) → ℂ, v ≠ 0 →
      0 < (star v ⬝ᵥ (((M : ℂ) • 1 - vacuumFreeEdge hD (aFun x)) *ᵥ v)).re} := by
    have h := isOpen_forall_quad_pos (fun x : P => (M : ℂ) • 1 - vacuumFreeEdge hD (aFun x))
      (fun σ τ => continuous_const.sub (hcont_vac σ τ)) (fun _ => True) isClosed_univ (fun _ _ _ _ => trivial)
    simpa using h
  have hO2 : IsOpen {x : P | ∀ v : (Fin 2 → Fin ((d * d) ^ b)) → ℂ, v ≠ 0 →
      0 < (star v ⬝ᵥ (((M : ℂ) • 1 + vacuumFreeEdge hD (aFun x)) *ᵥ v)).re} := by
    have h := isOpen_forall_quad_pos (fun x : P => (M : ℂ) • 1 + vacuumFreeEdge hD (aFun x))
      (fun σ τ => continuous_const.add (hcont_vac σ τ)) (fun _ => True) isClosed_univ (fun _ _ _ _ => trivial)
    simpa using h
  have hO3 : IsOpen {x : P | ∑ σ : Fin 2 → Fin ((d * d) ^ b), ‖residualVacVec hD (aFun x) σ‖ ^ 2 < ε ^ 2} :=
    isOpen_lt (continuous_finset_sum _ (fun σ _ => (continuous_norm.comp (hcont_shift σ _)).pow 2)) continuous_const
  have hO4 : IsOpen {x : P | ∀ ψ : (Fin m → Fin ((d * d) ^ b)) → ℂ, ψ ≠ 0 → ψ (fun _ => ⟨0, hD⟩) = 0 →
      0 < (star ψ ⬝ᵥ ((windowOp hD m hm (vacuumFreeEdge hD (aFun x)) -
        (gVal : ℂ) • windowNonVacProj hD m -
        (((kVal + 2 * M / (m : ℝ)) : ℝ) : ℂ) • windowDefectOp hD m) *ᵥ ψ)).re} :=
    isOpen_forall_quad_pos
      (fun x : P => windowOp hD m hm (vacuumFreeEdge hD (aFun x)) -
        (gVal : ℂ) • windowNonVacProj hD m -
        (((kVal + 2 * M / (m : ℝ)) : ℝ) : ℂ) • windowDefectOp hD m)
      (fun σ τ => ((hcont_win σ τ).sub continuous_const).sub continuous_const)
      (fun ψ => ψ (fun _ => ⟨0, hD⟩) = 0)
      (isClosed_eq (continuous_apply (fun _ : Fin m => (⟨0, hD⟩ : Fin ((d * d) ^ b)))) continuous_const)
      (fun c _ v hv => by simp [Pi.smul_apply, hv])
  exact hO1.inter (hO2.inter (hO3.inter hO4))

/-! ### Part 8: Packing gate matrices, Tarski equivalence, and `canonical_lower_iff` -/

/-- Pack a complex `N × N` matrix into a list of `2 * (N * N)` reals `(re, im)` in row-major order. -/
noncomputable def packMatList {N : ℕ} (M : Matrix (Fin N) (Fin N) ℂ) : List ℝ :=
  (List.range (N * N)).flatMap (fun idx =>
    if h : idx < N * N then
      have hN : 0 < N := Nat.pos_of_ne_zero (fun h0 => by rw [h0, zero_mul] at h; omega)
      [(M ⟨idx / N, Nat.div_lt_of_lt_mul h⟩ ⟨idx % N, Nat.mod_lt _ hN⟩).re,
       (M ⟨idx / N, Nat.div_lt_of_lt_mul h⟩ ⟨idx % N, Nat.mod_lt _ hN⟩).im]
    else [0, 0])

private theorem packMatList_length {N : ℕ} (M : Matrix (Fin N) (Fin N) ℂ) :
    (packMatList M).length = 2 * (N * N) := by
  unfold packMatList
  have haux : ∀ (k : ℕ),
      ((List.range k).flatMap (fun idx =>
        if h : idx < N * N then
          have hN : 0 < N := Nat.pos_of_ne_zero (fun h0 => by rw [h0, zero_mul] at h; omega)
          [(M ⟨idx / N, Nat.div_lt_of_lt_mul h⟩ ⟨idx % N, Nat.mod_lt _ hN⟩).re,
           (M ⟨idx / N, Nat.div_lt_of_lt_mul h⟩ ⟨idx % N, Nat.mod_lt _ hN⟩).im]
        else [0, 0])).length = 2 * k := by
    intro k; induction k with
    | zero => simp
    | succ m ih =>
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.length_append, ih]
      split_ifs <;> simp <;> omega
  exact haux (N * N)

private theorem packMatList_getD {N : ℕ} (M : Matrix (Fin N) (Fin N) ℂ) (a b : Fin N) :
    (packMatList M).getD (2 * (a.val * N + b.val)) 0 = (M a b).re ∧
    (packMatList M).getD (2 * (a.val * N + b.val) + 1) 0 = (M a b).im := by
  have hN : 0 < N := Nat.pos_of_ne_zero (fun h0 => by have := a.isLt; omega)
  have hidx : a.val * N + b.val < N * N := by have := a.isLt; have := b.isLt; nlinarith
  have hpair_get : ∀ (f : ℕ → ℝ × ℝ) (k j : ℕ), j < k →
      ((List.range k).flatMap (fun i => [(f i).1, (f i).2])).getD (2 * j) 0 = (f j).1 ∧
      ((List.range k).flatMap (fun i => [(f i).1, (f i).2])).getD (2 * j + 1) 0 = (f j).2 := by
    intro f k
    induction k with
    | zero => intro j hj; omega
    | succ m ih =>
      intro j hj
      have hlen : ((List.range m).flatMap (fun i => [(f i).1, (f i).2])).length = 2 * m := by
        clear ih hj; induction m with
        | zero => simp
        | succ r ihr =>
          rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.length_append, ihr]
          simp; omega
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
      by_cases hlt : j < m
      · constructor
        · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [hlen]; omega), ← List.getD_eq_getElem?_getD]
          exact (ih j hlt).1
        · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [hlen]; omega), ← List.getD_eq_getElem?_getD]
          exact (ih j hlt).2
      · have hjeq : j = m := by omega
        subst hjeq
        constructor
        · rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [hlen]), hlen, Nat.sub_self]; simp
        · rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [hlen]; omega), hlen,
            show 2 * j + 1 - 2 * j = 1 by omega]; simp
  let f : ℕ → ℝ × ℝ := fun idx =>
    if h : idx < N * N then
      have hN' : 0 < N := Nat.pos_of_ne_zero (fun h0 => by rw [h0, zero_mul] at h; omega)
      ((M ⟨idx / N, Nat.div_lt_of_lt_mul h⟩ ⟨idx % N, Nat.mod_lt _ hN'⟩).re,
       (M ⟨idx / N, Nat.div_lt_of_lt_mul h⟩ ⟨idx % N, Nat.mod_lt _ hN'⟩).im)
    else (0, 0)
  have hfeq : packMatList M = (List.range (N * N)).flatMap (fun i => [(f i).1, (f i).2]) := by
    unfold packMatList
    refine List.flatMap_congr (fun i _ => ?_)
    dsimp only [f]
    split_ifs <;> rfl
  rw [hfeq]
  have hg := hpair_get f (N * N) (a.val * N + b.val) hidx
  have hdiv : (a.val * N + b.val) / N = a.val := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hN, Nat.div_eq_of_lt b.isLt, zero_add]
  have hmod : (a.val * N + b.val) % N = b.val := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt b.isLt]
  have hf_val : f (a.val * N + b.val) = ((M a b).re, (M a b).im) := by
    dsimp only [f]
    rw [dif_pos hidx]
    have hfa : (⟨(a.val * N + b.val) / N, Nat.div_lt_of_lt_mul hidx⟩ : Fin N) = a := Fin.ext hdiv
    have hfb : (⟨(a.val * N + b.val) % N, Nat.mod_lt _ hN⟩ : Fin N) = b := Fin.ext hmod
    rw [hfa, hfb]
  rw [hf_val] at hg
  exact hg

/-- Pack all gate matrices of a circuit into a flat list of `totalCircuitVars dDbl ls` reals. -/
noncomputable def packCircuitList (dDbl : ℕ) (ls : List (List (ℕ × ℕ)))
    (gateU : ∀ (li gi : ℕ), LocalObs dDbl ((ls.getD li []).getD gi (0, 0)).2) : List ℝ :=
  (List.range ls.length).flatMap (fun li =>
    (List.range (ls.getD li []).length).flatMap (fun gi =>
      packMatList (Matrix.reindex finFunctionFinEquiv finFunctionFinEquiv (gateU li gi))))

private theorem list_flatMap_range_length {α : Type} (k : ℕ) (f : ℕ → List α) :
    ((List.range k).flatMap f).length = natListSum ((List.range k).map (fun i => (f i).length)) := by
  rw [natListSum_eq]
  induction k with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.length_append, ih,
      List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]

private theorem list_flatMap_range_getD {α : Type} (d0 : α) (k : ℕ) (f : ℕ → List α)
    {idx off : ℕ} (hidx : idx < k) (hoff : off < (f idx).length) :
    ((List.range k).flatMap f).getD (natListSum ((List.range idx).map (fun i => (f i).length)) + off) d0 =
      (f idx).getD off d0 := by
  induction k with
  | zero => omega
  | succ m ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    have hlen : ((List.range m).flatMap f).length = natListSum ((List.range m).map (fun i => (f i).length)) :=
      list_flatMap_range_length m f
    by_cases hlt : idx < m
    · have hle : natListSum ((List.range idx).map (fun i => (f i).length)) + off < ((List.range m).flatMap f).length := by
        rw [hlen, natListSum_eq, natListSum_eq]
        have hstep : ∀ n, idx < n →
            ((List.range idx).map (fun i => (f i).length)).sum + (f idx).length ≤
              ((List.range n).map (fun i => (f i).length)).sum := by
          intro n; induction n with
          | zero => omega
          | succ r ihr =>
            intro hr
            rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
            by_cases h1 : idx < r
            · have := ihr h1; omega
            · have : idx = r := by omega
              subst this; omega
        have := hstep m hlt
        omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hle, ← List.getD_eq_getElem?_getD]
      exact ih hlt
    · have heq : idx = m := by omega
      subst heq
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [hlen]; omega), hlen,
        Nat.add_sub_cancel_left, ← List.getD_eq_getElem?_getD]

private theorem packCircuitList_length (dDbl : ℕ) (ls : List (List (ℕ × ℕ)))
    (gateU : ∀ (li gi : ℕ), LocalObs dDbl ((ls.getD li []).getD gi (0, 0)).2) :
    (packCircuitList dDbl ls gateU).length = totalCircuitVars dDbl ls := by
  unfold packCircuitList totalCircuitVars
  rw [list_flatMap_range_length, natListSum_eq, natListSum_eq]
  have hlayer : ∀ li, ((List.range (ls.getD li []).length).flatMap (fun gi =>
      packMatList (Matrix.reindex finFunctionFinEquiv finFunctionFinEquiv (gateU li gi)))).length =
      layerNumVars dDbl (ls.getD li []) := by
    intro li
    rw [list_flatMap_range_length]
    unfold layerNumVars
    rw [natListSum_eq, natListSum_eq]
    have hmap : ((List.range (ls.getD li []).length).map (fun gi =>
        (packMatList (Matrix.reindex finFunctionFinEquiv finFunctionFinEquiv (gateU li gi))).length)) =
        (ls.getD li []).map (gateNumVars dDbl) := by
      refine List.ext_getElem (by simp) (fun j h1 h2 => ?_)
      have hj : j < (ls.getD li []).length := by simpa using h2
      simp only [List.getElem_map, List.getElem_range, packMatList_length, gateNumVars, list_getD_eq_getElem _ _ hj]
    rw [hmap]
  have hmap2 : ((List.range ls.length).map (fun li =>
      ((List.range (ls.getD li []).length).flatMap (fun gi =>
        packMatList (Matrix.reindex finFunctionFinEquiv finFunctionFinEquiv (gateU li gi)))).length)) =
      ls.map (layerNumVars dDbl) := by
    refine List.ext_getElem (by simp) (fun i h1 h2 => ?_)
    have hi : i < ls.length := by simpa using h2
    simp only [List.getElem_map, List.getElem_range, hlayer, list_getD_eq_getElem _ _ hi]
  rw [hmap2]

/-- Vector `Fin (totalCircuitVars dDbl ls) → ℝ` packing all gate matrices `gateU`. -/
noncomputable def packGatesVec (dDbl : ℕ) (ls : List (List (ℕ × ℕ)))
    (gateU : ∀ (li gi : ℕ), LocalObs dDbl ((ls.getD li []).getD gi (0, 0)).2) :
    Fin (totalCircuitVars dDbl ls) → ℝ :=
  fun i => (packCircuitList dDbl ls gateU).getD i.val 0

/-- Exact round-trip: `envGateMat` on `packGatesVec` recovers `gateU li gi` identically! -/
private theorem envGateMat_packGatesVec (dDbl : ℕ) (ls : List (List (ℕ × ℕ)))
    (gateU : ∀ (li gi : ℕ), LocalObs dDbl ((ls.getD li []).getD gi (0, 0)).2)
    {li gi : ℕ} (hli : li < ls.length) (hgi : gi < (ls.getD li []).length) :
    envGateMat (prependVec (packGatesVec dDbl ls gateU) (fun _ => 0)) dDbl
      (totalCircuitVars dDbl ls) ls li gi = gateU li gi := by
  have hlayer_len : ∀ i,
      ((List.range (ls.getD i []).length).flatMap (fun j =>
        packMatList (Matrix.reindex finFunctionFinEquiv finFunctionFinEquiv (gateU i j)))).length =
      layerNumVars dDbl (ls.getD i []) := by
    intro i
    rw [list_flatMap_range_length]
    unfold layerNumVars
    rw [natListSum_eq, natListSum_eq]
    have hmap : ((List.range (ls.getD i []).length).map (fun j =>
        (packMatList (Matrix.reindex finFunctionFinEquiv finFunctionFinEquiv (gateU i j))).length)) =
        (ls.getD i []).map (gateNumVars dDbl) := by
      refine List.ext_getElem (by simp) (fun j _ h2 => ?_)
      have hj : j < (ls.getD i []).length := by simpa using h2
      simp only [List.getElem_map, List.getElem_range, packMatList_length, gateNumVars, list_getD_eq_getElem _ _ hj]
    rw [hmap]
  have hgate_len : ∀ j,
      (packMatList (Matrix.reindex finFunctionFinEquiv finFunctionFinEquiv (gateU li j))).length =
      gateNumVars dDbl ((ls.getD li []).getD j (0, 0)) := fun j => packMatList_length _
  ext σ τ
  unfold envGateMat
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, matVar,
    evalMat_flatGrid, matVarEntry, evalPkCx_pkVarAt]
  set N := dDbl ^ ((ls.getD li []).getD gi (0, 0)).2
  set off := gateVarOffset dDbl ls li gi
  set idx := (finFunctionFinEquiv σ).val * N + (finFunctionFinEquiv τ).val
  have hidx_lt : idx < N * N := by
    have h1 := (finFunctionFinEquiv σ).isLt
    have h2 := (finFunctionFinEquiv τ).isLt
    dsimp only [idx, N] at *; nlinarith
  have hbound := gateVarOffset_add_le dDbl ls hli hgi
  have hre_lt : off + 2 * idx < totalCircuitVars dDbl ls := by
    unfold gateNumVars at hbound; dsimp only [off, N] at *; omega
  have him_lt : off + (2 * idx + 1) < totalCircuitVars dDbl ls := by
    unfold gateNumVars at hbound; dsimp only [off, N] at *; omega
  have heval_re : evalTerm (prependVec (packGatesVec dDbl ls gateU) (fun _ => 0))
      (cVarAt (totalCircuitVars dDbl ls) (off + 2 * idx)) =
      (packCircuitList dDbl ls gateU).getD (off + 2 * idx) 0 := by
    have h := evalTerm_cVarAt_prepend (base := 0) (packGatesVec dDbl ls gateU) (fun _ => 0) ⟨off + 2 * idx, hre_lt⟩
    simpa [packGatesVec] using h
  have heval_im : evalTerm (prependVec (packGatesVec dDbl ls gateU) (fun _ => 0))
      (cVarAt (totalCircuitVars dDbl ls) (off + (2 * idx + 1))) =
      (packCircuitList dDbl ls gateU).getD (off + (2 * idx + 1)) 0 := by
    have h := evalTerm_cVarAt_prepend (base := 0) (packGatesVec dDbl ls gateU) (fun _ => 0) ⟨off + (2 * idx + 1), him_lt⟩
    simpa [packGatesVec] using h
  have hget_at : ∀ r < 2 * (N * N),
      (packCircuitList dDbl ls gateU).getD (off + r) 0 =
        (packMatList (Matrix.reindex finFunctionFinEquiv finFunctionFinEquiv (gateU li gi))).getD r 0 := by
    intro r hr
    unfold packCircuitList
    set offL := natListSum ((List.range li).map (fun i => layerNumVars dDbl (ls.getD i [])))
    set offG := natListSum ((List.range gi).map (fun j => gateNumVars dDbl ((ls.getD li []).getD j (0, 0))))
    have hoff_eq : off + r = offL + (offG + r) := by dsimp only [off, gateVarOffset, offL, offG]; omega
    rw [hoff_eq]
    have h1 := list_flatMap_range_getD (0 : ℝ) ls.length
      (fun i => (List.range (ls.getD i []).length).flatMap (fun j =>
        packMatList (Matrix.reindex finFunctionFinEquiv finFunctionFinEquiv (gateU i j))))
      (idx := li) (off := offG + r) hli (by
        rw [hlayer_len li]
        have hsum_range : ∀ (L : List (ℕ × ℕ)) (idx : ℕ), idx < L.length →
            natListSum ((List.range idx).map (fun j => gateNumVars dDbl (L.getD j (0, 0)))) +
              gateNumVars dDbl (L.getD idx (0, 0)) ≤ layerNumVars dDbl L := by
          intro L idx hidxL
          unfold layerNumVars; rw [natListSum_eq, natListSum_eq]
          induction L generalizing idx with
          | nil => simp at hidxL
          | cons x xs ih =>
            cases idx with
            | zero => simp
            | succ k =>
              have hk : k < xs.length := by simpa using hidxL
              have hr2 : ((List.range (k + 1)).map (fun j => gateNumVars dDbl ((x :: xs).getD j (0, 0)))).sum =
                  gateNumVars dDbl x + ((List.range k).map (fun j => gateNumVars dDbl (xs.getD j (0, 0)))).sum := by
                rw [List.range_succ_eq_map, List.map_cons, List.map_map, List.sum_cons]; simp [Function.comp_def]
              rw [hr2, List.map_cons, List.sum_cons]; have := ih k hk; simp only [List.getD_cons_succ]; omega
        have h2 := hsum_range (ls.getD li []) gi hgi
        have hgv : gateNumVars dDbl ((ls.getD li []).getD gi (0, 0)) = 2 * (N * N) := rfl
        rw [hgv] at h2
        omega)
    have h2 := list_flatMap_range_getD (0 : ℝ) (ls.getD li []).length
      (fun j => packMatList (Matrix.reindex finFunctionFinEquiv finFunctionFinEquiv (gateU li j)))
      (idx := gi) (off := r) hgi (by rw [packMatList_length]; exact hr)
    simp_rw [hlayer_len] at h1
    simp_rw [hgate_len] at h2
    rw [h1, h2]
  have hp := packMatList_getD (Matrix.reindex finFunctionFinEquiv finFunctionFinEquiv (gateU li gi))
    (finFunctionFinEquiv σ) (finFunctionFinEquiv τ)
  apply Complex.ext
  · simp only [evalCx, cxVarAt]
    change evalTerm (prependVec (packGatesVec dDbl ls gateU) (fun _ => 0)) (cVarAt (totalCircuitVars dDbl ls) (off + 2 * idx)) = _
    rw [heval_re, hget_at (2 * idx) (by omega)]
    simpa [idx, N, Matrix.reindex_apply, Matrix.submatrix_apply] using hp.1
  · simp only [evalCx, cxVarAt]
    change evalTerm (prependVec (packGatesVec dDbl ls gateU) (fun _ => 0)) (cVarAt (totalCircuitVars dDbl ls) (off + (2 * idx + 1))) = _
    rw [heval_im, hget_at (2 * idx + 1) (by omega)]
    simpa [idx, N, Matrix.reindex_apply, Matrix.submatrix_apply] using hp.2

/-- Entrywise closeness of gate families implies `dist < δ` on `packGatesVec`! -/
private theorem dist_packGatesVec_lt (dDbl : ℕ) (ls : List (List (ℕ × ℕ)))
    (g₁ g₂ : ∀ (li gi : ℕ), LocalObs dDbl ((ls.getD li []).getD gi (0, 0)).2)
    {δ : ℝ} (hδ : 0 < δ)
    (hclose : ∀ li < ls.length, ∀ gi < (ls.getD li []).length, ∀ σ τ,
      ‖g₁ li gi σ τ - g₂ li gi σ τ‖ < δ) :
    dist (packGatesVec dDbl ls g₁) (packGatesVec dDbl ls g₂) < δ := by
  rw [dist_pi_lt_iff hδ]
  intro k
  -- Prove elementwise bound on `packCircuitList`!
  have hzip : ∀ (L₁ L₂ : List ℝ), L₁.length = L₂.length →
      (∀ i < L₁.length, |L₁.getD i 0 - L₂.getD i 0| < δ) →
      ∀ i < L₁.length, dist (L₁.getD i 0) (L₂.getD i 0) < δ :=
    fun _ _ _ h i hi => by rw [Real.dist_eq]; exact h i hi
  have hflat : ∀ {ι : Type} (xs : List ι) (f₁ f₂ : ι → List ℝ),
      (∀ x ∈ xs, (f₁ x).length = (f₂ x).length) →
      (∀ x ∈ xs, ∀ i < (f₁ x).length, |(f₁ x).getD i 0 - (f₂ x).getD i 0| < δ) →
      ∀ i < (xs.flatMap f₁).length, |(xs.flatMap f₁).getD i 0 - (xs.flatMap f₂).getD i 0| < δ := by
    intro ι xs f₁ f₂ hlen hbd
    induction xs with
    | nil => intro i hi; simp at hi
    | cons x xs ih =>
      intro i hi
      rw [List.flatMap_cons, List.flatMap_cons]
      have hlx := hlen x (List.mem_cons_self ..)
      by_cases hlt : i < (f₁ x).length
      · rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
          List.getElem?_append_left hlt, List.getElem?_append_left (hlx ▸ hlt),
          ← List.getD_eq_getElem?_getD, ← List.getD_eq_getElem?_getD]
        exact hbd x (List.mem_cons_self ..) i hlt
      · have hge : (f₁ x).length ≤ i := Nat.le_of_not_lt hlt
        rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
          List.getElem?_append_right hge, List.getElem?_append_right (hlx ▸ hge), hlx,
          ← List.getD_eq_getElem?_getD, ← List.getD_eq_getElem?_getD]
        rw [List.flatMap_cons, List.length_append] at hi
        exact ih (fun y hy => hlen y (List.mem_cons_of_mem _ hy))
          (fun y hy => hbd y (List.mem_cons_of_mem _ hy)) (i - (f₂ x).length) (by omega)
  have hlen1 := packCircuitList_length dDbl ls g₁
  have hlen2 := packCircuitList_length dDbl ls g₂
  have hk_lt : k.val < (packCircuitList dDbl ls g₁).length := by rw [hlen1]; exact k.isLt
  refine hzip (packCircuitList dDbl ls g₁) (packCircuitList dDbl ls g₂) (by rw [hlen1, hlen2]) ?_ k.val hk_lt
  unfold packCircuitList
  refine hflat (List.range ls.length) _ _ (fun li _ => by
      rw [list_flatMap_range_length, list_flatMap_range_length]
      congr 1; refine List.map_congr_left (fun gi _ => by simp [packMatList_length]))
    (fun li hli => ?_)
  have hli' : li < ls.length := List.mem_range.mp hli
  refine hflat (List.range (ls.getD li []).length) _ _
    (fun gi _ => by simp [packMatList_length]) (fun gi hgi => ?_)
  have hgi' : gi < (ls.getD li []).length := List.mem_range.mp hgi
  intro idx hidx
  rw [packMatList_length] at hidx
  set N := dDbl ^ ((ls.getD li []).getD gi (0, 0)).2
  have hN : 0 < N := Nat.pos_of_ne_zero (fun h0 => by rw [h0, zero_mul] at hidx; omega)
  have hq : idx / 2 < N * N := by omega
  let a : Fin N := ⟨(idx / 2) / N, Nat.div_lt_of_lt_mul hq⟩
  let b : Fin N := ⟨(idx / 2) % N, Nat.mod_lt _ hN⟩
  have hab : a.val * N + b.val = idx / 2 := by
    dsimp only [a, b]; rw [Nat.mul_comm]; exact Nat.div_add_mod (idx / 2) N
  have hp1 := packMatList_getD (Matrix.reindex finFunctionFinEquiv finFunctionFinEquiv (g₁ li gi)) a b
  have hp2 := packMatList_getD (Matrix.reindex finFunctionFinEquiv finFunctionFinEquiv (g₂ li gi)) a b
  have hnorm := hclose li hli' gi hgi' (finFunctionFinEquiv.symm a) (finFunctionFinEquiv.symm b)
  by_cases heven : idx % 2 = 0
  · have hidx_eq : idx = 2 * (a.val * N + b.val) := by omega
    rw [hidx_eq, hp1.1, hp2.1]
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply]
    have hre := Complex.abs_re_le_norm (g₁ li gi (finFunctionFinEquiv.symm a) (finFunctionFinEquiv.symm b) -
      g₂ li gi (finFunctionFinEquiv.symm a) (finFunctionFinEquiv.symm b))
    simp only [Complex.sub_re] at hre
    linarith
  · have hidx_eq : idx = 2 * (a.val * N + b.val) + 1 := by omega
    rw [hidx_eq, hp1.2, hp2.2]
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply]
    have him := Complex.abs_im_le_norm (g₁ li gi (finFunctionFinEquiv.symm a) (finFunctionFinEquiv.symm b) -
      g₂ li gi (finFunctionFinEquiv.symm a) (finFunctionFinEquiv.symm b))
    simp only [Complex.sub_im] at him
    linarith

/-- Helper: `packGatesVec` of `envGateMat` equals the original vector `vU` on all gate entries. -/
private theorem envGateMat_eq_packGatesVec (dDbl : ℕ) (ls : List (List (ℕ × ℕ)))
    (vU : Fin (totalCircuitVars dDbl ls) → ℝ) :
    packGatesVec dDbl ls (envGateMat (prependVec vU (fun _ => 0)) dDbl (totalCircuitVars dDbl ls) ls) = vU := by
  -- Both sides agree on every gate's slice, hence everywhere!
  funext k
  have hk_lt := k.isLt
  have h1 : ∀ li < ls.length, ∀ gi < (ls.getD li []).length,
      envGateMat (prependVec (packGatesVec dDbl ls
        (envGateMat (prependVec vU (fun _ => 0)) dDbl (totalCircuitVars dDbl ls) ls)) (fun _ => 0))
        dDbl (totalCircuitVars dDbl ls) ls li gi =
      envGateMat (prependVec vU (fun _ => 0)) dDbl (totalCircuitVars dDbl ls) ls li gi :=
    fun li hli gi hgi => envGateMat_packGatesVec dDbl ls _ hli hgi
  -- Locate which `(li, gi, idx)` contains `k.val` in `totalCircuitVars dDbl ls`!
  have hloc : ∀ {α : Type} (L : List α) (d0 : α) (f : α → ℕ) (m : ℕ),
      m < natListSum (L.map f) →
      ∃ idx < L.length,
        natListSum ((List.range idx).map (fun i => f (L.getD i d0))) ≤ m ∧
        m < natListSum ((List.range idx).map (fun i => f (L.getD i d0))) + f (L.getD idx d0) := by
    intro α L d0 f
    induction L with
    | nil => intro m hm; simp [natListSum_eq] at hm
    | cons x xs ih =>
      intro m hm
      rw [List.map_cons, natListSum_eq, List.sum_cons] at hm
      by_cases h0 : m < f x
      · exact ⟨0, by simp, by simp [natListSum_eq], by simpa [natListSum_eq] using h0⟩
      · obtain ⟨j, hj, hlo, hhi⟩ := ih (m - f x) (by rw [natListSum_eq]; omega)
        refine ⟨j + 1, by simpa using hj, ?_, ?_⟩
        · have hrg : natListSum ((List.range (j + 1)).map (fun i => f ((x :: xs).getD i d0))) =
              f x + natListSum ((List.range j).map (fun i => f (xs.getD i d0))) := by
            rw [natListSum_eq, natListSum_eq, List.range_succ_eq_map, List.map_cons, List.map_map, List.sum_cons]
            simp [Function.comp_def]
          rw [hrg]; omega
        · have hrg : natListSum ((List.range (j + 1)).map (fun i => f ((x :: xs).getD i d0))) =
              f x + natListSum ((List.range j).map (fun i => f (xs.getD i d0))) := by
            rw [natListSum_eq, natListSum_eq, List.range_succ_eq_map, List.map_cons, List.map_map, List.sum_cons]
            simp [Function.comp_def]
          rw [hrg, List.getD_cons_succ]; omega
  obtain ⟨li, hli, hloL, hhiL⟩ := hloc ls [] (layerNumVars dDbl) k.val hk_lt
  set offL := natListSum ((List.range li).map (fun i => layerNumVars dDbl (ls.getD i [])))
  obtain ⟨gi, hgi, hloG, hhiG⟩ := hloc (ls.getD li []) (0, 0) (gateNumVars dDbl) (k.val - offL)
    (by change k.val - offL < layerNumVars dDbl (ls.getD li []); omega)
  set offG := natListSum ((List.range gi).map (fun j => gateNumVars dDbl ((ls.getD li []).getD j (0, 0))))
  set off := gateVarOffset dDbl ls li gi
  have hoff_eq : off = offL + offG := rfl
  set r := k.val - off
  set N := dDbl ^ ((ls.getD li []).getD gi (0, 0)).2
  have hr_lt : r < 2 * (N * N) := by
    have hgv : gateNumVars dDbl ((ls.getD li []).getD gi (0, 0)) = 2 * (N * N) := rfl
    rw [hgv] at hhiG
    have hr_eq : r = k.val - offL - offG := by dsimp only [r]; rw [hoff_eq, Nat.sub_add_eq]
    omega
  have hN : 0 < N := Nat.pos_of_ne_zero (fun h0 => by rw [h0, zero_mul] at hr_lt; omega)
  have hq : r / 2 < N * N := by omega
  let a : Fin N := ⟨(r / 2) / N, Nat.div_lt_of_lt_mul hq⟩
  let b : Fin N := ⟨(r / 2) % N, Nat.mod_lt _ hN⟩
  have hab : a.val * N + b.val = r / 2 := by
    dsimp only [a, b]; rw [Nat.mul_comm]; exact Nat.div_add_mod (r / 2) N
  set vU' := packGatesVec dDbl ls (envGateMat (prependVec vU (fun _ => 0)) dDbl (totalCircuitVars dDbl ls) ls)
  have hgate_eq : evalCx (prependVec vU' (fun _ => 0)) (cxVarAt (totalCircuitVars dDbl ls) off (a.val * N + b.val)) =
      evalCx (prependVec vU (fun _ => 0)) (cxVarAt (totalCircuitVars dDbl ls) off (a.val * N + b.val)) := by
    have hg := congrFun (congrFun (h1 li hli gi hgi) (finFunctionFinEquiv.symm a)) (finFunctionFinEquiv.symm b)
    simp only [envGateMat, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
      Equiv.apply_symm_apply, matVar, evalMat_flatGrid, matVarEntry, evalPkCx_pkVarAt] at hg
    exact hg
  by_cases heven : r % 2 = 0
  · have hre := congrArg Complex.re hgate_eq
    have hk_eq : off + 2 * (a.val * N + b.val) = k.val := by dsimp only [r] at *; omega
    have hL := evalTerm_cVarAt_prepend (base := 0) vU' (fun _ => 0) ⟨off + 2 * (a.val * N + b.val), by omega⟩
    have hR := evalTerm_cVarAt_prepend (base := 0) vU (fun _ => 0) ⟨off + 2 * (a.val * N + b.val), by omega⟩
    simp only [evalCx, cxVarAt, zero_add] at hre hL hR
    rw [hL, hR] at hre
    have hk_fin : (⟨off + 2 * (a.val * N + b.val), by omega⟩ : Fin (totalCircuitVars dDbl ls)) = k := Fin.ext hk_eq
    rw [hk_fin] at hre
    exact hre
  · have him := congrArg Complex.im hgate_eq
    have hk_eq : off + (2 * (a.val * N + b.val) + 1) = k.val := by dsimp only [r] at *; omega
    have hL := evalTerm_cVarAt_prepend (base := 0) vU' (fun _ => 0) ⟨off + (2 * (a.val * N + b.val) + 1), by omega⟩
    have hR := evalTerm_cVarAt_prepend (base := 0) vU (fun _ => 0) ⟨off + (2 * (a.val * N + b.val) + 1), by omega⟩
    simp only [evalCx, cxVarAt, zero_add] at him hL hR
    rw [hL, hR] at him
    have hk_fin : (⟨off + (2 * (a.val * N + b.val) + 1), by omega⟩ : Fin (totalCircuitVars dDbl ls)) = k := Fin.ext hk_eq
    rw [hk_fin] at him
    exact him

/-- Helper: extract reduced `(num, den)` of a positive rational `q : ℚ` from `codeRat q`. -/
private theorem codeRat_pos_unpair {q : ℚ} (hq : 0 < q) :
    (Nat.unpair (codeRat q)).1 / 2 = q.num.toNat ∧
    (Nat.unpair (codeRat q)).2 = q.den ∧
    0 < q.num.toNat ∧
    ((q.num.toNat : ℝ) / (q.den : ℝ) = (q : ℝ)) := by
  have hnum_pos : 0 < q.num := Rat.num_pos.mpr hq
  have hn_cast : (q.num.toNat : ℤ) = q.num := Int.toNat_of_nonneg (le_of_lt hnum_pos)
  have henc : Encodable.encode q.num = 2 * q.num.toNat := by
    rw [← hn_cast]; rfl
  refine ⟨?_, ?_, by omega, ?_⟩
  · simp [codeRat, henc]
  · simp [codeRat]
  · have hq_eq : (q : ℚ) = (q.num : ℚ) / (q.den : ℚ) := (Rat.num_div_den q).symm
    have hcast : ((q.num.toNat : ℚ) / (q.den : ℚ)) = q := by
      have h1 : (q.num.toNat : ℚ) = (q.num : ℚ) := by exact_mod_cast hn_cast
      rw [h1, ← hq_eq]
    have hR := congrArg (fun x : ℚ => (x : ℝ)) hcast
    simpa using hR

/-- Helper: `computedEdgeOf` depends only on the in-range gates of `ls`. -/
private theorem computedEdgeOf_congr_gates {d r period b : ℕ} (hd : 2 ≤ d) (hb : 1 ≤ b)
    (ls : List (List (ℕ × ℕ)))
    (g₁ g₂ : ∀ (li gi : ℕ), LocalObs (d * d) ((ls.getD li []).getD gi (0, 0)).2)
    (pHat : LocalObs d r)
    (hge : ∀ li < ls.length, ∀ gi < (ls.getD li []).length, g₁ li gi = g₂ li gi) :
    computedEdgeOf (period := period) hd hb ls g₁ pHat =
      computedEdgeOf (period := period) hd hb ls g₂ pHat := by
  have hc : ∀ (hn3 : 0 < 3 * b),
      circuitUnitaryOf (period := period) hn3 ls g₁ =
        circuitUnitaryOf (period := period) hn3 ls g₂ := by
    intro hn3
    unfold circuitUnitaryOf
    have hL : ∀ li < ls.length,
        layerUnitaryOf (period := period) hn3 ls li g₁ =
          layerUnitaryOf (period := period) hn3 ls li g₂ := by
      intro li hli
      unfold layerUnitaryOf
      suffices ∀ (xs : List ℕ) (acc : LocalObs (d * d) (3 * b)),
          (∀ gi ∈ xs, gi < (ls.getD li []).length) →
          xs.foldl (fun a gi => (List.range (3 * b / period)).foldl (fun a' q =>
            a' * embedOnRing hn3 ⟨(q * period + ((ls.getD li []).getD gi (0, 0)).1) % (3 * b), Nat.mod_lt _ hn3⟩ (g₁ li gi)) a) acc =
          xs.foldl (fun a gi => (List.range (3 * b / period)).foldl (fun a' q =>
            a' * embedOnRing hn3 ⟨(q * period + ((ls.getD li []).getD gi (0, 0)).1) % (3 * b), Nat.mod_lt _ hn3⟩ (g₂ li gi)) a) acc from
        this _ 1 (fun gi hgi => List.mem_range.mp hgi)
      intro xs
      induction xs with
      | nil => intro _ _; rfl
      | cons gi gis ih =>
        intro acc hmem
        have hgi : gi < (ls.getD li []).length := hmem gi (List.mem_cons_self ..)
        rw [List.foldl_cons, List.foldl_cons, hge li hli gi hgi]
        exact ih _ (fun x hx => hmem x (List.mem_cons_of_mem _ hx))
    suffices ∀ (xs : List ℕ) (acc : LocalObs (d * d) (3 * b)),
        (∀ li ∈ xs, li < ls.length) →
        xs.foldl (fun a li => layerUnitaryOf (period := period) hn3 ls li g₁ * a) acc =
        xs.foldl (fun a li => layerUnitaryOf (period := period) hn3 ls li g₂ * a) acc from
      this _ 1 (fun li hli => List.mem_range.mp hli)
    intro xs
    induction xs with
    | nil => intro _ _; rfl
    | cons li lis ih =>
      intro acc hmem
      have hli : li < ls.length := hmem li (List.mem_cons_self ..)
      rw [List.foldl_cons, List.foldl_cons, hL li hli]
      exact ih _ (fun x hx => hmem x (List.mem_cons_of_mem _ hx))
  ext σ τ
  rw [computedEdgeOf_apply, computedEdgeOf_apply]
  dsimp only
  rw [hc]

/-- Helper: `cAllGatesUnitary k` holds iff every circuit gate is unitary. -/
private theorem holdsCode_cAllGatesUnitary_iff {d : ℕ} (k : ℕ) (envU : ℕ → ℝ)
    (hD_eq : lD k = d) :
    let gateU := envGateMat envU (d * d) (lTotalU k) (lLayers k)
    holdsCode envU (cAllGatesUnitary k) ↔
      (∀ li < (lLayers k).length, ∀ gi < ((lLayers k).getD li []).length,
        gateU li gi * (gateU li gi)ᴴ = 1 ∧ (gateU li gi)ᴴ * gateU li gi = 1) := by
  have hdDbl_eq : lDDbl k = d * d := by simp [lDDbl, hD_eq]
  intro gateU
  unfold cAllGatesUnitary
  rw [holdsCode_cAndList]
  simp only [List.mem_flatMap, List.mem_map, List.mem_range]
  constructor
  · intro hall li hli gi hgi
    have hf := hall _ ⟨li, hli, gi, hgi, rfl⟩
    unfold cGateUnitaryAt at hf
    rw [holdsCode_cMatUnitary] at hf
    rcases hf with ⟨h1, h2⟩
    have hre1 : (Matrix.reindex finFunctionFinEquiv.symm finFunctionFinEquiv.symm
        (evalMat envU ((d * d) ^ ((lLayers k).getD li [] |>.getD gi (0, 0)).2)
          (matVar ((d * d) ^ ((lLayers k).getD li [] |>.getD gi (0, 0)).2) (lTotalU k)
            (gateVarOffset (d * d) (lLayers k) li gi)))) *
      (Matrix.reindex finFunctionFinEquiv.symm finFunctionFinEquiv.symm
        (evalMat envU ((d * d) ^ ((lLayers k).getD li [] |>.getD gi (0, 0)).2)
          (matVar ((d * d) ^ ((lLayers k).getD li [] |>.getD gi (0, 0)).2) (lTotalU k)
            (gateVarOffset (d * d) (lLayers k) li gi))))ᴴ = 1 := by
      rw [Matrix.reindex_apply, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv,
        show lDDbl k = d * d from hdDbl_eq] at *
      rw [h1, Matrix.submatrix_one_equiv]
    have hre2 : (Matrix.reindex finFunctionFinEquiv.symm finFunctionFinEquiv.symm
        (evalMat envU ((d * d) ^ ((lLayers k).getD li [] |>.getD gi (0, 0)).2)
          (matVar ((d * d) ^ ((lLayers k).getD li [] |>.getD gi (0, 0)).2) (lTotalU k)
            (gateVarOffset (d * d) (lLayers k) li gi))))ᴴ *
      (Matrix.reindex finFunctionFinEquiv.symm finFunctionFinEquiv.symm
        (evalMat envU ((d * d) ^ ((lLayers k).getD li [] |>.getD gi (0, 0)).2)
          (matVar ((d * d) ^ ((lLayers k).getD li [] |>.getD gi (0, 0)).2) (lTotalU k)
            (gateVarOffset (d * d) (lLayers k) li gi)))) = 1 := by
      rw [Matrix.reindex_apply, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv,
        show lDDbl k = d * d from hdDbl_eq] at *
      rw [h2, Matrix.submatrix_one_equiv]
    exact ⟨hre1, hre2⟩
  · intro hall f ⟨li, hli, gi, hgi, hfeq⟩
    subst hfeq
    unfold cGateUnitaryAt
    rw [holdsCode_cMatUnitary]
    obtain ⟨h1, h2⟩ := hall li hli gi hgi
    dsimp only [gateU, envGateMat] at h1 h2
    rw [hdDbl_eq]
    constructor
    · have := congrArg (Matrix.reindex finFunctionFinEquiv finFunctionFinEquiv) h1
      simpa [Matrix.reindex_apply, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv,
        Matrix.submatrix_submatrix, Matrix.submatrix_one_equiv] using this
    · have := congrArg (Matrix.reindex finFunctionFinEquiv finFunctionFinEquiv) h2
      simpa [Matrix.reindex_apply, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv,
        Matrix.submatrix_submatrix, Matrix.submatrix_one_equiv] using this

private theorem reindex_smul_apply {ι κ : Type*} (e : ι ≃ κ) (c : ℂ) (A : Matrix ι ι ℂ) (σ τ : ι) :
    Matrix.reindex e e (c • A) (e σ) (e τ) = c * A σ τ := by
  simp [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.smul_apply, smul_eq_mul]

private theorem complexVec_of_realVec_roundtrip {ι : Type*} {N : ℕ}
    (f : ι → Fin N) (g : Fin N → ι) (hgf : ∀ σ, g (f σ) = σ) (ψ : ι → ℂ) :
    let w : Fin N → ℂ := fun i => ψ (g i)
    let v : Fin (2 * N) → ℝ := fun idx =>
      if idx.val % 2 = 0 then (w ⟨idx.val / 2, by omega⟩).re else (w ⟨idx.val / 2, by omega⟩).im
    (fun σ : ι => (⟨v ⟨2 * (f σ).val, by omega⟩, v ⟨2 * (f σ).val + 1, by omega⟩⟩ : ℂ)) = ψ := by
  intro w v
  funext σ
  apply Complex.ext
  · change (if (2 * (f σ).val) % 2 = 0 then (w ⟨(2 * (f σ).val) / 2, by omega⟩).re else _) = (ψ σ).re
    rw [if_pos (Nat.mul_mod_right 2 (f σ).val)]
    have hidx : (⟨(2 * (f σ).val) / 2, by omega⟩ : Fin N) = f σ := Fin.ext (Nat.mul_div_right _ (by norm_num))
    rw [hidx]; exact congrArg Complex.re (congrArg ψ (hgf σ))
  · change (if (2 * (f σ).val + 1) % 2 = 0 then _ else (w ⟨(2 * (f σ).val + 1) / 2, by omega⟩).im) = (ψ σ).im
    rw [if_neg (by omega : ¬ (2 * (f σ).val + 1) % 2 = 0)]
    have hidx : (⟨(2 * (f σ).val + 1) / 2, by omega⟩ : Fin N) = f σ :=
      Fin.ext (by dsimp only; rw [Nat.mul_add_div (by norm_num : 0 < 2), Nat.div_eq_of_lt (by norm_num : 1 < 2), add_zero])
    rw [hidx]; exact congrArg Complex.im (congrArg ψ (hgf σ))

private theorem sum_norm_sq_pos_iff {ι : Type*} [Fintype ι] (f : ι → ℂ) :
    (0 < ∑ i : ι, ‖f i‖ ^ 2) ↔ f ≠ 0 := by
  constructor
  · intro hpos h0; have : ∑ i : ι, ‖f i‖ ^ 2 = 0 := by simp [h0]
    linarith
  · intro hne
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
    exact lt_of_lt_of_le (sq_pos_of_pos (norm_pos_iff.mpr (by simpa using hi)))
      (Finset.single_le_sum (f := fun j => ‖f j‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i))

set_option maxHeartbeats 800000 in
/-- Helper: 4th conjunct of `lowerInnerFormula k` (strict window positivity on `ψ 0 = 0`). -/
private theorem holdsCode_lowerWindow_iff {d r : ℕ} (k : ℕ) (envP : ℕ → ℝ)
    (hD_eq : lD k = d) (hR_eq : lR k = r) (hd : 2 ≤ d) (hb : 1 ≤ lB k) (hm : 2 ≤ lM k)
    (hcopM : Nat.Coprime (posRatNum (lPM k)) (posRatDen (lPM k)))
    (hcopK : Nat.Coprime (posRatNum (lPK k)) (posRatDen (lPK k)))
    (hcopG : Nat.Coprime (posRatNum (lPG k)) (posRatDen (lPG k)))
    (gateU : ∀ (li gi : ℕ), LocalObs (d * d) (((lLayers k).getD li []).getD gi (0, 0)).2)
    (pHat : LocalObs d r)
    (hgate_shift_all : ∀ (n : ℕ) (w : Fin n → ℝ) (li : ℕ), li < (lLayers k).length →
      ∀ (gi : ℕ), gi < ((lLayers k).getD li []).length →
      envGateMat (prependVec w envP) (d * d) (lDepth2 k + n) (lLayers k) li gi = gateU li gi)
    (hpHat_shift : ∀ (n : ℕ) (w : Fin n → ℝ) (σ τ : Fin r → Fin d),
      evalCx (prependVec w envP) (cxVarAt (lDepth2 k + n) (lTotalU k)
        ((finFunctionFinEquiv σ).val * d ^ r + (finFunctionFinEquiv τ).val)) = pHat σ τ) :
    let hD : 0 < (d * d) ^ lB k := block_dim_pos hd
    let Mval : ℝ := ((posRatNum (lPM k) : ℚ) / (posRatDen (lPM k) : ℚ) : ℚ)
    let Kval : ℝ := ((posRatNum (lPK k) : ℚ) / (posRatDen (lPK k) : ℚ) : ℚ)
    let Gval : ℝ := ((posRatNum (lPG k) : ℚ) / (posRatDen (lPG k) : ℚ) : ℚ)
    let aOp := computedEdgeOf (period := lPeriod k) hd hb (lLayers k) gateU pHat
    let jOp := vacuumFreeEdge hD aOp
    let diff := windowOp hD (lM k) hm jOp - (Gval : ℂ) • windowNonVacProj hD (lM k) -
      (((Kval + 2 * Mval / (lM k : ℝ)) : ℝ) : ℂ) • windowDefectOp hD (lM k)
    holdsCode envP (cForallN (2 * lDm k) (cImp
      (cAnd (let psi0 := upkCx (pkVarAt (lDepth2 k + 2 * lDm k) (lDepth2 k) 0)
        cAnd (cEq psi0.1 cZero) (cEq psi0.2 cZero))
        (cLt cZero (cSumList ((List.range (lDm k)).map (fun a =>
          pkNormSq (pkVarAt (lDepth2 k + 2 * lDm k) (lDepth2 k) a))))))
      (cLt cZero (cQuadRe (lDm k) (lDepth2 k + 2 * lDm k) (lDepth2 k)
        (fun a b => upkCx (matGet (lDm k) (scaledWindowDiffMatCode k (lDepth2 k + 2 * lDm k)) a b)))))) ↔
      ∀ ψ : (Fin (lM k) → Fin ((d * d) ^ lB k)) → ℂ, ψ ≠ 0 → ψ (fun _ => ⟨0, hD⟩) = 0 →
        0 < (star ψ ⬝ᵥ (diff *ᵥ ψ)).re := by
  subst hD_eq; subst hR_eq
  intro hD Mval Kval Gval aOp jOp diff
  rw [holdsCode_cForallN]
  have hDm_eq : lDm k = ((lD k * lD k) ^ lB k) ^ lM k := rfl
  have hm_pos : (0 : ℝ) < (lM k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hstep : ∀ (v : Fin (2 * lDm k) → ℝ),
      let w : Fin (lDm k) → ℂ := fun i => ⟨v ⟨2 * i.val, by omega⟩, v ⟨2 * i.val + 1, by omega⟩⟩
      let ψ : (Fin (lM k) → Fin ((lD k * lD k) ^ lB k)) → ℂ := fun σ =>
        w (Fin.cast hDm_eq.symm (finFunctionFinEquiv σ))
      holdsCode (prependVec v envP) (cImp
        (cAnd (let psi0 := upkCx (pkVarAt (lDepth2 k + 2 * lDm k) (lDepth2 k) 0)
          cAnd (cEq psi0.1 cZero) (cEq psi0.2 cZero))
          (cLt cZero (cSumList ((List.range (lDm k)).map (fun a =>
            pkNormSq (pkVarAt (lDepth2 k + 2 * lDm k) (lDepth2 k) a))))))
        (cLt cZero (cQuadRe (lDm k) (lDepth2 k + 2 * lDm k) (lDepth2 k)
          (fun a b => upkCx (matGet (lDm k) (scaledWindowDiffMatCode k (lDepth2 k + 2 * lDm k)) a b))))) ↔
      (ψ ≠ 0 → ψ (fun _ => ⟨0, hD⟩) = 0 → 0 < (star ψ ⬝ᵥ (diff *ᵥ ψ)).re) := by
    intro v w ψ
    have hDm_pos : 0 < lDm k := by rw [hDm_eq]; exact Nat.pow_pos hD
    have hpsi0_iff : holdsCode (prependVec v envP) (let psi0 := upkCx (pkVarAt (lDepth2 k + 2 * lDm k) (lDepth2 k) 0)
        cAnd (cEq psi0.1 cZero) (cEq psi0.2 cZero)) ↔ ψ (fun _ => ⟨0, hD⟩) = 0 := by
      simp only [holdsCode_cAnd, holdsCode_cEq, evalTerm_cZero, pkVarAt, upkCx_pkCx]
      have hv0 := evalCx_cxVarAt_prepend (base := lDepth2 k) v envP ⟨0, hDm_pos⟩
      have hz0 : (Fin.cast hDm_eq.symm (finFunctionFinEquiv (fun _ : Fin (lM k) => (⟨0, hD⟩ : Fin ((lD k * lD k) ^ lB k))))) = ⟨0, hDm_pos⟩ := by
        apply Fin.ext; simp
      rw [show ψ (fun _ => ⟨0, hD⟩) = w ⟨0, hDm_pos⟩ by simp [ψ, hz0]]
      have hre := congrArg Complex.re hv0
      have him := congrArg Complex.im hv0
      simp only [evalCx] at hre him
      rw [hre, him, Complex.ext_iff]
      simp [w]
    have hnorm_iff : holdsCode (prependVec v envP) (cLt cZero (cSumList ((List.range (lDm k)).map (fun a =>
        pkNormSq (pkVarAt (lDepth2 k + 2 * lDm k) (lDepth2 k) a))))) ↔ ψ ≠ 0 := by
      rw [holdsCode_cLt, evalTerm_cZero, evalTerm_cSumList, List.map_map, list_map_range_sum]
      have hsum_eq : ∑ i : Fin (lDm k), evalTerm (prependVec v envP) (pkNormSq (pkVarAt (lDepth2 k + 2 * lDm k) (lDepth2 k) i.val)) =
          ∑ σ : Fin (lM k) → Fin ((lD k * lD k) ^ lB k), ‖ψ σ‖ ^ 2 := by
        rw [← Equiv.sum_comp (finFunctionFinEquiv.trans (finCongr hDm_eq.symm))]
        refine Finset.sum_congr rfl (fun σ _ => ?_)
        simp only [evalTerm_pkNormSq, evalPkCx_pkVarAt, Equiv.trans_apply, finCongr_apply]
        have h := evalCx_cxVarAt_prepend (base := lDepth2 k) v envP (Fin.cast hDm_eq.symm (finFunctionFinEquiv σ))
        rw [h]
      simp only [Function.comp_def]
      rw [hsum_eq]
      exact sum_norm_sq_pos_iff ψ
    have hquad_eq : evalTerm (prependVec v envP) (cQuadRe (lDm k) (lDepth2 k + 2 * lDm k) (lDepth2 k)
        (fun a b => upkCx (matGet (lDm k) (scaledWindowDiffMatCode k (lDepth2 k + 2 * lDm k)) a b))) =
        (lM k : ℝ) * (star ψ ⬝ᵥ (diff *ᵥ ψ)).re := by
      have hSD := evalMat_scaledWindowDiffMatCode (prependVec v envP) k (lDepth2 k + 2 * lDm k)
        hd hb hm hcopM hcopK hcopG
      have hSD' : evalMat (prependVec v envP) (lDm k) (scaledWindowDiffMatCode k (lDepth2 k + 2 * lDm k)) =
          Matrix.reindex (finFunctionFinEquiv (m := (lD k * lD k) ^ lB k) (n := lM k))
            (finFunctionFinEquiv (m := (lD k * lD k) ^ lB k) (n := lM k)) (((lM k : ℝ) : ℂ) • diff) := by
        have hp_eq : (fun s t : Fin (lR k) → Fin (lD k) =>
            evalCx (prependVec v envP) (cxVarAt (lDepth2 k + 2 * lDm k) (lTotalU k)
              ((finFunctionFinEquiv s).val * lD k ^ lR k + (finFunctionFinEquiv t).val))) = pHat := by
          funext s t; exact hpHat_shift (2 * lDm k) v s t
        have hge := computedEdgeOf_congr_gates (period := lPeriod k) hd hb (lLayers k) _ _ pHat
          (hgate_shift_all (2 * lDm k) v)
        dsimp only at hSD
        rw [hp_eq, hge] at hSD
        exact hSD
      have hcx : evalCx (prependVec v envP) (cxSumList ((List.range (lDm k)).flatMap (fun i =>
          (List.range (lDm k)).map (fun j =>
            cxMul (cxConj (cxVarAt (lDepth2 k + 2 * lDm k) (lDepth2 k) i))
              (cxMul (upkCx (matGet (lDm k) (scaledWindowDiffMatCode k (lDepth2 k + 2 * lDm k)) i j))
                (cxVarAt (lDepth2 k + 2 * lDm k) (lDepth2 k) j)))))) =
          ((lM k : ℝ) : ℂ) * (star ψ ⬝ᵥ (diff *ᵥ ψ)) := by
        rw [evalCx_cxSumList, List.map_flatMap]
        have hmap := list_flatMap_range_sum (lDm k) (fun i j => evalCx (prependVec v envP)
          (cxMul (cxConj (cxVarAt (lDepth2 k + 2 * lDm k) (lDepth2 k) i))
            (cxMul (upkCx (matGet (lDm k) (scaledWindowDiffMatCode k (lDepth2 k + 2 * lDm k)) i j))
              (cxVarAt (lDepth2 k + 2 * lDm k) (lDepth2 k) j))))
        simp only [List.map_map, Function.comp_def] at hmap ⊢
        rw [hmap]
        let e := finFunctionFinEquiv.trans (finCongr hDm_eq.symm)
        rw [← Equiv.sum_comp e]
        simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun σ _ => ?_)
        rw [← Equiv.sum_comp e]
        refine Finset.sum_congr rfl (fun τ _ => ?_)
        simp only [evalCx_cxMul, evalCx_cxConj, evalCx_cxVarAt_prepend]
        have hEntry := (congrFun (congrFun hSD' (finFunctionFinEquiv σ)) (finFunctionFinEquiv τ)).trans
          (reindex_smul_apply finFunctionFinEquiv ((lM k : ℝ) : ℂ) diff σ τ)
        have hmat_eq : evalCx (prependVec v envP)
            (upkCx (matGet (lDm k) (scaledWindowDiffMatCode k (lDepth2 k + 2 * lDm k)) (e σ).val (e τ).val)) =
            ((lM k : ℝ) : ℂ) * diff σ τ := by
          simp only [e, Equiv.trans_apply, finCongr_apply, Fin.val_cast]
          exact hEntry
        rw [hmat_eq]
        change star (ψ σ) * (((lM k : ℝ) : ℂ) * diff σ τ * ψ τ) =
          ((lM k : ℝ) : ℂ) * (star (ψ σ) * (diff σ τ * ψ τ))
        ring
      unfold cQuadRe
      have hre := congrArg Complex.re hcx
      rw [Complex.re_ofReal_mul] at hre
      exact hre
    rw [holdsCode_cImp, holdsCode_cAnd, hpsi0_iff, hnorm_iff, holdsCode_cLt, evalTerm_cZero, hquad_eq]
    constructor
    · intro h hne h0
      exact pos_of_mul_pos_right (h ⟨h0, hne⟩) (le_of_lt hm_pos)
    · rintro h ⟨h0, hne⟩
      exact mul_pos hm_pos (h hne h0)
  constructor
  · intro hall ψ hne h0
    let w : Fin (lDm k) → ℂ := fun i => ψ (finFunctionFinEquiv.symm (Fin.cast hDm_eq i))
    let v : Fin (2 * lDm k) → ℝ := fun idx =>
      if idx.val % 2 = 0 then (w ⟨idx.val / 2, by omega⟩).re else (w ⟨idx.val / 2, by omega⟩).im
    have hψ_eq : (fun σ : Fin (lM k) → Fin ((lD k * lD k) ^ lB k) =>
        (⟨v ⟨2 * (Fin.cast hDm_eq.symm (finFunctionFinEquiv σ)).val, by omega⟩,
          v ⟨2 * (Fin.cast hDm_eq.symm (finFunctionFinEquiv σ)).val + 1, by omega⟩⟩ : ℂ)) = ψ :=
      complexVec_of_realVec_roundtrip
        (fun σ => Fin.cast hDm_eq.symm (finFunctionFinEquiv σ))
        (fun i => finFunctionFinEquiv.symm (Fin.cast hDm_eq i))
        (fun σ => by rw [Fin.cast_cast, Fin.cast_refl]; exact finFunctionFinEquiv.symm_apply_apply σ) ψ
    have hv := (hstep v).mp (hall v)
    rw [hψ_eq] at hv
    exact hv hne h0
  · intro hall v
    exact (hstep v).mpr (hall _)

set_option maxHeartbeats 400000 in
/-- Helper: inner implication for fixed `(envU, vP)`. -/
private theorem holdsCode_lowerInner_iff {d r : ℕ} (k : ℕ) (boxes : FiniteBoxTable d r)
    (envU : ℕ → ℝ) (vP : Fin (2 * (lNr k * lNr k)) → ℝ)
    (hD_eq : lD k = d) (hR_eq : lR k = r) (hd : 2 ≤ d) (hb : 1 ≤ lB k) (hm : 2 ≤ lM k)
    (hcopM : Nat.Coprime (posRatNum (lPM k)) (posRatDen (lPM k)))
    (hcopE : Nat.Coprime (posRatNum (lPE k)) (posRatDen (lPE k)))
    (hcopK : Nat.Coprime (posRatNum (lPK k)) (posRatDen (lPK k)))
    (hcopG : Nat.Coprime (posRatNum (lPG k)) (posRatDen (lPG k))) :
    let hD : 0 < (d * d) ^ lB k := block_dim_pos hd
    let Mval : ℝ := ((posRatNum (lPM k) : ℚ) / (posRatDen (lPM k) : ℚ) : ℚ)
    let Eval : ℝ := ((posRatNum (lPE k) : ℚ) / (posRatDen (lPE k) : ℚ) : ℚ)
    let Kval : ℝ := ((posRatNum (lPK k) : ℚ) / (posRatDen (lPK k) : ℚ) : ℚ)
    let Gval : ℝ := ((posRatNum (lPG k) : ℚ) / (posRatDen (lPG k) : ℚ) : ℚ)
    let gateU := envGateMat envU (d * d) (lTotalU k) (lLayers k)
    let envP := prependVec vP envU
    let pHat : LocalObs d r := fun σ τ =>
      evalCx envP (cxVarAt (lDepth2 k) (lTotalU k)
        ((finFunctionFinEquiv σ).val * d ^ r + (finFunctionFinEquiv τ).val))
    let aOp := computedEdgeOf (period := lPeriod k) hd hb (lLayers k) gateU pHat
    let jOp := vacuumFreeEdge hD aOp
    let zVec := residualVacVec hD aOp
    let diff := windowOp hD (lM k) hm jOp - (Gval : ℂ) • windowNonVacProj hD (lM k) -
      (((Kval + 2 * Mval / (lM k : ℝ)) : ℝ) : ℂ) • windowDefectOp hD (lM k)
    (holdsCode envP (cImp
      (cAnd (cInBoxTable (lNr k) (lDepth2 k) (lTotalU k) (codeBoxTable d r boxes))
        (cIsHermitian (lNr k) (fun a b => cxVarAt (lDepth2 k) (lTotalU k) (a * lNr k + b))))
      (lowerInnerFormula k))) ↔
    ((∀ σ τ, (boxes σ τ).Mem (pHat σ τ)) → pHat.IsHermitian →
      (((Mval : ℂ) • 1 - jOp).PosDef) ∧
      (((Mval : ℂ) • 1 + jOp).PosDef) ∧
      (∑ σ : Fin 2 → Fin ((d * d) ^ lB k), ‖zVec σ‖ ^ 2 < Eval ^ 2) ∧
      (∀ ψ : (Fin (lM k) → Fin ((d * d) ^ lB k)) → ℂ, ψ ≠ 0 → ψ (fun _ => ⟨0, hD⟩) = 0 →
        0 < (star ψ ⬝ᵥ (diff *ᵥ ψ)).re)) := by
  subst hD_eq; subst hR_eq
  intro hD Mval Eval Kval Gval gateU envP pHat aOp jOp zVec diff
  have hdecM : (decodeRatCode (posRatCode (lPM k)) : ℝ) = Mval := by
    rw [decodeRatCode_posRatCode_of_coprime hcopM]
  have hdecE : (decodeRatCode (posRatCode (lPE k)) : ℝ) = Eval := by
    rw [decodeRatCode_posRatCode_of_coprime hcopE]
  have hgate_shift : ∀ (li : ℕ), li < (lLayers k).length → ∀ (gi : ℕ), gi < ((lLayers k).getD li []).length →
      envGateMat envP (lD k * lD k) (lDepth2 k) (lLayers k) li gi = gateU li gi := fun li hli gi hgi => by
    change envGateMat (prependVec vP envU) (lD k * lD k) (lTotalU k + 2 * (lNr k * lNr k)) (lLayers k) li gi = _
    exact envGateMat_prepend (lLayers k) le_rfl vP envU hli hgi
  have hgate_shift_all : ∀ (n : ℕ) (w : Fin n → ℝ) (li : ℕ), li < (lLayers k).length →
      ∀ (gi : ℕ), gi < ((lLayers k).getD li []).length →
      envGateMat (prependVec w envP) (lD k * lD k) (lDepth2 k + n) (lLayers k) li gi = gateU li gi := by
    intro n w li hli gi hgi
    have hle : totalCircuitVars (lD k * lD k) (lLayers k) ≤ lDepth2 k := by
      unfold lDepth2; change totalCircuitVars (lD k * lD k) (lLayers k) ≤ totalCircuitVars (lD k * lD k) (lLayers k) + _; omega
    rw [envGateMat_prepend (lLayers k) hle w envP hli hgi]
    exact hgate_shift li hli gi hgi
  have hpHat_shift : ∀ (n : ℕ) (w : Fin n → ℝ) (σ τ : Fin (lR k) → Fin (lD k)),
      evalCx (prependVec w envP) (cxVarAt (lDepth2 k + n) (lTotalU k)
        ((finFunctionFinEquiv σ).val * lD k ^ lR k + (finFunctionFinEquiv τ).val)) = pHat σ τ := by
    intro n w σ τ
    have hidx : (finFunctionFinEquiv σ).val * lD k ^ lR k + (finFunctionFinEquiv τ).val < lD k ^ lR k * lD k ^ lR k := by
      have h1 := (finFunctionFinEquiv σ).isLt; have h2 := (finFunctionFinEquiv τ).isLt; nlinarith
    have hlt : lTotalU k + (2 * ((finFunctionFinEquiv σ).val * lD k ^ lR k + (finFunctionFinEquiv τ).val) + 1) < lDepth2 k := by
      unfold lDepth2; change lTotalU k + _ < lTotalU k + 2 * (lD k ^ lR k * lD k ^ lR k); omega
    exact evalCx_cxVarAt_outer hlt w envP
  have hedge_at : ∀ (n : ℕ) (w : Fin n → ℝ),
      evalMat (prependVec w envP) (lD2 k) (edgeMatCode k (lDepth2 k + n)) =
        Matrix.reindex (finFunctionFinEquiv.trans (finCongr (sq ((lD k * lD k) ^ lB k))))
          (finFunctionFinEquiv.trans (finCongr (sq ((lD k * lD k) ^ lB k)))) aOp := by
    intro n w
    have he := evalMat_edgeMatCode (prependVec w envP) k (lDepth2 k + n) hd hb
    have hpeq : (fun σ τ : Fin (lR k) → Fin (lD k) =>
        evalCx (prependVec w envP) (cxVarAt (lDepth2 k + n) (lTotalU k)
          ((finFunctionFinEquiv σ).val * lD k ^ lR k + (finFunctionFinEquiv τ).val))) = pHat := by
      funext σ τ; exact hpHat_shift n w σ τ
    rw [he, hpeq, computedEdgeOf_congr_gates (period := lPeriod k) hd hb (lLayers k) _ _ pHat (hgate_shift_all n w)]
    rfl
  have hedge_0 : evalMat envP (lD2 k) (edgeMatCode k (lDepth2 k)) =
      Matrix.reindex (finFunctionFinEquiv.trans (finCongr (sq ((lD k * lD k) ^ lB k))))
        (finFunctionFinEquiv.trans (finCongr (sq ((lD k * lD k) ^ lB k)))) aOp := by
    have h := hedge_at 0 Fin.elim0
    simpa [prependVec_zero] using h
  have hprem_iff : holdsCode envP (cAnd (cInBoxTable (lNr k) (lDepth2 k) (lTotalU k) (codeBoxTable (lD k) (lR k) boxes))
      (cIsHermitian (lNr k) (fun a b => cxVarAt (lDepth2 k) (lTotalU k) (a * lNr k + b)))) ↔
      ((∀ σ τ, (boxes σ τ).Mem (pHat σ τ)) ∧ pHat.IsHermitian) := by
    rw [holdsCode_cAnd]
    refine and_congr (holdsCode_cInBoxTable_codeBoxTable (lD k) (lR k) (lDepth2 k) (lTotalU k) boxes envP) ?_
    change holdsCode envP (cIsHermitian (lD k ^ lR k) (fun a b => cxVarAt (lDepth2 k) (lTotalU k) (a * (lD k ^ lR k) + b))) ↔ _
    rw [holdsCode_cIsHermitian]
    have hM_eq : Matrix.of (fun i j : Fin (lD k ^ lR k) =>
        evalCx envP (cxVarAt (lDepth2 k) (lTotalU k) (i.val * lD k ^ lR k + j.val))) =
        Matrix.reindex finFunctionFinEquiv finFunctionFinEquiv pHat := by
      ext i j
      change evalCx envP (cxVarAt (lDepth2 k) (lTotalU k) (i.val * lD k ^ lR k + j.val)) =
        evalCx envP (cxVarAt (lDepth2 k) (lTotalU k)
          ((finFunctionFinEquiv (finFunctionFinEquiv.symm i)).val * lD k ^ lR k +
           (finFunctionFinEquiv (finFunctionFinEquiv.symm j)).val))
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    rw [hM_eq]
    constructor
    · intro hH; ext σ τ
      have := congrFun (congrFun hH.eq (finFunctionFinEquiv σ)) (finFunctionFinEquiv τ)
      simpa [Matrix.conjTranspose_apply, Matrix.reindex_apply, Matrix.submatrix_apply] using this
    · intro hH; ext i j
      have := congrFun (congrFun hH.eq (finFunctionFinEquiv.symm i)) (finFunctionFinEquiv.symm j)
      simpa [Matrix.conjTranspose_apply, Matrix.reindex_apply, Matrix.submatrix_apply] using this
  rw [holdsCode_cImp, hprem_iff, and_imp]
  refine imp_congr_right fun _ => imp_congr_right fun _ => ?_
  unfold lowerInnerFormula
  rw [holdsCode_cAnd, holdsCode_cAnd, holdsCode_cAnd]
  have hmSub_eval : ∀ (n : ℕ) (w : Fin n → ℝ),
      evalMat (prependVec w envP) (lD2 k) (mSubJMatCode k (lDepth2 k + n)) =
        Matrix.reindex (finFunctionFinEquiv.trans (finCongr (sq ((lD k * lD k) ^ lB k))))
          (finFunctionFinEquiv.trans (finCongr (sq ((lD k * lD k) ^ lB k)))) ((Mval : ℂ) • 1 - jOp) := by
    intro n w
    have hS := evalMat_shiftedEdgeMatCode (prependVec w envP) (D := (lD k * lD k) ^ lB k) hD _ aOp (hedge_at n w)
    have hV := evalMat_vacFreeEdgeMatCode (prependVec w envP) (D := (lD k * lD k) ^ lB k) hD _ aOp hS
    let e := (finFunctionFinEquiv (m := (lD k * lD k) ^ lB k) (n := 2)).trans (finCongr (sq ((lD k * lD k) ^ lB k)))
    ext a b
    rw [mSubJMatCode, evalMat_flatGrid, mDiagSubEntry, evalPkCx_pkSub]
    have hv := congrFun (congrFun hV a) b
    change evalPkCx (prependVec w envP) (matGet ((lD k * lD k) ^ lB k * (lD k * lD k) ^ lB k)
      (vacFreeEdgeMatCode ((lD k * lD k) ^ lB k) (shiftedEdgeMatCode ((lD k * lD k) ^ lB k) (edgeMatCode k (lDepth2 k + n))))
      a.val b.val) = jOp (e.symm a) (e.symm b) at hv
    change evalPkCx (prependVec w envP) (if a.val = b.val then Nat.pair (cConst (posRatCode (lPM k))) cZero else pkZero) -
      evalPkCx (prependVec w envP) (matGet ((lD k * lD k) ^ lB k * (lD k * lD k) ^ lB k)
        (vacFreeEdgeMatCode ((lD k * lD k) ^ lB k) (shiftedEdgeMatCode ((lD k * lD k) ^ lB k) (edgeMatCode k (lDepth2 k + n))))
        a.val b.val) = (Mval : ℂ) * (1 : LocalObs ((lD k * lD k) ^ lB k) 2) (e.symm a) (e.symm b) - jOp (e.symm a) (e.symm b)
    rw [hv]
    by_cases hab : a = b
    · subst hab
      rw [if_pos rfl, Matrix.one_apply_eq, mul_one]
      have hre : evalPkCx (prependVec w envP) (Nat.pair (cConst (posRatCode (lPM k))) cZero) = (Mval : ℂ) := by
        apply Complex.ext <;> simp [evalPkCx, upkCx, evalCx, hdecM]
      rw [hre]
    · have hne : a.val ≠ b.val := fun h => hab (Fin.ext h)
      have hfne : e.symm a ≠ e.symm b := fun h => hab (e.symm.injective h)
      rw [if_neg hne, evalPkCx_pkZero, Matrix.one_apply_ne hfne, mul_zero]
  have hmAdd_eval : ∀ (n : ℕ) (w : Fin n → ℝ),
      evalMat (prependVec w envP) (lD2 k) (mAddJMatCode k (lDepth2 k + n)) =
        Matrix.reindex (finFunctionFinEquiv.trans (finCongr (sq ((lD k * lD k) ^ lB k))))
          (finFunctionFinEquiv.trans (finCongr (sq ((lD k * lD k) ^ lB k)))) ((Mval : ℂ) • 1 + jOp) := by
    intro n w
    have hS := evalMat_shiftedEdgeMatCode (prependVec w envP) (D := (lD k * lD k) ^ lB k) hD _ aOp (hedge_at n w)
    have hV := evalMat_vacFreeEdgeMatCode (prependVec w envP) (D := (lD k * lD k) ^ lB k) hD _ aOp hS
    let e := (finFunctionFinEquiv (m := (lD k * lD k) ^ lB k) (n := 2)).trans (finCongr (sq ((lD k * lD k) ^ lB k)))
    ext a b
    rw [mAddJMatCode, evalMat_flatGrid, mDiagAddEntry, evalPkCx_pkAdd]
    have hv := congrFun (congrFun hV a) b
    change evalPkCx (prependVec w envP) (matGet ((lD k * lD k) ^ lB k * (lD k * lD k) ^ lB k)
      (vacFreeEdgeMatCode ((lD k * lD k) ^ lB k) (shiftedEdgeMatCode ((lD k * lD k) ^ lB k) (edgeMatCode k (lDepth2 k + n))))
      a.val b.val) = jOp (e.symm a) (e.symm b) at hv
    change evalPkCx (prependVec w envP) (if a.val = b.val then Nat.pair (cConst (posRatCode (lPM k))) cZero else pkZero) +
      evalPkCx (prependVec w envP) (matGet ((lD k * lD k) ^ lB k * (lD k * lD k) ^ lB k)
        (vacFreeEdgeMatCode ((lD k * lD k) ^ lB k) (shiftedEdgeMatCode ((lD k * lD k) ^ lB k) (edgeMatCode k (lDepth2 k + n))))
        a.val b.val) = (Mval : ℂ) * (1 : LocalObs ((lD k * lD k) ^ lB k) 2) (e.symm a) (e.symm b) + jOp (e.symm a) (e.symm b)
    rw [hv]
    by_cases hab : a = b
    · subst hab
      rw [if_pos rfl, Matrix.one_apply_eq, mul_one]
      have hre : evalPkCx (prependVec w envP) (Nat.pair (cConst (posRatCode (lPM k))) cZero) = (Mval : ℂ) := by
        apply Complex.ext <;> simp [evalPkCx, upkCx, evalCx, hdecM]
      rw [hre]
    · have hne : a.val ≠ b.val := fun h => hab (Fin.ext h)
      have hfne : e.symm a ≠ e.symm b := fun h => hab (e.symm.injective h)
      rw [if_neg hne, evalPkCx_pkZero, Matrix.one_apply_ne hfne, mul_zero]
  have hC1 : holdsCode envP (cPosDef (lD2 k) (lDepth2 k)
      (fun dep a b => upkCx (matGet (lD2 k) (mSubJMatCode k dep) a b))) ↔
      ((Mval : ℂ) • 1 - jOp).PosDef := by
    rw [holdsCode_cPosDef (lD2 k) (lDepth2 k) _ envP (fun v i j => by
      have h1 := congrFun (congrFun (hmSub_eval (2 * lD2 k) v) i) j
      have h0 := congrFun (congrFun (hmSub_eval 0 Fin.elim0) i) j
      simp only [prependVec_zero, Nat.add_zero, evalMat, evalPkCx] at h1 h0
      rw [h1, ← h0])]
    have h0 := hmSub_eval 0 Fin.elim0
    simp only [prependVec_zero, Nat.add_zero] at h0
    have heq : Matrix.of (fun i j : Fin (lD2 k) =>
        evalCx envP (upkCx (matGet (lD2 k) (mSubJMatCode k (lDepth2 k)) i.val j.val))) =
        evalMat envP (lD2 k) (mSubJMatCode k (lDepth2 k)) := rfl
    rw [heq, h0]
    exact posDef_reindex_iff _ _
  have hC2 : holdsCode envP (cPosDef (lD2 k) (lDepth2 k)
      (fun dep a b => upkCx (matGet (lD2 k) (mAddJMatCode k dep) a b))) ↔
      ((Mval : ℂ) • 1 + jOp).PosDef := by
    rw [holdsCode_cPosDef (lD2 k) (lDepth2 k) _ envP (fun v i j => by
      have h1 := congrFun (congrFun (hmAdd_eval (2 * lD2 k) v) i) j
      have h0 := congrFun (congrFun (hmAdd_eval 0 Fin.elim0) i) j
      simp only [prependVec_zero, Nat.add_zero, evalMat, evalPkCx] at h1 h0
      rw [h1, ← h0])]
    have h0 := hmAdd_eval 0 Fin.elim0
    simp only [prependVec_zero, Nat.add_zero] at h0
    have heq : Matrix.of (fun i j : Fin (lD2 k) =>
        evalCx envP (upkCx (matGet (lD2 k) (mAddJMatCode k (lDepth2 k)) i.val j.val))) =
        evalMat envP (lD2 k) (mAddJMatCode k (lDepth2 k)) := rfl
    rw [heq, h0]
    exact posDef_reindex_iff _ _
  have hC3 : holdsCode envP (cLt (cSumList ((List.range (lD2 k)).map (fun a =>
      pkNormSq (matGet (lD2 k) (shiftedEdgeMatCode (lBlockD k) (edgeMatCode k (lDepth2 k))) a 0))))
      (cMul (cConst (posRatCode (lPE k))) (cConst (posRatCode (lPE k))))) ↔
      ∑ σ : Fin 2 → Fin ((lD k * lD k) ^ lB k), ‖zVec σ‖ ^ 2 < Eval ^ 2 := by
    rw [holdsCode_cLt, evalTerm_cSumList, List.map_map, list_map_range_sum,
      evalTerm_cMul, evalTerm_cConst, hdecE, ← sq]
    have hS := evalMat_shiftedEdgeMatCode envP (D := (lD k * lD k) ^ lB k) hD _ aOp hedge_0
    have heq : ∑ i : Fin (lD2 k), evalTerm envP (pkNormSq (matGet (lD2 k)
        (shiftedEdgeMatCode (lBlockD k) (edgeMatCode k (lDepth2 k))) i.val 0)) =
        ∑ σ : Fin 2 → Fin ((lD k * lD k) ^ lB k), ‖zVec σ‖ ^ 2 := by
      let e : (Fin 2 → Fin ((lD k * lD k) ^ lB k)) ≃ Fin (lD2 k) :=
        finFunctionFinEquiv.trans (finCongr (sq (lBlockD k)))
      rw [← Equiv.sum_comp e]
      refine Finset.sum_congr rfl (fun σ _ => ?_)
      simp only [evalTerm_pkNormSq]
      have hzlt : 0 < (lD k * lD k) ^ lB k * (lD k * lD k) ^ lB k := Nat.mul_pos hD hD
      have hs := congrFun (congrFun hS (Fin.cast rfl (e σ))) ⟨0, hzlt⟩
      simp only [evalMat, Matrix.reindex_apply, Matrix.submatrix_apply, Fin.val_cast] at hs
      have hσ : (finFunctionFinEquiv.trans (finCongr (sq ((lD k * lD k) ^ lB k)))).symm (Fin.cast rfl (e σ)) = σ := by
        apply (finFunctionFinEquiv.trans (finCongr (sq ((lD k * lD k) ^ lB k)))).injective
        rw [Equiv.apply_symm_apply]; apply Fin.ext; rfl
      have hz0 : (finFunctionFinEquiv.trans (finCongr (sq ((lD k * lD k) ^ lB k)))).symm ⟨0, hzlt⟩ = fun _ => ⟨0, hD⟩ := by
        apply (finFunctionFinEquiv.trans (finCongr (sq ((lD k * lD k) ^ lB k)))).injective
        rw [Equiv.apply_symm_apply]; apply Fin.ext
        simp only [Equiv.trans_apply, finCongr_apply, Fin.val_cast, finFunctionFinEquiv_apply]
        simp
      rw [hσ, hz0] at hs
      have hs' : evalPkCx envP (matGet (lD2 k) (shiftedEdgeMatCode (lBlockD k) (edgeMatCode k (lDepth2 k))) (e σ).val 0) =
          shiftedEdge hD aOp σ (fun _ => ⟨0, hD⟩) := hs
      rw [hs']; rfl
    simp only [Function.comp_def]
    rw [heq]
  have hC4 := holdsCode_lowerWindow_iff k envP rfl rfl hd hb hm hcopM hcopK hcopG gateU pHat
    hgate_shift_all hpHat_shift
  exact and_congr hC1 (and_congr hC2 (and_congr hC3 hC4))

/-- Helper: full body equivalence for fixed gate vector `vU`. -/
private theorem holdsCode_lowerCore_iff {d r : ℕ} (k : ℕ) (boxes : FiniteBoxTable d r)
    (vU : Fin (lTotalU k) → ℝ)
    (hD_eq : lD k = d) (hR_eq : lR k = r) (hd : 2 ≤ d) (hb : 1 ≤ lB k) (hm : 2 ≤ lM k)
    (hcopM : Nat.Coprime (posRatNum (lPM k)) (posRatDen (lPM k)))
    (hcopE : Nat.Coprime (posRatNum (lPE k)) (posRatDen (lPE k)))
    (hcopK : Nat.Coprime (posRatNum (lPK k)) (posRatDen (lPK k)))
    (hcopG : Nat.Coprime (posRatNum (lPG k)) (posRatDen (lPG k))) :
    let hD : 0 < (d * d) ^ lB k := block_dim_pos hd
    let Mval : ℝ := ((posRatNum (lPM k) : ℚ) / (posRatDen (lPM k) : ℚ) : ℚ)
    let Eval : ℝ := ((posRatNum (lPE k) : ℚ) / (posRatDen (lPE k) : ℚ) : ℚ)
    let Kval : ℝ := ((posRatNum (lPK k) : ℚ) / (posRatDen (lPK k) : ℚ) : ℚ)
    let Gval : ℝ := ((posRatNum (lPG k) : ℚ) / (posRatDen (lPG k) : ℚ) : ℚ)
    let envU := prependVec vU (fun _ => 0)
    let gateU := envGateMat envU (d * d) (lTotalU k) (lLayers k)
    (holdsCode envU (cAnd (cAllGatesUnitary k)
      (cForallN (2 * (lNr k * lNr k))
        (cImp (cAnd (cInBoxTable (lNr k) (lDepth2 k) (lTotalU k) (codeBoxTable d r boxes))
          (cIsHermitian (lNr k) (fun a b => cxVarAt (lDepth2 k) (lTotalU k) (a * lNr k + b))))
          (lowerInnerFormula k))))) ↔
    ((∀ li < (lLayers k).length, ∀ gi < ((lLayers k).getD li []).length,
        gateU li gi * (gateU li gi)ᴴ = 1 ∧ (gateU li gi)ᴴ * gateU li gi = 1) ∧
     (∀ pHat : LocalObs d r, (∀ σ τ, (boxes σ τ).Mem (pHat σ τ)) → pHat.IsHermitian →
        let aOp := computedEdgeOf (period := lPeriod k) hd hb (lLayers k) gateU pHat
        let jOp := vacuumFreeEdge hD aOp
        let zVec := residualVacVec hD aOp
        let diff := windowOp hD (lM k) hm jOp - (Gval : ℂ) • windowNonVacProj hD (lM k) -
          (((Kval + 2 * Mval / (lM k : ℝ)) : ℝ) : ℂ) • windowDefectOp hD (lM k)
        (((Mval : ℂ) • 1 - jOp).PosDef) ∧
        (((Mval : ℂ) • 1 + jOp).PosDef) ∧
        (∑ σ : Fin 2 → Fin ((d * d) ^ lB k), ‖zVec σ‖ ^ 2 < Eval ^ 2) ∧
        (∀ ψ : (Fin (lM k) → Fin ((d * d) ^ lB k)) → ℂ, ψ ≠ 0 → ψ (fun _ => ⟨0, hD⟩) = 0 →
          0 < (star ψ ⬝ᵥ (diff *ᵥ ψ)).re))) := by
  intro hD Mval Eval Kval Gval envU gateU
  have hNr_eq : lNr k = d ^ r := by simp [lNr, hD_eq, hR_eq]
  rw [holdsCode_cAnd]
  refine and_congr (holdsCode_cAllGatesUnitary_iff k envU hD_eq) ?_
  rw [holdsCode_cForallN]
  constructor
  · intro hall pHat hbox hpH
    let vP : Fin (2 * (lNr k * lNr k)) → ℝ := fun idx =>
      if hlt : idx.val / 2 < d ^ r * d ^ r then
        have hd_pos : 0 < d ^ r := Nat.pow_pos (by omega)
        let a : Fin (d ^ r) := ⟨(idx.val / 2) / d ^ r, Nat.div_lt_of_lt_mul hlt⟩
        let b : Fin (d ^ r) := ⟨(idx.val / 2) % d ^ r, Nat.mod_lt _ hd_pos⟩
        let z := pHat (finFunctionFinEquiv.symm a) (finFunctionFinEquiv.symm b)
        if idx.val % 2 = 0 then z.re else z.im
      else 0
    have hp_eq : (fun σ τ : Fin r → Fin d =>
        evalCx (prependVec vP envU) (cxVarAt (lDepth2 k) (lTotalU k)
          ((finFunctionFinEquiv σ).val * d ^ r + (finFunctionFinEquiv τ).val))) = pHat := by
      funext σ τ
      have hd_pos : 0 < d ^ r := Nat.pow_pos (by omega)
      have h1 := (finFunctionFinEquiv σ).isLt
      have h2 := (finFunctionFinEquiv τ).isLt
      have hidx_lt : (finFunctionFinEquiv σ).val * d ^ r + (finFunctionFinEquiv τ).val < d ^ r * d ^ r := by nlinarith
      have hdiv : ((finFunctionFinEquiv σ).val * d ^ r + (finFunctionFinEquiv τ).val) / d ^ r = (finFunctionFinEquiv σ).val := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hd_pos, Nat.div_eq_of_lt h2, zero_add]
      have hmod : ((finFunctionFinEquiv σ).val * d ^ r + (finFunctionFinEquiv τ).val) % d ^ r = (finFunctionFinEquiv τ).val := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h2]
      have hcx := evalCx_cxVarAt_prepend (base := lTotalU k) vP envU
        ⟨(finFunctionFinEquiv σ).val * d ^ r + (finFunctionFinEquiv τ).val, by rw [hNr_eq]; exact hidx_lt⟩
      change evalCx (prependVec vP envU) (cxVarAt (lTotalU k + 2 * (lNr k * lNr k)) (lTotalU k) _) = _
      rw [hcx]
      apply Complex.ext
      · simp only [vP, Nat.mul_div_right _ (by norm_num : 0 < 2), dif_pos hidx_lt, Nat.mul_mod_right, ↓reduceIte]
        have ha : (⟨((finFunctionFinEquiv σ).val * d ^ r + (finFunctionFinEquiv τ).val) / d ^ r,
            Nat.div_lt_of_lt_mul hidx_lt⟩ : Fin (d ^ r)) = finFunctionFinEquiv σ := Fin.ext hdiv
        have hb : (⟨((finFunctionFinEquiv σ).val * d ^ r + (finFunctionFinEquiv τ).val) % d ^ r,
            Nat.mod_lt _ hd_pos⟩ : Fin (d ^ r)) = finFunctionFinEquiv τ := Fin.ext hmod
        rw [ha, hb, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      · simp only [vP, Nat.mul_add_div (by norm_num : 0 < 2), Nat.div_eq_of_lt (by norm_num : 1 < 2),
          add_zero, dif_pos hidx_lt, show (2 * ((finFunctionFinEquiv σ).val * d ^ r + (finFunctionFinEquiv τ).val) + 1) % 2 = 1 by omega,
          show ¬ (1 = 0) by omega, ↓reduceIte]
        have ha : (⟨((finFunctionFinEquiv σ).val * d ^ r + (finFunctionFinEquiv τ).val) / d ^ r,
            Nat.div_lt_of_lt_mul hidx_lt⟩ : Fin (d ^ r)) = finFunctionFinEquiv σ := Fin.ext hdiv
        have hb : (⟨((finFunctionFinEquiv σ).val * d ^ r + (finFunctionFinEquiv τ).val) % d ^ r,
            Nat.mod_lt _ hd_pos⟩ : Fin (d ^ r)) = finFunctionFinEquiv τ := Fin.ext hmod
        rw [ha, hb, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    have hv := (holdsCode_lowerInner_iff k boxes envU vP hD_eq hR_eq hd hb hm hcopM hcopE hcopK hcopG).mp (hall vP)
    rw [hp_eq] at hv
    exact hv hbox hpH
  · intro hall vP
    exact (holdsCode_lowerInner_iff k boxes envU vP hD_eq hR_eq hd hb hm hcopM hcopE hcopK hcopG).mpr (hall _)

/-- Exact Tarski semantics of `encodeLowerCode` when `lowerGuardBool k = true`! -/
private theorem holdsCode_encodeLowerCode_iff (d r : ℕ) (boxes : FiniteBoxTable d r) (h : ℚ) (t : ℕ) :
    let k := Nat.pair (Nat.pair d r) (Nat.pair (codeRat h) t)
    holdsCode (fun _ => 0) (encodeLowerCode ((((d, r), codeBoxTable d r boxes), codeRat h), t)) ↔
      ∃ (hg : lowerGuardBool k = true),
        have hd : 2 ≤ d := by
          unfold lowerGuardBool at hg; simp only [Bool.and_eq_true, decide_eq_true_eq] at hg
          have hD : lD k = d := by simp [k, lD]
          rw [← hD]; exact hg.1.1.1.1.1.1.1.1.1.1.1.1.1
        have hb : 1 ≤ lB k := by
          unfold lowerGuardBool at hg; simp only [Bool.and_eq_true, decide_eq_true_eq] at hg
          exact hg.1.1.1.1.1.1.1.1.1.2
        have hm : 2 ≤ lM k := by
          unfold lowerGuardBool at hg; simp only [Bool.and_eq_true, decide_eq_true_eq] at hg
          exact hg.1.1.1.1.1.1.1.2
        let hD : 0 < (d * d) ^ lB k := block_dim_pos hd
        let Mval : ℝ := ((posRatNum (lPM k) : ℚ) / (posRatDen (lPM k) : ℚ) : ℚ)
        let Eval : ℝ := ((posRatNum (lPE k) : ℚ) / (posRatDen (lPE k) : ℚ) : ℚ)
        let Kval : ℝ := ((posRatNum (lPK k) : ℚ) / (posRatDen (lPK k) : ℚ) : ℚ)
        let Gval : ℝ := ((posRatNum (lPG k) : ℚ) / (posRatDen (lPG k) : ℚ) : ℚ)
        ∃ vU : Fin (totalCircuitVars (d * d) (lLayers k)) → ℝ,
          let gateU := envGateMat (prependVec vU (fun _ => 0)) (d * d) (totalCircuitVars (d * d) (lLayers k)) (lLayers k)
          (∀ li < (lLayers k).length, ∀ gi < ((lLayers k).getD li []).length,
            gateU li gi * (gateU li gi)ᴴ = 1 ∧ (gateU li gi)ᴴ * gateU li gi = 1) ∧
          (∀ pHat : LocalObs d r, (∀ σ τ, (boxes σ τ).Mem (pHat σ τ)) → pHat.IsHermitian →
            let aOp := computedEdgeOf (period := lPeriod k) hd hb (lLayers k) gateU pHat
            let jOp := vacuumFreeEdge hD aOp
            let zVec := residualVacVec hD aOp
            let diff := windowOp hD (lM k) hm jOp - (Gval : ℂ) • windowNonVacProj hD (lM k) -
              (((Kval + 2 * Mval / (lM k : ℝ)) : ℝ) : ℂ) • windowDefectOp hD (lM k)
            (((Mval : ℂ) • 1 - jOp).PosDef) ∧
            (((Mval : ℂ) • 1 + jOp).PosDef) ∧
            (∑ σ : Fin 2 → Fin ((d * d) ^ lB k), ‖zVec σ‖ ^ 2 < Eval ^ 2) ∧
            (∀ ψ : (Fin (lM k) → Fin ((d * d) ^ lB k)) → ℂ, ψ ≠ 0 → ψ (fun _ => ⟨0, hD⟩) = 0 →
              0 < (star ψ ⬝ᵥ (diff *ᵥ ψ)).re)) := by
  intro k
  unfold encodeLowerCode encodeLowerPacked
  dsimp only
  by_cases hguard : lowerGuardBool k = true
  · rw [if_pos hguard]
    have hD_eq : lD k = d := by simp [k, lD]
    have hR_eq : lR k = r := by simp [k, lR]
    have hdDbl_eq : lDDbl k = d * d := by simp [lDDbl, hD_eq]
    have hTU_eq : lTotalU k = totalCircuitVars (d * d) (lLayers k) := by simp [lTotalU, hdDbl_eq]
    have hguard' := hguard
    unfold lowerGuardBool at hguard'
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hguard'
    have hd : 2 ≤ d := hD_eq ▸ hguard'.1.1.1.1.1.1.1.1.1.1.1.1.1
    have hb : 1 ≤ lB k := hguard'.1.1.1.1.1.1.1.1.1.2
    have hm : 2 ≤ lM k := hguard'.1.1.1.1.1.1.1.2
    have hcopM : Nat.Coprime (posRatNum (lPM k)) (posRatDen (lPM k)) :=
      (isCoprimeBool_eq_true_iff (Nat.succ_pos _)).mp hguard'.1.1.1.1.2
    have hcopE : Nat.Coprime (posRatNum (lPE k)) (posRatDen (lPE k)) :=
      (isCoprimeBool_eq_true_iff (Nat.succ_pos _)).mp hguard'.1.1.1.2
    have hcopK : Nat.Coprime (posRatNum (lPK k)) (posRatDen (lPK k)) :=
      (isCoprimeBool_eq_true_iff (Nat.succ_pos _)).mp hguard'.1.1.2
    have hcopG : Nat.Coprime (posRatNum (lPG k)) (posRatDen (lPG k)) :=
      (isCoprimeBool_eq_true_iff (Nat.succ_pos _)).mp hguard'.1.2
    have hpre_cast : ∀ (v : Fin (lTotalU k) → ℝ),
        prependVec (fun i => v (Fin.cast hTU_eq.symm i)) (fun _ => 0) = prependVec v (fun _ => 0) := by
      intro v; funext x; unfold prependVec
      by_cases hx : x < totalCircuitVars (d * d) (lLayers k)
      · have hx' : x < lTotalU k := hTU_eq.symm ▸ hx
        rw [dif_pos hx, dif_pos hx']
        exact congrArg v (Fin.ext (by dsimp only [Fin.cast]; rw [hTU_eq]))
      · have hx' : ¬ x < lTotalU k := fun h => hx (hTU_eq ▸ h)
        rw [dif_neg hx, dif_neg hx']
    have hpre_cast' : ∀ (v : Fin (totalCircuitVars (d * d) (lLayers k)) → ℝ),
        prependVec (fun i => v (Fin.cast hTU_eq i)) (fun _ => 0) = prependVec v (fun _ => 0) := by
      intro v; funext x; unfold prependVec
      by_cases hx : x < lTotalU k
      · have hx' : x < totalCircuitVars (d * d) (lLayers k) := hTU_eq ▸ hx
        rw [dif_pos hx, dif_pos hx']
        exact congrArg v (Fin.ext (by dsimp only [Fin.cast]; rw [hTU_eq]))
      · have hx' : ¬ x < totalCircuitVars (d * d) (lLayers k) := fun h => hx (hTU_eq.symm ▸ h)
        rw [dif_neg hx, dif_neg hx']
    rw [holdsCode_cExistsN]
    constructor
    · rintro ⟨vU, hvU⟩
      refine ⟨hguard, fun i => vU (Fin.cast hTU_eq.symm i), ?_⟩
      have hcore := (holdsCode_lowerCore_iff k boxes vU hD_eq hR_eq hd hb hm hcopM hcopE hcopK hcopG).mp hvU
      rw [hpre_cast vU, ← hTU_eq]
      exact hcore
    · rintro ⟨_, vU, hvU⟩
      refine ⟨fun i => vU (Fin.cast hTU_eq i), ?_⟩
      refine (holdsCode_lowerCore_iff k boxes (fun i => vU (Fin.cast hTU_eq i)) hD_eq hR_eq hd hb hm hcopM hcopE hcopK hcopG).mpr ?_
      rw [hpre_cast' vU, hTU_eq]
      exact hvU
  · rw [if_neg hguard]
    exact ⟨fun hf => (holdsCode_cFalse _ hf).elim, fun ⟨hg, _⟩ => (hguard hg).elim⟩

private theorem foldl_finRange_map {α β : Type} (n : ℕ) (f : Fin n → α) (step : β → α → β) (init : β) :
    ((List.finRange n).map f).foldl step init =
      (List.range n).foldl (fun acc j => if hj : j < n then step acc (f ⟨j, hj⟩) else acc) init := by
  rw [List.foldl_map]
  have h1 : ∀ (k : ℕ) (hk : k ≤ n) (acc : β),
      ((List.finRange k).map (fun j => Fin.castLE hk j)).foldl (fun a j => step a (f j)) acc =
        (List.range k).foldl (fun a j => if hj : j < n then step a (f ⟨j, hj⟩) else a) acc := by
    intro k; induction k with
    | zero => intro _ _; simp
    | succ r ihr =>
      intro hr acc
      rw [List.finRange_succ_last, List.map_append, List.map_singleton, List.foldl_append,
        List.foldl_cons, List.foldl_nil, List.range_succ, List.foldl_append, List.foldl_cons,
        List.foldl_nil, dif_pos (by omega : r < n), List.map_map]
      exact congrArg (fun a => step a (f ⟨r, by omega⟩)) (ihr (by omega) acc)
  have hfull := h1 n le_rfl init
  have hid : (List.finRange n).map (fun j => Fin.castLE le_rfl j) = List.finRange n := by
    refine List.ext_getElem (by simp) (fun i _ _ => by simp)
  rwa [hid] at hfull

private theorem posDef_of_isHermitian_re_pos {N : ℕ} {A : LocalObs N 2} (hH : A.IsHermitian)
    (hre : ∀ v ≠ 0, 0 < (star v ⬝ᵥ (A *ᵥ v)).re) : A.PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨hH, fun v hv => ?_⟩
  have hself : star (star v ⬝ᵥ (A *ᵥ v)) = star v ⬝ᵥ (A *ᵥ v) := by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum, star_sum, star_mul', star_star]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
    have hij := congrFun (congrFun hH.eq i) j
    simp only [Matrix.conjTranspose_apply] at hij
    rw [hij]; ring
  have him : (star v ⬝ᵥ (A *ᵥ v)).im = 0 := by
    have := congrArg Complex.im hself; simp only [Complex.star_def, Complex.conj_im] at this; linarith
  rw [Complex.lt_def]
  exact ⟨hre v hv, him.symm⟩

private def buildPeriodicLayer (spec : SpinChainSpec) (period : ℕ)
    (ls : List (List (ℕ × ℕ)))
    (hlayers_valid : ∀ L ∈ ls, layerValidBool period L = true)
    (gateAlg : ∀ (li gi : ℕ), LocalObs (spec.d * spec.d) ((ls.getD li []).getD gi (0, 0)).2)
    (hgateAlg : ∀ li < ls.length, ∀ gi < (ls.getD li []).length,
      gateAlg li gi * (gateAlg li gi)ᴴ = 1 ∧ (gateAlg li gi)ᴴ * gateAlg li gi = 1 ∧
      (∀ σ τ, IsAlgComplex (gateAlg li gi σ τ)))
    (li : Fin ls.length) : PeriodicGateLayer (spec.d * spec.d) period :=
  let L := ls.getD li.val []
  have hLmem : L ∈ ls := by
    dsimp only [L]; rw [list_getD_eq_getElem _ _ li.isLt]; exact List.getElem_mem li.isLt
  have hlv := (layerValidBool_eq_true_iff period L).mp (hlayers_valid L hLmem)
  { gates := (List.finRange L.length).map (fun gi =>
      let g := L.getD gi.val (0, 0)
      have hgmem : g ∈ L := by
        dsimp only [g]; rw [list_getD_eq_getElem _ _ gi.isLt]; exact List.getElem_mem gi.isLt
      have hgb := hlv.1 g hgmem
      have hga := hgateAlg li.val li.isLt gi.val gi.isLt
      { start := g.1
        len := g.2
        hLen := hgb.1
        hStart := hgb.2.1
        hLenLe := hgb.2.2
        U := gateAlg li.val gi.val
        hU_mul_conj := hga.1
        hU_conj_mul := hga.2.1
        hU_alg := hga.2.2 })
    hDisjoint := by
      rw [List.pairwise_iff_getElem]
      intro i j hi hj hij a b
      simp only [List.length_map, List.length_finRange] at hi hj
      have ha_lt : a.val < (L.getD i (0, 0)).2 := by
        have ha := a.isLt; simp only [List.getElem_map, List.getElem_finRange] at ha; exact ha
      have hb_lt : b.val < (L.getD j (0, 0)).2 := by
        have hb := b.isLt; simp only [List.getElem_map, List.getElem_finRange] at hb; exact hb
      simp only [List.getElem_map, List.getElem_finRange, Fin.val_cast]
      have hp := (List.pairwise_iff_getElem.mp hlv.2) i j hi hj hij
      have hgi : L.getD i (0, 0) = L[i] := list_getD_eq_getElem _ _ hi
      have hgj : L.getD j (0, 0) = L[j] := list_getD_eq_getElem _ _ hj
      change ((L.getD i (0, 0)).1 + a.val) % period ≠ ((L.getD j (0, 0)).1 + b.val) % period
      rw [hgi, hgj]
      exact hp ⟨a.val, by rw [← hgi]; exact ha_lt⟩ ⟨b.val, by rw [← hgj]; exact hb_lt⟩ }

private def buildPeriodicCircuit (spec : SpinChainSpec) (period b : ℕ)
    (hPer : 1 ≤ period) (hb : 1 ≤ b) (hdvd : period ∣ b)
    (ls : List (List (ℕ × ℕ))) (hsupp : spec.r + 2 * layersMargin ls < b)
    (hlayers_valid : ∀ L ∈ ls, layerValidBool period L = true)
    (gateAlg : ∀ (li gi : ℕ), LocalObs (spec.d * spec.d) ((ls.getD li []).getD gi (0, 0)).2)
    (hgateAlg : ∀ li < ls.length, ∀ gi < (ls.getD li []).length,
      gateAlg li gi * (gateAlg li gi)ᴴ = 1 ∧ (gateAlg li gi)ᴴ * gateAlg li gi = 1 ∧
      (∀ σ τ, IsAlgComplex (gateAlg li gi σ τ))) : PeriodicCircuit spec :=
  let buildLayer := buildPeriodicLayer spec period ls hlayers_valid gateAlg hgateAlg
  have hmax_eq : ∀ (li : Fin ls.length),
      (buildLayer li).maxGateLen = layerMaxGateLen (ls.getD li.val []) := by
    intro li
    unfold PeriodicGateLayer.maxGateLen layerMaxGateLen
    congr 1
    dsimp only [buildLayer, buildPeriodicLayer]
    rw [List.map_map]
    refine List.ext_getElem (by simp) (fun j h1 h2 => ?_)
    have hj : j < (ls.getD li.val []).length := by simpa using h2
    simp only [List.getElem_map, List.getElem_finRange, Function.comp_apply, Fin.val_cast]
    exact congrArg Prod.snd (list_getD_eq_getElem _ _ hj)
  have hmargin_eq : (((List.finRange ls.length).map buildLayer).map (·.maxGateLen)).sum =
      layersMargin ls := by
    unfold layersMargin
    rw [natListSum_eq, List.map_map]
    congr 1
    refine List.ext_getElem (by simp) (fun i h1 h2 => ?_)
    have hi : i < ls.length := by simpa using h2
    simp only [List.getElem_map, List.getElem_finRange, Function.comp_apply, hmax_eq, Fin.val_cast]
    exact congrArg layerMaxGateLen (list_getD_eq_getElem _ _ hi)
  { period := period
    hPeriod := hPer
    layers := (List.finRange ls.length).map buildLayer
    b := b
    hb_pos := hb
    hb_dvd := hdvd
    hb_support := by rwa [hmargin_eq] }

private theorem getElem_eq_of_list_eq {α : Type*} {L₁ L₂ : List α} (h : L₁ = L₂)
    {j : ℕ} (h1 : j < L₁.length) (h2 : j < L₂.length) : L₁[j] = L₂[j] := by
  subst h; rfl

private theorem computedEdgeMatrix_buildPeriodicCircuit (spec : SpinChainSpec) (period b : ℕ)
    (hPer : 1 ≤ period) (hb : 1 ≤ b) (hdvd : period ∣ b)
    (ls : List (List (ℕ × ℕ))) (hsupp : spec.r + 2 * layersMargin ls < b)
    (hlayers_valid : ∀ L ∈ ls, layerValidBool period L = true)
    (gateAlg : ∀ (li gi : ℕ), LocalObs (spec.d * spec.d) ((ls.getD li []).getD gi (0, 0)).2)
    (hgateAlg : ∀ li < ls.length, ∀ gi < (ls.getD li []).length,
      gateAlg li gi * (gateAlg li gi)ᴴ = 1 ∧ (gateAlg li gi)ᴴ * gateAlg li gi = 1 ∧
      (∀ σ τ, IsAlgComplex (gateAlg li gi σ τ))) :
    let circ := buildPeriodicCircuit spec period b hPer hb hdvd ls hsupp hlayers_valid gateAlg hgateAlg
    let vU_alg := packGatesVec (spec.d * spec.d) ls gateAlg
    computedEdgeMatrix spec circ =
      computedEdgeOf (period := period) spec.hd hb ls
        (envGateMat (prependVec vU_alg (fun _ => 0)) (spec.d * spec.d)
          (totalCircuitVars (spec.d * spec.d) ls) ls) spec.p := by
  intro circ vU_alg
  let buildLayer := buildPeriodicLayer spec period ls hlayers_valid gateAlg hgateAlg
  have hmargin_eq : (circ.layers.map (·.maxGateLen)).sum = layersMargin ls := by
    dsimp only [circ, buildPeriodicCircuit]
    unfold layersMargin
    rw [natListSum_eq, List.map_map]
    congr 1
    refine List.ext_getElem (by simp) (fun i h1 h2 => ?_)
    have hi : i < ls.length := by simpa using h2
    have hLi : ls.getD i [] = ls[i] := list_getD_eq_getElem _ _ hi
    simp only [Function.comp_apply, List.getElem_map, List.getElem_finRange,
      PeriodicGateLayer.maxGateLen, layerMaxGateLen, List.map_map, buildPeriodicLayer]
    congr 1
    refine List.ext_getElem (by simp only [List.length_map, List.length_finRange, Fin.val_cast, hLi]) (fun j hj1 hj2 => ?_)
    have hj : j < (ls.getD i []).length := by simpa using hj1
    simp only [List.getElem_map, List.getElem_finRange, Function.comp_apply, Fin.val_cast]
    rw [list_getD_eq_getElem (ls.getD i []) (0, 0) hj]
    exact congrArg Prod.snd (getElem_eq_of_list_eq hLi hj (by simpa using hj2))
  have hcirc_eq : ∀ (hn3 : 0 < 3 * b),
      circuitUnitaryOnRing circ (3 * b) hn3 =
        circuitUnitaryOf (period := period) hn3 ls
          (envGateMat (prependVec vU_alg (fun _ => 0)) (spec.d * spec.d)
            (totalCircuitVars (spec.d * spec.d) ls) ls) := by
    intro hn3
    unfold circuitUnitaryOnRing circuitUnitaryOf
    change (((List.finRange ls.length).map buildLayer).foldl (fun acc layer =>
      layerUnitaryOnRing hn3 hPer layer * acc) 1) = _
    rw [foldl_finRange_map]
    suffices ∀ (xs : List ℕ) (acc : LocalObs (spec.d * spec.d) (3 * b)),
        (∀ i ∈ xs, i < ls.length) →
        xs.foldl (fun acc j => if hj : j < ls.length then
          layerUnitaryOnRing hn3 hPer (buildLayer ⟨j, hj⟩) * acc else acc) acc =
        xs.foldl (fun acc li => layerUnitaryOf (period := period) hn3 ls li
          (envGateMat (prependVec vU_alg (fun _ => 0)) (spec.d * spec.d)
            (totalCircuitVars (spec.d * spec.d) ls) ls) * acc) acc from
      this _ 1 (fun i hi => List.mem_range.mp hi)
    intro xs
    induction xs with
    | nil => intro _ _; rfl
    | cons i is ih =>
      intro acc hmem
      have hi : i < ls.length := hmem i (List.mem_cons_self ..)
      rw [List.foldl_cons, List.foldl_cons, dif_pos hi]
      have hL_eq : layerUnitaryOnRing hn3 hPer (buildLayer ⟨i, hi⟩) =
          layerUnitaryOf (period := period) hn3 ls i
            (envGateMat (prependVec vU_alg (fun _ => 0)) (spec.d * spec.d)
              (totalCircuitVars (spec.d * spec.d) ls) ls) := by
        unfold layerUnitaryOnRing layerUnitaryOf
        dsimp only [buildLayer, buildPeriodicLayer]
        rw [foldl_finRange_map]
        suffices ∀ (ys : List ℕ) (acc0 : LocalObs (spec.d * spec.d) (3 * b)),
            (∀ j ∈ ys, j < (ls.getD i []).length) →
            ys.foldl (fun acc0 j => if hj : j < (ls.getD i []).length then
              (List.range (3 * b / period)).foldl (fun acc' q =>
                acc' * embedOnRing hn3 ⟨(q * period + ((ls.getD i []).getD j (0, 0)).1) % (3 * b), Nat.mod_lt _ hn3⟩
                  (gateAlg i j)) acc0 else acc0) acc0 =
            ys.foldl (fun acc0 gi => (List.range (3 * b / period)).foldl (fun acc' q =>
              acc' * embedOnRing hn3 ⟨(q * period + ((ls.getD i []).getD gi (0, 0)).1) % (3 * b), Nat.mod_lt _ hn3⟩
                (envGateMat (prependVec vU_alg (fun _ => 0)) (spec.d * spec.d)
                  (totalCircuitVars (spec.d * spec.d) ls) ls i gi)) acc0) acc0 from
          this _ 1 (fun j hj => List.mem_range.mp hj)
        intro ys
        induction ys with
        | nil => intro _ _; rfl
        | cons j js ihj =>
          intro acc0 hmemy
          have hj : j < (ls.getD i []).length := hmemy j (List.mem_cons_self ..)
          rw [List.foldl_cons, List.foldl_cons, dif_pos hj]
          have hUeq : gateAlg i j =
              envGateMat (prependVec vU_alg (fun _ => 0)) (spec.d * spec.d)
                (totalCircuitVars (spec.d * spec.d) ls) ls i j :=
            (envGateMat_packGatesVec (spec.d * spec.d) ls gateAlg hi hj).symm
          rw [hUeq]
          exact ihj _ (fun x hx => hmemy x (List.mem_cons_of_mem _ hx))
      rw [hL_eq]
      exact ih _ (fun x hx => hmem x (List.mem_cons_of_mem _ hx))
  show (fun σ τ : Fin 2 → Fin ((spec.d * spec.d) ^ b) => computedEdgeMatrix spec circ σ τ) =
    (fun σ τ : Fin 2 → Fin ((spec.d * spec.d) ^ b) => computedEdgeOf (period := period) spec.hd hb ls
      (envGateMat (prependVec vU_alg (fun _ => 0)) (spec.d * spec.d)
        (totalCircuitVars (spec.d * spec.d) ls) ls) spec.p σ τ)
  funext σ τ
  rw [computedEdgeOf_apply]
  unfold computedEdgeMatrix
  have hraw_eq : (∑ x : Fin circ.b,
      circuitUnitaryOnRing circ (3 * circ.b) (three_mul_b_pos circ) *
      embedOnRing (three_mul_b_pos circ) ⟨((circ.layers.map (·.maxGateLen)).sum + x.val) % (3 * circ.b), Nat.mod_lt _ (three_mul_b_pos circ)⟩
        (doubledInteraction spec) *
      (circuitUnitaryOnRing circ (3 * circ.b) (three_mul_b_pos circ))ᴴ) =
    ∑ x : Fin b,
      circuitUnitaryOf (period := period) (three_mul_b_pos circ) ls
        (envGateMat (prependVec vU_alg (fun _ => 0)) (spec.d * spec.d)
          (totalCircuitVars (spec.d * spec.d) ls) ls) *
      embedOnRing (three_mul_b_pos circ) ⟨(layersMargin ls + x.val) % (3 * b), Nat.mod_lt _ (three_mul_b_pos circ)⟩
        (doubledInteractionOf spec.p) *
      (circuitUnitaryOf (period := period) (three_mul_b_pos circ) ls
        (envGateMat (prependVec vU_alg (fun _ => 0)) (spec.d * spec.d)
          (totalCircuitVars (spec.d * spec.d) ls) ls))ᴴ := by
    refine Finset.sum_congr rfl (fun x _ => ?_)
    have hcirc_eq' : circuitUnitaryOnRing circ (3 * circ.b) (three_mul_b_pos circ) =
        circuitUnitaryOf (period := period) (three_mul_b_pos circ) ls
          (envGateMat (prependVec vU_alg (fun _ => 0)) (spec.d * spec.d)
            (totalCircuitVars (spec.d * spec.d) ls) ls) := hcirc_eq (three_mul_b_pos circ)
    rw [hcirc_eq', doubledInteractionOf_spec]
    congr 2; congr 1; apply Fin.ext
    change ((circ.layers.map (·.maxGateLen)).sum + x.val) % (3 * b) = (layersMargin ls + x.val) % (3 * b)
    rw [hmargin_eq]
  by_cases hst : σ = τ
  · subst hst
    change _ - _ * (1 : LocalObs ((spec.d * spec.d) ^ b) 2) σ σ = _
    rw [if_pos rfl, Matrix.one_apply_eq, mul_one, hraw_eq]; rfl
  · change _ - _ * (1 : LocalObs ((spec.d * spec.d) ^ b) 2) σ τ = _
    rw [if_neg hst, Matrix.one_apply_ne hst, mul_zero, sub_zero, hraw_eq]; rfl

private theorem exists_periodicCircuit_of_alg_gates (spec : SpinChainSpec) (period b : ℕ)
    (hPer : 1 ≤ period) (hb : 1 ≤ b) (hdvd : period ∣ b)
    (ls : List (List (ℕ × ℕ))) (hsupp : spec.r + 2 * layersMargin ls < b)
    (hlayers_valid : ∀ L ∈ ls, layerValidBool period L = true)
    (gateAlg : ∀ (li gi : ℕ), LocalObs (spec.d * spec.d) ((ls.getD li []).getD gi (0, 0)).2)
    (hgateAlg : ∀ li < ls.length, ∀ gi < (ls.getD li []).length,
      gateAlg li gi * (gateAlg li gi)ᴴ = 1 ∧ (gateAlg li gi)ᴴ * gateAlg li gi = 1 ∧
      (∀ σ τ, IsAlgComplex (gateAlg li gi σ τ))) :
    ∃ (circ : PeriodicCircuit spec) (hb_eq : circ.b = b),
      hb_eq ▸ computedEdgeMatrix spec circ =
        computedEdgeOf (period := period) spec.hd hb ls
          (envGateMat (prependVec (packGatesVec (spec.d * spec.d) ls gateAlg) (fun _ => 0))
            (spec.d * spec.d) (totalCircuitVars (spec.d * spec.d) ls) ls) spec.p :=
  ⟨buildPeriodicCircuit spec period b hPer hb hdvd ls hsupp hlayers_valid gateAlg hgateAlg, rfl,
   computedEdgeMatrix_buildPeriodicCircuit spec period b hPer hb hdvd ls hsupp hlayers_valid gateAlg hgateAlg⟩

private theorem hasFiniteCertificate_of_alg_gates (spec : SpinChainSpec) (h : ℚ) (hh : 0 < h)
    (period b m : ℕ) (hPer : 1 ≤ period) (hb : 1 ≤ b) (hdvd : period ∣ b) (hm : 2 ≤ m)
    (ls : List (List (ℕ × ℕ))) (hsupp : spec.r + 2 * layersMargin ls < b)
    (hlayers_valid : ∀ L ∈ ls, layerValidBool period L = true)
    (Mq Eq Kq Gq : ℚ) (hMq : 0 < Mq) (hEq : 0 < Eq) (hKq : 0 < Kq) (hhg : h < Gq)
    (hstab : (Eq : ℝ) * flowConstC (Mq : ℝ) (h : ℝ) < min 1 ((Kq : ℝ) * (1 - (h : ℝ) / (Gq : ℝ))))
    (gateAlg : ∀ (li gi : ℕ), LocalObs (spec.d * spec.d) ((ls.getD li []).getD gi (0, 0)).2)
    (hgateAlg : ∀ li < ls.length, ∀ gi < (ls.getD li []).length,
      gateAlg li gi * (gateAlg li gi)ᴴ = 1 ∧ (gateAlg li gi)ᴴ * gateAlg li gi = 1 ∧
      (∀ σ τ, IsAlgComplex (gateAlg li gi σ τ)))
    (hQ1 : ∀ v : (Fin 2 → Fin ((spec.d * spec.d) ^ b)) → ℂ, v ≠ 0 →
      0 < (star v ⬝ᵥ (((Mq : ℝ) : ℂ) • 1 - vacuumFreeEdge (block_dim_pos (b := b) spec.hd)
        (computedEdgeOf (period := period) spec.hd hb ls
          (envGateMat (prependVec (packGatesVec (spec.d * spec.d) ls gateAlg) (fun _ => 0))
            (spec.d * spec.d) (totalCircuitVars (spec.d * spec.d) ls) ls) spec.p)) *ᵥ v).re)
    (hQ2 : ∀ v : (Fin 2 → Fin ((spec.d * spec.d) ^ b)) → ℂ, v ≠ 0 →
      0 < (star v ⬝ᵥ (((Mq : ℝ) : ℂ) • 1 + vacuumFreeEdge (block_dim_pos (b := b) spec.hd)
        (computedEdgeOf (period := period) spec.hd hb ls
          (envGateMat (prependVec (packGatesVec (spec.d * spec.d) ls gateAlg) (fun _ => 0))
            (spec.d * spec.d) (totalCircuitVars (spec.d * spec.d) ls) ls) spec.p)) *ᵥ v).re)
    (hZ_alg : ∑ σ : Fin 2 → Fin ((spec.d * spec.d) ^ b),
      ‖residualVacVec (block_dim_pos (b := b) spec.hd)
        (computedEdgeOf (period := period) spec.hd hb ls
          (envGateMat (prependVec (packGatesVec (spec.d * spec.d) ls gateAlg) (fun _ => 0))
            (spec.d * spec.d) (totalCircuitVars (spec.d * spec.d) ls) ls) spec.p) σ‖ ^ 2 < (Eq : ℝ) ^ 2)
    (hWin_alg : ∀ ψ : (Fin m → Fin ((spec.d * spec.d) ^ b)) → ℂ, ψ ≠ 0 →
      ψ (fun _ => ⟨0, block_dim_pos (b := b) spec.hd⟩) = 0 →
      0 < (star ψ ⬝ᵥ ((windowOp (block_dim_pos (b := b) spec.hd) m hm
        (vacuumFreeEdge (block_dim_pos (b := b) spec.hd)
          (computedEdgeOf (period := period) spec.hd hb ls
            (envGateMat (prependVec (packGatesVec (spec.d * spec.d) ls gateAlg) (fun _ => 0))
              (spec.d * spec.d) (totalCircuitVars (spec.d * spec.d) ls) ls) spec.p)) -
        ((Gq : ℝ) : ℂ) • windowNonVacProj (block_dim_pos (b := b) spec.hd) m -
        ((((Kq : ℝ) + 2 * (Mq : ℝ) / (m : ℝ)) : ℝ) : ℂ) •
          windowDefectOp (block_dim_pos (b := b) spec.hd) m) *ᵥ ψ)).re) :
    HasFiniteCertificate spec h := by
  obtain ⟨circ, hb_eq, hedge_eq⟩ := exists_periodicCircuit_of_alg_gates spec period b hPer hb hdvd ls
    hsupp hlayers_valid gateAlg hgateAlg
  rcases hb_eq with rfl
  dsimp only at hedge_eq
  have hj_herm : (vacuumFreeEdge (block_dim_pos (b := circ.b) spec.hd) (computedEdgeMatrix spec circ)).IsHermitian := by
    rw [hedge_eq]
    exact isHermitian_vacuumFreeEdge _ (isHermitian_computedEdgeOf spec.hd hb _ _ spec.hp_herm)
  refine ⟨{
    hh := hh
    circ := circ
    m := m
    hm := hm
    M := Mq
    ε := Eq
    k := Kq
    g := Gq
    hM := hMq
    hε := hEq
    hk := hKq
    hg := hhg
    hj_norm := by
      constructor
      · refine posDef_of_isHermitian_re_pos ?_ (by rw [hedge_eq]; exact hQ1)
        rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
          Complex.star_def, Complex.conj_ofReal, hj_herm.eq]
      · refine posDef_of_isHermitian_re_pos ?_ (by rw [hedge_eq]; exact hQ2)
        rw [Matrix.IsHermitian, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
          Complex.star_def, Complex.conj_ofReal, hj_herm.eq]
    hz_norm := by rw [hedge_eq]; exact hZ_alg
    h_stab := hstab
    h_window := by rw [hedge_eq]; exact hWin_alg }⟩

set_option maxHeartbeats 400000 in
private theorem canonical_lower_sound_of_k (spec : SpinChainSpec) (h : ℚ) (hh : 0 < h) (k : ℕ)
    (hD_eq : lD k = spec.d) (hR_eq : lR k = spec.r) (hH_eq : lHCode k = codeRat h)
    (hguard : lowerGuardBool k = true)
    (hb : 1 ≤ lB k) (hm : 2 ≤ lM k)
    (vU : Fin (totalCircuitVars (spec.d * spec.d) (lLayers k)) → ℝ)
    (hU_unit : ∀ li < (lLayers k).length, ∀ gi < ((lLayers k).getD li []).length,
      let gateU := envGateMat (prependVec vU (fun _ => 0)) (spec.d * spec.d)
        (totalCircuitVars (spec.d * spec.d) (lLayers k)) (lLayers k)
      gateU li gi * (gateU li gi)ᴴ = 1 ∧ (gateU li gi)ᴴ * gateU li gi = 1)
    (hspec_p :
      let hD : 0 < (spec.d * spec.d) ^ lB k := block_dim_pos spec.hd
      let Mval : ℝ := ((posRatNum (lPM k) : ℚ) / (posRatDen (lPM k) : ℚ) : ℚ)
      let Eval : ℝ := ((posRatNum (lPE k) : ℚ) / (posRatDen (lPE k) : ℚ) : ℚ)
      let Kval : ℝ := ((posRatNum (lPK k) : ℚ) / (posRatDen (lPK k) : ℚ) : ℚ)
      let Gval : ℝ := ((posRatNum (lPG k) : ℚ) / (posRatDen (lPG k) : ℚ) : ℚ)
      let gateU := envGateMat (prependVec vU (fun _ => 0)) (spec.d * spec.d)
        (totalCircuitVars (spec.d * spec.d) (lLayers k)) (lLayers k)
      let aOp := computedEdgeOf (period := lPeriod k) spec.hd hb (lLayers k) gateU spec.p
      let jOp := vacuumFreeEdge hD aOp
      let zVec := residualVacVec hD aOp
      let diff := windowOp hD (lM k) hm jOp - (Gval : ℂ) • windowNonVacProj hD (lM k) -
        (((Kval + 2 * Mval / (lM k : ℝ)) : ℝ) : ℂ) • windowDefectOp hD (lM k)
      (((Mval : ℂ) • 1 - jOp).PosDef) ∧
      (((Mval : ℂ) • 1 + jOp).PosDef) ∧
      (∑ σ : Fin 2 → Fin ((spec.d * spec.d) ^ lB k), ‖zVec σ‖ ^ 2 < Eval ^ 2) ∧
      (∀ ψ : (Fin (lM k) → Fin ((spec.d * spec.d) ^ lB k)) → ℂ, ψ ≠ 0 → ψ (fun _ => ⟨0, hD⟩) = 0 →
        0 < (star ψ ⬝ᵥ (diff *ᵥ ψ)).re)) :
    HasFiniteCertificate spec h := by
  have hguard' := hguard
  unfold lowerGuardBool at hguard'
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hguard'
  have hPer : 1 ≤ lPeriod k := hguard'.1.1.1.1.1.1.1.1.1.1.2
  have hdvd : lPeriod k ∣ lB k := Nat.dvd_of_mod_eq_zero hguard'.1.1.1.1.1.1.1.1.2
  have hsupp : spec.r + 2 * layersMargin (lLayers k) < lB k := hR_eq ▸ hguard'.1.1.1.1.1.1.2
  have hlayers_valid : ∀ L ∈ lLayers k, layerValidBool (lPeriod k) L = true := by
    have h := hguard'.1.1.1.1.1.2
    rw [boolListAll_eq, List.all_map, List.all_eq_true] at h
    intro L hL; exact h L hL
  have hstab_b : stabCheckNat ((Nat.unpair (lHCode k)).1 / 2) (Nat.unpair (lHCode k)).2
      (posRatNum (lPM k)) (posRatDen (lPM k))
      (posRatNum (lPE k)) (posRatDen (lPE k))
      (posRatNum (lPK k)) (posRatDen (lPK k))
      (posRatNum (lPG k)) (posRatDen (lPG k)) = true := hguard'.2
  let Mq : ℚ := (posRatNum (lPM k) : ℚ) / (posRatDen (lPM k) : ℚ)
  let Eq : ℚ := (posRatNum (lPE k) : ℚ) / (posRatDen (lPE k) : ℚ)
  let Kq : ℚ := (posRatNum (lPK k) : ℚ) / (posRatDen (lPK k) : ℚ)
  let Gq : ℚ := (posRatNum (lPG k) : ℚ) / (posRatDen (lPG k) : ℚ)
  have hMq_pos : 0 < Mq := div_pos (Nat.cast_pos.mpr (Nat.succ_pos _)) (Nat.cast_pos.mpr (Nat.succ_pos _))
  have hEq_pos : 0 < Eq := div_pos (Nat.cast_pos.mpr (Nat.succ_pos _)) (Nat.cast_pos.mpr (Nat.succ_pos _))
  have hKq_pos : 0 < Kq := div_pos (Nat.cast_pos.mpr (Nat.succ_pos _)) (Nat.cast_pos.mpr (Nat.succ_pos _))
  obtain ⟨hhN_eq, hhD_eq, hhN_pos, hhR_eq⟩ := codeRat_pos_unpair hh
  rw [hH_eq, hhN_eq, hhD_eq] at hstab_b
  have hposD : ∀ x, 0 < posRatDen x := fun _ => Nat.succ_pos _
  have hposN : ∀ x, 0 < posRatNum x := fun _ => Nat.succ_pos _
  have hstab_R := (stabCheckNat_eq_true_iff hhN_pos h.den_pos (hposD _) (hposD _)
    (hposD _) (hposN _) (hposD _)).mp hstab_b
  rw [hhR_eq] at hstab_R
  have hhg : h < Gq := by
    have h1 : (h : ℝ) < (Gq : ℝ) := by
      have hGR : (Gq : ℝ) = (posRatNum (lPG k) : ℝ) / (posRatDen (lPG k) : ℝ) := by simp [Gq]
      rw [hGR]; exact hstab_R.1
    exact_mod_cast h1
  obtain ⟨hPD1, hPD2, hZ, hWin⟩ := hspec_p
  have hOpen := strict_cert_ineqs_open (d := spec.d) (r := spec.r) (period := lPeriod k)
    (b := lB k) (m := lM k) spec.hd hb hm (lLayers k) (Mq : ℝ) (Eq : ℝ) (Kq : ℝ) (Gq : ℝ)
  have hp_of : Matrix.of (fun σ τ => spec.p σ τ) = spec.p := rfl
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.isOpen_iff.mp hOpen (vU, fun σ τ => spec.p σ τ)
    ⟨fun v hv => by dsimp only; rw [hp_of]; exact (Complex.lt_def.mp ((Matrix.posDef_iff_dotProduct_mulVec.mp hPD1).2 hv)).1,
      fun v hv => by dsimp only; rw [hp_of]; exact (Complex.lt_def.mp ((Matrix.posDef_iff_dotProduct_mulVec.mp hPD2).2 hv)).1,
      by dsimp only; rw [hp_of]; exact hZ,
      fun ψ hne h0 => by dsimp only; rw [hp_of]; exact hWin ψ hne h0⟩
  have hex_alg : ∀ (li gi : ℕ), ∃ G : LocalObs (spec.d * spec.d) (((lLayers k).getD li []).getD gi (0, 0)).2,
      (li < (lLayers k).length → gi < ((lLayers k).getD li []).length →
        G * Gᴴ = 1 ∧ Gᴴ * G = 1 ∧
        (∀ σ τ, IsAlgComplex (G σ τ)) ∧
        (∀ σ τ, ‖G σ τ - envGateMat (prependVec vU (fun _ => 0)) (spec.d * spec.d)
          (totalCircuitVars (spec.d * spec.d) (lLayers k)) (lLayers k) li gi σ τ‖ < δ)) := by
    intro li gi
    by_cases hli : li < (lLayers k).length
    · by_cases hgi : gi < ((lLayers k).getD li []).length
      · obtain ⟨h1, h2⟩ := hU_unit li hli gi hgi
        obtain ⟨G, hG1, hG2, hGalg, hGcl⟩ := exists_algebraic_unitary_close _ h1 h2 hδ_pos
        exact ⟨G, fun _ _ => ⟨hG1, hG2, hGalg, hGcl⟩⟩
      · exact ⟨1, fun _ h => absurd h hgi⟩
    · exact ⟨1, fun h _ => absurd h hli⟩
  choose gateAlg hgateAlg using hex_alg
  let vU_alg := packGatesVec (spec.d * spec.d) (lLayers k) gateAlg
  have hdist : dist (vU_alg, fun σ τ => spec.p σ τ) (vU, fun σ τ => spec.p σ τ) < δ := by
    rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
    rw [← envGateMat_eq_packGatesVec (spec.d * spec.d) (lLayers k) vU]
    exact dist_packGatesVec_lt (spec.d * spec.d) (lLayers k) gateAlg _ hδ_pos
      (fun li hli gi hgi => (hgateAlg li gi hli hgi).2.2.2)
  obtain ⟨hQ1, hQ2, hZ_alg, hWin_alg⟩ := hδ_ball (Metric.mem_ball.mpr hdist)
  dsimp only at hQ1 hQ2 hZ_alg hWin_alg
  rw [hp_of] at hQ1 hQ2 hZ_alg hWin_alg
  have hga_ok : ∀ li < (lLayers k).length, ∀ gi < ((lLayers k).getD li []).length,
      gateAlg li gi * (gateAlg li gi)ᴴ = 1 ∧ (gateAlg li gi)ᴴ * gateAlg li gi = 1 ∧
      (∀ σ τ, IsAlgComplex (gateAlg li gi σ τ)) := fun li hli gi hgi =>
    let h := hgateAlg li gi hli hgi
    ⟨h.1, h.2.1, h.2.2.1⟩
  have hstab_q : (Eq : ℝ) * flowConstC (Mq : ℝ) (h : ℝ) < min 1 ((Kq : ℝ) * (1 - (h : ℝ) / (Gq : ℝ))) := by
    have hMR : (Mq : ℝ) = (posRatNum (lPM k) : ℝ) / (posRatDen (lPM k) : ℝ) := by simp [Mq]
    have hER : (Eq : ℝ) = (posRatNum (lPE k) : ℝ) / (posRatDen (lPE k) : ℝ) := by simp [Eq]
    have hKR : (Kq : ℝ) = (posRatNum (lPK k) : ℝ) / (posRatDen (lPK k) : ℝ) := by simp [Kq]
    have hGR : (Gq : ℝ) = (posRatNum (lPG k) : ℝ) / (posRatDen (lPG k) : ℝ) := by simp [Gq]
    rw [hMR, hER, hKR, hGR]
    exact hstab_R.2
  exact hasFiniteCertificate_of_alg_gates spec h hh (lPeriod k) (lB k) (lM k) hPer hb hdvd hm
    (lLayers k) hsupp hlayers_valid Mq Eq Kq Gq hMq_pos hEq_pos hKq_pos hhg hstab_q
    gateAlg hga_ok hQ1 hQ2 hZ_alg hWin_alg

private theorem canonical_lower_sound (rcf : RCFDecider) (spec : SpinChainSpec)
    (name : EntryName spec.d spec.r) (hname : NamesInteraction spec name)
    (h : ℚ) (hh : 0 < h) :
    (∃ t : ℕ, rcf.decide (canonicalEncodeLower spec.d spec.r (name.box t) h t) = true) →
      HasFiniteCertificate spec h := by
  rintro ⟨t, ht⟩
  rw [rcf.sound_complete] at ht
  change holdsCode (fun _ => 0) (encodeLowerCode ((((spec.d, spec.r), codeBoxTable spec.d spec.r (name.box t)), codeRat h), t)) at ht
  obtain ⟨hguard, vU, hU_unit, hforall_p⟩ := (holdsCode_encodeLowerCode_iff spec.d spec.r (name.box t) h t).mp ht
  have hD_eq : lD (Nat.pair (Nat.pair spec.d spec.r) (Nat.pair (codeRat h) t)) = spec.d := by simp [lD]
  have hR_eq : lR (Nat.pair (Nat.pair spec.d spec.r) (Nat.pair (codeRat h) t)) = spec.r := by simp [lR]
  have hH_eq : lHCode (Nat.pair (Nat.pair spec.d spec.r) (Nat.pair (codeRat h) t)) = codeRat h := by simp [lHCode]
  exact canonical_lower_sound_of_k spec h hh _ hD_eq hR_eq hH_eq hguard _ _ vU hU_unit
    (hforall_p spec.p (hname t) spec.hp_herm)

set_option maxHeartbeats 400000 in
private theorem canonical_lower_complete (rcf : RCFDecider) (spec : SpinChainSpec)
    (name : EntryName spec.d spec.r) (hname : NamesInteraction spec name)
    (h : ℚ) (hh : 0 < h) :
    HasFiniteCertificate spec h →
      ∃ t : ℕ, rcf.decide (canonicalEncodeLower spec.d spec.r (name.box t) h t) = true := by
  rintro ⟨cert⟩
  let circ := cert.circ
  let ls : List (List (ℕ × ℕ)) := circ.layers.map (fun L => L.gates.map (fun g => (g.start, g.len)))
  let encPosRat (q : ℚ) : ℕ := Nat.pair (q.num.toNat - 1) (q.den - 1)
  have henc_pos : ∀ {q : ℚ}, 0 < q →
      posRatNum (encPosRat q) = q.num.toNat ∧
      posRatDen (encPosRat q) = q.den ∧
      Nat.Coprime (posRatNum (encPosRat q)) (posRatDen (encPosRat q)) ∧
      ((posRatNum (encPosRat q) : ℚ) / (posRatDen (encPosRat q) : ℚ) = q) := by
    intro q hq
    have hnum_pos : 0 < q.num := Rat.num_pos.mpr hq
    have hden_pos : 0 < q.den := q.den_pos
    have hn_pos : 0 < q.num.toNat := by omega
    have hn_eq : posRatNum (encPosRat q) = q.num.toNat := by
      simp [posRatNum, encPosRat]; omega
    have hd_eq : posRatDen (encPosRat q) = q.den := by
      simp [posRatDen, encPosRat]; omega
    refine ⟨hn_eq, hd_eq, ?_, ?_⟩
    · rw [hn_eq, hd_eq]
      have habs : q.num.natAbs = q.num.toNat := by
        have h1 : (q.num.natAbs : ℤ) = q.num := Int.natAbs_of_nonneg (le_of_lt hnum_pos)
        have h2 : (q.num.toNat : ℤ) = q.num := Int.toNat_of_nonneg (le_of_lt hnum_pos)
        omega
      simpa [habs] using q.reduced
    · rw [hn_eq, hd_eq]
      have h1 : (q.num.toNat : ℚ) = (q.num : ℚ) := by
        exact_mod_cast Int.toNat_of_nonneg (le_of_lt hnum_pos)
      rw [h1, Rat.num_div_den]
  let patIdx : ℕ :=
    Nat.pair (Nat.pair circ.period (Nat.pair circ.b cert.m))
      (Nat.pair (Nat.pair (encPosRat cert.M) (Nat.pair (encPosRat cert.ε)
        (Nat.pair (encPosRat cert.k) (encPosRat cert.g)))) (Encodable.encode ls))
  let gateCert : ∀ (li gi : ℕ), LocalObs (spec.d * spec.d) ((ls.getD li []).getD gi (0, 0)).2 := fun li gi =>
    if hli : li < circ.layers.length then
      let L := circ.layers[li]
      if hgi : gi < L.gates.length then
        let g := L.gates[gi]
        have hlen_eq : g.len = ((ls.getD li []).getD gi (0, 0)).2 := by
          have h1 : ls.getD li [] = L.gates.map (fun g => (g.start, g.len)) := by
            rw [list_getD_eq_getElem _ _ (by simp [ls, hli])]; simp [ls, L]
          rw [h1, list_getD_eq_getElem _ _ (by simp [hgi])]; simp [g]
        hlen_eq ▸ g.U
      else 1
    else 1
  let vU_cert := packGatesVec (spec.d * spec.d) ls gateCert
  have hmargin_cert : layersMargin ls = (circ.layers.map (·.maxGateLen)).sum := by
    unfold layersMargin
    rw [natListSum_eq, List.map_map]
    congr 1
    refine List.map_congr_left (fun L _ => ?_)
    simp [layerMaxGateLen, PeriodicGateLayer.maxGateLen, List.map_map, Function.comp_def]
  have hcast_unit : ∀ {n₁ n₂ : ℕ} (he : n₁ = n₂) (M : LocalObs (spec.d * spec.d) n₁),
      M * Mᴴ = 1 ∧ Mᴴ * M = 1 → (he ▸ M) * (he ▸ M)ᴴ = 1 ∧ (he ▸ M)ᴴ * (he ▸ M) = 1 := by
    intro n₁ n₂ he M hM; cases he; exact hM
  have hgate_cert_unit : ∀ li < ls.length, ∀ gi < (ls.getD li []).length,
      gateCert li gi * (gateCert li gi)ᴴ = 1 ∧ (gateCert li gi)ᴴ * gateCert li gi = 1 := by
    intro li hli gi hgi
    have hli' : li < circ.layers.length := by simpa [ls] using hli
    have hL_eq : ls.getD li [] = (circ.layers[li]).gates.map (fun g => (g.start, g.len)) := by
      rw [list_getD_eq_getElem _ _ hli]; simp [ls]
    have hgi' : gi < (circ.layers[li]).gates.length := by rw [hL_eq, List.length_map] at hgi; exact hgi
    dsimp only [gateCert]
    rw [dif_pos hli', dif_pos hgi']
    exact hcast_unit _ _ ⟨((circ.layers[li]).gates[gi]).hU_mul_conj, ((circ.layers[li]).gates[gi]).hU_conj_mul⟩
  have hedge_cert : computedEdgeOf (period := circ.period) spec.hd circ.hb_pos ls
      (envGateMat (prependVec vU_cert (fun _ => 0)) (spec.d * spec.d)
        (totalCircuitVars (spec.d * spec.d) ls) ls) spec.p = computedEdgeMatrix spec circ := by
    have hcirc_eq : ∀ (hn3 : 0 < 3 * circ.b),
        circuitUnitaryOf (period := circ.period) hn3 ls
          (envGateMat (prependVec vU_cert (fun _ => 0)) (spec.d * spec.d)
            (totalCircuitVars (spec.d * spec.d) ls) ls) =
        circuitUnitaryOnRing circ (3 * circ.b) hn3 := by
      intro hn3
      unfold circuitUnitaryOf circuitUnitaryOnRing
      have hfold_idx : ∀ {α β : Type} (L : List α) (step : β → α → β) (init : β),
          L.foldl step init = (List.range L.length).foldl (fun acc i => if hi : i < L.length then step acc L[i] else acc) init := by
        intro α β L step init
        have hgen : ∀ (k : ℕ) (hk : k ≤ L.length) (acc : β),
            (L.take k).foldl step acc =
              (List.range k).foldl (fun a i => if hi : i < L.length then step a L[i] else a) acc := by
          intro k; induction k with
          | zero => intro _ _; simp
          | succ r ihr =>
            intro hr acc
            rw [List.take_succ_eq_append_getElem (by omega : r < L.length), List.foldl_append,
              List.foldl_cons, List.foldl_nil, List.range_succ, List.foldl_append, List.foldl_cons,
              List.foldl_nil, dif_pos (by omega : r < L.length), ihr (by omega) acc]
        simpa using hgen L.length le_rfl init
      rw [hfold_idx circ.layers]
      have hlen_ls : ls.length = circ.layers.length := by simp [ls]
      rw [hlen_ls]
      suffices ∀ (xs : List ℕ) (acc : LocalObs (spec.d * spec.d) (3 * circ.b)),
          (∀ li ∈ xs, li < circ.layers.length) →
          xs.foldl (fun a li => layerUnitaryOf (period := circ.period) hn3 ls li
            (envGateMat (prependVec vU_cert (fun _ => 0)) (spec.d * spec.d)
              (totalCircuitVars (spec.d * spec.d) ls) ls) * a) acc =
          xs.foldl (fun a li => if hli : li < circ.layers.length then
            layerUnitaryOnRing hn3 circ.hPeriod circ.layers[li] * a else a) acc from
        this _ 1 (fun i hi => List.mem_range.mp hi)
      intro xs
      induction xs with
      | nil => intro _ _; rfl
      | cons li lis ih =>
        intro acc hmem
        have hli : li < circ.layers.length := hmem li (List.mem_cons_self ..)
        rw [List.foldl_cons, List.foldl_cons, dif_pos hli]
        have hL_eq : layerUnitaryOf (period := circ.period) hn3 ls li
            (envGateMat (prependVec vU_cert (fun _ => 0)) (spec.d * spec.d)
              (totalCircuitVars (spec.d * spec.d) ls) ls) =
            layerUnitaryOnRing hn3 circ.hPeriod circ.layers[li] := by
          unfold layerUnitaryOf layerUnitaryOnRing
          rw [hfold_idx (circ.layers[li]).gates]
          have hLget : ls.getD li [] = (circ.layers[li]).gates.map (fun g => (g.start, g.len)) := by
            rw [list_getD_eq_getElem _ _ (by simp [ls, hli])]; simp [ls]
          have hLlen : (ls.getD li []).length = (circ.layers[li]).gates.length := by rw [hLget, List.length_map]
          rw [hLlen]
          suffices ∀ (ys : List ℕ) (a0 : LocalObs (spec.d * spec.d) (3 * circ.b)),
              (∀ gi ∈ ys, gi < (circ.layers[li]).gates.length) →
              ys.foldl (fun a gi => (List.range (3 * circ.b / circ.period)).foldl (fun a' q =>
                a' * embedOnRing hn3 ⟨(q * circ.period + ((ls.getD li []).getD gi (0, 0)).1) % (3 * circ.b), Nat.mod_lt _ hn3⟩
                  (envGateMat (prependVec vU_cert (fun _ => 0)) (spec.d * spec.d)
                    (totalCircuitVars (spec.d * spec.d) ls) ls li gi)) a) a0 =
              ys.foldl (fun a gi => if hgi : gi < (circ.layers[li]).gates.length then
                (List.range (3 * circ.b / circ.period)).foldl (fun a' q =>
                  a' * embedOnRing hn3 ⟨(q * circ.period + ((circ.layers[li]).gates[gi]).start) % (3 * circ.b), Nat.mod_lt _ hn3⟩
                    ((circ.layers[li]).gates[gi]).U) a else a) a0 from
            this _ 1 (fun j hj => List.mem_range.mp hj)
          intro ys
          induction ys with
          | nil => intro _ _; rfl
          | cons gi gis ihy =>
            intro a0 hmemy
            have hgi : gi < (circ.layers[li]).gates.length := hmemy gi (List.mem_cons_self ..)
            rw [List.foldl_cons, List.foldl_cons, dif_pos hgi]
            have henv : envGateMat (prependVec vU_cert (fun _ => 0)) (spec.d * spec.d)
                (totalCircuitVars (spec.d * spec.d) ls) ls li gi = gateCert li gi :=
              envGateMat_packGatesVec (spec.d * spec.d) ls gateCert (by simp [ls, hli]) (by rw [hLlen]; exact hgi)
            have hg_get : (ls.getD li []).getD gi (0, 0) = (((circ.layers[li]).gates[gi]).start, ((circ.layers[li]).gates[gi]).len) := by
              rw [hLget, list_getD_eq_getElem _ _ (by simp [hgi])]; simp
            have hemb_cast : ∀ {n₁ n₂ : ℕ} (he : n₁ = n₂) (pos : Fin (3 * circ.b)) (M : LocalObs (spec.d * spec.d) n₁),
                embedOnRing hn3 pos (he ▸ M) = embedOnRing hn3 pos M := by
              intro n₁ n₂ he pos M; cases he; rfl
            have hemb_eq : ∀ q,
                embedOnRing hn3 ⟨(q * circ.period + ((ls.getD li []).getD gi (0, 0)).1) % (3 * circ.b), Nat.mod_lt _ hn3⟩
                  (envGateMat (prependVec vU_cert (fun _ => 0)) (spec.d * spec.d)
                    (totalCircuitVars (spec.d * spec.d) ls) ls li gi) =
                embedOnRing hn3 ⟨(q * circ.period + ((circ.layers[li]).gates[gi]).start) % (3 * circ.b), Nat.mod_lt _ hn3⟩
                  ((circ.layers[li]).gates[gi]).U := by
              intro q
              rw [henv]
              dsimp only [gateCert]
              rw [dif_pos hli, dif_pos hgi, hemb_cast]
              have hstart : ((ls.getD li []).getD gi (0, 0)).1 = ((circ.layers[li]).gates[gi]).start := by rw [hg_get]
              congr 1; apply Fin.ext; dsimp only; rw [hstart]
            have hfold_q : ∀ (qs : List ℕ) (a1 : LocalObs (spec.d * spec.d) (3 * circ.b)),
                qs.foldl (fun a' q => a' * embedOnRing hn3 ⟨(q * circ.period + ((ls.getD li []).getD gi (0, 0)).1) % (3 * circ.b), Nat.mod_lt _ hn3⟩
                  (envGateMat (prependVec vU_cert (fun _ => 0)) (spec.d * spec.d)
                    (totalCircuitVars (spec.d * spec.d) ls) ls li gi)) a1 =
                qs.foldl (fun a' q => a' * embedOnRing hn3 ⟨(q * circ.period + ((circ.layers[li]).gates[gi]).start) % (3 * circ.b), Nat.mod_lt _ hn3⟩
                  ((circ.layers[li]).gates[gi]).U) a1 := by
              intro qs; induction qs with
              | nil => intro _; rfl
              | cons q qs' ihq => intro a1; rw [List.foldl_cons, List.foldl_cons, hemb_eq q, ihq]
            rw [hfold_q]
            exact ihy _ (fun x hx => hmemy x (List.mem_cons_of_mem _ hx))
        rw [hL_eq]
        exact ih _ (fun x hx => hmem x (List.mem_cons_of_mem _ hx))
    ext σ τ
    rw [computedEdgeOf_apply]
    unfold computedEdgeMatrix
    have hraw_eq : (∑ x : Fin circ.b,
        circuitUnitaryOf (period := circ.period) (three_mul_b_pos circ) ls
          (envGateMat (prependVec vU_cert (fun _ => 0)) (spec.d * spec.d)
            (totalCircuitVars (spec.d * spec.d) ls) ls) *
        embedOnRing (three_mul_b_pos circ) ⟨(layersMargin ls + x.val) % (3 * circ.b), Nat.mod_lt _ (three_mul_b_pos circ)⟩
          (doubledInteractionOf spec.p) *
        (circuitUnitaryOf (period := circ.period) (three_mul_b_pos circ) ls
          (envGateMat (prependVec vU_cert (fun _ => 0)) (spec.d * spec.d)
            (totalCircuitVars (spec.d * spec.d) ls) ls))ᴴ) =
      ∑ x : Fin circ.b,
        circuitUnitaryOnRing circ (3 * circ.b) (three_mul_b_pos circ) *
        embedOnRing (three_mul_b_pos circ) ⟨((circ.layers.map (·.maxGateLen)).sum + x.val) % (3 * circ.b), Nat.mod_lt _ (three_mul_b_pos circ)⟩
          (doubledInteraction spec) *
        (circuitUnitaryOnRing circ (3 * circ.b) (three_mul_b_pos circ))ᴴ := by
      refine Finset.sum_congr rfl (fun x _ => ?_)
      rw [hcirc_eq _, doubledInteractionOf_spec]
      congr 2; congr 1; apply Fin.ext; simp [hmargin_cert]
    by_cases hst : σ = τ
    · subst hst
      change _ = _ - _ * (1 : LocalObs ((spec.d * spec.d) ^ circ.b) 2) σ σ
      rw [if_pos rfl, Matrix.one_apply_eq, mul_one, hraw_eq]
    · change _ = _ - _ * (1 : LocalObs ((spec.d * spec.d) ^ circ.b) 2) σ τ
      rw [if_neg hst, Matrix.one_apply_ne hst, mul_zero, sub_zero, hraw_eq]
  have hOpen := strict_cert_ineqs_open (d := spec.d) (r := spec.r) (period := circ.period)
    (b := circ.b) (m := cert.m) spec.hd circ.hb_pos cert.hm ls (cert.M : ℝ) (cert.ε : ℝ) (cert.k : ℝ) (cert.g : ℝ)
  have hp_of : Matrix.of (fun σ τ => spec.p σ τ) = spec.p := rfl
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.isOpen_iff.mp hOpen (vU_cert, fun σ τ => spec.p σ τ)
    ⟨fun v hv => by
        dsimp only; rw [hp_of, hedge_cert]
        exact (Complex.lt_def.mp ((Matrix.posDef_iff_dotProduct_mulVec.mp cert.hj_norm.1).2 hv)).1,
      fun v hv => by
        dsimp only; rw [hp_of, hedge_cert]
        exact (Complex.lt_def.mp ((Matrix.posDef_iff_dotProduct_mulVec.mp cert.hj_norm.2).2 hv)).1,
      by dsimp only; rw [hp_of, hedge_cert]; exact cert.hz_norm,
      fun ψ hne h0 => by dsimp only; rw [hp_of, hedge_cert]; exact cert.h_window ψ hne h0⟩
  obtain ⟨k_prec, hk_prec⟩ := exists_pow_lt_of_lt_one (div_pos hδ_pos (by norm_num : (0 : ℝ) < 2)) (by norm_num : (1 / 2 : ℝ) < 1)
  let t : ℕ := Nat.pair patIdx k_prec
  refine ⟨t, ?_⟩
  rw [rcf.sound_complete]
  change holdsCode (fun _ => 0) (encodeLowerCode ((((spec.d, spec.r), codeBoxTable spec.d spec.r (name.box t)), codeRat h), t))
  refine (holdsCode_encodeLowerCode_iff spec.d spec.r (name.box t) h t).mpr ?_
  set k := Nat.pair (Nat.pair spec.d spec.r) (Nat.pair (codeRat h) t)
  have hlD : lD k = spec.d := by simp [k, lD]
  have hlR : lR k = spec.r := by simp [k, lR]
  have hlH : lHCode k = codeRat h := by simp [k, lHCode]
  have hlPat : lPat k = patIdx := by simp [k, lPat, lT, t]
  have hlPer : lPeriod k = circ.period := by simp [lPeriod, lLeft, hlPat, patIdx]
  have hlB : lB k = circ.b := by simp [lB, lLeft, hlPat, patIdx]
  have hlM : lM k = cert.m := by simp [lM, lLeft, hlPat, patIdx]
  have hlPM : lPM k = encPosRat cert.M := by simp [lPM, lRats, lRight, hlPat, patIdx]
  have hlPE : lPE k = encPosRat cert.ε := by simp [lPE, lRats, lRight, hlPat, patIdx]
  have hlPK : lPK k = encPosRat cert.k := by simp [lPK, lRats, lRight, hlPat, patIdx]
  have hlPG : lPG k = encPosRat cert.g := by simp [lPG, lRats, lRight, hlPat, patIdx]
  have hlLayers : lLayers k = ls := by simp [lLayers, lLsCode, lRight, hlPat, patIdx, Encodable.encodek]
  have hcertG_pos : 0 < cert.g := lt_trans cert.hh cert.hg
  obtain ⟨_, _, hMcop, hMq⟩ := henc_pos cert.hM
  obtain ⟨_, _, hEcop, hEq⟩ := henc_pos cert.hε
  obtain ⟨_, _, hKcop, hKq⟩ := henc_pos cert.hk
  obtain ⟨_, _, hGcop, hGq⟩ := henc_pos hcertG_pos
  have hguard : lowerGuardBool k = true := by
    unfold lowerGuardBool
    simp only [hlD, hlR, hlH, hlPer, hlB, hlM, hlPM, hlPE, hlPK, hlPG, hlLayers,
      Bool.and_eq_true, decide_eq_true_eq, isPosRatCode_codeRat, hh, spec.hd, spec.hr,
      circ.hPeriod, circ.hb_pos, cert.hm, hmargin_cert, circ.hb_support,
      Nat.mod_eq_zero_of_dvd circ.hb_dvd, true_and, and_true]
    refine ⟨⟨⟨⟨⟨?_, (isCoprimeBool_eq_true_iff (Nat.succ_pos _)).mpr hMcop⟩,
      (isCoprimeBool_eq_true_iff (Nat.succ_pos _)).mpr hEcop⟩,
      (isCoprimeBool_eq_true_iff (Nat.succ_pos _)).mpr hKcop⟩,
      (isCoprimeBool_eq_true_iff (Nat.succ_pos _)).mpr hGcop⟩, ?_⟩
    · rw [boolListAll_eq, List.all_map, List.all_eq_true]
      intro L hL
      obtain ⟨L0, _, rfl⟩ := List.mem_map.mp hL
      change layerValidBool circ.period _ = true
      rw [layerValidBool_eq_true_iff]
      refine ⟨fun g hg => ?_, ?_⟩
      · obtain ⟨g0, _, rfl⟩ := List.mem_map.mp hg
        exact ⟨g0.hLen, g0.hStart, g0.hLenLe⟩
      · rw [List.pairwise_map]
        exact L0.hDisjoint
    · obtain ⟨hhN_eq, hhD_eq, hhN_pos, hhR_eq⟩ := codeRat_pos_unpair hh
      have hposD : ∀ x, 0 < posRatDen x := fun _ => Nat.succ_pos _
      have hposN : ∀ x, 0 < posRatNum x := fun _ => Nat.succ_pos _
      rw [hhN_eq, hhD_eq, stabCheckNat_eq_true_iff hhN_pos h.den_pos (hposD _) (hposD _)
        (hposD _) (hposN _) (hposD _), hhR_eq]
      have hMR : ((posRatNum (encPosRat cert.M) : ℝ) / (posRatDen (encPosRat cert.M) : ℝ)) = (cert.M : ℝ) := by
        have := congrArg (fun q : ℚ => (q : ℝ)) hMq; simpa using this
      have hER : ((posRatNum (encPosRat cert.ε) : ℝ) / (posRatDen (encPosRat cert.ε) : ℝ)) = (cert.ε : ℝ) := by
        have := congrArg (fun q : ℚ => (q : ℝ)) hEq; simpa using this
      have hKR : ((posRatNum (encPosRat cert.k) : ℝ) / (posRatDen (encPosRat cert.k) : ℝ)) = (cert.k : ℝ) := by
        have := congrArg (fun q : ℚ => (q : ℝ)) hKq; simpa using this
      have hGR : ((posRatNum (encPosRat cert.g) : ℝ) / (posRatDen (encPosRat cert.g) : ℝ)) = (cert.g : ℝ) := by
        have := congrArg (fun q : ℚ => (q : ℝ)) hGq; simpa using this
      rw [hMR, hER, hKR, hGR]
      exact ⟨by exact_mod_cast cert.hg, cert.h_stab⟩
  refine ⟨hguard, ?_⟩
  have hgoal : ∀ (per b m pM pE pK pG : ℕ) (ls' : List (List (ℕ × ℕ)))
      (hb' : 1 ≤ b) (hm' : 2 ≤ m),
      per = circ.period → b = circ.b → m = cert.m →
      pM = encPosRat cert.M → pE = encPosRat cert.ε →
      pK = encPosRat cert.k → pG = encPosRat cert.g → ls' = ls →
      ∃ vU : Fin (totalCircuitVars (spec.d * spec.d) ls') → ℝ,
        let gateU := envGateMat (prependVec vU (fun _ => 0)) (spec.d * spec.d) (totalCircuitVars (spec.d * spec.d) ls') ls'
        (∀ li < ls'.length, ∀ gi < (ls'.getD li []).length,
          gateU li gi * (gateU li gi)ᴴ = 1 ∧ (gateU li gi)ᴴ * gateU li gi = 1) ∧
        (∀ pHat : LocalObs spec.d spec.r, (∀ σ τ, (name.box t σ τ).Mem (pHat σ τ)) → pHat.IsHermitian →
          let hD : 0 < (spec.d * spec.d) ^ b := block_dim_pos spec.hd
          let Mval : ℝ := ((posRatNum pM : ℚ) / (posRatDen pM : ℚ) : ℚ)
          let Eval : ℝ := ((posRatNum pE : ℚ) / (posRatDen pE : ℚ) : ℚ)
          let Kval : ℝ := ((posRatNum pK : ℚ) / (posRatDen pK : ℚ) : ℚ)
          let Gval : ℝ := ((posRatNum pG : ℚ) / (posRatDen pG : ℚ) : ℚ)
          let aOp := computedEdgeOf (period := per) spec.hd hb' ls' gateU pHat
          let jOp := vacuumFreeEdge hD aOp
          let zVec := residualVacVec hD aOp
          let diff := windowOp hD m hm' jOp - (Gval : ℂ) • windowNonVacProj hD m -
            (((Kval + 2 * Mval / (m : ℝ)) : ℝ) : ℂ) • windowDefectOp hD m
          (((Mval : ℂ) • 1 - jOp).PosDef) ∧
          (((Mval : ℂ) • 1 + jOp).PosDef) ∧
          (∑ σ : Fin 2 → Fin ((spec.d * spec.d) ^ b), ‖zVec σ‖ ^ 2 < Eval ^ 2) ∧
          (∀ ψ : (Fin m → Fin ((spec.d * spec.d) ^ b)) → ℂ, ψ ≠ 0 → ψ (fun _ => ⟨0, hD⟩) = 0 →
            0 < (star ψ ⬝ᵥ (diff *ᵥ ψ)).re)) := by
    rintro per b m pM pE pK pG ls' hb' hm' rfl rfl rfl rfl rfl rfl rfl rfl
    refine ⟨vU_cert, ?_, ?_⟩
    · intro li hli gi hgi
      rw [envGateMat_packGatesVec (spec.d * spec.d) ls gateCert hli hgi]
      exact hgate_cert_unit li hli gi hgi
    · intro pHat hbox hpH
      have ht_ge : k_prec ≤ t := by
        have := Nat.unpair_right_le t
        simpa [t] using this
      have hpow_le : (1 / 2 : ℝ) ^ t ≤ (1 / 2 : ℝ) ^ k_prec :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) ht_ge
      have hdist : dist (vU_cert, fun σ τ => pHat σ τ) (vU_cert, fun σ τ => spec.p σ τ) < δ := by
        rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, dist_pi_lt_iff hδ_pos]
        intro σ
        rw [dist_pi_lt_iff hδ_pos]
        intro τ
        rw [Complex.dist_eq]
        have h1 := hbox σ τ
        have h2 := hname t σ τ
        have hw_re : ((name.box t σ τ).hiRe : ℝ) - ((name.box t σ τ).loRe : ℝ) ≤ (1 / 2 : ℝ) ^ t := by
          have hR : (((name.box t σ τ).hiRe - (name.box t σ τ).loRe : ℚ) : ℝ) ≤ (((1 / 2 : ℚ) ^ t : ℚ) : ℝ) := by
            exact_mod_cast name.width_re t σ τ
          simpa using hR
        have hw_im : ((name.box t σ τ).hiIm : ℝ) - ((name.box t σ τ).loIm : ℝ) ≤ (1 / 2 : ℝ) ^ t := by
          have hR : (((name.box t σ τ).hiIm - (name.box t σ τ).loIm : ℚ) : ℝ) ≤ (((1 / 2 : ℚ) ^ t : ℚ) : ℝ) := by
            exact_mod_cast name.width_im t σ τ
          simpa using hR
        have hre_abs : |(pHat σ τ - spec.p σ τ).re| ≤ (1 / 2 : ℝ) ^ t := by
          rw [Complex.sub_re, abs_le]; constructor <;> linarith [h1.1, h1.2.1, h2.1, h2.2.1]
        have him_abs : |(pHat σ τ - spec.p σ τ).im| ≤ (1 / 2 : ℝ) ^ t := by
          rw [Complex.sub_im, abs_le]; constructor <;> linarith [h1.2.2.1, h1.2.2.2, h2.2.2.1, h2.2.2.2]
        have hle := Complex.norm_le_abs_re_add_abs_im (pHat σ τ - spec.p σ τ)
        linarith
      obtain ⟨hQ1, hQ2, hZ_p, hWin_p⟩ := hδ_ball (Metric.mem_ball.mpr hdist)
      have hpHat_of : Matrix.of (fun σ τ => pHat σ τ) = pHat := rfl
      dsimp only at hQ1 hQ2 hZ_p hWin_p
      rw [hpHat_of] at hQ1 hQ2 hZ_p hWin_p
      dsimp only
      rw [hMq, hEq, hKq, hGq]
      have hj_herm : (vacuumFreeEdge (block_dim_pos (b := circ.b) spec.hd)
          (computedEdgeOf (period := circ.period) spec.hd circ.hb_pos ls
            (envGateMat (prependVec vU_cert (fun _ => 0)) (spec.d * spec.d)
              (totalCircuitVars (spec.d * spec.d) ls) ls) pHat)).IsHermitian :=
        isHermitian_vacuumFreeEdge _ (isHermitian_computedEdgeOf spec.hd circ.hb_pos _ _ hpH)
      refine ⟨?_, ?_, hZ_p, hWin_p⟩
      · refine posDef_of_isHermitian_re_pos ?_ hQ1
        rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
          Complex.star_def, Complex.conj_ofReal, hj_herm.eq]
      · refine posDef_of_isHermitian_re_pos ?_ hQ2
        rw [Matrix.IsHermitian, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
          Complex.star_def, Complex.conj_ofReal, hj_herm.eq]
  exact hgoal (lPeriod k) (lB k) (lM k) (lPM k) (lPE k) (lPK k) (lPG k) (lLayers k) _ _
    hlPer hlB hlM hlPM hlPE hlPK hlPG hlLayers

/-- **Main Unconditional Theorem (`canonical_lower_iff`, 100% Pure Mathlib, 0 External Inputs):**
For every `rcf : RCFDecider`, `spec : SpinChainSpec`, valid rational entry name `name` for `spec`,
and target rational `h > 0`:
`(∃ t : ℕ, rcf.decide (canonicalEncodeLower spec.d spec.r (name.box t) h t) = true) ↔ HasFiniteCertificate spec h`. -/
theorem canonical_lower_iff (rcf : RCFDecider) (spec : SpinChainSpec)
    (name : EntryName spec.d spec.r) (hname : NamesInteraction spec name)
    (h : ℚ) (hh : 0 < h) :
    (∃ t : ℕ, rcf.decide (canonicalEncodeLower spec.d spec.r (name.box t) h t) = true) ↔
      HasFiniteCertificate spec h :=
  ⟨canonical_lower_sound rcf spec name hname h hh,
   canonical_lower_complete rcf spec name hname h hh⟩

end UniqueGroundState1DSpectralGap


