-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import UniqueGroundState1DSpectralGap.Defs.Procedures
public import Mathlib.Computability.Partrec
public import Mathlib.Computability.Primrec.List

@[expose] public section

namespace UniqueGroundState1DSpectralGap.Search

/-! # Bounded searches and fractions as computable functions

The searches of Sections 6 and 7 run over the positive rationals `posRatEnum 0, posRatEnum 1, …`. Here the bounds that such a search has
found are kept as indices: `none` stands for `0`, and `some i` for the `i`-th positive rational. All comparisons are comparisons of natural
numbers. -/

/-! ### Loops -/

section Loops

variable {α σ : Type*} [Primcodable α] [Primcodable σ]

theorem computable_foldl_range {n : α → ℕ} {z : α → σ} {g : α → σ → ℕ → σ} (hn : Computable n) (hz : Computable z)
    (hg : Computable fun p : (α × σ) × ℕ => g p.1.1 p.1.2 p.2) :
    Computable fun a => (List.range (n a)).foldl (g a) (z a) := by
  have hstep : Computable₂ fun (a : α) (p : ℕ × σ) => g a p.2 p.1 :=
    hg.comp (Computable.pair (Computable.pair Computable.fst (Computable.snd.comp Computable.snd))
      (Computable.fst.comp Computable.snd))
  refine (Computable.nat_rec hn hz hstep).of_eq fun a => ?_
  induction n a with
  | zero => rfl
  | succ k ih => simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ← ih]

theorem computable_any_range {n : α → ℕ} {f : α → ℕ → Bool} (hn : Computable n) (hf : Computable fun p : α × ℕ => f p.1 p.2) :
    Computable fun a => (List.range (n a)).any (f a) := by
  have hg : Computable fun p : (α × Bool) × ℕ => p.1.2 || f p.1.1 p.2 :=
    Primrec.or.to_comp.comp (Computable.snd.comp Computable.fst)
      (hf.comp (Computable.pair (Computable.fst.comp Computable.fst) Computable.snd))
  refine (computable_foldl_range (z := fun _ => false) (g := fun a o i => o || f a i) hn (Computable.const false) hg).of_eq fun a => ?_
  induction n a with
  | zero => rfl
  | succ k ih => simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, List.any_append, List.any_cons,
      List.any_nil, Bool.or_false, ih]

theorem computable_findSome_range {n : α → ℕ} {f : α → ℕ → Option σ} (hn : Computable n)
    (hf : Computable fun p : α × ℕ => f p.1 p.2) : Computable fun a => (List.range (n a)).findSome? (f a) := by
  have hg : Computable fun p : (α × Option σ) × ℕ => p.1.2.or (f p.1.1 p.2) := by
    have h : Computable fun p : (α × Option σ) × ℕ => (Option.casesOn p.1.2 (f p.1.1 p.2) fun x => some x : Option σ) :=
      Computable.option_casesOn (Computable.snd.comp Computable.fst)
        (hf.comp (Computable.pair (Computable.fst.comp Computable.fst) Computable.snd))
        (Computable.option_some.comp Computable.snd)
    exact h.of_eq fun p => by rcases p.1.2 with _ | x <;> rfl
  refine (computable_foldl_range (z := fun _ => (none : Option σ)) (g := fun a o i => o.or (f a i)) hn (Computable.const none) hg).of_eq fun a => ?_
  induction n a with
  | zero => rfl
  | succ k ih =>
    simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, List.findSome?_append, ih]
    congr 1
    simp only [List.findSome?_cons, List.findSome?_nil]
    rcases f a k with _ | x <;> rfl

theorem any_range_congr {n : ℕ} {f g : ℕ → Bool} (h : ∀ s < n, f s = g s) : (List.range n).any f = (List.range n).any g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [List.range_succ, List.any_append, List.any_cons, List.any_nil, ih fun s hs => h s (hs.trans k.lt_succ_self),
      h k k.lt_succ_self]

theorem findSome_range_congr {τ : Type*} {n : ℕ} {f g : ℕ → Option τ} (h : ∀ s < n, f s = g s) :
    (List.range n).findSome? f = (List.range n).findSome? g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [List.range_succ, List.findSome?_append, List.findSome?_cons, List.findSome?_nil,
      ih fun s hs => h s (hs.trans k.lt_succ_self), h k k.lt_succ_self]

end Loops

/-! ### Fractions -/

/-- Numerator and denominator of a bound. -/
def frac (o : Option ℕ) : ℕ × ℕ := Option.casesOn o (0, 1) fun i => (i.unpair.1 + 1, i.unpair.2 + 1)

/-- The rational number of a pair. -/
def ratio (p : ℕ × ℕ) : ℚ := (p.1 : ℚ) / (p.2 : ℚ)

/-- The bound itself. -/
def val (o : Option ℕ) : ℚ := ratio (frac o)

theorem frac_pos (o : Option ℕ) : 0 < (frac o).2 := by
  rcases o with _ | i
  · exact Nat.one_pos
  · exact Nat.succ_pos _

theorem val_none : val none = 0 := by simp [val, ratio, frac]

theorem val_some (i : ℕ) : val (some i) = posRatEnum i := rfl

theorem posRatEnum_pos' (i : ℕ) : 0 < posRatEnum i := by
  unfold posRatEnum
  exact div_pos (Nat.cast_pos.mpr (Nat.succ_pos _)) (Nat.cast_pos.mpr (Nat.succ_pos _))

/-- Comparison of two fractions. -/
def lessB (x y : ℕ × ℕ) : Bool := decide (x.1 * y.2 < y.1 * x.2)

theorem lessB_iff {x y : ℕ × ℕ} (hx : 0 < x.2) (hy : 0 < y.2) : lessB x y = true ↔ ratio x < ratio y := by
  have hx' : (0 : ℚ) < x.2 := Nat.cast_pos.mpr hx
  have hy' : (0 : ℚ) < y.2 := Nat.cast_pos.mpr hy
  unfold lessB ratio
  rw [decide_eq_true_iff, div_lt_div_iff₀ hx' hy']
  exact_mod_cast Iff.rfl

/-- The greatest common divisor, as a bounded search. -/
def commonDivisor (p : ℕ × ℕ) : ℕ := Nat.findGreatest (fun k => p.1 % k = 0 ∧ p.2 % k = 0) p.2

theorem commonDivisor_eq (p : ℕ × ℕ) (hp : 0 < p.2) : commonDivisor p = Nat.gcd p.1 p.2 := by
  unfold commonDivisor
  rw [Nat.findGreatest_eq_iff]
  refine ⟨Nat.gcd_le_right _ hp, fun _ => ⟨Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_left _ _),
    Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_right _ _)⟩, fun k hk _ hdvd => ?_⟩
  have hdiv : k ∣ Nat.gcd p.1 p.2 := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero hdvd.1) (Nat.dvd_of_mod_eq_zero hdvd.2)
  exact absurd (Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ hp) hdiv) (Nat.not_le.mpr hk)

/-- The code of a fraction. -/
def codeFrac (p : ℕ × ℕ) : ℕ := Nat.pair (2 * (p.1 / commonDivisor p)) (p.2 / commonDivisor p)

theorem encode_natCast (n : ℕ) : Encodable.encode (n : ℤ) = 2 * n := by
  rfl

theorem codeRat_ratio (p : ℕ × ℕ) (hp : 0 < p.2) : codeRat (ratio p) = codeFrac p := by
  have hg : 0 < Nat.gcd p.1 p.2 := Nat.gcd_pos_of_pos_right _ hp
  have hb : 0 < p.2 / Nat.gcd p.1 p.2 := Nat.div_pos (Nat.gcd_le_right _ hp) hg
  have hcop : Nat.Coprime (p.1 / Nat.gcd p.1 p.2) (p.2 / Nat.gcd p.1 p.2) := Nat.coprime_div_gcd_div_gcd hg
  have hratio : ratio p = ((p.1 / Nat.gcd p.1 p.2 : ℕ) : ℤ) / ((p.2 / Nat.gcd p.1 p.2 : ℕ) : ℤ) := by
    have h1 : ((p.1 / Nat.gcd p.1 p.2 : ℕ) : ℚ) * (Nat.gcd p.1 p.2 : ℚ) = p.1 := by
      exact_mod_cast Nat.div_mul_cancel (Nat.gcd_dvd_left p.1 p.2)
    have h2 : ((p.2 / Nat.gcd p.1 p.2 : ℕ) : ℚ) * (Nat.gcd p.1 p.2 : ℚ) = p.2 := by
      exact_mod_cast Nat.div_mul_cancel (Nat.gcd_dvd_right p.1 p.2)
    have hg' : (Nat.gcd p.1 p.2 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hg.ne'
    unfold ratio
    rw [← h1, ← h2, mul_div_mul_right _ _ hg']
    push_cast
    rfl
  have hnum : (ratio p).num = ((p.1 / Nat.gcd p.1 p.2 : ℕ) : ℤ) := by
    rw [hratio]
    exact Rat.num_div_eq_of_coprime (by exact_mod_cast hb) (by rw [Int.natAbs_natCast, Int.natAbs_natCast]; exact hcop)
  have hden : ((ratio p).den : ℤ) = ((p.2 / Nat.gcd p.1 p.2 : ℕ) : ℤ) := by
    rw [hratio]
    exact Rat.den_div_eq_of_coprime (by exact_mod_cast hb) (by rw [Int.natAbs_natCast, Int.natAbs_natCast]; exact hcop)
  unfold codeRat codeFrac
  rw [hnum, commonDivisor_eq p hp, encode_natCast, Nat.cast_injective hden]

theorem codeRat_posRatEnum (i : ℕ) : codeRat (posRatEnum i) = codeFrac (frac (some i)) :=
  codeRat_ratio (frac (some i)) (frac_pos _)

theorem codeRat_val (o : Option ℕ) : codeRat (val o) = codeFrac (frac o) := codeRat_ratio (frac o) (frac_pos o)

/-- `x - y < δ`, where `δ > 0` is given by its code. -/
def closeB (c : ℕ) (x y : ℕ × ℕ) : Bool := lessB x (c.unpair.1 / 2 * y.2 + y.1 * c.unpair.2, c.unpair.2 * y.2)

theorem closeB_iff {δ : ℚ} (hδ : 0 < δ) {x y : ℕ × ℕ} (hx : 0 < x.2) (hy : 0 < y.2) :
    closeB (codeRat δ) x y = true ↔ ratio x - ratio y < δ := by
  have hnum : δ.num = (δ.num.toNat : ℤ) := (Int.toNat_of_nonneg (Rat.num_nonneg.mpr hδ.le)).symm
  have hcode : (codeRat δ).unpair = (2 * δ.num.toNat, δ.den) := by
    unfold codeRat
    rw [Nat.unpair_pair, hnum, encode_natCast, Int.toNat_natCast]
  have hδ' : δ = (δ.num.toNat : ℚ) / (δ.den : ℚ) := by
    conv_lhs => rw [← Rat.num_div_den δ, hnum]
    push_cast
    rfl
  have hy' : (y.2 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hy.ne'
  have hd' : (δ.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr δ.den_ne_zero
  have hkey : ∀ N D : ℕ, (D : ℚ) ≠ 0 → ratio (N * y.2 + y.1 * D, D * y.2) = (N : ℚ) / (D : ℚ) + ratio y := by
    intro N D hD
    unfold ratio
    push_cast
    field_simp
  have hsum : ratio (δ.num.toNat * y.2 + y.1 * δ.den, δ.den * y.2) = δ + ratio y :=
    (hkey _ _ hd').trans (by rw [← hδ'])
  unfold closeB
  rw [hcode, Nat.mul_div_cancel_left _ Nat.zero_lt_two, lessB_iff hx (Nat.mul_pos δ.den_pos hy), hsum, sub_lt_iff_lt_add]

/-! ### These operations are primitive recursive -/

theorem primrec_frac : Primrec frac := by
  have hsome : Primrec₂ fun (_ : Option ℕ) (i : ℕ) => (i.unpair.1 + 1, i.unpair.2 + 1) :=
    Primrec.pair (Primrec.succ.comp (Primrec.fst.comp (Primrec.unpair.comp Primrec.snd)))
      (Primrec.succ.comp (Primrec.snd.comp (Primrec.unpair.comp Primrec.snd)))
  exact Primrec.option_casesOn Primrec.id (Primrec.const (0, 1)) hsome

theorem primrec_lessB : Primrec₂ lessB := by
  have h : PrimrecPred fun q : (ℕ × ℕ) × (ℕ × ℕ) => q.1.1 * q.2.2 < q.2.1 * q.1.2 :=
    Primrec.nat_lt.comp
      (Primrec.nat_mul.comp (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.snd))
      (Primrec.nat_mul.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.fst))
  exact h.decide

theorem primrec_commonDivisor : Primrec commonDivisor := by
  have h : PrimrecRel fun (p : ℕ × ℕ) (k : ℕ) => p.1 % k = 0 ∧ p.2 % k = 0 :=
    PrimrecPred.and
      (Primrec.eq.comp (Primrec.nat_mod.comp (Primrec.fst.comp Primrec.fst) Primrec.snd) (Primrec.const 0))
      (Primrec.eq.comp (Primrec.nat_mod.comp (Primrec.snd.comp Primrec.fst) Primrec.snd) (Primrec.const 0))
  exact Primrec.nat_findGreatest Primrec.snd h

theorem primrec_codeFrac : Primrec codeFrac :=
  Primrec₂.natPair.comp
    (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.nat_div.comp Primrec.fst primrec_commonDivisor))
    (Primrec.nat_div.comp Primrec.snd primrec_commonDivisor)

theorem primrec_closeB : Primrec fun q : ℕ × (ℕ × ℕ) × (ℕ × ℕ) => closeB q.1 q.2.1 q.2.2 := by
  have hm : Primrec fun q : ℕ × (ℕ × ℕ) × (ℕ × ℕ) => q.1.unpair.1 / 2 :=
    Primrec.nat_div.comp (Primrec.fst.comp (Primrec.unpair.comp Primrec.fst)) (Primrec.const 2)
  have hk : Primrec fun q : ℕ × (ℕ × ℕ) × (ℕ × ℕ) => q.1.unpair.2 := Primrec.snd.comp (Primrec.unpair.comp Primrec.fst)
  have hy1 : Primrec fun q : ℕ × (ℕ × ℕ) × (ℕ × ℕ) => q.2.2.1 := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hy2 : Primrec fun q : ℕ × (ℕ × ℕ) × (ℕ × ℕ) => q.2.2.2 := Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  exact primrec_lessB.comp (Primrec.fst.comp Primrec.snd)
    (Primrec.pair (Primrec.nat_add.comp (Primrec.nat_mul.comp hm hy2) (Primrec.nat_mul.comp hy1 hk)) (Primrec.nat_mul.comp hk hy2))

end UniqueGroundState1DSpectralGap.Search
