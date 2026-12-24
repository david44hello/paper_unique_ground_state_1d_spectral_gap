-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import UniqueGroundState1DSpectralGap.Paper.Definitions
public import UniqueGroundState1DSpectralGap.Threshold.Search

@[expose] public section

namespace UniqueGroundState1DSpectralGap

namespace Search

/-! # The procedures of Sections 6 and 7 as computable functions

The input at stage `t` is `(((d, r), tables read up to t), code of the tolerance)`. -/

/-- `d`, `r`, the tables read so far, and the code of the tolerance. -/
abbrev Input : Type := ((ℕ × ℕ) × List (List ℕ)) × ℕ

/-- `d`, `r` and the table of precision `2⁻ˢ`. -/
def table (a : Input) (s : ℕ) : (ℕ × ℕ) × List ℕ := (a.1.1, (a.1.2[s]?).getD [])

/-- The four tests on codes: `decide` is the decision procedure for sentences, the others write the sentences. -/
structure Tests where
  decide : ℕ → Bool
  lower : (((ℕ × ℕ) × List ℕ) × ℕ) × ℕ → ℕ
  upper : (((ℕ × ℕ) × List ℕ) × ℕ) × ℕ → ℕ
  sizeUpper : (((ℕ × ℕ) × List ℕ) × ℕ) × ℕ → Option (ℕ × ℕ)
  sizeLower : ((((ℕ × ℕ) × List ℕ) × ℕ) × ℕ) × ℕ → Option (ℕ × ℕ)

variable (T : Tests)

/-- The `i`-th positive rational is accepted by a test at some stage up to `t`. -/
def accepted (f : (((ℕ × ℕ) × List ℕ) × ℕ) × ℕ → ℕ) (a : Input) (t i : ℕ) : Bool :=
  (List.range (t + 1)).any fun s => T.decide (f ((table a s, codeFrac (frac (some i))), s))

/-- The largest accepted lower bound, `none` for `0`. -/
def low (a : Input) (t : ℕ) : Option ℕ :=
  (List.range (t + 1)).foldl
    (fun o i => cond (accepted T T.lower a t i && lessB (frac o) (frac (some i))) (some i) o) none

/-- The largest accepted lower bound below `low`. -/
def subLow (a : Input) (t : ℕ) : Option ℕ :=
  (List.range (t + 1)).foldl
    (fun o i => cond ((accepted T T.lower a t i && lessB (frac (some i)) (frac (low T a t))) && lessB (frac o) (frac (some i)))
      (some i) o) none

/-- The smallest accepted upper bound, if there is one. -/
def high (a : Input) (t : ℕ) : Option ℕ :=
  (List.range (t + 1)).foldl
    (fun o i => cond (accepted T T.upper a t i && (o.isNone || lessB (frac (some i)) (frac o))) (some i) o) none

/-- The mean of two fractions. -/
def mean (x y : ℕ × ℕ) : ℕ × ℕ := (x.1 * y.2 + y.1 * x.2, 2 * (x.2 * y.2))

/-- The computation of the gap at stage `t`. -/
def gapStep (a : Input) (t : ℕ) : Option (ℕ × ℕ) :=
  (high T a t).bind fun u =>
    cond (closeB a.2 (frac (some u)) (frac (low T a t))) (some (mean (frac (low T a t)) (frac (some u)))) none

/-- The two sides of the gap at stage `s`, if they are close enough: `(l₁, q, u)`. -/
def bracket (a : Input) (s : ℕ) : Option ((Option ℕ × Option ℕ) × ℕ) :=
  (high T a s).bind fun u =>
    cond (closeB a.2 (frac (some u)) (0, 1)) (some ((none, none), u))
      (cond ((subLow T a s).isSome && (lessB (frac (subLow T a s)) (frac (low T a s)) &&
          closeB a.2 (frac (some u)) (frac (subLow T a s)))) (some ((subLow T a s, low T a s), u)) none)

/-- A size that passes the upper test. -/
def sizeHigh (a : Input) (t u : ℕ) : Option ℕ :=
  (List.range (t + 1)).findSome? fun s =>
    (T.sizeUpper ((table a s, codeFrac (frac (some u))), s)).bind fun p => cond (T.decide p.2) (some p.1) none

/-- A size that passes the lower test. -/
def sizeLow (a : Input) (t : ℕ) (l q : Option ℕ) : Option ℕ :=
  (List.range (t + 1)).findSome? fun s =>
    (T.sizeLower (((table a s, codeFrac (frac l)), codeFrac (frac q)), s)).bind fun p => cond (T.decide p.2) (some p.1) none

/-- The computation of the size threshold at stage `t`. -/
def sizeStep (a : Input) (t : ℕ) : Option ℕ :=
  ((List.range (t + 1)).findSome? (bracket T a)).bind fun b =>
    (sizeHigh T a t b.2).bind fun m₁ =>
      cond b.1.1.isNone (some (16 * (m₁ + 1) ^ 2))
        ((sizeLow T a t b.1.1 b.1.2).map fun m₂ => max (16 * (m₁ + 1) ^ 2) (16 * (m₂ + 1) ^ 2))

/-! ### All of this is computable -/

/-- The four tests are computable. -/
structure Tests.Comp : Prop where
  decide : Computable T.decide
  lower : Computable T.lower
  upper : Computable T.upper
  sizeUpper : Computable T.sizeUpper
  sizeLower : Computable T.sizeLower

variable {T}

section Closure

variable {α : Type*} [Primcodable α]

theorem computable_table {a : α → Input} {s : α → ℕ} (ha : Computable a) (hs : Computable s) :
    Computable fun x => table (a x) (s x) :=
  Computable.pair (Computable.fst.comp (Computable.fst.comp ha))
    (Computable.option_getD (Computable.list_getElem?.comp (Computable.snd.comp (Computable.fst.comp ha)) hs) (Computable.const []))

theorem computable_and {f g : α → Bool} (hf : Computable f) (hg : Computable g) : Computable fun x => f x && g x :=
  Primrec.and.to_comp.comp hf hg

theorem computable_or {f g : α → Bool} (hf : Computable f) (hg : Computable g) : Computable fun x => f x || g x :=
  Primrec.or.to_comp.comp hf hg

theorem computable_frac {o : α → Option ℕ} (ho : Computable o) : Computable fun x => frac (o x) := primrec_frac.to_comp.comp ho

theorem computable_less {f g : α → ℕ × ℕ} (hf : Computable f) (hg : Computable g) : Computable fun x => lessB (f x) (g x) :=
  primrec_lessB.to_comp.comp hf hg

theorem computable_close {c : α → ℕ} {f g : α → ℕ × ℕ} (hc : Computable c) (hf : Computable f) (hg : Computable g) :
    Computable fun x => closeB (c x) (f x) (g x) := primrec_closeB.to_comp.comp (Computable.pair hc (Computable.pair hf hg))

theorem computable_accepted {f : (((ℕ × ℕ) × List ℕ) × ℕ) × ℕ → ℕ} (hd : Computable T.decide) (hf : Computable f) {a : α → Input}
    {t i : α → ℕ} (ha : Computable a) (ht : Computable t) (hi : Computable i) : Computable fun x => accepted T f (a x) (t x) (i x) := by
  refine computable_any_range (Computable.succ.comp ht) ?_
  refine hd.comp (hf.comp (Computable.pair (Computable.pair (computable_table (ha.comp Computable.fst) Computable.snd) ?_) Computable.snd))
  exact primrec_codeFrac.to_comp.comp (computable_frac (Computable.option_some.comp (hi.comp Computable.fst)))

theorem computable_low (h : T.Comp) {a : α → Input} {t : α → ℕ} (ha : Computable a) (ht : Computable t) :
    Computable fun x => low T (a x) (t x) := by
  refine computable_foldl_range (Computable.succ.comp ht) (Computable.const none) ?_
  have hx : Computable fun p : (α × Option ℕ) × ℕ => p.1.1 := Computable.fst.comp Computable.fst
  have ho : Computable fun p : (α × Option ℕ) × ℕ => p.1.2 := Computable.snd.comp Computable.fst
  have hi : Computable fun p : (α × Option ℕ) × ℕ => some p.2 := Computable.option_some.comp Computable.snd
  exact Computable.cond (computable_and (computable_accepted h.decide h.lower (ha.comp hx) (ht.comp hx) Computable.snd)
    (computable_less (computable_frac ho) (computable_frac hi))) hi ho

theorem computable_subLow (h : T.Comp) {a : α → Input} {t : α → ℕ} (ha : Computable a) (ht : Computable t) :
    Computable fun x => subLow T (a x) (t x) := by
  refine computable_foldl_range (Computable.succ.comp ht) (Computable.const none) ?_
  have hx : Computable fun p : (α × Option ℕ) × ℕ => p.1.1 := Computable.fst.comp Computable.fst
  have ho : Computable fun p : (α × Option ℕ) × ℕ => p.1.2 := Computable.snd.comp Computable.fst
  have hi : Computable fun p : (α × Option ℕ) × ℕ => some p.2 := Computable.option_some.comp Computable.snd
  exact Computable.cond (computable_and (computable_and
    (computable_accepted h.decide h.lower (ha.comp hx) (ht.comp hx) Computable.snd)
    (computable_less (computable_frac hi) (computable_frac (computable_low h (ha.comp hx) (ht.comp hx)))))
    (computable_less (computable_frac ho) (computable_frac hi))) hi ho

theorem computable_high (h : T.Comp) {a : α → Input} {t : α → ℕ} (ha : Computable a) (ht : Computable t) :
    Computable fun x => high T (a x) (t x) := by
  refine computable_foldl_range (Computable.succ.comp ht) (Computable.const none) ?_
  have hx : Computable fun p : (α × Option ℕ) × ℕ => p.1.1 := Computable.fst.comp Computable.fst
  have ho : Computable fun p : (α × Option ℕ) × ℕ => p.1.2 := Computable.snd.comp Computable.fst
  have hi : Computable fun p : (α × Option ℕ) × ℕ => some p.2 := Computable.option_some.comp Computable.snd
  have hnone : Computable fun p : (α × Option ℕ) × ℕ => p.1.2.isNone :=
    (Primrec.not.comp Primrec.option_isSome).to_comp.comp ho |>.of_eq fun p => by rcases p.1.2 with _ | _ <;> rfl
  exact Computable.cond (computable_and (computable_accepted h.decide h.upper (ha.comp hx) (ht.comp hx) Computable.snd)
    (computable_or hnone (computable_less (computable_frac hi) (computable_frac ho)))) hi ho

theorem primrec_mean : Primrec₂ mean :=
  Primrec.pair
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.snd))
      (Primrec.nat_mul.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.fst)))
    (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.nat_mul.comp (Primrec.snd.comp Primrec.fst) (Primrec.snd.comp Primrec.snd)))

theorem computable_gapStep (h : T.Comp) {a : α → Input} {t : α → ℕ} (ha : Computable a) (ht : Computable t) :
    Computable fun x => gapStep T (a x) (t x) := by
  refine Computable.option_bind (computable_high h ha ht) ?_
  have hx : Computable fun p : α × ℕ => p.1 := Computable.fst
  have hu : Computable fun p : α × ℕ => frac (some p.2) := computable_frac (Computable.option_some.comp Computable.snd)
  have hl : Computable fun p : α × ℕ => frac (low T (a p.1) (t p.1)) :=
    computable_frac (computable_low h (ha.comp hx) (ht.comp hx))
  exact Computable.cond (computable_close (Computable.snd.comp (ha.comp hx)) hu hl)
    (Computable.option_some.comp (primrec_mean.to_comp.comp hl hu)) (Computable.const none)

theorem computable_bracket (h : T.Comp) {a : α → Input} {t : α → ℕ} (ha : Computable a) (ht : Computable t) :
    Computable fun x => bracket T (a x) (t x) := by
  refine Computable.option_bind (computable_high h ha ht) ?_
  have hx : Computable fun p : α × ℕ => p.1 := Computable.fst
  have hu : Computable fun p : α × ℕ => frac (some p.2) := computable_frac (Computable.option_some.comp Computable.snd)
  have hl : Computable fun p : α × ℕ => low T (a p.1) (t p.1) := computable_low h (ha.comp hx) (ht.comp hx)
  have hs : Computable fun p : α × ℕ => subLow T (a p.1) (t p.1) := computable_subLow h (ha.comp hx) (ht.comp hx)
  have hc : Computable fun p : α × ℕ => (a p.1).2 := Computable.snd.comp (ha.comp hx)
  exact Computable.cond (computable_close hc hu (Computable.const (0, 1)))
    (Computable.option_some.comp (Computable.pair (Computable.const (none, none)) Computable.snd))
    (Computable.cond (computable_and (Primrec.option_isSome.to_comp.comp hs)
      (computable_and (computable_less (computable_frac hs) (computable_frac hl)) (computable_close hc hu (computable_frac hs))))
      (Computable.option_some.comp (Computable.pair (Computable.pair hs hl) Computable.snd)) (Computable.const none))

theorem computable_check (hd : Computable T.decide) :
    Computable fun p : ℕ × ℕ => (cond (T.decide p.2) (some p.1) none : Option ℕ) :=
  Computable.cond (hd.comp Computable.snd) (Computable.option_some.comp Computable.fst) (Computable.const none)

theorem computable_sizeHigh (h : T.Comp) {a : α → Input} {t u : α → ℕ} (ha : Computable a) (ht : Computable t) (hu : Computable u) :
    Computable fun x => sizeHigh T (a x) (t x) (u x) := by
  refine computable_findSome_range (Computable.succ.comp ht) ?_
  refine Computable.option_bind (h.sizeUpper.comp (Computable.pair (Computable.pair
    (computable_table (ha.comp Computable.fst) Computable.snd) ?_) Computable.snd)) ((computable_check h.decide).comp Computable.snd)
  exact primrec_codeFrac.to_comp.comp (computable_frac (Computable.option_some.comp (hu.comp Computable.fst)))

theorem computable_sizeLow (h : T.Comp) {a : α → Input} {t : α → ℕ} {l q : α → Option ℕ} (ha : Computable a) (ht : Computable t)
    (hl : Computable l) (hq : Computable q) : Computable fun x => sizeLow T (a x) (t x) (l x) (q x) := by
  refine computable_findSome_range (Computable.succ.comp ht) ?_
  refine Computable.option_bind (h.sizeLower.comp (Computable.pair (Computable.pair (Computable.pair
    (computable_table (ha.comp Computable.fst) Computable.snd) ?_) ?_) Computable.snd)) ((computable_check h.decide).comp Computable.snd)
  · exact primrec_codeFrac.to_comp.comp (computable_frac (hl.comp Computable.fst))
  · exact primrec_codeFrac.to_comp.comp (computable_frac (hq.comp Computable.fst))

theorem primrec_square : Primrec fun m : ℕ => 16 * (m + 1) ^ 2 :=
  (Primrec.nat_mul.comp (Primrec.const 16) (Primrec.nat_mul.comp Primrec.succ Primrec.succ)).of_eq fun m => by
    simp only [Nat.succ_eq_add_one]; ring

theorem computable_sizeStep (h : T.Comp) {a : α → Input} {t : α → ℕ} (ha : Computable a) (ht : Computable t) :
    Computable fun x => sizeStep T (a x) (t x) := by
  refine Computable.option_bind (computable_findSome_range (Computable.succ.comp ht)
    (computable_bracket h (ha.comp Computable.fst) Computable.snd)) ?_
  have hb : Computable fun p : α × ((Option ℕ × Option ℕ) × ℕ) => p.2 := Computable.snd
  refine Computable.option_bind (computable_sizeHigh h (ha.comp Computable.fst) (ht.comp Computable.fst) (Computable.snd.comp hb)) ?_
  have hx : Computable fun p : (α × ((Option ℕ × Option ℕ) × ℕ)) × ℕ => p.1.1 := Computable.fst.comp Computable.fst
  have hl : Computable fun p : (α × ((Option ℕ × Option ℕ) × ℕ)) × ℕ => p.1.2.1.1 :=
    Computable.fst.comp (Computable.fst.comp (Computable.snd.comp Computable.fst))
  have hq : Computable fun p : (α × ((Option ℕ × Option ℕ) × ℕ)) × ℕ => p.1.2.1.2 :=
    Computable.snd.comp (Computable.fst.comp (Computable.snd.comp Computable.fst))
  have hnone : Computable fun p : (α × ((Option ℕ × Option ℕ) × ℕ)) × ℕ => p.1.2.1.1.isNone :=
    (Primrec.not.comp Primrec.option_isSome).to_comp.comp hl |>.of_eq fun p => by rcases p.1.2.1.1 with _ | _ <;> rfl
  refine Computable.cond hnone (Computable.option_some.comp (primrec_square.to_comp.comp Computable.snd)) ?_
  refine Computable.option_map (computable_sizeLow h (ha.comp hx) (ht.comp hx) hl hq) ?_
  exact Primrec.nat_max.to_comp.comp (primrec_square.to_comp.comp (Computable.snd.comp Computable.fst))
    (primrec_square.to_comp.comp Computable.snd)

end Closure

end Search

end UniqueGroundState1DSpectralGap
