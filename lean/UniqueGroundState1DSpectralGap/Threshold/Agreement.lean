-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import UniqueGroundState1DSpectralGap.Threshold.Effective

@[expose] public section

namespace UniqueGroundState1DSpectralGap.Search

/-! # The computable functions do what the procedures of Sections 6 and 7 do -/

/-- The tests on codes agree with the tests on formulas. -/
structure Agree (T : Tests) (enc : RCFEncoders) (rcf : RCFDecider) : Prop where
  decide : ∀ φ, rcf.decide φ = T.decide (codeRCFFormula φ)
  lower : ∀ d r boxes h t, codeRCFFormula (enc.encodeLower d r boxes h t) = T.lower ((((d, r), codeBoxTable d r boxes), codeRat h), t)
  upper : ∀ d r boxes u m, codeRCFFormula (enc.encodeUpper d r boxes u m) = T.upper ((((d, r), codeBoxTable d r boxes), codeRat u), m)
  sizeUpper : ∀ d r boxes u t, (enc.encodeThresholdUpper d r boxes u t).map (fun p => (p.1, codeRCFFormula p.2)) =
    T.sizeUpper ((((d, r), codeBoxTable d r boxes), codeRat u), t)
  sizeLower : ∀ d r boxes l q t, (enc.encodeThresholdLower d r boxes l q t).map (fun p => (p.1, codeRCFFormula p.2)) =
    T.sizeLower (((((d, r), codeBoxTable d r boxes), codeRat l), codeRat q), t)

theorem exists_tests {enc : RCFEncoders} {rcf : RCFDecider} (henc : IsComputableRCFEncoders enc) (hrcf : IsComputableRCFDecider rcf) :
    ∃ T : Tests, T.Comp ∧ Agree T enc rcf := by
  obtain ⟨⟨fL, hfL, hL⟩, ⟨fU, hfU, hU⟩, ⟨fTU, hfTU, hTU⟩, ⟨fTL, hfTL, hTL⟩⟩ := henc
  obtain ⟨f, hf, hdec⟩ := hrcf
  exact ⟨⟨f, fL, fU, fTU, fTL⟩, ⟨hf, hfL, hfU, hfTU, hfTL⟩, ⟨hdec, hL, hU, hTU, hTL⟩⟩

/-- The input of a procedure at stage `t₀`. -/
def inputOf {d r : ℕ} (name : EntryName d r) (t₀ : ℕ) (δ : ℚ) : Input := (((d, r), tablesRead name t₀), codeRat δ)

theorem table_inputOf {d r : ℕ} (name : EntryName d r) (δ : ℚ) {s t₀ : ℕ} (hs : s ≤ t₀) :
    table (inputOf name t₀ δ) s = ((d, r), codeBoxTable d r (name.box s)) := by
  unfold table inputOf tablesRead
  simp only [List.getElem?_map, List.getElem?_range (Nat.lt_succ_of_le hs), Option.map_some, Option.getD_some]

section Folds

theorem val_foldl_max (P : ℕ → Bool) (l : List ℕ) (o : Option ℕ) :
    val (l.foldl (fun o i => cond (P i && lessB (frac o) (frac (some i))) (some i) o) o) =
      l.foldl (fun acc i => if P i = true then max acc (posRatEnum i) else acc) (val o) := by
  induction l generalizing o with
  | nil => rfl
  | cons i l ih =>
    simp only [List.foldl_cons]
    rw [ih]
    congr 1
    cases hP : P i with
    | false => simp
    | true =>
      have hiff := lessB_iff (frac_pos o) (frac_pos (some i))
      cases hless : lessB (frac o) (frac (some i)) with
      | false =>
        have hle : posRatEnum i ≤ val o := by
          by_contra hlt
          have := hiff.mpr (not_le.mp hlt)
          rw [hless] at this
          exact Bool.false_ne_true this
        simp [max_eq_left hle]
      | true =>
        have hlt : val o < posRatEnum i := hiff.mp hless
        simp [val_some, max_eq_right hlt.le]

theorem map_foldl_min (P : ℕ → Bool) (l : List ℕ) (o : Option ℕ) :
    (l.foldl (fun o i => cond (P i && (o.isNone || lessB (frac (some i)) (frac o))) (some i) o) o).map posRatEnum =
      l.foldl (fun acc i => if P i = true then (match acc with
        | none => some (posRatEnum i)
        | some a => some (min a (posRatEnum i))) else acc) (o.map posRatEnum) := by
  induction l generalizing o with
  | nil => rfl
  | cons i l ih =>
    simp only [List.foldl_cons]
    rw [ih]
    congr 1
    cases hP : P i with
    | false => simp
    | true =>
      rcases o with _ | j
      · simp
      · have hiff := lessB_iff (frac_pos (some i)) (frac_pos (some j))
        cases hless : lessB (frac (some i)) (frac (some j)) with
        | false =>
          have hle : posRatEnum j ≤ posRatEnum i := by
            by_contra hlt
            have := hiff.mpr (not_le.mp hlt)
            rw [hless] at this
            exact Bool.false_ne_true this
          simp [min_eq_left hle]
        | true =>
          have hlt : posRatEnum i < posRatEnum j := hiff.mp hless
          simp [min_eq_right hlt.le]

end Folds

section Procedures

variable {T : Tests} {enc : RCFEncoders} {rcf : RCFDecider} (h : Agree T enc rcf) {d r : ℕ} (name : EntryName d r) (δ : ℚ)
include h

theorem accepted_lower {t t₀ : ℕ} (ht : t ≤ t₀) (i : ℕ) :
    accepted T T.lower (inputOf name t₀ δ) t i = (buildUniformAlgorithms enc rcf).lowerAcceptedBy d r name (posRatEnum i) t := by
  refine any_range_congr fun s hs => ?_
  rw [table_inputOf name δ (by omega : s ≤ t₀), ← codeRat_posRatEnum, ← h.lower, ← h.decide]
  rfl

theorem accepted_upper {t t₀ : ℕ} (ht : t ≤ t₀) (i : ℕ) :
    accepted T T.upper (inputOf name t₀ δ) t i = (buildUniformAlgorithms enc rcf).upperAcceptedBy d r name (posRatEnum i) t := by
  refine any_range_congr fun s hs => ?_
  rw [table_inputOf name δ (by omega : s ≤ t₀), ← codeRat_posRatEnum, ← h.upper, ← h.decide]
  rfl

theorem val_low {t t₀ : ℕ} (ht : t ≤ t₀) :
    val (low T (inputOf name t₀ δ) t) = (buildUniformAlgorithms enc rcf).runningLower d r name t := by
  unfold low
  simp only [accepted_lower h name δ ht]
  rw [val_foldl_max, val_none]
  rfl

theorem val_subLow {t t₀ : ℕ} (ht : t ≤ t₀) :
    val (subLow T (inputOf name t₀ δ) t) = (buildUniformAlgorithms enc rcf).runningSubLower d r name t := by
  have hless : ∀ i, lessB (frac (some i)) (frac (low T (inputOf name t₀ δ) t)) =
      decide (posRatEnum i < (buildUniformAlgorithms enc rcf).runningLower d r name t) := by
    intro i
    rw [Bool.eq_iff_iff, decide_eq_true_iff, lessB_iff (frac_pos _) (frac_pos _), ← val_low h name δ ht]
    rfl
  unfold subLow
  simp only [accepted_lower h name δ ht, hless]
  rw [val_foldl_max (fun i => (buildUniformAlgorithms enc rcf).lowerAcceptedBy d r name (posRatEnum i) t &&
    decide (posRatEnum i < (buildUniformAlgorithms enc rcf).runningLower d r name t)), val_none]
  rfl

theorem map_high {t t₀ : ℕ} (ht : t ≤ t₀) :
    (high T (inputOf name t₀ δ) t).map posRatEnum = (buildUniformAlgorithms enc rcf).runningUpper d r name t := by
  unfold high
  simp only [accepted_upper h name δ ht]
  rw [map_foldl_min]
  rfl

theorem ratio_mean {x y : ℕ × ℕ} (hx : 0 < x.2) (hy : 0 < y.2) : ratio (mean x y) = (ratio x + ratio y) / 2 := by
  have hx' : (x.2 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hx.ne'
  have hy' : (y.2 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hy.ne'
  unfold ratio mean
  push_cast
  field_simp

/-- The computation of the gap. -/
theorem map_gapStep (hδ : 0 < δ) (t : ℕ) :
    (gapStep T (inputOf name t δ) t).map ratio = (buildUniformAlgorithms enc rcf).computeGapStep d r name δ t := by
  unfold gapStep UniformAlgorithms.computeGapStep
  rw [← map_high h name δ le_rfl, ← val_low h name δ le_rfl]
  rcases high T (inputOf name t δ) t with _ | u
  · rfl
  · have hclose := closeB_iff hδ (frac_pos (some u)) (frac_pos (low T (inputOf name t δ) t))
    simp only [Option.bind_some, Option.map_some]
    by_cases hlt : posRatEnum u - val (low T (inputOf name t δ) t) < δ
    · rw [if_pos hlt, show closeB (inputOf name t δ).2 _ _ = true from hclose.mpr hlt]
      simp only [cond_true, Option.map_some, ratio_mean h (frac_pos _) (frac_pos _)]
      rfl
    · rw [if_neg hlt, show closeB (inputOf name t δ).2 _ _ = false from Bool.eq_false_iff.mpr fun hc => hlt (hclose.mp hc)]
      rfl

theorem gapStep_pos {a : Input} {t : ℕ} {p : ℕ × ℕ} (hp : gapStep T a t = some p) : 0 < p.2 := by
  unfold gapStep at hp
  revert hp
  rcases high T a t with _ | u
  · simp
  · intro hp
    simp only [Option.bind_some] at hp
    cases hc : closeB a.2 (frac (some u)) (frac (low T a t)) with
    | false => rw [hc] at hp; simp at hp
    | true =>
      rw [hc] at hp
      simp only [cond_true, Option.some.injEq] at hp
      rw [← hp]
      exact Nat.mul_pos Nat.two_pos (Nat.mul_pos (frac_pos _) (frac_pos _))

/-- The rational numbers of a bracket. -/
def bracketVal (b : (Option ℕ × Option ℕ) × ℕ) : ℚ × ℚ × ℚ := (val b.1.1, val b.1.2, posRatEnum b.2)

theorem val_pos_iff (o : Option ℕ) : 0 < val o ↔ o.isSome = true := by
  rcases o with _ | i
  · simp [val_none]
  · simp [val_some, posRatEnum_pos']

theorem map_bracket (hδ : 0 < δ) {s t₀ : ℕ} (hs : s ≤ t₀) :
    (bracket T (inputOf name t₀ δ) s).map bracketVal = (buildUniformAlgorithms enc rcf).bracketAt d r name δ s := by
  unfold bracket UniformAlgorithms.bracketAt
  rw [← map_high h name δ hs, ← val_low h name δ hs, ← val_subLow h name δ hs]
  rcases high T (inputOf name t₀ δ) s with _ | u
  · rfl
  · simp only [Option.bind_some, Option.map_some]
    have hclose0 : closeB (inputOf name t₀ δ).2 (frac (some u)) (0, 1) = true ↔ posRatEnum u < δ := by
      have := closeB_iff hδ (frac_pos (some u)) (y := (0, 1)) Nat.one_pos
      rw [show ratio (0, 1) = 0 by simp [ratio], sub_zero] at this
      exact this
    have hclose := closeB_iff hδ (frac_pos (some u)) (frac_pos (subLow T (inputOf name t₀ δ) s))
    have hless := lessB_iff (frac_pos (subLow T (inputOf name t₀ δ) s)) (frac_pos (low T (inputOf name t₀ δ) s))
    by_cases h1 : posRatEnum u < δ
    · rw [if_pos h1, hclose0.mpr h1]
      simp [bracketVal, val_none]
    · rw [if_neg h1, show closeB (inputOf name t₀ δ).2 (frac (some u)) (0, 1) = false from
        Bool.eq_false_iff.mpr fun hc => h1 (hclose0.mp hc)]
      simp only [cond_false]
      have hcond : ((subLow T (inputOf name t₀ δ) s).isSome &&
          (lessB (frac (subLow T (inputOf name t₀ δ) s)) (frac (low T (inputOf name t₀ δ) s)) &&
            closeB (inputOf name t₀ δ).2 (frac (some u)) (frac (subLow T (inputOf name t₀ δ) s)))) = true ↔
          (decide (0 < val (subLow T (inputOf name t₀ δ) s)) &&
            decide (val (subLow T (inputOf name t₀ δ) s) < val (low T (inputOf name t₀ δ) s)) &&
              decide (posRatEnum u - val (subLow T (inputOf name t₀ δ) s) < δ)) = true := by
        simp only [Bool.and_eq_true, decide_eq_true_iff, and_assoc, val_pos_iff h]
        exact and_congr_right fun _ => and_congr hless hclose
      by_cases h2 : (decide (0 < val (subLow T (inputOf name t₀ δ) s)) &&
            decide (val (subLow T (inputOf name t₀ δ) s) < val (low T (inputOf name t₀ δ) s)) &&
              decide (posRatEnum u - val (subLow T (inputOf name t₀ δ) s) < δ)) = true
      · rw [if_pos h2, hcond.mpr h2]
        rfl
      · rw [if_neg h2, Bool.eq_false_iff.mpr fun hc => h2 (hcond.mp hc)]
        rfl

theorem sizeHigh_eq {t t₀ : ℕ} (ht : t ≤ t₀) (u : ℕ) :
    sizeHigh T (inputOf name t₀ δ) t u = (List.range (t + 1)).findSome? fun s =>
      (buildUniformAlgorithms enc rcf).thresholdUpperTest d r (name.box s) (posRatEnum u) s := by
  refine findSome_range_congr fun s hs => ?_
  rw [table_inputOf name δ (by omega : s ≤ t₀), ← codeRat_posRatEnum, ← h.sizeUpper]
  simp only [buildUniformAlgorithms]
  rcases enc.encodeThresholdUpper d r (name.box s) (posRatEnum u) s with _ | ⟨m, φ⟩
  · rfl
  · simp only [Option.map_some, Option.bind_some, ← h.decide]
    cases rcf.decide φ <;> rfl

theorem sizeLow_eq {t t₀ : ℕ} (ht : t ≤ t₀) (l q : Option ℕ) :
    sizeLow T (inputOf name t₀ δ) t l q = (List.range (t + 1)).findSome? fun s =>
      (buildUniformAlgorithms enc rcf).thresholdLowerTest d r (name.box s) (val l) (val q) s := by
  refine findSome_range_congr fun s hs => ?_
  rw [table_inputOf name δ (by omega : s ≤ t₀), ← codeRat_val, ← codeRat_val, ← h.sizeLower]
  simp only [buildUniformAlgorithms]
  rcases enc.encodeThresholdLower d r (name.box s) (val l) (val q) s with _ | ⟨m, φ⟩
  · rfl
  · simp only [Option.map_some, Option.bind_some, ← h.decide]
    cases rcf.decide φ <;> rfl

/-- The computation of the size threshold. -/
theorem sizeStep_eq (hδ : 0 < δ) (t : ℕ) :
    sizeStep T (inputOf name t δ) t = (buildUniformAlgorithms enc rcf).computeThresholdStep d r name δ t := by
  have hfrozen : ((List.range (t + 1)).findSome? (bracket T (inputOf name t δ))).map bracketVal =
      (buildUniformAlgorithms enc rcf).firstFrozenBracket d r name δ t := by
    rw [List.map_findSome?]
    exact findSome_range_congr fun s hs => map_bracket h name δ hδ (Nat.lt_succ_iff.mp hs)
  unfold sizeStep UniformAlgorithms.computeThresholdStep
  rw [← hfrozen]
  rcases (List.range (t + 1)).findSome? (bracket T (inputOf name t δ)) with _ | ⟨⟨l, q⟩, u⟩
  · rfl
  · simp only [Option.bind_some, Option.map_some, bracketVal, sizeHigh_eq h name δ le_rfl, sizeLow_eq h name δ le_rfl]
    rcases (List.range (t + 1)).findSome? fun s =>
      (buildUniformAlgorithms enc rcf).thresholdUpperTest d r (name.box s) (posRatEnum u) s with _ | m₁
    · simp
    · rcases l with _ | i
      · simp [val_none]
      · have hne : val (some i) ≠ 0 := (posRatEnum_pos' i).ne'
        simp only [Option.bind_some, Option.isNone_some, cond_false, if_neg hne]
        rcases (List.range (t + 1)).findSome? fun s =>
          (buildUniformAlgorithms enc rcf).thresholdLowerTest d r (name.box s) (val (some i)) (val q) s with _ | m₂ <;> rfl

end Procedures

end UniqueGroundState1DSpectralGap.Search
