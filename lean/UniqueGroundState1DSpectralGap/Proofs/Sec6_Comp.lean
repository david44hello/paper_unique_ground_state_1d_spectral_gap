-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import UniqueGroundState1DSpectralGap.Defs.CitedInputs
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Order.LiminfLimsup

@[expose] public section

namespace UniqueGroundState1DSpectralGap

open scoped BigOperators
open Filter Topology

/-! ## Section 6: Uniform dovetailed semidecision, gap computation, and promise decision

Proves from the SINGLE computable finite-query suite `alg := buildUniformAlgorithms enc rcf`:
1. `posRatEnum` is strictly positive and surjective onto `{ q : ℚ | 0 < q }`.
2. `lowerAcceptedBy` and `upperAcceptedBy` are monotone in stage `t` and exact for `∃ s, ...`.
3. `runningLower` is monotone nondecreasing in `t`, bounded above by `bulkGap spec ω`,
   converges to `bulkGap spec ω` under uniqueness (including `γ = 0`), and stays `0` under
   non-uniqueness.
4. `computeGapStep` halts for every `δ > 0` under uniqueness (including `γ = 0`) and every
   halting output satisfies `|(q : ℝ) - bulkGap spec ω| < δ`.
5. `promiseDecideStep` halts under uniqueness + promise `γ = 0 ∨ γ ≥ h` and decides the case. -/

/-- Every value of `posRatEnum` is strictly positive. -/
theorem posRatEnum_pos (i : ℕ) : 0 < posRatEnum i := by
  unfold posRatEnum
  positivity

/-- Every strictly positive rational appears in `posRatEnum`. -/
theorem posRatEnum_surj {q : ℚ} (hq : 0 < q) : ∃ i : ℕ, posRatEnum i = q := by
  have hnum_pos : 0 < q.num := Rat.num_pos.mpr hq
  have hden_pos : 0 < q.den := q.pos
  let a : ℕ := q.num.toNat - 1
  let b : ℕ := q.den - 1
  refine ⟨Nat.pair a b, ?_⟩
  unfold posRatEnum
  rw [Nat.unpair_pair]
  dsimp only
  have ha : ((a + 1 : ℕ) : ℚ) = (q.num : ℚ) := by
    have h1 : a + 1 = q.num.toNat := by omega
    rw [h1]
    have h2 : (q.num.toNat : ℤ) = q.num := Int.toNat_of_nonneg (le_of_lt hnum_pos)
    exact_mod_cast h2
  have hb : ((b + 1 : ℕ) : ℚ) = (q.den : ℚ) := by
    have h1 : b + 1 = q.den := by omega
    exact_mod_cast h1
  rw [ha, hb, Rat.num_div_den]

/-- Characterization of `lowerAcceptedBy`. -/
theorem lowerAcceptedBy_eq_true (alg : UniformAlgorithms) (d r : ℕ) (name : EntryName d r)
    (h : ℚ) (t : ℕ) :
    alg.lowerAcceptedBy d r name h t = true ↔
      ∃ s ≤ t, alg.lowerTest d r (name.box s) h s = true := by
  unfold UniformAlgorithms.lowerAcceptedBy
  simp only [List.any_eq_true, List.mem_range]
  constructor
  · rintro ⟨s, hs, hacc⟩; exact ⟨s, by omega, hacc⟩
  · rintro ⟨s, hs, hacc⟩; exact ⟨s, by omega, hacc⟩

/-- Monotonicity of `lowerAcceptedBy` in `t`. -/
theorem lowerAcceptedBy_mono (alg : UniformAlgorithms) (d r : ℕ) (name : EntryName d r)
    (h : ℚ) {t₁ t₂ : ℕ} (ht : t₁ ≤ t₂)
    (hacc : alg.lowerAcceptedBy d r name h t₁ = true) :
    alg.lowerAcceptedBy d r name h t₂ = true := by
  rw [lowerAcceptedBy_eq_true] at hacc ⊢
  obtain ⟨s, hs, htest⟩ := hacc
  exact ⟨s, le_trans hs ht, htest⟩

/-- Characterization of `upperAcceptedBy`. -/
theorem upperAcceptedBy_eq_true (alg : UniformAlgorithms) (d r : ℕ) (name : EntryName d r)
    (u : ℚ) (t : ℕ) :
    alg.upperAcceptedBy d r name u t = true ↔
      ∃ s ≤ t, alg.upperTest d r (name.box s) u s = true := by
  unfold UniformAlgorithms.upperAcceptedBy
  simp only [List.any_eq_true, List.mem_range]
  constructor
  · rintro ⟨s, hs, hacc⟩; exact ⟨s, by omega, hacc⟩
  · rintro ⟨s, hs, hacc⟩; exact ⟨s, by omega, hacc⟩

/-- Fold-max helper: `foldl (fun acc i => if P i then max acc (f i) else acc) init L` properties. -/
theorem foldl_max_init_le {α : Type*} (L : List α) (P : α → Bool) (f : α → ℚ) (init : ℚ) :
    init ≤ L.foldl (fun acc x => if P x then max acc (f x) else acc) init := by
  induction L generalizing init with
  | nil => exact le_rfl
  | cons a tl ih =>
    simp only [List.foldl_cons]
    by_cases h : P a = true
    · simp only [h, ↓reduceIte]; exact le_trans (le_max_left _ _) (ih _)
    · simp only [h]; exact ih init

theorem foldl_max_mem_le {α : Type*} (L : List α) (P : α → Bool) (f : α → ℚ) (init : ℚ)
    {x : α} (hx : x ∈ L) (hP : P x = true) :
    f x ≤ L.foldl (fun acc y => if P y then max acc (f y) else acc) init := by
  induction L generalizing init with
  | nil => exact (List.not_mem_nil hx).elim
  | cons a tl ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hx with rfl | htl
    · simp only [hP, ↓reduceIte]
      exact le_trans (le_max_right _ _) (foldl_max_init_le tl P f _)
    · exact ih _ htl

theorem foldl_max_le_of_forall {α : Type*} (L : List α) (P : α → Bool) (f : α → ℚ)
    (init B : ℚ) (hinit : init ≤ B) (hP : ∀ x ∈ L, P x = true → f x ≤ B) :
    L.foldl (fun acc y => if P y then max acc (f y) else acc) init ≤ B := by
  induction L generalizing init with
  | nil => exact hinit
  | cons a tl ih =>
    simp only [List.foldl_cons]
    refine ih _ ?_ (fun y hy => hP y (List.mem_cons_of_mem a hy))
    by_cases h : P a = true
    · simp only [h, ↓reduceIte]
      exact max_le hinit (hP a List.mem_cons_self h)
    · simp only [h]; exact hinit

theorem foldl_max_eq_init_or_mem {α : Type*} (L : List α) (P : α → Bool) (f : α → ℚ) (init : ℚ) :
    L.foldl (fun acc y => if P y then max acc (f y) else acc) init = init ∨
    ∃ x ∈ L, P x = true ∧
      L.foldl (fun acc y => if P y then max acc (f y) else acc) init = f x := by
  induction L generalizing init with
  | nil => exact Or.inl rfl
  | cons a tl ih =>
    simp only [List.foldl_cons]
    by_cases h : P a = true
    · simp only [h, ↓reduceIte]
      rcases ih (max init (f a)) with heq | ⟨x, hx, hPx, heq⟩
      · rcases max_choice init (f a) with hmax | hmax
        · exact Or.inl (heq.trans hmax)
        · exact Or.inr ⟨a, List.mem_cons_self, h, heq.trans hmax⟩
      · exact Or.inr ⟨x, List.mem_cons_of_mem a hx, hPx, heq⟩
    · simp only [h]
      rcases ih init with heq | ⟨x, hx, hPx, heq⟩
      · exact Or.inl heq
      · exact Or.inr ⟨x, List.mem_cons_of_mem a hx, hPx, heq⟩

/-- Fold-min helper for `runningUpper`. -/
theorem foldl_min_some_of_mem {α : Type*} (L : List α) (P : α → Bool) (f : α → ℚ)
    (init : Option ℚ) {x : α} (hx : x ∈ L) (hP : P x = true) :
    ∃ u : ℚ,
      L.foldl (fun acc y =>
        if P y then match acc with | none => some (f y) | some a => some (min a (f y))
        else acc) init = some u ∧ u ≤ f x := by
  have hstep_le : ∀ (M : List α) (a : ℚ),
      ∃ u : ℚ,
        M.foldl (fun acc y =>
          if P y then match acc with | none => some (f y) | some b => some (min b (f y))
          else acc) (some a) = some u ∧ u ≤ a := by
    intro M
    induction M with
    | nil => intro a; exact ⟨a, rfl, le_rfl⟩
    | cons b tl ih =>
      intro a
      simp only [List.foldl_cons]
      by_cases hb : P b = true
      · simp only [hb, ↓reduceIte]
        obtain ⟨u, hu, hle⟩ := ih (min a (f b))
        exact ⟨u, hu, le_trans hle (min_le_left _ _)⟩
      · simp only [hb]; exact ih a
  induction L generalizing init with
  | nil => exact (List.not_mem_nil hx).elim
  | cons a tl ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hx with rfl | htl
    · simp only [hP, ↓reduceIte]
      cases init with
      | none => exact hstep_le tl (f x)
      | some b =>
        obtain ⟨u, hu, hle⟩ := hstep_le tl (min b (f x))
        exact ⟨u, hu, le_trans hle (min_le_right _ _)⟩
    · exact ih _ htl

theorem foldl_min_mem_of_some {α : Type*} (L : List α) (P : α → Bool) (f : α → ℚ)
    {u : ℚ}
    (hres : L.foldl (fun acc y =>
      if P y then match acc with | none => some (f y) | some a => some (min a (f y))
      else acc) none = some u) :
    ∃ x ∈ L, P x = true ∧ f x = u := by
  have hgen : ∀ (M : List α) (init : Option ℚ),
      M.foldl (fun acc y =>
        if P y then match acc with | none => some (f y) | some a => some (min a (f y))
        else acc) init = some u →
      init = some u ∨ ∃ x ∈ M, P x = true ∧ f x = u := by
    intro M
    induction M with
    | nil => intro init h; exact Or.inl h
    | cons a tl ih =>
      intro init h
      simp only [List.foldl_cons] at h
      by_cases ha : P a = true
      · simp only [ha, ↓reduceIte] at h
        rcases ih _ h with hinit | ⟨x, hx, hPx, hfx⟩
        · cases init with
          | none => exact Or.inr ⟨a, List.mem_cons_self, ha, Option.some.inj hinit⟩
          | some b =>
            have hmin := Option.some.inj hinit
            rcases min_choice b (f a) with hchoice | hchoice
            · rw [hchoice] at hmin; exact Or.inl (congrArg some hmin)
            · rw [hchoice] at hmin; exact Or.inr ⟨a, List.mem_cons_self, ha, hmin⟩
        · exact Or.inr ⟨x, List.mem_cons_of_mem a hx, hPx, hfx⟩
      · simp only [ha] at h
        rcases ih init h with hinit | ⟨x, hx, hPx, hfx⟩
        · exact Or.inl hinit
        · exact Or.inr ⟨x, List.mem_cons_of_mem a hx, hPx, hfx⟩
  rcases hgen L none hres with hnone | hex
  · exact absurd hnone (by simp)
  · exact hex

/-- Nonnegativity of `bulkGap` for any ground state `ω`. -/
theorem bulkGap_nonneg_of_groundState (spec : SpinChainSpec) (ω : InfiniteLineState spec.d)
    (hω : IsGroundState spec ω) : 0 ≤ bulkGap spec ω := by
  unfold bulkGap
  by_cases hne : { v : ℝ | ∃ (a : ℤ) (m : ℕ) (X : LocalObs spec.d m),
      0 < localVariance ω a m X ∧ v = (localEnergy spec ω a m X).re / localVariance ω a m X }.Nonempty
  · refine le_csInf hne ?_
    rintro v ⟨a, m, X, hvar, rfl⟩
    exact div_nonneg (hω a m X).2 (le_of_lt hvar)
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sInf_empty]

/-- Proof of **Theorem 1.1 (Semidecidability & running lower bound)** given `thm_1_1_certificate_iff`. -/
theorem thm_1_1_semidecidable_of
    (hCertIff : ∀ (spec : SpinChainSpec) (_bg : ChainBackgroundInputs spec) (h : ℚ),
      0 < h →
      (HasFiniteCertificate spec h ↔
        ∃ ω : InfiniteLineState spec.d,
          IsGroundState spec ω ∧ HasUniqueGroundState spec ∧ (h : ℝ) < bulkGap spec ω))
    (enc : RCFEncoders) (rcf : RCFDecider)
    (real : UniformRCFRealization enc rcf) :
    let alg := buildUniformAlgorithms enc rcf
    ∀ (spec : SpinChainSpec) (_bg : ChainBackgroundInputs spec)
      (name : EntryName spec.d spec.r),
      NamesInteraction spec name →
      (((∃ t : ℕ, alg.existsCertStep spec.d spec.r name t = true) ↔
        ∃ ω : InfiniteLineState spec.d,
          IsGroundState spec ω ∧ HasUniqueGroundState spec ∧ 0 < bulkGap spec ω) ∧
      (∀ t₁ t₂ : ℕ, t₁ ≤ t₂ →
        alg.runningLower spec.d spec.r name t₁ ≤ alg.runningLower spec.d spec.r name t₂) ∧
      (∀ ω : InfiniteLineState spec.d,
        IsGroundState spec ω → HasUniqueGroundState spec →
          Tendsto (fun t => (alg.runningLower spec.d spec.r name t : ℝ))
            atTop (nhds (bulkGap spec ω))) ∧
      (¬ HasUniqueGroundState spec →
        ∀ t : ℕ, alg.runningLower spec.d spec.r name t = 0)) := by
  intro alg spec bg name hname
  -- Helper: any accepted `h = posRatEnum i` implies unique ground state and `h < bulkGap`.
  have hacc_iff : ∀ h : ℚ, 0 < h →
      ((∃ t : ℕ, alg.lowerAcceptedBy spec.d spec.r name h t = true) ↔
        ∃ ω : InfiniteLineState spec.d,
          IsGroundState spec ω ∧ HasUniqueGroundState spec ∧ (h : ℝ) < bulkGap spec ω) := by
    intro h hh
    rw [← hCertIff spec bg h hh, ← real.lower_iff spec name hname h hh]
    constructor
    · rintro ⟨t, ht⟩; rw [lowerAcceptedBy_eq_true] at ht; obtain ⟨s, _, hs⟩ := ht; exact ⟨s, hs⟩
    · rintro ⟨s, hs⟩; exact ⟨s, (lowerAcceptedBy_eq_true alg _ _ _ _ _).mpr ⟨s, le_rfl, hs⟩⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (1) Semidecision iff unique gapped ground state
    constructor
    · rintro ⟨t, ht⟩
      unfold UniformAlgorithms.existsCertStep at ht
      rw [List.any_eq_true] at ht
      obtain ⟨i, _, hi⟩ := ht
      have hpos := posRatEnum_pos i
      obtain ⟨ω, hω, huniq, hlt⟩ := (hacc_iff (posRatEnum i) hpos).mp ⟨t, hi⟩
      exact ⟨ω, hω, huniq, lt_trans (Rat.cast_pos.mpr hpos) hlt⟩
    · rintro ⟨ω, hω, huniq, hpos⟩
      obtain ⟨h, hh0, hhgap⟩ := exists_rat_btwn hpos
      have hh : 0 < h := by exact_mod_cast hh0
      obtain ⟨i, hi⟩ := posRatEnum_surj hh
      obtain ⟨t, ht⟩ := (hacc_iff h hh).mpr ⟨ω, hω, huniq, hhgap⟩
      refine ⟨max i t, ?_⟩
      unfold UniformAlgorithms.existsCertStep
      rw [List.any_eq_true]
      refine ⟨i, List.mem_range.mpr (by omega), ?_⟩
      rw [hi]
      exact lowerAcceptedBy_mono alg _ _ _ _ (le_max_right i t) ht
  · -- (2) Monotonicity of `runningLower`
    intro t₁ t₂ ht
    unfold UniformAlgorithms.runningLower
    refine foldl_max_le_of_forall _ _ _ _ _ (foldl_max_init_le _ _ _ 0) ?_
    intro i hi hacc
    have hi2 : i ∈ List.range (t₂ + 1) := List.mem_range.mpr (by have := List.mem_range.mp hi; omega)
    have hacc2 := lowerAcceptedBy_mono alg _ _ _ _ ht hacc
    exact foldl_max_mem_le _ _ _ 0 hi2 hacc2
  · -- (3) Convergence of `runningLower` to `bulkGap spec ω` under uniqueness (including `γ = 0`)
    intro ω hω huniq
    have hgap_nn : 0 ≤ bulkGap spec ω := bulkGap_nonneg_of_groundState spec ω hω
    -- Upper bound: `runningLower t ≤ bulkGap spec ω` for all `t`.
    have hle_gap : ∀ t : ℕ, (alg.runningLower spec.d spec.r name t : ℝ) ≤ bulkGap spec ω := by
      intro t
      unfold UniformAlgorithms.runningLower
      rcases foldl_max_eq_init_or_mem (List.range (t + 1))
        (fun i => alg.lowerAcceptedBy spec.d spec.r name (posRatEnum i) t) posRatEnum 0 with h0 | ⟨i, _, hacc, heq⟩
      · rw [h0, Rat.cast_zero]; exact hgap_nn
      · rw [heq]
        obtain ⟨ω', hω', _, hlt⟩ := (hacc_iff (posRatEnum i) (posRatEnum_pos i)).mp ⟨t, hacc⟩
        obtain ⟨ω₀, _, hu⟩ := huniq
        have hEq : ω' = ω := (hu ω' hω').trans (hu ω hω).symm
        rw [hEq] at hlt
        exact le_of_lt hlt
    rw [Metric.tendsto_atTop]
    intro ε hε
    by_cases hgap0 : bulkGap spec ω = 0
    · refine ⟨0, fun t _ => ?_⟩
      have hnn : (0 : ℝ) ≤ (alg.runningLower spec.d spec.r name t : ℝ) := by
        have := foldl_max_init_le (List.range (t + 1))
          (fun i => alg.lowerAcceptedBy spec.d spec.r name (posRatEnum i) t) posRatEnum 0
        exact_mod_cast this
      have hle := hle_gap t
      rw [hgap0] at hle ⊢
      have heq0 : (alg.runningLower spec.d spec.r name t : ℝ) = 0 := le_antisymm hle hnn
      rw [heq0, Real.dist_eq, sub_zero, abs_zero]; exact hε
    · have hgap_pos : 0 < bulkGap spec ω := lt_of_le_of_ne hgap_nn (Ne.symm hgap0)
      have hlo_lt : max 0 (bulkGap spec ω - ε / 2) < bulkGap spec ω :=
        max_lt hgap_pos (by linarith)
      obtain ⟨h, hh_gt, hh_lt⟩ := exists_rat_btwn hlo_lt
      have hh_pos : 0 < h := by
        have : (0 : ℝ) < (h : ℝ) := lt_of_le_of_lt (le_max_left _ _) hh_gt
        exact_mod_cast this
      obtain ⟨i, hi⟩ := posRatEnum_surj hh_pos
      obtain ⟨t₀, ht₀⟩ := (hacc_iff h hh_pos).mpr ⟨ω, hω, huniq, hh_lt⟩
      refine ⟨max i t₀, fun t ht => ?_⟩
      have hge_h : (h : ℝ) ≤ (alg.runningLower spec.d spec.r name t : ℝ) := by
        have hq : h ≤ alg.runningLower spec.d spec.r name t := by
          unfold UniformAlgorithms.runningLower
          rw [← hi]
          exact foldl_max_mem_le _ _ _ 0 (List.mem_range.mpr (by omega))
            (by rw [hi]; exact lowerAcceptedBy_mono alg _ _ _ _ (le_trans (le_max_right i t₀) ht) ht₀)
        exact_mod_cast hq
      have hle := hle_gap t
      have hgt_sub : bulkGap spec ω - ε / 2 < (h : ℝ) := lt_of_le_of_lt (le_max_right _ _) hh_gt
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith
  · -- (4) Under non-uniqueness, `runningLower t = 0` for all `t`
    intro hnotuniq t
    unfold UniformAlgorithms.runningLower
    rcases foldl_max_eq_init_or_mem (List.range (t + 1))
      (fun i => alg.lowerAcceptedBy spec.d spec.r name (posRatEnum i) t) posRatEnum 0 with h0 | ⟨i, _, hacc, _⟩
    · exact h0
    · exfalso
      obtain ⟨_, _, huniq, _⟩ := (hacc_iff (posRatEnum i) (posRatEnum_pos i)).mp ⟨t, hacc⟩
      exact hnotuniq huniq

/-- Proof of **Theorem 1.1 (Uniform gap computability)** given `thm_1_1_certificate_iff`. -/
theorem thm_1_1_gap_computable_of
    (hCertIff : ∀ (spec : SpinChainSpec) (_bg : ChainBackgroundInputs spec) (h : ℚ),
      0 < h →
      (HasFiniteCertificate spec h ↔
        ∃ ω : InfiniteLineState spec.d,
          IsGroundState spec ω ∧ HasUniqueGroundState spec ∧ (h : ℝ) < bulkGap spec ω))
    (enc : RCFEncoders) (rcf : RCFDecider)
    (real : UniformRCFRealization enc rcf) :
    let alg := buildUniformAlgorithms enc rcf
    ∀ (spec : SpinChainSpec) (_bg : ChainBackgroundInputs spec)
      (name : EntryName spec.d spec.r),
      NamesInteraction spec name →
      ∀ (ω : InfiniteLineState spec.d),
        IsGroundState spec ω → HasUniqueGroundState spec →
        ∀ (δ : ℚ), 0 < δ →
          (∃ t : ℕ, ∃ q : ℚ, alg.computeGapStep spec.d spec.r name δ t = some q) ∧
          (∀ t : ℕ, ∀ q : ℚ, alg.computeGapStep spec.d spec.r name δ t = some q →
            |(q : ℝ) - bulkGap spec ω| < (δ : ℝ)) := by
  intro alg spec bg name hname ω hω huniq δ hδ
  have hsemi := thm_1_1_semidecidable_of hCertIff enc rcf real spec bg name hname
  have hgap_nn : 0 ≤ bulkGap spec ω := bulkGap_nonneg_of_groundState spec ω hω
  have hδr : (0 : ℝ) < (δ : ℝ) := Rat.cast_pos.mpr hδ
  -- Helper: `runningLower t ≤ bulkGap spec ω`.
  have hlow_le : ∀ t : ℕ, (alg.runningLower spec.d spec.r name t : ℝ) ≤ bulkGap spec ω := by
    intro t
    unfold UniformAlgorithms.runningLower
    rcases foldl_max_eq_init_or_mem (List.range (t + 1))
      (fun i => alg.lowerAcceptedBy spec.d spec.r name (posRatEnum i) t) posRatEnum 0 with h0 | ⟨i, _, hacc, heq⟩
    · rw [h0, Rat.cast_zero]; exact hgap_nn
    · rw [heq]
      rw [lowerAcceptedBy_eq_true] at hacc
      obtain ⟨s, _, hs⟩ := hacc
      have hcert := (real.lower_iff spec name hname (posRatEnum i) (posRatEnum_pos i)).mp ⟨s, hs⟩
      obtain ⟨ω', hω', _, hlt⟩ := (hCertIff spec bg _ (posRatEnum_pos i)).mp hcert
      obtain ⟨ω₀, _, hu⟩ := huniq
      rw [(hu ω' hω').trans (hu ω hω).symm] at hlt
      exact le_of_lt hlt
  -- Helper: `runningUpper t = some u ⟹ bulkGap spec ω < u`.
  have hup_gt : ∀ t : ℕ, ∀ u : ℚ, alg.runningUpper spec.d spec.r name t = some u →
      bulkGap spec ω < (u : ℝ) := by
    intro t u hu
    obtain ⟨i, _, hacc, rfl⟩ := foldl_min_mem_of_some _ _ _ hu
    rw [upperAcceptedBy_eq_true] at hacc
    obtain ⟨s, _, hs⟩ := hacc
    exact real.upper_sound spec name hname ω hω (posRatEnum i) (posRatEnum_pos i) s hs
  constructor
  · -- Halting: pick upper rational `u₀ ∈ (γ, γ + δ/2)` and wait until `runningLower t > γ - δ/2`.
    obtain ⟨u₀, hu₀_gt, hu₀_lt⟩ := exists_rat_btwn (lt_add_of_pos_right (bulkGap spec ω) (half_pos hδr))
    have hu₀_pos : 0 < u₀ := by
      have : (0 : ℝ) < (u₀ : ℝ) := lt_of_le_of_lt hgap_nn hu₀_gt
      exact_mod_cast this
    obtain ⟨iu, hiu⟩ := posRatEnum_surj hu₀_pos
    obtain ⟨mu, hmu⟩ := real.upper_complete spec name hname ω hω huniq u₀ hu₀_gt
    have hlow_tend := hsemi.2.2.1 ω hω huniq
    obtain ⟨tl, htl⟩ := (Metric.tendsto_atTop.mp hlow_tend) ((δ : ℝ) / 2) (half_pos hδr)
    let T : ℕ := max tl (max iu mu)
    have hup_hit : ∃ u : ℚ, alg.runningUpper spec.d spec.r name T = some u ∧ u ≤ u₀ := by
      unfold UniformAlgorithms.runningUpper
      have hiu_mem : iu ∈ List.range (T + 1) := List.mem_range.mpr (by omega)
      have hacc_u : alg.upperAcceptedBy spec.d spec.r name (posRatEnum iu) T = true := by
        rw [hiu, upperAcceptedBy_eq_true]
        exact ⟨mu, by omega, hmu⟩
      obtain ⟨u, hu_eq, hu_le⟩ := foldl_min_some_of_mem (List.range (T + 1))
        (fun i => alg.upperAcceptedBy spec.d spec.r name (posRatEnum i) T) posRatEnum none
        hiu_mem hacc_u
      rw [hiu] at hu_le
      exact ⟨u, hu_eq, hu_le⟩
    obtain ⟨u, hu_eq, hu_le⟩ := hup_hit
    have hlt_l : bulkGap spec ω - (δ : ℝ) / 2 < (alg.runningLower spec.d spec.r name T : ℝ) := by
      have h0 := htl T (le_max_left _ _)
      rw [Real.dist_eq, abs_lt] at h0
      linarith
    have hdiff_lt : u - alg.runningLower spec.d spec.r name T < δ := by
      have hr : (u : ℝ) - (alg.runningLower spec.d spec.r name T : ℝ) < (δ : ℝ) := by
        have hu_r : (u : ℝ) ≤ (u₀ : ℝ) := by exact_mod_cast hu_le
        linarith
      exact_mod_cast hr
    refine ⟨T, (alg.runningLower spec.d spec.r name T + u) / 2, ?_⟩
    unfold UniformAlgorithms.computeGapStep
    rw [hu_eq]
    dsimp only
    simp [hdiff_lt]
  · -- Soundness at EVERY halting stage
    intro t q hq
    unfold UniformAlgorithms.computeGapStep at hq
    cases hup : alg.runningUpper spec.d spec.r name t with
    | none => rw [hup] at hq; exact absurd hq (by simp)
    | some u =>
      rw [hup] at hq
      dsimp only at hq
      by_cases hdiff : u - alg.runningLower spec.d spec.r name t < δ
      · simp only [hdiff, ↓reduceIte] at hq
        have hq_eq : (alg.runningLower spec.d spec.r name t + u) / 2 = q := Option.some.inj hq
        have hlo := hlow_le t
        have hhi := hup_gt t u hup
        have hdiff_r : (u : ℝ) - (alg.runningLower spec.d spec.r name t : ℝ) < (δ : ℝ) := by
          exact_mod_cast hdiff
        have hqr : (q : ℝ) = ((alg.runningLower spec.d spec.r name t : ℝ) + (u : ℝ)) / 2 := by
          rw [← hq_eq]; push_cast; ring
        rw [hqr, abs_lt]
        constructor <;> linarith
      · simp only [hdiff, ↓reduceIte] at hq; exact absurd hq (by simp)

/-- Proof of **Section 6 (Promised zero-vs-gapped decision under uniqueness)**. -/
theorem sec_6_promise_decision_of
    (hCertIff : ∀ (spec : SpinChainSpec) (_bg : ChainBackgroundInputs spec) (h : ℚ),
      0 < h →
      (HasFiniteCertificate spec h ↔
        ∃ ω : InfiniteLineState spec.d,
          IsGroundState spec ω ∧ HasUniqueGroundState spec ∧ (h : ℝ) < bulkGap spec ω))
    (enc : RCFEncoders) (rcf : RCFDecider)
    (real : UniformRCFRealization enc rcf) :
    let alg := buildUniformAlgorithms enc rcf
    ∀ (spec : SpinChainSpec) (_bg : ChainBackgroundInputs spec)
      (name : EntryName spec.d spec.r),
      NamesInteraction spec name →
      ∀ (ω : InfiniteLineState spec.d),
        IsGroundState spec ω → HasUniqueGroundState spec →
        ∀ (h : ℚ), 0 < h →
          (bulkGap spec ω = 0 ∨ (h : ℝ) ≤ bulkGap spec ω) →
          (∃ t : ℕ, ∃ b : Bool, alg.promiseDecideStep spec.d spec.r name h t = some b) ∧
          (∀ t : ℕ, ∀ b : Bool, alg.promiseDecideStep spec.d spec.r name h t = some b →
            (b = false ↔ bulkGap spec ω = 0) ∧ (b = true ↔ (h : ℝ) ≤ bulkGap spec ω)) := by
  intro alg spec bg name hname ω hω huniq h hh hprom
  have hcomp := thm_1_1_gap_computable_of hCertIff enc rcf real spec bg name hname ω hω huniq
    (h / 2) (half_pos hh)
  have hhr : (0 : ℝ) < (h : ℝ) := Rat.cast_pos.mpr hh
  constructor
  · obtain ⟨t, q, hq⟩ := hcomp.1
    refine ⟨t, decide (h / 2 ≤ q), ?_⟩
    unfold UniformAlgorithms.promiseDecideStep
    rw [hq]
  · intro t b hb
    unfold UniformAlgorithms.promiseDecideStep at hb
    cases hstep : alg.computeGapStep spec.d spec.r name (h / 2) t with
    | none => rw [hstep] at hb; exact absurd hb (by simp)
    | some q =>
      rw [hstep] at hb
      have hb_eq : decide (h / 2 ≤ q) = b := Option.some.inj hb
      have hdist : |(q : ℝ) - bulkGap spec ω| < ((h / 2 : ℚ) : ℝ) := hcomp.2 t q hstep
      have hdist' : |(q : ℝ) - bulkGap spec ω| < (h : ℝ) / 2 := by
        simpa [Rat.cast_div, Rat.cast_ofNat] using hdist
      have habs := abs_lt.mp hdist'
      rcases hprom with hzero | hge
      · rw [hzero] at habs ⊢
        have hq_lt : ¬ (h / 2 ≤ q) := by
          intro hle
          have hler : (h : ℝ) / 2 ≤ (q : ℝ) := by
            have : ((h / 2 : ℚ) : ℝ) ≤ (q : ℝ) := by exact_mod_cast hle
            simpa [Rat.cast_div, Rat.cast_ofNat] using this
          linarith
        have hbf : b = false := by rw [← hb_eq]; exact decide_eq_false hq_lt
        rw [hbf]
        exact ⟨⟨fun _ => rfl, fun _ => rfl⟩, ⟨fun h => absurd h (by decide), fun hle => by linarith⟩⟩
      · have hq_ge : h / 2 ≤ q := by
          have hqr : ((h / 2 : ℚ) : ℝ) ≤ (q : ℝ) := by
            have : (h : ℝ) / 2 < (q : ℝ) := by linarith
            have : ((h / 2 : ℚ) : ℝ) < (q : ℝ) := by simpa [Rat.cast_div, Rat.cast_ofNat] using this
            exact le_of_lt this
          exact_mod_cast hqr
        have hbt : b = true := by rw [← hb_eq]; exact decide_eq_true hq_ge
        rw [hbt]
        exact ⟨⟨fun h => absurd h (by decide), fun h0 => by linarith⟩, ⟨fun _ => hge, fun _ => rfl⟩⟩

end UniqueGroundState1DSpectralGap
