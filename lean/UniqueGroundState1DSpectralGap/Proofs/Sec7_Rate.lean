-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import UniqueGroundState1DSpectralGap.Proofs.Sec6_Comp

@[expose] public section

namespace UniqueGroundState1DSpectralGap

open scoped BigOperators
open Filter Topology

/-! ## Section 7: Effective size threshold, uniform over all on-site symmetry twists

Proves Theorem 7.1 (`thm_7_1_effective_size_threshold_of`) using the frozen-bracket
finite-query procedure `computeThresholdStep`:
1. Freezing lemma: if `bracketAt` returns `some B` at some stage, then `firstFrozenBracket`
   freezes permanently to the first such bracket `B₀` for all `t ≥ s₀`.
2. Section 7 contradiction algebra: from witness `(a, c, e)` with `0 < a < 1 < c`, `0 < e`,
   `c * l + 2 * e < a * q`, `-e / a ≤ b`, `(b + γ) * a ≤ normBWv < c * γ_{n,g} + e`,
   we deduce `l < γ_{n,g}` for every `n ≥ 16 (m₂ + 1)^2` and every twist `g`.
3. Termination and soundness for BOTH `γ = 0` (upper branch) and `γ > 0` (either `u < δ`
   branch or `0 < l₁ < q < γ < u` two-sided branch). -/

/-- Section 7 contradiction algebra: if `0 < a`, `0 < e`, `c * l + 2 * e < a * q`, `q < γ`,
and `γ_{n,g} ≤ l` implies `∃ b normBWv, -e / a ≤ b ∧ (b + γ) * a ≤ normBWv ∧ normBWv < c * γ_{n,g} + e`,
then `l < γ_{n,g}`. -/
theorem section7_lower_contradiction {a c e l q γ γng : ℝ}
    (ha : 0 < a) (hc : 0 < c) (hqγ : q < γ)
    (hslack : c * l + 2 * e < a * q)
    (hcontra : γng ≤ l → ∃ b normBWv : ℝ,
      -e / a ≤ b ∧ (b + γ) * a ≤ normBWv ∧ normBWv < c * γng + e) :
    l < γng := by
  by_contra hle
  push Not at hle
  obtain ⟨b, normBWv, hb, hlo, hhi⟩ := hcontra hle
  have hba : -e ≤ b * a := by
    have := mul_le_mul_of_nonneg_right hb (le_of_lt ha)
    rwa [div_mul_cancel₀ _ (ne_of_gt ha)] at this
  have hga : a * q < γ * a := by nlinarith
  have hcng : c * γng ≤ c * l := mul_le_mul_of_nonneg_left hle (le_of_lt hc)
  linarith

/-- Helper for `List.findSome?` on `List.range`: if `f s = some v`, then for all `t ≥ s`,
`(List.range (t + 1)).findSome? f` is `some w` (and equals the FIRST hit). -/
theorem range_findSome?_some_of_hit {α : Type*} (f : ℕ → Option α) {s : ℕ} {v : α}
    (hs : f s = some v) (t : ℕ) (hst : s ≤ t) :
    ∃ w : α, (List.range (t + 1)).findSome? f = some w := by
  have hne : (List.range (t + 1)).findSome? f ≠ none := by
    intro hnone
    rw [List.findSome?_eq_none_iff] at hnone
    have h0 := hnone s (List.mem_range.mpr (by omega))
    rw [hs] at h0; exact absurd h0 (by simp)
  cases h : (List.range (t + 1)).findSome? f with
  | none => exact absurd h hne
  | some w => exact ⟨w, rfl⟩

/-- Helper: if `(List.range (t + 1)).findSome? f = some w`, then `∃ s ≤ t, f s = some w`. -/
theorem range_findSome?_exists {α : Type*} (f : ℕ → Option α) {t : ℕ} {w : α}
    (h : (List.range (t + 1)).findSome? f = some w) :
    ∃ s ≤ t, f s = some w := by
  obtain ⟨s, hs_mem, hfs⟩ := List.exists_of_findSome?_eq_some h
  exact ⟨s, by have := List.mem_range.mp hs_mem; omega, hfs⟩

/-- Stability (freezing) of `(List.range (t + 1)).findSome? f`: once it returns `some B` at
stage `t₀`, it returns the EXACT SAME `some B` for every `t ≥ t₀`! -/
theorem range_findSome?_stable {α : Type*} (f : ℕ → Option α) {t₀ t : ℕ} {B : α}
    (ht : t₀ ≤ t) (h0 : (List.range (t₀ + 1)).findSome? f = some B) :
    (List.range (t + 1)).findSome? f = some B := by
  have hpref : List.range (t + 1) =
      List.range (t₀ + 1) ++ (List.range (t - t₀)).map (fun x => t₀ + 1 + x) := by
    have h1 : t + 1 = (t₀ + 1) + (t - t₀) := by omega
    rw [h1, List.range_add]
  rw [hpref, List.findSome?_append, h0]
  rfl

/-- Proof of **Theorem 7.1 (Effective size threshold, uniform in all on-site symmetry twists)**. -/
theorem thm_7_1_effective_size_threshold_of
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
          (∃ t : ℕ, ∃ n₀ : ℕ, alg.computeThresholdStep spec.d spec.r name δ t = some n₀) ∧
          (∀ t : ℕ, ∀ n₀ : ℕ, alg.computeThresholdStep spec.d spec.r name δ t = some n₀ →
            ∀ (n : ℕ) (hn : 1 ≤ n), n₀ ≤ n → ∀ g : OnSiteSymmetry spec,
              |ringGap spec n hn g - bulkGap spec ω| < (δ : ℝ)) := by
  intro alg spec bg name hname ω hω huniq δ hδ
  have hgap_nn : 0 ≤ bulkGap spec ω := bulkGap_nonneg_of_groundState spec ω hω
  have hδr : (0 : ℝ) < (δ : ℝ) := Rat.cast_pos.mpr hδ
  -- Helper: any accepted positive `h` satisfies `(h : ℝ) < bulkGap spec ω`.
  have hacc_lt : ∀ h : ℚ, 0 < h → ∀ s : ℕ,
      alg.lowerAcceptedBy spec.d spec.r name h s = true → (h : ℝ) < bulkGap spec ω := by
    intro h hh s hacc
    rw [lowerAcceptedBy_eq_true] at hacc
    obtain ⟨s', _, hs'⟩ := hacc
    have hcert := (real.lower_iff spec name hname h hh).mp ⟨s', hs'⟩
    obtain ⟨ω', hω', _, hlt⟩ := (hCertIff spec bg h hh).mp hcert
    obtain ⟨ω₀, _, hu⟩ := huniq
    rwa [(hu ω' hω').trans (hu ω hω).symm] at hlt
  -- Helper: `runningLower s` is either `0` or `< bulkGap spec ω`.
  have hrun_lt_of_pos : ∀ s : ℕ, 0 < alg.runningLower spec.d spec.r name s →
      (alg.runningLower spec.d spec.r name s : ℝ) < bulkGap spec ω := by
    intro s hpos
    unfold UniformAlgorithms.runningLower at hpos ⊢
    rcases foldl_max_eq_init_or_mem (List.range (s + 1))
      (fun i => alg.lowerAcceptedBy spec.d spec.r name (posRatEnum i) s) posRatEnum 0 with h0 | ⟨i, _, hacc, heq⟩
    · rw [h0] at hpos; exact absurd hpos (lt_irrefl 0)
    · rw [heq]; exact hacc_lt (posRatEnum i) (posRatEnum_pos i) s hacc
  -- Helper: `runningUpper s = some u ⟹ bulkGap spec ω < u`.
  have hup_gt : ∀ s : ℕ, ∀ u : ℚ, alg.runningUpper spec.d spec.r name s = some u →
      bulkGap spec ω < (u : ℝ) := by
    intro s u hu
    obtain ⟨i, _, hacc, rfl⟩ := foldl_min_mem_of_some _ _ _ hu
    rw [upperAcceptedBy_eq_true] at hacc
    obtain ⟨s', _, hs'⟩ := hacc
    exact real.upper_sound spec name hname ω hω (posRatEnum i) (posRatEnum_pos i) s' hs'
  -- Helper: any bracket returned by `bracketAt s` is valid!
  have hbracket_valid : ∀ s : ℕ, ∀ l₁ q u : ℚ,
      alg.bracketAt spec.d spec.r name δ s = some (l₁, q, u) →
      bulkGap spec ω < (u : ℝ) ∧
      ((l₁ = 0 ∧ u < δ) ∨
       (0 < l₁ ∧ l₁ < q ∧ (q : ℝ) < bulkGap spec ω ∧ u - l₁ < δ)) := by
    intro s l₁ q u hbr
    unfold UniformAlgorithms.bracketAt at hbr
    cases hup : alg.runningUpper spec.d spec.r name s with
    | none => rw [hup] at hbr; exact absurd hbr (by simp)
    | some u' =>
      rw [hup] at hbr
      dsimp only at hbr
      by_cases huδ : u' < δ
      · simp only [huδ, ↓reduceIte] at hbr
        have heq := Prod.mk.inj (Option.some.inj hbr)
        have heq2 := Prod.mk.inj heq.2
        rw [← heq.1, ← heq2.1, ← heq2.2]
        exact ⟨hup_gt s u' hup, Or.inl ⟨rfl, huδ⟩⟩
      · simp only [huδ, ↓reduceIte] at hbr
        by_cases hcond : (0 < alg.runningSubLower spec.d spec.r name s &&
            decide (alg.runningSubLower spec.d spec.r name s < alg.runningLower spec.d spec.r name s) &&
            decide (u' - alg.runningSubLower spec.d spec.r name s < δ)) = true
        · simp only [hcond, ↓reduceIte] at hbr
          have heq := Prod.mk.inj (Option.some.inj hbr)
          have heq2 := Prod.mk.inj heq.2
          rw [← heq.1, ← heq2.1, ← heq2.2]
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
          have hl₁_pos : 0 < alg.runningSubLower spec.d spec.r name s := hcond.1.1
          have hlt_q : alg.runningSubLower spec.d spec.r name s < alg.runningLower spec.d spec.r name s :=
            hcond.1.2
          have hdiff : u' - alg.runningSubLower spec.d spec.r name s < δ := hcond.2
          have hq_pos : 0 < alg.runningLower spec.d spec.r name s := lt_trans hl₁_pos hlt_q
          exact ⟨hup_gt s u' hup, Or.inr ⟨hl₁_pos, hlt_q, hrun_lt_of_pos s hq_pos, hdiff⟩⟩
        · simp only [hcond] at hbr
          exact absurd hbr (by simp)
  constructor
  · -- Part 1: Halting! First show `∃ s₀ B, firstFrozenBracket s₀ = some B`.
    have hbr_ex : ∃ s₀ B, alg.firstFrozenBracket spec.d spec.r name δ s₀ = some B := by
      by_cases hsmall_gap : bulkGap spec ω < (δ : ℝ)
      · -- Case A: `γ < δ` (covers `γ = 0` AND any `γ < δ`!).
        obtain ⟨u₀, hu₀_gt, hu₀_lt⟩ := exists_rat_btwn hsmall_gap
        have hu₀_pos : 0 < u₀ := by
          have : (0 : ℝ) < (u₀ : ℝ) := lt_of_le_of_lt hgap_nn hu₀_gt
          exact_mod_cast this
        obtain ⟨iu, hiu⟩ := posRatEnum_surj hu₀_pos
        obtain ⟨mu, hmu⟩ := real.upper_complete spec name hname ω hω huniq u₀ hu₀_gt
        let s : ℕ := max iu mu
        have hup_hit : ∃ u : ℚ, alg.runningUpper spec.d spec.r name s = some u ∧ u ≤ u₀ := by
          unfold UniformAlgorithms.runningUpper
          have hacc : alg.upperAcceptedBy spec.d spec.r name (posRatEnum iu) s = true := by
            rw [hiu, upperAcceptedBy_eq_true]; exact ⟨mu, le_max_right _ _, hmu⟩
          obtain ⟨u, hu_eq, hu_le⟩ := foldl_min_some_of_mem (List.range (s + 1))
            (fun i => alg.upperAcceptedBy spec.d spec.r name (posRatEnum i) s) posRatEnum none
            (List.mem_range.mpr (by omega)) hacc
          rw [hiu] at hu_le
          exact ⟨u, hu_eq, hu_le⟩
        obtain ⟨u, hu_eq, hu_le⟩ := hup_hit
        have hu_lt_δ : u < δ := lt_of_le_of_lt hu_le (by exact_mod_cast hu₀_lt)
        have hbr : alg.bracketAt spec.d spec.r name δ s = some (0, 0, u) := by
          unfold UniformAlgorithms.bracketAt; rw [hu_eq]; dsimp only; simp [hu_lt_δ]
        obtain ⟨B, hB⟩ := range_findSome?_some_of_hit (alg.bracketAt spec.d spec.r name δ) hbr s le_rfl
        exact ⟨s, B, hB⟩
      · -- Case B: `δ ≤ γ` (so `γ > 0`!). Pick `0 < l₀ < q₀ < γ < u₀` with `u₀ - l₀ < δ`.
        push Not at hsmall_gap
        have hgap_pos : 0 < bulkGap spec ω := lt_of_lt_of_le hδr hsmall_gap
        obtain ⟨l₀, hl₀_gt, hl₀_lt⟩ :=
          exists_rat_btwn (show max 0 (bulkGap spec ω - (δ : ℝ) / 2) < bulkGap spec ω from
            max_lt hgap_pos (by linarith))
        obtain ⟨q₀, hq₀_gt, hq₀_lt⟩ := exists_rat_btwn hl₀_lt
        obtain ⟨u₀, hu₀_gt, hu₀_lt⟩ :=
          exists_rat_btwn (lt_add_of_pos_right (bulkGap spec ω) (half_pos hδr))
        have hl₀_pos : 0 < l₀ := by
          have : (0 : ℝ) < (l₀ : ℝ) := lt_of_le_of_lt (le_max_left _ _) hl₀_gt
          exact_mod_cast this
        have hq₀_pos : 0 < q₀ := lt_trans hl₀_pos (by exact_mod_cast hq₀_gt)
        have hu₀_pos : 0 < u₀ := by
          have : (0 : ℝ) < (u₀ : ℝ) := lt_of_le_of_lt hgap_nn hu₀_gt
          exact_mod_cast this
        obtain ⟨il, hil⟩ := posRatEnum_surj hl₀_pos
        obtain ⟨iq, hiq⟩ := posRatEnum_surj hq₀_pos
        obtain ⟨iu, hiu⟩ := posRatEnum_surj hu₀_pos
        obtain ⟨sl, hsl⟩ := (real.lower_iff spec name hname l₀ hl₀_pos).mpr
          ((hCertIff spec bg l₀ hl₀_pos).mpr ⟨ω, hω, huniq, hl₀_lt⟩)
        obtain ⟨sq, hsq⟩ := (real.lower_iff spec name hname q₀ hq₀_pos).mpr
          ((hCertIff spec bg q₀ hq₀_pos).mpr ⟨ω, hω, huniq, hq₀_lt⟩)
        obtain ⟨mu, hmu⟩ := real.upper_complete spec name hname ω hω huniq u₀ hu₀_gt
        let s : ℕ := max (max il sl) (max (max iq sq) (max iu mu))
        -- At stage `s`: `runningUpper s = some u` (`u ≤ u₀`, `u > γ ≥ δ`), `runningLower s ≥ q₀ > l₀`,
        -- and `runningSubLower s ≥ l₀ > 0`!
        have hup_hit : ∃ u : ℚ, alg.runningUpper spec.d spec.r name s = some u ∧ u ≤ u₀ := by
          unfold UniformAlgorithms.runningUpper
          have hacc : alg.upperAcceptedBy spec.d spec.r name (posRatEnum iu) s = true := by
            rw [hiu, upperAcceptedBy_eq_true]; exact ⟨mu, by omega, hmu⟩
          obtain ⟨u, hu_eq, hu_le⟩ := foldl_min_some_of_mem (List.range (s + 1))
            (fun i => alg.upperAcceptedBy spec.d spec.r name (posRatEnum i) s) posRatEnum none
            (List.mem_range.mpr (by omega)) hacc
          rw [hiu] at hu_le
          exact ⟨u, hu_eq, hu_le⟩
        obtain ⟨u, hu_eq, hu_le⟩ := hup_hit
        have hu_not_lt : ¬ (u < δ) := by
          intro hlt
          have : (u : ℝ) < (δ : ℝ) := by exact_mod_cast hlt
          linarith [hup_gt s u hu_eq]
        have hq_ge : q₀ ≤ alg.runningLower spec.d spec.r name s := by
          unfold UniformAlgorithms.runningLower
          rw [← hiq]
          exact foldl_max_mem_le _ _ _ 0 (List.mem_range.mpr (by omega))
            (by rw [hiq, lowerAcceptedBy_eq_true]; exact ⟨sq, by omega, hsq⟩)
        have hl₀_lt_q : l₀ < alg.runningLower spec.d spec.r name s :=
          lt_of_lt_of_le (by exact_mod_cast hq₀_gt) hq_ge
        have hl₁_ge : l₀ ≤ alg.runningSubLower spec.d spec.r name s := by
          unfold UniformAlgorithms.runningSubLower
          rw [← hil]
          refine foldl_max_mem_le _ _ _ 0 (List.mem_range.mpr (by omega)) ?_
          rw [hil]
          simp only [Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨(lowerAcceptedBy_eq_true alg _ _ _ _ _).mpr ⟨sl, by omega, hsl⟩, hl₀_lt_q⟩
        have hl₁_lt_q : alg.runningSubLower spec.d spec.r name s <
            alg.runningLower spec.d spec.r name s := by
          unfold UniformAlgorithms.runningSubLower
          rcases foldl_max_eq_init_or_mem (List.range (s + 1))
            (fun i => alg.lowerAcceptedBy spec.d spec.r name (posRatEnum i) s &&
              decide (posRatEnum i < alg.runningLower spec.d spec.r name s)) posRatEnum 0 with h0 | ⟨i, _, hcond, heq⟩
          · rw [h0]; exact lt_trans hl₀_pos hl₀_lt_q
          · rw [heq]; simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond; exact hcond.2
        have hl₁_pos : 0 < alg.runningSubLower spec.d spec.r name s := lt_of_lt_of_le hl₀_pos hl₁_ge
        have hdiff_lt : u - alg.runningSubLower spec.d spec.r name s < δ := by
          have hr : (u : ℝ) - (alg.runningSubLower spec.d spec.r name s : ℝ) < (δ : ℝ) := by
            have hu_r : (u : ℝ) ≤ (u₀ : ℝ) := by exact_mod_cast hu_le
            have hl_r : (l₀ : ℝ) ≤ (alg.runningSubLower spec.d spec.r name s : ℝ) := by
              exact_mod_cast hl₁_ge
            have hl₀_r : bulkGap spec ω - (δ : ℝ) / 2 < (l₀ : ℝ) :=
              lt_of_le_of_lt (le_max_right _ _) hl₀_gt
            linarith
          exact_mod_cast hr
        have hbr : alg.bracketAt spec.d spec.r name δ s =
            some (alg.runningSubLower spec.d spec.r name s, alg.runningLower spec.d spec.r name s, u) := by
          unfold UniformAlgorithms.bracketAt
          rw [hu_eq]
          dsimp only
          have hcond : (0 < alg.runningSubLower spec.d spec.r name s &&
              decide (alg.runningSubLower spec.d spec.r name s < alg.runningLower spec.d spec.r name s) &&
              decide (u - alg.runningSubLower spec.d spec.r name s < δ)) = true := by
            simp [hl₁_pos, hl₁_lt_q, hdiff_lt]
          simp [hu_not_lt, hcond]
        obtain ⟨B, hB⟩ := range_findSome?_some_of_hit (alg.bracketAt spec.d spec.r name δ) hbr s le_rfl
        exact ⟨s, B, hB⟩
    -- Now freeze `B = (l₁, q, u)` at `s₀` and wait for the cutoff witness hits!
    obtain ⟨s₀, ⟨l₁, q, u⟩, hfrz⟩ := hbr_ex
    obtain ⟨s_br, _, hbr_at⟩ := range_findSome?_exists _ hfrz
    obtain ⟨hu_gt, hcase⟩ := hbracket_valid s_br l₁ q u hbr_at
    obtain ⟨s₁, m₁, hm₁⟩ := real.threshold_upper_complete spec name hname ω hω huniq u hu_gt
    rcases hcase with ⟨rfl, _⟩ | ⟨hl₁_pos, hlt_q, hq_lt, _⟩
    · -- `l₁ = 0` branch: upper cutoff alone suffices!
      let T := max s₀ s₁
      have hfrzT := range_findSome?_stable _ (le_max_left s₀ s₁) hfrz
      obtain ⟨m₁', hm₁'⟩ := range_findSome?_some_of_hit
        (fun s => alg.thresholdUpperTest spec.d spec.r (name.box s) u s) hm₁ T (le_max_right s₀ s₁)
      refine ⟨T, 16 * (m₁' + 1) ^ 2, ?_⟩
      unfold UniformAlgorithms.computeThresholdStep UniformAlgorithms.firstFrozenBracket
      rw [hfrzT]
      dsimp only
      rw [hm₁']
      simp
    · -- `0 < l₁ < q < γ` branch: wait for both `s₁` and `s₂` independently!
      obtain ⟨s₂, m₂, hm₂⟩ :=
        real.threshold_lower_complete spec name hname ω hω huniq l₁ q hl₁_pos hlt_q hq_lt
      let T := max s₀ (max s₁ s₂)
      have hfrzT := range_findSome?_stable _ (le_max_left s₀ (max s₁ s₂)) hfrz
      obtain ⟨m₁', hm₁'⟩ := range_findSome?_some_of_hit
        (fun s => alg.thresholdUpperTest spec.d spec.r (name.box s) u s) hm₁ T (by omega)
      obtain ⟨m₂', hm₂'⟩ := range_findSome?_some_of_hit
        (fun s => alg.thresholdLowerTest spec.d spec.r (name.box s) l₁ q s) hm₂ T (by omega)
      have hl₁_ne : l₁ ≠ 0 := ne_of_gt hl₁_pos
      refine ⟨T, max (16 * (m₁' + 1) ^ 2) (16 * (m₂' + 1) ^ 2), ?_⟩
      unfold UniformAlgorithms.computeThresholdStep UniformAlgorithms.firstFrozenBracket
      rw [hfrzT]
      dsimp only
      rw [hm₁', hm₂']
      simp [hl₁_ne]
  · -- Part 2: Soundness at EVERY halting stage `t`!
    intro t n₀ hn₀ n hn hle g
    unfold UniformAlgorithms.computeThresholdStep at hn₀
    cases hfrz : alg.firstFrozenBracket spec.d spec.r name δ t with
    | none => rw [hfrz] at hn₀; exact absurd hn₀ (by simp)
    | some B =>
      rcases B with ⟨l₁, q, u⟩
      rw [hfrz] at hn₀
      dsimp only at hn₀
      obtain ⟨s_br, _, hbr_at⟩ := range_findSome?_exists _ hfrz
      obtain ⟨hu_gt, hcase⟩ := hbracket_valid s_br l₁ q u hbr_at
      split_ifs at hn₀ with hl₁0
      · -- `l₁ = 0` branch (`u < δ`):
        subst hl₁0
        have huδ : u < δ := by
          rcases hcase with ⟨_, h⟩ | ⟨hpos, _⟩
          · exact h
          · exact absurd hpos (lt_irrefl 0)
        cases hupHit : (List.range (t + 1)).findSome?
            (fun s => alg.thresholdUpperTest spec.d spec.r (name.box s) u s) with
        | none => rw [hupHit] at hn₀; exact absurd hn₀ (by simp)
        | some m₁ =>
          rw [hupHit] at hn₀
          have hn₀_eq : 16 * (m₁ + 1) ^ 2 = n₀ := Option.some.inj hn₀
          obtain ⟨s₁, _, hs₁⟩ := range_findSome?_exists _ hupHit
          have hring_lt : ringGap spec n hn g < (u : ℝ) :=
            real.threshold_upper_sound spec name hname u s₁ m₁ hs₁ n hn (hn₀_eq ▸ hle) g
          have hring_nn : 0 ≤ ringGap spec n hn g := ringGap_nonneg spec n hn g
          have hu_r : (u : ℝ) < (δ : ℝ) := by exact_mod_cast huδ
          rw [abs_lt]
          constructor <;> linarith
      · -- `0 < l₁ < q < γ` branch:
        have hpos_case : 0 < l₁ ∧ l₁ < q ∧ (q : ℝ) < bulkGap spec ω ∧ u - l₁ < δ := by
          rcases hcase with ⟨h0, _⟩ | h
          · exact absurd h0 hl₁0
          · exact h
        obtain ⟨hl₁_pos, hlt_q, hq_lt, hdiff⟩ := hpos_case
        cases hupHit : (List.range (t + 1)).findSome?
            (fun s => alg.thresholdUpperTest spec.d spec.r (name.box s) u s) with
        | none => rw [hupHit] at hn₀; exact absurd hn₀ (by simp)
        | some m₁ =>
          cases hloHit : (List.range (t + 1)).findSome?
              (fun s => alg.thresholdLowerTest spec.d spec.r (name.box s) l₁ q s) with
          | none => rw [hupHit, hloHit] at hn₀; exact absurd hn₀ (by simp)
          | some m₂ =>
            rw [hupHit, hloHit] at hn₀
            have hn₀_eq : max (16 * (m₁ + 1) ^ 2) (16 * (m₂ + 1) ^ 2) = n₀ := Option.some.inj hn₀
            obtain ⟨s₁, _, hs₁⟩ := range_findSome?_exists _ hupHit
            obtain ⟨s₂, _, hs₂⟩ := range_findSome?_exists _ hloHit
            have hle1 : 16 * (m₁ + 1) ^ 2 ≤ n := le_trans (le_max_left _ _) (hn₀_eq ▸ hle)
            have hle2 : 16 * (m₂ + 1) ^ 2 ≤ n := le_trans (le_max_right _ _) (hn₀_eq ▸ hle)
            have hring_lt : ringGap spec n hn g < (u : ℝ) :=
              real.threshold_upper_sound spec name hname u s₁ m₁ hs₁ n hn hle1 g
            obtain ⟨a, c, e, ha, _, hc1, _, hslack, hcontra⟩ :=
              real.threshold_lower_witness spec name hname ω hω huniq l₁ q hl₁_pos hlt_q hq_lt s₂ m₂ hs₂
            have hring_gt : (l₁ : ℝ) < ringGap spec n hn g :=
              section7_lower_contradiction ha (by linarith) hq_lt hslack (hcontra n hn hle2 g)
            have hdiff_r : (u : ℝ) - (l₁ : ℝ) < (δ : ℝ) := by exact_mod_cast hdiff
            have hl₁_lt_gap : (l₁ : ℝ) < bulkGap spec ω :=
              lt_trans (by exact_mod_cast hlt_q) hq_lt
            rw [abs_lt]
            constructor <;> linarith

end UniqueGroundState1DSpectralGap
