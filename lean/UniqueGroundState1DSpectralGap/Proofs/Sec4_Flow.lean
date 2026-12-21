-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import UniqueGroundState1DSpectralGap.Defs.CitedInputs
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Topology.Algebra.InfiniteSum.Real

@[expose] public section

namespace UniqueGroundState1DSpectralGap

open scoped BigOperators Matrix ComplexOrder
open Filter Topology

/-! ## Section 4: Effective dimension-independent perturbation bound (Theorem 4.1)

This module proves:
1. Exact constant relations `flowConstC M h = 10^7 * flowConstB M h`, `4000 * ε * B < 1`,
   the filter normalization lower bound `2 * (5/6)^12 > 1/5`, and the defect-telescoping
   series bound `2 + 6 * ∑' r, (2*(r+1)+1)/(r+1)^3 ≤ 38 ≤ 10^7`.
2. Mean-value integration of the spectral-flow differential bound on any interval `[0, s]`
   where `P.gap` remains strictly above `h`.
3. The closed-set `sInf` continuity exit argument on `[0, 1]`, yielding
   `thm_4_1_effective_perturbation_stability_proof`.
-/

theorem flowConstC_eq_mul_flowConstB (M h : ℝ) :
    flowConstC M h = (10 : ℝ) ^ 7 * flowConstB M h := by
  unfold flowConstC flowConstB
  ring

theorem flowConstB_pos {M h : ℝ} (hM : 0 ≤ M) (hh : 0 < h) : 0 < flowConstB M h := by
  unfold flowConstB
  have h1 : 0 < 1 + 24 / h := by positivity
  have h2 : 0 < 1 + 1152 * (M + 1) / h := by positivity
  positivity

theorem flowConstC_pos {M h : ℝ} (hM : 0 ≤ M) (hh : 0 < h) : 0 < flowConstC M h := by
  rw [flowConstC_eq_mul_flowConstB]
  have hB := flowConstB_pos hM hh
  positivity

/-- Filter normalization lower bound from Section 4: `2 * (5 / 6) ^ 12 > 1 / 5`. -/
theorem filter_integral_lower_bound : (1 / 5 : ℝ) < 2 * (5 / 6 : ℝ) ^ 12 := by
  norm_num

/-- Transport propagation smallness from Section 4: `ε * C(M, h) < 1 → 4000 * ε * B(M, h) < 1`. -/
theorem transport_prop_small {M ε h : ℝ} (hM : 0 ≤ M) (hε : 0 ≤ ε) (hh : 0 < h)
    (hsmall : ε * flowConstC M h < 1) :
    4000 * ε * flowConstB M h < 1 := by
  have hB : 0 < flowConstB M h := flowConstB_pos hM hh
  have hCB : flowConstC M h = (10 : ℝ) ^ 7 * flowConstB M h := flowConstC_eq_mul_flowConstB M h
  have h1 : ε * ((10 : ℝ) ^ 7 * flowConstB M h) < 1 := hCB ▸ hsmall
  have hnonneg : 0 ≤ ε * flowConstB M h := mul_nonneg hε (le_of_lt hB)
  linarith

/-- Telescoping partial-sum bound `∑_{r < N} (2(r+1)+1)/(r+1)^3 ≤ 6`. -/
theorem defect_series_partial_sum_le (N : ℕ) :
    ∑ r ∈ Finset.range N, (2 * ((r : ℝ) + 1) + 1) / ((r : ℝ) + 1) ^ 3 ≤ 6 := by
  cases N with
  | zero => simp
  | succ m =>
    rw [Finset.sum_range_succ']
    have h0 : (2 * (((0 : ℕ) : ℝ) + 1) + 1) / (((0 : ℕ) : ℝ) + 1) ^ 3 = 3 := by norm_num
    rw [h0]
    have hterm : ∀ r : ℕ,
        (2 * (((r + 1 : ℕ) : ℝ) + 1) + 1) / (((r + 1 : ℕ) : ℝ) + 1) ^ 3 ≤
          3 * (1 / ((r : ℝ) + 1) - 1 / ((r : ℝ) + 2)) := by
      intro r
      have hr1 : (0 : ℝ) < (r : ℝ) + 1 := by positivity
      have hr2 : (0 : ℝ) < (r : ℝ) + 2 := by positivity
      have hcast : (((r + 1 : ℕ) : ℝ) + 1) = (r : ℝ) + 2 := by push_cast; ring
      rw [hcast]
      have hsub : 1 / ((r : ℝ) + 1) - 1 / ((r : ℝ) + 2) =
          1 / (((r : ℝ) + 1) * ((r : ℝ) + 2)) := by
        field_simp
        ring
      rw [hsub]
      rw [div_le_iff₀ (by positivity)]
      have hnum : 3 * (1 / (((r : ℝ) + 1) * ((r : ℝ) + 2))) * ((r : ℝ) + 2) ^ 3 =
          3 * ((r : ℝ) + 2) ^ 2 / ((r : ℝ) + 1) := by
        field_simp
      rw [hnum, le_div_iff₀ hr1]
      nlinarith
    have htel :
        ∑ r ∈ Finset.range m, (1 / ((r : ℝ) + 1) - 1 / ((r : ℝ) + 2)) =
          1 - 1 / ((m : ℝ) + 1) := by
      induction m with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ, ih]
        push_cast
        ring
    have hsum_le :
        ∑ r ∈ Finset.range m, (2 * (((r + 1 : ℕ) : ℝ) + 1) + 1) / (((r + 1 : ℕ) : ℝ) + 1) ^ 3 ≤
          3 * ∑ r ∈ Finset.range m, (1 / ((r : ℝ) + 1) - 1 / ((r : ℝ) + 2)) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum (fun r _ => hterm r)
    have hpos : (0 : ℝ) ≤ 1 / ((m : ℝ) + 1) := by positivity
    linarith

/-- Summability of the defect telescoping series `∑ (2(r+1)+1)/(r+1)^3`. -/
theorem defect_series_summable :
    Summable (fun r : ℕ => (2 * ((r : ℝ) + 1) + 1) / ((r : ℝ) + 1) ^ 3) := by
  refine summable_of_sum_range_le (c := 6) (fun r => by positivity) defect_series_partial_sum_le

/-- Explicit upper bound `∑' r, (2(r+1)+1)/(r+1)^3 ≤ 6`. -/
theorem defect_series_tsum_le :
    (∑' r : ℕ, (2 * ((r : ℝ) + 1) + 1) / ((r : ℝ) + 1) ^ 3) ≤ 6 :=
  Real.tsum_le_of_sum_range_le (fun r => by positivity) defect_series_partial_sum_le

/-- Exact Section 4 relative-bound constant inequality:
`ε * B(M, h) * (2 + 6 * ∑' r, (2(r+1)+1)/(r+1)^3) ≤ ε * C(M, h)`. -/
theorem defect_relative_const_le {M ε h : ℝ} (hM : 0 ≤ M) (hε : 0 ≤ ε) (hh : 0 < h) :
    ε * flowConstB M h *
      (2 + 6 * ∑' r : ℕ, (2 * ((r : ℝ) + 1) + 1) / ((r : ℝ) + 1) ^ 3) ≤
    ε * flowConstC M h := by
  have hB : 0 ≤ flowConstB M h := le_of_lt (flowConstB_pos hM hh)
  have htsum : (∑' r : ℕ, (2 * ((r : ℝ) + 1) + 1) / ((r : ℝ) + 1) ^ 3) ≤ 6 := defect_series_tsum_le
  have hcoef : 2 + 6 * ∑' r : ℕ, (2 * ((r : ℝ) + 1) + 1) / ((r : ℝ) + 1) ^ 3 ≤ (10 : ℝ) ^ 7 := by
    linarith
  rw [flowConstC_eq_mul_flowConstB]
  calc
    ε * flowConstB M h * (2 + 6 * ∑' r : ℕ, (2 * ((r : ℝ) + 1) + 1) / ((r : ℝ) + 1) ^ 3)
        ≤ ε * flowConstB M h * (10 : ℝ) ^ 7 := by
          exact mul_le_mul_of_nonneg_left hcoef (mul_nonneg hε hB)
    _ = ε * ((10 : ℝ) ^ 7 * flowConstB M h) := by ring

/-- Mean-value integration step on `[0, s]`: if `φ` is continuous on `[0, s]`, `φ 0 ≥ g`,
and `φ' ≥ -L` on `(0, s)`, then `g - s * L ≤ φ s`. -/
theorem lower_bound_of_deriv_ge {φ : ℝ → ℝ} {s g L : ℝ} (hs : 0 ≤ s)
    (hcont : ContinuousOn φ (Set.Icc 0 s))
    (h0 : g ≤ φ 0)
    (hderiv : ∀ t ∈ Set.Ioo 0 s, ∃ dφ : ℝ, HasDerivAt φ dφ t ∧ -L ≤ dφ) :
    g - s * L ≤ φ s := by
  rcases eq_or_lt_of_le hs with rfl | hs_pos
  · linarith
  · have hmvt := exists_hasDerivAt_eq_slope φ (fun t => deriv φ t) hs_pos hcont (fun t ht => by
      rcases hderiv t ht with ⟨dφ, hdφ, _⟩
      rwa [hdφ.deriv])
    rcases hmvt with ⟨c, hc, hslope⟩
    rcases hderiv c hc with ⟨dφ, hdφ, hge⟩
    rw [hdφ.deriv, sub_zero] at hslope
    have hmul : dφ * s = φ s - φ 0 := by
      have := (eq_div_iff (ne_of_gt hs_pos)).mp hslope
      linarith
    nlinarith

/-- Internal helper interface capturing the finite-dimensional spectral-flow differential
bound on `P : ProductFrameRing` (proved unconditionally from first principles in
`Sec4_SpectralFlow.lean` via Weyl clock-and-shift twirling, Gronwall propagation,
`(sin u / u)^12` Fourier filtering, Dyson transport ODE, and Riesz projection constancy). -/
structure SpectralFlowODEHypothesis (P : ProductFrameRing) (h : ℝ) where
  he_cont : ContinuousOn P.gap (Set.Icc 0 1)
  h_init : P.g ≤ P.gap 0
  flow_deriv_bound :
    ∀ s ∈ Set.Icc (0 : ℝ) 1,
      (∀ t ∈ Set.Icc (0 : ℝ) s, h < P.gap t) →
      4000 * P.ε * flowConstB P.M h < 1 →
      ∃ φ : ℝ → ℝ,
        ContinuousOn φ (Set.Icc 0 s) ∧
        P.g ≤ φ 0 ∧
        (∀ t ∈ Set.Icc 0 s, φ t ≤ P.gap t) ∧
        ∀ t ∈ Set.Ioo 0 s,
          ∃ dφ : ℝ, HasDerivAt φ dφ t ∧
            -(P.g / P.k) *
              (P.ε * flowConstB P.M h *
                (2 + 6 * ∑' r : ℕ, (2 * ((r : ℝ) + 1) + 1) / ((r : ℝ) + 1) ^ 3)) ≤ dφ

/-- On any interval `[0, s] ⊆ [0, 1]` where `P.gap` stays strictly above `h`, the
spectral-flow differential bound integrates to `g (1 - s ε C / k) ≤ P.gap s`. -/
theorem gap_lower_on_stay_interval (P : ProductFrameRing)
    (h : ℝ) (hh : 0 < h)
    (ode : SpectralFlowODEHypothesis P h)
    (hsmall1 : P.ε * flowConstC P.M h < 1)
    (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (hstay : ∀ t ∈ Set.Icc (0 : ℝ) s, h < P.gap t) :
    P.g * (1 - s * P.ε * flowConstC P.M h / P.k) ≤ P.gap s := by
  have h4000 : 4000 * P.ε * flowConstB P.M h < 1 :=
    transport_prop_small P.hM P.hε hh hsmall1
  rcases ode.flow_deriv_bound s hs hstay h4000 with ⟨φ, hφ_cont, hφ0, hφ_le, hφ_deriv⟩
  have hgk_nonneg : 0 ≤ P.g / P.k := div_nonneg (le_of_lt P.hg) (le_of_lt P.hk)
  have hrate :
      (P.g / P.k) *
        (P.ε * flowConstB P.M h *
          (2 + 6 * ∑' r : ℕ, (2 * ((r : ℝ) + 1) + 1) / ((r : ℝ) + 1) ^ 3)) ≤
      (P.g / P.k) * (P.ε * flowConstC P.M h) :=
    mul_le_mul_of_nonneg_left (defect_relative_const_le P.hM P.hε hh) hgk_nonneg
  have hderiv' : ∀ t ∈ Set.Ioo 0 s,
      ∃ dφ : ℝ, HasDerivAt φ dφ t ∧ -((P.g / P.k) * (P.ε * flowConstC P.M h)) ≤ dφ := by
    intro t ht
    rcases hφ_deriv t ht with ⟨dφ, hdφ, hge⟩
    exact ⟨dφ, hdφ, by linarith⟩
  have hint := lower_bound_of_deriv_ge hs.1 hφ_cont hφ0 hderiv'
  have hφs : φ s ≤ P.gap s := hφ_le s ⟨hs.1, le_rfl⟩
  have heq : P.g - s * ((P.g / P.k) * (P.ε * flowConstC P.M h)) =
      P.g * (1 - s * P.ε * flowConstC P.M h / P.k) := by
    field_simp [ne_of_gt P.hk]
  linarith

/-- Integration & continuity-exit engine for **Theorem 4.1**:
combines the series bounds, MVT integration, and closed-set continuity exit argument on `[0, 1]`. -/
theorem thm_4_1_of_flow_ode (P : ProductFrameRing)
    (_hB : P.SatisfiesBounds) (h : ℝ) (hh : 0 < h) (hhg : h < P.g)
    (ode : SpectralFlowODEHypothesis P h)
    (hsmall : P.ε * flowConstC P.M h < min 1 (P.k * (1 - h / P.g))) :
    ∀ s ∈ Set.Icc (0 : ℝ) 1,
      h < P.g * (1 - s * P.ε * flowConstC P.M h / P.k) ∧
      P.g * (1 - s * P.ε * flowConstC P.M h / P.k) ≤ P.gap s ∧
      0 < P.gap s := by
  have hsmall1 : P.ε * flowConstC P.M h < 1 := lt_of_lt_of_le hsmall (min_le_left _ _)
  have hsmall2 : P.ε * flowConstC P.M h < P.k * (1 - h / P.g) :=
    lt_of_lt_of_le hsmall (min_le_right _ _)
  have hC_nonneg : 0 ≤ P.ε * flowConstC P.M h :=
    mul_nonneg P.hε (le_of_lt (flowConstC_pos P.hM hh))
  have hstrict_at_one : h < P.g * (1 - P.ε * flowConstC P.M h / P.k) := by
    have hdiv : P.ε * flowConstC P.M h / P.k < 1 - h / P.g :=
      (div_lt_iff₀ P.hk).mpr (by linarith)
    have h1 : h / P.g < 1 - P.ε * flowConstC P.M h / P.k := by linarith
    have h2 : P.g * (h / P.g) < P.g * (1 - P.ε * flowConstC P.M h / P.k) :=
      mul_lt_mul_of_pos_left h1 P.hg
    rwa [mul_div_cancel₀ _ (ne_of_gt P.hg)] at h2
  -- First show `h < P.gap t` for all `t ∈ [0, 1]` by the continuity first-exit argument.
  have hall_gt : ∀ t ∈ Set.Icc (0 : ℝ) 1, h < P.gap t := by
    by_contra hnot
    push Not at hnot
    let S : Set ℝ := Set.Icc (0 : ℝ) 1 ∩ P.gap ⁻¹' Set.Iic h
    have hS_ne : S.Nonempty := by
      rcases hnot with ⟨t, ht, hle⟩
      exact ⟨t, ht, hle⟩
    have hS_bdd : BddBelow S := ⟨0, fun x hx => hx.1.1⟩
    have hS_closed : IsClosed S :=
      ode.he_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
    let sStar : ℝ := sInf S
    have hsStar_mem : sStar ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
    have hsStar_Icc : sStar ∈ Set.Icc (0 : ℝ) 1 := hsStar_mem.1
    have hsStar_le : P.gap sStar ≤ h := hsStar_mem.2
    have hsStar_pos : 0 < sStar := by
      rcases lt_or_eq_of_le hsStar_Icc.1 with hlt | heq
      · exact hlt
      · exfalso
        have h0le : P.gap 0 ≤ h := heq ▸ hsStar_le
        linarith [ode.h_init]
    -- Approach `sStar` from the left via `seq n = sStar * (1 - 1 / (n + 2))`.
    let seq : ℕ → ℝ := fun n => sStar * (1 - 1 / ((n : ℝ) + 2))
    have hseq_lt : ∀ n : ℕ, seq n < sStar := by
      intro n
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
      dsimp [seq]
      nlinarith
    have hseq_nonneg : ∀ n : ℕ, 0 ≤ seq n := by
      intro n
      have hle1 : (1 / ((n : ℝ) + 2)) ≤ 1 := by
        rw [div_le_one (by positivity)]
        linarith
      dsimp [seq]
      exact mul_nonneg (le_of_lt hsStar_pos) (by linarith)
    have hseq_Icc : ∀ n : ℕ, seq n ∈ Set.Icc (0 : ℝ) 1 := fun n =>
      ⟨hseq_nonneg n, le_trans (le_of_lt (hseq_lt n)) hsStar_Icc.2⟩
    have hseq_stay : ∀ n : ℕ, ∀ t ∈ Set.Icc (0 : ℝ) (seq n), h < P.gap t := by
      intro n t ht
      by_contra htle
      push Not at htle
      have htS : t ∈ S :=
        ⟨⟨ht.1, le_trans ht.2 (hseq_Icc n).2⟩, htle⟩
      have hle_star : sStar ≤ t := csInf_le hS_bdd htS
      linarith [ht.2, hseq_lt n]
    have hseq_bound : ∀ n : ℕ, P.g * (1 - P.ε * flowConstC P.M h / P.k) ≤ P.gap (seq n) := by
      intro n
      have hstep := gap_lower_on_stay_interval P h hh ode hsmall1 (seq n) (hseq_Icc n) (hseq_stay n)
      have hdiv_nonneg : 0 ≤ P.ε * flowConstC P.M h / P.k :=
        div_nonneg hC_nonneg (le_of_lt P.hk)
      have hle1 : seq n * (P.ε * flowConstC P.M h / P.k) ≤ 1 * (P.ε * flowConstC P.M h / P.k) :=
        mul_le_mul_of_nonneg_right (hseq_Icc n).2 hdiv_nonneg
      have hmono : P.g * (1 - P.ε * flowConstC P.M h / P.k) ≤
          P.g * (1 - seq n * P.ε * flowConstC P.M h / P.k) := by
        have hsub : 1 - P.ε * flowConstC P.M h / P.k ≤
            1 - seq n * P.ε * flowConstC P.M h / P.k := by
          have : seq n * P.ε * flowConstC P.M h / P.k =
              seq n * (P.ε * flowConstC P.M h / P.k) := by ring
          linarith
        exact mul_le_mul_of_nonneg_left hsub (le_of_lt P.hg)
      exact le_trans hmono hstep
    have hseq_tendsto : Tendsto seq atTop (nhds sStar) := by
      have hinv : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) atTop (nhds 0) := by
        have hadd : Tendsto (fun n : ℕ => (n : ℝ) + 2) atTop atTop :=
          tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
        simpa [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp hadd
      have hsub : Tendsto (fun n : ℕ => 1 - (1 : ℝ) / ((n : ℝ) + 2)) atTop (nhds (1 - 0)) :=
        tendsto_const_nhds.sub hinv
      simpa [seq, sub_zero, mul_one] using hsub.const_mul sStar
    have hgap_tendsto : Tendsto (fun n => P.gap (seq n)) atTop (nhds (P.gap sStar)) := by
      have hwithin : Tendsto seq atTop (nhdsWithin sStar (Set.Icc (0 : ℝ) 1)) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hseq_tendsto
          (Eventually.of_forall hseq_Icc)
      exact (ode.he_cont sStar hsStar_Icc).tendsto.comp hwithin
    have hlim_ge : P.g * (1 - P.ε * flowConstC P.M h / P.k) ≤ P.gap sStar :=
      ge_of_tendsto hgap_tendsto (Eventually.of_forall hseq_bound)
    linarith
  -- Now apply MVT integration on `[0, s]` for every `s ∈ [0, 1]`.
  intro s hs
  have hstay_s : ∀ t ∈ Set.Icc (0 : ℝ) s, h < P.gap t := fun t ht =>
    hall_gt t ⟨ht.1, le_trans ht.2 hs.2⟩
  have hgap_ge := gap_lower_on_stay_interval P h hh ode hsmall1 s hs hstay_s
  have hdiv_nonneg : 0 ≤ P.ε * flowConstC P.M h / P.k :=
    div_nonneg hC_nonneg (le_of_lt P.hk)
  have hstrict_s : h < P.g * (1 - s * P.ε * flowConstC P.M h / P.k) := by
    have hle1 : s * (P.ε * flowConstC P.M h / P.k) ≤ P.ε * flowConstC P.M h / P.k := by
      simpa using mul_le_mul_of_nonneg_right hs.2 hdiv_nonneg
    have hsub : 1 - P.ε * flowConstC P.M h / P.k ≤ 1 - s * P.ε * flowConstC P.M h / P.k := by
      have : s * P.ε * flowConstC P.M h / P.k = s * (P.ε * flowConstC P.M h / P.k) := by ring
      linarith
    exact lt_of_lt_of_le hstrict_at_one (mul_le_mul_of_nonneg_left hsub (le_of_lt P.hg))
  exact ⟨hstrict_s, hgap_ge, lt_trans hh (lt_of_lt_of_le hstrict_s hgap_ge)⟩

end UniqueGroundState1DSpectralGap
