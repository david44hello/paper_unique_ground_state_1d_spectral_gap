-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

namespace UniqueGroundState1DSpectralGap

open scoped BigOperators Topology
open MeasureTheory Filter

/-! ## Section 4 (Filtering): `(sin u / u)^12` kernel, moment bound, compact Fourier support & IBP

Standalone pure-Mathlib formalization of the Section 4 filtering step:
- `filterF u = (sin u / u)^12` (`filterF 0 = 1`), `filterNorm = ∫ u, filterF u > 1 / 5`.
- `filterW h t = a * filterF (a * t) / filterNorm` (`a = h / 24`) and its odd primitive
  `filterPrimW h t = ∫_{-∞}^t filterW h u du - 1_{[0, ∞)}(t)`.
- `filter_moment_bound`:
  `∫ (1 + 48 J |t|)^8 (w(t) + |W(t)|) dt ≤ 10^4 (1 + 24/h) (1 + 1152 J / h)^8`.
- `filterW_fourier_zero_of_abs_ge`:
  `∫ exp(i ω t) w(t) dt = 0` for all `|ω| ≥ h / 2` (proved cleanly via 12D cube representation,
  Gaussian damping, Fubini, and `fourierIntegral_gaussian`).
- `filter_ibp_exp`:
  `∫ exp(i ω t) w(t) dt = 1 - i ω ∫ exp(i ω t) W(t) dt` for all `ω ∈ ℝ` (yielding Eq. (8)
  `F_s(A) = A + i [D_s(A), H_s]` directly in any Hermitian eigenbasis). -/

/-- The unnormalized sinc function `sin u / u` extended continuously by `1` at `0`. -/
noncomputable def filterSinc (u : ℝ) : ℝ :=
  if u = 0 then 1 else Real.sin u / u

/-- The 12th power `f(u) = (sin u / u)^12` with `f(0) = 1`. -/
noncomputable def filterF (u : ℝ) : ℝ :=
  (filterSinc u) ^ 12

/-- Normalization constant `∫_{ℝ} f(u) du`. -/
noncomputable def filterNorm : ℝ :=
  ∫ u : ℝ, filterF u

/-- The normalized filter kernel `w(t) = a f(a t) / ∫ f` with `a = h / 24`. -/
noncomputable def filterW (h t : ℝ) : ℝ :=
  (h / 24) * filterF ((h / 24) * t) / filterNorm

/-- The odd antiderivative `W(t) = ∫_{-∞}^t w(u) du - 1_{[0, ∞)}(t)`, written directly via tails. -/
noncomputable def filterPrimW (h t : ℝ) : ℝ :=
  if t < 0 then ∫ u in Set.Iic t, filterW h u
  else -(∫ u in Set.Ioi t, filterW h u)

/-! ### Part 1: Continuity, bounds, integrability, and `filterNorm > 1 / 5` -/

theorem filterSinc_continuous : Continuous filterSinc := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x = 0
  · subst hx
    rw [ContinuousAt, filterSinc, if_pos rfl]
    have hd : HasDerivAt Real.sin 1 0 := by simpa using Real.hasDerivAt_sin 0
    have hlim : Tendsto (fun u : ℝ => Real.sin u / u) (𝓝[≠] 0) (𝓝 1) := by
      have h0 := hd.tendsto_slope_zero
      simpa [slope_def_field, Real.sin_zero, sub_zero, div_eq_inv_mul] using h0
    rw [Metric.tendsto_nhdsWithin_nhds] at hlim
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨δ, hδ, hball⟩ := hlim ε hε
    refine Metric.eventually_nhds_iff.mpr ⟨δ, hδ, fun y hy => ?_⟩
    by_cases hy0 : y = 0
    · subst hy0; simp [filterSinc, hε]
    · simp only [filterSinc, hy0, ↓reduceIte]
      exact hball hy0 hy
  · have hcont : ContinuousAt (fun u : ℝ => Real.sin u / u) x :=
      Real.continuous_sin.continuousAt.div continuousAt_id hx
    refine hcont.congr ?_
    filter_upwards [eventually_ne_nhds hx] with y hy
    simp [filterSinc, hy]

theorem filterF_continuous : Continuous filterF :=
  filterSinc_continuous.pow 12

theorem filterF_nonneg (u : ℝ) : 0 ≤ filterF u := by
  unfold filterF
  have h : (filterSinc u) ^ 12 = ((filterSinc u) ^ 6) ^ 2 := by ring
  rw [h]; exact sq_nonneg _

theorem filterSinc_even (u : ℝ) : filterSinc (-u) = filterSinc u := by
  unfold filterSinc
  by_cases hu : u = 0
  · subst hu; simp
  · have hnu : -u ≠ 0 := neg_ne_zero.mpr hu
    simp [hu, hnu, Real.sin_neg, neg_div_neg_eq]

theorem filterF_even (u : ℝ) : filterF (-u) = filterF u := by
  simp [filterF, filterSinc_even]

theorem filterSinc_abs_le_one (u : ℝ) : |filterSinc u| ≤ 1 := by
  unfold filterSinc
  by_cases hu : u = 0
  · simp [hu]
  · simp only [hu, ↓reduceIte, abs_div]
    rw [div_le_one (abs_pos.mpr hu)]
    exact Real.abs_sin_le_abs

theorem filterF_le_one (u : ℝ) : filterF u ≤ 1 := by
  unfold filterF
  have h : (filterSinc u) ^ 12 = |filterSinc u| ^ 12 := by
    have : (filterSinc u) ^ 12 = ((filterSinc u) ^ 2) ^ 6 := by ring
    have h2 : |filterSinc u| ^ 12 = (|filterSinc u| ^ 2) ^ 6 := by ring
    rw [this, h2, sq_abs]
  rw [h]
  exact pow_le_one₀ (abs_nonneg _) (filterSinc_abs_le_one u)

theorem filterF_le_inv_pow {u : ℝ} (hu : u ≠ 0) : filterF u ≤ (|u| ^ 12)⁻¹ := by
  unfold filterF filterSinc
  simp only [hu, ↓reduceIte]
  have h : (Real.sin u / u) ^ 12 = (|Real.sin u| / |u|) ^ 12 := by
    have h1 : (Real.sin u / u) ^ 12 = ((Real.sin u) ^ 2 / u ^ 2) ^ 6 := by ring
    have h2 : (|Real.sin u| / |u|) ^ 12 = ((|Real.sin u|) ^ 2 / (|u|) ^ 2) ^ 6 := by ring
    rw [h1, h2, sq_abs, sq_abs]
  rw [h, div_pow]
  have h1 : |Real.sin u| ^ 12 ≤ 1 := pow_le_one₀ (abs_nonneg _) (Real.abs_sin_le_one u)
  rw [div_eq_mul_inv]
  calc |Real.sin u| ^ 12 * (|u| ^ 12)⁻¹ ≤ 1 * (|u| ^ 12)⁻¹ :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = (|u| ^ 12)⁻¹ := one_mul _

/-- Elementary lower bound `sin u ≥ u - u^3 / 6` for `u ≥ 0`. -/
private theorem sub_cube_div_six_le_sin {u : ℝ} (hu : 0 ≤ u) :
    u - u ^ 3 / 6 ≤ Real.sin u := by
  have hcos : ∀ x : ℝ, 0 ≤ x → 1 - x ^ 2 / 2 ≤ Real.cos x := by
    intro x hx
    let g : ℝ → ℝ := fun t => Real.cos t - (1 - t ^ 2 / 2)
    have hg0 : g 0 = 0 := by simp [g]
    have hderiv : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivAt g (t - Real.sin t) t := by
      intro t _
      have h1 := Real.hasDerivAt_cos t
      have h2 : HasDerivAt (fun s : ℝ => 1 - s ^ 2 / 2) (-t) t := by
        have hp : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by
          simpa using hasDerivAt_pow 2 t
        have := (hasDerivAt_const t (1 : ℝ)).sub (hp.div_const 2)
        convert this using 1; ring
      convert h1.sub h2 using 1; ring
    have hmono : MonotoneOn g (Set.Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun t ht => (hderiv t ht).continuousAt.continuousWithinAt)
        (fun t ht => by
          rw [interior_Ici] at ht
          exact (hderiv t (le_of_lt ht)).differentiableAt.differentiableWithinAt)
        (fun t ht => by
          rw [interior_Ici] at ht
          rw [(hderiv t (le_of_lt ht)).deriv]
          linarith [Real.sin_le (le_of_lt ht)])
    have hle : g 0 ≤ g x := hmono (le_refl 0) hx hx
    rw [hg0] at hle
    dsimp only [g] at hle; linarith
  let f : ℝ → ℝ := fun t => Real.sin t - (t - t ^ 3 / 6)
  have hf0 : f 0 = 0 := by simp [f]
  have hderiv : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivAt f (Real.cos t - (1 - t ^ 2 / 2)) t := by
    intro t _
    have h1 := Real.hasDerivAt_sin t
    have h2 : HasDerivAt (fun s : ℝ => s - s ^ 3 / 6) (1 - t ^ 2 / 2) t := by
      have hp : HasDerivAt (fun s : ℝ => s ^ 3) (3 * t ^ 2) t := by
        simpa using hasDerivAt_pow 3 t
      have hsub : HasDerivAt (fun s : ℝ => s - s ^ 3 / 6) (1 - 3 * t ^ 2 / 6) t :=
        (hasDerivAt_id' t).sub (hp.div_const 6)
      convert hsub using 1; ring
    exact h1.sub h2
  have hmono : MonotoneOn f (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun t ht => (hderiv t ht).continuousAt.continuousWithinAt)
      (fun t ht => by
        rw [interior_Ici] at ht
        exact (hderiv t (le_of_lt ht)).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        rw [interior_Ici] at ht
        rw [(hderiv t (le_of_lt ht)).deriv]
        linarith [hcos t (le_of_lt ht)])
  have hle : f 0 ≤ f u := hmono (le_refl 0) hu hu
  rw [hf0] at hle
  dsimp only [f] at hle; linarith

theorem filterF_ge_on_Icc {u : ℝ} (hu : u ∈ Set.Icc (-1 : ℝ) 1) :
    (5 / 6 : ℝ) ^ 12 ≤ filterF u := by
  have hsinc : (5 / 6 : ℝ) ≤ filterSinc u := by
    have hpos_case : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → (5 / 6 : ℝ) ≤ filterSinc x := by
      intro x hx0 hx1
      by_cases h0 : x = 0
      · subst h0; simp [filterSinc]; norm_num
      · have hxp : 0 < x := lt_of_le_of_ne hx0 (Ne.symm h0)
        unfold filterSinc; simp only [h0, ↓reduceIte]
        rw [le_div_iff₀ hxp]
        have hsin := sub_cube_div_six_le_sin hx0
        have hsq : x ^ 2 ≤ 1 := by nlinarith
        have hcube : x ^ 3 ≤ x := by nlinarith
        linarith
    rcases le_total 0 u with h | h
    · exact hpos_case u h hu.2
    · rw [← filterSinc_even]; exact hpos_case (-u) (by linarith) (by linarith [hu.1])
  exact pow_le_pow_left₀ (by norm_num) hsinc 12

/-- Integrability of `(1 + |u|)^k * filterF u` for all `k ≤ 10`. -/
theorem filterF_mul_pow_integrable (k : ℕ) (hk : k ≤ 10) :
    Integrable (fun u : ℝ => (1 + |u|) ^ k * filterF u) := by
  have hcont : Continuous (fun u : ℝ => (1 + |u|) ^ k * filterF u) :=
    ((continuous_const.add continuous_abs).pow k).mul filterF_continuous
  -- Dominated by `2^k` on `[-1, 1]` and by `2^k * |u|^{-2}` on `|u| > 1`.
  have hdom : Integrable (fun u : ℝ => if |u| ≤ 1 then (2 : ℝ) ^ k else (2 : ℝ) ^ k * |u| ^ (-2 : ℝ)) := by
    have h1 : IntegrableOn (fun _ : ℝ => (2 : ℝ) ^ k) (Set.Icc (-1 : ℝ) 1) volume :=
      integrableOn_const (by simp)
    have hIoi : IntegrableOn (fun u : ℝ => (2 : ℝ) ^ k * u ^ (-2 : ℝ)) (Set.Ioi (1 : ℝ)) volume :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) zero_lt_one).const_mul _
    have hIio : IntegrableOn (fun u : ℝ => (2 : ℝ) ^ k * (-u) ^ (-2 : ℝ)) (Set.Iio (-1 : ℝ)) volume := by
      have hpre : -(Set.Ioi (1 : ℝ)) = Set.Iio (-1 : ℝ) := by
        ext x; simp only [Set.mem_neg, Set.mem_Ioi, Set.mem_Iio]; constructor <;> intro h <;> linarith
      have hcomp := hIoi.comp_neg
      rwa [hpre] at hcomp
    have hIio' : IntegrableOn (fun u : ℝ => (2 : ℝ) ^ k * |u| ^ (-2 : ℝ)) (Set.Iio (-1 : ℝ)) volume :=
      hIio.congr_fun (fun u hu => by
        have hneg : u < 0 := lt_trans hu (by norm_num)
        rw [abs_of_neg hneg]) measurableSet_Iio
    have hIoi' : IntegrableOn (fun u : ℝ => (2 : ℝ) ^ k * |u| ^ (-2 : ℝ)) (Set.Ioi (1 : ℝ)) volume :=
      hIoi.congr_fun (fun u hu => by rw [abs_of_pos (lt_trans zero_lt_one hu)]) measurableSet_Ioi
    have hcompl : (Set.Icc (-1 : ℝ) 1)ᶜ = Set.Iio (-1 : ℝ) ∪ Set.Ioi (1 : ℝ) := by
      ext x
      simp only [Set.mem_compl_iff, Set.mem_Icc, Set.mem_union, Set.mem_Iio, Set.mem_Ioi]
      constructor
      · intro h
        by_cases h1 : x < -1
        · exact Or.inl h1
        · exact Or.inr (by by_contra h2; exact h ⟨by linarith, by linarith⟩)
      · rintro (h | h) ⟨h1, h2⟩ <;> linarith
    have hout : IntegrableOn (fun u : ℝ => (2 : ℝ) ^ k * |u| ^ (-2 : ℝ)) (Set.Icc (-1 : ℝ) 1)ᶜ volume := by
      rw [hcompl]; exact hIio'.union hIoi'
    have hpiece : Integrable (Set.indicator (Set.Icc (-1 : ℝ) 1) (fun _ : ℝ => (2 : ℝ) ^ k) +
        Set.indicator (Set.Icc (-1 : ℝ) 1)ᶜ (fun u : ℝ => (2 : ℝ) ^ k * |u| ^ (-2 : ℝ))) :=
      (h1.integrable_indicator measurableSet_Icc).add (hout.integrable_indicator measurableSet_Icc.compl)
    refine hpiece.congr (Filter.Eventually.of_forall (fun u => ?_))
    by_cases hu : |u| ≤ 1
    · have hmem : u ∈ Set.Icc (-1 : ℝ) 1 := abs_le.mp hu
      simp [hu, hmem]
    · have hnmem : u ∉ Set.Icc (-1 : ℝ) 1 := fun h => hu (abs_le.mpr h)
      simp [hu, hnmem]
  refine hdom.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall (fun u => ?_))
  rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (filterF_nonneg u))]
  split_ifs with hu
  · calc (1 + |u|) ^ k * filterF u
        ≤ (1 + 1) ^ k * 1 := mul_le_mul (pow_le_pow_left₀ (by positivity) (by linarith) k)
            (filterF_le_one u) (filterF_nonneg u) (by positivity)
      _ = (2 : ℝ) ^ k := by norm_num
  · push Not at hu
    have hu_ne : u ≠ 0 := fun h => by subst h; simp at hu; linarith
    have habs_pos : 0 < |u| := abs_pos.mpr hu_ne
    have h1 : (1 + |u|) ^ k ≤ (2 * |u|) ^ k :=
      pow_le_pow_left₀ (by positivity) (by linarith) k
    have h2 : filterF u ≤ (|u| ^ 12)⁻¹ := filterF_le_inv_pow hu_ne
    have h3 : |u| ^ k * (|u| ^ 12)⁻¹ ≤ |u| ^ (-2 : ℝ) := by
      have hk_le : |u| ^ k ≤ |u| ^ 10 := pow_le_pow_right₀ (le_of_lt hu) hk
      have hr : |u| ^ (-2 : ℝ) = (|u| ^ 2)⁻¹ := by
        rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (le_of_lt habs_pos),
          Real.rpow_natCast]
      rw [hr]
      have h12 : |u| ^ 12 = |u| ^ 10 * |u| ^ 2 := by ring
      rw [h12, mul_inv, ← mul_assoc]
      calc |u| ^ k * (|u| ^ 10)⁻¹ * (|u| ^ 2)⁻¹
          ≤ |u| ^ 10 * (|u| ^ 10)⁻¹ * (|u| ^ 2)⁻¹ := by
            gcongr
        _ = (|u| ^ 2)⁻¹ := by rw [mul_inv_cancel₀ (by positivity), one_mul]
    calc (1 + |u|) ^ k * filterF u
        ≤ (2 * |u|) ^ k * (|u| ^ 12)⁻¹ := mul_le_mul h1 h2 (filterF_nonneg u) (by positivity)
      _ = (2 : ℝ) ^ k * (|u| ^ k * (|u| ^ 12)⁻¹) := by rw [mul_pow]; ring
      _ ≤ (2 : ℝ) ^ k * |u| ^ (-2 : ℝ) := mul_le_mul_of_nonneg_left h3 (by positivity)

theorem filterF_integrable : Integrable filterF := by
  simpa using filterF_mul_pow_integrable 0 (by omega)

theorem filterNorm_gt_one_fifth : (1 / 5 : ℝ) < filterNorm := by
  have h1 : (1 / 5 : ℝ) < 2 * (5 / 6 : ℝ) ^ 12 := by norm_num
  have h2 : 2 * (5 / 6 : ℝ) ^ 12 = ∫ _ in Set.Icc (-1 : ℝ) 1, (5 / 6 : ℝ) ^ 12 := by
    rw [setIntegral_const]
    simp [Measure.real, Real.volume_Icc]
    norm_num
  have h3 : (∫ _ in Set.Icc (-1 : ℝ) 1, (5 / 6 : ℝ) ^ 12) ≤ ∫ u in Set.Icc (-1 : ℝ) 1, filterF u :=
    setIntegral_mono_on (integrableOn_const (by simp)) filterF_integrable.integrableOn
      measurableSet_Icc (fun u hu => filterF_ge_on_Icc hu)
  have h4 : (∫ u in Set.Icc (-1 : ℝ) 1, filterF u) ≤ filterNorm :=
    setIntegral_le_integral filterF_integrable (Filter.Eventually.of_forall filterF_nonneg)
  linarith

theorem filterNorm_pos : 0 < filterNorm :=
  lt_trans (by norm_num) filterNorm_gt_one_fifth

/-- Exact moment bound on `filterF`: `∫ (1 + |u|)^9 * filterF u ≤ 1536`. -/
theorem filterF_ninth_moment_le :
    ∫ u : ℝ, (1 + |u|) ^ 9 * filterF u ≤ 1536 := by
  have hint := filterF_mul_pow_integrable 9 (by omega)
  rw [← integral_add_compl measurableSet_Icc hint]
  have hIn : ∫ u in Set.Icc (-1 : ℝ) 1, (1 + |u|) ^ 9 * filterF u ≤ 1024 := by
    have hle : ∫ u in Set.Icc (-1 : ℝ) 1, (1 + |u|) ^ 9 * filterF u ≤
        ∫ _ in Set.Icc (-1 : ℝ) 1, (512 : ℝ) := by
      refine setIntegral_mono_on hint.integrableOn (integrableOn_const (by simp))
        measurableSet_Icc (fun u hu => ?_)
      have habs : |u| ≤ 1 := abs_le.mpr hu
      calc (1 + |u|) ^ 9 * filterF u
          ≤ (1 + 1) ^ 9 * 1 := mul_le_mul (pow_le_pow_left₀ (by positivity) (by linarith) 9)
              (filterF_le_one u) (filterF_nonneg u) (by positivity)
        _ = 512 := by norm_num
    have hc : ∫ _ in Set.Icc (-1 : ℝ) 1, (512 : ℝ) = 1024 := by
      rw [setIntegral_const]; simp [Measure.real, Real.volume_Icc]; norm_num
    linarith
  have hOut : ∫ u in (Set.Icc (-1 : ℝ) 1)ᶜ, (1 + |u|) ^ 9 * filterF u ≤ 512 := by
    have hcompl : (Set.Icc (-1 : ℝ) 1)ᶜ = Set.Iio (-1 : ℝ) ∪ Set.Ioi (1 : ℝ) := by
      ext x
      simp only [Set.mem_compl_iff, Set.mem_Icc, Set.mem_union, Set.mem_Iio, Set.mem_Ioi]
      constructor
      · intro h
        by_cases h1 : x < -1
        · exact Or.inl h1
        · exact Or.inr (by by_contra h2; exact h ⟨by linarith, by linarith⟩)
      · rintro (h | h) ⟨h1, h2⟩ <;> linarith
    rw [hcompl, setIntegral_union (Set.disjoint_left.mpr (fun x h1 h2 => by linarith [Set.mem_Iio.mp h1, Set.mem_Ioi.mp h2]))
      measurableSet_Ioi hint.integrableOn hint.integrableOn]
    have hIoi_int : IntegrableOn (fun u : ℝ => (512 : ℝ) * u ^ (-3 : ℝ)) (Set.Ioi (1 : ℝ)) volume :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num : (-3 : ℝ) < -1) zero_lt_one).const_mul 512
    have hIoi_val : ∫ u in Set.Ioi (1 : ℝ), (512 : ℝ) * u ^ (-3 : ℝ) = 256 := by
      rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num : (-3 : ℝ) < -1) zero_lt_one]
      norm_num
    have hIoi_le : ∫ u in Set.Ioi (1 : ℝ), (1 + |u|) ^ 9 * filterF u ≤ 256 := by
      rw [← hIoi_val]
      refine setIntegral_mono_on hint.integrableOn hIoi_int measurableSet_Ioi (fun u hu => ?_)
      have hu1 : 1 < u := hu
      have hup : 0 < u := lt_trans zero_lt_one hu1
      rw [abs_of_pos hup]
      have h1 : (1 + u) ^ 9 ≤ (2 * u) ^ 9 := pow_le_pow_left₀ (by positivity) (by linarith) 9
      have h2 : filterF u ≤ (u ^ 12)⁻¹ := by simpa [abs_of_pos hup] using filterF_le_inv_pow (ne_of_gt hup)
      have h3 : u ^ 9 * (u ^ 12)⁻¹ = u ^ (-3 : ℝ) := by
        rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg (le_of_lt hup), Real.rpow_natCast]
        have h12 : u ^ 12 = u ^ 9 * u ^ 3 := by ring
        rw [h12, mul_inv, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
      calc (1 + u) ^ 9 * filterF u
          ≤ (2 * u) ^ 9 * (u ^ 12)⁻¹ := mul_le_mul h1 h2 (filterF_nonneg u) (by positivity)
        _ = 512 * (u ^ 9 * (u ^ 12)⁻¹) := by rw [mul_pow]; ring
        _ = 512 * u ^ (-3 : ℝ) := by rw [h3]
    have hIio_eq : ∫ u in Set.Iio (-1 : ℝ), (1 + |u|) ^ 9 * filterF u =
        ∫ u in Set.Ioi (1 : ℝ), (1 + |u|) ^ 9 * filterF u := by
      rw [← integral_Iic_eq_integral_Iio]
      have := integral_comp_neg_Ioi (f := fun u : ℝ => (1 + |u|) ^ 9 * filterF u) (1 : ℝ)
      simpa [abs_neg, filterF_even] using this.symm
    linarith
  linarith

/-! ### Part 2: Properties of `filterW` and `filterPrimW` -/

theorem filterW_continuous (h : ℝ) : Continuous (filterW h) :=
  ((continuous_const.mul (filterF_continuous.comp (continuous_const.mul continuous_id))).div_const _)

theorem filterW_nonneg {h : ℝ} (hh : 0 < h) (t : ℝ) : 0 ≤ filterW h t := by
  unfold filterW
  exact div_nonneg (mul_nonneg (by positivity) (filterF_nonneg _)) (le_of_lt filterNorm_pos)

theorem filterW_even (h t : ℝ) : filterW h (-t) = filterW h t := by
  unfold filterW
  rw [mul_neg, filterF_even]

theorem filterW_integrable {h : ℝ} (hh : 0 < h) : Integrable (filterW h) := by
  unfold filterW
  have ha : h / 24 ≠ 0 := by positivity
  exact ((filterF_integrable.comp_mul_left' ha).const_mul (h / 24)).div_const filterNorm

theorem filterW_integral_eq_one {h : ℝ} (hh : 0 < h) : ∫ t : ℝ, filterW h t = 1 := by
  unfold filterW
  have ha_pos : 0 < h / 24 := by positivity
  rw [integral_div, integral_const_mul,
    Measure.integral_comp_mul_left filterF (h / 24), abs_inv, abs_of_pos ha_pos, smul_eq_mul]
  change (h / 24) * ((h / 24)⁻¹ * filterNorm) / filterNorm = 1
  field_simp [ne_of_gt ha_pos, ne_of_gt filterNorm_pos]

theorem filterW_integral_Ioi_zero {h : ℝ} (hh : 0 < h) :
    ∫ t in Set.Ioi (0 : ℝ), filterW h t = 1 / 2 := by
  have hint := filterW_integrable hh
  have hsplit : (∫ t in Set.Iic (0 : ℝ), filterW h t) + (∫ t in Set.Ioi (0 : ℝ), filterW h t) = 1 := by
    rw [← setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
      hint.integrableOn hint.integrableOn, Set.Iic_union_Ioi, setIntegral_univ,
      filterW_integral_eq_one hh]
  have heq : ∫ t in Set.Iic (0 : ℝ), filterW h t = ∫ t in Set.Ioi (0 : ℝ), filterW h t := by
    have h0 := integral_comp_neg_Ioi (f := filterW h) (0 : ℝ)
    simpa [filterW_even] using h0.symm
  linarith

theorem filterPrimW_eq_sub_indicator {h : ℝ} (hh : 0 < h) (t : ℝ) :
    filterPrimW h t = (∫ u in Set.Iic t, filterW h u) - (if 0 ≤ t then 1 else 0) := by
  unfold filterPrimW
  by_cases ht : t < 0
  · have hnot : ¬ (0 ≤ t) := not_le.mpr ht
    simp [ht, hnot]
  · have hge : 0 ≤ t := not_lt.mp ht
    simp only [ht, ↓reduceIte, hge]
    have hint := filterW_integrable hh
    have hsplit : (∫ u in Set.Iic t, filterW h u) + (∫ u in Set.Ioi t, filterW h u) = 1 := by
      rw [← setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
        hint.integrableOn hint.integrableOn, Set.Iic_union_Ioi, setIntegral_univ,
        filterW_integral_eq_one hh]
    linarith

theorem filterPrimW_odd_ne_zero {h t : ℝ} (hh : 0 < h) (ht0 : t ≠ 0) :
    filterPrimW h (-t) = -filterPrimW h t := by
  unfold filterPrimW
  rcases lt_or_gt_of_ne ht0 with ht | ht
  · have hnt : ¬ (-t < 0) := by linarith
    simp only [ht, hnt, ↓reduceIte, neg_neg]
    have h0 := integral_comp_neg_Ioi (f := filterW h) (-t)
    simpa [filterW_even] using h0
  · have hnt : -t < 0 := by linarith
    have hnot : ¬ (t < 0) := not_lt.mpr (le_of_lt ht)
    simp only [hnot, hnt, ↓reduceIte, neg_neg]
    have h0 := integral_comp_neg_Ioi (f := filterW h) t
    simpa [filterW_even] using h0.symm

theorem filterPrimW_abs_even {h : ℝ} (hh : 0 < h) (t : ℝ) :
    |filterPrimW h (-t)| = |filterPrimW h t| := by
  by_cases ht : t = 0
  · subst ht; simp
  · rw [filterPrimW_odd_ne_zero hh ht, abs_neg]

theorem filterPrimW_abs_eq_tail_of_nonneg {h t : ℝ} (hh : 0 < h) (ht : 0 ≤ t) :
    |filterPrimW h t| = ∫ u in Set.Ioi t, filterW h u := by
  unfold filterPrimW
  have hnot : ¬ (t < 0) := not_lt.mpr ht
  simp only [hnot, ↓reduceIte, abs_neg]
  exact abs_of_nonneg (setIntegral_nonneg measurableSet_Ioi (fun u _ => filterW_nonneg hh u))

theorem filterPrimW_abs_le_one {h : ℝ} (hh : 0 < h) (t : ℝ) :
    |filterPrimW h t| ≤ 1 := by
  have hint := filterW_integrable hh
  unfold filterPrimW
  split_ifs with ht
  · rw [abs_of_nonneg (setIntegral_nonneg measurableSet_Iic (fun u _ => filterW_nonneg hh u))]
    rw [← filterW_integral_eq_one hh]
    exact setIntegral_le_integral hint (Filter.Eventually.of_forall (filterW_nonneg hh))
  · rw [abs_neg, abs_of_nonneg (setIntegral_nonneg measurableSet_Ioi (fun u _ => filterW_nonneg hh u))]
    rw [← filterW_integral_eq_one hh]
    exact setIntegral_le_integral hint (Filter.Eventually.of_forall (filterW_nonneg hh))

theorem filterPrimW_aestronglyMeasurable {h : ℝ} (hh : 0 < h) :
    AEStronglyMeasurable (filterPrimW h) volume := by
  have hint := filterW_integrable hh
  have hcont_left : Continuous (fun t : ℝ => ∫ u in Set.Iic t, filterW h u) := by
    rw [continuous_iff_continuousAt]
    intro x
    have hsub : ∀ t : ℝ, (∫ u in Set.Iic t, filterW h u) =
        (∫ u in Set.Iic x, filterW h u) + ∫ u in x..t, filterW h u := by
      intro t
      have h1 := intervalIntegral.integral_Iic_sub_Iic (f := filterW h)
        (a := x) (b := t) hint.integrableOn hint.integrableOn
      linarith
    have hcont_int : ContinuousAt (fun t : ℝ => (∫ u in Set.Iic x, filterW h u) +
        ∫ u in x..t, filterW h u) x :=
      continuousAt_const.add
        ((intervalIntegral.continuous_primitive (fun a b => (filterW_continuous h).intervalIntegrable a b) x).continuousAt)
    exact hcont_int.congr (Filter.Eventually.of_forall (fun t => (hsub t).symm))
  have hm_ind : Measurable (fun t : ℝ => if 0 ≤ t then (1 : ℝ) else 0) :=
    Measurable.ite measurableSet_Ici measurable_const measurable_const
  have hm : Measurable (fun t : ℝ => (∫ u in Set.Iic t, filterW h u) - if 0 ≤ t then (1 : ℝ) else 0) :=
    hcont_left.measurable.sub hm_ind
  have heq : filterPrimW h = fun t : ℝ => (∫ u in Set.Iic t, filterW h u) - if 0 ≤ t then 1 else 0 :=
    funext (filterPrimW_eq_sub_indicator hh)
  rw [heq]
  exact hm.aestronglyMeasurable

theorem filterPrimW_hasDerivAt {h t : ℝ} (hh : 0 < h) (ht : t ≠ 0) :
    HasDerivAt (filterPrimW h) (filterW h t) t := by
  have hint := filterW_integrable hh
  have hF_deriv : HasDerivAt (fun x : ℝ => ∫ u in Set.Iic x, filterW h u) (filterW h t) t := by
    have hsub : ∀ x : ℝ, (∫ u in Set.Iic x, filterW h u) =
        (∫ u in Set.Iic t, filterW h u) + ∫ u in t..x, filterW h u := by
      intro x
      have h1 := intervalIntegral.integral_Iic_sub_Iic (f := filterW h)
        (a := t) (b := x) hint.integrableOn hint.integrableOn
      linarith
    have hd : HasDerivAt (fun x : ℝ => (∫ u in Set.Iic t, filterW h u) + ∫ u in t..x, filterW h u)
        (filterW h t) t := by
      have h0 := intervalIntegral.integral_hasDerivAt_right
        ((filterW_continuous h).intervalIntegrable t t)
        ((filterW_continuous h).stronglyMeasurableAtFilter volume (𝓝 t))
        (filterW_continuous h).continuousAt
      exact h0.const_add (∫ u in Set.Iic t, filterW h u)
    exact hd.congr_of_eventuallyEq (Filter.Eventually.of_forall hsub)
  rcases lt_or_gt_of_ne ht with hlt | hgt
  · refine hF_deriv.congr_of_eventuallyEq ?_
    filter_upwards [eventually_lt_nhds hlt] with x hx
    rw [filterPrimW_eq_sub_indicator hh x, if_neg (not_le.mpr hx), sub_zero]
  · refine (hF_deriv.sub_const (1 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [eventually_gt_nhds hgt] with x hx
    rw [filterPrimW_eq_sub_indicator hh x, if_pos (le_of_lt hx)]

theorem filterPrimW_tendsto_zero_atTop {h : ℝ} (hh : 0 < h) :
    Tendsto (filterPrimW h) atTop (nhds 0) := by
  have hint := filterW_integrable hh
  have htail : Tendsto (fun t : ℝ => ∫ u in Set.Ioi t, filterW h u) atTop (nhds 0) := by
    have h0 : Tendsto (fun t : ℝ => ∫ u : ℝ, (Set.Ioi t).indicator (filterW h) u) atTop (nhds (∫ _ : ℝ, (0 : ℝ))) := by
      refine tendsto_integral_filter_of_dominated_convergence (filterW h) ?_ ?_ hint ?_
      · exact Filter.Eventually.of_forall (fun t => hint.aestronglyMeasurable.indicator measurableSet_Ioi)
      · exact Filter.Eventually.of_forall (fun t => Filter.Eventually.of_forall (fun u => by
          rw [Real.norm_eq_abs, Set.indicator_apply]
          split_ifs
          · exact le_of_eq (abs_of_nonneg (filterW_nonneg hh u))
          · simp [filterW_nonneg hh u]))
      · exact Filter.Eventually.of_forall (fun u => by
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [eventually_ge_atTop u] with t ht
          have hnot : u ∉ Set.Ioi t := by simp [Set.mem_Ioi]; linarith
          simp [Set.indicator, hnot])
    simp only [integral_zero] at h0
    refine h0.congr (fun t => integral_indicator measurableSet_Ioi)
  have hneg : Tendsto (fun t : ℝ => -(∫ u in Set.Ioi t, filterW h u)) atTop (nhds 0) := by
    simpa using htail.neg
  refine hneg.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  unfold filterPrimW
  simp [not_lt.mpr ht]

theorem filterPrimW_tendsto_zero_atBot {h : ℝ} (hh : 0 < h) :
    Tendsto (filterPrimW h) atBot (nhds 0) := by
  have h1 : Tendsto (fun t : ℝ => -filterPrimW h (-t)) atBot (nhds 0) := by
    simpa using ((filterPrimW_tendsto_zero_atTop hh).comp tendsto_neg_atBot_atTop).neg
  refine h1.congr' ?_
  filter_upwards [eventually_lt_atBot (0 : ℝ)] with t ht
  rw [filterPrimW_odd_ne_zero hh (ne_of_lt ht), neg_neg]

theorem filterPrimW_tendsto_zero_right {h : ℝ} (hh : 0 < h) :
    Tendsto (filterPrimW h) (𝓝[>] 0) (nhds (-1 / 2)) := by
  have hint := filterW_integrable hh
  have htail : Tendsto (fun t : ℝ => ∫ u in Set.Ioi t, filterW h u) (𝓝[>] 0)
      (nhds (∫ u in Set.Ioi (0 : ℝ), filterW h u)) := by
    have h0 : Tendsto (fun t : ℝ => ∫ u : ℝ, (Set.Ioi t).indicator (filterW h) u) (𝓝[>] 0)
        (nhds (∫ u : ℝ, (Set.Ioi (0 : ℝ)).indicator (filterW h) u)) := by
      refine tendsto_integral_filter_of_dominated_convergence (filterW h) ?_ ?_ hint ?_
      · exact Filter.Eventually.of_forall (fun t => hint.aestronglyMeasurable.indicator measurableSet_Ioi)
      · exact Filter.Eventually.of_forall (fun t => Filter.Eventually.of_forall (fun u => by
          rw [Real.norm_eq_abs, Set.indicator_apply]
          split_ifs
          · exact le_of_eq (abs_of_nonneg (filterW_nonneg hh u))
          · simp [filterW_nonneg hh u]))
      · have hae : ∀ᵐ u : ℝ ∂volume, u ≠ (0 : ℝ) := by
          rw [ae_iff]; simp
        filter_upwards [hae] with u hu
        rcases lt_or_gt_of_ne hu with hlt | hgt
        · refine tendsto_const_nhds.congr' ?_
          filter_upwards [self_mem_nhdsWithin] with t ht
          have h1 : u ∉ Set.Ioi t := by simp [Set.mem_Ioi]; linarith [Set.mem_Ioi.mp ht]
          have h2 : u ∉ Set.Ioi (0 : ℝ) := by simp [Set.mem_Ioi]; linarith
          simp [Set.indicator, h1, h2]
        · refine tendsto_const_nhds.congr' ?_
          filter_upwards [nhdsWithin_le_nhds (eventually_lt_nhds hgt)] with t ht
          have h1 : u ∈ Set.Ioi t := ht
          have h2 : u ∈ Set.Ioi (0 : ℝ) := hgt
          simp [Set.indicator, h1, h2]
    refine h0.congr' ?_ |>.trans (by rw [integral_indicator measurableSet_Ioi])
    exact Filter.Eventually.of_forall (fun t => integral_indicator measurableSet_Ioi)
  rw [filterW_integral_Ioi_zero hh] at htail
  have hneg : Tendsto (fun t : ℝ => -(∫ u in Set.Ioi t, filterW h u)) (𝓝[>] 0) (nhds (-1 / 2)) := by
    simpa [neg_div] using htail.neg
  refine hneg.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  unfold filterPrimW
  simp [not_lt.mpr (le_of_lt (Set.mem_Ioi.mp ht))]

theorem filterPrimW_tendsto_zero_left {h : ℝ} (hh : 0 < h) :
    Tendsto (filterPrimW h) (𝓝[<] 0) (nhds (1 / 2)) := by
  have hcomp : Tendsto (fun t : ℝ => -t) (𝓝[<] 0) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨by simpa using (continuous_neg.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with t ht
    simp [Set.mem_Ioi]; linarith [Set.mem_Iio.mp ht]
  have h1 : Tendsto (fun t : ℝ => -filterPrimW h (-t)) (𝓝[<] 0) (nhds (1 / 2)) := by
    have h0 := ((filterPrimW_tendsto_zero_right hh).comp hcomp).neg
    simpa [neg_div] using h0
  refine h1.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [filterPrimW_odd_ne_zero hh (ne_of_lt (Set.mem_Iio.mp ht)), neg_neg]

/-! ### Part 3: Moment bound (Section 4, Eq. after (7)) -/

/-- Exact Section 4 moment bound on `w(t) + |W(t)|`. -/
theorem filter_moment_bound {h J : ℝ} (hh : 0 < h) (hJ : 0 ≤ J) :
    Integrable (fun t : ℝ => (1 + 48 * J * |t|) ^ 8 * filterW h t) ∧
    Integrable (fun t : ℝ => (1 + 48 * J * |t|) ^ 8 * |filterPrimW h t|) ∧
    ∫ t : ℝ, (1 + 48 * J * |t|) ^ 8 * (filterW h t + |filterPrimW h t|) ≤
      10 ^ 4 * (1 + 24 / h) * (1 + 1152 * J / h) ^ 8 := by
  let a : ℝ := h / 24
  have ha_pos : 0 < a := by dsimp [a]; positivity
  have ha_ne : a ≠ 0 := ne_of_gt ha_pos
  -- Step 1: Bound `∫ (1 + |t|) * (1 + 48 * J * |t|)^8 * filterW h t` via substitution `u = a * t`.
  have hW_full_int : Integrable (fun t : ℝ => (1 + |t|) * (1 + 48 * J * |t|) ^ 8 * filterW h t) := by
    have hdom_u : Integrable (fun u : ℝ =>
        (1 + 1 / a) * (1 + 48 * J / a) ^ 8 / filterNorm * ((1 + |u|) ^ 9 * filterF u)) :=
      (filterF_mul_pow_integrable 9 (by omega)).const_mul _
    have hdom_t : Integrable (fun t : ℝ =>
        a * ((1 + 1 / a) * (1 + 48 * J / a) ^ 8 / filterNorm * ((1 + |a * t|) ^ 9 * filterF (a * t)))) :=
      (hdom_u.comp_mul_left' ha_ne).const_mul a
    have hcont : Continuous (fun t : ℝ => (1 + |t|) * (1 + 48 * J * |t|) ^ 8 * filterW h t) :=
      (((continuous_const.add continuous_abs).mul
        ((continuous_const.add (continuous_const.mul continuous_abs)).pow 8)).mul (filterW_continuous h))
    refine hdom_t.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall (fun t => ?_))
    rw [Real.norm_of_nonneg (by have := filterW_nonneg hh t; positivity)]
    have habs_t : |t| = |a * t| / a := by
      rw [abs_mul, abs_of_pos ha_pos, mul_div_cancel_left₀ _ ha_ne]
    have h1 : 1 + |t| ≤ (1 + 1 / a) * (1 + |a * t|) := by
      rw [habs_t]; have hnn : 0 ≤ |a * t| := abs_nonneg _; field_simp [ha_ne]; nlinarith
    have h2 : 1 + 48 * J * |t| ≤ (1 + 48 * J / a) * (1 + |a * t|) := by
      rw [habs_t]; have hnn : 0 ≤ |a * t| := abs_nonneg _; field_simp [ha_ne]; nlinarith
    have h3 : (1 + 48 * J * |t|) ^ 8 ≤ (1 + 48 * J / a) ^ 8 * (1 + |a * t|) ^ 8 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) h2 8
    have hprod : (1 + |t|) * (1 + 48 * J * |t|) ^ 8 ≤
        (1 + 1 / a) * (1 + 48 * J / a) ^ 8 * (1 + |a * t|) ^ 9 := by
      calc (1 + |t|) * (1 + 48 * J * |t|) ^ 8
          ≤ ((1 + 1 / a) * (1 + |a * t|)) * ((1 + 48 * J / a) ^ 8 * (1 + |a * t|) ^ 8) :=
            mul_le_mul h1 h3 (by positivity) (by positivity)
        _ = (1 + 1 / a) * (1 + 48 * J / a) ^ 8 * (1 + |a * t|) ^ 9 := by ring
    unfold filterW
    change (1 + |t|) * (1 + 48 * J * |t|) ^ 8 * (a * filterF (a * t) / filterNorm) ≤ _
    have hfac : 0 ≤ a * filterF (a * t) / filterNorm :=
      div_nonneg (mul_nonneg (le_of_lt ha_pos) (filterF_nonneg _)) (le_of_lt filterNorm_pos)
    calc (1 + |t|) * (1 + 48 * J * |t|) ^ 8 * (a * filterF (a * t) / filterNorm)
        ≤ ((1 + 1 / a) * (1 + 48 * J / a) ^ 8 * (1 + |a * t|) ^ 9) * (a * filterF (a * t) / filterNorm) :=
          mul_le_mul_of_nonneg_right hprod hfac
      _ = a * ((1 + 1 / a) * (1 + 48 * J / a) ^ 8 / filterNorm * ((1 + |a * t|) ^ 9 * filterF (a * t))) := by ring
  have hW_int : Integrable (fun t : ℝ => (1 + 48 * J * |t|) ^ 8 * filterW h t) := by
    have hcont : Continuous (fun t : ℝ => (1 + 48 * J * |t|) ^ 8 * filterW h t) :=
      ((continuous_const.add (continuous_const.mul continuous_abs)).pow 8).mul (filterW_continuous h)
    refine hW_full_int.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall (fun t => ?_))
    rw [Real.norm_of_nonneg (by have := filterW_nonneg hh t; positivity)]
    have h1 : (1 : ℝ) ≤ 1 + |t| := by linarith [abs_nonneg t]
    have hpow : (0 : ℝ) ≤ (1 + 48 * J * |t|) ^ 8 := by positivity
    have hmul : (1 + 48 * J * |t|) ^ 8 ≤ (1 + |t|) * (1 + 48 * J * |t|) ^ 8 :=
      le_mul_of_one_le_left hpow h1
    exact mul_le_mul_of_nonneg_right hmul (filterW_nonneg hh t)
  have hW_t_int : Integrable (fun t : ℝ => |t| * (1 + 48 * J * |t|) ^ 8 * filterW h t) := by
    have hcont : Continuous (fun t : ℝ => |t| * (1 + 48 * J * |t|) ^ 8 * filterW h t) :=
      (continuous_abs.mul ((continuous_const.add (continuous_const.mul continuous_abs)).pow 8)).mul
        (filterW_continuous h)
    refine hW_full_int.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall (fun t => ?_))
    rw [Real.norm_of_nonneg (by have := filterW_nonneg hh t; positivity)]
    have h1 : |t| ≤ 1 + |t| := by linarith
    have hpow : (0 : ℝ) ≤ (1 + 48 * J * |t|) ^ 8 := by positivity
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hpow) (filterW_nonneg hh t)
  -- Step 2: Tonelli bound on `(1 + 48 * J * |t|)^8 * |filterPrimW h t|` over `Ioi 0` and `Iio 0`!
  have htonelli_Ioi :
      ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal ((1 + 48 * J * |t|) ^ 8 * |filterPrimW h t|) ≤
      ∫⁻ u in Set.Ioi (0 : ℝ), ENNReal.ofReal (|u| * (1 + 48 * J * |u|) ^ 8 * filterW h u) := by
    have hmeas : Measurable (fun p : ℝ × ℝ =>
        if p.1 < p.2 then ENNReal.ofReal ((1 + 48 * J * p.1) ^ 8 * filterW h p.2) else 0) := by
      refine Measurable.ite (measurableSet_lt measurable_fst measurable_snd) ?_ measurable_const
      exact ENNReal.measurable_ofReal.comp
        (((measurable_const.add (measurable_const.mul measurable_fst)).pow_const 8).mul
          ((filterW_continuous h).measurable.comp measurable_snd))
    have hLHS :
        ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal ((1 + 48 * J * |t|) ^ 8 * |filterPrimW h t|) =
        ∫⁻ t in Set.Ioi (0 : ℝ), ∫⁻ u in Set.Ioi (0 : ℝ),
          if t < u then ENNReal.ofReal ((1 + 48 * J * t) ^ 8 * filterW h u) else 0 := by
      refine setLIntegral_congr_fun measurableSet_Ioi (fun t ht => ?_)
      have ht_pos : 0 < t := ht
      rw [abs_of_pos ht_pos, filterPrimW_abs_eq_tail_of_nonneg hh (le_of_lt ht_pos)]
      rw [← integral_const_mul,
        ofReal_integral_eq_lintegral_ofReal ((filterW_integrable hh).integrableOn.const_mul _)
          (Filter.Eventually.of_forall (fun u => mul_nonneg (by positivity) (filterW_nonneg hh u)))]
      rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioi]
      refine lintegral_congr (fun u => ?_)
      by_cases htu : t < u
      · have hu0 : 0 < u := lt_trans ht_pos htu
        simp [Set.indicator, Set.mem_Ioi, htu, hu0]
      · simp [Set.indicator, Set.mem_Ioi, htu]
    rw [hLHS, lintegral_lintegral_swap hmeas.aemeasurable]
    refine setLIntegral_mono_ae ?_ (Filter.Eventually.of_forall (fun u hu => ?_))
    · exact (ENNReal.measurable_ofReal.comp
        ((continuous_abs.mul ((continuous_const.add (continuous_const.mul continuous_abs)).pow 8)).mul
          (filterW_continuous h)).measurable).aemeasurable
    · have hu_pos : 0 < u := hu
      have hinner :
          (∫⁻ t in Set.Ioi (0 : ℝ),
            if t < u then ENNReal.ofReal ((1 + 48 * J * t) ^ 8 * filterW h u) else 0) ≤
          ∫⁻ t in Set.Ioo (0 : ℝ) u, ENNReal.ofReal ((1 + 48 * J * u) ^ 8 * filterW h u) := by
        rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioo]
        refine lintegral_mono (fun t => ?_)
        by_cases h1 : 0 < t ∧ t < u
        · simp only [Set.indicator, Set.mem_Ioi, Set.mem_Ioo, h1.1, h1.2, and_self, ↓reduceIte]
          have ht_nn : 0 ≤ t := le_of_lt h1.1
          exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (by positivity) (by nlinarith) 8) (filterW_nonneg hh u))
        · by_cases h0 : 0 < t
          · have hnot : ¬ t < u := fun h => h1 ⟨h0, h⟩
            simp [Set.indicator, Set.mem_Ioi, Set.mem_Ioo, h0, hnot]
          · simp [Set.indicator, Set.mem_Ioi, Set.mem_Ioo, h0]
      refine le_trans hinner ?_
      have hwu : 0 ≤ (1 + 48 * J * u) ^ 8 * filterW h u :=
        mul_nonneg (by positivity) (filterW_nonneg hh u)
      rw [setLIntegral_const, Real.volume_Ioo, sub_zero, abs_of_pos hu_pos,
        ← ENNReal.ofReal_mul hwu]
      exact le_of_eq (congrArg ENNReal.ofReal (by ring))
  have htonelli_Iio :
      ∫⁻ t in Set.Iio (0 : ℝ), ENNReal.ofReal ((1 + 48 * J * |t|) ^ 8 * |filterPrimW h t|) ≤
      ∫⁻ u in Set.Iio (0 : ℝ), ENNReal.ofReal (|u| * (1 + 48 * J * |u|) ^ 8 * filterW h u) := by
    have hneg_Ioi : ∀ f : ℝ → ENNReal, (∀ x, f (-x) = f x) →
        ∫⁻ t in Set.Iio (0 : ℝ), f t = ∫⁻ t in Set.Ioi (0 : ℝ), f t := by
      intro f hf
      have hmp := Measure.measurePreserving_neg (volume : Measure ℝ)
      have hpre : Neg.neg ⁻¹' Set.Ioi (0 : ℝ) = Set.Iio (0 : ℝ) := by
        ext x; simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_Iio]; constructor <;> intro h <;> linarith
      have hpre2 : Neg.neg ⁻¹' (Neg.neg ⁻¹' Set.Ioi (0 : ℝ)) = Set.Ioi (0 : ℝ) := by
        ext x; simp
      rw [← hpre, ← hmp.setLIntegral_comp_preimage_emb (MeasurableEquiv.neg ℝ).measurableEmbedding, hpre2]
      exact setLIntegral_congr_fun measurableSet_Ioi (fun x _ => hf x)
    rw [hneg_Ioi _ (fun x => by simp [abs_neg, filterPrimW_abs_even hh]),
      hneg_Ioi _ (fun x => by simp [abs_neg, filterW_even])]
    exact htonelli_Ioi
  have htonelli_all :
      ∫⁻ t : ℝ, ENNReal.ofReal ((1 + 48 * J * |t|) ^ 8 * |filterPrimW h t|) ≤
      ∫⁻ u : ℝ, ENNReal.ofReal (|u| * (1 + 48 * J * |u|) ^ 8 * filterW h u) := by
    have hsplit : ∀ f : ℝ → ENNReal, ∫⁻ t : ℝ, f t =
        (∫⁻ t in Set.Iio (0 : ℝ), f t) + (∫⁻ t in Set.Ioi (0 : ℝ), f t) := by
      intro f
      have h1 : ∫⁻ t : ℝ, f t = (∫⁻ t in Set.Iic (0 : ℝ), f t) + (∫⁻ t in Set.Ioi (0 : ℝ), f t) := by
        rw [← lintegral_union measurableSet_Ioi (Set.Iic_disjoint_Ioi le_rfl), Set.Iic_union_Ioi,
          Measure.restrict_univ]
      rw [h1, setLIntegral_congr (MeasureTheory.Iio_ae_eq_Iic.symm)]
    rw [hsplit, hsplit]
    exact add_le_add htonelli_Iio htonelli_Ioi
  -- Step 3: Deduce integrability and integral bound for `|filterPrimW h t|`!
  have hPrim_int : Integrable (fun t : ℝ => (1 + 48 * J * |t|) ^ 8 * |filterPrimW h t|) := by
    have hmeas : AEStronglyMeasurable (fun t : ℝ => (1 + 48 * J * |t|) ^ 8 * |filterPrimW h t|) volume :=
      (((continuous_const.add (continuous_const.mul continuous_abs)).pow 8).aestronglyMeasurable).mul
        (filterPrimW_aestronglyMeasurable hh).norm
    refine ⟨hmeas, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall (fun t => by positivity))]
    refine lt_of_le_of_lt htonelli_all ?_
    rw [← hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall (fun t => by have := filterW_nonneg hh t; positivity))]
    exact hW_t_int.2
  have hPrim_le :
      ∫ t : ℝ, (1 + 48 * J * |t|) ^ 8 * |filterPrimW h t| ≤
      ∫ t : ℝ, |t| * (1 + 48 * J * |t|) ^ 8 * filterW h t := by
    rw [← ENNReal.ofReal_le_ofReal_iff (integral_nonneg (fun t => by have := filterW_nonneg hh t; positivity)),
      ofReal_integral_eq_lintegral_ofReal hPrim_int (Filter.Eventually.of_forall (fun t => by positivity)),
      ofReal_integral_eq_lintegral_ofReal hW_t_int (Filter.Eventually.of_forall (fun t => by have := filterW_nonneg hh t; positivity))]
    exact htonelli_all
  -- Step 4: Combine and substitute `u = a * t`!
  refine ⟨hW_int, hPrim_int, ?_⟩
  have hsum_eq :
      ∫ t : ℝ, (1 + 48 * J * |t|) ^ 8 * (filterW h t + |filterPrimW h t|) =
      (∫ t : ℝ, (1 + 48 * J * |t|) ^ 8 * filterW h t) +
      (∫ t : ℝ, (1 + 48 * J * |t|) ^ 8 * |filterPrimW h t|) := by
    simp_rw [mul_add]
    exact integral_add hW_int hPrim_int
  have hcomb :
      (∫ t : ℝ, (1 + 48 * J * |t|) ^ 8 * filterW h t) +
      (∫ t : ℝ, |t| * (1 + 48 * J * |t|) ^ 8 * filterW h t) =
      ∫ t : ℝ, (1 + |t|) * (1 + 48 * J * |t|) ^ 8 * filterW h t := by
    rw [← integral_add hW_int hW_t_int]
    refine integral_congr_ae (Filter.Eventually.of_forall (fun t => by ring))
  have hfinal_sub :
      ∫ t : ℝ, (1 + |t|) * (1 + 48 * J * |t|) ^ 8 * filterW h t ≤
      (1 + 1 / a) * (1 + 48 * J / a) ^ 8 / filterNorm * ∫ u : ℝ, (1 + |u|) ^ 9 * filterF u := by
    have hdom_u : Integrable (fun u : ℝ =>
        (1 + 1 / a) * (1 + 48 * J / a) ^ 8 / filterNorm * ((1 + |u|) ^ 9 * filterF u)) :=
      (filterF_mul_pow_integrable 9 (by omega)).const_mul _
    have hdom_t : Integrable (fun t : ℝ =>
        a * ((1 + 1 / a) * (1 + 48 * J / a) ^ 8 / filterNorm * ((1 + |a * t|) ^ 9 * filterF (a * t)))) :=
      (hdom_u.comp_mul_left' ha_ne).const_mul a
    have hmono :
        ∫ t : ℝ, (1 + |t|) * (1 + 48 * J * |t|) ^ 8 * filterW h t ≤
        ∫ t : ℝ, a * ((1 + 1 / a) * (1 + 48 * J / a) ^ 8 / filterNorm * ((1 + |a * t|) ^ 9 * filterF (a * t))) := by
      refine integral_mono hW_full_int hdom_t (fun t => ?_)
      have habs_t : |t| = |a * t| / a := by
        rw [abs_mul, abs_of_pos ha_pos, mul_div_cancel_left₀ _ ha_ne]
      have h1 : 1 + |t| ≤ (1 + 1 / a) * (1 + |a * t|) := by
        rw [habs_t]; have hnn : 0 ≤ |a * t| := abs_nonneg _; field_simp [ha_ne]; nlinarith
      have h2 : 1 + 48 * J * |t| ≤ (1 + 48 * J / a) * (1 + |a * t|) := by
        rw [habs_t]; have hnn : 0 ≤ |a * t| := abs_nonneg _; field_simp [ha_ne]; nlinarith
      have h3 : (1 + 48 * J * |t|) ^ 8 ≤ (1 + 48 * J / a) ^ 8 * (1 + |a * t|) ^ 8 := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) h2 8
      have hprod : (1 + |t|) * (1 + 48 * J * |t|) ^ 8 ≤
          (1 + 1 / a) * (1 + 48 * J / a) ^ 8 * (1 + |a * t|) ^ 9 := by
        calc (1 + |t|) * (1 + 48 * J * |t|) ^ 8
            ≤ ((1 + 1 / a) * (1 + |a * t|)) * ((1 + 48 * J / a) ^ 8 * (1 + |a * t|) ^ 8) :=
              mul_le_mul h1 h3 (by positivity) (by positivity)
          _ = (1 + 1 / a) * (1 + 48 * J / a) ^ 8 * (1 + |a * t|) ^ 9 := by ring
      unfold filterW
      change (1 + |t|) * (1 + 48 * J * |t|) ^ 8 * (a * filterF (a * t) / filterNorm) ≤ _
      have hfac : 0 ≤ a * filterF (a * t) / filterNorm :=
        div_nonneg (mul_nonneg (le_of_lt ha_pos) (filterF_nonneg _)) (le_of_lt filterNorm_pos)
      calc (1 + |t|) * (1 + 48 * J * |t|) ^ 8 * (a * filterF (a * t) / filterNorm)
          ≤ ((1 + 1 / a) * (1 + 48 * J / a) ^ 8 * (1 + |a * t|) ^ 9) * (a * filterF (a * t) / filterNorm) :=
            mul_le_mul_of_nonneg_right hprod hfac
        _ = a * ((1 + 1 / a) * (1 + 48 * J / a) ^ 8 / filterNorm * ((1 + |a * t|) ^ 9 * filterF (a * t))) := by ring
    refine le_trans hmono (le_of_eq ?_)
    rw [integral_const_mul,
      Measure.integral_comp_mul_left (fun u : ℝ =>
        (1 + 1 / a) * (1 + 48 * J / a) ^ 8 / filterNorm * ((1 + |u|) ^ 9 * filterF u)) a,
      abs_inv, abs_of_pos ha_pos, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ ha_ne, one_mul, integral_const_mul]
  have hinv_norm : (1 : ℝ) / filterNorm < 5 := by
    rw [div_lt_iff₀ filterNorm_pos]; linarith [filterNorm_gt_one_fifth]
  have h1a : 1 / a = 24 / h := by dsimp [a]; field_simp [ne_of_gt hh]
  have h48a : 48 * J / a = 1152 * J / h := by dsimp [a]; field_simp [ne_of_gt hh]; ring
  have h9 := filterF_ninth_moment_le
  have h9_nn : 0 ≤ ∫ u : ℝ, (1 + |u|) ^ 9 * filterF u :=
    integral_nonneg (fun u => mul_nonneg (by positivity) (filterF_nonneg u))
  have hbound :
      (1 + 1 / a) * (1 + 48 * J / a) ^ 8 / filterNorm * ∫ u : ℝ, (1 + |u|) ^ 9 * filterF u ≤
      10 ^ 4 * (1 + 24 / h) * (1 + 1152 * J / h) ^ 8 := by
    rw [h1a, h48a]
    have hcoeff_nn : 0 ≤ (1 + 24 / h) * (1 + 1152 * J / h) ^ 8 := by positivity
    calc (1 + 24 / h) * (1 + 1152 * J / h) ^ 8 / filterNorm * ∫ u : ℝ, (1 + |u|) ^ 9 * filterF u
        = ((1 + 24 / h) * (1 + 1152 * J / h) ^ 8) * ((1 / filterNorm) * ∫ u : ℝ, (1 + |u|) ^ 9 * filterF u) := by ring
      _ ≤ ((1 + 24 / h) * (1 + 1152 * J / h) ^ 8) * (5 * 1536) := by
          refine mul_le_mul_of_nonneg_left ?_ hcoeff_nn
          exact mul_le_mul (le_of_lt hinv_norm) h9 h9_nn (by norm_num)
      _ ≤ 10 ^ 4 * (1 + 24 / h) * (1 + 1152 * J / h) ^ 8 := by nlinarith
  linarith

/-! ### Part 4: Compact Fourier support `∫ exp(i ω t) w(t) dt = 0` for `|ω| ≥ h / 2` -/

/-- Exact characteristic-function formula `sin u / u = (1/2) ∫_{[-1, 1]} exp(-i s u) ds`. -/
private theorem filterSinc_eq_setIntegral (u : ℝ) :
    (filterSinc u : ℂ) =
      (1 / 2 : ℂ) * ∫ s in Set.Icc (-1 : ℝ) 1, Complex.exp (-Complex.I * (s : ℂ) * (u : ℂ)) := by
  have hIcc : ∫ s in Set.Icc (-1 : ℝ) 1, Complex.exp (-Complex.I * (s : ℂ) * (u : ℂ)) =
      ∫ s in (-1 : ℝ)..1, Complex.exp (-Complex.I * (s : ℂ) * (u : ℂ)) := by
    rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
      MeasureTheory.integral_Icc_eq_integral_Ioc]
  rw [hIcc]
  by_cases hu : u = 0
  · subst hu
    simp [filterSinc]
    ring
  · unfold filterSinc
    simp only [hu, ↓reduceIte, Complex.ofReal_div, Complex.ofReal_sin]
    let c : ℂ := -Complex.I * (u : ℂ)
    have hc : c ≠ 0 := mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) (Complex.ofReal_ne_zero.mpr hu)
    have hderiv : ∀ s : ℝ,
        HasDerivAt (fun x : ℝ => Complex.exp (c * (x : ℂ)) / c)
          (Complex.exp (-Complex.I * (s : ℂ) * (u : ℂ))) s := by
      intro s
      have h1 : HasDerivAt (fun x : ℝ => c * (x : ℂ)) c s := by
        have := (Complex.ofRealCLM.hasDerivAt (x := s)).const_mul c
        simpa using this
      have h2 := (h1.cexp).div_const c
      convert h2 using 1
      rw [mul_div_cancel_right₀ _ hc]
      congr 1; dsimp [c]; ring
    have hint : IntervalIntegrable (fun s : ℝ => Complex.exp (-Complex.I * (s : ℂ) * (u : ℂ))) volume (-1) 1 :=
      (Continuous.intervalIntegrable (by fun_prop) (-1) 1)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hderiv s) hint]
    rw [Complex.sin]
    dsimp only [c]
    have hI : Complex.I ≠ 0 := Complex.I_ne_zero
    have huC : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu
    have h1 : -Complex.I * (1 : ℂ) = -(u : ℂ) * Complex.I / (u : ℂ) := by field_simp [huC]
    have he1 : -Complex.I * (u : ℂ) * ((1 : ℝ) : ℂ) = -(u : ℂ) * Complex.I := by push_cast; ring
    have he2 : -Complex.I * (u : ℂ) * ((-1 : ℝ) : ℂ) = (u : ℂ) * Complex.I := by push_cast; ring
    rw [he1, he2]
    field_simp [hI, huC]
    rw [show Complex.I ^ 2 = -1 from Complex.I_sq]
    ring

/-- Recursive `n`-dimensional cube `[-1, 1]^n` using binary product measures (`volume.prod`). -/
private abbrev CubeType : ℕ → Type
  | 0 => Unit
  | n + 1 => ℝ × CubeType n

@[reducible] private instance cubeMeasurableSpace : (n : ℕ) → MeasurableSpace (CubeType n)
  | 0 => inferInstanceAs (MeasurableSpace Unit)
  | n + 1 => @Prod.instMeasurableSpace ℝ (CubeType n) _ (cubeMeasurableSpace n)

private noncomputable def cubeMeasure : (n : ℕ) → Measure (CubeType n)
  | 0 => Measure.dirac ()
  | n + 1 => (volume.restrict (Set.Icc (-1 : ℝ) 1)).prod (cubeMeasure n)

private instance cubeMeasure_isFinite : (n : ℕ) → IsFiniteMeasure (cubeMeasure n)
  | 0 => inferInstanceAs (IsFiniteMeasure (Measure.dirac ()))
  | n + 1 => by
      haveI : IsFiniteMeasure (volume.restrict (Set.Icc (-1 : ℝ) 1)) :=
        ⟨by simp [Real.volume_Icc]⟩
      haveI : IsFiniteMeasure (cubeMeasure n) := cubeMeasure_isFinite n
      exact Measure.prod.instIsFiniteMeasure _ _

private def cubeSum : (n : ℕ) → CubeType n → ℝ
  | 0, _ => 0
  | n + 1, p => p.1 + cubeSum n p.2

private theorem cubeSum_measurable : (n : ℕ) → Measurable (cubeSum n)
  | 0 => measurable_const
  | n + 1 => measurable_fst.add ((cubeSum_measurable n).comp measurable_snd)

private theorem cubeSum_ae_abs_le :
    (n : ℕ) → ∀ᵐ p ∂(cubeMeasure n), |cubeSum n p| ≤ (n : ℝ)
  | 0 => Filter.Eventually.of_forall (fun _ => by simp [cubeSum])
  | n + 1 => by
      have h1 : ∀ᵐ x ∂(volume.restrict (Set.Icc (-1 : ℝ) 1)), |x| ≤ 1 := by
        rw [ae_restrict_iff' measurableSet_Icc]
        exact Filter.Eventually.of_forall (fun x hx => abs_le.mpr hx)
      have h2 := cubeSum_ae_abs_le n
      have hprod : ∀ᵐ p : ℝ × CubeType n ∂((volume.restrict (Set.Icc (-1 : ℝ) 1)).prod (cubeMeasure n)),
          |p.1| ≤ 1 ∧ |cubeSum n p.2| ≤ (n : ℝ) := by
        exact (Measure.ae_prod_iff_ae_ae (measurableSet_le (measurable_fst.norm) measurable_const |>.inter
          (measurableSet_le ((cubeSum_measurable n).comp measurable_snd |>.norm) measurable_const))).mpr
          (h1.mono (fun x hx => h2.mono (fun y hy => ⟨hx, hy⟩)))
      filter_upwards [hprod] with p ⟨hx, hy⟩
      dsimp only [cubeSum]
      push_cast
      exact (abs_add_le p.1 (cubeSum n p.2)).trans (by linarith)

private theorem cube_integral_cexp (u : ℝ) :
    ∀ n : ℕ,
      ∫ p, Complex.exp (-Complex.I * (cubeSum n p : ℂ) * (u : ℂ)) ∂(cubeMeasure n) =
        (∫ s in Set.Icc (-1 : ℝ) 1, Complex.exp (-Complex.I * (s : ℂ) * (u : ℂ))) ^ n
  | 0 => by simp [cubeMeasure, cubeSum, Measure.real, Measure.dirac_apply_of_mem (Set.mem_univ ())]
  | n + 1 => by
      change ∫ p : ℝ × CubeType n,
          Complex.exp (-Complex.I * ((p.1 + cubeSum n p.2 : ℝ) : ℂ) * (u : ℂ))
          ∂((volume.restrict (Set.Icc (-1 : ℝ) 1)).prod (cubeMeasure n)) = _
      have hsplit : (fun p : ℝ × CubeType n =>
          Complex.exp (-Complex.I * ((p.1 + cubeSum n p.2 : ℝ) : ℂ) * (u : ℂ))) =
        (fun p : ℝ × CubeType n =>
          Complex.exp (-Complex.I * (p.1 : ℂ) * (u : ℂ)) *
          Complex.exp (-Complex.I * (cubeSum n p.2 : ℂ) * (u : ℂ))) := by
        funext p; rw [← Complex.exp_add]; congr 1; push_cast; ring
      rw [hsplit,
        integral_prod_mul (f := fun x : ℝ => Complex.exp (-Complex.I * (x : ℂ) * (u : ℂ)))
          (g := fun y : CubeType n => Complex.exp (-Complex.I * (cubeSum n y : ℂ) * (u : ℂ))),
        cube_integral_cexp u n, pow_succ']

private theorem filterF_eq_cube_integral (u : ℝ) :
    (filterF u : ℂ) =
      (1 / 2 : ℂ) ^ 12 *
        ∫ p, Complex.exp (-Complex.I * (cubeSum 12 p : ℂ) * (u : ℂ)) ∂(cubeMeasure 12) := by
  unfold filterF
  rw [Complex.ofReal_pow, filterSinc_eq_setIntegral u, mul_pow, cube_integral_cexp u 12]

/-- Core Fourier vanishing on `filterF`: `∫ exp(i ξ u) f(u) du = 0` for all `|ξ| ≥ 12`. -/
private theorem filterF_fourier_zero_of_abs_ge {ξ : ℝ} (hξ : 12 ≤ |ξ|) :
    ∫ u : ℝ, Complex.exp (Complex.I * (ξ : ℂ) * (u : ℂ)) * (filterF u : ℂ) = 0 := by
  -- Step 1: Prove for strict inequality `12 < |ξ|` via Gaussian damping + Fubini.
  have hstrict : ∀ η : ℝ, 12 < |η| →
      ∫ u : ℝ, Complex.exp (Complex.I * (η : ℂ) * (u : ℂ)) * (filterF u : ℂ) = 0 := by
    intro η hη
    haveI : IsFiniteMeasure (cubeMeasure 12) := cubeMeasure_isFinite 12
    let δ : ℝ := |η| - 12
    have hδ : 0 < δ := sub_pos.mpr hη
    -- Limit 1 (DCT): as `c → ∞`, Gaussian-damped integral tends to `∫ exp(i η u) f(u) du`.
    have hlim1 :
        Tendsto (fun c : ℝ =>
          ∫ u : ℝ, Complex.exp (Complex.I * (η : ℂ) * (u : ℂ)) *
            Complex.exp (-((c : ℂ)⁻¹) * (u : ℂ) ^ 2) * (filterF u : ℂ))
          atTop (nhds (∫ u : ℝ, Complex.exp (Complex.I * (η : ℂ) * (u : ℂ)) * (filterF u : ℂ))) := by
      refine tendsto_integral_filter_of_dominated_convergence filterF ?_ ?_ filterF_integrable ?_
      · exact Filter.Eventually.of_forall (fun c =>
          (Continuous.aestronglyMeasurable (by
            have := filterF_continuous
            fun_prop)))
      · filter_upwards [eventually_ge_atTop (1 : ℝ)] with c hc
        refine Filter.Eventually.of_forall (fun u => ?_)
        rw [norm_mul, norm_mul, Complex.norm_exp, Complex.norm_exp, Complex.norm_real,
          Real.norm_of_nonneg (filterF_nonneg u)]
        have hre1 : (Complex.I * (η : ℂ) * (u : ℂ)).re = 0 := by simp
        have hre2 : (-((c : ℂ)⁻¹) * (u : ℂ) ^ 2).re = -(c⁻¹ * u ^ 2) := by
          rw [← Complex.ofReal_inv, ← Complex.ofReal_neg, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
            Complex.ofReal_re]; ring
        rw [hre1, hre2, Real.exp_zero, one_mul]
        have hnonneg : 0 ≤ c⁻¹ * u ^ 2 := mul_nonneg (inv_nonneg.mpr (by linarith)) (sq_nonneg u)
        have hexp : Real.exp (-(c⁻¹ * u ^ 2)) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hnonneg)
        calc Real.exp (-(c⁻¹ * u ^ 2)) * filterF u ≤ 1 * filterF u :=
              mul_le_mul_of_nonneg_right hexp (filterF_nonneg u)
          _ = filterF u := one_mul _
      · refine Filter.Eventually.of_forall (fun u => ?_)
        have h0 : Tendsto (fun c : ℝ => Complex.exp (-((c : ℂ)⁻¹) * (u : ℂ) ^ 2)) atTop (nhds 1) := by
          have hc0 : Tendsto (fun c : ℝ => -((c : ℂ)⁻¹) * (u : ℂ) ^ 2) atTop (nhds 0) := by
            have hinv : Tendsto (fun c : ℝ => ((c⁻¹ : ℝ) : ℂ)) atTop (nhds 0) := by
              have h1 := (Complex.continuous_ofReal.continuousAt (x := (0 : ℝ))).tendsto.comp tendsto_inv_atTop_zero
              simpa [Function.comp_def] using h1
            have hneg := (hinv.neg).mul_const ((u : ℂ) ^ 2)
            simpa [Complex.ofReal_inv] using hneg
          have h1 := (Complex.continuous_exp.continuousAt (x := (0 : ℂ))).tendsto.comp hc0
          simpa [Function.comp_def, Complex.exp_zero] using h1
        simpa using (tendsto_const_nhds.mul h0).mul tendsto_const_nhds
    -- Identity for `c > 0` via Fubini + `fourierIntegral_gaussian`:
    have hfub : ∀ c : ℝ, 0 < c →
        (∫ u : ℝ, Complex.exp (Complex.I * (η : ℂ) * (u : ℂ)) *
          Complex.exp (-((c : ℂ)⁻¹) * (u : ℂ) ^ 2) * (filterF u : ℂ)) =
        (1 / 2 : ℂ) ^ 12 *
          ∫ p,
            ((Real.pi : ℂ) / ((c : ℂ)⁻¹)) ^ (1 / 2 : ℂ) *
              Complex.exp (-(((η - cubeSum 12 p : ℝ) : ℂ)) ^ 2 / (4 * ((c : ℂ)⁻¹)))
            ∂(cubeMeasure 12) := by
      intro c hc
      have hre_pos : (0 : ℝ) < ((c : ℂ)⁻¹).re := by
        rw [← Complex.ofReal_inv, Complex.ofReal_re]; positivity
      have hrewrite :
          (∫ u : ℝ, Complex.exp (Complex.I * (η : ℂ) * (u : ℂ)) *
            Complex.exp (-((c : ℂ)⁻¹) * (u : ℂ) ^ 2) * (filterF u : ℂ)) =
          (1 / 2 : ℂ) ^ 12 *
            ∫ u : ℝ, ∫ p,
              Complex.exp (Complex.I * ((η - cubeSum 12 p : ℝ) : ℂ) * (u : ℂ)) *
                Complex.exp (-((c : ℂ)⁻¹) * (u : ℂ) ^ 2) ∂(cubeMeasure 12) := by
        rw [← integral_const_mul]
        refine integral_congr_ae (Filter.Eventually.of_forall (fun u => ?_))
        dsimp only
        rw [filterF_eq_cube_integral u, mul_left_comm, ← integral_const_mul]
        congr 1
        refine integral_congr_ae (Filter.Eventually.of_forall (fun p => ?_))
        have hexp :
            Complex.exp (Complex.I * (η : ℂ) * (u : ℂ)) *
            Complex.exp (-Complex.I * (cubeSum 12 p : ℂ) * (u : ℂ)) =
            Complex.exp (Complex.I * ((η - cubeSum 12 p : ℝ) : ℂ) * (u : ℂ)) := by
          rw [← Complex.exp_add]; congr 1; push_cast; ring
        calc Complex.exp (Complex.I * (η : ℂ) * (u : ℂ)) *
              Complex.exp (-((c : ℂ)⁻¹) * (u : ℂ) ^ 2) *
              Complex.exp (-Complex.I * (cubeSum 12 p : ℂ) * (u : ℂ))
            = (Complex.exp (Complex.I * (η : ℂ) * (u : ℂ)) *
                Complex.exp (-Complex.I * (cubeSum 12 p : ℂ) * (u : ℂ))) *
              Complex.exp (-((c : ℂ)⁻¹) * (u : ℂ) ^ 2) := by ring
          _ = Complex.exp (Complex.I * ((η - cubeSum 12 p : ℝ) : ℂ) * (u : ℂ)) *
              Complex.exp (-((c : ℂ)⁻¹) * (u : ℂ) ^ 2) := by rw [hexp]
      rw [hrewrite]
      congr 1
      -- Swap integrals via `integral_integral_swap`!
      have hint_prod : Integrable
          (Function.uncurry (fun (u : ℝ) (p : CubeType 12) =>
            Complex.exp (Complex.I * ((η - cubeSum 12 p : ℝ) : ℂ) * (u : ℂ)) *
              Complex.exp (-((c : ℂ)⁻¹) * (u : ℂ) ^ 2)))
          (volume.prod (cubeMeasure 12)) := by
        have hmeas : Measurable (Function.uncurry (fun (u : ℝ) (p : CubeType 12) =>
            Complex.exp (Complex.I * ((η - cubeSum 12 p : ℝ) : ℂ) * (u : ℂ)) *
              Complex.exp (-((c : ℂ)⁻¹) * (u : ℂ) ^ 2))) := by
          have hs : Measurable (fun q : ℝ × CubeType 12 => cubeSum 12 q.2) :=
            (cubeSum_measurable 12).comp measurable_snd
          have h1 : Measurable (fun q : ℝ × CubeType 12 =>
              Complex.I * ((η - cubeSum 12 q.2 : ℝ) : ℂ) * (q.1 : ℂ)) :=
            (measurable_const.mul (Complex.continuous_ofReal.measurable.comp
              (measurable_const.sub hs))).mul (Complex.continuous_ofReal.measurable.comp measurable_fst)
          have h2 : Measurable (fun q : ℝ × CubeType 12 =>
              -((c : ℂ)⁻¹) * (q.1 : ℂ) ^ 2) :=
            measurable_const.mul ((Complex.continuous_ofReal.measurable.comp measurable_fst).pow_const 2)
          exact (Complex.continuous_exp.measurable.comp h1).mul (Complex.continuous_exp.measurable.comp h2)
        have hgauss_int : Integrable (fun u : ℝ => Real.exp (-(c⁻¹ * u ^ 2))) volume := by
          simpa [neg_mul] using integrable_exp_neg_mul_sq (inv_pos.mpr hc)
        have hprod_int : Integrable (fun q : ℝ × CubeType 12 => Real.exp (-(c⁻¹ * q.1 ^ 2)))
            (volume.prod (cubeMeasure 12)) := by
          have := hgauss_int.mul_prod (integrable_const (1 : ℝ) (μ := cubeMeasure 12))
          simpa using this
        refine hprod_int.mono' hmeas.aestronglyMeasurable (Filter.Eventually.of_forall (fun q => ?_))
        dsimp only [Function.uncurry]
        rw [norm_mul, Complex.norm_exp, Complex.norm_exp]
        have hre1 : (Complex.I * ((η - cubeSum 12 q.2 : ℝ) : ℂ) * (q.1 : ℂ)).re = 0 := by simp
        have hre2 : (-((c : ℂ)⁻¹) * (q.1 : ℂ) ^ 2).re = -(c⁻¹ * q.1 ^ 2) := by
          rw [← Complex.ofReal_inv, ← Complex.ofReal_neg, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
            Complex.ofReal_re]; ring
        rw [hre1, hre2, Real.exp_zero, one_mul]
      rw [integral_integral_swap hint_prod]
      refine integral_congr_ae (Filter.Eventually.of_forall (fun p => ?_))
      exact fourierIntegral_gaussian hre_pos ((η - cubeSum 12 p : ℝ) : ℂ)
    -- Limit 2: as `c → ∞`, the RHS tends to `0` since `|η - cubeSum 12 p| ≥ δ > 0` a.e.!
    have hlim2 :
        Tendsto (fun c : ℝ =>
          ∫ u : ℝ, Complex.exp (Complex.I * (η : ℂ) * (u : ℂ)) *
            Complex.exp (-((c : ℂ)⁻¹) * (u : ℂ) ^ 2) * (filterF u : ℂ))
          atTop (nhds 0) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      -- Bound `‖RHS(c)‖ ≤ Real.sqrt (Real.pi * c) * Real.exp (-(δ^2 / 4) * c) → 0` as `c → ∞`!
      have hdecay : Tendsto (fun c : ℝ =>
          Real.sqrt (Real.pi * c) * Real.exp (-(δ ^ 2 / 4) * c)) atTop (nhds 0) := by
        rw [Metric.tendsto_atTop]
        intro ε' hε'
        -- For `c ≥ 1`, `sqrt(π c) ≤ (π + 1) * c` and `exp((δ^2 / 4) * c) ≥ ((δ^2 / 8) * c)^2`!
        let A : ℝ := (Real.pi + 1) * (8 / δ ^ 2) ^ 2
        obtain ⟨C₀, hC₀⟩ := exists_nat_gt (A / ε')
        refine ⟨max (C₀ : ℝ) 1, fun c hc => ?_⟩
        have hc1 : 1 ≤ c := le_trans (le_max_right _ _) hc
        have hcp : 0 < c := lt_of_lt_of_le one_pos hc1
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
        have hsqrt : Real.sqrt (Real.pi * c) ≤ (Real.pi + 1) * c := by
          have h1 : Real.pi * c ≤ ((Real.pi + 1) * c) ^ 2 := by nlinarith [Real.pi_pos]
          calc Real.sqrt (Real.pi * c) ≤ Real.sqrt (((Real.pi + 1) * c) ^ 2) := Real.sqrt_le_sqrt h1
            _ = (Real.pi + 1) * c := Real.sqrt_sq (by positivity)
        have hexp_lb : (δ ^ 2 / 8 * c) ^ 2 ≤ Real.exp ((δ ^ 2 / 4) * c) := by
          have h1 : δ ^ 2 / 8 * c ≤ Real.exp (δ ^ 2 / 8 * c) := by
            linarith [Real.add_one_le_exp (δ ^ 2 / 8 * c)]
          have h2 := pow_le_pow_left₀ (by positivity) h1 2
          rw [← Real.exp_nat_mul] at h2
          convert h2 using 2; ring
        have hexp_ub : Real.exp (-(δ ^ 2 / 4) * c) ≤ (8 / δ ^ 2) ^ 2 / c ^ 2 := by
          rw [neg_mul, Real.exp_neg]
          have hinv := inv_anti₀ (by positivity : 0 < (δ ^ 2 / 8 * c) ^ 2) hexp_lb
          refine le_trans hinv (le_of_eq ?_)
          field_simp [ne_of_gt hδ, ne_of_gt hcp]
        have hle_Ac : Real.sqrt (Real.pi * c) * Real.exp (-(δ ^ 2 / 4) * c) ≤ A / c := by
          calc Real.sqrt (Real.pi * c) * Real.exp (-(δ ^ 2 / 4) * c)
              ≤ ((Real.pi + 1) * c) * ((8 / δ ^ 2) ^ 2 / c ^ 2) :=
                mul_le_mul hsqrt hexp_ub (le_of_lt (Real.exp_pos _)) (by positivity)
            _ = A / c := by dsimp [A]; field_simp [ne_of_gt hcp]
        have hc_gt : A / ε' < c := lt_of_lt_of_le hC₀ (le_trans (le_max_left _ _) hc)
        have hAc_lt : A / c < ε' := (div_lt_iff₀ hcp).mpr (by
          have := (div_lt_iff₀ hε').mp hc_gt; linarith)
        exact lt_of_le_of_lt hle_Ac hAc_lt
      -- Notice `(cubeMeasure 12 Set.univ).toReal = 2^12` so `(1/2)^12 * 2^12 = 1`!
      have hmeas_cube : ∀ n : ℕ, ((cubeMeasure n) Set.univ).toReal = 2 ^ n := by
        intro n
        induction n with
        | zero => simp [cubeMeasure, Measure.dirac_apply_of_mem (Set.mem_univ ())]
        | succ k ih =>
          dsimp only [cubeMeasure]
          have hpu : ((volume.restrict (Set.Icc (-1 : ℝ) 1)).prod (cubeMeasure k)) Set.univ =
              (volume.restrict (Set.Icc (-1 : ℝ) 1)) Set.univ * (cubeMeasure k) Set.univ := by
            rw [← Set.univ_prod_univ, Measure.prod_prod]
          rw [hpu, ENNReal.toReal_mul, ih]
          simp [Measure.restrict_apply_univ, Real.volume_Icc, pow_succ']
          ring
      obtain ⟨C₁, hC₁⟩ := Metric.tendsto_atTop.mp hdecay ε hε
      refine ⟨max C₁ 1, fun c hc => ?_⟩
      have hc1 : 1 ≤ c := le_trans (le_max_right _ _) hc
      have hcp : 0 < c := lt_of_lt_of_le one_pos hc1
      rw [dist_zero_right, hfub c hcp, norm_mul, norm_pow]
      have hhalf : ‖(1 / 2 : ℂ)‖ ^ 12 = (1 / 2 : ℝ) ^ 12 := by norm_num
      rw [hhalf]
      -- Bound integrand norm a.e. by `Real.sqrt (Real.pi * c) * Real.exp (-(δ^2 / 4) * c)`:
      have hae_bound : ∀ᵐ p ∂(cubeMeasure 12),
          ‖((Real.pi : ℂ) / ((c : ℂ)⁻¹)) ^ (1 / 2 : ℂ) *
            Complex.exp (-(((η - cubeSum 12 p : ℝ) : ℂ)) ^ 2 / (4 * ((c : ℂ)⁻¹)))‖ ≤
          Real.sqrt (Real.pi * c) * Real.exp (-(δ ^ 2 / 4) * c) := by
        filter_upwards [cubeSum_ae_abs_le 12] with p hp
        have hp' : |cubeSum 12 p| ≤ 12 := by simpa using hp
        have hgap : δ ≤ |η - cubeSum 12 p| := by
          have htri : |η| ≤ |η - cubeSum 12 p| + |cubeSum 12 p| := by
            simpa [sub_add_cancel] using abs_add_le (η - cubeSum 12 p) (cubeSum 12 p)
          dsimp [δ]; linarith
        have hsq : δ ^ 2 ≤ (η - cubeSum 12 p) ^ 2 := by
          have : δ ^ 2 ≤ |η - cubeSum 12 p| ^ 2 := pow_le_pow_left₀ (le_of_lt hδ) hgap 2
          rwa [sq_abs] at this
        rw [norm_mul, Complex.norm_exp]
        have hpref : ‖((Real.pi : ℂ) / ((c : ℂ)⁻¹)) ^ (1 / 2 : ℂ)‖ = Real.sqrt (Real.pi * c) := by
          rw [div_inv_eq_mul, ← Complex.ofReal_mul,
            Complex.norm_cpow_eq_rpow_re_of_pos (mul_pos Real.pi_pos hcp)]
          simp [Real.sqrt_eq_rpow]
        have hexp_re :
            (-(((η - cubeSum 12 p : ℝ) : ℂ)) ^ 2 / (4 * ((c : ℂ)⁻¹))).re =
            -((η - cubeSum 12 p) ^ 2 / 4) * c := by
          rw [← Complex.ofReal_pow, ← Complex.ofReal_neg, ← Complex.ofReal_inv,
            show (4 : ℂ) = ((4 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_mul, ← Complex.ofReal_div,
            Complex.ofReal_re]
          field_simp [ne_of_gt hcp]
        rw [hpref, hexp_re]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Real.sqrt_nonneg _)
        nlinarith
      have hnorm_int :
          ‖∫ p,
            ((Real.pi : ℂ) / ((c : ℂ)⁻¹)) ^ (1 / 2 : ℂ) *
              Complex.exp (-(((η - cubeSum 12 p : ℝ) : ℂ)) ^ 2 / (4 * ((c : ℂ)⁻¹)))
            ∂(cubeMeasure 12)‖ ≤
          ((cubeMeasure 12) Set.univ).toReal *
            (Real.sqrt (Real.pi * c) * Real.exp (-(δ ^ 2 / 4) * c)) := by
        simpa [Measure.real, mul_comm] using norm_integral_le_of_norm_le_const hae_bound
      have h0 := hC₁ c (le_trans (le_max_left _ _) hc)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h0
      have htot : (1 / 2 : ℝ) ^ 12 * (((cubeMeasure 12) Set.univ).toReal *
          (Real.sqrt (Real.pi * c) * Real.exp (-(δ ^ 2 / 4) * c))) =
          Real.sqrt (Real.pi * c) * Real.exp (-(δ ^ 2 / 4) * c) := by
        rw [hmeas_cube 12]; ring
      calc (1 / 2 : ℝ) ^ 12 *
            ‖∫ p,
              ((Real.pi : ℂ) / ((c : ℂ)⁻¹)) ^ (1 / 2 : ℂ) *
                Complex.exp (-(((η - cubeSum 12 p : ℝ) : ℂ)) ^ 2 / (4 * ((c : ℂ)⁻¹)))
              ∂(cubeMeasure 12)‖
          ≤ (1 / 2 : ℝ) ^ 12 * (((cubeMeasure 12) Set.univ).toReal *
              (Real.sqrt (Real.pi * c) * Real.exp (-(δ ^ 2 / 4) * c))) :=
            mul_le_mul_of_nonneg_left hnorm_int (by positivity)
        _ = Real.sqrt (Real.pi * c) * Real.exp (-(δ ^ 2 / 4) * c) := htot
        _ < ε := h0
    exact tendsto_nhds_unique hlim1 hlim2
  -- Step 2: Extend from `12 < |ξ|` to `12 ≤ |ξ|` by continuity of the Fourier integral!
  rcases lt_or_eq_of_le hξ with hlt | heq
  · exact hstrict ξ hlt
  · let F : ℝ → ℂ := fun η => ∫ u : ℝ, Complex.exp (Complex.I * (η : ℂ) * (u : ℂ)) * (filterF u : ℂ)
    have hcont : Continuous F := by
      refine continuous_of_dominated (bound := filterF) ?_ ?_ filterF_integrable ?_
      · intro η; exact Continuous.aestronglyMeasurable (by have := filterF_continuous; fun_prop)
      · intro η; refine Filter.Eventually.of_forall (fun u => ?_)
        rw [norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_of_nonneg (filterF_nonneg u)]
        simp
      · refine Filter.Eventually.of_forall (fun u => ?_)
        fun_prop
    -- Approach `ξ` via `seq n = ξ * (1 + 1 / (n + 1))`, which satisfies `|seq n| > 12`!
    let seq : ℕ → ℝ := fun n => ξ * (1 + 1 / ((n : ℝ) + 1))
    have hseq_tendsto : Tendsto seq atTop (nhds ξ) := by
      have h0 : Tendsto (fun n : ℕ => (1 : ℝ) + 1 / ((n : ℝ) + 1)) atTop (nhds (1 + 0)) :=
        tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
      rw [add_zero] at h0
      simpa [seq] using h0.const_mul ξ
    have hF_seq : ∀ n : ℕ, F (seq n) = 0 := by
      intro n
      apply hstrict (seq n)
      dsimp only [seq]
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 + 1 / ((n : ℝ) + 1)), ← heq]
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
    have hlim : Tendsto (fun n => F (seq n)) atTop (nhds (F ξ)) :=
      hcont.continuousAt.tendsto.comp hseq_tendsto
    simp_rw [hF_seq] at hlim
    exact tendsto_nhds_unique hlim tendsto_const_nhds

/-- **Compact Fourier support of `filterW h`:** for `|ω| ≥ h / 2`,
`∫ exp(i ω t) w(t) dt = 0`. -/
theorem filterW_fourier_zero_of_abs_ge {h ω : ℝ} (hh : 0 < h) (hω : h / 2 ≤ |ω|) :
    ∫ t : ℝ, Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) * (filterW h t : ℂ) = 0 := by
  let a : ℝ := h / 24
  have ha_pos : 0 < a := by dsimp [a]; positivity
  have ha_ne : a ≠ 0 := ne_of_gt ha_pos
  unfold filterW
  have hrewrite :
      (fun t : ℝ => Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) *
        (((h / 24) * filterF ((h / 24) * t) / filterNorm : ℝ) : ℂ)) =
      (fun t : ℝ => ((a / filterNorm : ℝ) : ℂ) *
        (Complex.exp (Complex.I * ((ω / a : ℝ) : ℂ) * ((a * t : ℝ) : ℂ)) * (filterF (a * t) : ℂ))) := by
    funext t
    have h1 : Complex.I * (ω : ℂ) * (t : ℂ) = Complex.I * ((ω / a : ℝ) : ℂ) * ((a * t : ℝ) : ℂ) := by
      push_cast; field_simp [Complex.ofReal_ne_zero.mpr ha_ne]
    rw [h1]
    change Complex.exp _ * (((a * filterF (a * t) / filterNorm : ℝ) : ℂ)) = _
    push_cast
    ring
  rw [hrewrite, integral_const_mul,
    Measure.integral_comp_mul_left
      (fun u : ℝ => Complex.exp (Complex.I * ((ω / a : ℝ) : ℂ) * (u : ℂ)) * (filterF u : ℂ)) a]
  have hξ : 12 ≤ |ω / a| := by
    rw [abs_div, abs_of_pos ha_pos, le_div_iff₀ ha_pos]
    dsimp [a]; linarith
  rw [filterF_fourier_zero_of_abs_ge hξ]
  simp

/-! ### Part 5: Scalar integration by parts (backing Eq. (8) `F_s(A) = A + i [D_s(A), H_s]`) -/

/-- `filterPrimW h` is integrable on `ℝ` (immediate corollary of `filter_moment_bound` at `J = 0`). -/
theorem filterPrimW_integrable {h : ℝ} (hh : 0 < h) : Integrable (filterPrimW h) := by
  have h0 := (filter_moment_bound hh (le_refl 0)).2.1
  have habs : Integrable (fun t : ℝ => |filterPrimW h t|) := by simpa using h0
  exact habs.mono' (filterPrimW_aestronglyMeasurable hh) (Filter.Eventually.of_forall (fun _ => le_rfl))

/-- **Scalar integration-by-parts identity for `(filterW h, filterPrimW h)`:**
for every `h > 0` and every real frequency `ω : ℝ`,
`∫ exp(i ω t) w(t) dt = 1 - i ω ∫ exp(i ω t) W(t) dt`.
In any eigenbasis of a Hermitian matrix `H_s`, applying this entrywise at `ω = λ_i - λ_j`
gives Equation (8): `F_s(A) = A + i [D_s(A), H_s]`. -/
theorem filter_ibp_exp {h : ℝ} (hh : 0 < h) (ω : ℝ) :
    ∫ t : ℝ, Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) * (filterW h t : ℂ) =
      1 - Complex.I * (ω : ℂ) *
        ∫ t : ℝ, Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) * (filterPrimW h t : ℂ) := by
  let g : ℝ → ℂ := fun t => Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) * (filterPrimW h t : ℂ)
  let dg : ℝ → ℂ := fun t =>
    Complex.I * (ω : ℂ) * g t + Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) * (filterW h t : ℂ)
  have hW_c_int : Integrable (fun t : ℝ => Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) * (filterW h t : ℂ)) := by
    refine (filterW_integrable hh).mono' (Continuous.aestronglyMeasurable (by have := filterW_continuous h; fun_prop))
      (Filter.Eventually.of_forall (fun t => ?_))
    rw [norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_of_nonneg (filterW_nonneg hh t)]
    simp
  have hPrim_c_int : Integrable g := by
    refine (filterPrimW_integrable hh).norm.mono'
      ((Continuous.aestronglyMeasurable (by fun_prop)).mul
        (Complex.continuous_ofReal.comp_aestronglyMeasurable (filterPrimW_aestronglyMeasurable hh)))
      (Filter.Eventually.of_forall (fun t => ?_))
    rw [norm_mul, Complex.norm_exp, Complex.norm_real]
    simp
  have hdg_int : Integrable dg := (hPrim_c_int.const_mul _).add hW_c_int
  have hderiv : ∀ t : ℝ, t ≠ 0 → HasDerivAt g (dg t) t := by
    intro t ht
    have h1 : HasDerivAt (fun x : ℝ => Complex.exp (Complex.I * (ω : ℂ) * (x : ℂ)))
        (Complex.I * (ω : ℂ) * Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ))) t := by
      have ha : HasDerivAt (fun x : ℝ => Complex.I * (ω : ℂ) * (x : ℂ)) (Complex.I * (ω : ℂ)) t := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (Complex.I * (ω : ℂ))
      simpa [mul_comm] using ha.cexp
    have h2 : HasDerivAt (fun x : ℝ => (filterPrimW h x : ℂ)) (filterW h t : ℂ) t :=
      (filterPrimW_hasDerivAt hh ht).ofReal_comp
    convert h1.mul h2 using 1
    dsimp [dg, g]; ring
  have hg_atTop : Tendsto g atTop (nhds 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨R, hR⟩ := Metric.tendsto_atTop.mp (filterPrimW_tendsto_zero_atTop hh) ε hε
    refine ⟨R, fun t ht => ?_⟩
    rw [dist_zero_right, norm_mul, Complex.norm_exp, Complex.norm_real]
    have h0 := hR t ht
    rw [Real.dist_eq, sub_zero] at h0
    simpa using h0
  have hg_atBot : Tendsto g atBot (nhds 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have h0 := (Metric.tendsto_nhds.mp (filterPrimW_tendsto_zero_atBot hh)) ε hε
    filter_upwards [h0] with t ht
    rw [dist_zero_right, norm_mul, Complex.norm_exp, Complex.norm_real]
    rw [Real.dist_eq, sub_zero] at ht
    simpa using ht
  have hg_right : Tendsto g (𝓝[>] 0) (nhds (-1 / 2 : ℂ)) := by
    have h1 : Tendsto (fun t : ℝ => Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ))) (𝓝[>] 0) (nhds 1) := by
      have hc : Continuous (fun t : ℝ => Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ))) := by fun_prop
      simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    have h2 : Tendsto (fun t : ℝ => (filterPrimW h t : ℂ)) (𝓝[>] 0) (nhds ((-1 / 2 : ℝ) : ℂ)) :=
      (Complex.continuous_ofReal.continuousAt (x := (-1 / 2 : ℝ))).tendsto.comp (filterPrimW_tendsto_zero_right hh)
    simpa using h1.mul h2
  have hg_left : Tendsto g (𝓝[<] 0) (nhds (1 / 2 : ℂ)) := by
    have h1 : Tendsto (fun t : ℝ => Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ))) (𝓝[<] 0) (nhds 1) := by
      have hc : Continuous (fun t : ℝ => Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ))) := by fun_prop
      simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    have h2 : Tendsto (fun t : ℝ => (filterPrimW h t : ℂ)) (𝓝[<] 0) (nhds ((1 / 2 : ℝ) : ℂ)) :=
      (Complex.continuous_ofReal.continuousAt (x := (1 / 2 : ℝ))).tendsto.comp (filterPrimW_tendsto_zero_left hh)
    simpa using h1.mul h2
  -- Evaluate `∫ t in Set.Ioi 0, dg t = 1 / 2`:
  have hIoi : ∫ t in Set.Ioi (0 : ℝ), dg t = 1 / 2 := by
    -- For every `ε > 0`, `∫ t in Set.Ioi ε, dg t = 0 - g ε`:
    have hfrom_eps : ∀ ε : ℝ, 0 < ε → ∫ t in Set.Ioi ε, dg t = -g ε := by
      intro ε hε
      have h0 := integral_Ioi_of_hasDerivAt_of_tendsto'
        (fun x hx => hderiv x (ne_of_gt (lt_of_lt_of_le hε hx)))
        hdg_int.integrableOn hg_atTop
      simpa using h0
    -- Take `ε → 0⁺`:
    have hlimL : Tendsto (fun ε : ℝ => ∫ t in Set.Ioi ε, dg t) (𝓝[>] 0)
        (nhds (∫ t in Set.Ioi (0 : ℝ), dg t)) := by
      have h0 : Tendsto (fun ε : ℝ => ∫ t : ℝ, (Set.Ioi ε).indicator dg t) (𝓝[>] 0)
          (nhds (∫ t : ℝ, (Set.Ioi (0 : ℝ)).indicator dg t)) := by
        refine tendsto_integral_filter_of_dominated_convergence (fun t => ‖dg t‖) ?_ ?_ hdg_int.norm ?_
        · exact Filter.Eventually.of_forall (fun ε => hdg_int.aestronglyMeasurable.indicator measurableSet_Ioi)
        · exact Filter.Eventually.of_forall (fun ε => Filter.Eventually.of_forall (fun t => by
            rw [Set.indicator_apply]; split_ifs <;> simp))
        · have hae : ∀ᵐ t : ℝ ∂volume, t ≠ (0 : ℝ) := by rw [ae_iff]; simp
          filter_upwards [hae] with t ht
          rcases lt_or_gt_of_ne ht with hlt | hgt
          · refine tendsto_const_nhds.congr' ?_
            filter_upwards [self_mem_nhdsWithin] with ε hε
            have h1 : t ∉ Set.Ioi ε := by simp [Set.mem_Ioi]; linarith [Set.mem_Ioi.mp hε]
            have h2 : t ∉ Set.Ioi (0 : ℝ) := by simp [Set.mem_Ioi]; linarith
            simp [Set.indicator, h1, h2]
          · refine tendsto_const_nhds.congr' ?_
            filter_upwards [nhdsWithin_le_nhds (eventually_lt_nhds hgt)] with ε hε
            simp [Set.indicator, Set.mem_Ioi, hε, hgt]
      refine h0.congr' (Filter.Eventually.of_forall (fun ε => integral_indicator measurableSet_Ioi))
        |>.trans (by rw [integral_indicator measurableSet_Ioi])
    have hlimR : Tendsto (fun ε : ℝ => ∫ t in Set.Ioi ε, dg t) (𝓝[>] 0) (nhds (1 / 2 : ℂ)) := by
      have hneg : Tendsto (fun ε : ℝ => -g ε) (𝓝[>] 0) (nhds (1 / 2 : ℂ)) := by
        have := hg_right.neg; convert this using 1; ring
      refine hneg.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ε hε
      exact (hfrom_eps ε (Set.mem_Ioi.mp hε)).symm
    exact tendsto_nhds_unique hlimL hlimR
  -- Evaluate `∫ t in Set.Iic 0, dg t = 1 / 2`:
  have hIic : ∫ t in Set.Iic (0 : ℝ), dg t = 1 / 2 := by
    have hto_eps : ∀ ε : ℝ, ε < 0 → ∫ t in Set.Iic ε, dg t = g ε := by
      intro ε hε
      have h0 := integral_Iic_of_hasDerivAt_of_tendsto'
        (fun x hx => hderiv x (ne_of_lt (lt_of_le_of_lt hx hε)))
        hdg_int.integrableOn hg_atBot
      simpa using h0
    have hlimL : Tendsto (fun ε : ℝ => ∫ t in Set.Iic ε, dg t) (𝓝[<] 0)
        (nhds (∫ t in Set.Iic (0 : ℝ), dg t)) := by
      have h0 : Tendsto (fun ε : ℝ => ∫ t : ℝ, (Set.Iic ε).indicator dg t) (𝓝[<] 0)
          (nhds (∫ t : ℝ, (Set.Iic (0 : ℝ)).indicator dg t)) := by
        refine tendsto_integral_filter_of_dominated_convergence (fun t => ‖dg t‖) ?_ ?_ hdg_int.norm ?_
        · exact Filter.Eventually.of_forall (fun ε => hdg_int.aestronglyMeasurable.indicator measurableSet_Iic)
        · exact Filter.Eventually.of_forall (fun ε => Filter.Eventually.of_forall (fun t => by
            rw [Set.indicator_apply]; split_ifs <;> simp))
        · have hae : ∀ᵐ t : ℝ ∂volume, t ≠ (0 : ℝ) := by rw [ae_iff]; simp
          filter_upwards [hae] with t ht
          rcases lt_or_gt_of_ne ht with hlt | hgt
          · refine tendsto_const_nhds.congr' ?_
            filter_upwards [nhdsWithin_le_nhds (eventually_gt_nhds hlt)] with ε hε
            have h1 : t ∈ Set.Iic ε := le_of_lt hε
            have h2 : t ∈ Set.Iic (0 : ℝ) := le_of_lt hlt
            simp [Set.indicator, h1, h2]
          · refine tendsto_const_nhds.congr' ?_
            filter_upwards [self_mem_nhdsWithin] with ε hε
            have h1 : t ∉ Set.Iic ε := by simp [Set.mem_Iic]; linarith [Set.mem_Iio.mp hε]
            have h2 : t ∉ Set.Iic (0 : ℝ) := by simp [Set.mem_Iic]; linarith
            simp [Set.indicator, h1, h2]
      refine h0.congr' (Filter.Eventually.of_forall (fun ε => integral_indicator measurableSet_Iic))
        |>.trans (by rw [integral_indicator measurableSet_Iic])
    have hlimR : Tendsto (fun ε : ℝ => ∫ t in Set.Iic ε, dg t) (𝓝[<] 0) (nhds (1 / 2 : ℂ)) := by
      refine hg_left.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ε hε
      exact (hto_eps ε (Set.mem_Iio.mp hε)).symm
    exact tendsto_nhds_unique hlimL hlimR
  -- Sum the two halves: `∫ dg = 1/2 + 1/2 = 1`:
  have hall : ∫ t : ℝ, dg t = 1 := by
    have hsplit : (∫ t in Set.Iic (0 : ℝ), dg t) + (∫ t in Set.Ioi (0 : ℝ), dg t) = ∫ t : ℝ, dg t := by
      rw [← setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
        hdg_int.integrableOn hdg_int.integrableOn, Set.Iic_union_Ioi, setIntegral_univ]
    rw [← hsplit, hIic, hIoi]; ring
  have hsum : ∫ t : ℝ, dg t =
      Complex.I * (ω : ℂ) * (∫ t : ℝ, g t) +
      ∫ t : ℝ, Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) * (filterW h t : ℂ) := by
    dsimp only [dg]
    rw [integral_add (hPrim_c_int.const_mul _) hW_c_int, integral_const_mul]
  rw [hsum] at hall
  exact eq_sub_of_add_eq' hall

end UniqueGroundState1DSpectralGap


