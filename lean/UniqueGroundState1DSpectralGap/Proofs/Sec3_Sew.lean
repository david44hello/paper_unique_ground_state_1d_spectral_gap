-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import UniqueGroundState1DSpectralGap.Defs.CitedInputs
public import UniqueGroundState1DSpectralGap.Proofs.Eq14_Compactness
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Topology.MetricSpace.HausdorffDistance

@[expose] public section

namespace UniqueGroundState1DSpectralGap

open scoped BigOperators
open Filter Topology

/-! ## Section 3: Direct split from Ukai Theorem 3.1 and uniform twisted-ring convergence

Contains the paper's own Section 3 deductions:
1. Fekete's subadditivity theorem: for nonnegative subadditive `S : ℕ → ℝ` (`S 0 = 0`),
   `S n / n` converges to `inf_{k ≥ 1} S k / k`, whence `(4 S w - 2 S (2 w)) / w → 0`.
2. Direct split contradiction from Ukai (`arXiv:2407.12324v1` Thm. 3.1): excludes `p_N → 0`
   along any subsequence and establishes `∃ c₀ > 0, ∀ᶠ N, c₀ ≤ intervalOverlap ω N` and
   non-disjointness `2 √(1 - intervalOverlap ω N) < 2` (avoiding Ukai's later entropy estimate).
3. Compact-uniform convergence of 1-Lipschitz spectral distance functions from two-sided
   spectral inclusions (`0 ∈ S_n, 0 ∈ S`).
4. Proofs of Theorem 3.1 (positive-gap and zero-gap cases). -/

/-- Auxiliary subadditive multiple bound: `S (q * k) ≤ q * S k`. -/
private theorem subadditive_mul_le {S : ℕ → ℝ} (h0 : S 0 = 0)
    (hsub : ∀ a b, S (a + b) ≤ S a + S b) (k q : ℕ) :
    S (q * k) ≤ (q : ℝ) * S k := by
  induction q with
  | zero => simp [h0]
  | succ q ih =>
    rw [Nat.succ_mul, Nat.cast_succ, add_mul, one_mul]
    linarith [hsub (q * k) k, ih]

/-- Fekete's subadditivity lemma: for any nonnegative subadditive sequence `S : ℕ → ℝ`
with `S 0 = 0`, the ratio `S n / n` converges to `L = sInf { S k / k | 1 ≤ k }`. -/
theorem fekete_subadditive_tendsto {S : ℕ → ℝ} (hnonneg : ∀ j, 0 ≤ S j)
    (h0 : S 0 = 0) (hsub : ∀ a b, S (a + b) ≤ S a + S b) :
    ∃ L : ℝ, Tendsto (fun n : ℕ => S n / (n : ℝ)) atTop (nhds L) := by
  let A : Set ℝ := { x : ℝ | ∃ k : ℕ, 1 ≤ k ∧ x = S k / (k : ℝ) }
  have hAne : A.Nonempty := ⟨S 1 / ((1 : ℕ) : ℝ), 1, le_rfl, rfl⟩
  have hAbdd : BddBelow A := ⟨0, fun x ⟨k, hk, hx⟩ => by
    rw [hx]; exact div_nonneg (hnonneg k) (Nat.cast_nonneg k)⟩
  let L : ℝ := sInf A
  refine ⟨L, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hlt : L < L + ε / 2 := by linarith
  obtain ⟨y, ⟨k, hk, rfl⟩, hy_lt⟩ := exists_lt_of_csInf_lt hAne hlt
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hk)
  -- Bound the remainder values `S r` for `0 ≤ r < k` by `M_rem`.
  let M_rem : ℝ := (Finset.range k).sup' (Finset.nonempty_range_iff.mpr (Nat.ne_of_gt hk)) S
  have hM_nonneg : 0 ≤ M_rem :=
    le_trans (hnonneg 0) (Finset.le_sup' S (Finset.mem_range.mpr hk))
  have hrem_le : ∀ r < k, S r ≤ M_rem := fun r hr =>
    Finset.le_sup' S (Finset.mem_range.mpr hr)
  -- Pick `N₀ ≥ 1` large enough that `M_rem / N₀ < ε / 2`.
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (M_rem / (ε / 2))
  refine ⟨max 1 N₀, fun n hn => ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_left 1 N₀) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hn1)
  have hL_le : L ≤ S n / (n : ℝ) := csInf_le hAbdd ⟨n, hn1, rfl⟩
  -- Euclidean division `n = q * k + r` with `r < k`.
  let q := n / k
  let r := n % k
  have hdiv : q * k + r = n := by
    dsimp only [q, r]
    rw [mul_comm]
    exact Nat.div_add_mod n k
  have hr_lt : r < k := Nat.mod_lt n (Nat.lt_of_lt_of_le Nat.zero_lt_one hk)
  have hSn_le : S n ≤ (q : ℝ) * S k + M_rem := by
    rw [← hdiv]
    exact le_trans (hsub (q * k) r) (add_le_add (subadditive_mul_le h0 hsub k q) (hrem_le r hr_lt))
  have hqk_le_n : ((q : ℝ) * (k : ℝ)) ≤ (n : ℝ) := by
    have : q * k ≤ n := by omega
    exact_mod_cast this
  have hupper : S n / (n : ℝ) ≤ S k / (k : ℝ) + M_rem / (n : ℝ) := by
    have hqSk : (q : ℝ) * S k / (n : ℝ) ≤ S k / (k : ℝ) := by
      rw [div_le_div_iff₀ hn_pos hk_pos]
      calc
        (q : ℝ) * S k * (k : ℝ) = ((q : ℝ) * (k : ℝ)) * S k := by ring
        _ ≤ (n : ℝ) * S k := mul_le_mul_of_nonneg_right hqk_le_n (hnonneg k)
        _ = S k * (n : ℝ) := by ring
    calc
      S n / (n : ℝ) ≤ ((q : ℝ) * S k + M_rem) / (n : ℝ) :=
        div_le_div_of_nonneg_right hSn_le (le_of_lt hn_pos)
      _ = (q : ℝ) * S k / (n : ℝ) + M_rem / (n : ℝ) := add_div _ _ _
      _ ≤ S k / (k : ℝ) + M_rem / (n : ℝ) := by linarith [hqSk]
  have hM_small : M_rem / (n : ℝ) < ε / 2 := by
    have hn_gt : M_rem / (ε / 2) < (n : ℝ) :=
      lt_of_lt_of_le hN₀ (Nat.cast_le.mpr (le_trans (le_max_right 1 N₀) hn))
    exact (div_lt_iff₀ hn_pos).mpr (by
      have := (div_lt_iff₀ (half_pos hε)).mp hn_gt
      linarith)
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hL_le)]
  linarith

/-- Consequence of Fekete's lemma used in Section 3: `(4 S w - 2 S (2 w)) / w → 0`. -/
theorem subadditive_four_minus_two_little_o {S : ℕ → ℝ} (hnonneg : ∀ j, 0 ≤ S j)
    (h0 : S 0 = 0) (hsub : ∀ a b, S (a + b) ≤ S a + S b) :
    Tendsto (fun w : ℕ => (4 * S w - 2 * S (2 * w)) / (w : ℝ)) atTop (nhds 0) := by
  obtain ⟨L, hL⟩ := fekete_subadditive_tendsto hnonneg h0 hsub
  have h2L : Tendsto (fun w : ℕ => S (2 * w) / ((2 * w : ℕ) : ℝ)) atTop (nhds L) :=
    hL.comp (tendsto_atTop_mono (fun w => by omega : ∀ w, w ≤ 2 * w) tendsto_id)
  have hcomb : Tendsto (fun w : ℕ =>
      4 * (S w / (w : ℝ)) - 4 * (S (2 * w) / ((2 * w : ℕ) : ℝ))) atTop (nhds (4 * L - 4 * L)) :=
    (hL.const_mul 4).sub (h2L.const_mul 4)
  rw [sub_self] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with w hw
  have hw0 : (w : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  push_cast
  field_simp [hw0]
  ring

/-- Elementary binary entropy lower bound: `x log x + (1 - x) log(1 - x) ≥ -log 2` for `x ∈ (0, 1)`. -/
private theorem binary_entropy_lower {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    -Real.log 2 ≤ x * Real.log x + (1 - x) * Real.log (1 - x) := by
  have h1x : 0 < 1 - x := sub_pos.mpr hx1
  have h1 : Real.log (1 / (2 * x)) ≤ 1 / (2 * x) - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  have h2 : Real.log (1 / (2 * (1 - x))) ≤ 1 / (2 * (1 - x)) - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  have hm1 : x * Real.log (1 / (2 * x)) ≤ 1 / 2 - x := by
    have := mul_le_mul_of_nonneg_left h1 (le_of_lt hx0)
    have hsimp : x * (1 / (2 * x) - 1) = 1 / 2 - x := by field_simp [ne_of_gt hx0]
    linarith
  have hm2 : (1 - x) * Real.log (1 / (2 * (1 - x))) ≤ 1 / 2 - (1 - x) := by
    have := mul_le_mul_of_nonneg_left h2 (le_of_lt h1x)
    have hsimp : (1 - x) * (1 / (2 * (1 - x)) - 1) = 1 / 2 - (1 - x) := by
      field_simp [ne_of_gt h1x]
    linarith
  have hlog1 : Real.log (1 / (2 * x)) = -Real.log 2 - Real.log x := by
    rw [one_div, Real.log_inv, Real.log_mul (by norm_num) (ne_of_gt hx0)]
    ring
  have hlog2 : Real.log (1 / (2 * (1 - x))) = -Real.log 2 - Real.log (1 - x) := by
    rw [one_div, Real.log_inv, Real.log_mul (by norm_num) (ne_of_gt h1x)]
    ring
  rw [hlog1] at hm1
  rw [hlog2] at hm2
  linarith

/-- **Section 3 Direct Split Argument (from Ukai `arXiv:2407.12324v1` Theorem 3.1):**
Derives `ωE ≥ 1/2`, `σE ≤ 16 ε`, and `(1/2) log(1 / (16 ε)) - log 2 ≤ 4 S_w - 2 S_{2w}`
from Ukai's effect bounds and binary relative-entropy data processing, then applies Fekete
subadditivity to exclude `intervalOverlap ω N → 0` and prove uniform non-disjointness
`2 √(1 - intervalOverlap ω N) < 2` (avoiding Ukai's separate later entropy estimate). -/
theorem direct_split_non_disjoint_of_ukai (spec : SpinChainSpec)
    (ukai : UkaiFactorizationInput spec)
    (ω : InfiniteLineState spec.d) (hω : IsGroundState spec ω)
    (huniq : HasUniqueGroundState spec) (hpos : 0 < bulkGap spec ω) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
      c₀ ≤ intervalOverlap ω N ∧ 2 * Real.sqrt (1 - intervalOverlap ω N) < 2 := by
  obtain ⟨C, c, hC, hc, hp_range, hS_nonneg, hS0, hS_sub, hUkai⟩ :=
    ukai.factorization ω hω huniq hpos
  -- Step 1: Prove by contradiction that `p_N = intervalOverlap ω N` is eventually bounded below.
  have hpos_liminf : ∃ c₀ : ℝ, 0 < c₀ ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀, c₀ ≤ intervalOverlap ω N := by
    by_contra hno
    push Not at hno
    have hinf : ∀ ε : ℝ, 0 < ε → ∀ N₀ : ℕ, ∃ N ≥ N₀, intervalOverlap ω N < ε := fun ε hε N₀ =>
      hno ε hε N₀
    have hFek := subadditive_four_minus_two_little_o hS_nonneg hS0 hS_sub
    have hFek_w : Tendsto (fun ℓ : ℕ =>
        (4 * blockEntropy ω (3 * ℓ + spec.r) - 2 * blockEntropy ω (2 * (3 * ℓ + spec.r))) /
          ((3 * ℓ + spec.r : ℕ) : ℝ)) atTop (nhds 0) :=
      hFek.comp (tendsto_atTop_mono (fun ℓ => by omega : ∀ ℓ, ℓ ≤ 3 * ℓ + spec.r) tendsto_id)
    have hc12 : 0 < c / 12 := by linarith
    obtain ⟨L₁, hL₁⟩ := (Metric.tendsto_atTop.mp hFek_w) (c / 12) hc12
    have hexp0 : Tendsto (fun ℓ : ℕ => C * Real.exp (-c * (ℓ : ℝ))) atTop (nhds 0) := by
      have h1 : Tendsto (fun ℓ : ℕ => -c * (ℓ : ℝ)) atTop atBot := by
        have hpos' : Tendsto (fun ℓ : ℕ => c * (ℓ : ℝ)) atTop atTop :=
          Tendsto.const_mul_atTop hc tendsto_natCast_atTop_atTop
        exact (tendsto_neg_atTop_atBot.comp hpos').congr (fun ℓ => by dsimp; ring)
      simpa using (Real.tendsto_exp_atBot.comp h1).const_mul C
    obtain ⟨L₂, hL₂⟩ := (Metric.tendsto_atTop.mp hexp0) (1 / 64) (by norm_num)
    let K_const : ℝ := (1 / 2) * Real.log (16 * C) + Real.log 2 + (c / 12) * (spec.r : ℝ)
    obtain ⟨L₃, hL₃⟩ := exists_nat_gt (K_const / (c / 4))
    let ℓ : ℕ := max L₁ (max L₂ (max L₃ 1))
    have hℓ1 : L₁ ≤ ℓ := le_max_left _ _
    have hℓ2 : L₂ ≤ ℓ := le_trans (le_max_left _ _) (le_max_right _ _)
    have hℓ3 : L₃ ≤ ℓ := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)
    have hℓ_pos : 1 ≤ ℓ := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)
    let ε := C * Real.exp (-c * (ℓ : ℝ))
    have hε_pos : 0 < ε := mul_pos hC (Real.exp_pos _)
    have hε_lt : ε < 1 / 64 := by
      have h0 := hL₂ ℓ hℓ2
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (le_of_lt hε_pos)] at h0
      exact h0
    -- Obtain Ukai's effect expectations `ωE, σE ∈ [0, 1]` (handling endpoints cleanly!) and derive
    -- `1/2 ≤ ωE`, `σE ≤ 16 * ε`, and `(1/2) * log(1 / (16 * ε)) - log 2 ≤ 4 S_w - 2 S_{2w}`!
    obtain ⟨ωE, σE, hωE_nn, hωE_le1, hσE_nn, hσE_le1, hωE_lb, hσE_ub, hno0, _hno1, hdp_raw⟩ :=
      hUkai ℓ hε_lt (hinf ε hε_pos)
    have hωE_ge : (1 / 2 : ℝ) ≤ ωE := by
      have hsq2 : Real.sqrt (2 * ε) < 1 / 5 := by
        rw [Real.sqrt_lt' (by norm_num : (0 : ℝ) < 1 / 5)]
        linarith
      have hlb34 : (3 / 4 : ℝ) ≤ Real.sqrt ωE := by linarith
      have hsq : (3 / 4 : ℝ) ^ 2 ≤ (Real.sqrt ωE) ^ 2 := by nlinarith
      rw [Real.sq_sqrt hωE_nn] at hsq
      linarith
    have hωE0 : 0 < ωE := by linarith
    have hσE_le : σE ≤ 16 * ε := by
      have hsqe_lt : Real.sqrt ε < 1 / 8 := by
        rw [Real.sqrt_lt' (by norm_num : (0 : ℝ) < 1 / 8)]
        linarith
      have hε_le_sq : ε ≤ Real.sqrt ε := by
        have h1 : Real.sqrt ε * Real.sqrt ε = ε := Real.mul_self_sqrt (le_of_lt hε_pos)
        nlinarith [Real.sqrt_nonneg ε]
      have hub4 : Real.sqrt σE ≤ 4 * Real.sqrt ε := by linarith
      have hsq : (Real.sqrt σE) ^ 2 ≤ (4 * Real.sqrt ε) ^ 2 := by
        nlinarith [Real.sqrt_nonneg σE, Real.sqrt_nonneg ε]
      rw [Real.sq_sqrt hσE_nn, mul_pow, Real.sq_sqrt (le_of_lt hε_pos)] at hsq
      linarith
    have hσE0 : 0 < σE := by
      rcases lt_or_eq_of_le hσE_nn with hpos' | heq0
      · exact hpos'
      · exact absurd heq0.symm (hno0 hωE0)
    have hσE1 : σE < 1 := by linarith
    have hdp_in := hdp_raw hσE0 hσE1
    have hlog_mono : Real.log (1 / (16 * ε)) ≤ Real.log (1 / σE) := by
      refine Real.log_le_log (by positivity) ?_
      exact one_div_le_one_div_of_le hσE0 hσE_le
    have hlog_pos : 0 ≤ Real.log (1 / (16 * ε)) := by
      refine Real.log_nonneg ?_
      rw [le_div_iff₀ (by positivity)]
      linarith
    have hterm1 : (1 / 2 : ℝ) * Real.log (1 / (16 * ε)) ≤ ωE * Real.log (1 / σE) := by
      calc
        (1 / 2 : ℝ) * Real.log (1 / (16 * ε)) ≤ ωE * Real.log (1 / (16 * ε)) :=
          mul_le_mul_of_nonneg_right hωE_ge hlog_pos
        _ ≤ ωE * Real.log (1 / σE) := mul_le_mul_of_nonneg_left hlog_mono (le_of_lt hωE0)
    have hdp : (1 / 2 : ℝ) * Real.log (1 / (16 * ε)) - Real.log 2 ≤
        4 * blockEntropy ω (3 * ℓ + spec.r) - 2 * blockEntropy ω (2 * (3 * ℓ + spec.r)) := by
      rcases lt_or_eq_of_le hωE_le1 with hωE1 | hωE_eq1
      · have hne0 : ωE ≠ 0 := ne_of_gt hωE0
        have hne1 : ωE ≠ 1 := ne_of_lt hωE1
        rw [if_neg hne0, if_neg hne1] at hdp_in
        have hsplit_log :
            ωE * Real.log (ωE / σE) + (1 - ωE) * Real.log ((1 - ωE) / (1 - σE)) =
              (ωE * Real.log ωE + (1 - ωE) * Real.log (1 - ωE)) +
                ωE * Real.log (1 / σE) + (1 - ωE) * Real.log (1 / (1 - σE)) := by
          rw [Real.log_div hne0 (ne_of_gt hσE0),
            Real.log_div (ne_of_gt (sub_pos.mpr hωE1)) (ne_of_gt (sub_pos.mpr hσE1)),
            one_div, Real.log_inv, one_div, Real.log_inv]
          ring
        have hbin := binary_entropy_lower hωE0 hωE1
        have hterm2_nn : 0 ≤ (1 - ωE) * Real.log (1 / (1 - σE)) := by
          refine mul_nonneg (le_of_lt (sub_pos.mpr hωE1)) (Real.log_nonneg ?_)
          rw [le_div_iff₀ (sub_pos.mpr hσE1)]
          linarith
        linarith
      · rw [hωE_eq1] at hdp_in hterm1
        simp only [one_ne_zero, ↓reduceIte, one_mul, add_zero] at hdp_in hterm1
        have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
        linarith
    -- Simplify `log(1 / (16 * ε)) = c * ℓ - log(16 * C)`:
    have hlog_eq : Real.log (1 / (16 * ε)) = c * (ℓ : ℝ) - Real.log (16 * C) := by
      have h16C : (16 * C) ≠ 0 := by positivity
      have hexp_ne : Real.exp (-c * (ℓ : ℝ)) ≠ 0 := ne_of_gt (Real.exp_pos _)
      rw [one_div, Real.log_inv]
      change -Real.log (16 * (C * Real.exp (-c * (ℓ : ℝ)))) = _
      rw [← mul_assoc, Real.log_mul h16C hexp_ne, Real.log_exp]
      ring
    rw [hlog_eq] at hdp
    have hw_pos : (0 : ℝ) < ((3 * ℓ + spec.r : ℕ) : ℝ) := by
      have : 0 < 3 * ℓ + spec.r := by omega
      exact_mod_cast this
    have hRHS_lt : (4 * blockEntropy ω (3 * ℓ + spec.r) - 2 * blockEntropy ω (2 * (3 * ℓ + spec.r))) /
        ((3 * ℓ + spec.r : ℕ) : ℝ) < c / 12 := by
      have h0 := hL₁ ℓ hℓ1
      rw [Real.dist_eq, sub_zero] at h0
      exact lt_of_le_of_lt (le_abs_self _) h0
    have hRHS_bound :
        4 * blockEntropy ω (3 * ℓ + spec.r) - 2 * blockEntropy ω (2 * (3 * ℓ + spec.r)) <
          (c / 12) * ((3 * ℓ + spec.r : ℕ) : ℝ) :=
      (div_lt_iff₀ hw_pos).mp hRHS_lt
    have hℓ_gt : K_const < (c / 4) * (ℓ : ℝ) := by
      have h1 : K_const / (c / 4) < (ℓ : ℝ) :=
        lt_of_lt_of_le hL₃ (Nat.cast_le.mpr hℓ3)
      have h2 := (div_lt_iff₀ (by linarith : (0 : ℝ) < c / 4)).mp h1
      linarith
    have hcast_w : ((3 * ℓ + spec.r : ℕ) : ℝ) = 3 * (ℓ : ℝ) + (spec.r : ℝ) := by
      push_cast; ring
    rw [hcast_w] at hRHS_bound
    dsimp only [K_const] at hℓ_gt
    linarith [hdp, hRHS_bound, hℓ_gt]
  -- Step 2: Deduce `2 * sqrt(1 - intervalOverlap ω N) < 2` from `0 < c₀ ≤ intervalOverlap ω N ≤ 1`.
  obtain ⟨c₀, hc₀, N₀, hN₀⟩ := hpos_liminf
  refine ⟨c₀, hc₀, N₀, fun N hN => ?_⟩
  have hlo := hN₀ N hN
  have hhi := (hp_range N).2
  refine ⟨hlo, ?_⟩
  have hlt1 : 1 - intervalOverlap ω N < 1 := by linarith
  have hsqrt_lt : Real.sqrt (1 - intervalOverlap ω N) < 1 := by
    rw [Real.sqrt_lt' one_pos]
    linarith
  linarith

/-- Compact-uniform convergence of 1-Lipschitz spectral distance functions from uniform
two-sided spectral inclusions on `[0, 2R + 1]`. -/
theorem compact_uniform_infDist_convergence
    {ι : Type*} (S : Set ℝ) (Sn : ℕ → ι → Set ℝ)
    (hS0 : 0 ∈ S) (_hS_nonneg : ∀ lam ∈ S, 0 ≤ lam)
    (hSn0 : ∀ n i, 0 ∈ Sn n i) (_hSn_nonneg : ∀ n i, ∀ lam ∈ Sn n i, 0 ≤ lam)
    (hUpper : ∀ R > 0, ∀ ε > 0, ∃ N₀, ∀ n ≥ N₀, ∀ i, ∀ lam ∈ Sn n i, lam ≤ R →
      Metric.infDist lam S < ε)
    (hLower : ∀ lam ∈ S, ∀ ε > 0, ∃ N₀, ∀ n ≥ N₀, ∀ i,
      Metric.infDist lam (Sn n i) < ε) :
    ∀ R > 0, ∀ ε > 0, ∃ N₀, ∀ n ≥ N₀, ∀ i, ∀ x ∈ Set.Icc (0 : ℝ) R,
      |Metric.infDist x (Sn n i) - Metric.infDist x S| < ε := by
  intro R hR ε hε
  have hS_ne : S.Nonempty := ⟨0, hS0⟩
  have hSn_ne : ∀ n i, (Sn n i).Nonempty := fun n i => ⟨0, hSn0 n i⟩
  -- Build a finite grid of `M + 1` points covering `[0, R]` with spacing `≤ ε / 4`.
  obtain ⟨M, hM⟩ := exists_nat_gt (4 * R / ε)
  have hM_pos : (0 : ℝ) < ((M + 1 : ℕ) : ℝ) := by positivity
  let grid : Fin (M + 2) → ℝ := fun k => R * (k.val : ℝ) / ((M + 1 : ℕ) : ℝ)
  have hgrid_step : R / ((M + 1 : ℕ) : ℝ) < ε / 4 := by
    have h1 : 4 * R / ε < ((M + 1 : ℕ) : ℝ) :=
      lt_of_lt_of_le hM (by exact_mod_cast Nat.le_succ M)
    have h2 : 4 * R < ((M + 1 : ℕ) : ℝ) * ε := (div_lt_iff₀ hε).mp h1
    rw [div_lt_iff₀ hM_pos]
    linarith
  -- For each grid point `k`, pick `s_k ∈ S` with `|grid k - s_k| < infDist (grid k) S + ε / 4`.
  have hgrid_witness : ∀ k : Fin (M + 2), ∃ s ∈ S, |grid k - s| < Metric.infDist (grid k) S + ε / 4 := by
    intro k
    have hlt := Metric.infDist_lt_iff hS_ne |>.mp
      (lt_add_of_pos_right (Metric.infDist (grid k) S) (by linarith : (0 : ℝ) < ε / 4))
    obtain ⟨s, hs, hds⟩ := hlt
    exact ⟨s, hs, by simpa [Real.dist_eq] using hds⟩
  choose s_grid hs_mem hs_dist using hgrid_witness
  -- Uniform threshold `N₁` so every `s_grid k` is within `ε / 4` of `Sn n i`.
  have hN1_ex : ∃ N₁, ∀ n ≥ N₁, ∀ i, ∀ k : Fin (M + 2),
      Metric.infDist (s_grid k) (Sn n i) < ε / 4 := by
    have h_each : ∀ k : Fin (M + 2), ∃ Nk, ∀ n ≥ Nk, ∀ i,
        Metric.infDist (s_grid k) (Sn n i) < ε / 4 :=
      fun k => hLower (s_grid k) (hs_mem k) (ε / 4) (by linarith)
    choose Nk hNk using h_each
    exact ⟨Finset.univ.sup Nk, fun n hn i k => hNk k n (le_trans (Finset.le_sup (Finset.mem_univ k)) hn) i⟩
  obtain ⟨N₁, hN1⟩ := hN1_ex
  -- Uniform threshold `N₂` for upper inclusion up to `2 * R + 1` with tolerance `ε / 2`.
  obtain ⟨N₂, hN₂⟩ := hUpper (2 * R + 1) (by linarith) (ε / 2) (half_pos hε)
  refine ⟨max N₁ N₂, fun n hn i x hx => ?_⟩
  have hn1 : N₁ ≤ n := le_trans (le_max_left _ _) hn
  have hn2 : N₂ ≤ n := le_trans (le_max_right _ _) hn
  -- Direction 1: `infDist x (Sn n i) < infDist x S + ε`.
  have hdir1 : Metric.infDist x (Sn n i) < Metric.infDist x S + ε := by
    -- Pick nearest grid index `k = ⌊x * (M + 1) / R⌋`.
    let kNat : ℕ := Nat.floor (x * ((M + 1 : ℕ) : ℝ) / R)
    have hk_le : kNat ≤ M + 1 := by
      have hle : x * ((M + 1 : ℕ) : ℝ) / R ≤ ((M + 1 : ℕ) : ℝ) := by
        rw [div_le_iff₀ hR]
        nlinarith [hx.2]
      exact Nat.floor_le_of_le hle
    let k : Fin (M + 2) := ⟨kNat, Nat.lt_succ_of_le hk_le⟩
    have hx_grid : |x - grid k| ≤ R / ((M + 1 : ℕ) : ℝ) := by
      have hnn : 0 ≤ x * ((M + 1 : ℕ) : ℝ) / R :=
        div_nonneg (mul_nonneg hx.1 (Nat.cast_nonneg _)) (le_of_lt hR)
      have hlo : (kNat : ℝ) ≤ x * ((M + 1 : ℕ) : ℝ) / R := Nat.floor_le hnn
      have hhi : x * ((M + 1 : ℕ) : ℝ) / R < (kNat : ℝ) + 1 := Nat.lt_floor_add_one _
      have h1 : grid k ≤ x := by
        dsimp only [grid, k]
        rw [div_le_iff₀ hM_pos]
        have := (le_div_iff₀ hR).mp hlo
        linarith
      have h2 : x - grid k ≤ R / ((M + 1 : ℕ) : ℝ) := by
        dsimp only [grid, k]
        have := (div_lt_iff₀ hR).mp hhi
        have h3 : x * ((M + 1 : ℕ) : ℝ) ≤ ((kNat : ℝ) + 1) * R := le_of_lt this
        have h4 : (x - R * (kNat : ℝ) / ((M + 1 : ℕ) : ℝ)) * ((M + 1 : ℕ) : ℝ) ≤ R := by
          have hne : ((M + 1 : ℕ) : ℝ) ≠ 0 := ne_of_gt hM_pos
          field_simp [hne]
          linarith
        exact (le_div_iff₀ hM_pos).mpr h4
      rw [abs_of_nonneg (sub_nonneg.mpr h1)]
      exact h2
    have hlip1 : Metric.infDist x (Sn n i) ≤ Metric.infDist (grid k) (Sn n i) + |x - grid k| := by
      simpa [Real.dist_eq] using Metric.infDist_le_infDist_add_dist (x := x) (y := grid k) (s := Sn n i)
    have hlip2 : Metric.infDist (grid k) S ≤ Metric.infDist x S + |x - grid k| := by
      simpa [Real.dist_eq, abs_sub_comm] using
        Metric.infDist_le_infDist_add_dist (x := grid k) (y := x) (s := S)
    have htri : Metric.infDist (grid k) (Sn n i) ≤
        Metric.infDist (s_grid k) (Sn n i) + |grid k - s_grid k| := by
      simpa [Real.dist_eq] using
        Metric.infDist_le_infDist_add_dist (x := grid k) (y := s_grid k) (s := Sn n i)
    have h1 := hN1 n hn1 i k
    have h2 := hs_dist k
    linarith
  -- Direction 2: `infDist x S < infDist x (Sn n i) + ε`.
  have hdir2 : Metric.infDist x S < Metric.infDist x (Sn n i) + ε := by
    have hle_R : Metric.infDist x (Sn n i) ≤ R := by
      calc
        Metric.infDist x (Sn n i) ≤ dist x 0 := Metric.infDist_le_dist_of_mem (hSn0 n i)
        _ = x := by rw [Real.dist_eq, sub_zero, abs_of_nonneg hx.1]
        _ ≤ R := hx.2
    let δ_pick : ℝ := min (ε / 2) 1
    have hδ_pos : 0 < δ_pick := lt_min (half_pos hε) one_pos
    obtain ⟨y, hy_mem, hy_dist⟩ :=
      (Metric.infDist_lt_iff (hSn_ne n i)).mp
        (lt_add_of_pos_right (Metric.infDist x (Sn n i)) hδ_pos)
    have hy_le : y ≤ 2 * R + 1 := by
      rw [Real.dist_eq] at hy_dist
      have := (abs_lt.mp hy_dist).1
      have : δ_pick ≤ 1 := min_le_right _ _
      linarith [hx.2]
    have hy_S : Metric.infDist y S < ε / 2 := hN₂ n hn2 i y hy_mem hy_le
    have htri : Metric.infDist x S ≤ Metric.infDist y S + dist x y :=
      Metric.infDist_le_infDist_add_dist
    have hδ_le : δ_pick ≤ ε / 2 := min_le_left _ _
    linarith
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

/-- Proof of **Theorem 3.1 (Positive-gap case)**: uniform twisted-ring spacing convergence,
eventual odd-ring simplicity, and compact-uniform spectral distance convergence, via the
direct Section 3 split argument from Ukai (`arXiv:2407.12324v1` Thm. 3.1). -/
theorem thm_3_1_twisted_ring_convergence_pos_proof (spec : SpinChainSpec)
    (ukai : UkaiFactorizationInput spec) (recon : ReconnectionBridgeInput spec)
    (ω : InfiniteLineState spec.d) (hω : IsGroundState spec ω)
    (huniq : HasUniqueGroundState spec) (hpos : 0 < bulkGap spec ω) :
    (∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ (n : ℕ) (hn : 1 ≤ n), N₀ ≤ n →
      ∀ g : OnSiteSymmetry spec, |ringGap spec n hn g - bulkGap spec ω| < ε) ∧
    (∃ K₀ : ℕ, ∀ k : ℕ, K₀ ≤ k → ∀ g : OnSiteSymmetry spec,
      0 < ringGap spec (2 * k + 1) (Nat.succ_le_succ (Nat.zero_le (2 * k))) g) ∧
    (∀ R : ℝ, 0 < R → ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ (n : ℕ) (hn : 1 ≤ n), N₀ ≤ n →
      ∀ g : OnSiteSymmetry spec, ∀ x ∈ Set.Icc (0 : ℝ) R,
        |Metric.infDist x (ringShiftedSpectrum spec n hn g) -
          Metric.infDist x (gnsSpectrum spec ω)| < ε) := by
  -- Step 1: Direct Section 3 split contradiction from Ukai Thm. 3.1.
  have hsplit := direct_split_non_disjoint_of_ukai spec ukai ω hω huniq hpos
  obtain ⟨c_shift, b_shift, hc_neg, hb_lo, hb_hi, hgram, hrev, hUpper, hLower, hS0, _hScl, hSnn⟩ :=
    recon.reconnection_estimates ω hω huniq hpos hsplit
  -- Step 2: `c_shift = -c_shift ⟹ c_shift = 0`.
  have hc0 : c_shift = 0 := by linarith
  -- Step 3: Uniform spacing convergence `γ_{n,g} → γ`.
  have hconv : ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ (n : ℕ) (hn : 1 ≤ n), N₀ ≤ n →
      ∀ g : OnSiteSymmetry spec, |ringGap spec n hn g - bulkGap spec ω| < ε := by
    intro ε hε
    obtain ⟨N₁, hN₁⟩ := hb_lo (ε / 3) (by linarith)
    obtain ⟨N₂, hN₂⟩ := hgram (ε / 3) (by linarith)
    obtain ⟨N₃, hN₃⟩ := hrev (ε / 2) (half_pos hε)
    refine ⟨max N₁ (max N₂ N₃), fun n hn hle g => ?_⟩
    have h1 := hN₁ n hn (le_trans (le_max_left _ _) hle) g
    have h2 := hN₂ n hn (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hle) g
    have h3 := hN₃ n hn (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hle) g
    rw [hc0, zero_sub] at h1
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  -- Step 4: Eventual simplicity on odd lengths `2k + 1`.
  have hodd : ∃ K₀ : ℕ, ∀ k : ℕ, K₀ ≤ k → ∀ g : OnSiteSymmetry spec,
      0 < ringGap spec (2 * k + 1) (Nat.succ_le_succ (Nat.zero_le (2 * k))) g := by
    obtain ⟨N₀, hN₀⟩ := hconv (bulkGap spec ω / 2) (half_pos hpos)
    refine ⟨N₀, fun k hk g => ?_⟩
    have hlt := hN₀ (2 * k + 1) (Nat.succ_le_succ (Nat.zero_le (2 * k))) (by omega) g
    have := (abs_lt.mp hlt).1
    linarith
  -- Step 5: Compact-uniform convergence of shifted spectral distance functions.
  have hdist : ∀ R : ℝ, 0 < R → ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ (n : ℕ) (hn : 1 ≤ n), N₀ ≤ n →
      ∀ g : OnSiteSymmetry spec, ∀ x ∈ Set.Icc (0 : ℝ) R,
        |Metric.infDist x (ringShiftedSpectrum spec n hn g) -
          Metric.infDist x (gnsSpectrum spec ω)| < ε := by
    let Sn : ℕ → OnSiteSymmetry spec → Set ℝ := fun n g =>
      if hn : 1 ≤ n then ringShiftedSpectrum spec n hn g else {0}
    have hSn0 : ∀ n g, 0 ∈ Sn n g := by
      intro n g
      dsimp only [Sn]
      split_ifs with hn
      · refine ⟨⟨Fintype.card (Fin n → Fin spec.d) - 1,
          Nat.sub_lt (Nat.lt_of_lt_of_le Nat.zero_lt_one (one_le_card_ringConfig spec n hn))
            Nat.zero_lt_one⟩, ?_⟩
        simp [ringGroundEnergy]
      · exact Set.mem_singleton 0
    have hSn_nn : ∀ n g, ∀ lam ∈ Sn n g, 0 ≤ lam := by
      intro n g lam hlam
      dsimp only [Sn] at hlam
      split_ifs at hlam with hn
      · obtain ⟨i, rfl⟩ := hlam
        have hle : i ≤ ⟨Fintype.card (Fin n → Fin spec.d) - 1,
            Nat.sub_lt (Nat.lt_of_lt_of_le Nat.zero_lt_one (one_le_card_ringConfig spec n hn))
              Nat.zero_lt_one⟩ := by
          have := i.isLt
          exact Nat.le_sub_one_of_lt this
        exact sub_nonneg.mpr
          ((ringHamiltonian_isHermitian spec n (Nat.lt_of_lt_of_le Nat.zero_lt_one hn) g).eigenvalues₀_antitone hle)
      · rw [Set.mem_singleton_iff.mp hlam]
    have hUp : ∀ R > 0, ∀ ε > 0, ∃ N₀, ∀ n ≥ N₀, ∀ g, ∀ lam ∈ Sn n g, lam ≤ R →
        Metric.infDist lam (gnsSpectrum spec ω) < ε := by
      intro R hR ε hε
      obtain ⟨N₀, hN₀⟩ := hUpper R hR ε hε
      refine ⟨max 1 N₀, fun n hn g lam hlam hle => ?_⟩
      have hn1 : 1 ≤ n := le_trans (le_max_left 1 N₀) hn
      have hlam' : lam ∈ ringShiftedSpectrum spec n hn1 g := by
        simpa [Sn, hn1] using hlam
      exact hN₀ n hn1 (le_trans (le_max_right 1 N₀) hn) g lam hlam' hle
    have hLo : ∀ lam ∈ gnsSpectrum spec ω, ∀ ε > 0, ∃ N₀, ∀ n ≥ N₀, ∀ g,
        Metric.infDist lam (Sn n g) < ε := by
      intro lam hlam ε hε
      obtain ⟨N₀, hN₀⟩ := hLower lam hlam ε hε
      refine ⟨max 1 N₀, fun n hn g => ?_⟩
      have hn1 : 1 ≤ n := le_trans (le_max_left 1 N₀) hn
      simpa [Sn, hn1] using hN₀ n hn1 (le_trans (le_max_right 1 N₀) hn) g
    have hcomp := compact_uniform_infDist_convergence (gnsSpectrum spec ω) Sn
      hS0 hSnn hSn0 hSn_nn hUp hLo
    intro R hR ε hε
    obtain ⟨N₀, hN₀⟩ := hcomp R hR ε hε
    refine ⟨max 1 N₀, fun n hn hle g x hx => ?_⟩
    have h0 := hN₀ n (le_trans (le_max_right 1 N₀) hle) g x hx
    simpa [Sn, hn] using h0
  exact ⟨hconv, hodd, hdist⟩

/-- Proof of **Theorem 3.1 (Zero-gap case)** — 100% UNCONDITIONAL (zero external inputs):
uniform convergence of twisted ring spacings to zero under unique gapless ground state,
proved directly from `Eq14_Compactness.zero_gap_variational_unconditional`. -/
theorem thm_3_1_twisted_ring_convergence_zero_proof (spec : SpinChainSpec)
    (ω : InfiniteLineState spec.d) (hω : IsGroundState spec ω)
    (huniq : HasUniqueGroundState spec) (hzero : bulkGap spec ω = 0) :
    ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ (n : ℕ) (hn : 1 ≤ n), N₀ ≤ n →
      ∀ g : OnSiteSymmetry spec, |ringGap spec n hn g| < ε :=
  zero_gap_variational_unconditional spec ω hω huniq hzero

end UniqueGroundState1DSpectralGap
