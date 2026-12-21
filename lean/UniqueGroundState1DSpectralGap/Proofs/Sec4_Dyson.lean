-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import UniqueGroundState1DSpectralGap.Proofs.Sec4_FilterOp

@[expose] public section

namespace UniqueGroundState1DSpectralGap

open scoped BigOperators Matrix ComplexOrder Matrix.Norms.L2Operator
open Filter Topology MeasureTheory

/-! ## Section 4 (Part 5): Dyson transport unitary `U_s`, ball telescoping & Equation (9)

Proves completely from first principles:
1. Global Peano–Baker / Dyson series solver `dysonUnitary K` for `U'_s = i U_s K(s)`, `U_0 = 1`,
   for any continuous Hermitian family `K : ℝ → Matrix ι ι ℂ` on `[0, 1]` (clamped outside `[0, 1]`):
   existence, `HasDerivAt` at every `s ∈ [0, 1]`, and unitarity `U_s * U_sᴴ = 1 ∧ U_sᴴ * U_s = 1`.
2. Reverse transport family `Y_t = (U (s - t))ᴴ * U s` obeying `Y_0 = 1`, `Y_s = U s`,
   `HasDerivAt Y (I • (K (s - t) * Y t)) t`.
3. Ball telescoping `E_r(x, A)` of `D_{s-t}(V_x)` on `ringBall P.L x r`, numerical series bound
   `4 * (1 + 2 * ∑_{r=1}^R (2r+1)^5 / r^7) ≤ 4000`, and **Equation (9)**:
   for `A_x(s) = U_s * F_s(V_x) * U_sᴴ`, `opNorm (A_x s) ≤ P.ε * flowConstB P.M h` and
   `∑ y, (1 + ringDist P.L x y)^3 * siteCommNorm P.D y (A_x s) ≤ 3 * P.ε * flowConstB P.M h`.
-/

/-! ### Part 1: Dyson / Peano–Baker series for `U'_s = i U_s K(s)`, `U_0 = 1` -/

/-- Clamp a real parameter to `[0, 1]` so `K (clamp01 s)` is continuous and bounded on all of `ℝ`. -/
def clamp01 (s : ℝ) : ℝ := max 0 (min 1 s)

theorem clamp01_mem_Icc (s : ℝ) : clamp01 s ∈ Set.Icc (0 : ℝ) 1 := by
  unfold clamp01
  exact ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

theorem clamp01_eq_self {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) : clamp01 s = s := by
  unfold clamp01
  rw [min_eq_right hs.2, max_eq_right hs.1]

theorem continuous_clamp01 : Continuous clamp01 :=
  continuous_const.max (continuous_const.min continuous_id)

/-- `n`-th iterated Dyson integral `T_0(s) = 1`, `T_{n+1}(s) = ∫_0^s I • (T_n(u) * K(u)) du`. -/
noncomputable def dysonTerm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : ℝ → Matrix ι ι ℂ) : ℕ → ℝ → Matrix ι ι ℂ
  | 0, _ => 1
  | n + 1, s => ∫ u in (0 : ℝ)..s, Complex.I • (dysonTerm K n u * K u)

/-- Dyson / Peano–Baker series `U(s) = ∑' n, dysonTerm K n s`. -/
noncomputable def dysonUnitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : ℝ → Matrix ι ι ℂ) (s : ℝ) : Matrix ι ι ℂ :=
  ∑' n : ℕ, dysonTerm K n s

theorem dysonTerm_zero_arg {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : ℝ → Matrix ι ι ℂ) (n : ℕ) :
    dysonTerm K (n + 1) 0 = 0 := by
  simp [dysonTerm]

theorem dysonTerm_props {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {K : ℝ → Matrix ι ι ℂ} (hK_cont : Continuous K)
    {M : ℝ} (hM : 0 ≤ M) (hK_bdd : ∀ s : ℝ, opNorm (K s) ≤ M) (n : ℕ) :
    Continuous (dysonTerm K n) ∧
    ∀ s : ℝ, opNorm (dysonTerm K n s) ≤ (M * |s|) ^ n / (Nat.factorial n : ℝ) := by
  induction n with
  | zero =>
    refine ⟨continuous_const, fun s => ?_⟩
    simp only [dysonTerm, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one]
    exact opNorm_unitary_le_one (by simp)
  | succ k ih =>
    rcases ih with ⟨hcont_k, hbdd_k⟩
    have hint_cont : Continuous (fun u : ℝ => Complex.I • (dysonTerm K k u * K u)) :=
      continuous_const.fun_smul (hcont_k.fun_mul hK_cont)
    have hcont_next : Continuous (dysonTerm K (k + 1)) := by
      exact intervalIntegral.continuous_primitive (fun a b => hint_cont.intervalIntegrable a b) 0
    refine ⟨hcont_next, fun s => ?_⟩
    unfold dysonTerm
    rw [← l2_norm_eq_opNorm]
    -- Bound on `[0, s]` or `[s, 0]` by `∫ u in 0..|s|, (M * u)^k / k! * M = (M * |s|)^(k+1) / (k+1)!`.
    have hnorm_pt : ∀ u : ℝ, ‖Complex.I • (dysonTerm K k u * K u)‖ ≤
        (M ^ (k + 1) / (Nat.factorial k : ℝ)) * |u| ^ k := by
      intro u
      rw [l2_norm_eq_opNorm, opNorm_smul, Complex.norm_I, one_mul]
      have h1 := opNorm_mul_le (dysonTerm K k u) (K u)
      have h2 := hbdd_k u
      have h3 := hK_bdd u
      calc opNorm (dysonTerm K k u * K u)
          ≤ opNorm (dysonTerm K k u) * opNorm (K u) := h1
        _ ≤ ((M * |u|) ^ k / (Nat.factorial k : ℝ)) * M :=
            mul_le_mul h2 h3 (opNorm_nonneg _) (by positivity)
        _ = (M ^ (k + 1) / (Nat.factorial k : ℝ)) * |u| ^ k := by
            rw [mul_pow, pow_succ]; ring
    have hpow_int : ∀ a : ℝ, 0 ≤ a →
        ∫ u in (0 : ℝ)..a, (M ^ (k + 1) / (Nat.factorial k : ℝ)) * u ^ k =
        (M * a) ^ (k + 1) / (Nat.factorial (k + 1) : ℝ) := by
      intro a _
      rw [intervalIntegral.integral_const_mul, integral_pow, zero_pow (Nat.succ_ne_zero k), sub_zero]
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, mul_pow]
      field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)]
    by_cases hs : 0 ≤ s
    · calc ‖∫ u in (0 : ℝ)..s, Complex.I • (dysonTerm K k u * K u)‖
          ≤ ∫ u in (0 : ℝ)..s, ‖Complex.I • (dysonTerm K k u * K u)‖ :=
            intervalIntegral.norm_integral_le_integral_norm hs
        _ ≤ ∫ u in (0 : ℝ)..s, (M ^ (k + 1) / (Nat.factorial k : ℝ)) * u ^ k := by
            refine intervalIntegral.integral_mono_on hs (hint_cont.norm.intervalIntegrable 0 s)
              ((continuous_const.mul (continuous_id.pow k)).intervalIntegrable 0 s)
              (fun u hu => by simpa [abs_of_nonneg hu.1] using hnorm_pt u)
        _ = (M * |s|) ^ (k + 1) / (Nat.factorial (k + 1) : ℝ) := by
            rw [abs_of_nonneg hs]; exact hpow_int s hs
    · push Not at hs
      have hrev : ‖∫ u in (0 : ℝ)..s, Complex.I • (dysonTerm K k u * K u)‖ =
          ‖∫ u in s..(0 : ℝ), Complex.I • (dysonTerm K k u * K u)‖ := by
        rw [intervalIntegral.integral_symm, norm_neg]
      rw [hrev]
      calc ‖∫ u in s..(0 : ℝ), Complex.I • (dysonTerm K k u * K u)‖
          ≤ ∫ u in s..(0 : ℝ), ‖Complex.I • (dysonTerm K k u * K u)‖ :=
            intervalIntegral.norm_integral_le_integral_norm (le_of_lt hs)
        _ ≤ ∫ u in s..(0 : ℝ), (M ^ (k + 1) / (Nat.factorial k : ℝ)) * (-u) ^ k := by
            refine intervalIntegral.integral_mono_on (le_of_lt hs) (hint_cont.norm.intervalIntegrable s 0)
              ((continuous_const.mul (continuous_neg.pow k)).intervalIntegrable s 0)
              (fun u hu => by simpa [abs_of_nonpos hu.2] using hnorm_pt u)
        _ = ∫ u in (0 : ℝ)..(-s), (M ^ (k + 1) / (Nat.factorial k : ℝ)) * u ^ k := by
            have h := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := -s)
              (f := fun u : ℝ => (M ^ (k + 1) / (Nat.factorial k : ℝ)) * (-u) ^ k)
            simpa [neg_zero, neg_neg] using h.symm
        _ = (M * |s|) ^ (k + 1) / (Nat.factorial (k + 1) : ℝ) := by
            rw [abs_of_neg hs]; exact hpow_int (-s) (by linarith)

theorem dysonUnitary_props {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {K : ℝ → Matrix ι ι ℂ} (hK_cont : Continuous K)
    (hK_herm : ∀ s : ℝ, (K s).IsHermitian)
    {M : ℝ} (hM : 0 ≤ M) (hK_bdd : ∀ s : ℝ, opNorm (K s) ≤ M) :
    dysonUnitary K 0 = 1 ∧
    Continuous (dysonUnitary K) ∧
    (∀ s : ℝ, HasDerivAt (dysonUnitary K) (Complex.I • (dysonUnitary K s * K s)) s) ∧
    (∀ s : ℝ, dysonUnitary K s * (dysonUnitary K s)ᴴ = 1 ∧ (dysonUnitary K s)ᴴ * dysonUnitary K s = 1) := by
  have hterm := fun n => dysonTerm_props hK_cont hM hK_bdd n
  have hU0 : dysonUnitary K 0 = 1 := by
    unfold dysonUnitary
    rw [tsum_eq_single 0]
    · rfl
    · intro n hn
      cases n with
      | zero => exact absurd rfl hn
      | succ m => exact dysonTerm_zero_arg K m
  have hU_cont : Continuous (dysonUnitary K) := by
    rw [continuous_iff_continuousAt]
    intro s₀
    let R : ℝ := |s₀| + 1
    have hR_pos : 0 < R := by positivity
    have hcont_ball : ContinuousOn (dysonUnitary K) (Set.Icc (-R) R) := by
      refine continuousOn_tsum (u := fun n : ℕ => (M * R) ^ n / (Nat.factorial n : ℝ))
        (fun n => (hterm n).1.continuousOn) (Real.summable_pow_div_factorial (M * R))
        (fun n s hs => ?_)
      rw [l2_norm_eq_opNorm]
      refine le_trans ((hterm n).2 s) ?_
      have habs : |s| ≤ R := abs_le.mpr hs
      exact div_le_div_of_nonneg_right
        (pow_le_pow_left₀ (mul_nonneg hM (abs_nonneg s)) (mul_le_mul_of_nonneg_left habs hM) n)
        (Nat.cast_nonneg _)
    exact hcont_ball.continuousAt (Icc_mem_nhds (by dsimp only [R]; linarith [neg_abs_le s₀])
      (by dsimp only [R]; linarith [le_abs_self s₀]))
  -- Prove the integral equation `U(s) = 1 + ∫ u in 0..s, I • (U u * K u)` for all `s : ℝ`.
  have hU_int_eq : ∀ s : ℝ,
      dysonUnitary K s = 1 + ∫ u in (0 : ℝ)..s, Complex.I • (dysonUnitary K u * K u) := by
    intro s
    let S : ℕ → ℝ → Matrix ι ι ℂ := fun N t => ∑ n ∈ Finset.range N, dysonTerm K n t
    have hS_step : ∀ N : ℕ,
        S (N + 1) s = 1 + ∫ u in (0 : ℝ)..s, Complex.I • (S N u * K u) := by
      intro N
      dsimp only [S]
      rw [Finset.sum_range_succ']
      have h0 : dysonTerm K 0 s = 1 := rfl
      rw [h0, add_comm]
      congr 1
      have hsum_int :
          ∑ k ∈ Finset.range N, dysonTerm K (k + 1) s =
          ∫ u in (0 : ℝ)..s, ∑ k ∈ Finset.range N, Complex.I • (dysonTerm K k u * K u) := by
        have hstep : ∀ k, dysonTerm K (k + 1) s = ∫ u in (0 : ℝ)..s, Complex.I • (dysonTerm K k u * K u) :=
          fun _ => rfl
        simp_rw [hstep]
        rw [← intervalIntegral.integral_finsetSum
          (fun k _ => (continuous_const.fun_smul ((hterm k).1.fun_mul hK_cont)).intervalIntegrable 0 s)]
      rw [hsum_int]
      congr 1; ext u
      rw [Finset.sum_mul, Finset.smul_sum]
    have hS_tendsto : Tendsto (fun N => S (N + 1) s) atTop (nhds (dysonUnitary K s)) := by
      have hsum : Summable (fun n : ℕ => dysonTerm K n s) :=
        Summable.of_norm_bounded (Real.summable_pow_div_factorial (M * |s|))
          (fun n => by rw [l2_norm_eq_opNorm]; exact (hterm n).2 s)
      exact hsum.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
    have hRHS_tendsto : Tendsto (fun N => 1 + ∫ u in (0 : ℝ)..s, Complex.I • (S N u * K u))
        atTop (nhds (1 + ∫ u in (0 : ℝ)..s, Complex.I • (dysonUnitary K u * K u))) := by
      refine tendsto_const_nhds.add ?_
      rw [Metric.tendsto_nhds]
      intro ε hε
      let R : ℝ := |s|
      have hsumm : Summable (fun n : ℕ => (M * R) ^ n / (Nat.factorial n : ℝ)) :=
        Real.summable_pow_div_factorial (M * R)
      have htail : Tendsto (fun N : ℕ => ∑' n : ℕ, (M * R) ^ (n + N) / (Nat.factorial (n + N) : ℝ))
          atTop (nhds 0) := by
        have h1 := hsumm.hasSum.tendsto_sum_nat
        have hsub : Tendsto (fun N : ℕ => (∑' n, (M * R) ^ n / (Nat.factorial n : ℝ)) -
            ∑ n ∈ Finset.range N, (M * R) ^ n / (Nat.factorial n : ℝ)) atTop (nhds 0) := by
          have h0 : (∑' n : ℕ, (M * R) ^ n / (Nat.factorial n : ℝ)) -
              (∑' n : ℕ, (M * R) ^ n / (Nat.factorial n : ℝ)) = 0 := sub_self _
          rw [← h0]
          exact tendsto_const_nhds.sub h1
        refine hsub.congr (fun N => ?_)
        have := hsumm.sum_add_tsum_nat_add N
        linarith
      have hscale : 0 < R * M + 1 := by positivity
      rcases (Metric.tendsto_nhds.mp htail (ε / (R * M + 1)) (div_pos hε hscale)).exists_forall_of_atTop
        with ⟨N₀, hN₀⟩
      refine eventually_atTop.mpr ⟨N₀, fun N hN => ?_⟩
      rw [dist_eq_norm]
      have hdiff_int :
          (∫ u in (0 : ℝ)..s, Complex.I • (S N u * K u)) -
          (∫ u in (0 : ℝ)..s, Complex.I • (dysonUnitary K u * K u)) =
          ∫ u in (0 : ℝ)..s, Complex.I • ((S N u - dysonUnitary K u) * K u) := by
        rw [← intervalIntegral.integral_sub
          ((continuous_const.fun_smul ((continuous_finset_sum _ (fun k _ => (hterm k).1)).fun_mul hK_cont)).intervalIntegrable 0 s)
          ((continuous_const.fun_smul (hU_cont.fun_mul hK_cont)).intervalIntegrable 0 s)]
        congr 1; ext u
        rw [← smul_sub, ← Matrix.sub_mul]
      rw [hdiff_int]
      have hbound_u : ∀ u ∈ Set.uIoc 0 s,
          ‖Complex.I • ((S N u - dysonUnitary K u) * K u)‖ ≤
          (∑' n : ℕ, (M * R) ^ (n + N) / (Nat.factorial (n + N) : ℝ)) * M := by
        intro u hu
        have huR : |u| ≤ R := by
          have huI : u ∈ Set.uIcc 0 s := Set.Ioc_subset_Icc_self hu
          dsimp only [R]
          rcases le_or_gt 0 s with hs0 | hs0
          · rw [Set.uIcc_of_le hs0] at huI
            rw [abs_of_nonneg huI.1, abs_of_nonneg hs0]; exact huI.2
          · rw [Set.uIcc_of_ge (le_of_lt hs0)] at huI
            rw [abs_of_nonpos huI.2, abs_of_neg hs0]; linarith [huI.1]
        have hsumm_u : Summable (fun n : ℕ => dysonTerm K n u) :=
          Summable.of_norm_bounded (Real.summable_pow_div_factorial (M * |u|))
            (fun n => by rw [l2_norm_eq_opNorm]; exact (hterm n).2 u)
        have htail_u : S N u - dysonUnitary K u = -(∑' n : ℕ, dysonTerm K (n + N) u) := by
          have hsplit := hsumm_u.sum_add_tsum_nat_add N
          dsimp only [S, dysonUnitary]
          calc ∑ n ∈ Finset.range N, dysonTerm K n u - ∑' n, dysonTerm K n u
              = ∑ n ∈ Finset.range N, dysonTerm K n u -
                (∑ n ∈ Finset.range N, dysonTerm K n u + ∑' n, dysonTerm K (n + N) u) := by rw [hsplit]
            _ = -(∑' n, dysonTerm K (n + N) u) := by abel
        rw [l2_norm_eq_opNorm, opNorm_smul, Complex.norm_I, one_mul, htail_u, Matrix.neg_mul, opNorm_neg]
        have hnorm_tail : opNorm (∑' n : ℕ, dysonTerm K (n + N) u) ≤
            ∑' n : ℕ, (M * R) ^ (n + N) / (Nat.factorial (n + N) : ℝ) := by
          rw [← l2_norm_eq_opNorm]
          refine le_trans (norm_tsum_le_tsum_norm (hsumm_u.norm.comp_injective (add_left_injective N))) ?_
          refine Summable.tsum_le_tsum (fun n => ?_)
            (hsumm_u.norm.comp_injective (add_left_injective N))
            (hsumm.comp_injective (add_left_injective N))
          rw [l2_norm_eq_opNorm]
          refine le_trans ((hterm (n + N)).2 u) ?_
          exact div_le_div_of_nonneg_right
            (pow_le_pow_left₀ (mul_nonneg hM (abs_nonneg u)) (mul_le_mul_of_nonneg_left huR hM) _)
            (Nat.cast_nonneg _)
        calc opNorm ((∑' n : ℕ, dysonTerm K (n + N) u) * K u)
            ≤ opNorm (∑' n : ℕ, dysonTerm K (n + N) u) * opNorm (K u) := opNorm_mul_le _ _
          _ ≤ (∑' n : ℕ, (M * R) ^ (n + N) / (Nat.factorial (n + N) : ℝ)) * M :=
              mul_le_mul hnorm_tail (hK_bdd u) (opNorm_nonneg _) (tsum_nonneg (fun _ => by positivity))
      have hint_b := intervalIntegral.norm_integral_le_of_norm_le_const hbound_u
      have hdist_N := hN₀ N hN
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg (fun _ => by positivity))] at hdist_N
      have hsub0 : |s - 0| = R := by simp [R]
      rw [hsub0] at hint_b
      have hlt : (∑' n : ℕ, (M * R) ^ (n + N) / (Nat.factorial (n + N) : ℝ)) * M * R <
          (ε / (R * M + 1)) * (R * M + 1) := by
        have hnn : 0 ≤ ∑' n : ℕ, (M * R) ^ (n + N) / (Nat.factorial (n + N) : ℝ) :=
          tsum_nonneg (fun _ => by positivity)
        calc (∑' n : ℕ, (M * R) ^ (n + N) / (Nat.factorial (n + N) : ℝ)) * M * R
            = (∑' n : ℕ, (M * R) ^ (n + N) / (Nat.factorial (n + N) : ℝ)) * (R * M) := by ring
          _ ≤ (∑' n : ℕ, (M * R) ^ (n + N) / (Nat.factorial (n + N) : ℝ)) * (R * M + 1) :=
              mul_le_mul_of_nonneg_left (by linarith) hnn
          _ < (ε / (R * M + 1)) * (R * M + 1) := mul_lt_mul_of_pos_right hdist_N hscale
      rw [div_mul_cancel₀ _ (ne_of_gt hscale)] at hlt
      exact lt_of_le_of_lt hint_b hlt
    exact tendsto_nhds_unique hS_tendsto (hRHS_tendsto.congr (fun N => (hS_step N).symm))
  have hU_deriv : ∀ s : ℝ, HasDerivAt (dysonUnitary K) (Complex.I • (dysonUnitary K s * K s)) s := by
    intro s
    have hcont_f : Continuous (fun u : ℝ => Complex.I • (dysonUnitary K u * K u)) :=
      continuous_const.fun_smul (hU_cont.fun_mul hK_cont)
    have h1 := intervalIntegral.integral_hasDerivAt_right
      (hcont_f.intervalIntegrable 0 s)
      (hcont_f.stronglyMeasurableAtFilter volume (nhds s))
      hcont_f.continuousAt
    have h2 := h1.const_add (1 : Matrix ι ι ℂ)
    have hfun : (fun x : ℝ => (1 : Matrix ι ι ℂ) + ∫ u in (0 : ℝ)..x, Complex.I • (dysonUnitary K u * K u)) =
        dysonUnitary K := funext (fun x => (hU_int_eq x).symm)
    rwa [hfun] at h2
  have hU_unit : ∀ s : ℝ, dysonUnitary K s * (dysonUnitary K s)ᴴ = 1 ∧ (dysonUnitary K s)ᴴ * dysonUnitary K s = 1 := by
    have hderiv0 : ∀ s : ℝ, HasDerivAt (fun u => dysonUnitary K u * (dysonUnitary K u)ᴴ) 0 s := by
      intro s
      have h1 := hU_deriv s
      have h2 : HasDerivAt (fun u => (dysonUnitary K u)ᴴ)
          (-Complex.I • (K s * (dysonUnitary K s)ᴴ)) s := by
        have hd := hasDerivAt_conjTranspose (hU_deriv s)
        have hsimp : (Complex.I • (dysonUnitary K s * K s))ᴴ =
            -Complex.I • (K s * (dysonUnitary K s)ᴴ) := by
          rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, (hK_herm s).eq]; simp
        rwa [hsimp] at hd
      have hmul := h1.fun_mul h2
      have h0 : (Complex.I • (dysonUnitary K s * K s)) * (dysonUnitary K s)ᴴ +
          dysonUnitary K s * (-Complex.I • (K s * (dysonUnitary K s)ᴴ)) = 0 := by
        rw [Matrix.smul_mul, Matrix.mul_smul, neg_smul, Matrix.mul_assoc, add_neg_cancel]
      rwa [h0] at hmul
    intro s
    have h1 : dysonUnitary K s * (dysonUnitary K s)ᴴ = 1 := by
      have hconst := is_const_of_deriv_eq_zero (fun u => (hderiv0 u).differentiableAt)
        (fun u => (hderiv0 u).deriv) s 0
      simpa [hU0] using hconst
    have h2 : (dysonUnitary K s)ᴴ * dysonUnitary K s = 1 := by
      have hdet : (dysonUnitary K s).det * (dysonUnitary K s)ᴴ.det = 1 := by
        rw [← Matrix.det_mul, h1, Matrix.det_one]
      have hunit : IsUnit (dysonUnitary K s).det :=
        isUnit_iff_exists_inv.mpr ⟨(dysonUnitary K s)ᴴ.det, hdet⟩
      have hinv : (dysonUnitary K s)⁻¹ * dysonUnitary K s = 1 := Matrix.nonsing_inv_mul _ hunit
      have heq : (dysonUnitary K s)ᴴ = (dysonUnitary K s)⁻¹ := by
        calc (dysonUnitary K s)ᴴ = 1 * (dysonUnitary K s)ᴴ := (Matrix.one_mul _).symm
          _ = ((dysonUnitary K s)⁻¹ * dysonUnitary K s) * (dysonUnitary K s)ᴴ := by rw [hinv]
          _ = (dysonUnitary K s)⁻¹ * (dysonUnitary K s * (dysonUnitary K s)ᴴ) := Matrix.mul_assoc _ _ _
          _ = (dysonUnitary K s)⁻¹ := by rw [h1, Matrix.mul_one]
      rwa [heq]
    exact ⟨h1, h2⟩
  exact ⟨hU0, hU_cont, hU_deriv, hU_unit⟩

/-! ### Part 2: Telescoping `D_s(V_x)` on balls and Equation (9) -/

/-- Partial trace outside the closed ball `B_r(x)` on a ring. -/
noncomputable def ballExpect {L : ℕ} (D : Fin L → ℕ) (x : Fin L) (r : ℕ)
    (A : Matrix ((y : Fin L) → Fin (D y)) ((y : Fin L) → Fin (D y)) ℂ) :
    Matrix ((y : Fin L) → Fin (D y)) ((y : Fin L) → Fin (D y)) ℂ :=
  traceOutList D (Finset.univ \ ringBall L x r).toList A

/-- Telescoping shell `Δ_r(x, A)` on `B_r(x)`: `E_0(x, A)` for `r = 0`, `E_r - E_{r-1}` for `r ≥ 1`. -/
noncomputable def ballShell {L : ℕ} (D : Fin L → ℕ) (x : Fin L) (r : ℕ)
    (A : Matrix ((y : Fin L) → Fin (D y)) ((y : Fin L) → Fin (D y)) ℂ) :
    Matrix ((y : Fin L) → Fin (D y)) ((y : Fin L) → Fin (D y)) ℂ :=
  match r with
  | 0 => ballExpect D x 0 A
  | r' + 1 => ballExpect D x (r' + 1) A - ballExpect D x r' A

theorem traceOutSite_isHermitian {L : ℕ} (D : Fin L → ℕ) (y : Fin L)
    {A : Matrix ((x : Fin L) → Fin (D x)) ((x : Fin L) → Fin (D x)) ℂ} (hA : A.IsHermitian) :
    (traceOutSite D y A).IsHermitian := by
  ext σ τ
  change star (traceOutSite D y A τ σ) = traceOutSite D y A σ τ
  unfold traceOutSite
  split_ifs with h1 h2 h2
  · rw [star_mul', star_sum]
    have hinv : star (((D y : ℂ))⁻¹) = ((D y : ℂ))⁻¹ := by simp
    rw [hinv]
    refine congrArg (((D y : ℂ))⁻¹ * ·) (Finset.sum_congr rfl (fun a _ => ?_))
    have hEntry := congrFun (congrFun hA.eq (Function.update σ y a)) (Function.update τ y a)
    simpa [Matrix.conjTranspose_apply] using hEntry
  · exact absurd h1.symm h2
  · exact absurd h2.symm h1
  · exact star_zero ℂ

theorem traceOutList_isHermitian {L : ℕ} (D : Fin L → ℕ) (ys : List (Fin L))
    {A : Matrix ((x : Fin L) → Fin (D x)) ((x : Fin L) → Fin (D x)) ℂ} (hA : A.IsHermitian) :
    (traceOutList D ys A).IsHermitian := by
  induction ys generalizing A with
  | nil => exact hA
  | cons y tl ih => exact ih (traceOutSite_isHermitian D y hA)

theorem opNorm_traceOutList_le {L : ℕ} (D : Fin L → ℕ) (hD : ∀ x, 0 < D x) (ys : List (Fin L))
    (A : Matrix ((x : Fin L) → Fin (D x)) ((x : Fin L) → Fin (D x)) ℂ) :
    opNorm (traceOutList D ys A) ≤ opNorm A := by
  induction ys generalizing A with
  | nil => exact le_rfl
  | cons y tl ih => exact le_trans (ih _) (opNorm_traceOutSite_le D y (hD y) A)

theorem traceOutList_sub {L : ℕ} (D : Fin L → ℕ) (ys : List (Fin L))
    (A B : Matrix ((x : Fin L) → Fin (D x)) ((x : Fin L) → Fin (D x)) ℂ) :
    traceOutList D ys (A - B) = traceOutList D ys A - traceOutList D ys B := by
  have hsite : ∀ y X Y, traceOutSite D y (X - Y) = traceOutSite D y X - traceOutSite D y Y := by
    intro y X Y; ext σ τ
    simp only [Matrix.sub_apply, traceOutSite]
    by_cases h : σ y = τ y
    · simp only [h, ↓reduceIte, Finset.sum_sub_distrib, mul_sub]
    · simp [h]
  induction ys generalizing A B with
  | nil => rfl
  | cons y tl ih => simp only [traceOutList, List.foldl_cons, hsite]; exact ih _ _

theorem ballExpect_isSupportedOn {L : ℕ} (D : Fin L → ℕ) (x : Fin L) (r : ℕ)
    (A : Matrix ((y : Fin L) → Fin (D y)) ((y : Fin L) → Fin (D y)) ℂ) :
    IsSupportedOn D (ringBall L x r) (ballExpect D x r A) := by
  have h1 := isSupportedOn_traceOutList D (Finset.univ \ ringBall L x r).toList A
  have hset : Finset.univ \ (Finset.univ \ ringBall L x r).toList.toFinset = ringBall L x r := by
    ext y; simp
  rwa [hset] at h1

theorem ballShell_isSupportedOn {L : ℕ} (D : Fin L → ℕ) (x : Fin L) (r : ℕ)
    (A : Matrix ((y : Fin L) → Fin (D y)) ((y : Fin L) → Fin (D y)) ℂ) :
    IsSupportedOn D (ringBall L x r) (ballShell D x r A) := by
  cases r with
  | zero => exact ballExpect_isSupportedOn D x 0 A
  | succ r' =>
    have hsub : ringBall L x r' ⊆ ringBall L x (r' + 1) := by
      intro y hy; rw [mem_ringBall] at hy ⊢; omega
    exact isSupportedOn_sub (ballExpect_isSupportedOn D x (r' + 1) A)
      (isSupportedOn_mono hsub (ballExpect_isSupportedOn D x r' A))

theorem ballShell_isHermitian {L : ℕ} (D : Fin L → ℕ) (x : Fin L) (r : ℕ)
    {A : Matrix ((y : Fin L) → Fin (D y)) ((y : Fin L) → Fin (D y)) ℂ} (hA : A.IsHermitian) :
    (ballShell D x r A).IsHermitian := by
  cases r with
  | zero => exact traceOutList_isHermitian D _ hA
  | succ r' =>
    rw [ballShell, Matrix.IsHermitian, Matrix.conjTranspose_sub]
    unfold ballExpect
    rw [(traceOutList_isHermitian D _ hA).eq, (traceOutList_isHermitian D _ hA).eq]

theorem sum_ballShell_eq {L : ℕ} (D : Fin L → ℕ) (x : Fin L)
    (A : Matrix ((y : Fin L) → Fin (D y)) ((y : Fin L) → Fin (D y)) ℂ) :
    ∑ r : Fin (L / 2 + 1), ballShell D x r.val A = A := by
  have htel : ∀ N : ℕ, ∑ r ∈ Finset.range (N + 1), ballShell D x r A = ballExpect D x N A := by
    intro N
    induction N with
    | zero => simp [ballShell]
    | succ k ih =>
      rw [Finset.sum_range_succ, ih, ballShell]; abel
  rw [Fin.sum_univ_eq_sum_range (fun r => ballShell D x r A) (L / 2 + 1), htel (L / 2)]
  unfold ballExpect
  have hempty : (Finset.univ \ ringBall L x (L / 2)).toList = [] := by
    rw [ringBall_full x le_rfl, Finset.sdiff_self, Finset.toList_empty]
  rw [hempty]; rfl

theorem opNorm_ballShell_zero_le {L : ℕ} (D : Fin L → ℕ) (hD : ∀ x, 0 < D x) (x : Fin L)
    (A : Matrix ((y : Fin L) → Fin (D y)) ((y : Fin L) → Fin (D y)) ℂ) :
    opNorm (ballShell D x 0 A) ≤ opNorm A :=
  opNorm_traceOutList_le D hD _ A

theorem opNorm_ballShell_succ_le {L : ℕ} (D : Fin L → ℕ) (hD : ∀ x, 0 < D x) (x : Fin L) (r : ℕ)
    (A : Matrix ((y : Fin L) → Fin (D y)) ((y : Fin L) → Fin (D y)) ℂ) :
    opNorm (ballShell D x (r + 1) A) ≤
      2 / (((r + 1 : ℕ) : ℝ) ^ 7) *
        ∑ y : Fin L, ((1 + (ringDist L x y : ℝ)) ^ 7) * siteCommNorm D y A := by
  have hsub_le : ∀ k : ℕ,
      opNorm (A - ballExpect D x k A) ≤
        ∑ y ∈ Finset.univ \ ringBall L x k, siteCommNorm D y A := by
    intro k
    unfold ballExpect
    have h := opNorm_sub_traceOutList_le D hD (Finset.univ \ ringBall L x k).toList
      (Finset.nodup_toList _) A
    rwa [Finset.sum_map_toList] at h
  have htri : opNorm (ballShell D x (r + 1) A) ≤
      opNorm (A - ballExpect D x (r + 1) A) + opNorm (A - ballExpect D x r A) := by
    have heq : ballShell D x (r + 1) A =
        (A - ballExpect D x r A) - (A - ballExpect D x (r + 1) A) := by
      unfold ballShell; abel
    rw [heq]
    have h := opNorm_sub_le (A - ballExpect D x r A) (A - ballExpect D x (r + 1) A)
    linarith
  have hsubset : Finset.univ \ ringBall L x (r + 1) ⊆ Finset.univ \ ringBall L x r := by
    intro y hy
    simp only [Finset.mem_sdiff, Finset.mem_univ, mem_ringBall, true_and, not_le] at hy ⊢
    omega
  have hsum1 : ∑ y ∈ Finset.univ \ ringBall L x (r + 1), siteCommNorm D y A ≤
      ∑ y ∈ Finset.univ \ ringBall L x r, siteCommNorm D y A :=
    Finset.sum_le_sum_of_subset_of_nonneg hsubset (fun y _ _ => siteCommNorm_nonneg D y A)
  have hsum_L7 : ∑ y ∈ Finset.univ \ ringBall L x r, siteCommNorm D y A ≤
      (1 / (((r + 1 : ℕ) : ℝ) ^ 7)) *
        ∑ y : Fin L, ((1 + (ringDist L x y : ℝ)) ^ 7) * siteCommNorm D y A := by
    rw [Finset.mul_sum]
    refine le_trans (Finset.sum_le_sum (fun y hy => ?_))
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun y _ _ => mul_nonneg (by positivity) (mul_nonneg (by positivity) (siteCommNorm_nonneg D y A))))
    simp only [Finset.mem_sdiff, Finset.mem_univ, mem_ringBall, true_and, not_le] at hy
    have hr1 : ((r + 1 : ℕ) : ℝ) ≤ 1 + (ringDist L x y : ℝ) := by
      have : r + 1 ≤ ringDist L x y := hy
      have hcast : ((r + 1 : ℕ) : ℝ) ≤ (ringDist L x y : ℝ) := by exact_mod_cast this
      linarith
    have hpow : (((r + 1 : ℕ) : ℝ) ^ 7) ≤ (1 + (ringDist L x y : ℝ)) ^ 7 :=
      pow_le_pow_left₀ (by positivity) hr1 7
    have hdiv : (1 : ℝ) ≤ (1 / (((r + 1 : ℕ) : ℝ) ^ 7)) * (1 + (ringDist L x y : ℝ)) ^ 7 := by
      rw [one_div, ← div_eq_inv_mul, one_le_div (by positivity)]
      exact hpow
    have hmul := mul_le_mul_of_nonneg_right hdiv (siteCommNorm_nonneg D y A)
    linarith
  have h1 := hsub_le (r + 1)
  have h2 := hsub_le r
  have hcoef : 2 * (1 / (((r + 1 : ℕ) : ℝ) ^ 7) *
      ∑ y : Fin L, ((1 + (ringDist L x y : ℝ)) ^ 7) * siteCommNorm D y A) =
      2 / (((r + 1 : ℕ) : ℝ) ^ 7) *
      ∑ y : Fin L, ((1 + (ringDist L x y : ℝ)) ^ 7) * siteCommNorm D y A := by ring
  linarith

/-- Elementary finite-sum bound `∑ r ∈ range R, (2*(r+1)+1)^5 / (r+1)^7 ≤ 486`. -/
theorem transport_series_bound (R : ℕ) :
    ∑ r ∈ Finset.range R, ((2 * ((r + 1 : ℕ) : ℝ) + 1) ^ 5) / (((r + 1 : ℕ) : ℝ) ^ 7) ≤ 486 := by
  have hinv_sq : ∑ r ∈ Finset.range R, (1 : ℝ) / (((r + 1 : ℕ) : ℝ) ^ 2) ≤ 2 := by
    cases R with
    | zero => simp
    | succ m =>
      rw [Finset.sum_range_succ']
      have h0 : (1 : ℝ) / ((((0 : ℕ) + 1 : ℕ) : ℝ) ^ 2) = 1 := by norm_num
      rw [h0]
      have hterm : ∀ r : ℕ,
          (1 : ℝ) / ((((r + 1) + 1 : ℕ) : ℝ) ^ 2) ≤
          1 / ((r : ℝ) + 1) - 1 / ((r : ℝ) + 2) := by
        intro r
        have hr1 : (0 : ℝ) < (r : ℝ) + 1 := by positivity
        have hr2 : (0 : ℝ) < (r : ℝ) + 2 := by positivity
        have hcast : ((((r + 1) + 1 : ℕ) : ℝ)) = (r : ℝ) + 2 := by push_cast; ring
        rw [hcast]
        have hsub : 1 / ((r : ℝ) + 1) - 1 / ((r : ℝ) + 2) = 1 / (((r : ℝ) + 1) * ((r : ℝ) + 2)) := by
          field_simp; ring
        rw [hsub, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      have htel : ∑ r ∈ Finset.range m, (1 / ((r : ℝ) + 1) - 1 / ((r : ℝ) + 2)) = 1 - 1 / ((m : ℝ) + 1) := by
        induction m with
        | zero => simp
        | succ k ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
      have hsum := le_trans (Finset.sum_le_sum (fun r _ => hterm r)) (le_of_eq htel)
      have hpos : (0 : ℝ) ≤ 1 / ((m : ℝ) + 1) := by positivity
      linarith
  have hpt : ∀ r : ℕ,
      ((2 * ((r + 1 : ℕ) : ℝ) + 1) ^ 5) / (((r + 1 : ℕ) : ℝ) ^ 7) ≤
      243 * ((1 : ℝ) / (((r + 1 : ℕ) : ℝ) ^ 2)) := by
    intro r
    have hr : (1 : ℝ) ≤ ((r + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos r
    have hr_pos : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) := by linarith
    have hnum : (2 * ((r + 1 : ℕ) : ℝ) + 1) ^ 5 ≤ (3 * ((r + 1 : ℕ) : ℝ)) ^ 5 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 5
    have hdiv := div_le_div_of_nonneg_right hnum (by positivity : (0 : ℝ) ≤ (((r + 1 : ℕ) : ℝ) ^ 7))
    have hsimp : (3 * ((r + 1 : ℕ) : ℝ)) ^ 5 / (((r + 1 : ℕ) : ℝ) ^ 7) =
        243 * ((1 : ℝ) / (((r + 1 : ℕ) : ℝ) ^ 2)) := by
      have hne : ((r + 1 : ℕ) : ℝ) ≠ 0 := ne_of_gt hr_pos
      field_simp [hne]; ring
    linarith
  have hsum : ∑ r ∈ Finset.range R, ((2 * ((r + 1 : ℕ) : ℝ) + 1) ^ 5) / (((r + 1 : ℕ) : ℝ) ^ 7) ≤
      ∑ r ∈ Finset.range R, 243 * ((1 : ℝ) / (((r + 1 : ℕ) : ℝ) ^ 2)) :=
    Finset.sum_le_sum (fun r _ => hpt r)
  rw [← Finset.mul_sum] at hsum
  linarith

/-- Clamped spectral-flow generator `K(s) = D_{clamp(s)}(V)` on `ℝ`. -/
noncomputable def flowGenerator (P : ProductFrameRing) (h : ℝ) (s : ℝ) :
    Matrix ((x : Fin P.L) → Fin (P.D x)) ((x : Fin P.L) → Fin (P.D x)) ℂ :=
  filterDerivOp h (P.H_isHermitian (clamp01 s)) P.V

theorem abs_clamp01_sub_le (a b : ℝ) : |clamp01 a - clamp01 b| ≤ |a - b| := by
  unfold clamp01
  have h1 : |max (0 : ℝ) (min 1 a) - max 0 (min 1 b)| ≤ |min 1 a - min 1 b| := by
    rw [max_comm 0 (min 1 a), max_comm 0 (min 1 b)]
    exact abs_max_sub_max_le_abs (min 1 a) (min 1 b) 0
  have h2 : |min (1 : ℝ) a - min 1 b| ≤ |a - b| := by
    rcases le_total 1 a with h1a | ha1 <;> rcases le_total 1 b with h1b | hb1
    · simp [min_eq_left h1a, min_eq_left h1b]
    · rw [min_eq_left h1a, min_eq_right hb1, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
    · rw [min_eq_right ha1, min_eq_left h1b, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
    · rw [min_eq_right ha1, min_eq_right hb1]
  exact le_trans h1 h2

theorem flowGenerator_continuous (P : ProductFrameRing) {h : ℝ} (hh : 0 < h) :
    Continuous (flowGenerator P h) := by
  rw [Metric.continuous_iff]
  intro s ε hε
  let Lc : ℝ := (2 * ∫ t : ℝ, |t| * |filterPrimW h t|) * opNorm P.V * opNorm P.V
  have hLc_nn : 0 ≤ Lc :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num)
      (integral_nonneg (fun t => mul_nonneg (abs_nonneg _) (abs_nonneg _)))) (opNorm_nonneg _))
      (opNorm_nonneg _)
  refine ⟨ε / (Lc + 1), div_pos hε (by linarith), fun t ht => ?_⟩
  rw [Real.dist_eq] at ht
  rw [dist_eq_norm, l2_norm_eq_opNorm]
  unfold flowGenerator
  have hlip := opNorm_filterDerivOp_sub_le hh (P.H_isHermitian (clamp01 t))
    (P.H_isHermitian (clamp01 s)) P.V
  have hHdiff : P.H (clamp01 t) - P.H (clamp01 s) = ((clamp01 t - clamp01 s : ℝ) : ℂ) • P.V := by
    unfold ProductFrameRing.H; push_cast; rw [sub_smul]; abel
  rw [hHdiff, opNorm_smul, Complex.norm_real, Real.norm_eq_abs] at hlip
  have hclamp_lip : |clamp01 t - clamp01 s| ≤ |t - s| := abs_clamp01_sub_le t s
  have hbound : opNorm (filterDerivOp h (P.H_isHermitian (clamp01 t)) P.V -
      filterDerivOp h (P.H_isHermitian (clamp01 s)) P.V) ≤ Lc * |t - s| := by
    have hmul := mul_le_mul_of_nonneg_left hclamp_lip hLc_nn
    have hrew : (2 * ∫ u : ℝ, |u| * |filterPrimW h u|) * (|clamp01 t - clamp01 s| * opNorm P.V) * opNorm P.V =
        Lc * |clamp01 t - clamp01 s| := by dsimp only [Lc]; ring
    linarith
  have hlt : Lc * |t - s| < (Lc + 1) * (ε / (Lc + 1)) := by
    calc Lc * |t - s| ≤ (Lc + 1) * |t - s| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
      _ < (Lc + 1) * (ε / (Lc + 1)) := mul_lt_mul_of_pos_left ht (by linarith)
  rw [mul_div_cancel₀ _ (by linarith)] at hlt
  exact lt_of_le_of_lt hbound hlt

theorem flowGenerator_isHermitian (P : ProductFrameRing) {h : ℝ} (hh : 0 < h) (s : ℝ) :
    (flowGenerator P h s).IsHermitian := by
  unfold flowGenerator
  have hV_herm : P.V.IsHermitian := by
    unfold ProductFrameRing.V
    rw [Matrix.IsHermitian, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_one, Complex.star_def, Complex.conj_ofReal, Matrix.conjTranspose_sum]
    congr 1
    exact Finset.sum_congr rfl (fun x _ => (embedEdgeGeneral_isHermitian _ P.D x (P.hV_herm x)).eq)
  exact filterDerivOp_isHermitian hh (P.H_isHermitian (clamp01 s)) hV_herm

theorem flowGenerator_bounded (P : ProductFrameRing) {h : ℝ} (hh : 0 < h) :
    ∃ M_K : ℝ, 0 ≤ M_K ∧ ∀ s : ℝ, opNorm (flowGenerator P h s) ≤ M_K := by
  let M_K : ℝ := (∫ t : ℝ, |filterPrimW h t|) * opNorm P.V
  refine ⟨M_K, mul_nonneg (integral_nonneg (fun _ => abs_nonneg _)) (opNorm_nonneg _), fun s => ?_⟩
  unfold flowGenerator filterDerivOp
  rw [← l2_norm_eq_opNorm]
  calc ‖∫ t : ℝ, (filterPrimW h t : ℂ) • heisenbergEvol (P.H_isHermitian (clamp01 s)) t P.V‖
      ≤ ∫ t : ℝ, ‖(filterPrimW h t : ℂ) • heisenbergEvol (P.H_isHermitian (clamp01 s)) t P.V‖ :=
        norm_integral_le_integral_norm _
    _ = (∫ t : ℝ, |filterPrimW h t|) * opNorm P.V := by
        rw [← integral_mul_const]
        refine integral_congr_ae (Eventually.of_forall (fun t => ?_))
        dsimp only
        rw [l2_norm_eq_opNorm, opNorm_smul, Complex.norm_real, Real.norm_eq_abs,
          opNorm_heisenbergEvol]

/-- The spectral-flow unitary family `U_s = dysonUnitary (flowGenerator P h) s`. -/
noncomputable def flowUnitary (P : ProductFrameRing) (h : ℝ) (s : ℝ) :
    Matrix ((x : Fin P.L) → Fin (P.D x)) ((x : Fin P.L) → Fin (P.D x)) ℂ :=
  dysonUnitary (flowGenerator P h) s

theorem nonempty_ringConfig (P : ProductFrameRing) :
    Nonempty ((x : Fin P.L) → Fin (P.D x)) :=
  ⟨fun x => ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one (P.hD_pos x)⟩⟩

theorem filterDerivOp_clamp01_eq_self (P : ProductFrameRing) {h : ℝ} (hh : 0 < h)
    {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1)
    (A : Matrix ((y : Fin P.L) → Fin (P.D y)) ((y : Fin P.L) → Fin (P.D y)) ℂ) :
    filterDerivOp h (P.H_isHermitian (clamp01 u)) A = filterDerivOp h (P.H_isHermitian u) A := by
  have hlip := opNorm_filterDerivOp_sub_le hh (P.H_isHermitian (clamp01 u)) (P.H_isHermitian u) A
  have hdiff0 : P.H (clamp01 u) - P.H u = 0 := by rw [clamp01_eq_self hu, sub_self]
  rw [hdiff0, opNorm_zero, mul_zero, zero_mul] at hlip
  have h0 : opNorm (filterDerivOp h (P.H_isHermitian (clamp01 u)) A - filterDerivOp h (P.H_isHermitian u) A) = 0 :=
    le_antisymm hlip (opNorm_nonneg _)
  rw [← l2_norm_eq_opNorm, norm_eq_zero, sub_eq_zero] at h0
  exact h0

theorem flowUnitary_props (P : ProductFrameRing) {h : ℝ} (hh : 0 < h) :
    flowUnitary P h 0 = 1 ∧
    Continuous (flowUnitary P h) ∧
    (∀ s ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt (flowUnitary P h)
        (Complex.I • (flowUnitary P h s * filterDerivOp h (P.H_isHermitian s) P.V)) s) ∧
    (∀ s : ℝ, flowUnitary P h s * (flowUnitary P h s)ᴴ = 1 ∧
      (flowUnitary P h s)ᴴ * flowUnitary P h s = 1) := by
  haveI : Nonempty ((x : Fin P.L) → Fin (P.D x)) := nonempty_ringConfig P
  rcases flowGenerator_bounded P hh with ⟨M_K, hMK_nn, hMK_bdd⟩
  rcases dysonUnitary_props (flowGenerator_continuous P hh) (flowGenerator_isHermitian P hh)
    hMK_nn hMK_bdd with ⟨h0, hcont, hderiv, hunit⟩
  refine ⟨h0, hcont, fun s hs => ?_, hunit⟩
  have hgen_eq : flowGenerator P h s = filterDerivOp h (P.H_isHermitian s) P.V :=
    filterDerivOp_clamp01_eq_self P hh hs P.V
  exact (hderiv s).congr_deriv (by rw [hgen_eq]; rfl)

/-- Edge norm and `L_{7,z}` bounds for `filterOp` and `filterDerivOp` on `P.H u` (`u ∈ [0, 1]`). -/
theorem ProductFrameRing.filterOp_and_deriv_edge_bounds (P : ProductFrameRing)
    {h : ℝ} (hh : 0 < h) (hε1 : P.ε ≤ 1)
    {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) (z : Fin P.L) :
    let hL0 := Nat.lt_of_lt_of_le (Nat.succ_pos 2) P.hL
    let Vz := embedEdgeGeneral hL0 P.D z (P.Vterm z)
    opNorm (filterOp h (P.H_isHermitian u) Vz) ≤ P.ε * flowConstB P.M h ∧
    opNorm (filterDerivOp h (P.H_isHermitian u) Vz) ≤ P.ε * flowConstB P.M h ∧
    (∑ y : Fin P.L, ((1 + (ringDist P.L z y : ℝ)) ^ 7) *
      siteCommNorm P.D y (filterOp h (P.H_isHermitian u) Vz) ≤ P.ε * flowConstB P.M h) ∧
    (∑ y : Fin P.L, ((1 + (ringDist P.L z y : ℝ)) ^ 7) *
      siteCommNorm P.D y (filterDerivOp h (P.H_isHermitian u) Vz) ≤ P.ε * flowConstB P.M h) := by
  let hL0 : 0 < P.L := Nat.lt_of_lt_of_le (Nat.succ_pos 2) P.hL
  have hD : ∀ w, 0 < P.D w := fun w => Nat.lt_of_lt_of_le Nat.zero_lt_one (P.hD_pos w)
  have hB_nn : 0 ≤ flowConstB P.M h := by
    unfold flowConstB
    have h1 : 0 ≤ 1 + 24 / h := by positivity
    have h2 : 0 ≤ 1 + 1152 * (P.M + 1) / h := add_nonneg zero_le_one
      (div_nonneg (mul_nonneg (by norm_num) (by linarith [P.hM])) (le_of_lt hh))
    exact mul_nonneg (mul_nonneg (by positivity) h1) (pow_nonneg h2 8)
  let K_edge : Fin P.L → Matrix ((y : Fin P.L) → Fin (P.D y)) ((y : Fin P.L) → Fin (P.D y)) ℂ :=
    fun w => embedEdgeGeneral hL0 P.D w (P.Gterm w) + (u : ℂ) • embedEdgeGeneral hL0 P.D w (P.Vterm w)
  have hH_eq : P.H u = ((P.cG + u * P.cV : ℝ) : ℂ) • 1 + ∑ w : Fin P.L, K_edge w := by
    unfold ProductFrameRing.H ProductFrameRing.G ProductFrameRing.V
    dsimp only [K_edge]
    rw [smul_add, Finset.smul_sum, Finset.sum_add_distrib, smul_smul]
    push_cast; rw [add_smul]; abel
  have hH_herm' : (((P.cG + u * P.cV : ℝ) : ℂ) • (1 : Matrix _ _ ℂ) + ∑ w : Fin P.L, K_edge w).IsHermitian := by
    rw [← hH_eq]; exact P.H_isHermitian u
  have hK_supp : ∀ w : Fin P.L, IsSupportedOn P.D {w, ringSite P.L hL0 w 1} (K_edge w) := fun w =>
    isSupportedOn_add (isSupportedOn_embedEdgeGeneral hL0 P.D w (P.Gterm w))
      (isSupportedOn_smul (u : ℂ) (isSupportedOn_embedEdgeGeneral hL0 P.D w (P.Vterm w)))
  have hK_herm : ∀ w : Fin P.L, (K_edge w).IsHermitian := fun w => by
    dsimp only [K_edge]
    rw [Matrix.IsHermitian, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
      Complex.star_def, Complex.conj_ofReal,
      (embedEdgeGeneral_isHermitian hL0 P.D w (P.hG_herm w)).eq,
      (embedEdgeGeneral_isHermitian hL0 P.D w (P.hV_herm w)).eq]
  have hK_norm : ∀ w : Fin P.L, opNorm (K_edge w) ≤ P.M + 1 := fun w => by
    dsimp only [K_edge]
    have hG := P.opNorm_Gterm_embed_le w
    have hV := P.opNorm_Vterm_embed_le w
    calc opNorm (embedEdgeGeneral hL0 P.D w (P.Gterm w) + (u : ℂ) • embedEdgeGeneral hL0 P.D w (P.Vterm w))
        ≤ opNorm (embedEdgeGeneral hL0 P.D w (P.Gterm w)) +
          opNorm ((u : ℂ) • embedEdgeGeneral hL0 P.D w (P.Vterm w)) := opNorm_add_le _ _
      _ = opNorm (embedEdgeGeneral hL0 P.D w (P.Gterm w)) +
          |u| * opNorm (embedEdgeGeneral hL0 P.D w (P.Vterm w)) := by
          rw [opNorm_smul, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ P.M + 1 * P.ε := by
          rw [abs_of_nonneg hu.1]
          exact add_le_add hG (mul_le_mul hu.2 hV (opNorm_nonneg _) zero_le_one)
      _ ≤ P.M + 1 := by linarith
  have hfb := filterOp_and_deriv_bounds P.hL P.D hD hh P.hM (P.cG + u * P.cV) K_edge
    hK_supp hK_herm hK_norm hH_herm' z (embedEdgeGeneral hL0 P.D z (P.Vterm z))
    (isSupportedOn_embedEdgeGeneral hL0 P.D z (P.Vterm z))
  have hVz_le : opNorm (embedEdgeGeneral hL0 P.D z (P.Vterm z)) ≤ P.ε := P.opNorm_Vterm_embed_le z
  have hmul_B : opNorm (embedEdgeGeneral hL0 P.D z (P.Vterm z)) * flowConstB P.M h ≤ P.ε * flowConstB P.M h :=
    mul_le_mul_of_nonneg_right hVz_le hB_nn
  have heq_evol : ∀ t : ℝ,
      heisenbergEvol hH_herm' t (embedEdgeGeneral hL0 P.D z (P.Vterm z)) =
      heisenbergEvol (P.H_isHermitian u) t (embedEdgeGeneral hL0 P.D z (P.Vterm z)) := by
    intro t
    have hd := opNorm_heisenbergEvol_sub_le hH_herm' (P.H_isHermitian u) t
      (embedEdgeGeneral hL0 P.D z (P.Vterm z))
    have hdiff0 : (((P.cG + u * P.cV : ℝ) : ℂ) • (1 : Matrix _ _ ℂ) + ∑ w : Fin P.L, K_edge w) - P.H u = 0 :=
      sub_eq_zero.mpr hH_eq.symm
    rw [hdiff0, opNorm_zero, mul_zero, zero_mul] at hd
    have h0 : opNorm (heisenbergEvol hH_herm' t (embedEdgeGeneral hL0 P.D z (P.Vterm z)) -
        heisenbergEvol (P.H_isHermitian u) t (embedEdgeGeneral hL0 P.D z (P.Vterm z))) = 0 :=
      le_antisymm hd (opNorm_nonneg _)
    rw [← l2_norm_eq_opNorm, norm_eq_zero, sub_eq_zero] at h0
    exact h0
  have heq_F : filterOp h hH_herm' (embedEdgeGeneral hL0 P.D z (P.Vterm z)) =
      filterOp h (P.H_isHermitian u) (embedEdgeGeneral hL0 P.D z (P.Vterm z)) := by
    unfold filterOp; simp_rw [heq_evol]
  have heq_D : filterDerivOp h hH_herm' (embedEdgeGeneral hL0 P.D z (P.Vterm z)) =
      filterDerivOp h (P.H_isHermitian u) (embedEdgeGeneral hL0 P.D z (P.Vterm z)) := by
    unfold filterDerivOp; simp_rw [heq_evol]
  rw [heq_F, heq_D] at hfb
  exact ⟨le_trans hfb.1 hmul_B, le_trans hfb.2.1 hmul_B,
    le_trans hfb.2.2.1 hmul_B, le_trans hfb.2.2.2 hmul_B⟩

/-- Top-level ball-shell decomposition term of `D_{clamp(s - t)}(V_z)` (avoids `whnf` unfolding). -/
noncomputable def transportShell (P : ProductFrameRing) (h s : ℝ)
    (zr : Fin P.L × Fin (P.L / 2 + 1)) (t : ℝ) :
    Matrix ((y : Fin P.L) → Fin (P.D y)) ((y : Fin P.L) → Fin (P.D y)) ℂ :=
  ballShell P.D zr.1 zr.2.val
    (filterDerivOp h (P.H_isHermitian (clamp01 (s - t)))
      (embedEdgeGeneral (Nat.lt_of_lt_of_le (Nat.succ_pos 2) P.hL) P.D zr.1 (P.Vterm zr.1)))

/-- Propagation rate bound `b ≤ 4000 * P.ε * flowConstB P.M h` for weight `w(d) = (1 + d)^3`. -/
theorem transport_rate_bound (P : ProductFrameRing) {h : ℝ} (hh : 0 < h)
    (hε_le1 : P.ε ≤ 1) (hB_ge1 : 1 ≤ flowConstB P.M h)
    {s u : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (hu : u ∈ Set.Icc (0 : ℝ) s) (z : Fin P.L) :
    ∑ y : Fin P.L, ((1 + (ringDist P.L y z : ℝ)) ^ 3) *
      (4 * ∑ zr ∈ (Finset.univ : Finset (Fin P.L × Fin (P.L / 2 + 1))),
        if y ∈ ringBall P.L zr.1 zr.2.val ∧ z ∈ ringBall P.L zr.1 zr.2.val
        then opNorm (transportShell P h s zr u) else 0) ≤
    4000 * P.ε * flowConstB P.M h := by
  let hL0 : 0 < P.L := Nat.lt_of_lt_of_le (Nat.succ_pos 2) P.hL
  have hD : ∀ w, 0 < P.D w := fun w => Nat.lt_of_lt_of_le Nat.zero_lt_one (P.hD_pos w)
  have hsu : s - u ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hu.2], by linarith [hu.1, hs.2]⟩
  have hedge_bounds := fun (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) (w : Fin P.L) =>
    P.filterOp_and_deriv_edge_bounds hh hε_le1 ht w
  have hswap :
      ∑ y : Fin P.L, ((1 + (ringDist P.L y z : ℝ)) ^ 3) *
        (4 * ∑ zr : Fin P.L × Fin (P.L / 2 + 1),
          if y ∈ ringBall P.L zr.1 zr.2.val ∧ z ∈ ringBall P.L zr.1 zr.2.val
          then opNorm (transportShell P h s zr u) else 0) =
      4 * ∑ r : Fin (P.L / 2 + 1),
        ∑ c : Fin P.L,
          if z ∈ ringBall P.L c r.val then
            opNorm (transportShell P h s (c, r) u) *
              ∑ y ∈ ringBall P.L c r.val, ((1 + (ringDist P.L y z : ℝ)) ^ 3)
          else 0 := by
    have h1 : ∀ y : Fin P.L,
        ((1 + (ringDist P.L y z : ℝ)) ^ 3) *
          (4 * ∑ zr : Fin P.L × Fin (P.L / 2 + 1),
            if y ∈ ringBall P.L zr.1 zr.2.val ∧ z ∈ ringBall P.L zr.1 zr.2.val
            then opNorm (transportShell P h s zr u) else 0) =
        ∑ zr : Fin P.L × Fin (P.L / 2 + 1),
          4 * (((1 + (ringDist P.L y z : ℝ)) ^ 3) *
            if y ∈ ringBall P.L zr.1 zr.2.val ∧ z ∈ ringBall P.L zr.1 zr.2.val
            then opNorm (transportShell P h s zr u) else 0) := by
      intro y; rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl (fun _ _ => by ring)
    simp_rw [h1]
    rw [Finset.sum_comm, Fintype.sum_prod_type, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun r _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun c _ => ?_)
    rw [← Finset.mul_sum]; congr 1
    by_cases hz : z ∈ ringBall P.L c r.val
    · simp only [hz, and_true, ↓reduceIte, mul_ite, mul_zero]
      rw [Finset.mul_sum, ← Finset.sum_filter]
      have hfilt : Finset.univ.filter (fun y => y ∈ ringBall P.L c r.val) = ringBall P.L c r.val := by
        ext y; simp
      rw [hfilt]; refine Finset.sum_congr rfl (fun y _ => by ring)
    · simp [hz]
  rw [hswap, Fin.sum_univ_succ]
  have hr0 :
      ∑ c : Fin P.L, (if z ∈ ringBall P.L c 0 then
        opNorm (transportShell P h s (c, ⟨0, Nat.zero_lt_succ _⟩) u) *
          ∑ y ∈ ringBall P.L c 0, ((1 + (ringDist P.L y z : ℝ)) ^ 3)
      else 0) ≤ P.ε * flowConstB P.M h := by
    rw [Finset.sum_eq_single z]
    · simp only [ringBall_zero, Finset.mem_singleton, ↓reduceIte, Finset.sum_singleton,
        ringDist_self, Nat.cast_zero, add_zero, one_pow, mul_one]
      unfold transportShell
      rw [filterDerivOp_clamp01_eq_self P hh hsu]
      exact le_trans (opNorm_ballShell_zero_le P.D hD z _) (hedge_bounds (s - u) hsu z).2.1
    · intro c _ hcz
      simp [ringBall_zero, Ne.symm hcz]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  have hr_succ : ∀ r : Fin (P.L / 2),
      ∑ c : Fin P.L, (if z ∈ ringBall P.L c (r.val + 1) then
        opNorm (transportShell P h s (c, r.succ) u) *
          ∑ y ∈ ringBall P.L c (r.val + 1), ((1 + (ringDist P.L y z : ℝ)) ^ 3)
      else 0) ≤
      2 * P.ε * flowConstB P.M h *
        (((2 * ((r.val + 1 : ℕ) : ℝ) + 1) ^ 5) / (((r.val + 1 : ℕ) : ℝ) ^ 7)) := by
    intro r
    have hfilt :
        ∑ c : Fin P.L, (if z ∈ ringBall P.L c (r.val + 1) then
          opNorm (transportShell P h s (c, r.succ) u) *
            ∑ y ∈ ringBall P.L c (r.val + 1), ((1 + (ringDist P.L y z : ℝ)) ^ 3)
        else 0) =
        ∑ c ∈ ringBall P.L z (r.val + 1),
          opNorm (transportShell P h s (c, r.succ) u) *
            ∑ y ∈ ringBall P.L c (r.val + 1), ((1 + (ringDist P.L y z : ℝ)) ^ 3) := by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext c; simp [mem_ringBall, ringDist_comm]
    rw [hfilt]
    have hterm : ∀ c ∈ ringBall P.L z (r.val + 1),
        opNorm (transportShell P h s (c, r.succ) u) *
          ∑ y ∈ ringBall P.L c (r.val + 1), ((1 + (ringDist P.L y z : ℝ)) ^ 3) ≤
        (2 * P.ε * flowConstB P.M h / (((r.val + 1 : ℕ) : ℝ) ^ 7)) *
          ((2 * ((r.val + 1 : ℕ) : ℝ) + 1) ^ 4) := by
      intro c hc
      rw [mem_ringBall] at hc
      have hshell : opNorm (transportShell P h s (c, r.succ) u) ≤
          2 * P.ε * flowConstB P.M h / (((r.val + 1 : ℕ) : ℝ) ^ 7) := by
        unfold transportShell
        rw [filterDerivOp_clamp01_eq_self P hh hsu]
        have h1 := opNorm_ballShell_succ_le P.D hD c r.val
          (filterDerivOp h (P.H_isHermitian (s - u)) (embedEdgeGeneral hL0 P.D c (P.Vterm c)))
        have h2 := (hedge_bounds (s - u) hsu c).2.2.2
        have hmul := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 2 / (((r.val + 1 : ℕ) : ℝ) ^ 7))
        calc opNorm _ ≤ _ := h1
          _ ≤ 2 / (((r.val + 1 : ℕ) : ℝ) ^ 7) * (P.ε * flowConstB P.M h) := hmul
          _ = 2 * P.ε * flowConstB P.M h / (((r.val + 1 : ℕ) : ℝ) ^ 7) := by ring
      have hysum : ∑ y ∈ ringBall P.L c (r.val + 1), ((1 + (ringDist P.L y z : ℝ)) ^ 3) ≤
          (2 * ((r.val + 1 : ℕ) : ℝ) + 1) ^ 4 := by
        have hy_pt : ∀ y ∈ ringBall P.L c (r.val + 1),
            (1 + (ringDist P.L y z : ℝ)) ^ 3 ≤ (2 * ((r.val + 1 : ℕ) : ℝ) + 1) ^ 3 := by
          intro y hy
          rw [mem_ringBall] at hy
          have htri : ringDist P.L y z ≤ 2 * (r.val + 1) := by
            have h1 := ringDist_triangle P.L y c z
            rw [ringDist_comm P.L y c] at h1
            rw [ringDist_comm P.L c z] at h1
            omega
          have hcast : (ringDist P.L y z : ℝ) ≤ 2 * ((r.val + 1 : ℕ) : ℝ) := by exact_mod_cast htri
          exact pow_le_pow_left₀ (by positivity) (by linarith) 3
        have hc_card : ((ringBall P.L c (r.val + 1)).card : ℝ) ≤ 2 * ((r.val + 1 : ℕ) : ℝ) + 1 := by
          exact_mod_cast card_ringBall_le hL0 c (r.val + 1)
        calc ∑ y ∈ ringBall P.L c (r.val + 1), ((1 + (ringDist P.L y z : ℝ)) ^ 3)
            ≤ ∑ _y ∈ ringBall P.L c (r.val + 1), ((2 * ((r.val + 1 : ℕ) : ℝ) + 1) ^ 3) :=
              Finset.sum_le_sum hy_pt
          _ = ((ringBall P.L c (r.val + 1)).card : ℝ) * ((2 * ((r.val + 1 : ℕ) : ℝ) + 1) ^ 3) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (2 * ((r.val + 1 : ℕ) : ℝ) + 1) * ((2 * ((r.val + 1 : ℕ) : ℝ) + 1) ^ 3) :=
              mul_le_mul_of_nonneg_right hc_card (by positivity)
          _ = (2 * ((r.val + 1 : ℕ) : ℝ) + 1) ^ 4 := by ring
      exact mul_le_mul hshell hysum
        (Finset.sum_nonneg (fun _ _ => by positivity))
        (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) P.hε) (by linarith)) (by positivity))
    have hcard_z : ((ringBall P.L z (r.val + 1)).card : ℝ) ≤ 2 * ((r.val + 1 : ℕ) : ℝ) + 1 := by
      exact_mod_cast card_ringBall_le hL0 z (r.val + 1)
    calc ∑ c ∈ ringBall P.L z (r.val + 1),
          opNorm (transportShell P h s (c, r.succ) u) *
            ∑ y ∈ ringBall P.L c (r.val + 1), ((1 + (ringDist P.L y z : ℝ)) ^ 3)
        ≤ ((ringBall P.L z (r.val + 1)).card : ℝ) *
            ((2 * P.ε * flowConstB P.M h / (((r.val + 1 : ℕ) : ℝ) ^ 7)) *
              ((2 * ((r.val + 1 : ℕ) : ℝ) + 1) ^ 4)) := by
          calc _ ≤ ∑ _c ∈ ringBall P.L z (r.val + 1), _ := Finset.sum_le_sum hterm
            _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 * ((r.val + 1 : ℕ) : ℝ) + 1) *
            ((2 * P.ε * flowConstB P.M h / (((r.val + 1 : ℕ) : ℝ) ^ 7)) *
              ((2 * ((r.val + 1 : ℕ) : ℝ) + 1) ^ 4)) :=
          mul_le_mul_of_nonneg_right hcard_z
            (mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) P.hε) (by linarith)) (by positivity)) (by positivity))
      _ = 2 * P.ε * flowConstB P.M h *
            (((2 * ((r.val + 1 : ℕ) : ℝ) + 1) ^ 5) / (((r.val + 1 : ℕ) : ℝ) ^ 7)) := by ring
  have hsum_succ :
      ∑ r : Fin (P.L / 2),
        ∑ c : Fin P.L, (if z ∈ ringBall P.L c (r.val + 1) then
          opNorm (transportShell P h s (c, r.succ) u) *
            ∑ y ∈ ringBall P.L c (r.val + 1), ((1 + (ringDist P.L y z : ℝ)) ^ 3)
        else 0) ≤
      2 * P.ε * flowConstB P.M h * 486 := by
    calc _ ≤ ∑ r : Fin (P.L / 2), 2 * P.ε * flowConstB P.M h *
            (((2 * ((r.val + 1 : ℕ) : ℝ) + 1) ^ 5) / (((r.val + 1 : ℕ) : ℝ) ^ 7)) :=
          Finset.sum_le_sum (fun r _ => hr_succ r)
      _ = 2 * P.ε * flowConstB P.M h *
            ∑ r ∈ Finset.range (P.L / 2),
              (((2 * ((r + 1 : ℕ) : ℝ) + 1) ^ 5) / (((r + 1 : ℕ) : ℝ) ^ 7)) := by
          rw [← Finset.mul_sum]
          congr 1
          exact Fin.sum_univ_eq_sum_range (fun r => ((2 * ((r + 1 : ℕ) : ℝ) + 1) ^ 5) / (((r + 1 : ℕ) : ℝ) ^ 7)) (P.L / 2)
      _ ≤ 2 * P.ε * flowConstB P.M h * 486 :=
          mul_le_mul_of_nonneg_left (transport_series_bound (P.L / 2))
            (mul_nonneg (mul_nonneg (by norm_num) P.hε) (by linarith))
  have hεB_nn : 0 ≤ P.ε * flowConstB P.M h := mul_nonneg P.hε (by linarith)
  simp only [Fin.val_zero, Fin.val_succ]
  change 4 * ((∑ c : Fin P.L, if z ∈ ringBall P.L c 0 then
        opNorm (transportShell P h s (c, ⟨0, Nat.zero_lt_succ _⟩) u) *
          ∑ y ∈ ringBall P.L c 0, ((1 + (ringDist P.L y z : ℝ)) ^ 3)
      else 0) +
    ∑ r : Fin (P.L / 2), ∑ c : Fin P.L, if z ∈ ringBall P.L c (r.val + 1) then
        opNorm (transportShell P h s (c, r.succ) u) *
          ∑ y ∈ ringBall P.L c (r.val + 1), ((1 + (ringDist P.L y z : ℝ)) ^ 3)
      else 0) ≤ 4000 * P.ε * flowConstB P.M h
  linarith

theorem transportShell_continuous (P : ProductFrameRing) {h : ℝ} (hh : 0 < h) (s : ℝ)
    (zr : Fin P.L × Fin (P.L / 2 + 1)) :
    Continuous (transportShell P h s zr) := by
  let hL0 : 0 < P.L := Nat.lt_of_lt_of_le (Nat.succ_pos 2) P.hL
  have hD : ∀ w, 0 < P.D w := fun w => Nat.lt_of_lt_of_le Nat.zero_lt_one (P.hD_pos w)
  have hcont_D : Continuous (fun t : ℝ =>
      filterDerivOp h (P.H_isHermitian (clamp01 (s - t))) (embedEdgeGeneral hL0 P.D zr.1 (P.Vterm zr.1))) := by
    rw [Metric.continuous_iff]
    intro t₀ ε hε
    let Vz := embedEdgeGeneral hL0 P.D zr.1 (P.Vterm zr.1)
    let Lc : ℝ := (2 * ∫ u : ℝ, |u| * |filterPrimW h u|) * opNorm P.V * opNorm Vz
    have hLc_nn : 0 ≤ Lc :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num)
        (integral_nonneg (fun u => mul_nonneg (abs_nonneg _) (abs_nonneg _)))) (opNorm_nonneg _))
        (opNorm_nonneg _)
    refine ⟨ε / (Lc + 1), div_pos hε (by linarith), fun t ht => ?_⟩
    rw [Real.dist_eq] at ht
    rw [dist_eq_norm, l2_norm_eq_opNorm]
    have hlip := opNorm_filterDerivOp_sub_le hh (P.H_isHermitian (clamp01 (s - t)))
      (P.H_isHermitian (clamp01 (s - t₀))) Vz
    have hHdiff : P.H (clamp01 (s - t)) - P.H (clamp01 (s - t₀)) =
        ((clamp01 (s - t) - clamp01 (s - t₀) : ℝ) : ℂ) • P.V := by
      unfold ProductFrameRing.H; push_cast; rw [sub_smul]; abel
    rw [hHdiff, opNorm_smul, Complex.norm_real, Real.norm_eq_abs] at hlip
    have hclamp_lip : |clamp01 (s - t) - clamp01 (s - t₀)| ≤ |t - t₀| := by
      calc |clamp01 (s - t) - clamp01 (s - t₀)|
          ≤ |(s - t) - (s - t₀)| := abs_clamp01_sub_le (s - t) (s - t₀)
        _ = |t - t₀| := by rw [show (s - t) - (s - t₀) = -(t - t₀) by ring, abs_neg]
    have hbound : opNorm (filterDerivOp h (P.H_isHermitian (clamp01 (s - t))) Vz -
        filterDerivOp h (P.H_isHermitian (clamp01 (s - t₀))) Vz) ≤ Lc * |t - t₀| := by
      have hmul := mul_le_mul_of_nonneg_left hclamp_lip hLc_nn
      have hrew : (2 * ∫ u : ℝ, |u| * |filterPrimW h u|) * (|clamp01 (s - t) - clamp01 (s - t₀)| * opNorm P.V) * opNorm Vz =
          Lc * |clamp01 (s - t) - clamp01 (s - t₀)| := by dsimp only [Lc]; ring
      linarith
    have hlt : Lc * |t - t₀| < (Lc + 1) * (ε / (Lc + 1)) := by
      calc Lc * |t - t₀| ≤ (Lc + 1) * |t - t₀| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
        _ < (Lc + 1) * (ε / (Lc + 1)) := mul_lt_mul_of_pos_left ht (by linarith)
    rw [mul_div_cancel₀ _ (by linarith)] at hlt
    exact lt_of_le_of_lt hbound hlt
  have hcont_ball : ∀ (r : ℕ), Continuous (fun A : Matrix ((y : Fin P.L) → Fin (P.D y)) ((y : Fin P.L) → Fin (P.D y)) ℂ =>
      ballExpect P.D zr.1 r A) := by
    intro r
    rw [Metric.continuous_iff]
    intro A ε hε
    refine ⟨ε, hε, fun B hB => ?_⟩
    rw [dist_eq_norm, l2_norm_eq_opNorm] at hB ⊢
    unfold ballExpect
    rw [← traceOutList_sub]
    exact lt_of_le_of_lt (opNorm_traceOutList_le P.D hD _ _) hB
  have hcont_shell : Continuous (fun A => ballShell P.D zr.1 zr.2.val A) := by
    cases zr.2.val with
    | zero => exact hcont_ball 0
    | succ r' => exact (hcont_ball (r' + 1)).fun_sub (hcont_ball r')
  exact hcont_shell.comp hcont_D

private noncomputable def transportY (P : ProductFrameRing) (h s t : ℝ) :
    Matrix ((y : Fin P.L) → Fin (P.D y)) ((y : Fin P.L) → Fin (P.D y)) ℂ :=
  (flowUnitary P h (s - t))ᴴ * flowUnitary P h s

private theorem transportY_props (P : ProductFrameRing) {h : ℝ} (hh : 0 < h)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    transportY P h s 0 = 1 ∧
    transportY P h s s = flowUnitary P h s ∧
    (∀ t ∈ Set.Icc (0 : ℝ) s,
      transportY P h s t * (transportY P h s t)ᴴ = 1 ∧
      (transportY P h s t)ᴴ * transportY P h s t = 1) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) s,
      HasDerivAt (transportY P h s)
        (Complex.I • ((((0 : ℝ) : ℂ) • 1 + ∑ zr : Fin P.L × Fin (P.L / 2 + 1), transportShell P h s zr t) *
          transportY P h s t)) t) := by
  rcases flowUnitary_props P hh with ⟨hU0, _hU_cont, hU_deriv, hU_unit⟩
  have hY0 : transportY P h s 0 = 1 := by
    dsimp only [transportY]; rw [sub_zero]; exact (hU_unit s).2
  have hYs : transportY P h s s = flowUnitary P h s := by
    dsimp only [transportY]; rw [sub_self, hU0, Matrix.conjTranspose_one, Matrix.one_mul]
  have hY_unit : ∀ t ∈ Set.Icc (0 : ℝ) s,
      transportY P h s t * (transportY P h s t)ᴴ = 1 ∧
      (transportY P h s t)ᴴ * transportY P h s t = 1 := by
    intro t _
    dsimp only [transportY]
    have hu1 := hU_unit (s - t)
    have hu2 := hU_unit s
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    constructor
    · calc (flowUnitary P h (s - t))ᴴ * flowUnitary P h s * ((flowUnitary P h s)ᴴ * flowUnitary P h (s - t))
          = (flowUnitary P h (s - t))ᴴ * (flowUnitary P h s * (flowUnitary P h s)ᴴ) * flowUnitary P h (s - t) := by
              simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hu2.1, Matrix.mul_one, hu1.2]
    · calc (flowUnitary P h s)ᴴ * flowUnitary P h (s - t) * ((flowUnitary P h (s - t))ᴴ * flowUnitary P h s)
          = (flowUnitary P h s)ᴴ * (flowUnitary P h (s - t) * (flowUnitary P h (s - t))ᴴ) * flowUnitary P h s := by
              simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hu1.1, Matrix.mul_one, hu2.2]
  have hK_sum : ∀ t ∈ Set.Icc (0 : ℝ) s,
      filterDerivOp h (P.H_isHermitian (s - t)) P.V = ∑ zr : Fin P.L × Fin (P.L / 2 + 1), transportShell P h s zr t := by
    intro t ht
    have hst : s - t ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1, hs.2]⟩
    unfold ProductFrameRing.V
    rw [filterDerivOp_add hh, filterDerivOp_scalar hh, zero_add, filterDerivOp_sum hh]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun z _ => ?_)
    dsimp only [transportShell]
    simp_rw [filterDerivOp_clamp01_eq_self P hh hst]
    exact (sum_ballShell_eq P.D z _).symm
  have hY_deriv : ∀ t ∈ Set.Icc (0 : ℝ) s,
      HasDerivAt (transportY P h s)
        (Complex.I • ((((0 : ℝ) : ℂ) • 1 + ∑ zr : Fin P.L × Fin (P.L / 2 + 1), transportShell P h s zr t) *
          transportY P h s t)) t := by
    intro t ht
    have hst : s - t ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1, hs.2]⟩
    have hdU := hU_deriv (s - t) hst
    have hdU_star : HasDerivAt (fun u => (flowUnitary P h u)ᴴ)
        (-Complex.I • (filterDerivOp h (P.H_isHermitian (s - t)) P.V * (flowUnitary P h (s - t))ᴴ)) (s - t) := by
      have hd := hasDerivAt_conjTranspose hdU
      have hVherm : (filterDerivOp h (P.H_isHermitian (s - t)) P.V).IsHermitian := by
        have h1 := flowGenerator_isHermitian P hh (s - t)
        unfold flowGenerator at h1
        rwa [filterDerivOp_clamp01_eq_self P hh hst] at h1
      have hsimp : (Complex.I • (flowUnitary P h (s - t) * filterDerivOp h (P.H_isHermitian (s - t)) P.V))ᴴ =
          -Complex.I • (filterDerivOp h (P.H_isHermitian (s - t)) P.V * (flowUnitary P h (s - t))ᴴ) := by
        rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, hVherm.eq]; simp
      rwa [hsimp] at hd
    have hcomp := hdU_star.scomp t ((hasDerivAt_const t s).sub (hasDerivAt_id t))
    have hmul := hcomp.mul_const (flowUnitary P h s)
    have hsimp :
        (((0 : ℝ) - 1) • (-Complex.I • (filterDerivOp h (P.H_isHermitian (s - t)) P.V * (flowUnitary P h (s - t))ᴴ))) *
          flowUnitary P h s =
        Complex.I • ((((0 : ℝ) : ℂ) • 1 + ∑ zr : Fin P.L × Fin (P.L / 2 + 1), transportShell P h s zr t) *
          transportY P h s t) := by
      rw [zero_sub, neg_one_smul, neg_smul, neg_neg, Matrix.smul_mul, Matrix.mul_assoc, ← hK_sum t ht]
      simp [transportY]
    exact hmul.congr_deriv hsimp
  exact ⟨hY0, hYs, hY_unit, hY_deriv⟩

/-- **Equation (9) (Transported filtered edge bounds):**
if `4000 * P.ε * flowConstB P.M h < 1` (which also implies `P.ε ≤ 1`), then for every
`s ∈ [0, 1]` and every `x : Fin P.L`, letting
`A_x = flowUnitary P h s * filterOp h (P.H_isHermitian s) (embedEdge V_x) * (flowUnitary P h s)ᴴ`,
we have `opNorm A_x ≤ P.ε * flowConstB P.M h` and
`∑ y, (1 + ringDist P.L x y)^3 * siteCommNorm P.D y A_x ≤ 3 * P.ε * flowConstB P.M h`. -/
theorem transport_eq9_bounds (P : ProductFrameRing) {h : ℝ} (hh : 0 < h)
    (h4000 : 4000 * P.ε * flowConstB P.M h < 1)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (x : Fin P.L) :
    let hL0 := Nat.lt_of_lt_of_le (Nat.succ_pos 2) P.hL
    let Vx := embedEdgeGeneral hL0 P.D x (P.Vterm x)
    let Ax := flowUnitary P h s * filterOp h (P.H_isHermitian s) Vx * (flowUnitary P h s)ᴴ
    opNorm Ax ≤ P.ε * flowConstB P.M h ∧
    ∑ y : Fin P.L, ((1 + (ringDist P.L x y : ℝ)) ^ 3) * siteCommNorm P.D y Ax ≤
      3 * P.ε * flowConstB P.M h := by
  dsimp only
  let hL0 : 0 < P.L := Nat.lt_of_lt_of_le (Nat.succ_pos 2) P.hL
  have hD : ∀ z, 0 < P.D z := fun z => Nat.lt_of_lt_of_le Nat.zero_lt_one (P.hD_pos z)
  have hB_ge1 : 1 ≤ flowConstB P.M h := by
    unfold flowConstB
    have h1 : 1 ≤ 1 + 24 / h := by linarith [div_pos (by norm_num : (0 : ℝ) < 24) hh]
    have h2' : 0 ≤ 1152 * (P.M + 1) / h :=
      div_nonneg (mul_nonneg (by norm_num) (by linarith [P.hM])) (le_of_lt hh)
    have h2 : 1 ≤ (1 + 1152 * (P.M + 1) / h) ^ 8 := one_le_pow₀ (by linarith)
    nlinarith
  have hε_le1 : P.ε ≤ 1 := by
    have h4000_ge : 4000 * P.ε * 1 ≤ 4000 * P.ε * flowConstB P.M h :=
      mul_le_mul_of_nonneg_left hB_ge1 (mul_nonneg (by norm_num) P.hε)
    linarith
  have hedge_s := P.filterOp_and_deriv_edge_bounds hh hε_le1 hs x
  rcases flowUnitary_props P hh with ⟨_hU0, _hU_cont, _hU_deriv, hU_unit⟩
  have hAx_norm :
      opNorm (flowUnitary P h s * filterOp h (P.H_isHermitian s) (embedEdgeGeneral hL0 P.D x (P.Vterm x)) *
        (flowUnitary P h s)ᴴ) ≤ P.ε * flowConstB P.M h := by
    rw [opNorm_conj_unitary (hU_unit s).1 (hU_unit s).2]
    exact hedge_s.1
  refine ⟨hAx_norm, ?_⟩
  rcases transportY_props P hh hs with ⟨hY0, hYs, hY_unit, hY_deriv⟩
  have hb_nn : 0 ≤ 4000 * P.ε * flowConstB P.M h :=
    mul_nonneg (mul_nonneg (by norm_num) P.hε) (by linarith)
  have hprop := weighted_siteCommNorm_propagation P.D hD
    (Finset.univ : Finset (Fin P.L × Fin (P.L / 2 + 1)))
    (fun zr => ringBall P.L zr.1 zr.2.val) (transportShell P h s) (fun _ : ℝ => (0 : ℝ)) hs.1
    (fun zr _ => (transportShell_continuous P hh s zr).continuousOn)
    (fun zr _ u _ => ballShell_isSupportedOn P.D zr.1 zr.2.val _)
    (fun zr _ u _ => by
      unfold transportShell
      exact ballShell_isHermitian P.D zr.1 zr.2.val
        (filterDerivOp_isHermitian hh _ (embedEdgeGeneral_isHermitian hL0 P.D zr.1 (P.hV_herm zr.1))))
    (transportY P h s) hY0 hY_unit hY_deriv
    (fun r : ℕ => ((1 + (r : ℝ)) ^ 3))
    (fun _ => by positivity)
    (fun a b hab => pow_le_pow_left₀ (by positivity) (by exact_mod_cast Nat.add_le_add_left hab 1) 3)
    (fun a b => by
      rw [← mul_pow]
      refine pow_le_pow_left₀ (by positivity) ?_ 3
      push_cast; nlinarith)
    hb_nn
    (fun u hu z => transport_rate_bound P hh hε_le1 hB_ge1 hs hu z)
    x (filterOp h (P.H_isHermitian s) (embedEdgeGeneral hL0 P.D x (P.Vterm x))) s ⟨hs.1, le_rfl⟩
  rw [hYs] at hprop
  have hL3_le_L7 :
      ∑ y : Fin P.L, ((1 + (ringDist P.L x y : ℝ)) ^ 3) *
        siteCommNorm P.D y (filterOp h (P.H_isHermitian s) (embedEdgeGeneral hL0 P.D x (P.Vterm x))) ≤
      P.ε * flowConstB P.M h := by
    refine le_trans (Finset.sum_le_sum (fun y _ => ?_)) hedge_s.2.2.1
    have hpow : (1 + (ringDist P.L x y : ℝ)) ^ 3 ≤ (1 + (ringDist P.L x y : ℝ)) ^ 7 :=
      pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) (ringDist P.L x y)]) (by omega)
    exact mul_le_mul_of_nonneg_right hpow (siteCommNorm_nonneg P.D y _)
  have hexp_le3 : Real.exp (4000 * P.ε * flowConstB P.M h * s) ≤ 3 := by
    have h1 : 4000 * P.ε * flowConstB P.M h * s ≤ 1 := by
      have hnn : 0 ≤ 4000 * P.ε * flowConstB P.M h := mul_nonneg (mul_nonneg (by norm_num) P.hε) (by linarith)
      nlinarith [hs.2]
    exact le_trans (Real.exp_le_exp.mpr h1) (le_of_lt (lt_trans Real.exp_one_lt_d9 (by norm_num)))
  have hmul := mul_le_mul hL3_le_L7 hexp_le3 (le_of_lt (Real.exp_pos _)) (mul_nonneg P.hε (by linarith))
  exact le_trans hprop (hmul.trans_eq (by ring))

end UniqueGroundState1DSpectralGap
