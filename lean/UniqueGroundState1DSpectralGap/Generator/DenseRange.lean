-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import UniqueGroundState1DSpectralGap.Joining.Purity

@[expose] public section

namespace UniqueGroundState1DSpectralGap

open scoped BigOperators Matrix ComplexOrder Kronecker
open Filter Topology

/-! # The Hamiltonian plus one has dense range on the local vectors

For a local operator `x` a polynomial in the commutator with the Hamiltonian gives a local operator `y` with
`[H, y] Ω + y Ω ≈ x Ω`. The estimate is proved on long rings, uniformly in their length. -/

namespace Generator

/-- The function `1 / (1 + |t|)`. -/
noncomputable def res (t : ℝ) : ℝ := 1 / (1 + |t|)

theorem res_continuous : Continuous res := by
  unfold res
  exact continuous_const.div (continuous_const.add continuous_abs) fun t => by positivity

theorem res_abs_le (t : ℝ) : |res t| ≤ 1 := by
  unfold res
  rw [abs_of_nonneg (by positivity), div_le_one (by positivity)]
  linarith [abs_nonneg t]

open Spectralcut in
/-- A polynomial that approximates `1 / (1 + t)` with an exponential weight almost inverts `A + 1` on vectors with factorial
growth. -/
theorem approx_inverse {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) (hA : A.PosSemidef) (v : ι → ℂ)
    (C c a e : ℝ) (hC : 0 ≤ C) (hc : 0 ≤ c) (ha : 0 < a) (hac : 8 * a * c ≤ 1) (he : 0 ≤ e)
    (hv : ∀ j : ℕ, vecNorm (A ^ j *ᵥ v) ≤ C * c ^ j * (j.factorial : ℝ))
    (P : Polynomial ℝ) (hP : ∀ t, |res t - P.eval t| ≤ e * Real.exp (a * |t|)) :
    vecNorm (A *ᵥ (Polynomial.aeval A P *ᵥ v) + Polynomial.aeval A P *ᵥ v - v) ≤ 2 * C * e * (1 + 1 / a) := by
  have hS := sum_exp_mul_coef_le hA v C c a hC hc ha hac hv
  have hm : ∀ i, 0 ≤ hA.1.eigenvalues i := hA.eigenvalues_nonneg
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp ?_
  change vecNorm _ ^ 2 ≤ _
  rw [vecNorm_sq_eq_sum_coef hA.1]
  have hterm : ∀ i, ‖coef hA.1 i (A *ᵥ (Polynomial.aeval A P *ᵥ v) + Polynomial.aeval A P *ᵥ v - v)‖ ^ 2 ≤
      (e * (1 + 1 / a)) ^ 2 * (Real.exp (4 * a * hA.1.eigenvalues i) * ‖coef hA.1 i v‖ ^ 2) := by
    intro i
    have hi := hm i
    set t := hA.1.eigenvalues i with ht
    have h1 : coef hA.1 i (A *ᵥ (Polynomial.aeval A P *ᵥ v) + Polynomial.aeval A P *ᵥ v - v) =
        (((1 + t) * (P.eval t - res t) : ℝ) : ℂ) * coef hA.1 i v := by
      rw [coef_sub, coef_add, coef_mulVec, coef_aeval hA.1 A hA.1.eigenvalues (coef_mulVec hA.1), ← ht]
      have h2 : (1 + t) * res t = 1 := by
        unfold res
        rw [abs_of_nonneg hi]
        field_simp
      have h3 : (1 + t) * (P.eval t - res t) = t * P.eval t + P.eval t - 1 := by linear_combination -h2
      rw [h3]
      push_cast
      ring
    have h2 := hP t
    rw [abs_sub_comm, abs_of_nonneg hi] at h2
    have h3 : 1 + t ≤ (1 + 1 / a) * Real.exp (a * t) := by
      have h4 := Real.add_one_le_exp (a * t)
      have h5 : (0 : ℝ) ≤ a * t := by positivity
      have h6 : t = 1 / a * (a * t) := by field_simp
      have h7 : 1 / a * (a * t) ≤ 1 / a * Real.exp (a * t) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      linarith
    have h4 : |(1 + t) * (P.eval t - res t)| ≤ e * (1 + 1 / a) * Real.exp (2 * (a * t)) := by
      rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 + t)]
      calc (1 + t) * |P.eval t - res t| ≤ ((1 + 1 / a) * Real.exp (a * t)) * (e * Real.exp (a * t)) :=
            mul_le_mul h3 h2 (abs_nonneg _) (by positivity)
        _ = e * (1 + 1 / a) * Real.exp (2 * (a * t)) := by rw [two_mul (a * t), Real.exp_add]; ring
    rw [h1, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    calc |(1 + t) * (P.eval t - res t)| ^ 2 ≤ (e * (1 + 1 / a) * Real.exp (2 * (a * t))) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) h4 2
      _ = (e * (1 + 1 / a)) ^ 2 * Real.exp (4 * a * t) := by
          rw [mul_pow, ← Real.exp_nat_mul]
          congr 2
          push_cast
          ring
  calc _ ≤ ∑ i, (e * (1 + 1 / a)) ^ 2 * (Real.exp (4 * a * hA.1.eigenvalues i) * ‖coef hA.1 i v‖ ^ 2) :=
        Finset.sum_le_sum fun i _ => hterm i
    _ = (e * (1 + 1 / a)) ^ 2 * ∑ i, Real.exp (4 * a * hA.1.eigenvalues i) * ‖coef hA.1 i v‖ ^ 2 := by rw [Finset.mul_sum]
    _ ≤ (e * (1 + 1 / a)) ^ 2 * (4 * C ^ 2) := by gcongr
    _ = (2 * C * e * (1 + 1 / a)) ^ 2 := by ring

open Purity2

variable (spec : SpinChainSpec) {m : ℕ} (x : LocalObs spec.d m)

/-- The operator of `[H, y] Ω + y Ω - x Ω`, where `y` lives on a window with `j` more sites on both sides. -/
def defect (j : ℕ) (y : LocalObs spec.d (j + m + j)) : LocalObs spec.d ((spec.r - 1) + (j + m + j) + (spec.r - 1)) :=
  localCommutator spec (j + m + j) y + shiftEmbed (spec.r - 1) (j + m + j) (spec.r - 1) (y - shiftEmbed j m j x)

open scoped Matrix.Norms.L2Operator in
theorem ring_defect (a e : ℝ) (ha : 0 < a) (hac : 8 * a * (4 * entrySum spec.p * (spec.r : ℝ) ^ 2) ≤ 1) (he : 0 ≤ e)
    (P : Polynomial ℝ) (hP : ∀ t, |res t - P.eval t| ≤ e * Real.exp (a * |t|)) (n : ℕ) (hn : 1 ≤ n) (off : ℕ)
    (h : off + ((spec.r - 1) + (P.natDegree * (spec.r - 1) + m + P.natDegree * (spec.r - 1)) + (spec.r - 1)) ≤ n)
    (h1 : spec.r ≤ off)
    (h2 : off + ((spec.r - 1) + (P.natDegree * (spec.r - 1) + m + P.natDegree * (spec.r - 1)) + (spec.r - 1)) + spec.r ≤ n)
    (ψ : (Fin n → Fin spec.d) → ℂ) (hψ1 : star ψ ⬝ᵥ ψ = 1)
    (hψ : ringHamiltonian spec n (Nat.lt_of_lt_of_le Nat.zero_lt_one hn) (OnSiteSymmetry.one spec) *ᵥ ψ =
      (ringGroundEnergy spec n hn (OnSiteSymmetry.one spec) : ℂ) • ψ) :
    vecNorm (embedRingWindow off h (defect spec x (P.natDegree * (spec.r - 1)) (polyObs spec x P)) *ᵥ ψ) ≤
      2 * (entrySum x * 2 ^ m) * e * (1 + 1 / a) := by
  have hn0 : 0 < n := Nat.lt_of_lt_of_le Nat.zero_lt_one hn
  have hr := spec.hr
  set D := P.natDegree * (spec.r - 1) with hD
  have hoff : off + (spec.r - 1) + (D + m + D) ≤ n := by omega
  have hoff' : off + (spec.r - 1) + D + m ≤ n := by omega
  have hh := posSemidef_shift spec n hn (OnSiteSymmetry.one spec)
  have hgrow := norm_iterate_ring_comm_le spec n hn0 (by omega) (off + (spec.r - 1) + D) hoff' x
  have hY := embedRingWindow_polyObs spec x P n hn0 (OnSiteSymmetry.one spec) (off + (spec.r - 1)) hoff hoff' (by omega) (by omega)
  have hC : 0 ≤ entrySum x * 2 ^ m := mul_nonneg (entrySum_nonneg x) (by positivity)
  have hc : 0 ≤ 4 * entrySum spec.p * (spec.r : ℝ) ^ 2 := by have := entrySum_nonneg spec.p; positivity
  have hψn : vecNorm ψ = 1 := vecNorm_of_unit hψ1
  have hcomm := embedRingWindow_localCommutator spec (D + m + D) off n hn0 h1 (by omega) (OnSiteSymmetry.one spec) (polyObs spec x P)
  dsimp only at hcomm
  rw [shiftEmbed_eq_embedSubinterval, embedRingWindow_sub_window _ _ _ _ hoff] at hcomm
  set H := ringHamiltonian spec n (Nat.lt_of_lt_of_le Nat.zero_lt_one hn) (OnSiteSymmetry.one spec) with hHdef
  set E := ringGroundEnergy spec n hn (OnSiteSymmetry.one spec) with hEdef
  set X := embedRingWindow (off + (spec.r - 1) + D) hoff' x with hX
  set Y := embedRingWindow (off + (spec.r - 1)) hoff (polyObs spec x P) with hYdef
  have hv : ∀ i : ℕ, vecNorm ((H - (E : ℂ) • (1 : LocalObs spec.d n)) ^ i *ᵥ (X *ᵥ ψ)) ≤
      entrySum x * 2 ^ m * (4 * entrySum spec.p * (spec.r : ℝ) ^ 2) ^ i * (i.factorial : ℝ) := by
    intro i
    rw [← iterate_comm_mulVec X hψ i]
    refine (vecNorm_mulVec_le_norm _ _).trans ?_
    rw [hψn, mul_one]
    exact hgrow i
  have key := approx_inverse _ hh (X *ᵥ ψ) _ _ a e hC hc ha hac he hv P hP
  have hYψ : Y *ᵥ ψ = Polynomial.aeval (H - (E : ℂ) • (1 : LocalObs spec.d n)) P *ᵥ (X *ᵥ ψ) := by
    rw [hY, aeval_mulVec, Matrix.sum_mulVec]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.smul_mulVec, iterate_comm_mulVec X hψ]
  have hZ : embedRingWindow off h (defect spec x D (polyObs spec x P)) = (H * Y - Y * H) + (Y - X) := by
    unfold defect
    rw [← embedSubinterval_eq_embedRingWindow, embedSubinterval_add, embedSubinterval_eq_embedRingWindow,
      embedSubinterval_eq_embedRingWindow, shiftEmbed_eq_embedSubinterval, embedRingWindow_sub_window _ _ _ _ hoff,
      embedRingWindow_sub, shiftEmbed_eq_embedSubinterval, embedRingWindow_sub_window _ _ _ _ hoff', ← hX, ← hYdef]
    exact congrArg (· + (Y - X)) hcomm.symm
  rw [← hYψ] at key
  rw [hZ]
  refine le_of_eq_of_le (congrArg vecNorm ?_) key
  rw [Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hψ, Matrix.mulVec_smul,
    Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
  abel

end Generator

open Generator Purity2 in
/-- **Dense range.** For every local operator `x` and every `θ > 0` there is a local operator `y` on a larger window with
`‖[H, y] Ω + y Ω - x Ω‖² ≤ θ`. -/
theorem exists_local_resolvent (spec : SpinChainSpec) (ω : InfiniteLineState spec.d) (hω : IsGroundState spec ω)
    (huniq : HasUniqueGroundState spec) (a : ℤ) (m : ℕ) (x : LocalObs spec.d m) (θ : ℝ) (hθ : 0 < θ) :
    ∃ (j : ℕ) (y : LocalObs spec.d (j + m + j)),
      (ω.eval (a - j - ↑(spec.r - 1)) ((spec.r - 1) + (j + m + j) + (spec.r - 1))
        ((defect spec x j y)ᴴ * defect spec x j y)).re ≤ θ := by
  classical
  have hr := spec.hr
  set C := entrySum x * 2 ^ m with hC
  set c := 4 * entrySum spec.p * (spec.r : ℝ) ^ 2 with hc
  have hc0 : 0 ≤ c := by have := entrySum_nonneg spec.p; positivity
  have hC0 : 0 ≤ C := mul_nonneg (entrySum_nonneg x) (by positivity)
  have ha : 0 < 1 / (8 * (c + 1)) := by positivity
  have hac : 8 * (1 / (8 * (c + 1))) * c ≤ 1 := by
    rw [show 8 * (1 / (8 * (c + 1))) * c = c / (c + 1) by field_simp, div_le_one (by positivity)]
    linarith
  set b := 1 / (8 * (c + 1)) with hb
  obtain ⟨e, he, heB⟩ := exists_small (B := (2 * C * (1 + 1 / b)) ^ 2) (by positivity) (half_pos hθ)
  obtain ⟨P, hP⟩ := exists_polynomial_exp_weight res res_continuous 1 res_abs_le b ha e he
  refine ⟨P.natDegree * (spec.r - 1), polyObs spec x P, ?_⟩
  rw [eval_translate hω huniq _ 0]
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = defect spec x (P.natDegree * (spec.r - 1)) (polyObs spec x P) := ⟨_, rfl⟩
  rw [← hZ]
  obtain ⟨M, hM⟩ := ring_to_line spec ω hω huniq _ (entrySum Z) 0 (θ / 2) (entrySum_nonneg _) le_rfl (half_pos hθ)
  have hN : 1 ≤ (M + spec.r) + ((spec.r - 1) + (P.natDegree * (spec.r - 1) + m + P.natDegree * (spec.r - 1)) + (spec.r - 1)) + (M + spec.r) := by omega
  have hw : (M + spec.r) + ((spec.r - 1) + (P.natDegree * (spec.r - 1) + m + P.natDegree * (spec.r - 1)) + (spec.r - 1)) ≤ (M + spec.r) + ((spec.r - 1) + (P.natDegree * (spec.r - 1) + m + P.natDegree * (spec.r - 1)) + (spec.r - 1)) + (M + spec.r) := by omega
  obtain ⟨ψ, hψ1, hψ⟩ := exists_ring_ground_vector spec _ hN (OnSiteSymmetry.one spec)
  have k1 := (hM _ hN (M + spec.r) hw (by omega) (by omega) _ ψ hψ1 hψ Z fun σ τ => norm_entry_le_entrySum Z σ τ).1
  have r1 := ring_defect spec x b e ha hac he.le P hP _ hN (M + spec.r) hw (by omega) (by omega) ψ hψ1 hψ
  rw [← hZ] at r1
  have q1 := (abs_re_sub_le k1).1
  rw [← vecNorm_sq] at q1
  have q2 := pow_le_pow_left₀ (Joinring.vecNorm_nonneg _) r1 2
  have q3 : (2 * C * e * (1 + 1 / b)) ^ 2 = (2 * C * (1 + 1 / b)) ^ 2 * e ^ 2 := by ring
  rw [q3] at q2
  exact (q1.trans (add_le_add (q2.trans heB) le_rfl)).trans (add_halves θ).le

end UniqueGroundState1DSpectralGap
