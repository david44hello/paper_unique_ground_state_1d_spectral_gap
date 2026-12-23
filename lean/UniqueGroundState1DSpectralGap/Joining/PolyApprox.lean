-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache 2.0; see LICENSE.
module

public import Mathlib

@[expose] public section

noncomputable section

namespace UniqueGroundState1DSpectralGap

open scoped BigOperators Matrix ComplexOrder Kronecker
open Filter Topology

/-! # Weighted approximation by polynomials -/

namespace Poly

/-- Approximation by complex polynomials with an exponential error weight. -/
def ExpApproximable (a : ℝ) (f : ℝ → ℂ) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ P : Polynomial ℂ, ∀ x : ℝ,
      ‖f x - P.eval (x : ℂ)‖ ≤ ε * Real.exp (a * |x|)

namespace ExpApproximable

variable {a : ℝ} {f g : ℝ → ℂ}

theorem congr (hf : ExpApproximable a f) (hfg : ∀ x, f x = g x) :
    ExpApproximable a g := by
  have hfg' : f = g := funext hfg
  rw [← hfg']
  exact hf

theorem of_polynomial (a : ℝ) (P : Polynomial ℂ) :
    ExpApproximable a (fun x => P.eval (x : ℂ)) := by
  intro ε hε
  refine ⟨P, ?_⟩
  intro x
  simpa only [sub_self, norm_zero] using
    (le_of_lt (mul_pos hε (Real.exp_pos (a * |x|))))

theorem const (a : ℝ) (c : ℂ) :
    ExpApproximable a (fun _ => c) := by
  simpa only [Polynomial.eval_C] using
    (of_polynomial a (Polynomial.C c))

theorem add (hf : ExpApproximable a f) (hg : ExpApproximable a g) :
    ExpApproximable a (fun x => f x + g x) := by
  intro ε hε
  obtain ⟨P, hP⟩ := hf (ε / 2) (by linarith)
  obtain ⟨Q, hQ⟩ := hg (ε / 2) (by linarith)
  refine ⟨P + Q, ?_⟩
  intro x
  calc
    ‖f x + g x - (P + Q).eval (x : ℂ)‖ =
        ‖(f x - P.eval (x : ℂ)) + (g x - Q.eval (x : ℂ))‖ := by
          rw [Polynomial.eval_add]
          congr 1 <;> ring
    _ ≤ ‖f x - P.eval (x : ℂ)‖ + ‖g x - Q.eval (x : ℂ)‖ :=
      norm_add_le _ _
    _ ≤ (ε / 2) * Real.exp (a * |x|) +
        (ε / 2) * Real.exp (a * |x|) :=
      add_le_add (hP x) (hQ x)
    _ = ε * Real.exp (a * |x|) := by ring

theorem const_mul (hf : ExpApproximable a f) (c : ℂ) :
    ExpApproximable a (fun x => c * f x) := by
  intro ε hε
  have hc : 0 < ‖c‖ + 1 := by positivity
  obtain ⟨P, hP⟩ := hf (ε / (‖c‖ + 1)) (div_pos hε hc)
  refine ⟨Polynomial.C c * P, ?_⟩
  intro x
  calc
    ‖c * f x - (Polynomial.C c * P).eval (x : ℂ)‖ =
        ‖c‖ * ‖f x - P.eval (x : ℂ)‖ := by
          rw [Polynomial.eval_mul, Polynomial.eval_C, ← mul_sub, norm_mul]
    _ ≤ ‖c‖ * ((ε / (‖c‖ + 1)) * Real.exp (a * |x|)) :=
      mul_le_mul_of_nonneg_left (hP x) (norm_nonneg c)
    _ ≤ (‖c‖ + 1) * ((ε / (‖c‖ + 1)) * Real.exp (a * |x|)) :=
      mul_le_mul_of_nonneg_right (by linarith)
        (le_of_lt (mul_pos (div_pos hε hc) (Real.exp_pos _)))
    _ = ε * Real.exp (a * |x|) := by
      field_simp [ne_of_gt hc] <;> ring

theorem finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ)
    (hf : ∀ i ∈ s, ExpApproximable a (f i)) :
    ExpApproximable a (fun x => ∑ i ∈ s, f i x) := by
  classical
  revert hf
  refine Finset.induction_on s ?_ ?_
  · intro _
    simpa only [Finset.sum_empty] using (const a (0 : ℂ))
  · intro i s hi ih hf
    have hs : ∀ j ∈ s, ExpApproximable a (f j) :=
      fun j hj => hf j (Finset.mem_insert_of_mem hj)
    simpa only [Finset.sum_insert hi] using
      (hf i (Finset.mem_insert_self i s)).add (ih hs)

/-- Multiplication by a function of norm at most one preserves approximation
provided that its products with polynomials are approximable. -/
theorem mul_of_polynomials (hf : ExpApproximable a f)
    (hg : ∀ x, ‖g x‖ ≤ 1)
    (hpoly : ∀ P : Polynomial ℂ,
      ExpApproximable a (fun x => g x * P.eval (x : ℂ))) :
    ExpApproximable a (fun x => g x * f x) := by
  intro ε hε
  obtain ⟨P, hP⟩ := hf (ε / 2) (by linarith)
  obtain ⟨Q, hQ⟩ := hpoly P (ε / 2) (by linarith)
  refine ⟨Q, ?_⟩
  intro x
  have hmul :
      ‖g x * f x - g x * P.eval (x : ℂ)‖ ≤
        (ε / 2) * Real.exp (a * |x|) := by
    calc
      ‖g x * f x - g x * P.eval (x : ℂ)‖ =
          ‖g x‖ * ‖f x - P.eval (x : ℂ)‖ := by
            rw [← mul_sub, norm_mul]
      _ ≤ 1 * ‖f x - P.eval (x : ℂ)‖ :=
        mul_le_mul_of_nonneg_right (hg x) (norm_nonneg _)
      _ = ‖f x - P.eval (x : ℂ)‖ := one_mul _
      _ ≤ (ε / 2) * Real.exp (a * |x|) := hP x
  calc
    ‖g x * f x - Q.eval (x : ℂ)‖ ≤
        ‖g x * f x - g x * P.eval (x : ℂ)‖ +
          ‖g x * P.eval (x : ℂ) - Q.eval (x : ℂ)‖ := by
      calc
        ‖g x * f x - Q.eval (x : ℂ)‖ =
            ‖(g x * f x - g x * P.eval (x : ℂ)) +
              (g x * P.eval (x : ℂ) - Q.eval (x : ℂ))‖ := by
                congr 1 <;> ring
        _ ≤ _ := norm_add_le _ _
    _ ≤ (ε / 2) * Real.exp (a * |x|) +
        (ε / 2) * Real.exp (a * |x|) :=
      add_le_add hmul (hQ x)
    _ = ε * Real.exp (a * |x|) := by ring

/-- Weighted limits of approximable functions are approximable. -/
theorem of_approximants
    (h : ∀ δ : ℝ, 0 < δ →
      ∃ g : ℝ → ℂ, ExpApproximable a g ∧
        ∀ x : ℝ, ‖f x - g x‖ ≤ δ * Real.exp (a * |x|)) :
    ExpApproximable a f := by
  intro ε hε
  obtain ⟨g, hg, hfg⟩ := h (ε / 2) (by linarith)
  obtain ⟨P, hP⟩ := hg (ε / 2) (by linarith)
  refine ⟨P, ?_⟩
  intro x
  calc
    ‖f x - P.eval (x : ℂ)‖ ≤
        ‖f x - g x‖ + ‖g x - P.eval (x : ℂ)‖ := by
      calc
        ‖f x - P.eval (x : ℂ)‖ =
            ‖(f x - g x) + (g x - P.eval (x : ℂ))‖ := by
              congr 1 <;> ring
        _ ≤ _ := norm_add_le _ _
    _ ≤ (ε / 2) * Real.exp (a * |x|) +
        (ε / 2) * Real.exp (a * |x|) :=
      add_le_add (hfg x) (hP x)
    _ = ε * Real.exp (a * |x|) := by ring

end ExpApproximable

/-- A character of the additive real line. -/
def phase (t x : ℝ) : ℂ :=
  Complex.exp (((t * x : ℝ) : ℂ) * Complex.I)

@[simp]
theorem norm_phase (t x : ℝ) : ‖phase t x‖ = 1 := by
  simp [phase, Complex.norm_exp, Complex.mul_re]

theorem phase_add (s t x : ℝ) :
    phase (s + t) x = phase s x * phase t x := by
  simp only [phase, add_mul, Complex.ofReal_add, Complex.exp_add]

/-- Every polynomial is bounded by a constant times any positive exponential
weight on the real line. -/
private theorem polynomial_exp_bound (P : Polynomial ℂ) (b : ℝ) (hb : 0 < b) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ x : ℝ, ‖P.eval (x : ℂ)‖ ≤ C * Real.exp (b * |x|) := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ =>
      obtain ⟨C, hC, hPC⟩ := hP
      obtain ⟨D, hD, hQD⟩ := hQ
      refine ⟨C + D, add_nonneg hC hD, ?_⟩
      intro x
      rw [Polynomial.eval_add]
      calc
        ‖P.eval (x : ℂ) + Q.eval (x : ℂ)‖ ≤
            ‖P.eval (x : ℂ)‖ + ‖Q.eval (x : ℂ)‖ :=
          norm_add_le _ _
        _ ≤ C * Real.exp (b * |x|) + D * Real.exp (b * |x|) :=
          add_le_add (hPC x) (hQD x)
        _ = (C + D) * Real.exp (b * |x|) := by ring
  | monomial n c =>
      refine ⟨‖c‖ * ((n.factorial : ℝ) / b ^ n), by positivity, ?_⟩
      intro x
      have hfac : 0 < (n.factorial : ℝ) := by positivity
      have hbpow : 0 < b ^ n := pow_pos hb n
      have hpow :
          |x| ^ n ≤ ((n.factorial : ℝ) / b ^ n) * Real.exp (b * |x|) := by
        have h :=
          Real.pow_div_factorial_le_exp (b * |x|)
            (mul_nonneg hb.le (abs_nonneg x)) n
        have h' :
            (b * |x|) ^ n ≤ Real.exp (b * |x|) * (n.factorial : ℝ) :=
          (div_le_iff₀ hfac).1 h
        calc
          |x| ^ n = (b * |x|) ^ n / b ^ n := by
            rw [mul_pow]
            field_simp [ne_of_gt hb, ne_of_gt hbpow] <;> ring
          _ ≤ (Real.exp (b * |x|) * (n.factorial : ℝ)) / b ^ n :=
            div_le_div_of_nonneg_right h' hbpow.le
          _ = ((n.factorial : ℝ) / b ^ n) * Real.exp (b * |x|) := by ring
      calc
        ‖(Polynomial.monomial n c).eval (x : ℂ)‖ = ‖c‖ * |x| ^ n := by
          simp only [Polynomial.eval_monomial, norm_mul, norm_pow,
            Complex.norm_real, Real.norm_eq_abs]
        _ ≤ ‖c‖ * (((n.factorial : ℝ) / b ^ n) * Real.exp (b * |x|)) :=
          mul_le_mul_of_nonneg_left hpow (norm_nonneg c)
        _ = (‖c‖ * ((n.factorial : ℝ) / b ^ n)) * Real.exp (b * |x|) := by
          ring

private theorem factorial_mul_factorial_le_add (n k : ℕ) :
    n.factorial * k.factorial ≤ (n + k).factorial := by
  induction k with
  | zero => simp
  | succ k ih =>
      calc
        n.factorial * (k + 1).factorial =
            (k + 1) * (n.factorial * k.factorial) := by
              rw [Nat.factorial_succ]
              ring
        _ ≤ (k + 1) * (n + k).factorial :=
          Nat.mul_le_mul_left _ ih
        _ ≤ (n + k + 1) * (n + k).factorial :=
          Nat.mul_le_mul_right _ (by omega)
        _ = (n + (k + 1)).factorial := by
          rw [show n + (k + 1) = n + k + 1 by omega, Nat.factorial_succ]

/- The exponential Taylor remainder retains the factorial in its first
omitted term. -/
open Complex CauSeq in
private theorem norm_exp_sub_sum_le_factorial_mul_exp (z : ℂ) (n : ℕ) :
    ‖Complex.exp z - ∑ m ∈ Finset.range n, z ^ m / (m.factorial : ℂ)‖ ≤
      (‖z‖ ^ n / (n.factorial : ℝ)) * Real.exp ‖z‖ := by
  rw [← CauSeq.lim_const (abv := norm) (∑ m ∈ Finset.range n, _),
    Complex.exp, sub_eq_add_neg, ← CauSeq.lim_neg, CauSeq.lim_add, ← lim_norm]
  refine CauSeq.lim_le (CauSeq.le_of_exists ⟨n, fun j hj => ?_⟩)
  simp_rw [← sub_eq_add_neg]
  change
    ‖(∑ m ∈ Finset.range j, z ^ m / (m.factorial : ℂ)) -
      ∑ m ∈ Finset.range n, z ^ m / (m.factorial : ℂ)‖ ≤ _
  rw [← Finset.sum_Ico_eq_sub _ hj]
  calc
    ‖∑ m ∈ Finset.Ico n j, z ^ m / (m.factorial : ℂ)‖ ≤
        ∑ m ∈ Finset.Ico n j, ‖z ^ m / (m.factorial : ℂ)‖ :=
      norm_sum_le _ _
    _ ≤ ∑ m ∈ Finset.Ico n j,
        (‖z‖ ^ n / (n.factorial : ℝ)) *
          (‖z‖ ^ (m - n) / ((m - n).factorial : ℝ)) := by
      apply Finset.sum_le_sum
      intro m hm
      simp only [norm_div, norm_pow, Complex.norm_natCast]
      have hnm : n ≤ m := (Finset.mem_Ico.mp hm).1
      have hmn : n + (m - n) = m := by omega
      have hfacNat := factorial_mul_factorial_le_add n (m - n)
      rw [hmn] at hfacNat
      have hfac :
          (n.factorial : ℝ) * ((m - n).factorial : ℝ) ≤
            (m.factorial : ℝ) := by
        exact_mod_cast hfacNat
      calc
        ‖z‖ ^ m / (m.factorial : ℝ) ≤
            ‖z‖ ^ m /
              ((n.factorial : ℝ) * ((m - n).factorial : ℝ)) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hfac
        _ = (‖z‖ ^ n / (n.factorial : ℝ)) *
            (‖z‖ ^ (m - n) / ((m - n).factorial : ℝ)) := by
          rw [div_mul_div_comm, ← pow_add, hmn]
    _ = (‖z‖ ^ n / (n.factorial : ℝ)) *
        ∑ m ∈ Finset.range (j - n), ‖z‖ ^ m / (m.factorial : ℝ) := by
      simp [← Finset.mul_sum, Finset.sum_Ico_eq_sum_range]
    _ ≤ (‖z‖ ^ n / (n.factorial : ℝ)) * Real.exp ‖z‖ :=
      mul_le_mul_of_nonneg_left
        (Real.sum_le_exp_of_nonneg (norm_nonneg z) (j - n)) (by positivity)

/-- Taylor polynomials approximate a sufficiently small frequency with an
exponential error weight. -/
private theorem phase_expApproximable_small
    (b : ℝ) (hb : 0 < b) (s : ℝ) (hs : |s| ≤ b / 4) :
    ExpApproximable b (phase s) := by
  intro ε hε
  obtain ⟨n, hn⟩ :=
    exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
  let Q : Polynomial ℂ :=
    ∑ j ∈ Finset.range n,
      Polynomial.monomial j
        ((((s : ℂ) * Complex.I) ^ j) / (j.factorial : ℂ))
  refine ⟨Q, ?_⟩
  intro x
  let z : ℂ := (((s * x : ℝ) : ℂ) * Complex.I)
  have hQ :
      Q.eval (x : ℂ) =
        ∑ j ∈ Finset.range n, z ^ j / (j.factorial : ℂ) := by
    simp only [Q, Polynomial.eval_finset_sum, Polynomial.eval_monomial]
    apply Finset.sum_congr rfl
    intro j hj
    dsimp [z]
    simp only [Complex.ofReal_mul, mul_pow]
    ring
  have hTaylor :
      ‖phase s x - Q.eval (x : ℂ)‖ ≤
        ‖z‖ ^ n / (n.factorial : ℝ) * Real.exp ‖z‖ := by
    rw [hQ]
    change
      ‖Complex.exp z - ∑ j ∈ Finset.range n, z ^ j / (j.factorial : ℂ)‖ ≤ _
    exact norm_exp_sub_sum_le_factorial_mul_exp z n
  have hz : ‖z‖ = |s| * |x| := by
    simp [z, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
  have hz_small : ‖z‖ ≤ (1 / 2 : ℝ) * (b / 2 * |x|) := by
    calc
      ‖z‖ = |s| * |x| := hz
      _ ≤ (b / 4) * |x| :=
        mul_le_mul_of_nonneg_right hs (abs_nonneg x)
      _ = (1 / 2 : ℝ) * (b / 2 * |x|) := by ring
  have hfac : 0 < (n.factorial : ℝ) := by positivity
  have hpow :
      ‖z‖ ^ n ≤ ((1 / 2 : ℝ) * (b / 2 * |x|)) ^ n :=
    pow_le_pow_left₀ (norm_nonneg z) hz_small n
  have hquot :
      ‖z‖ ^ n / (n.factorial : ℝ) ≤
        (1 / 2 : ℝ) ^ n * Real.exp (b / 2 * |x|) := by
    calc
      ‖z‖ ^ n / (n.factorial : ℝ) ≤
          (((1 / 2 : ℝ) * (b / 2 * |x|)) ^ n) / (n.factorial : ℝ) :=
        div_le_div_of_nonneg_right hpow hfac.le
      _ = (1 / 2 : ℝ) ^ n *
          ((b / 2 * |x|) ^ n / (n.factorial : ℝ)) := by
            rw [mul_pow]
            ring
      _ ≤ (1 / 2 : ℝ) ^ n * Real.exp (b / 2 * |x|) :=
        mul_le_mul_of_nonneg_left
          (Real.pow_div_factorial_le_exp (b / 2 * |x|)
            (mul_nonneg (by linarith : 0 ≤ b / 2) (abs_nonneg x)) n)
          (by positivity)
  have hz_sum : b / 2 * |x| + ‖z‖ ≤ b * |x| := by
    nlinarith [mul_nonneg hb.le (abs_nonneg x)]
  calc
    ‖phase s x - Q.eval (x : ℂ)‖ ≤
        ‖z‖ ^ n / (n.factorial : ℝ) * Real.exp ‖z‖ := hTaylor
    _ ≤ ((1 / 2 : ℝ) ^ n * Real.exp (b / 2 * |x|)) * Real.exp ‖z‖ :=
      mul_le_mul_of_nonneg_right hquot (Real.exp_pos _).le
    _ = (1 / 2 : ℝ) ^ n * Real.exp (b / 2 * |x| + ‖z‖) := by
      rw [Real.exp_add]
      ring
    _ ≤ (1 / 2 : ℝ) ^ n * Real.exp (b * |x|) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hz_sum) (by positivity)
    _ ≤ ε * Real.exp (b * |x|) :=
      mul_le_mul_of_nonneg_right hn.le (Real.exp_pos _).le

/-- A sufficiently small frequency can multiply any polynomial without
destroying exponential-weight polynomial approximability. -/
theorem phase_mul_polynomial_small (a : ℝ) (ha : 0 < a)
    (s : ℝ) (hs : |s| ≤ a / 8) (P : Polynomial ℂ) :
    ExpApproximable a (fun x => phase s x * P.eval (x : ℂ)) := by
  obtain ⟨C, hC, hP⟩ := polynomial_exp_bound P (a / 2) (by linarith)
  intro ε hε
  have hC1 : 0 < C + 1 := by linarith
  obtain ⟨Q, hQ⟩ :=
    (phase_expApproximable_small (a / 2) (by linarith) s (by linarith))
      (ε / (C + 1)) (div_pos hε hC1)
  refine ⟨Q * P, ?_⟩
  intro x
  calc
    ‖phase s x * P.eval (x : ℂ) - (Q * P).eval (x : ℂ)‖ =
        ‖phase s x - Q.eval (x : ℂ)‖ * ‖P.eval (x : ℂ)‖ := by
          rw [Polynomial.eval_mul, ← sub_mul, norm_mul]
    _ ≤ ((ε / (C + 1)) * Real.exp ((a / 2) * |x|)) *
        (C * Real.exp ((a / 2) * |x|)) :=
      mul_le_mul (hQ x) (hP x) (norm_nonneg _) (by positivity)
    _ ≤ ((ε / (C + 1)) * Real.exp ((a / 2) * |x|)) *
        ((C + 1) * Real.exp ((a / 2) * |x|)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le)
        (by positivity)
    _ = ε * Real.exp (a * |x|) := by
      rw [show a * |x| = (a / 2) * |x| + (a / 2) * |x| by ring,
        Real.exp_add]
      field_simp [ne_of_gt hC1] <;> ring

/-- Subdividing the frequency reduces arbitrary characters to small steps. -/
theorem phase_expApproximable (a : ℝ) (ha : 0 < a) (t : ℝ) :
    ExpApproximable a (phase t) := by
  have hnat : ∀ s : ℝ, |s| ≤ a / 8 →
      ∀ n : ℕ, ExpApproximable a (phase ((n : ℝ) * s)) := by
    intro s hs n
    induction n with
    | zero =>
        refine (ExpApproximable.const a (1 : ℂ)).congr ?_
        intro x
        simp [phase]
    | succ n ih =>
        have hmul :
            ExpApproximable a
              (fun x => phase s x * phase ((n : ℝ) * s) x) :=
          ih.mul_of_polynomials
            (fun x => le_of_eq (norm_phase s x))
            (phase_mul_polynomial_small a ha s hs)
        refine hmul.congr ?_
        intro x
        rw [← phase_add]
        apply congrArg (fun u : ℝ => phase u x)
        push_cast
        ring
  have ha8 : 0 < a / 8 := by linarith
  obtain ⟨n, hn⟩ := exists_nat_gt (|t| / (a / 8))
  have hnpos : (0 : ℝ) < (n : ℝ) :=
    lt_of_le_of_lt (div_nonneg (abs_nonneg t) ha8.le) hn
  have hs : |t / (n : ℝ)| ≤ a / 8 := by
    rw [abs_div, abs_of_pos hnpos]
    apply (div_le_iff₀ hnpos).2
    have hlt : |t| < (n : ℝ) * (a / 8) :=
      (div_lt_iff₀ ha8).1 hn
    nlinarith
  have hfreq : (n : ℝ) * (t / (n : ℝ)) = t := by
    field_simp [ne_of_gt hnpos] <;> ring
  simpa only [hfreq] using (hnat (t / (n : ℝ)) hs n)

open AddCircle

/-- Fourier characters on the circle pull back to phases on the real line. -/
private theorem fourier_coe_eq_phase
    (T : ℝ) [Fact (0 < T)] (k : ℤ) (x : ℝ) :
    (@fourier T k) (x : AddCircle T) =
      phase ((k : ℝ) * (2 * Real.pi / T)) x := by
  rw [fourier_apply, ← QuotientAddGroup.mk_zsmul, toCircle,
    Function.Periodic.lift_coe, Circle.coe_exp]
  simp only [phase, zsmul_eq_mul]
  congr 1 <;> push_cast <;> ring

/-- A bounded continuous function on a compact interval extends to a circle
with the same bound, whose Fourier characters pull back to real phases. -/
private theorem exists_bounded_circle_model
    (F : ℝ → ℝ) (hF : Continuous F) (B : ℝ) (hB : ∀ x, |F x| ≤ B)
    (R : ℝ) (hR : 0 < R)
    (T : ℝ) [Fact (0 < T)] (hT : T = 2 * R + 2) :
    ∃ (G : C(AddCircle T, ℂ)) (t : ℝ),
      (∀ x : ℝ, |x| ≤ R → G (x : AddCircle T) = (F x : ℂ)) ∧
      (∀ y : AddCircle T, ‖G y‖ ≤ B) ∧
      (∀ (k : ℤ) (x : ℝ),
        (@fourier T k) (x : AddCircle T) = phase ((k : ℝ) * t) x) := by
  classical
  let κ : ℝ → ℝ := fun x => max 0 (min 1 (R + 1 - |x|))
  have hκcont : Continuous κ := by
    dsimp [κ]
    fun_prop
  have hκnonneg (x : ℝ) : 0 ≤ κ x := by
    exact le_max_left _ _
  have hκle (x : ℝ) : κ x ≤ 1 := by
    exact max_le (by norm_num) (min_le_left _ _)
  have hκlocal (x : ℝ) (hx : |x| ≤ R) : κ x = 1 := by
    have hx' : (1 : ℝ) ≤ R + 1 - |x| := by linarith
    dsimp [κ]
    rw [min_eq_left hx']
    norm_num
  have hκleft : κ (-(R + 1)) = 0 := by
    dsimp [κ]
    rw [abs_neg, abs_of_pos (by linarith : 0 < R + 1)]
    norm_num
  have hκright : κ (R + 1) = 0 := by
    dsimp [κ]
    rw [abs_of_pos (by linarith : 0 < R + 1)]
    norm_num
  let H : ℝ → ℂ := fun x => ((κ x * F x : ℝ) : ℂ)
  have hHcont : Continuous H :=
    Complex.continuous_ofReal.comp (hκcont.mul hF)
  have hends : H (-(R + 1)) = H (-(R + 1) + T) := by
    rw [show -(R + 1) + T = R + 1 by linarith [hT]]
    simp only [H, hκleft, hκright, zero_mul]
  let G : C(AddCircle T, ℂ) :=
    ⟨liftIco T (-(R + 1)) H,
      liftIco_continuous hends hHcont.continuousOn⟩
  refine ⟨G, 2 * Real.pi / T, ?_, ?_, ?_⟩
  · intro x hx
    have hmem : x ∈ Set.Ico (-(R + 1)) (-(R + 1) + T) := by
      constructor
      · have hxlower := (abs_le.mp hx).1
        linarith
      · have hxupper := (abs_le.mp hx).2
        linarith [hT]
    change liftIco T (-(R + 1)) H (x : AddCircle T) = (F x : ℂ)
    rw [liftIco_coe_apply hmem]
    simp only [H, hκlocal x hx, one_mul]
  · intro y
    have hy :
        y ∈ (fun x : ℝ => (x : AddCircle T)) ''
          Set.Ico (-(R + 1)) (-(R + 1) + T) := by
      rw [coe_image_Ico_eq T (-(R + 1))]
      exact Set.mem_univ y
    obtain ⟨x, hx, rfl⟩ := hy
    change ‖liftIco T (-(R + 1)) H (x : AddCircle T)‖ ≤ B
    rw [liftIco_coe_apply hx]
    calc
      ‖H x‖ = |κ x| * |F x| := by
        simp only [H, Complex.norm_real, Real.norm_eq_abs, abs_mul]
      _ = κ x * |F x| := by
        rw [abs_of_nonneg (hκnonneg x)]
      _ ≤ 1 * B :=
        mul_le_mul (hκle x) (hB x) (abs_nonneg _) (by norm_num)
      _ = B := one_mul B
  · intro k x
    exact fourier_coe_eq_phase T k x

/-- Trigonometric approximation on a compact interval can retain a uniform
bound on the whole real line. -/
private theorem exists_phase_sum_compact_controlled
    (F : ℝ → ℝ) (hF : Continuous F) (B : ℝ) (hB : ∀ x, |F x| ≤ B)
    (R : ℝ) (hR : 0 < R) (δ : ℝ) (hδ : 0 < δ) :
    ∃ (s : Finset ℤ) (c : ℤ → ℂ) (t : ℝ),
      (∀ x : ℝ, |x| ≤ R →
        ‖(F x : ℂ) - ∑ k ∈ s, c k * phase ((k : ℝ) * t) x‖ ≤ δ) ∧
      (∀ x : ℝ,
        ‖∑ k ∈ s, c k * phase ((k : ℝ) * t) x‖ ≤ B + 1) := by
  classical
  let T : ℝ := 2 * R + 2
  letI : Fact (0 < T) := ⟨by dsimp [T]; linarith⟩
  obtain ⟨G, t, hlocal, hbound, hfourier⟩ :=
    exists_bounded_circle_model F hF B hB R hR T rfl
  have hGclosure :
      G ∈ closure
        (↑(Submodule.span ℂ (Set.range (@fourier T))) :
          Set C(AddCircle T, ℂ)) := by
    change G ∈ (Submodule.span ℂ (Set.range (@fourier T))).topologicalClosure
    rw [span_fourier_closure_eq_top]
    trivial
  obtain ⟨S, hS, hdist⟩ :=
    Metric.mem_closure_iff.mp hGclosure (min δ 1) (lt_min hδ zero_lt_one)
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hS
  change (∑ k ∈ c.support, c k • (@fourier T k)) = S at hc
  have hrepr (x : ℝ) :
      S (x : AddCircle T) =
        ∑ k ∈ c.support, c k * phase ((k : ℝ) * t) x := by
    rw [← hc]
    simp [hfourier, smul_eq_mul]
  have herr (y : AddCircle T) :
      ‖G y - S y‖ ≤ min δ 1 := by
    calc
      ‖G y - S y‖ ≤ ‖G - S‖ :=
        (G - S).norm_coe_le_norm y
      _ ≤ min δ 1 := by
        simpa only [dist_eq_norm] using hdist.le
  refine ⟨c.support, c, t, ?_, ?_⟩
  · intro x hx
    rw [← hrepr x, ← hlocal x hx]
    exact (herr (x : AddCircle T)).trans (min_le_left δ 1)
  · intro x
    rw [← hrepr x]
    calc
      ‖S (x : AddCircle T)‖ =
          ‖(S (x : AddCircle T) - G (x : AddCircle T)) +
            G (x : AddCircle T)‖ := by
              congr 1
              ring
      _ ≤ ‖S (x : AddCircle T) - G (x : AddCircle T)‖ +
          ‖G (x : AddCircle T)‖ :=
        norm_add_le _ _
      _ = ‖G (x : AddCircle T) - S (x : AddCircle T)‖ +
          ‖G (x : AddCircle T)‖ := by
        rw [norm_sub_rev]
      _ ≤ min δ 1 + B :=
        add_le_add (herr (x : AddCircle T)) (hbound (x : AddCircle T))
      _ ≤ B + 1 := by
        linarith [min_le_right δ 1]

/-- Finite sums of characters approximate bounded continuous real functions
with an exponential error weight. -/
theorem exists_phase_sum_exp_weight
    (F : ℝ → ℝ) (hF : Continuous F) (B : ℝ) (hB : ∀ x, |F x| ≤ B)
    (a : ℝ) (ha : 0 < a) (ε : ℝ) (hε : 0 < ε) :
    ∃ (s : Finset ℤ) (c : ℤ → ℂ) (t : ℝ), ∀ x : ℝ,
      ‖(F x : ℂ) - ∑ k ∈ s, c k * phase ((k : ℝ) * t) x‖ ≤
        ε * Real.exp (a * |x|) := by
  have hB0 : 0 ≤ B := (abs_nonneg (F 0)).trans (hB 0)
  let R : ℝ := ((2 * B + 1) / ε + 1) / a
  have hR : 0 < R := by
    dsimp [R]
    positivity
  have hradius_eq : ε * (a * R) = (2 * B + 1) + ε := by
    dsimp [R]
    field_simp [ne_of_gt hε, ne_of_gt ha] <;> ring
  have hradius : 2 * B + 1 ≤ ε * (a * R) := by
    rw [hradius_eq]
    linarith
  obtain ⟨s, c, t, hlocal, hglobal⟩ :=
    exists_phase_sum_compact_controlled F hF B hB R hR ε hε
  refine ⟨s, c, t, ?_⟩
  intro x
  by_cases hx : |x| ≤ R
  · have hweight : 1 ≤ Real.exp (a * |x|) := by
      simpa only [Real.exp_zero] using
        (Real.exp_le_exp.mpr (mul_nonneg ha.le (abs_nonneg x)))
    exact (hlocal x hx).trans (by
      simpa only [mul_one] using
        (mul_le_mul_of_nonneg_left hweight hε.le))
  · have hRx : R ≤ |x| := le_of_lt (lt_of_not_ge hx)
    have hFx : ‖(F x : ℂ)‖ ≤ B := by
      simpa only [Complex.norm_real, Real.norm_eq_abs] using hB x
    have hexp : a * |x| ≤ Real.exp (a * |x|) := by
      linarith [Real.add_one_le_exp (a * |x|)]
    calc
      ‖(F x : ℂ) - ∑ k ∈ s, c k * phase ((k : ℝ) * t) x‖ ≤
          ‖(F x : ℂ)‖ + ‖∑ k ∈ s, c k * phase ((k : ℝ) * t) x‖ :=
        norm_sub_le _ _
      _ ≤ B + (B + 1) := add_le_add hFx (hglobal x)
      _ = 2 * B + 1 := by ring
      _ ≤ ε * (a * R) := hradius
      _ ≤ ε * (a * |x|) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hRx ha.le) hε.le
      _ ≤ ε * Real.exp (a * |x|) :=
        mul_le_mul_of_nonneg_left hexp hε.le

/-- Taking real parts of coefficients commutes with evaluation on the real line. -/
theorem exists_real_polynomial_re (P : Polynomial ℂ) :
    ∃ Q : Polynomial ℝ, ∀ x : ℝ,
      Q.eval x = (P.eval (x : ℂ)).re := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ =>
      obtain ⟨P', hP'⟩ := hP
      obtain ⟨Q', hQ'⟩ := hQ
      refine ⟨P' + Q', ?_⟩
      intro x
      simp only [Polynomial.eval_add, Complex.add_re, hP' x, hQ' x]
  | monomial n c =>
      refine ⟨Polynomial.monomial n c.re, ?_⟩
      intro x
      simp only [Polynomial.eval_monomial]
      have hpow : (x : ℂ) ^ n = ((x ^ n : ℝ) : ℂ) := by
        norm_cast
      rw [hpow]
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        mul_zero, sub_zero]

/-- Complex polynomial approximation of a real function yields real polynomial
approximation with the same error bound. -/
theorem exists_real_polynomial_of_expApproximable
    (F : ℝ → ℝ) (a : ℝ)
    (hF : ExpApproximable a (fun x => (F x : ℂ)))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ P : Polynomial ℝ, ∀ x : ℝ,
      |F x - P.eval x| ≤ ε * Real.exp (a * |x|) := by
  obtain ⟨P, hP⟩ := hF ε hε
  obtain ⟨Q, hQ⟩ := exists_real_polynomial_re P
  refine ⟨Q, ?_⟩
  intro x
  calc
    |F x - Q.eval x| = |((F x : ℂ) - P.eval (x : ℂ)).re| := by
      rw [Complex.sub_re, Complex.ofReal_re, ← hQ x]
    _ ≤ ‖(F x : ℂ) - P.eval (x : ℂ)‖ :=
      Complex.abs_re_le_norm _
    _ ≤ ε * Real.exp (a * |x|) := hP x

end Poly

/-- Polynomials approximate every bounded continuous function on the line with respect to an exponential weight. -/
theorem exists_polynomial_exp_weight (F : ℝ → ℝ) (hF : Continuous F) (B : ℝ) (hB : ∀ x, |F x| ≤ B)
    (a : ℝ) (ha : 0 < a) (ε : ℝ) (hε : 0 < ε) :
    ∃ P : Polynomial ℝ, ∀ x : ℝ, |F x - P.eval x| ≤ ε * Real.exp (a * |x|) := by
  have hcomplex : Poly.ExpApproximable a (fun x => (F x : ℂ)) := by
    apply Poly.ExpApproximable.of_approximants
    intro δ hδ
    obtain ⟨s, c, t, happrox⟩ :=
      Poly.exists_phase_sum_exp_weight F hF B hB a ha δ hδ
    refine ⟨(fun x => ∑ k ∈ s, c k * Poly.phase ((k : ℝ) * t) x), ?_, happrox⟩
    exact Poly.ExpApproximable.finset_sum s
      (fun k x => c k * Poly.phase ((k : ℝ) * t) x)
      (fun k _ => (Poly.phase_expApproximable a ha ((k : ℝ) * t)).const_mul (c k))
  exact Poly.exists_real_polynomial_of_expApproximable F a hcomplex ε hε

end UniqueGroundState1DSpectralGap
