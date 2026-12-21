-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import UniqueGroundState1DSpectralGap.Proofs.Sec2_DoubledDefectCompression
public import UniqueGroundState1DSpectralGap.Proofs.Sec2_CommonLimit
public import UniqueGroundState1DSpectralGap.Proofs.Sec2_Line

@[expose] public section

namespace UniqueGroundState1DSpectralGap

open scoped BigOperators Matrix ComplexOrder
open Filter Topology

/-! ## Section 2 Normality & Uniqueness Bridge (`Proofs/Sec2_NormalityBridge.lean`, TeX 230–342)

Proves conditional pure-Mathlib Section 2 bridges (0 external axioms, 0 sorries), building directly
on `Proofs/Sec2_CommonLimit.lean` and `Proofs/Sec2_DoubledDefectCompression.lean`:

1. **Two-sided mutual inverse on the common subsequence (TeX 240–275):**
   - `limit_two_sided_inverses_of_uniform_bounds`: applies
     `Sec2_CommonLimit.limit_left_inverse_of_uniform_bound` in BOTH orders (`α_L ∘ β_L → id` and
     `β_L ∘ α_L → id`) to prove `∀ x, α (β x) = x ∧ β (α x) = x` and bijectivity of `α, β`.
   - `state_eq_of_two_sided_inverse_and_pullback_eq`: deduces `σ = ω` from `α ∘ β = id` and
     `σ ∘ α = ω ∘ α`.
2. **Receding-shell Cauchy sequence & vacuum-tail convergence (TeX 245–295):**
   - `receding_shell_uniform_cauchy_and_limit`: given nonnegative `q : ℤ → ℝ` with uniform finite
     bound `∑_{x ∈ F} q x ≤ B` and receding shells `S : ℕ → Finset ℤ`, any family of expectations
     `η_val : ℕ → ι → ℂ` satisfying `‖η_val k i - η_val m i‖ ≤ 4 √(∑_{S k} q) + 4 √(∑_{S m} q)`
     (e.g. from `Sec2_CommonLimit.shell_vacuum_replacement_diff_le_four_sqrt_sum`!) is **uniformly
     Cauchy** over `i : ι`, converges **uniformly** to a unique limit `η_lim : ι → ℂ`, and agrees
     in the limit with the vacuum-replaced states `vac_val k i`!
   - `shell_matrix_vac_replacement_and_cauchy_bound`: directly applies
     `Sec2_CommonLimit.shell_vacuum_replacement_diff_le_four_sqrt_sum` to finite-volume density
     matrices `η_k` and contractions `X` (`1 - Xᴴ * X ≥ 0`) to obtain the exact
     `4 √(tail_k) + 4 √(tail_m)` Cauchy bound whenever vacuum-replaced expectations stabilize.
   - `blocked156_receding_shell_tail_tendsto_zero`: plugs the blocked-chain `(156)` bound
     `6 * (r - 1) * M_p / κ` into `Sec2_CommonLimit.summable_and_shell_tail_tendsto_zero`.
3. **Simple-vacuum normal ground-state uniqueness (TeX 293–342):**
   - `simple_kernel_of_spectral_gap`: derives simple kernel `⟨u, K u⟩.re = 0 ⇒ ∃ c, u = c • Ω`
     from a positive spectral gap `g₁ > 0` (`g₁ ‖u - ⟨Ω, u⟩ Ω‖² ≤ ⟨u, K u⟩.re`) on any domain
     subspace `Dom : Submodule ℂ H` with `K : Dom →ₗ[ℂ] H`.
   - `normalEnsembleExpect_eq_vacuum_of_zero_energy`: on ANY complex pre-Hilbert space `H` with unit
     vector `Ω : H`, nonnegative domain operator `K : Dom →ₗ[ℂ] H`, and simple kernel, proves that
     for ANY normal density-operator ensemble `∑' i, w_i |ψ_i⟩⟨ψ_i|` (`w_i ≥ 0`,
     `∑' i, w_i ‖ψ_i‖² = 1`, `ψ_i ∈ Dom`) with zero excess energy
     `∑' i, w_i ⟨ψ_i, K ψ_i⟩.re = 0`:
     (a) every `ψ_i` with `w_i > 0` is a scalar multiple of `Ω`, and
     (b) `normalEnsembleExpect w ψ A = ⟨Ω, A Ω⟩` for EVERY bounded operator `A : H →L[ℂ] H`!
   - `ground_state_unique_of_disentangling_and_normal_vac`: combines Part 1 (`α (β x) = x`) and
     Part 3 (`normalEnsembleExpect w ψ A = ⟨Ω, A Ω⟩`) to conclude `σ x = ω x` verbatim! -/

/-! ### Part 1: Two-Sided Mutual Inverse on the Common Subsequence -/

/-- **Two-sided mutual inverse on the common subsequence (TeX 240–275):**
Applies `Sec2_CommonLimit.limit_left_inverse_of_uniform_bound` in BOTH orders (`α_L ∘ β_L → id`
and `β_L ∘ α_L → id`) to obtain `∀ x, α (β x) = x ∧ β (α x) = x` and bijectivity of `α` and `β`. -/
theorem limit_two_sided_inverses_of_uniform_bounds {E : Type*} [SeminormedAddCommGroup E] [T2Space E]
    {α_seq β_seq : ℕ → E →+ E} {α β : E → E} {Cα Cβ : ℝ} (hCα : 0 ≤ Cα) (hCβ : 0 ≤ Cβ)
    (hboundα : ∀ L x, ‖α_seq L x‖ ≤ Cα * ‖x‖)
    (hboundβ : ∀ L x, ‖β_seq L x‖ ≤ Cβ * ‖x‖)
    (hα : ∀ x, Tendsto (fun L => α_seq L x) atTop (nhds (α x)))
    (hβ : ∀ x, Tendsto (fun L => β_seq L x) atTop (nhds (β x)))
    (hαβ : ∀ x, Tendsto (fun L => α_seq L (β_seq L x)) atTop (nhds x))
    (hβα : ∀ x, Tendsto (fun L => β_seq L (α_seq L x)) atTop (nhds x)) :
    (∀ x : E, α (β x) = x ∧ β (α x) = x) ∧
    Function.Bijective α ∧ Function.Bijective β := by
  have h1 : ∀ x : E, α (β x) = x :=
    limit_left_inverse_of_uniform_bound hCα hboundα hα hβ hαβ
  have h2 : ∀ x : E, β (α x) = x :=
    limit_left_inverse_of_uniform_bound hCβ hboundβ hβ hα hβα
  refine ⟨fun x => ⟨h1 x, h2 x⟩, ?_, ?_⟩
  · exact ⟨Function.LeftInverse.injective h2, Function.RightInverse.surjective h1⟩
  · exact ⟨Function.LeftInverse.injective h1, Function.RightInverse.surjective h2⟩

/-- **State Equality from Mutual Inverse & Pullback Equality:**
If `α ∘ β = id` and two states `σ, ω` agree after pullback along `α` (`∀ y, σ (α y) = ω (α y)`),
then `σ = ω` pointwise! -/
theorem state_eq_of_two_sided_inverse_and_pullback_eq {E : Type*} {α β : E → E}
    (hαβ : ∀ x : E, α (β x) = x)
    {σ ω : E → ℂ} (hpull : ∀ y : E, σ (α y) = ω (α y)) :
    ∀ x : E, σ x = ω x := by
  intro x
  rw [← hαβ x]
  exact hpull (β x)

/-! ### Part 2: Receding-Shell Uniform Cauchy Sequence & Vacuum-Tail Convergence -/

/-- **Receding-shell uniform Cauchy & vacuum-tail limit convergence (TeX 245–295):**
Given nonnegative defect expectations `q : ℤ → ℝ` with uniform finite-set bound `∑_{x ∈ F} q x ≤ B`
(e.g. `B = 6 * (r - 1) * M_p / κ`), a receding family of finite added shells `S : ℕ → Finset ℤ`,
and expectations `η_val : ℕ → ι → ℂ` with the receding-shell Cauchy bound
`‖η_val k i - η_val m i‖ ≤ 4 √(∑_{S k} q) + 4 √(∑_{S m} q)` (uniform over `i : ι`, e.g. all
contractions `‖X‖ ≤ 1`):
1. `η_val` is **uniformly Cauchy** over `i : ι`;
2. There exists a unique limit `η_lim : ι → ℂ` to which `η_val` converges **uniformly** in `i : ι`
   with explicit tail rate `‖η_val k i - η_lim i‖ ≤ 4 √(∑_{S k} q)`;
3. Any vacuum-replaced family `vac_val : ℕ → ι → ℂ` satisfying
   `‖η_val k i - vac_val k i‖ ≤ 4 √(∑_{S k} q)` converges **uniformly** to the **exact same limit**
   `η_lim`! -/
theorem receding_shell_uniform_cauchy_and_limit {ι : Type*}
    {q : ℤ → ℝ} {B : ℝ}
    (hq_nn : ∀ x : ℤ, 0 ≤ q x)
    (hfin : ∀ F : Finset ℤ, ∑ x ∈ F, q x ≤ B)
    (S : ℕ → Finset ℤ)
    (hrec : ∀ R : ℕ, ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ x ∈ S k, R ≤ x.natAbs)
    (η_val : ℕ → ι → ℂ)
    (hcauchy_bound : ∀ (k m : ℕ) (i : ι), k ≤ m →
      ‖η_val k i - η_val m i‖ ≤
        4 * Real.sqrt (∑ x ∈ S k, q x) + 4 * Real.sqrt (∑ x ∈ S m, q x)) :
    (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ k ≥ N, ∀ m ≥ N, ∀ i : ι, ‖η_val k i - η_val m i‖ < ε) ∧
    ∃ η_lim : ι → ℂ,
      (∀ i : ι, Tendsto (fun k => η_val k i) atTop (nhds (η_lim i))) ∧
      (∀ (k : ℕ) (i : ι), ‖η_val k i - η_lim i‖ ≤ 4 * Real.sqrt (∑ x ∈ S k, q x)) ∧
      (∀ (vac_val : ℕ → ι → ℂ),
        (∀ (k : ℕ) (i : ι), ‖η_val k i - vac_val k i‖ ≤ 4 * Real.sqrt (∑ x ∈ S k, q x)) →
        (∀ i : ι, Tendsto (fun k => vac_val k i) atTop (nhds (η_lim i))) ∧
        (∀ (k : ℕ) (i : ι), ‖vac_val k i - η_lim i‖ ≤ 8 * Real.sqrt (∑ x ∈ S k, q x))) := by
  obtain ⟨_hsum, _htsum, htail⟩ := summable_and_shell_tail_tendsto_zero hq_nn hfin
  obtain ⟨_hsum0, hsqrt0⟩ := htail S hrec
  -- 1. Uniform Cauchy condition
  have hUnifCauchy : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ k ≥ N, ∀ m ≥ N, ∀ i : ι,
      ‖η_val k i - η_val m i‖ < ε := by
    intro ε hε
    rw [Metric.tendsto_atTop] at hsqrt0
    obtain ⟨N, hN⟩ := hsqrt0 (ε / 2) (half_pos hε)
    refine ⟨N, fun k hk m hm i => ?_⟩
    have hk_lt : 4 * Real.sqrt (∑ x ∈ S k, q x) < ε / 2 := by
      have h := hN k hk
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))] at h
      exact h
    have hm_lt : 4 * Real.sqrt (∑ x ∈ S m, q x) < ε / 2 := by
      have h := hN m hm
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))] at h
      exact h
    rcases le_total k m with hkm | hmk
    · exact lt_of_le_of_lt (hcauchy_bound k m i hkm) (by linarith)
    · rw [← norm_neg, neg_sub]
      exact lt_of_le_of_lt (hcauchy_bound m k i hmk) (by linarith)
  -- 2. Pointwise Cauchy → unique limit in complete `ℂ`
  have hPointLim : ∀ i : ι, ∃ z : ℂ, Tendsto (fun k => η_val k i) atTop (nhds z) := by
    intro i
    have hC : CauchySeq (fun k => η_val k i) := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      obtain ⟨N, hN⟩ := hUnifCauchy ε hε
      exact ⟨N, fun k hk m hm => by simpa [dist_eq_norm] using hN k hk m hm i⟩
    exact cauchySeq_tendsto_of_complete hC
  choose η_lim hη_lim using hPointLim
  -- 3. Explicit rate `‖η_val k i - η_lim i‖ ≤ 4 √(∑_{S k} q)` by passing `m → ∞`
  have hRate : ∀ (k : ℕ) (i : ι), ‖η_val k i - η_lim i‖ ≤ 4 * Real.sqrt (∑ x ∈ S k, q x) := by
    intro k i
    have hLHS : Tendsto (fun m => ‖η_val k i - η_val m i‖) atTop (nhds ‖η_val k i - η_lim i‖) :=
      ((tendsto_const_nhds.sub (hη_lim i)).norm)
    have hRHS : Tendsto (fun m => 4 * Real.sqrt (∑ x ∈ S k, q x) + 4 * Real.sqrt (∑ x ∈ S m, q x))
        atTop (nhds (4 * Real.sqrt (∑ x ∈ S k, q x) + 0)) :=
      tendsto_const_nhds.add hsqrt0
    rw [add_zero] at hRHS
    exact le_of_tendsto_of_tendsto hLHS hRHS
      (Filter.eventually_atTop.mpr ⟨k, fun m hkm => hcauchy_bound k m i hkm⟩)
  refine ⟨hUnifCauchy, η_lim, hη_lim, hRate, ?_⟩
  intro vac_val hvac
  refine ⟨fun i => ?_, fun k i => ?_⟩
  · have hdiff0 : Tendsto (fun k => vac_val k i - η_val k i) atTop (nhds 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero (fun k => norm_nonneg _) (fun k => ?_) hsqrt0
      rw [← norm_neg, neg_sub]
      exact hvac k i
    have hsum := hdiff0.add (hη_lim i)
    simpa [zero_add, sub_add_cancel] using hsum
  · calc ‖vac_val k i - η_lim i‖
        = ‖(vac_val k i - η_val k i) + (η_val k i - η_lim i)‖ := by ring_nf
      _ ≤ ‖vac_val k i - η_val k i‖ + ‖η_val k i - η_lim i‖ := norm_add_le _ _
      _ ≤ 4 * Real.sqrt (∑ x ∈ S k, q x) + 4 * Real.sqrt (∑ x ∈ S k, q x) := by
          refine add_le_add ?_ (hRate k i)
          rw [← norm_neg, neg_sub]
          exact hvac k i
      _ = 8 * Real.sqrt (∑ x ∈ S k, q x) := by ring

/-- **Direct Matrix Vacuum-Replacement Cauchy Bound via `Sec2_CommonLimit.shell_vacuum_replacement_diff_le_four_sqrt_sum`:**
If finite-volume density matrices `η₁, η₂` on `ι₁ × (S₁ → Fin d)` and `ι₁ × (S₂ → Fin d)` have
site defect sums bounded by `tail₁, tail₂`, and contractions `X₁, X₂` (`1 - Xᴴ X ≥ 0`) have equal
vacuum-replaced expectations `Tr(vacReplacementState η₁ * X₁) = Tr(vacReplacementState η₂ * X₂)`
(as holds whenever `X₁, X₂` act on the shared inner core `ι₁` and `η₁, η₂` share the inner marginal),
then `‖Tr(η₁ * X₁) - Tr(η₂ * X₂)‖ ≤ 4 √tail₁ + 4 √tail₂`! -/
theorem shell_matrix_cauchy_bound_of_equal_vac_replacement
    {ι₁ S₁ S₂ : Type*} [Fintype ι₁] [DecidableEq ι₁]
    [Fintype S₁] [DecidableEq S₁] [Fintype S₂] [DecidableEq S₂] {d : ℕ}
    (vac : Fin d)
    {η₁ : Matrix (ι₁ × (S₁ → Fin d)) (ι₁ × (S₁ → Fin d)) ℂ}
    (hη₁_psd : η₁.PosSemidef) (hη₁_tr : Matrix.trace η₁ = 1)
    {η₂ : Matrix (ι₁ × (S₂ → Fin d)) (ι₁ × (S₂ → Fin d)) ℂ}
    (hη₂_psd : η₂.PosSemidef) (hη₂_tr : Matrix.trace η₂ = 1)
    (X₁ : Matrix (ι₁ × (S₁ → Fin d)) (ι₁ × (S₁ → Fin d)) ℂ)
    (hX₁ : ((1 : Matrix (ι₁ × (S₁ → Fin d)) (ι₁ × (S₁ → Fin d)) ℂ) - X₁ᴴ * X₁).PosSemidef)
    (X₂ : Matrix (ι₁ × (S₂ → Fin d)) (ι₁ × (S₂ → Fin d)) ℂ)
    (hX₂ : ((1 : Matrix (ι₁ × (S₂ → Fin d)) (ι₁ × (S₂ → Fin d)) ℂ) - X₂ᴴ * X₂).PosSemidef)
    {tail₁ tail₂ : ℝ}
    (htail₁ : ∑ x : S₁, (Matrix.trace (η₁ * shellSiteDefectProj (ι₁ := ι₁) vac x)).re ≤ tail₁)
    (htail₂ : ∑ x : S₂, (Matrix.trace (η₂ * shellSiteDefectProj (ι₁ := ι₁) vac x)).re ≤ tail₂)
    (hvac_eq :
      Matrix.trace (vacReplacementState (fun _ : S₁ => vac) η₁ * X₁) =
      Matrix.trace (vacReplacementState (fun _ : S₂ => vac) η₂ * X₂)) :
    ‖Matrix.trace (η₁ * X₁) - Matrix.trace (η₂ * X₂)‖ ≤
      4 * Real.sqrt tail₁ + 4 * Real.sqrt tail₂ := by
  have h1 := shell_vacuum_replacement_diff_le_four_sqrt_sum (ι₁ := ι₁) vac hη₁_psd hη₁_tr X₁ hX₁
  have h2 := shell_vacuum_replacement_diff_le_four_sqrt_sum (ι₁ := ι₁) vac hη₂_psd hη₂_tr X₂ hX₂
  have h1' : ‖Matrix.trace (η₁ * X₁) - Matrix.trace (vacReplacementState (fun _ : S₁ => vac) η₁ * X₁)‖ ≤
      4 * Real.sqrt tail₁ :=
    le_trans h1 (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt htail₁) (by norm_num))
  have h2' : ‖Matrix.trace (η₂ * X₂) - Matrix.trace (vacReplacementState (fun _ : S₂ => vac) η₂ * X₂)‖ ≤
      4 * Real.sqrt tail₂ :=
    le_trans h2 (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt htail₂) (by norm_num))
  calc ‖Matrix.trace (η₁ * X₁) - Matrix.trace (η₂ * X₂)‖
      = ‖(Matrix.trace (η₁ * X₁) - Matrix.trace (vacReplacementState (fun _ : S₁ => vac) η₁ * X₁)) -
         (Matrix.trace (η₂ * X₂) - Matrix.trace (vacReplacementState (fun _ : S₂ => vac) η₂ * X₂))‖ := by
        rw [hvac_eq]; ring_nf
    _ ≤ ‖Matrix.trace (η₁ * X₁) - Matrix.trace (vacReplacementState (fun _ : S₁ => vac) η₁ * X₁)‖ +
        ‖Matrix.trace (η₂ * X₂) - Matrix.trace (vacReplacementState (fun _ : S₂ => vac) η₂ * X₂)‖ :=
        norm_sub_le _ _
    _ ≤ 4 * Real.sqrt tail₁ + 4 * Real.sqrt tail₂ := add_le_add h1' h2'

/-- **Blocked `(156)` Defect Bound → Summable Defect Tail Vanishing on Receding Shells:**
Specializes `Sec2_CommonLimit.summable_and_shell_tail_tendsto_zero` to the exact blocked-chain
excess-energy bound `6 * (r - 1) * M_p / κ` from `Sec2_DoubledDefectCompression.lean`! -/
theorem blocked156_receding_shell_tail_tendsto_zero (spec : SpinChainSpec)
    {M_p κ : ℝ} {q : ℤ → ℝ}
    (hq_nn : ∀ x : ℤ, 0 ≤ q x)
    (hfin : ∀ F : Finset ℤ, ∑ x ∈ F, q x ≤ 6 * ((spec.r - 1 : ℕ) : ℝ) * M_p / κ) :
    Summable q ∧ (∑' x : ℤ, q x ≤ 6 * ((spec.r - 1 : ℕ) : ℝ) * M_p / κ) ∧
    (∀ S : ℕ → Finset ℤ, (∀ R : ℕ, ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ x ∈ S k, R ≤ x.natAbs) →
      Tendsto (fun k => ∑ x ∈ S k, q x) atTop (nhds 0) ∧
      Tendsto (fun k => 4 * Real.sqrt (∑ x ∈ S k, q x)) atTop (nhds 0)) :=
  summable_and_shell_tail_tendsto_zero hq_nn hfin

/-! ### Part 3: Simple-Vacuum Normal Ground-State Uniqueness (TeX 293–342) -/

/-- **Positive Spectral Gap Implies Simple Vacuum Kernel:**
On ANY complex pre-Hilbert space `H` with unit vector `Ω : H`, domain subspace
`Dom : Submodule ℂ H`, and operator `K : Dom →ₗ[ℂ] H`, if `g₁ > 0` and
`g₁ * ‖u - ⟨Ω, u⟩ Ω‖² ≤ ⟨u, K u⟩.re` for all `u ∈ Dom`, then `⟨u, K u⟩.re = 0` implies
`u = ⟨Ω, u⟩ • Ω`! -/
theorem simple_kernel_of_spectral_gap {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (Ω : H) (Dom : Submodule ℂ H) (K : Dom →ₗ[ℂ] H)
    {g₁ : ℝ} (hg₁ : 0 < g₁)
    (hgap : ∀ u : Dom, g₁ * ‖(u : H) - inner ℂ Ω (u : H) • Ω‖ ^ 2 ≤ (inner ℂ (u : H) (K u)).re) :
    ∀ u : Dom, (inner ℂ (u : H) (K u)).re = 0 → ∃ c : ℂ, (u : H) = c • Ω := by
  intro u hu0
  have hle : g₁ * ‖(u : H) - inner ℂ Ω (u : H) • Ω‖ ^ 2 ≤ 0 := by
    linarith [hgap u]
  have hsq : ‖(u : H) - inner ℂ Ω (u : H) • Ω‖ ^ 2 = 0 := by
    have hnn : 0 ≤ ‖(u : H) - inner ℂ Ω (u : H) • Ω‖ ^ 2 := sq_nonneg _
    nlinarith
  have hnorm0 : ‖(u : H) - inner ℂ Ω (u : H) • Ω‖ = 0 := sq_eq_zero_iff.mp hsq
  exact ⟨inner ℂ Ω (u : H), sub_eq_zero.mp (norm_eq_zero.mp hnorm0)⟩

-- `normalEnsembleExpect` is defined in `Defs/ExternalInputs.lean`.

/-- **Simple-Vacuum Normal Ground-State Uniqueness (TeX 293–342):**
On ANY complex pre-Hilbert space `H` with unit vector `Ω : H`, domain subspace
`Dom : Submodule ℂ H`, nonnegative operator `K : Dom →ₗ[ℂ] H`, and simple kernel
`∀ u : Dom, ⟨u, K u⟩.re = 0 → ∃ c : ℂ, (u : H) = c • Ω`:
for ANY normal density-operator ensemble `(w, ψ)` (`w_i ≥ 0`, `∑' i, w_i ‖ψ_i‖² = 1`, `ψ_i ∈ Dom`)
satisfying zero excess energy `∑' i, w_i ⟨ψ_i, K ψ_i⟩.re = 0`:
1. Every active component (`w_i > 0`) is a scalar multiple of `Ω`;
2. For EVERY bounded operator `A : H →L[ℂ] H`, `normalEnsembleExpect w ψ A = ⟨Ω, A Ω⟩`! -/
theorem normalEnsembleExpect_eq_vacuum_of_zero_energy {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {ι : Type*}
    (Ω : H) (hΩ : ‖Ω‖ = 1)
    (Dom : Submodule ℂ H) (K : Dom →ₗ[ℂ] H)
    (hK_nn : ∀ u : Dom, 0 ≤ (inner ℂ (u : H) (K u)).re)
    (hker : ∀ u : Dom, (inner ℂ (u : H) (K u)).re = 0 → ∃ c : ℂ, (u : H) = c • Ω)
    (w : ι → ℝ) (ψ : ι → H)
    (hw_nn : ∀ i : ι, 0 ≤ w i)
    (hnorm_sum : HasSum (fun i : ι => w i * ‖ψ i‖ ^ 2) 1)
    (hψ_dom : ∀ i : ι, ψ i ∈ Dom)
    (henergy_sum : Summable (fun i : ι => w i * (inner ℂ (ψ i) (K ⟨ψ i, hψ_dom i⟩)).re))
    (henergy_zero : (∑' i : ι, w i * (inner ℂ (ψ i) (K ⟨ψ i, hψ_dom i⟩)).re) = 0) :
    (∀ i : ι, 0 < w i → ∃ c : ℂ, ψ i = c • Ω) ∧
    (∀ A : H →L[ℂ] H, normalEnsembleExpect w ψ A = inner ℂ Ω (A Ω)) := by
  have hterm_nn : ∀ i : ι, 0 ≤ w i * (inner ℂ (ψ i) (K ⟨ψ i, hψ_dom i⟩)).re :=
    fun i => mul_nonneg (hw_nn i) (hK_nn ⟨ψ i, hψ_dom i⟩)
  have hterm_zero : ∀ i : ι, w i * (inner ℂ (ψ i) (K ⟨ψ i, hψ_dom i⟩)).re = 0 := fun i =>
    le_antisymm (by
      have hle := henergy_sum.le_tsum i (fun j _ => hterm_nn j)
      linarith) (hterm_nn i)
  have hprop : ∀ i : ι, 0 < w i → ∃ c : ℂ, ψ i = c • Ω := by
    intro i hwi
    have he0 : (inner ℂ (ψ i) (K ⟨ψ i, hψ_dom i⟩)).re = 0 :=
      (mul_eq_zero.mp (hterm_zero i)).resolve_left (ne_of_gt hwi)
    exact hker ⟨ψ i, hψ_dom i⟩ he0
  refine ⟨hprop, fun A => ?_⟩
  unfold normalEnsembleExpect
  have hterm_eq : ∀ i : ι,
      (w i : ℂ) * inner ℂ (ψ i) (A (ψ i)) =
        ((w i * ‖ψ i‖ ^ 2 : ℝ) : ℂ) * inner ℂ Ω (A Ω) := by
    intro i
    rcases eq_or_lt_of_le (hw_nn i) with hw0 | hwi
    · simp [← hw0]
    · obtain ⟨c, hc⟩ := hprop i hwi
      rw [hc, map_smul, inner_smul_left, inner_smul_right, norm_smul, hΩ, mul_one]
      have hcc : (starRingEnd ℂ) c * c = ((‖c‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.conj_mul', Complex.ofReal_pow]
      push_cast
      calc (w i : ℂ) * ((starRingEnd ℂ) c * (c * inner ℂ Ω (A Ω)))
          = (w i : ℂ) * ((starRingEnd ℂ) c * c) * inner ℂ Ω (A Ω) := by ring
        _ = (w i : ℂ) * ((‖c‖ ^ 2 : ℝ) : ℂ) * inner ℂ Ω (A Ω) := by rw [hcc]
        _ = (w i : ℂ) * (‖c‖ : ℂ) ^ 2 * inner ℂ Ω (A Ω) := by rw [Complex.ofReal_pow]
  simp_rw [hterm_eq]
  rw [tsum_mul_right, ← Complex.ofReal_tsum, hnorm_sum.tsum_eq, Complex.ofReal_one, one_mul]

/-- **Spectral-Gap Normal Ground-State Uniqueness:**
Combines `simple_kernel_of_spectral_gap` and `normalEnsembleExpect_eq_vacuum_of_zero_energy`! -/
theorem normalEnsembleExpect_eq_vacuum_of_spectral_gap {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {ι : Type*}
    (Ω : H) (hΩ : ‖Ω‖ = 1)
    (Dom : Submodule ℂ H) (K : Dom →ₗ[ℂ] H)
    {g₁ : ℝ} (hg₁ : 0 < g₁)
    (hgap : ∀ u : Dom, g₁ * ‖(u : H) - inner ℂ Ω (u : H) • Ω‖ ^ 2 ≤ (inner ℂ (u : H) (K u)).re)
    (w : ι → ℝ) (ψ : ι → H)
    (hw_nn : ∀ i : ι, 0 ≤ w i)
    (hnorm_sum : HasSum (fun i : ι => w i * ‖ψ i‖ ^ 2) 1)
    (hψ_dom : ∀ i : ι, ψ i ∈ Dom)
    (henergy_sum : Summable (fun i : ι => w i * (inner ℂ (ψ i) (K ⟨ψ i, hψ_dom i⟩)).re))
    (henergy_zero : (∑' i : ι, w i * (inner ℂ (ψ i) (K ⟨ψ i, hψ_dom i⟩)).re) = 0) :
    (∀ i : ι, 0 < w i → ∃ c : ℂ, ψ i = c • Ω) ∧
    (∀ A : H →L[ℂ] H, normalEnsembleExpect w ψ A = inner ℂ Ω (A Ω)) :=
  normalEnsembleExpect_eq_vacuum_of_zero_energy Ω hΩ Dom K
    (fun u => le_trans (mul_nonneg (le_of_lt hg₁) (sq_nonneg _)) (hgap u))
    (simple_kernel_of_spectral_gap Ω Dom K hg₁ hgap)
    w ψ hw_nn hnorm_sum hψ_dom henergy_sum henergy_zero

/-- **End-to-End Section 2 Uniqueness Assembly (`σ = ω` from Mutual Inverse + Normal Vacuum):**
Combines Part 1 (two-sided mutual inverse `α (β x) = x`) and Part 3 (normal zero-energy state
equals vacuum expectation `⟨Ω, π y Ω⟩` on every observable `y`): concludes `σ x = ω x` for EVERY
observable `x`! -/
theorem ground_state_unique_of_disentangling_and_normal_vac {E H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {ι : Type*}
    (α β : E → E) (hαβ : ∀ x : E, α (β x) = x)
    (π : E → (H →L[ℂ] H))
    (Ω : H) (hΩ : ‖Ω‖ = 1)
    (Dom : Submodule ℂ H) (K : Dom →ₗ[ℂ] H)
    (hK_nn : ∀ u : Dom, 0 ≤ (inner ℂ (u : H) (K u)).re)
    (hker : ∀ u : Dom, (inner ℂ (u : H) (K u)).re = 0 → ∃ c : ℂ, (u : H) = c • Ω)
    (w : ι → ℝ) (ψ : ι → H)
    (hw_nn : ∀ i : ι, 0 ≤ w i)
    (hnorm_sum : HasSum (fun i : ι => w i * ‖ψ i‖ ^ 2) 1)
    (hψ_dom : ∀ i : ι, ψ i ∈ Dom)
    (henergy_sum : Summable (fun i : ι => w i * (inner ℂ (ψ i) (K ⟨ψ i, hψ_dom i⟩)).re))
    (henergy_zero : (∑' i : ι, w i * (inner ℂ (ψ i) (K ⟨ψ i, hψ_dom i⟩)).re) = 0)
    (σ ω : E → ℂ)
    (hσ_pull : ∀ y : E, σ (α y) = normalEnsembleExpect w ψ (π y))
    (hω_pull : ∀ y : E, ω (α y) = inner ℂ Ω (π y Ω)) :
    ∀ x : E, σ x = ω x := by
  have hvac := (normalEnsembleExpect_eq_vacuum_of_zero_energy Ω hΩ Dom K hK_nn hker
    w ψ hw_nn hnorm_sum hψ_dom henergy_sum henergy_zero).2
  exact state_eq_of_two_sided_inverse_and_pullback_eq hαβ (fun y => by rw [hσ_pull y, hω_pull y, hvac])

/-! ### Part 4: Full Summable Exterior Tail & Exact Finite-Box Trace-Norm Bound `‖η - D_vac‖₁ ≤ 4 √p_k` (TeX 305–326) -/

/-- **Full Summable Exterior Tail Convergence (`full_tail_tendsto_zero`):**
For ANY nonnegative `q : ℤ → ℝ` with uniform finite-set bound `∑_{x ∈ F} q x ≤ B`, `Summable q`
holds and the full exterior tail `p_k := ∑' x : ℤ, if (k : ℤ) < |x| then q x else 0` satisfies
`p_k → 0` and `4 * Real.sqrt p_k → 0` (matching `LiZouDisentanglingInput.defect_disentangling`
verbatim, independent of any single finite shell `S k`)! -/
theorem full_tail_tendsto_zero {q : ℤ → ℝ} {B : ℝ}
    (hq_nn : ∀ x : ℤ, 0 ≤ q x)
    (hfin : ∀ F : Finset ℤ, ∑ x ∈ F, q x ≤ B) :
    Summable q ∧
    Tendsto (fun k : ℕ => ∑' x : ℤ, if (k : ℤ) < |x| then q x else 0) atTop (nhds 0) ∧
    Tendsto (fun k : ℕ => 4 * Real.sqrt (∑' x : ℤ, if (k : ℤ) < |x| then q x else 0))
      atTop (nhds 0) := by
  have hsum : Summable q := summable_of_sum_le hq_nn hfin
  have htail_nn : ∀ k : ℕ, 0 ≤ ∑' x : ℤ, if (k : ℤ) < |x| then q x else 0 := fun k =>
    tsum_nonneg (fun x => by split_ifs; exact hq_nn x; exact le_rfl)
  have htend : Tendsto (fun k : ℕ => ∑' x : ℤ, if (k : ℤ) < |x| then q x else 0)
      atTop (nhds 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hhas : Tendsto (fun s : Finset ℤ => ∑ b ∈ s, q b) atTop (nhds (∑' b : ℤ, q b)) :=
      hsum.hasSum
    rw [Metric.tendsto_atTop] at hhas
    obtain ⟨F, hF⟩ := hhas (ε / 2) (half_pos hε)
    let K : ℕ := F.sup (fun x : ℤ => x.natAbs)
    refine ⟨K, fun k hk => ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (htail_nn k)]
    have hsum_tail : Summable (fun x : ℤ => if (k : ℤ) < |x| then q x else 0) :=
      Summable.of_nonneg_of_le (fun x => by split_ifs; exact hq_nn x; exact le_rfl)
        (fun x => by split_ifs; exact le_rfl; exact hq_nn x) hsum
    have hsum_in : Summable (fun x : ℤ => if (k : ℤ) < |x| then (0 : ℝ) else q x) :=
      Summable.of_nonneg_of_le (fun x => by split_ifs; exact le_rfl; exact hq_nn x)
        (fun x => by split_ifs; exact hq_nn x; exact le_rfl) hsum
    have hsplit : (∑' x : ℤ, q x) =
        (∑' x : ℤ, if (k : ℤ) < |x| then q x else 0) +
        (∑' x : ℤ, if (k : ℤ) < |x| then (0 : ℝ) else q x) := by
      rw [← hsum_tail.tsum_add hsum_in]
      congr 1; funext x; split_ifs <;> ring
    have hF_le : ∑ x ∈ F, q x ≤ ∑' x : ℤ, if (k : ℤ) < |x| then (0 : ℝ) else q x := by
      have hFeq : ∑ x ∈ F, q x = ∑ x ∈ F, (if (k : ℤ) < |x| then (0 : ℝ) else q x) := by
        refine Finset.sum_congr rfl (fun x hx => ?_)
        have hxK : x.natAbs ≤ K := Finset.le_sup (f := fun y : ℤ => y.natAbs) hx
        have hnot : ¬ ((k : ℤ) < |x|) := by
          have habs : |x| = (x.natAbs : ℤ) := Int.abs_eq_natAbs x
          omega
        simp [hnot]
      rw [hFeq]
      exact hsum_in.sum_le_tsum F (fun x _ => by split_ifs; exact le_rfl; exact hq_nn x)
    have hF1 := hF F (Finset.Subset.refl F)
    rw [Real.dist_eq] at hF1
    have h1 : (∑' x : ℤ, q x) - ∑ x ∈ F, q x < ε / 2 := by
      have := (abs_lt.mp hF1).1; linarith
    linarith
  have hsqrt : Tendsto (fun k : ℕ => 4 * Real.sqrt (∑' x : ℤ, if (k : ℤ) < |x| then q x else 0))
      atTop (nhds 0) := by
    have hcont : Continuous (fun t : ℝ => 4 * Real.sqrt t) :=
      continuous_const.mul Real.continuous_sqrt
    simpa [Function.comp_def] using (hcont.tendsto 0).comp htend
  exact ⟨hsum, htend, hsqrt⟩

/-- **Exact Finite-Box Trace-Norm Vacuum-Replacement Bound (`‖η - D_vac‖₁ ≤ 4 √(∑_{x : S} η(Q_x))`):**
Testing `Δ := η - vacReplacementState (fun _ => vac) η` against its Hermitian sign unitary
`X = U * diag(sign λ) * Uᴴ` (which satisfies `1 - Xᴴ * X = 0 ≥ 0`) inside
`Sec2_CommonLimit.shell_vacuum_replacement_diff_le_four_sqrt_sum` directly proves the exact
finite-dimensional trace-norm inequality `∑ j, |λ_j(η - D_vac)| ≤ 4 √(∑_{x : S} (Tr(η Q_x)).re)`! -/
theorem trace_norm_sub_vacReplacement_le_four_sqrt_sum {ι₁ S : Type*}
    [Fintype ι₁] [DecidableEq ι₁] [Fintype S] [DecidableEq S] {d : ℕ}
    (vac : Fin d) {η : Matrix (ι₁ × (S → Fin d)) (ι₁ × (S → Fin d)) ℂ}
    (hη_psd : η.PosSemidef) (hη_tr : Matrix.trace η = 1) :
    let D_vac := vacReplacementState (fun _ : S => vac) η
    have hΔ_herm : (η - D_vac).IsHermitian := by
      refine hη_psd.isHermitian.sub ?_
      ext a b
      simp only [Matrix.conjTranspose_apply, D_vac, vacReplacementState, innerMarginal]
      by_cases h2 : a.2 = (fun _ : S => vac) ∧ b.2 = (fun _ : S => vac)
      · rcases h2 with ⟨ha, hb⟩
        simp only [ha, hb, and_self, ↓reduceIte, star_sum]
        refine Finset.sum_congr rfl (fun z _ => ?_)
        have hE := congrFun (congrFun hη_psd.isHermitian.eq (a.1, z)) (b.1, z)
        simpa [Matrix.conjTranspose_apply] using hE
      · have h2' : ¬ (b.2 = (fun _ : S => vac) ∧ a.2 = (fun _ : S => vac)) :=
          fun ⟨hb, ha⟩ => h2 ⟨ha, hb⟩
        simp [h2, h2']
    ∑ k : ι₁ × (S → Fin d), |hΔ_herm.eigenvalues k| ≤
      4 * Real.sqrt (∑ x : S, (Matrix.trace (η * shellSiteDefectProj (ι₁ := ι₁) vac x)).re) := by
  intro D_vac hΔ_herm
  let Δ := η - D_vac
  let U : Matrix (ι₁ × (S → Fin d)) (ι₁ × (S → Fin d)) ℂ := (hΔ_herm.eigenvectorUnitary : Matrix _ _ ℂ)
  let sgn : ι₁ × (S → Fin d) → ℂ := fun k => if 0 ≤ hΔ_herm.eigenvalues k then 1 else -1
  let X : Matrix (ι₁ × (S → Fin d)) (ι₁ × (S → Fin d)) ℂ := U * Matrix.diagonal sgn * Uᴴ
  have hU_mul : Uᴴ * U = 1 := by
    have h := Unitary.coe_star_mul_self hΔ_herm.eigenvectorUnitary
    simpa [U, Matrix.star_eq_conjTranspose] using h
  have hU_rmul : U * Uᴴ = 1 := by
    have h := Unitary.coe_mul_star_self hΔ_herm.eigenvectorUnitary
    simpa [U, Matrix.star_eq_conjTranspose] using h
  have hX_unit : Xᴴ * X = 1 := by
    have hX_herm : Xᴴ = X := by
      dsimp only [X]
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        Matrix.mul_assoc]
      congr 1; congr 1
      ext a b
      simp only [Matrix.conjTranspose_apply, Matrix.diagonal_apply, sgn]
      by_cases h : b = a
      · subst h; split_ifs <;> simp
      · simp [h, Ne.symm h]
    rw [hX_herm]
    dsimp only [X]
    calc (U * Matrix.diagonal sgn * Uᴴ) * (U * Matrix.diagonal sgn * Uᴴ)
        = U * Matrix.diagonal sgn * (Uᴴ * U) * Matrix.diagonal sgn * Uᴴ := by
            simp only [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal sgn * Matrix.diagonal sgn) * Uᴴ := by
            rw [hU_mul, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = U * 1 * Uᴴ := by
            congr 1; congr 1
            rw [Matrix.diagonal_mul_diagonal]
            ext a b
            simp only [Matrix.diagonal_apply, Matrix.one_apply, sgn]
            by_cases h : a = b
            · subst h; split_ifs <;> simp
            · simp [h]
      _ = 1 := by rw [Matrix.mul_one, hU_rmul]
  have hX_contr : ((1 : Matrix (ι₁ × (S → Fin d)) (ι₁ × (S → Fin d)) ℂ) - Xᴴ * X).PosSemidef := by
    rw [hX_unit, sub_self]; exact Matrix.PosSemidef.zero
  have hspec : Δ = U * Matrix.diagonal (fun k => ((hΔ_herm.eigenvalues k : ℝ) : ℂ)) * Uᴴ := by
    simpa [Δ, U, Unitary.conjStarAlgAut_apply, Function.comp_def, Matrix.star_eq_conjTranspose]
      using hΔ_herm.spectral_theorem
  have htr : Matrix.trace (Δ * X) = ((∑ k, |hΔ_herm.eigenvalues k| : ℝ) : ℂ) := by
    rw [hspec]
    dsimp only [X]
    have hmul : (U * Matrix.diagonal (fun k => ((hΔ_herm.eigenvalues k : ℝ) : ℂ)) * Uᴴ) *
        (U * Matrix.diagonal sgn * Uᴴ) =
        U * Matrix.diagonal (fun k => ((|hΔ_herm.eigenvalues k| : ℝ) : ℂ)) * Uᴴ := by
      calc (U * Matrix.diagonal (fun k => ((hΔ_herm.eigenvalues k : ℝ) : ℂ)) * Uᴴ) *
            (U * Matrix.diagonal sgn * Uᴴ)
          = U * Matrix.diagonal (fun k => ((hΔ_herm.eigenvalues k : ℝ) : ℂ)) *
              (Uᴴ * U) * Matrix.diagonal sgn * Uᴴ := by simp only [Matrix.mul_assoc]
        _ = U * (Matrix.diagonal (fun k => ((hΔ_herm.eigenvalues k : ℝ) : ℂ)) *
              Matrix.diagonal sgn) * Uᴴ := by rw [hU_mul, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = U * Matrix.diagonal (fun k => ((|hΔ_herm.eigenvalues k| : ℝ) : ℂ)) * Uᴴ := by
            congr 1; congr 1
            rw [Matrix.diagonal_mul_diagonal]
            congr 1; funext k; dsimp only [sgn]
            by_cases hk : 0 ≤ hΔ_herm.eigenvalues k
            · simp [hk, abs_of_nonneg hk]
            · simp [hk, abs_of_neg (lt_of_not_ge hk)]
    rw [hmul, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU_mul, Matrix.one_mul,
      Matrix.trace_diagonal, Complex.ofReal_sum]
  have h4 := shell_vacuum_replacement_diff_le_four_sqrt_sum (ι₁ := ι₁) vac hη_psd hη_tr X hX_contr
  have hdiff : Matrix.trace (η * X) - Matrix.trace (D_vac * X) = Matrix.trace (Δ * X) := by
    rw [← Matrix.trace_sub, ← Matrix.sub_mul]
  rw [hdiff, htr, Complex.norm_real, Real.norm_of_nonneg
    (Finset.sum_nonneg (fun _ _ => abs_nonneg _))] at h4
  exact h4

/-- **Full-Tail Majorant Corollary (`‖η - D_vac‖₁ ≤ 4 √p_k` independent of outer box size `m`):**
Whenever every site `x : S` of the outer added shell maps injectively into `{z : ℤ | (k : ℤ) < |z|}`
with `(Tr(η Q_x)).re ≤ q (pos x)` for a summable nonnegative `q : ℤ → ℝ`, the finite trace norm
`‖η - D_vac‖₁` is bounded by `4 √(p_k)` where `p_k = ∑' z : ℤ, if (k : ℤ) < |z| then q z else 0`! -/
theorem trace_norm_sub_vacReplacement_le_four_sqrt_full_tail {ι₁ S : Type*}
    [Fintype ι₁] [DecidableEq ι₁] [Fintype S] [DecidableEq S] {d : ℕ}
    (vac : Fin d) {η : Matrix (ι₁ × (S → Fin d)) (ι₁ × (S → Fin d)) ℂ}
    (hη_psd : η.PosSemidef) (hη_tr : Matrix.trace η = 1)
    {q : ℤ → ℝ} (hq_nn : ∀ z : ℤ, 0 ≤ q z) (hq_sum : Summable q)
    (k : ℕ) (pos : S → ℤ) (hpos_inj : Function.Injective pos)
    (hpos_out : ∀ x : S, (k : ℤ) < |pos x|)
    (hq_dom : ∀ x : S, (Matrix.trace (η * shellSiteDefectProj (ι₁ := ι₁) vac x)).re ≤ q (pos x)) :
    let D_vac := vacReplacementState (fun _ : S => vac) η
    have hΔ_herm : (η - D_vac).IsHermitian := by
      refine hη_psd.isHermitian.sub ?_
      ext a b
      simp only [Matrix.conjTranspose_apply, D_vac, vacReplacementState, innerMarginal]
      by_cases h2 : a.2 = (fun _ : S => vac) ∧ b.2 = (fun _ : S => vac)
      · rcases h2 with ⟨ha, hb⟩
        simp only [ha, hb, and_self, ↓reduceIte, star_sum]
        refine Finset.sum_congr rfl (fun z _ => ?_)
        have hE := congrFun (congrFun hη_psd.isHermitian.eq (a.1, z)) (b.1, z)
        simpa [Matrix.conjTranspose_apply] using hE
      · have h2' : ¬ (b.2 = (fun _ : S => vac) ∧ a.2 = (fun _ : S => vac)) :=
          fun ⟨hb, ha⟩ => h2 ⟨ha, hb⟩
        simp [h2, h2']
    ∑ j : ι₁ × (S → Fin d), |hΔ_herm.eigenvalues j| ≤
      4 * Real.sqrt (∑' z : ℤ, if (k : ℤ) < |z| then q z else 0) := by
  intro D_vac hΔ_herm
  have h1 := trace_norm_sub_vacReplacement_le_four_sqrt_sum (ι₁ := ι₁) vac hη_psd hη_tr
  refine le_trans h1 (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by norm_num))
  have hsum_tail : Summable (fun z : ℤ => if (k : ℤ) < |z| then q z else 0) :=
    Summable.of_nonneg_of_le (fun z => by split_ifs; exact hq_nn z; exact le_rfl)
      (fun z => by split_ifs; exact le_rfl; exact hq_nn z) hq_sum
  calc ∑ x : S, (Matrix.trace (η * shellSiteDefectProj (ι₁ := ι₁) vac x)).re
      ≤ ∑ x : S, q (pos x) := Finset.sum_le_sum (fun x _ => hq_dom x)
    _ = ∑ x : S, (if (k : ℤ) < |pos x| then q (pos x) else 0) :=
          Finset.sum_congr rfl (fun x _ => by simp [hpos_out x])
    _ = ∑ z ∈ Finset.univ.image pos, (if (k : ℤ) < |z| then q z else 0) :=
          (Finset.sum_image (f := fun z : ℤ => if (k : ℤ) < |z| then q z else 0)
            (fun a _ b _ hab => hpos_inj hab)).symm
    _ ≤ ∑' z : ℤ, if (k : ℤ) < |z| then q z else 0 :=
          hsum_tail.sum_le_tsum _ (fun z _ => by split_ifs; exact hq_nn z; exact le_rfl)

/-- **Scaled Finite-Box Full-Tail Evaluation Bound (Derived from `shell_vacuum_replacement_diff_le_four_sqrt_sum`):**
For ANY finite-box density matrix `η` on inner core `ι₁` × outer shell `S → Fin D`, ANY matrix `X`
with operator norm `≤ c` (`c² • 1 - Xᴴ * X ≥ 0`, `c ≥ 0`), and ANY summable nonnegative `q : ℤ → ℝ`
dominating the shell-site defect probabilities on sites `pos : S → ℤ` (injective, `|pos x| > r`):
`‖Tr(η * X) - Tr(vacReplacementState vac η * X)‖ ≤ 4 √(tail r) * c`. -/
theorem shell_vacuum_replacement_diff_le_four_sqrt_full_tail_scaled {ι₁ S : Type*}
    [Fintype ι₁] [DecidableEq ι₁] [Fintype S] [DecidableEq S] {D : ℕ}
    (vac : Fin D) {η : Matrix (ι₁ × (S → Fin D)) (ι₁ × (S → Fin D)) ℂ}
    (hη_psd : η.PosSemidef) (hη_tr : Matrix.trace η = 1)
    {q : ℤ → ℝ} (hq_nn : ∀ z : ℤ, 0 ≤ q z) (hq_sum : Summable q)
    (r : ℕ) (pos : S → ℤ) (hpos_inj : Function.Injective pos)
    (hpos_out : ∀ x : S, (r : ℤ) < |pos x|)
    (hq_dom : ∀ x : S, (Matrix.trace (η * shellSiteDefectProj (ι₁ := ι₁) vac x)).re ≤ q (pos x))
    (X : Matrix (ι₁ × (S → Fin D)) (ι₁ × (S → Fin D)) ℂ)
    (c : ℝ) (hc : 0 ≤ c)
    (hX : (((c ^ 2 : ℝ) : ℂ) • (1 : Matrix (ι₁ × (S → Fin D)) (ι₁ × (S → Fin D)) ℂ) - Xᴴ * X).PosSemidef) :
    ‖Matrix.trace (η * X) - Matrix.trace (vacReplacementState (fun _ : S => vac) η * X)‖ ≤
      4 * Real.sqrt (∑' z : ℤ, if (r : ℤ) < |z| then q z else 0) * c := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · have hX0 : X = 0 := by
      have hneg : (-(Xᴴ * X)).PosSemidef := by simpa using hX
      ext i j
      have hq1 := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hneg).2 (Pi.single j 1)
      have hq2 := (Matrix.posSemidef_iff_dotProduct_mulVec.mp
        (Matrix.posSemidef_conjTranspose_mul_self X)).2 (Pi.single j 1)
      have hdiag : (star (Pi.single j (1 : ℂ)) ⬝ᵥ ((Xᴴ * X) *ᵥ Pi.single j 1)) = (Xᴴ * X) j j := by
        simp [dotProduct, Matrix.mulVec, Pi.single_apply]
      have hdiag_neg : (star (Pi.single j (1 : ℂ)) ⬝ᵥ ((-(Xᴴ * X)) *ᵥ Pi.single j 1)) = -((Xᴴ * X) j j) := by
        rw [Matrix.neg_mulVec, dotProduct_neg, hdiag]
      rw [hdiag] at hq2
      rw [hdiag_neg] at hq1
      have hre1 : -((Xᴴ * X) j j).re ≥ 0 := by
        have := (Complex.le_def.mp hq1).1
        simpa using this
      have hre2 : ((Xᴴ * X) j j).re ≥ 0 := (Complex.le_def.mp hq2).1
      have hre0 : ((Xᴴ * X) j j).re = 0 := by linarith
      have hsum_eq : ((Xᴴ * X) j j).re = ∑ k, ‖X k j‖ ^ 2 := by
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum]
        refine Finset.sum_congr rfl (fun k _ => ?_)
        have hmul : (star (X k j) * X k j).re = ‖X k j‖ ^ 2 := by
          rw [RCLike.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
        exact hmul
      rw [hsum_eq] at hre0
      have hki : ‖X i j‖ ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => sq_nonneg ‖X k j‖)).mp hre0 i (Finset.mem_univ i)
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hki)
    simp [hX0]
  · let Y : Matrix (ι₁ × (S → Fin D)) (ι₁ × (S → Fin D)) ℂ := ((c⁻¹ : ℝ) : ℂ) • X
    have hY_contr : ((1 : Matrix (ι₁ × (S → Fin D)) (ι₁ × (S → Fin D)) ℂ) - Yᴴ * Y).PosSemidef := by
      have hscale : (1 : Matrix (ι₁ × (S → Fin D)) (ι₁ × (S → Fin D)) ℂ) - Yᴴ * Y =
          ((c⁻¹ ^ 2 : ℝ) : ℂ) •
            ((((c ^ 2 : ℝ) : ℂ) • (1 : Matrix (ι₁ × (S → Fin D)) (ι₁ × (S → Fin D)) ℂ)) - Xᴴ * X) := by
        dsimp only [Y]
        rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_sub, smul_smul]
        have hstar : star ((c⁻¹ : ℝ) : ℂ) = ((c⁻¹ : ℝ) : ℂ) := by simp
        have hcne : c ≠ 0 := ne_of_gt hc_pos
        have h1 : ((c⁻¹ ^ 2 : ℝ) : ℂ) * ((c ^ 2 : ℝ) : ℂ) = 1 := by
          norm_cast; field_simp [hcne]
        have h2 : ((c⁻¹ : ℝ) : ℂ) * ((c⁻¹ : ℝ) : ℂ) = ((c⁻¹ ^ 2 : ℝ) : ℂ) := by
          push_cast; ring
        rw [hstar, h1, h2, one_smul]
      rw [hscale]
      rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨?_, fun v => ?_⟩
      · rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, hX.isHermitian.eq]
        simp
      · rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
        have hv := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hX).2 v
        have hc2_nn : (0 : ℂ) ≤ ((c⁻¹ ^ 2 : ℝ) : ℂ) :=
          Complex.le_def.mpr ⟨by rw [Complex.zero_re, Complex.ofReal_re]; exact sq_nonneg c⁻¹,
            by rw [Complex.zero_im, Complex.ofReal_im]⟩
        exact mul_nonneg hc2_nn hv
    have h4 := shell_vacuum_replacement_diff_le_four_sqrt_sum (ι₁ := ι₁) vac hη_psd hη_tr Y hY_contr
    have hsum_tail : Summable (fun z : ℤ => if (r : ℤ) < |z| then q z else 0) :=
      Summable.of_nonneg_of_le (fun z => by split_ifs; exact hq_nn z; exact le_rfl)
        (fun z => by split_ifs; exact le_rfl; exact hq_nn z) hq_sum
    have htail_le : ∑ x : S, (Matrix.trace (η * shellSiteDefectProj (ι₁ := ι₁) vac x)).re ≤
        ∑' z : ℤ, if (r : ℤ) < |z| then q z else 0 := by
      calc ∑ x : S, (Matrix.trace (η * shellSiteDefectProj (ι₁ := ι₁) vac x)).re
          ≤ ∑ x : S, q (pos x) := Finset.sum_le_sum (fun x _ => hq_dom x)
        _ = ∑ x : S, (if (r : ℤ) < |pos x| then q (pos x) else 0) :=
              Finset.sum_congr rfl (fun x _ => by simp [hpos_out x])
        _ = ∑ z ∈ Finset.univ.image pos, (if (r : ℤ) < |z| then q z else 0) :=
              (Finset.sum_image (f := fun z : ℤ => if (r : ℤ) < |z| then q z else 0)
                (fun a _ b _ hab => hpos_inj hab)).symm
        _ ≤ ∑' z : ℤ, if (r : ℤ) < |z| then q z else 0 :=
              hsum_tail.sum_le_tsum _ (fun z _ => by split_ifs; exact hq_nn z; exact le_rfl)
    have h4' : ‖Matrix.trace (η * Y) - Matrix.trace (vacReplacementState (fun _ : S => vac) η * Y)‖ ≤
        4 * Real.sqrt (∑' z : ℤ, if (r : ℤ) < |z| then q z else 0) :=
      le_trans h4 (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt htail_le) (by norm_num))
    have hX_eq : X = ((c : ℝ) : ℂ) • Y := by
      dsimp only [Y]
      rw [smul_smul]
      have h1 : ((c : ℝ) : ℂ) * ((c⁻¹ : ℝ) : ℂ) = 1 := by
        norm_cast; field_simp [ne_of_gt hc_pos]
      rw [h1, one_smul]
    have hdiff : Matrix.trace (η * X) - Matrix.trace (vacReplacementState (fun _ : S => vac) η * X) =
        ((c : ℝ) : ℂ) * (Matrix.trace (η * Y) - Matrix.trace (vacReplacementState (fun _ : S => vac) η * Y)) := by
      have hA : Matrix.trace (η * X) = ((c : ℝ) : ℂ) * Matrix.trace (η * Y) := by
        conv_lhs => rw [hX_eq]
        rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
      have hB : Matrix.trace (vacReplacementState (fun _ : S => vac) η * X) =
          ((c : ℝ) : ℂ) * Matrix.trace (vacReplacementState (fun _ : S => vac) η * Y) := by
        conv_lhs => rw [hX_eq]
        rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
      rw [hA, hB]; ring
    rw [hdiff, norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hc_pos), mul_comm]
    exact mul_le_mul_of_nonneg_right h4' (le_of_lt hc_pos)

-- `BlockCoreIdx`, `BlockShellIdx`, `boxPos`, `boxSplitEquiv`, `boxSiteDefectProj`, `boxVacReplacement`
-- are defined in `Defs/ExternalInputs.lean`.

/-- **Centered Finite-Box Vacuum-Replacement Evaluation Bound:**
Reindexing `shell_vacuum_replacement_diff_le_four_sqrt_full_tail_scaled` along `boxSplitEquiv` gives
`‖Tr(η * X) - Tr(boxVacReplacement vac r M hrM η * X)‖ ≤ 4 √(tail r) * c` for any box observable
`X` on `[-M, M]` (`r ≤ M`) with `c² • 1 - Xᴴ * X ≥ 0`! -/
theorem boxVacReplacement_diff_le_four_sqrt_full_tail {D_blk : ℕ}
    (vac : Fin D_blk) (r M : ℕ) (hrM : r ≤ M)
    {η : Matrix (Fin (2 * M + 1) → Fin D_blk) (Fin (2 * M + 1) → Fin D_blk) ℂ}
    (hη_psd : η.PosSemidef) (hη_tr : Matrix.trace η = 1)
    {q : ℤ → ℝ} (hq_nn : ∀ z : ℤ, 0 ≤ q z) (hq_sum : Summable q)
    (hq_dom : ∀ i : Fin (2 * M + 1), (Matrix.trace (η * boxSiteDefectProj vac M i)).re ≤ q (boxPos M i))
    (X : Matrix (Fin (2 * M + 1) → Fin D_blk) (Fin (2 * M + 1) → Fin D_blk) ℂ)
    (c : ℝ) (hc : 0 ≤ c)
    (hX : (((c ^ 2 : ℝ) : ℂ) • (1 : Matrix _ _ ℂ) - Xᴴ * X).PosSemidef) :
    ‖Matrix.trace (η * X) - Matrix.trace (boxVacReplacement vac r M hrM η * X)‖ ≤
      4 * Real.sqrt (∑' z : ℤ, if (r : ℤ) < |z| then q z else 0) * c := by
  let e := boxSplitEquiv D_blk r M hrM
  let η' := Matrix.reindex e e η
  let X' := Matrix.reindex e e X
  have htrace_reidx : ∀ A B : Matrix (Fin (2 * M + 1) → Fin D_blk) (Fin (2 * M + 1) → Fin D_blk) ℂ,
      Matrix.trace (Matrix.reindex e e A * Matrix.reindex e e B) = Matrix.trace (A * B) := by
    intro A B
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
    exact Fintype.sum_equiv e.symm _ _ (fun a => Fintype.sum_equiv e.symm _ _ (fun b => rfl))
  have hη'_psd : η'.PosSemidef := hη_psd.submatrix e.symm
  have hη'_tr : Matrix.trace η' = 1 := by
    simp only [η', Matrix.trace, Matrix.diag, Matrix.reindex_apply, Matrix.submatrix_apply]
    exact (Fintype.sum_equiv e.symm (fun i => η (e.symm i) (e.symm i))
      (fun i => η i i) (fun _ => rfl)).trans hη_tr
  have hX'_contr : (((c ^ 2 : ℝ) : ℂ) • (1 : Matrix _ _ ℂ) - X'ᴴ * X').PosSemidef := by
    have hreidx : (((c ^ 2 : ℝ) : ℂ) • (1 : Matrix _ _ ℂ) - X'ᴴ * X') =
        Matrix.reindex e e (((c ^ 2 : ℝ) : ℂ) • (1 : Matrix _ _ ℂ) - Xᴴ * X) := by
      ext a b
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.mul_apply,
        Matrix.conjTranspose_apply, X', Matrix.reindex_apply, Matrix.submatrix_apply]
      congr 1
      · by_cases h : a = b
        · subst h; simp
        · have h' : e.symm a ≠ e.symm b := fun he => h (e.symm.injective he)
          simp [h, h']
      · exact Fintype.sum_equiv e.symm _ _ (fun _ => rfl)
    rw [hreidx]
    exact hX.submatrix e.symm
  have hproj_eq : ∀ x : BlockShellIdx r M,
      Matrix.reindex e e (boxSiteDefectProj vac M x.1) =
        shellSiteDefectProj (ι₁ := BlockCoreIdx D_blk r) vac x := by
    intro x; ext a b
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, boxSiteDefectProj,
      shellSiteDefectProj, Matrix.of_apply]
    have hval : e.symm a x.1 = a.2 x := by
      change (if h : r < ((x.1.val : ℤ) - (M : ℤ)).natAbs then a.2 ⟨x.1, h⟩ else _) = a.2 x
      simp [x.2]
    have heq : e.symm a = e.symm b ↔ a = b := e.symm.injective.eq_iff
    simp [heq, hval]
  have hpos_inj : Function.Injective (fun x : BlockShellIdx r M => boxPos M x.1) := by
    intro x y hxy
    dsimp only [boxPos] at hxy
    exact Subtype.ext (Fin.ext (by omega))
  have hpos_out : ∀ x : BlockShellIdx r M, (r : ℤ) < |boxPos M x.1| := by
    intro x
    have h := x.2
    dsimp only [boxPos]
    have habs : |(x.1.val : ℤ) - (M : ℤ)| = (((x.1.val : ℤ) - (M : ℤ)).natAbs : ℤ) :=
      Int.abs_eq_natAbs _
    omega
  have hq_dom' : ∀ x : BlockShellIdx r M,
      (Matrix.trace (η' * shellSiteDefectProj (ι₁ := BlockCoreIdx D_blk r) vac x)).re ≤
        q (boxPos M x.1) := by
    intro x
    rw [← hproj_eq x, htrace_reidx]
    exact hq_dom x.1
  have h1 := shell_vacuum_replacement_diff_le_four_sqrt_full_tail_scaled (ι₁ := BlockCoreIdx D_blk r)
    vac hη'_psd hη'_tr hq_nn hq_sum r (fun x => boxPos M x.1) hpos_inj hpos_out hq_dom'
    X' c hc hX'_contr
  have htr1 : Matrix.trace (η' * X') = Matrix.trace (η * X) := htrace_reidx η X
  have htr2 : Matrix.trace (vacReplacementState (fun _ : BlockShellIdx r M => vac) η' * X') =
      Matrix.trace (boxVacReplacement vac r M hrM η * X) := by
    dsimp only [boxVacReplacement, η', X']
    have h1' : Matrix.reindex e e (Matrix.reindex e.symm e.symm
        (vacReplacementState (fun _ : BlockShellIdx r M => vac) (Matrix.reindex e e η))) =
        vacReplacementState (fun _ : BlockShellIdx r M => vac) (Matrix.reindex e e η) := by
      ext a b; simp [Matrix.reindex_apply, Matrix.submatrix_apply]
    rw [← htrace_reidx, h1']
  rw [htr1, htr2] at h1
  exact h1

/-- Normal-ensemble contractivity (`|ω(B)| ≤ ‖B‖`) and linearity under subtraction. -/
theorem norm_normalEnsembleExpect_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {ι : Type*} (w : ι → ℝ) (Φ : ι → H)
    (hw_nn : ∀ k, 0 ≤ w k) (hnorm : HasSum (fun k => w k * ‖Φ k‖ ^ 2) 1)
    (B : H →L[ℂ] H) :
    ‖normalEnsembleExpect w Φ B‖ ≤ ‖B‖ := by
  have hterm_le : ∀ k, ‖(w k : ℂ) * inner ℂ (Φ k) (B (Φ k))‖ ≤ ‖B‖ * (w k * ‖Φ k‖ ^ 2) := by
    intro k
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw_nn k)]
    have hi : ‖inner ℂ (Φ k) (B (Φ k))‖ ≤ ‖Φ k‖ * (‖B‖ * ‖Φ k‖) :=
      le_trans (norm_inner_le_norm (Φ k) (B (Φ k)))
        (mul_le_mul_of_nonneg_left (B.le_opNorm (Φ k)) (norm_nonneg _))
    calc w k * ‖inner ℂ (Φ k) (B (Φ k))‖
        ≤ w k * (‖Φ k‖ * (‖B‖ * ‖Φ k‖)) := mul_le_mul_of_nonneg_left hi (hw_nn k)
      _ = ‖B‖ * (w k * ‖Φ k‖ ^ 2) := by ring
  have hsum_bd : Summable (fun k => ‖B‖ * (w k * ‖Φ k‖ ^ 2)) := hnorm.summable.mul_left ‖B‖
  have hsum_norm : Summable (fun k => ‖(w k : ℂ) * inner ℂ (Φ k) (B (Φ k))‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_le hsum_bd
  calc ‖normalEnsembleExpect w Φ B‖
      ≤ ∑' k, ‖(w k : ℂ) * inner ℂ (Φ k) (B (Φ k))‖ := norm_tsum_le_tsum_norm hsum_norm
    _ ≤ ∑' k, ‖B‖ * (w k * ‖Φ k‖ ^ 2) := hsum_norm.tsum_le_tsum hterm_le hsum_bd
    _ = ‖B‖ * ∑' k, w k * ‖Φ k‖ ^ 2 := tsum_mul_left
    _ = ‖B‖ := by rw [hnorm.tsum_eq, mul_one]

theorem normalEnsembleExpect_sub {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {ι : Type*} (w : ι → ℝ) (Φ : ι → H)
    (hw_nn : ∀ k, 0 ≤ w k) (hnorm : HasSum (fun k => w k * ‖Φ k‖ ^ 2) 1)
    (A B : H →L[ℂ] H) :
    normalEnsembleExpect w Φ (A - B) = normalEnsembleExpect w Φ A - normalEnsembleExpect w Φ B := by
  have hsumm : ∀ C : H →L[ℂ] H, Summable (fun k => (w k : ℂ) * inner ℂ (Φ k) (C (Φ k))) := by
    intro C
    refine Summable.of_norm ?_
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_)
      (hnorm.summable.mul_left ‖C‖)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw_nn k)]
    have hi : ‖inner ℂ (Φ k) (C (Φ k))‖ ≤ ‖Φ k‖ * (‖C‖ * ‖Φ k‖) :=
      le_trans (norm_inner_le_norm (Φ k) (C (Φ k)))
        (mul_le_mul_of_nonneg_left (C.le_opNorm (Φ k)) (norm_nonneg _))
    calc w k * ‖inner ℂ (Φ k) (C (Φ k))‖
        ≤ w k * (‖Φ k‖ * (‖C‖ * ‖Φ k‖)) := mul_le_mul_of_nonneg_left hi (hw_nn k)
      _ = ‖C‖ * (w k * ‖Φ k‖ ^ 2) := by ring
  unfold normalEnsembleExpect
  rw [← (hsumm A).tsum_sub (hsumm B)]
  congr 1; funext k
  rw [show (A - B) (Φ k) = A (Φ k) - B (Φ k) from rfl, inner_sub_right, mul_sub]

/-! ### Part 5: Negative-Frequency Rank-One Support Exclusion (TeX 328–342, ZERO Domain/Energy Assumption!) -/

-- `negFreqRankOneOp` is defined in `Defs/ExternalInputs.lean`.

/-- **TeX 328–342 Negative-Frequency Support Exclusion (NO `Dom K` / NO Prior Zero-Energy Assumption!):**
On ANY complex Hilbert space `H` with unit vector `Ω`, suppose a normal density-operator ensemble
`(w, ψ)` (`w_i ≥ 0`, `HasSum (fun i => w_i * ‖ψ_i‖²) 1`) satisfies `σ(A_f(v)^* A_f(v)) = 0` for
every rank-one negative-frequency smeared test `A_f(v) = |Ω⟩⟨v| F_α(-K)` across a family
`{F_α}` separating `(ℂ Ω)⊥` (`∀ x, (∀ α, F_α x = 0) → ∃ c : ℂ, x = c • Ω`, which holds for
`ker K = ℂ Ω` by spectral calculus of `K ≥ 0`).
Then WITHOUT assuming `ψ_i ∈ Dom K` or `∑ w_i ⟨ψ_i, K ψ_i⟩ = 0`:
1. Every active vector `ψ_i` (`0 < w_i`) lies in `ℂ Ω` (`∃ c : ℂ, ψ_i = c • Ω`), and
2. `normalEnsembleExpect w ψ B = ⟨Ω, B Ω⟩` for EVERY bounded operator `B : H →L[ℂ] H`! -/
theorem normalEnsembleExpect_eq_vacuum_of_negative_frequency_vanishing {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {ι α : Type*}
    (Ω : H) (hΩ : ‖Ω‖ = 1)
    (FnegK : α → (H →L[ℂ] H))
    (hker_sep : ∀ x : H, (∀ a : α, FnegK a x = 0) → ∃ c : ℂ, x = c • Ω)
    (w : ι → ℝ) (ψ : ι → H)
    (hw_nn : ∀ i : ι, 0 ≤ w i)
    (hnorm_sum : HasSum (fun i : ι => w i * ‖ψ i‖ ^ 2) 1)
    (hneg_freq : ∀ (a : α) (v : H),
      normalEnsembleExpect w ψ (star (negFreqRankOneOp Ω v (FnegK a)) *
        negFreqRankOneOp Ω v (FnegK a)) = 0) :
    (∀ i : ι, 0 < w i → ∃ c : ℂ, ψ i = c • Ω) ∧
    (∀ B : H →L[ℂ] H, normalEnsembleExpect w ψ B = inner ℂ Ω (B Ω)) := by
  have hcol : ∀ i : ι, 0 < w i → ∃ c : ℂ, ψ i = c • Ω := by
    intro i hwi
    refine hker_sep (ψ i) (fun a => ?_)
    let v : H := FnegK a (ψ i)
    let A := negFreqRankOneOp Ω v (FnegK a)
    have hterm : ∀ j : ι,
        (w j : ℂ) * inner ℂ (ψ j) ((star A * A) (ψ j)) =
          ((w j * ‖inner ℂ v (FnegK a (ψ j))‖ ^ 2 : ℝ) : ℂ) := by
      intro j
      change (w j : ℂ) * inner ℂ (ψ j) (ContinuousLinearMap.adjoint A (A (ψ j))) = _
      rw [ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K]
      have hA_norm : ‖A (ψ j)‖ = ‖inner ℂ v (FnegK a (ψ j))‖ := by
        dsimp only [A, negFreqRankOneOp]
        rw [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply,
          innerSL_apply_apply, norm_smul, hΩ, mul_one]
      rw [hA_norm, Complex.ofReal_mul, Complex.ofReal_pow]
      rfl
    have hsumA : Summable (fun j : ι => w j * ‖inner ℂ v (FnegK a (ψ j))‖ ^ 2) := by
      refine Summable.of_nonneg_of_le (fun j => mul_nonneg (hw_nn j) (sq_nonneg _)) (fun j => ?_)
        (hnorm_sum.summable.mul_left ((‖v‖ * ‖FnegK a‖) ^ 2))
      have hle : ‖inner ℂ v (FnegK a (ψ j))‖ ≤ (‖v‖ * ‖FnegK a‖) * ‖ψ j‖ :=
        le_trans (norm_inner_le_norm v (FnegK a (ψ j)))
          (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left ((FnegK a).le_opNorm (ψ j)) (norm_nonneg v))
      have hsq : ‖inner ℂ v (FnegK a (ψ j))‖ ^ 2 ≤ ((‖v‖ * ‖FnegK a‖) * ‖ψ j‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hle 2
      calc w j * ‖inner ℂ v (FnegK a (ψ j))‖ ^ 2
          ≤ w j * ((‖v‖ * ‖FnegK a‖) * ‖ψ j‖) ^ 2 := mul_le_mul_of_nonneg_left hsq (hw_nn j)
        _ = (‖v‖ * ‖FnegK a‖) ^ 2 * (w j * ‖ψ j‖ ^ 2) := by ring
    have hzero : (∑' j : ι, (w j : ℂ) * inner ℂ (ψ j) ((star A * A) (ψ j))).re = 0 := by
      have h := congrArg Complex.re (hneg_freq a v)
      simpa [normalEnsembleExpect, A] using h
    simp_rw [hterm] at hzero
    rw [← Complex.ofReal_tsum, Complex.ofReal_re] at hzero
    have hterm_i : w i * ‖inner ℂ v (FnegK a (ψ i))‖ ^ 2 = 0 := by
      by_contra hne
      have hpos : 0 < w i * ‖inner ℂ v (FnegK a (ψ i))‖ ^ 2 :=
        lt_of_le_of_ne (mul_nonneg (hw_nn i) (sq_nonneg _)) (Ne.symm hne)
      have hle : w i * ‖inner ℂ v (FnegK a (ψ i))‖ ^ 2 ≤
          ∑' j : ι, w j * ‖inner ℂ v (FnegK a (ψ j))‖ ^ 2 :=
        hsumA.le_tsum i (fun j _ => mul_nonneg (hw_nn j) (sq_nonneg _))
      linarith
    have hnorm0 : ‖inner ℂ v v‖ ^ 2 = 0 := (mul_eq_zero.mp hterm_i).resolve_left (ne_of_gt hwi)
    have hinner0 : inner ℂ v v = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0)
    exact inner_self_eq_zero.mp hinner0
  refine ⟨hcol, fun B => ?_⟩
  have htermB : ∀ i : ι,
      (w i : ℂ) * inner ℂ (ψ i) (B (ψ i)) = ((w i * ‖ψ i‖ ^ 2 : ℝ) : ℂ) * inner ℂ Ω (B Ω) := by
    intro i
    by_cases hwi : w i = 0
    · simp [hwi]
    · obtain ⟨c, hc⟩ := hcol i (lt_of_le_of_ne (hw_nn i) (Ne.symm hwi))
      rw [hc, map_smul, inner_smul_left, inner_smul_right, norm_smul, hΩ, mul_one,
        Complex.ofReal_mul, Complex.ofReal_pow]
      have hcc : (starRingEnd ℂ) c * c = ((‖c‖ : ℂ) ^ 2) := by
        rw [Complex.conj_mul']
      calc (w i : ℂ) * ((starRingEnd ℂ) c * (c * inner ℂ Ω (B Ω)))
          = (w i : ℂ) * (((starRingEnd ℂ) c * c) * inner ℂ Ω (B Ω)) := by ring
        _ = (w i : ℂ) * (↑‖c‖ ^ 2 * inner ℂ Ω (B Ω)) := by rw [hcc]
        _ = (w i : ℂ) * ↑‖c‖ ^ 2 * inner ℂ Ω (B Ω) := by ring
  unfold normalEnsembleExpect
  simp_rw [htermB]
  rw [tsum_mul_right, ← Complex.ofReal_tsum, hnorm_sum.tsum_eq, Complex.ofReal_one, one_mul]

/-- **End-to-End Section 2 Uniqueness via Negative-Frequency Exclusion (TeX 240–342):**
Combines Part 1 (`α (β x) = x`) and Part 5 (`normalEnsembleExpect_eq_vacuum_of_negative_frequency_vanishing`,
with ZERO prior `Dom K` or zero-energy assumption!) to prove `∀ x, σ x = ω x` verbatim! -/
theorem ground_state_unique_of_disentangling_and_negative_freq {E H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {ι α_idx : Type*}
    (α β : E → E) (hαβ : ∀ x : E, α (β x) = x)
    (π : E → (H →L[ℂ] H))
    (Ω : H) (hΩ : ‖Ω‖ = 1)
    (FnegK : α_idx → (H →L[ℂ] H))
    (hker_sep : ∀ x : H, (∀ a : α_idx, FnegK a x = 0) → ∃ c : ℂ, x = c • Ω)
    (w : ι → ℝ) (ψ : ι → H)
    (hw_nn : ∀ i : ι, 0 ≤ w i)
    (hnorm_sum : HasSum (fun i : ι => w i * ‖ψ i‖ ^ 2) 1)
    (hneg_freq : ∀ (a : α_idx) (v : H),
      normalEnsembleExpect w ψ (star (negFreqRankOneOp Ω v (FnegK a)) *
        negFreqRankOneOp Ω v (FnegK a)) = 0)
    (σ ω : E → ℂ)
    (hσ_pull : ∀ y : E, σ (α y) = normalEnsembleExpect w ψ (π y))
    (hω_pull : ∀ y : E, ω (α y) = inner ℂ Ω (π y Ω)) :
    ∀ x : E, σ x = ω x := by
  have hvac := (normalEnsembleExpect_eq_vacuum_of_negative_frequency_vanishing Ω hΩ FnegK hker_sep
    w ψ hw_nn hnorm_sum hneg_freq).2
  exact state_eq_of_two_sided_inverse_and_pullback_eq hαβ (fun y => by rw [hσ_pull y, hω_pull y, hvac])

/-! ### Part 6: Subsequence Blocked-(156) Limit, Partial Trace to Single Copy `σ`, and `defect_disentangling` Assembly (TeX 190–342) -/

/-- **Passing Uniform Finite-Volume Blocked-(156) Defect Sums Along the Common Subsequence:**
If a nonnegative sequence of finite-volume defect expectations `qSeq k x` satisfies the uniform
finite-set bound `κ * ∑ x ∈ F, qSeq k x ≤ C₀` for all sufficiently large `k` (e.g. from
`Sec2_DoubledDefectCompression.disentangled_blocked156_sum_le_of_excess_energy` along the common
subsequence!) and converges pointwise `qSeq k x → ηQ x`, then `0 ≤ ηQ x` and
`κ * ∑ x ∈ F, ηQ x ≤ C₀` for EVERY finite set `F : Finset ℤ`! -/
theorem finite_sum_bound_of_tendsto_blocked_pullback
    {qSeq : ℕ → ℤ → ℝ} {ηQ : ℤ → ℝ} {κ C₀ : ℝ}
    (hq_nn : ∀ k x, 0 ≤ qSeq k x)
    (hlim : ∀ x : ℤ, Tendsto (fun k => qSeq k x) atTop (nhds (ηQ x)))
    (hfin_ev : ∀ F : Finset ℤ, ∃ k₀ : ℕ, ∀ k ≥ k₀, κ * ∑ x ∈ F, qSeq k x ≤ C₀) :
    (∀ x : ℤ, 0 ≤ ηQ x) ∧ (∀ F : Finset ℤ, κ * ∑ x ∈ F, ηQ x ≤ C₀) := by
  refine ⟨fun x => ge_of_tendsto' (hlim x) (fun k => hq_nn k x), fun F => ?_⟩
  obtain ⟨k₀, hk₀⟩ := hfin_ev F
  have hsum_lim : Tendsto (fun k => κ * ∑ x ∈ F, qSeq k x) atTop (nhds (κ * ∑ x ∈ F, ηQ x)) :=
    (tendsto_finsetSum F (fun x _ => hlim x)).const_mul κ
  exact le_of_tendsto hsum_lim (Filter.eventually_atTop.mpr ⟨k₀, hk₀⟩)

/-- **Explicit Partial Trace of a Normal Ensemble on `H_dbl` onto the First Copy `H₁` (TeX 320–326):**
Given ANY normal density-operator ensemble `(w, Φ)` on a doubled Hilbert space `H_dbl`
(`w_k ≥ 0`, `HasSum (fun k => w_k * ‖Φ_k‖²) 1`), a slice family `P : ι₂ → (H_dbl →L[ℂ] H₁)`
(representing `⟨e_m | ·⟩` for an orthonormal basis `{e_m}` of the second copy `H₂`), and a
first-copy lift `lift₁ : (H₁ →L[ℂ] H₁) → (H_dbl →L[ℂ] H_dbl)` satisfying the Parseval / partial-trace
identities:
- `∀ v, HasSum (fun m => ‖P m v‖²) (‖v‖²)`,
- `∀ A v, HasSum (fun m => inner ℂ (P m v) (A (P m v))) (inner ℂ v (lift₁ A v))`,
defines the single-copy normal ensemble `w' (k, m) := w k`, `ψ' (k, m) := P m (Φ k)` on `H₁` and
**PROVES** in pure Mathlib:
1. `∀ p, 0 ≤ w' p`,
2. `HasSum (fun p => w' p * ‖ψ' p‖²) 1`, and
3. `∀ A : H₁ →L[ℂ] H₁, normalEnsembleExpect w' ψ' A = normalEnsembleExpect w Φ (lift₁ A)`! -/
theorem partialTrace_normalEnsemble_on_first_copy {H₁ H_dbl : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H_dbl] [InnerProductSpace ℂ H_dbl]
    {ι₁ ι₂ : Type*}
    (P : ι₂ → (H_dbl →L[ℂ] H₁))
    (lift₁ : (H₁ →L[ℂ] H₁) → (H_dbl →L[ℂ] H_dbl))
    (hparseval : ∀ v : H_dbl, HasSum (fun m : ι₂ => ‖P m v‖ ^ 2) (‖v‖ ^ 2))
    (htrace : ∀ (A : H₁ →L[ℂ] H₁) (v : H_dbl),
      HasSum (fun m : ι₂ => inner ℂ (P m v) (A (P m v))) (inner ℂ v (lift₁ A v)))
    (w : ι₁ → ℝ) (Φ : ι₁ → H_dbl)
    (hw_nn : ∀ k : ι₁, 0 ≤ w k)
    (hnorm_sum : HasSum (fun k : ι₁ => w k * ‖Φ k‖ ^ 2) 1) :
    let w' : ι₁ × ι₂ → ℝ := fun p => w p.1
    let ψ' : ι₁ × ι₂ → H₁ := fun p => P p.2 (Φ p.1)
    (∀ p : ι₁ × ι₂, 0 ≤ w' p) ∧
    HasSum (fun p : ι₁ × ι₂ => w' p * ‖ψ' p‖ ^ 2) 1 ∧
    (∀ A : H₁ →L[ℂ] H₁, normalEnsembleExpect w' ψ' A = normalEnsembleExpect w Φ (lift₁ A)) := by
  intro w' ψ'
  have hfiber_norm : ∀ k : ι₁,
      HasSum (fun m : ι₂ => w k * ‖P m (Φ k)‖ ^ 2) (w k * ‖Φ k‖ ^ 2) := fun k =>
    (hparseval (Φ k)).mul_left (w k)
  have hsum_norm : Summable (fun p : ι₁ × ι₂ => w' p * ‖ψ' p‖ ^ 2) := by
    rw [summable_prod_of_nonneg (fun p => mul_nonneg (hw_nn p.1) (sq_nonneg _))]
    refine ⟨fun k => (hfiber_norm k).summable, ?_⟩
    have heq : (fun k => ∑' m : ι₂, w' (k, m) * ‖ψ' (k, m)‖ ^ 2) = fun k => w k * ‖Φ k‖ ^ 2 := by
      funext k; exact (hfiber_norm k).tsum_eq
    rw [heq]
    exact hnorm_sum.summable
  have hhas_norm : HasSum (fun p : ι₁ × ι₂ => w' p * ‖ψ' p‖ ^ 2) 1 := by
    have h1 := hsum_norm.hasSum
    have htsum : ∑' p : ι₁ × ι₂, w' p * ‖ψ' p‖ ^ 2 = 1 := by
      rw [hsum_norm.tsum_prod]
      have heq : (fun k => ∑' m : ι₂, w' (k, m) * ‖ψ' (k, m)‖ ^ 2) = fun k => w k * ‖Φ k‖ ^ 2 := by
        funext k; exact (hfiber_norm k).tsum_eq
      rw [heq]
      exact hnorm_sum.tsum_eq
    rwa [htsum] at h1
  refine ⟨fun p => hw_nn p.1, hhas_norm, fun A => ?_⟩
  have hsum_A : Summable (fun p : ι₁ × ι₂ => (w' p : ℂ) * inner ℂ (ψ' p) (A (ψ' p))) := by
    refine Summable.of_norm_bounded (g := fun p => ‖A‖ * (w' p * ‖ψ' p‖ ^ 2))
      (hsum_norm.mul_left ‖A‖) (fun p => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw_nn p.1)]
    have h1 : ‖inner ℂ (ψ' p) (A (ψ' p))‖ ≤ ‖A‖ * ‖ψ' p‖ ^ 2 := by
      calc ‖inner ℂ (ψ' p) (A (ψ' p))‖
          ≤ ‖ψ' p‖ * ‖A (ψ' p)‖ := norm_inner_le_norm _ _
        _ ≤ ‖ψ' p‖ * (‖A‖ * ‖ψ' p‖) := mul_le_mul_of_nonneg_left (A.le_opNorm _) (norm_nonneg _)
        _ = ‖A‖ * ‖ψ' p‖ ^ 2 := by ring
    calc w' p * ‖inner ℂ (ψ' p) (A (ψ' p))‖
        ≤ w' p * (‖A‖ * ‖ψ' p‖ ^ 2) := mul_le_mul_of_nonneg_left h1 (hw_nn p.1)
      _ = ‖A‖ * (w' p * ‖ψ' p‖ ^ 2) := by ring
  unfold normalEnsembleExpect
  rw [hsum_A.tsum_prod]
  congr 1; funext k
  exact ((htrace A (Φ k)).mul_left (w k : ℂ)).tsum_eq

/-- **Pure-Mathlib Dominated Convergence for Normal-State Negative-Frequency Vanishing (TeX 336–342):**
Given ANY normal ensemble `(w', ψ')` (`0 ≤ w' p`, `HasSum (fun p => w' p * ‖ψ' p‖ ^ 2) 1`) on `H₁`,
if a uniformly bounded sequence of operators `S : ℕ → (H₁ →L[ℂ] H₁)` (`∀ k, ‖S k‖ ≤ M`) satisfies
`normalEnsembleExpect w' ψ' (star (S k) * S k) = 0` for every `k` and converges strongly
`S k x → T x` for every `x : H₁`, then `normalEnsembleExpect w' ψ' (star T * T) = 0`! -/
theorem normalEnsembleExpect_sq_eq_zero_of_strong_approx {H₁ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    {ι : Type*} (w' : ι → ℝ) (ψ' : ι → H₁)
    (hw_nn : ∀ p : ι, 0 ≤ w' p)
    (hnorm_sum : HasSum (fun p : ι => w' p * ‖ψ' p‖ ^ 2) 1)
    (T : H₁ →L[ℂ] H₁) (S : ℕ → (H₁ →L[ℂ] H₁)) (M : ℝ)
    (hS_bound : ∀ k : ℕ, ‖S k‖ ≤ M)
    (hS_zero : ∀ k : ℕ, normalEnsembleExpect w' ψ' (star (S k) * S k) = 0)
    (hS_strong : ∀ x : H₁, Tendsto (fun k => S k x) atTop (nhds (T x))) :
    normalEnsembleExpect w' ψ' (star T * T) = 0 := by
  have hM_nn : 0 ≤ M := le_trans (norm_nonneg (S 0)) (hS_bound 0)
  have hterm : ∀ (A : H₁ →L[ℂ] H₁) (p : ι),
      (w' p : ℂ) * inner ℂ (ψ' p) ((star A * A) (ψ' p)) =
        ((w' p * ‖A (ψ' p)‖ ^ 2 : ℝ) : ℂ) := by
    intro A p
    change (w' p : ℂ) * inner ℂ (ψ' p) (ContinuousLinearMap.adjoint A (A (ψ' p))) = _
    rw [ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K,
      Complex.ofReal_mul, Complex.ofReal_pow]
    rfl
  have hexp_eq : ∀ (A : H₁ →L[ℂ] H₁),
      normalEnsembleExpect w' ψ' (star A * A) =
        ((∑' p : ι, w' p * ‖A (ψ' p)‖ ^ 2 : ℝ) : ℂ) := by
    intro A
    unfold normalEnsembleExpect
    simp_rw [hterm A]
    rw [← Complex.ofReal_tsum]
  have hterm_zero : ∀ p : ι, w' p * ‖T (ψ' p)‖ ^ 2 = 0 := by
    intro p
    have hlim_p : Tendsto (fun k : ℕ => w' p * ‖S k (ψ' p)‖ ^ 2) atTop
        (nhds (w' p * ‖T (ψ' p)‖ ^ 2)) :=
      ((hS_strong (ψ' p)).norm.pow 2).const_mul (w' p)
    have hseq_p : (fun k : ℕ => w' p * ‖S k (ψ' p)‖ ^ 2) = fun _ => 0 := by
      funext k
      have hsum_k : Summable (fun q : ι => w' q * ‖S k (ψ' q)‖ ^ 2) := by
        refine Summable.of_nonneg_of_le (fun q => mul_nonneg (hw_nn q) (sq_nonneg _)) (fun q => ?_)
          (hnorm_sum.summable.mul_left (M ^ 2))
        have h1 : ‖S k (ψ' q)‖ ≤ M * ‖ψ' q‖ :=
          le_trans ((S k).le_opNorm (ψ' q)) (mul_le_mul_of_nonneg_right (hS_bound k) (norm_nonneg _))
        have h2 : ‖S k (ψ' q)‖ ^ 2 ≤ (M * ‖ψ' q‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h1 2
        calc w' q * ‖S k (ψ' q)‖ ^ 2
            ≤ w' q * (M * ‖ψ' q‖) ^ 2 := mul_le_mul_of_nonneg_left h2 (hw_nn q)
          _ = M ^ 2 * (w' q * ‖ψ' q‖ ^ 2) := by ring
      have htsum0 : ∑' q : ι, w' q * ‖S k (ψ' q)‖ ^ 2 = 0 := by
        have h := congrArg Complex.re (hS_zero k)
        rwa [hexp_eq (S k), Complex.ofReal_re] at h
      have hle : w' p * ‖S k (ψ' p)‖ ^ 2 ≤ ∑' q : ι, w' q * ‖S k (ψ' q)‖ ^ 2 :=
        hsum_k.le_tsum p (fun q _ => mul_nonneg (hw_nn q) (sq_nonneg _))
      linarith [mul_nonneg (hw_nn p) (sq_nonneg ‖S k (ψ' p)‖)]
    rw [hseq_p] at hlim_p
    exact tendsto_nhds_unique hlim_p tendsto_const_nhds
  rw [hexp_eq T]
  simp_rw [hterm_zero]
  simp

/-- **Pure-Mathlib Hermitian Operator-Norm Bound (`∃ M_p ≥ 0, M_p I ± p ≥ 0`):**
For any finite-dimensional Hermitian matrix `p`, `M_p := ∑ k, |h.eigenvalues k|` satisfies `0 ≤ M_p`,
`(M_p • 1 - p).PosSemidef`, and `(M_p • 1 + p).PosSemidef`. -/
theorem exists_hermitian_norm_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : Matrix ι ι ℂ) (hp : p.IsHermitian) :
    ∃ M_p : ℝ, 0 ≤ M_p ∧
      ((M_p : ℂ) • (1 : Matrix ι ι ℂ) - p).PosSemidef ∧
      ((M_p : ℂ) • (1 : Matrix ι ι ℂ) + p).PosSemidef := by
  let M_p : ℝ := ∑ k : ι, |hp.eigenvalues k|
  have hMp_nn : 0 ≤ M_p := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have hbound : ∀ k : ι, |hp.eigenvalues k| ≤ M_p := fun k =>
    Finset.single_le_sum (fun j _ => abs_nonneg (hp.eigenvalues j)) (Finset.mem_univ k)
  let U : Matrix ι ι ℂ := (hp.eigenvectorUnitary : Matrix ι ι ℂ)
  have hU1 : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hp.eigenvectorUnitary.property
  have hst : p = U * Matrix.diagonal (fun k => ((hp.eigenvalues k : ℝ) : ℂ)) * Uᴴ := by
    simpa [U, Unitary.conjStarAlgAut_apply, Function.comp_def, Matrix.star_eq_conjTranspose]
      using hp.spectral_theorem
  have hMI : (M_p : ℂ) • (1 : Matrix ι ι ℂ) = U * Matrix.diagonal (fun _ => (M_p : ℂ)) * Uᴴ := by
    have hd : Matrix.diagonal (fun _ : ι => (M_p : ℂ)) = (M_p : ℂ) • 1 := by
      ext a b; simp [Matrix.diagonal_apply, Matrix.one_apply]
    rw [hd, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hU1]
  refine ⟨M_p, hMp_nn, ?_, ?_⟩
  · have hdiff : (M_p : ℂ) • (1 : Matrix ι ι ℂ) - p =
        U * Matrix.diagonal (fun k => (((M_p - hp.eigenvalues k : ℝ) : ℂ))) * Uᴴ := by
      conv_lhs => rw [hMI, hst]
      rw [← Matrix.sub_mul, ← Matrix.mul_sub]
      congr 1; congr 1; ext a b; simp only [Matrix.sub_apply, Matrix.diagonal_apply]
      split_ifs <;> simp
    rw [hdiff]
    have hd_psd : (Matrix.diagonal (fun k => (((M_p - hp.eigenvalues k : ℝ) : ℂ)))).PosSemidef := by
      rw [Matrix.posSemidef_diagonal_iff]
      intro k; rw [Complex.le_def]; refine ⟨?_, rfl⟩
      simp only [Complex.zero_re, Complex.ofReal_re]
      linarith [(abs_le.mp (hbound k)).2]
    simpa [Matrix.mul_assoc] using hd_psd.mul_mul_conjTranspose_same U
  · have hadd : (M_p : ℂ) • (1 : Matrix ι ι ℂ) + p =
        U * Matrix.diagonal (fun k => (((M_p + hp.eigenvalues k : ℝ) : ℂ))) * Uᴴ := by
      conv_lhs => rw [hMI, hst]
      rw [← Matrix.add_mul, ← Matrix.mul_add]
      congr 1; congr 1; ext a b; simp only [Matrix.add_apply, Matrix.diagonal_apply]
      split_ifs <;> simp
    rw [hadd]
    have hd_psd : (Matrix.diagonal (fun k => (((M_p + hp.eigenvalues k : ℝ) : ℂ)))).PosSemidef := by
      rw [Matrix.posSemidef_diagonal_iff]
      intro k; rw [Complex.le_def]; refine ⟨?_, rfl⟩
      simp only [Complex.zero_re, Complex.ofReal_re]
      linarith [(abs_le.mp (hbound k)).1]
    simpa [Matrix.mul_assoc] using hd_psd.mul_mul_conjTranspose_same U

-- `centerBlockIndex` is defined in `Defs/ExternalInputs.lean`.

-- `rankOneOp` is defined in `Defs/ExternalInputs.lean`.

/-- **Pure-Mathlib Norm-Limit Construction from Dense Eventual Exponential Locality (`Sec2_Line.cauchy_of_exponential_locality`):**
If contractive additive maps `f_seq k : E →+ E` on a complete normed group `E` satisfy eventual
exponential locality with Cauchy fixed-radius truncations on a norm-dense set `D ⊆ E`, then
`f_seq k y` converges for EVERY `y : E`! -/
theorem exists_limit_of_dense_exponential_locality {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    (f_seq : ℕ → E →+ E) (hf_bnd : ∀ k y, ‖f_seq k y‖ ≤ ‖y‖)
    (D : Set E)
    (hD_dense : ∀ (y : E) (ε : ℝ), 0 < ε → ∃ z ∈ D, ‖z - y‖ < ε)
    (hD_loc : ∀ z ∈ D, ∃ (E_loc : ℕ → ℕ → E) (C c : ℝ), 0 ≤ C ∧ 0 < c ∧
      (∀ R, ∃ K₀ : ℕ, ∀ k ≥ K₀, ‖f_seq k z - E_loc R k‖ ≤ C * Real.exp (-c * (R : ℝ))) ∧
      (∀ R, CauchySeq (E_loc R))) :
    ∃ f : E → E, ∀ y : E, Tendsto (fun k => f_seq k y) atTop (nhds (f y)) := by
  have hcauchy_D : ∀ z ∈ D, CauchySeq (fun k => f_seq k z) := by
    intro z hz
    obtain ⟨E_loc, C, c, hC, hc, hloc, hE_cauchy⟩ := hD_loc z hz
    let K₀ : ℕ → ℕ := fun R => Classical.choose (hloc R)
    let E' : ℕ → ℕ → E := fun R k => if k < K₀ R then f_seq k z else E_loc R k
    have hloc' : ∀ R k, ‖f_seq k z - E' R k‖ ≤ C * Real.exp (-c * (R : ℝ)) := by
      intro R k
      dsimp only [E']
      split_ifs with hk
      · rw [sub_self, norm_zero]; positivity
      · exact Classical.choose_spec (hloc R) k (Nat.le_of_not_lt hk)
    have hE'_cauchy : ∀ R, CauchySeq (E' R) := by
      intro R
      rw [Metric.cauchySeq_iff]
      intro ε hε
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp (hE_cauchy R) ε hε
      refine ⟨max N (K₀ R), fun m hm n hn => ?_⟩
      have hm' : ¬ m < K₀ R := not_lt_of_ge (le_trans (le_max_right _ _) hm)
      have hn' : ¬ n < K₀ R := not_lt_of_ge (le_trans (le_max_right _ _) hn)
      simpa only [E', hm', hn', ↓reduceIte] using
        hN m (le_trans (le_max_left _ _) hm) n (le_trans (le_max_left _ _) hn)
    exact cauchy_of_exponential_locality (fun k => f_seq k z) E' C c hC hc hloc' hE'_cauchy
  have hcauchy_all : ∀ y : E, CauchySeq (fun k => f_seq k y) := by
    intro y
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨z, hz, hzy⟩ := hD_dense y (ε / 3) (by linarith)
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp (hcauchy_D z hz) (ε / 3) (by linarith)
    refine ⟨N, fun m hm n hn => ?_⟩
    rw [dist_eq_norm]
    have h1 : ‖f_seq m y - f_seq m z‖ ≤ ‖y - z‖ := by rw [← map_sub]; exact hf_bnd m (y - z)
    have h2 : ‖f_seq m z - f_seq n z‖ < ε / 3 := by simpa [dist_eq_norm] using hN m hm n hn
    have h3 : ‖f_seq n z - f_seq n y‖ ≤ ‖z - y‖ := by rw [← map_sub]; exact hf_bnd n (z - y)
    have hnyz : ‖y - z‖ = ‖z - y‖ := norm_sub_rev y z
    calc ‖f_seq m y - f_seq n y‖
        = ‖(f_seq m y - f_seq m z) + ((f_seq m z - f_seq n z) + (f_seq n z - f_seq n y))‖ := by abel_nf
      _ ≤ ‖f_seq m y - f_seq m z‖ + ‖(f_seq m z - f_seq n z) + (f_seq n z - f_seq n y)‖ := norm_add_le _ _
      _ ≤ ‖f_seq m y - f_seq m z‖ + (‖f_seq m z - f_seq n z‖ + ‖f_seq n z - f_seq n y‖) := by
            linarith [norm_add_le (f_seq m z - f_seq n z) (f_seq n z - f_seq n y)]
      _ < ε := by linarith
  have hex : ∀ y : E, ∃ L : E, Tendsto (fun k => f_seq k y) atTop (nhds L) :=
    fun y => cauchySeq_tendsto_of_complete (hcauchy_all y)
  exact ⟨fun y => Classical.choose (hex y), fun y => Classical.choose_spec (hex y)⟩

/-- **Section 2 End-to-End Assembly (`defect_disentangling_of_subseq_and_normal_partialTrace`, TeX 190–342):**
1. Uses `Eq14_Compactness.periodic_ring_limit_groundState_with_subseq` directly to extract `(ω, ψ, vSeq, hmarg)`
   with `IsGroundState spec ω` and `δ ≤ bulkGap spec ω`.
2. Defines `qActual k x` **EXPLICITLY** at the block-aligned centered site origin `-(b * (ψ (φ k) / 2))` from the actual
   finite-ring Li–Zou (156) blocked disentangled state `η_dis k := T_seq k * (V_k * ρ_σ * V_kᴴ) * (T_seq k)ᴴ`
   and **DERIVES** both `0 ≤ qActual k x` and `κ * ∑ x ∈ F, qActual k x ≤ 6 * (spec.r - 1) * M_p` in pure
   Mathlib via `Sec2_DoubledDefectCompression.disentangled_direct_blockDefect_sum_le_of_excess_energy`!
3. Explicitly forms the displaced state `η = θ ∘ β` via the common-subsequence mutual inverses `α, β`
   (`β (α y) = y`), takes the trace-class limit of the finite-box vacuum replacements `η_r` on `H_vac`,
   **TRANSPORTS** the resulting normal ensemble `(w, Φ_vac)` through the cyclic GNS unitary equivalence
   `U_gns : H_vac ≃ₗᵢ[ℂ] H_dbl` (`U_gns (π_vac (α y) u) = π_dbl y (U_gns u)`), and explicitly takes the
   partial trace over copy 2 (`partialTrace_normalEnsemble_on_first_copy`) to represent `σ` normally in `π₁`!
4. **DERIVES** rank-one negative-frequency vanishing (`normalEnsembleExpect_sq_eq_zero_of_strong_approx`)
   by composing pure Kaplansky strong approximation of `rankOneOp Ω v` by bounded local observables (BEFORE
   smearing!) with the explicit negative-frequency smearing `smear a` (`smear a (rankOneOp Ω v) = negFreqRankOneOp Ω v (FnegK a)`
   and bounded strong continuity) and Bratteli–Robinson II Prop. 5.3.19 ground-state vanishing on smeared
   local observables, closing `σ = ω` via `normalEnsembleExpect_eq_vacuum_of_negative_frequency_vanishing`! -/
theorem defect_disentangling_of_subseq_and_normal_partialTrace (spec : SpinChainSpec)
    (b : ℕ) (hb : 1 ≤ b) (δ : ℝ) (hδ : 0 < δ)
    (hper : ∃ N₀ : ℕ, ∀ (n : ℕ) (hn : 1 ≤ b * n), N₀ ≤ n → δ ≤ ringUntwistedGap spec (b * n) hn)
    (hbridge : ∀ (ω : InfiniteLineState spec.d) (ψ : ℕ → ℕ) (hψ_pos : ∀ k, 1 ≤ b * ψ k)
      (vSeq : ∀ k, (Fin (b * ψ k) → Fin spec.d) → ℂ),
      StrictMono ψ →
      (∀ k, star (vSeq k) ⬝ᵥ vSeq k = 1 ∧
        ringHamiltonian spec (b * ψ k) (Nat.lt_of_lt_of_le Nat.zero_lt_one (hψ_pos k))
          (OnSiteSymmetry.one spec) *ᵥ vSeq k =
          (ringGroundEnergy spec (b * ψ k) (hψ_pos k) (OnSiteSymmetry.one spec) : ℂ) • vSeq k) →
      IsGroundState spec ω →
      δ ≤ bulkGap spec ω →
      (∀ (m : ℕ) (hm : spec.r ≤ m),
        ∃ (k₀ : ℕ) (off : ℕ → ℕ) (hoff : ∀ k, off k + (m + (2 * m + 1) + m) ≤ b * ψ (k + k₀)),
          let βSeq : ℕ → LocalObs spec.d (m + (2 * m + 1) + m) := fun k =>
            vectorRingMarginal (off k) (hoff k) (vSeq (k + k₀))
          (∀ k, IsDensityMatrix (βSeq k) ∧
            SatisfiesEq14 spec.d spec.r m spec.hr hm spec.p (βSeq k) δ) ∧
          Tendsto βSeq atTop (nhds (stateDensityMatrix ω (-(2 * (m : ℤ))) (m + (2 * m + 1) + m)))) →
      -- Part A (`ω`-only): irreducible GNS representation `(H₁, Ω, π₁)` + negative-frequency smearing `smear`
      -- + Kaplansky strong approximation BEFORE smearing + Bratteli–Robinson II Prop. 5.3.19:
      ∃ (H₁ : Type) (_ : NormedAddCommGroup H₁) (_ : InnerProductSpace ℂ H₁) (_ : CompleteSpace H₁)
        (α_idx : Type)
        (Ω : H₁) (π₁ : (a : ℤ) → (m : ℕ) → LocalObs spec.d m → (H₁ →L[ℂ] H₁))
        (FnegK : α_idx → (H₁ →L[ℂ] H₁))
        (smear : α_idx → (H₁ →L[ℂ] H₁) → (H₁ →L[ℂ] H₁)),
        ‖Ω‖ = 1 ∧
        (∀ a m A, ω.eval a m A = inner ℂ Ω (π₁ a m A Ω)) ∧
        (∀ x : H₁, (∀ a : α_idx, FnegK a x = 0) → ∃ c : ℂ, x = c • Ω) ∧
        -- Functional calculus identity on `|Ω⟩⟨v|` (`U(t) Ω = Ω ⇒ smear_a(|Ω⟩⟨v|) = |Ω⟩⟨v| F_a(-K)`, Reed–Simon I VIII.5):
        (∀ (a : α_idx) (v : H₁), smear a (rankOneOp Ω v) = negFreqRankOneOp Ω v (FnegK a)) ∧
        -- Strong continuity of `L¹` time-smearing on norm-bounded sequences (Lebesgue DCT):
        (∀ (a : α_idx) (B : H₁ →L[ℂ] H₁) (BSeq : ℕ → (H₁ →L[ℂ] H₁)) (M : ℝ),
          (∀ k, ‖BSeq k‖ ≤ M) →
          (∀ x : H₁, Tendsto (fun k => BSeq k x) atTop (nhds (B x))) →
          ∃ M' : ℝ, (∀ k, ‖smear a (BSeq k)‖ ≤ M') ∧
            (∀ x : H₁, Tendsto (fun k => smear a (BSeq k) x) atTop (nhds (smear a B x)))) ∧
        -- Pure Kaplansky density BEFORE smearing on irreducible `π₁` (no mention of `f_a`, `K`, or `σ`!):
        (∀ v : H₁,
          ∃ (M : ℝ) (aSeq : ℕ → ℤ) (mSeq : ℕ → ℕ) (ASeq : ∀ k, LocalObs spec.d (mSeq k)),
            (∀ k, ‖π₁ (aSeq k) (mSeq k) (ASeq k)‖ ≤ M) ∧
            (∀ x : H₁, Tendsto (fun k => π₁ (aSeq k) (mSeq k) (ASeq k) x) atTop (nhds (rankOneOp Ω v x)))) ∧
        -- Generic ground-state negative-frequency vanishing on smeared local observables
        -- (Bratteli–Robinson II Prop. 5.3.19; cf. arXiv:2610.24154 Lemma A.8, p. 36):
        (∀ (σ : InfiniteLineState spec.d), IsGroundState spec σ →
          ∀ {ι : Type} (w' : ι → ℝ) (ψ' : ι → H₁),
            (∀ p, 0 ≤ w' p) → HasSum (fun p => w' p * ‖ψ' p‖ ^ 2) 1 →
            (∀ a m A, σ.eval a m A = normalEnsembleExpect w' ψ' (π₁ a m A)) →
            ∀ (a : α_idx) (a₀ : ℤ) (m : ℕ) (A : LocalObs spec.d m),
              normalEnsembleExpect w' ψ' (star (smear a (π₁ a₀ m A)) * smear a (π₁ a₀ m A)) = 0) ∧
        -- Part B: Li–Zou (156) blocked disentangling unitaries `T_seq` on `b * ψ (φ k)` + doubled
        -- common-subsequence finite-volume inverses `(α_seq, β_seq) → (α, β)` + cyclic GNS equivalence
        -- `U_gns : H_vac ≃ₗᵢ[ℂ] H_dbl`:
        ∃ (κ : ℝ) (φ : ℕ → ℕ)
          (T_seq : ∀ k, LocalObs (spec.d * spec.d) (b * ψ (φ k)))
          (E_dbl : Type) (_ : NormedAddCommGroup E_dbl) (_ : CompleteSpace E_dbl)
          (α_seq β_seq : ℕ → E_dbl →+ E_dbl)
          (lift₁_alg : (a : ℤ) → (m : ℕ) → LocalObs spec.d m → E_dbl)
          (embed_blk : ∀ M : ℕ,
            Matrix (Fin (2 * M + 1) → Fin ((spec.d * spec.d) ^ b))
                   (Fin (2 * M + 1) → Fin ((spec.d * spec.d) ^ b)) ℂ → E_dbl)
          (H_vac H_dbl : Type)
          (_ : NormedAddCommGroup H_vac) (_ : InnerProductSpace ℂ H_vac)
          (_ : NormedAddCommGroup H_dbl) (_ : InnerProductSpace ℂ H_dbl)
          (Ω_vac : H_vac) (Ω_dbl : H_dbl)
          (ι₂ : Type)
          (π_vac : E_dbl → (H_vac →L[ℂ] H_vac))
          (π_dbl : E_dbl → (H_dbl →L[ℂ] H_dbl))
          (P : ι₂ → (H_dbl →L[ℂ] H₁))
          (lift₁ : (H₁ →L[ℂ] H₁) → (H_dbl →L[ℂ] H_dbl)),
          0 < κ ∧ StrictMono φ ∧
          (∀ k, (T_seq k)ᴴ * T_seq k = 1) ∧
          -- Direct blocked Li–Zou (156) inequality (exact `κ` with sum of `b`-block defect projections!):
          (∀ k,
            let L := b * ψ (φ k)
            let hL1 : 1 ≤ L := hψ_pos (φ k)
            let hL0 : 0 < L := Nat.lt_of_lt_of_le Nat.zero_lt_one hL1
            let hdDbl : 0 < spec.d * spec.d :=
              Nat.mul_pos (by have := spec.hd; omega) (by have := spec.hd; omega)
            (T_seq k * (doubledRingHamiltonian spec L hL0 -
              ((2 * ringGroundEnergy spec L hL1 (OnSiteSymmetry.one spec) : ℝ) : ℂ) •
                (1 : LocalObs (spec.d * spec.d) L)) * (T_seq k)ᴴ -
              (κ : ℂ) • (∑ j : Fin (ψ (φ k)), microBlockDefectProj hdDbl b (ψ (φ k)) j)).PosSemidef) ∧
          -- Finite-volume `T_seq k` conjugations `(α_seq, β_seq)` with Li–Zou (88) eventual exponential
          -- locality (DERIVING `(α, β)` + `α_seq → α` + `β_seq → β` + `β ∘ α = id` + `α ∘ β = id`!):
          (∀ k y, ‖α_seq k y‖ ≤ ‖y‖) ∧
          (∀ k y, ‖β_seq k y‖ ≤ ‖y‖) ∧
          (∀ M (X : Matrix (Fin (2 * M + 1) → Fin ((spec.d * spec.d) ^ b))
                           (Fin (2 * M + 1) → Fin ((spec.d * spec.d) ^ b)) ℂ),
            ∃ (E_α : ℕ → ℕ → E_dbl) (C c : ℝ), 0 ≤ C ∧ 0 < c ∧
              (∀ R, ∃ K₀ : ℕ, ∀ k ≥ K₀, ‖α_seq k (embed_blk M X) - E_α R k‖ ≤ C * Real.exp (-c * (R : ℝ))) ∧
              (∀ R, CauchySeq (E_α R))) ∧
          (∀ M (X : Matrix (Fin (2 * M + 1) → Fin ((spec.d * spec.d) ^ b))
                           (Fin (2 * M + 1) → Fin ((spec.d * spec.d) ^ b)) ℂ),
            ∃ (E_β : ℕ → ℕ → E_dbl) (C c : ℝ), 0 ≤ C ∧ 0 < c ∧
              (∀ R, ∃ K₀ : ℕ, ∀ k ≥ K₀, ‖β_seq k (embed_blk M X) - E_β R k‖ ≤ C * Real.exp (-c * (R : ℝ))) ∧
              (∀ R, CauchySeq (E_β R))) ∧
          (∀ y, Tendsto (fun k => β_seq k (α_seq k y)) atTop (nhds y)) ∧
          (∀ y, Tendsto (fun k => α_seq k (β_seq k y)) atTop (nhds y)) ∧
          (∀ y₁ y₂, π_vac (y₁ - y₂) = π_vac y₁ - π_vac y₂) ∧
          (∀ y, ‖π_vac y‖ ≤ ‖y‖) ∧
          (∀ M (X : Matrix (Fin (2 * M + 1) → Fin ((spec.d * spec.d) ^ b))
                           (Fin (2 * M + 1) → Fin ((spec.d * spec.d) ^ b)) ℂ),
            (((‖π_vac (embed_blk M X)‖ ^ 2 : ℝ) : ℂ) • (1 : Matrix _ _ ℂ) - Xᴴ * X).PosSemidef) ∧
          (∀ (r : ℕ) (y : E_dbl) (ε : ℝ), 0 < ε →
            ∃ (M : ℕ), r ≤ M ∧
              ∃ (X : Matrix (Fin (2 * M + 1) → Fin ((spec.d * spec.d) ^ b))
                            (Fin (2 * M + 1) → Fin ((spec.d * spec.d) ^ b)) ℂ),
                ‖embed_blk M X - y‖ < ε) ∧
          (∀ a m A, π_dbl (lift₁_alg a m A) = lift₁ (π₁ a m A)) ∧
          (∀ y : E_dbl,
            Tendsto (fun k => inner ℂ Ω_vac (π_vac (α_seq k y) Ω_vac)) atTop
              (nhds (inner ℂ Ω_dbl (π_dbl y Ω_dbl)))) ∧
          (∀ v, HasSum (fun m => ‖P m v‖ ^ 2) (‖v‖ ^ 2)) ∧
          (∀ A v, HasSum (fun m => inner ℂ (P m v) (A (P m v))) (inner ℂ v (lift₁ A v))) ∧
          (∀ (α β : E_dbl → E_dbl),
            (∀ y, Tendsto (fun k => α_seq k y) atTop (nhds (α y))) →
            (∀ y, Tendsto (fun k => β_seq k y) atTop (nhds (β y))) →
            (Function.Surjective α →
             (∀ y : E_dbl, inner ℂ Ω_vac (π_vac (α y) Ω_vac) = inner ℂ Ω_dbl (π_dbl y Ω_dbl)) →
             ∃ (U_gns : H_vac ≃ₗᵢ[ℂ] H_dbl),
               U_gns Ω_vac = Ω_dbl ∧
               (∀ (y : E_dbl) (u : H_vac), U_gns (π_vac (α y) u) = π_dbl y (U_gns u))) ∧
            (∀ (σ : InfiniteLineState spec.d), IsGroundState spec σ →
              let hdDbl : 0 < spec.d * spec.d :=
                Nat.mul_pos (by have := spec.hd; omega) (by have := spec.hd; omega)
              let vacBlk : Fin ((spec.d * spec.d) ^ b) := ⟨0, pow_pos hdDbl b⟩
              let qActual : ℕ → ℤ → ℝ := fun k x =>
                match centerBlockIndex (ψ (φ k)) x with
                | some j =>
                  let a_c : ℤ := -((b * (ψ (φ k) / 2) : ℕ) : ℤ)
                  let V := doubledGroundIsometry (vSeq (φ k))
                  let η_dis := T_seq k * (V * stateDensityMatrix σ a_c (b * ψ (φ k)) * Vᴴ) * (T_seq k)ᴴ
                  (densityEval η_dis (microBlockDefectProj hdDbl b (ψ (φ k)) j)).re
                | none => 0
              ∃ (θ_seq : ℕ → E_dbl → ℂ) (θ : E_dbl → ℂ)
                (η_box : ∀ M : ℕ,
                  Matrix (Fin (2 * M + 1) → Fin ((spec.d * spec.d) ^ b))
                         (Fin (2 * M + 1) → Fin ((spec.d * spec.d) ^ b)) ℂ),
                (∀ k y₁ y₂, ‖θ_seq k y₁ - θ_seq k y₂‖ ≤ ‖y₁ - y₂‖) ∧
                (∀ y, Tendsto (fun k => θ_seq k y) atTop (nhds (θ y))) ∧
                (∀ a m A, θ (lift₁_alg a m A) = σ.eval a m A) ∧
                (∀ M, (η_box M).PosSemidef ∧ Matrix.trace (η_box M) = 1) ∧
                (∀ M X, θ (β (embed_blk M X)) = Matrix.trace (η_box M * X)) ∧
                (∀ M (i : Fin (2 * M + 1)),
                  ∃ k₀ : ℕ, ∀ k ≥ k₀,
                    qActual k (boxPos M i) =
                      (θ_seq k (β_seq k (embed_blk M (boxSiteDefectProj vacBlk M i)))).re) ∧
                (let ηQ : ℤ → ℝ := fun x =>
                  (θ (β (embed_blk x.natAbs
                    (boxSiteDefectProj vacBlk x.natAbs
                      ⟨(x + (x.natAbs : ℤ)).toNat, by omega⟩)))).re
                 Summable ηQ →
                 Tendsto (fun r : ℕ =>
                   4 * Real.sqrt (∑' x : ℤ, if (r : ℤ) < |x| then ηQ x else 0)) atTop (nhds 0) →
                  ∃ (w_seq : ℕ → ℕ → ℝ) (Φ_seq : ℕ → ℕ → H_vac),
                    (∀ r k, 0 ≤ w_seq r k) ∧
                    (∀ r, HasSum (fun k => w_seq r k * ‖Φ_seq r k‖ ^ 2) 1) ∧
                    (∀ (r M : ℕ) (hrM : r ≤ M)
                       (X : Matrix (Fin (2 * M + 1) → Fin ((spec.d * spec.d) ^ b))
                                   (Fin (2 * M + 1) → Fin ((spec.d * spec.d) ^ b)) ℂ),
                      normalEnsembleExpect (w_seq r) (Φ_seq r) (π_vac (embed_blk M X)) =
                        Matrix.trace (boxVacReplacement vacBlk r M hrM (η_box M) * X)) ∧
                    ((∀ ε > 0, ∃ R₀ : ℕ, ∀ r ≥ R₀, ∀ r' ≥ R₀, ∀ y : E_dbl,
                        ‖normalEnsembleExpect (w_seq r) (Φ_seq r) (π_vac y) -
                          normalEnsembleExpect (w_seq r') (Φ_seq r') (π_vac y)‖ ≤ ε * ‖π_vac y‖) →
                      ∃ (w : ℕ → ℝ) (Φ_vac : ℕ → H_vac),
                        (∀ k, 0 ≤ w k) ∧
                        HasSum (fun k => w k * ‖Φ_vac k‖ ^ 2) 1 ∧
                        (∀ y : E_dbl,
                          Tendsto (fun r => normalEnsembleExpect (w_seq r) (Φ_seq r) (π_vac y)) atTop
                            (nhds (normalEnsembleExpect w Φ_vac (π_vac y))))))))) :
    ∃ (ω : InfiniteLineState spec.d),
      IsGroundState spec ω ∧
      δ ≤ bulkGap spec ω ∧
      ∀ (σ : InfiniteLineState spec.d), IsGroundState spec σ →
        ∃ (κ C₀ : ℝ) (ηQ : ℤ → ℝ),
          0 < κ ∧ 0 ≤ C₀ ∧
          (∀ x, 0 ≤ ηQ x) ∧
          (∀ F : Finset ℤ, κ * ∑ x ∈ F, ηQ x ≤ C₀) ∧
          (Summable ηQ →
           Tendsto (fun r : ℕ =>
             4 * Real.sqrt (∑' x : ℤ, if (r : ℤ) < |x| then ηQ x else 0)) atTop (nhds 0) →
            σ = ω) := by
  obtain ⟨N₀, hN₀⟩ := hper
  obtain ⟨ω, ψ, hψ_pos, vSeq, hψ_mono, _, hvSeq, hω_gs, hω_gap, hmarg⟩ :=
    periodic_ring_limit_groundState_with_subseq spec b hb δ hδ N₀ hN₀
  obtain ⟨H₁, hNG1, hIP1, hCS1, α_idx, Ω, π₁, FnegK, smear,
      hΩ, hω_eq, hker_sep, hsmear_r1, hsmear_str, hkaplansky, hgs_neg,
      κ, φ, T_seq, E_dbl, hNGE, hCSE, α_seq, β_seq, lift₁_alg, embed_blk,
      H_vac, H_dbl, hNGv, hIPv, hNGd, hIPd, Ω_vac, Ω_dbl,
      ι₂, π_vac, π_dbl, P, lift₁,
      hκ, hφ_mono, hT_unit, hT_156, hα_bnd, hβ_bnd, hα_loc, hβ_loc, hβα_lim, hαβ_lim,
      hπ_vac_sub, hπ_vac_bnd, hπ_vac_box_norm, hblk_dense,
      hπ_lift, hvac_prep_lim, hparseval, htrace, hcont_lim⟩ :=
    hbridge ω ψ hψ_pos vSeq hψ_mono hvSeq hω_gs hω_gap hmarg
  let _ := hNG1; let _ := hIP1; let _ := hCS1
  let _ := hNGE; let _ := hCSE
  let _ := hNGv; let _ := hIPv; let _ := hNGd; let _ := hIPd
  -- DERIVE `(α, β)` and pointwise convergence `α_seq k y → α y`, `β_seq k y → β y` on ALL of `E_dbl`
  -- directly from `Sec2_Line.cauchy_of_exponential_locality` + norm density + `[CompleteSpace E_dbl]`!
  let D_blk : Set E_dbl := { z | ∃ (M : ℕ) (X : Matrix (Fin (2 * M + 1) → Fin ((spec.d * spec.d) ^ b))
    (Fin (2 * M + 1) → Fin ((spec.d * spec.d) ^ b)) ℂ), z = embed_blk M X }
  have hD_dense : ∀ (y : E_dbl) (ε : ℝ), 0 < ε → ∃ z ∈ D_blk, ‖z - y‖ < ε := by
    intro y ε hε
    obtain ⟨M, _, X, hnear⟩ := hblk_dense 0 y ε hε
    exact ⟨embed_blk M X, ⟨M, X, rfl⟩, hnear⟩
  obtain ⟨α, hα_lim⟩ := exists_limit_of_dense_exponential_locality α_seq hα_bnd D_blk hD_dense
    (fun z ⟨M, X, hz⟩ => hz ▸ hα_loc M X)
  obtain ⟨β, hβ_lim⟩ := exists_limit_of_dense_exponential_locality β_seq hβ_bnd D_blk hD_dense
    (fun z ⟨M, X, hz⟩ => hz ▸ hβ_loc M X)
  have hinv_both :=
    limit_two_sided_inverses_of_uniform_bounds (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (0 : ℝ) ≤ 1)
      (fun k x => by simpa using hα_bnd k x) (fun k x => by simpa using hβ_bnd k x)
      hα_lim hβ_lim hαβ_lim hβα_lim
  have hβα : ∀ y : E_dbl, β (α y) = y := fun y => (hinv_both.1 y).2
  -- DERIVE vacuum-state equality `⟨Ω_vac, π_vac (α y) Ω_vac⟩ = ⟨Ω_dbl, π_dbl y Ω_dbl⟩` from `hvac_prep_lim` + `hα_lim`!
  have hvac_state_eq : ∀ y : E_dbl,
      inner ℂ Ω_vac (π_vac (α y) Ω_vac) = inner ℂ Ω_dbl (π_dbl y Ω_dbl) := by
    intro y
    have hlim_vac : Tendsto (fun k => inner ℂ Ω_vac (π_vac (α_seq k y) Ω_vac)) atTop
        (nhds (inner ℂ Ω_vac (π_vac (α y) Ω_vac))) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      let C : ℝ := ‖Ω_vac‖ ^ 2 + 1
      have hC_pos : 0 < C := by dsimp only [C]; positivity
      obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp (hα_lim y) (ε / C) (div_pos hε hC_pos)
      refine ⟨K, fun k hk => ?_⟩
      rw [dist_eq_norm, ← inner_sub_right]
      have hsub_op : π_vac (α_seq k y) Ω_vac - π_vac (α y) Ω_vac =
          π_vac (α_seq k y - α y) Ω_vac := by
        rw [hπ_vac_sub]; rfl
      rw [hsub_op]
      have h1 : ‖inner ℂ Ω_vac (π_vac (α_seq k y - α y) Ω_vac)‖ ≤
          ‖Ω_vac‖ ^ 2 * ‖α_seq k y - α y‖ := by
        have hcs := norm_inner_le_norm (𝕜 := ℂ) Ω_vac (π_vac (α_seq k y - α y) Ω_vac)
        have hop := (π_vac (α_seq k y - α y)).le_opNorm Ω_vac
        have hbd := hπ_vac_bnd (α_seq k y - α y)
        calc ‖inner ℂ Ω_vac (π_vac (α_seq k y - α y) Ω_vac)‖
            ≤ ‖Ω_vac‖ * ‖π_vac (α_seq k y - α y) Ω_vac‖ := hcs
          _ ≤ ‖Ω_vac‖ * (‖π_vac (α_seq k y - α y)‖ * ‖Ω_vac‖) :=
                mul_le_mul_of_nonneg_left hop (norm_nonneg _)
          _ ≤ ‖Ω_vac‖ * (‖α_seq k y - α y‖ * ‖Ω_vac‖) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hbd (norm_nonneg _)) (norm_nonneg _)
          _ = ‖Ω_vac‖ ^ 2 * ‖α_seq k y - α y‖ := by ring
      have h2 : ‖α_seq k y - α y‖ < ε / C := by simpa [dist_eq_norm] using hK k hk
      have h4 : ‖Ω_vac‖ ^ 2 * ‖α_seq k y - α y‖ < ε := by
        have hlt1 : ‖Ω_vac‖ ^ 2 * ‖α_seq k y - α y‖ < C * (ε / C) := by
          by_cases h0 : ‖α_seq k y - α y‖ = 0
          · rw [h0, mul_zero]; exact mul_pos hC_pos (div_pos hε hC_pos)
          · have hpos : 0 < ‖α_seq k y - α y‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
            have hlt_a : ‖Ω_vac‖ ^ 2 * ‖α_seq k y - α y‖ < C * ‖α_seq k y - α y‖ :=
              mul_lt_mul_of_pos_right (by dsimp only [C]; linarith) hpos
            exact lt_of_lt_of_le hlt_a (mul_le_mul_of_nonneg_left (le_of_lt h2) (le_of_lt hC_pos))
        rwa [mul_div_cancel₀ _ (ne_of_gt hC_pos)] at hlt1
      exact lt_of_le_of_lt h1 h4
    exact tendsto_nhds_unique hlim_vac (hvac_prep_lim y)
  obtain ⟨hU_gns_of, hrival⟩ := hcont_lim α β hα_lim hβ_lim
  obtain ⟨U_gns, _hU_vac, hU_int⟩ := hU_gns_of hinv_both.2.1.2 hvac_state_eq
  obtain ⟨M_p, hMp_nn, hMp_up, hMp_lo⟩ := exists_hermitian_norm_bound spec.p spec.hp_herm
  have hdDbl : 0 < spec.d * spec.d :=
    Nat.mul_pos (by have := spec.hd; omega) (by have := spec.hd; omega)
  let vacBlk : Fin ((spec.d * spec.d) ^ b) := ⟨0, pow_pos hdDbl b⟩
  refine ⟨ω, hω_gs, hω_gap, fun σ hσ => ?_⟩
  obtain ⟨θ_seq, θ, η_box, hθ_seq_lip, hθ_lim, hθ_copy1, hη_box_dm, hη_box_eval, hq_ev_eq, hnorm_vac⟩ :=
    hrival σ hσ
  let qActual : ℕ → ℤ → ℝ := fun k x =>
    match centerBlockIndex (ψ (φ k)) x with
    | some j =>
      let a_c : ℤ := -((b * (ψ (φ k) / 2) : ℕ) : ℤ)
      let V := doubledGroundIsometry (vSeq (φ k))
      let η_dis := T_seq k * (V * stateDensityMatrix σ a_c (b * ψ (φ k)) * Vᴴ) * (T_seq k)ᴴ
      (densityEval η_dis (microBlockDefectProj hdDbl b (ψ (φ k)) j)).re
    | none => 0
  -- DERIVE contractivity of `θ ∘ β`, moving-test convergence `θ_seq k (β_seq k y) → θ (β y)`,
  -- and `qActual k (boxPos M i) → Re (θ (β (embed_blk M Q_i)))` in pure Mathlib!
  have hθ_lip : ∀ y₁ y₂ : E_dbl, ‖θ (β y₁) - θ (β y₂)‖ ≤ ‖y₁ - y₂‖ := by
    intro y₁ y₂
    have h1 : ‖β y₁ - β y₂‖ ≤ ‖y₁ - y₂‖ := by
      have hlim : Tendsto (fun k => ‖β_seq k y₁ - β_seq k y₂‖) atTop (nhds ‖β y₁ - β y₂‖) :=
        ((hβ_lim y₁).sub (hβ_lim y₂)).norm
      exact le_of_tendsto hlim (Eventually.of_forall (fun k => by
        rw [← map_sub]; exact hβ_bnd k (y₁ - y₂)))
    have h2 : ‖θ (β y₁) - θ (β y₂)‖ ≤ ‖β y₁ - β y₂‖ := by
      have hlim : Tendsto (fun k => ‖θ_seq k (β y₁) - θ_seq k (β y₂)‖) atTop (nhds ‖θ (β y₁) - θ (β y₂)‖) :=
        ((hθ_lim (β y₁)).sub (hθ_lim (β y₂))).norm
      exact le_of_tendsto hlim (Eventually.of_forall (fun k => hθ_seq_lip k (β y₁) (β y₂)))
    exact le_trans h2 h1
  have hmoving : ∀ y : E_dbl, Tendsto (fun k => θ_seq k (β_seq k y)) atTop (nhds (θ (β y))) := by
    intro y
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨K₁, hK₁⟩ := Metric.tendsto_atTop.mp (hβ_lim y) (ε / 2) (half_pos hε)
    obtain ⟨K₂, hK₂⟩ := Metric.tendsto_atTop.mp (hθ_lim (β y)) (ε / 2) (half_pos hε)
    refine ⟨max K₁ K₂, fun k hk => ?_⟩
    rw [dist_eq_norm]
    have h1 : ‖θ_seq k (β_seq k y) - θ_seq k (β y)‖ ≤ ‖β_seq k y - β y‖ :=
      hθ_seq_lip k (β_seq k y) (β y)
    have h2 : ‖β_seq k y - β y‖ < ε / 2 := by
      simpa [dist_eq_norm] using hK₁ k (le_trans (le_max_left _ _) hk)
    have h3 : ‖θ_seq k (β y) - θ (β y)‖ < ε / 2 := by
      simpa [dist_eq_norm] using hK₂ k (le_trans (le_max_right _ _) hk)
    calc ‖θ_seq k (β_seq k y) - θ (β y)‖
        = ‖(θ_seq k (β_seq k y) - θ_seq k (β y)) + (θ_seq k (β y) - θ (β y))‖ := by ring_nf
      _ ≤ ‖θ_seq k (β_seq k y) - θ_seq k (β y)‖ + ‖θ_seq k (β y) - θ (β y)‖ := norm_add_le _ _
      _ < ε := by linarith
  have hη_box_def : ∀ M (i : Fin (2 * M + 1)),
      Tendsto (fun k => qActual k (boxPos M i)) atTop
        (nhds (θ (β (embed_blk M (boxSiteDefectProj vacBlk M i)))).re) := by
    intro M i
    obtain ⟨k₀, hk₀⟩ := hq_ev_eq M i
    have hre : Tendsto (fun k => (θ_seq k (β_seq k (embed_blk M (boxSiteDefectProj vacBlk M i)))).re)
        atTop (nhds (θ (β (embed_blk M (boxSiteDefectProj vacBlk M i)))).re) :=
      (Complex.continuous_re.tendsto _).comp (hmoving (embed_blk M (boxSiteDefectProj vacBlk M i)))
    exact hre.congr' (eventually_atTop.mpr ⟨k₀, fun k hk => (hk₀ k hk).symm⟩)
  let ηQ : ℤ → ℝ := fun x =>
    (θ (β (embed_blk x.natAbs
      (boxSiteDefectProj vacBlk x.natAbs
        ⟨(x + (x.natAbs : ℤ)).toNat, by omega⟩)))).re
  have hq_lim : ∀ x : ℤ, Tendsto (fun k => qActual k x) atTop (nhds (ηQ x)) := by
    intro x
    let ix : Fin (2 * x.natAbs + 1) := ⟨(x + (x.natAbs : ℤ)).toNat, by omega⟩
    have hpos_x : boxPos x.natAbs ix = x := by
      unfold boxPos; dsimp only [ix]; omega
    simpa only [hpos_x, ηQ, ix] using hη_box_def x.natAbs ix
  have hq_nn : ∀ k x, 0 ≤ qActual k x := by
    intro k x
    dsimp only [qActual]
    cases hc : centerBlockIndex (ψ (φ k)) x with
    | none => exact le_rfl
    | some j =>
      let a_c : ℤ := -((b * (ψ (φ k) / 2) : ℕ) : ℤ)
      let V := doubledGroundIsometry (vSeq (φ k))
      let η_dis := T_seq k * (V * stateDensityMatrix σ a_c (b * ψ (φ k)) * Vᴴ) * (T_seq k)ᴴ
      have hdm0 := doubledGroundState_isDensityMatrix (vSeq (φ k)) (hvSeq (φ k)).1
        (stateDensityMatrix_isDensityMatrix σ a_c (b * ψ (φ k)))
      have hdm := unitary_conj_isDensityMatrix (T_seq k) (hT_unit k) hdm0
      have hproj : (microBlockDefectProj hdDbl b (ψ (φ k)) j)ᴴ *
          microBlockDefectProj hdDbl b (ψ (φ k)) j = microBlockDefectProj hdDbl b (ψ (φ k)) j := by
        ext σ₁ σ₂
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, microBlockDefectProj]
        rw [Finset.sum_eq_single σ₁]
        · by_cases h12 : σ₁ = σ₂
          · subst h12
            by_cases hex : ∃ r : Fin b, σ₁ ⟨j.val * b + r.val, by
                have h1 := j.isLt; have h2 := r.isLt; nlinarith⟩ ≠ ⟨0, hdDbl⟩
            · simp [hex]
            · simp [hex]
          · simp [h12]
        · intro σ₃ _ hne; simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      change 0 ≤ (densityEval η_dis (microBlockDefectProj hdDbl b (ψ (φ k)) j)).re
      rw [← hproj]
      exact (densityEval_pos hdm.1 (microBlockDefectProj hdDbl b (ψ (φ k)) j)).2
  have hfin_ev : ∀ F : Finset ℤ, ∃ k₀ : ℕ, ∀ k ≥ k₀,
      κ * ∑ x ∈ F, qActual k x ≤ 6 * ((spec.r - 1 : ℕ) : ℝ) * M_p := by
    intro F
    let R_F : ℕ := F.sup (fun x => x.natAbs)
    let k₀ : ℕ := max (2 * spec.r + 1) (2 * R_F + 2)
    refine ⟨k₀, fun k hk => ?_⟩
    have hψ_ge : k₀ ≤ ψ (φ k) :=
      le_trans hk (le_trans (hφ_mono.id_le k) (hψ_mono.id_le (φ k)))
    have hL_gt : 2 * spec.r < b * ψ (φ k) := by
      have h1 : 2 * spec.r < ψ (φ k) := by dsimp only [k₀] at hψ_ge; omega
      have h2 : ψ (φ k) ≤ b * ψ (φ k) := Nat.le_mul_of_pos_left _ (Nat.lt_of_lt_of_le Nat.zero_lt_one hb)
      omega
    have hmem_some : ∀ x ∈ F, ∃ j : Fin (ψ (φ k)), centerBlockIndex (ψ (φ k)) x = some j := by
      intro x hx
      have hxa : x.natAbs ≤ R_F := Finset.le_sup (f := fun y : ℤ => y.natAbs) hx
      have hhalf : R_F < ψ (φ k) / 2 := by dsimp only [k₀] at hψ_ge; omega
      have hidx_lo : 0 ≤ ((ψ (φ k) / 2 : ℕ) : ℤ) + x := by omega
      have hidx_hi : ((ψ (φ k) / 2 : ℕ) : ℤ) + x < (ψ (φ k) : ℤ) := by omega
      refine ⟨⟨(((ψ (φ k) / 2 : ℕ) : ℤ) + x).toNat, by omega⟩, ?_⟩
      unfold centerBlockIndex
      dsimp only
      rw [dite_eq_left ⟨hidx_lo, hidx_hi⟩]
    let fMap : ℤ → Fin (ψ (φ k)) := fun x =>
      match centerBlockIndex (ψ (φ k)) x with
      | some j => j
      | none => ⟨0, by dsimp only [k₀] at hψ_ge; omega⟩
    have hinj : Set.InjOn fMap (F : Set ℤ) := by
      intro x hx y hy heq
      obtain ⟨jx, hjx⟩ := hmem_some x hx
      obtain ⟨jy, hjy⟩ := hmem_some y hy
      have hj_eq : jx = jy := by simpa [fMap, hjx, hjy] using heq
      unfold centerBlockIndex at hjx hjy
      dsimp only at hjx hjy
      split_ifs at hjx with hx'
      split_ifs at hjy with hy'
      simp only [Option.some.injEq] at hjx hjy
      have hv : jx.val = jy.val := congrArg Fin.val hj_eq
      rw [← hjx, ← hjy] at hv
      dsimp only at hv
      omega
    let F_blk : Finset (Fin (ψ (φ k))) := F.image fMap
    let a_c : ℤ := -((b * (ψ (φ k) / 2) : ℕ) : ℤ)
    have hsum_eq : ∑ x ∈ F, qActual k x =
        ∑ j ∈ F_blk,
          let V := doubledGroundIsometry (vSeq (φ k))
          let η_dis := T_seq k * (V * stateDensityMatrix σ a_c (b * ψ (φ k)) * Vᴴ) * (T_seq k)ᴴ
          (densityEval η_dis (microBlockDefectProj hdDbl b (ψ (φ k)) j)).re := by
      dsimp only [F_blk]
      rw [Finset.sum_image hinj]
      refine Finset.sum_congr rfl (fun x hx => ?_)
      obtain ⟨j, hj⟩ := hmem_some x hx
      simp only [qActual, fMap, hj, a_c]
    have hbound := (disentangled_direct_blockDefect_sum_le_of_excess_energy spec σ hσ
      a_c b (ψ (φ k)) hL_gt M_p hMp_nn hMp_up hMp_lo
      (vSeq (φ k)) (hvSeq (φ k)).1 (hvSeq (φ k)).2
      (T_seq k) (hT_unit k) hκ (hT_156 k) F_blk).2
    rw [hsum_eq]
    exact (le_div_iff₀' hκ).mp hbound
  obtain ⟨hη_nn, hη_fin⟩ := finite_sum_bound_of_tendsto_blocked_pullback hq_nn hq_lim hfin_ev
  refine ⟨κ, 6 * ((spec.r - 1 : ℕ) : ℝ) * M_p, ηQ, hκ, by positivity, hη_nn, hη_fin, ?_⟩
  intro hsum htail
  obtain ⟨w_seq, Φ_seq, hw_seq, hnorm_seq, hvac_box_eq, htc_complete⟩ := hnorm_vac hsum htail
  -- DERIVE the replacement tail estimate on every `y : E_dbl` directly from `boxVacReplacement_diff_le_four_sqrt_full_tail`
  -- (which invokes `shell_vacuum_replacement_diff_le_four_sqrt_sum`) + norm density of finite-box observables!
  have htail_approx : ∀ (r : ℕ) (y : E_dbl),
      ‖normalEnsembleExpect (w_seq r) (Φ_seq r) (π_vac y) - θ (β y)‖ ≤
        4 * Real.sqrt (∑' x : ℤ, if (r : ℤ) < |x| then ηQ x else 0) * ‖π_vac y‖ := by
    intro r y
    let C_r : ℝ := 4 * Real.sqrt (∑' x : ℤ, if (r : ℤ) < |x| then ηQ x else 0)
    have hCr_nn : 0 ≤ C_r := by dsimp only [C_r]; positivity
    refine le_of_forall_pos_le_add (fun ε hε => ?_)
    let δ : ℝ := ε / (2 + C_r)
    have hδ_pos : 0 < δ := div_pos hε (by linarith)
    obtain ⟨M, hrM, X, hX_near⟩ := hblk_dense r y δ hδ_pos
    let z := embed_blk M X
    have hbox_dom : ∀ i : Fin (2 * M + 1),
        (Matrix.trace (η_box M * boxSiteDefectProj vacBlk M i)).re ≤ ηQ (boxPos M i) := by
      intro i
      rw [← hη_box_eval M (boxSiteDefectProj vacBlk M i)]
      exact le_of_eq (tendsto_nhds_unique (hη_box_def M i) (hq_lim (boxPos M i)))
    have hbox_est := boxVacReplacement_diff_le_four_sqrt_full_tail vacBlk r M hrM
      (hη_box_dm M).1 (hη_box_dm M).2 hη_nn hsum hbox_dom X
      ‖π_vac z‖ (norm_nonneg _) (hπ_vac_box_norm M X)
    have hbox_est' : ‖normalEnsembleExpect (w_seq r) (Φ_seq r) (π_vac z) - θ (β z)‖ ≤
        C_r * ‖π_vac z‖ := by
      rw [hvac_box_eq r M hrM X, hη_box_eval M X, norm_sub_rev]
      exact hbox_est
    have hnorm_diff_vac : ‖normalEnsembleExpect (w_seq r) (Φ_seq r) (π_vac y) -
        normalEnsembleExpect (w_seq r) (Φ_seq r) (π_vac z)‖ ≤ ‖z - y‖ := by
      rw [norm_sub_rev, ← normalEnsembleExpect_sub (w_seq r) (Φ_seq r) (hw_seq r) (hnorm_seq r),
        ← hπ_vac_sub]
      exact le_trans (norm_normalEnsembleExpect_le (w_seq r) (Φ_seq r) (hw_seq r) (hnorm_seq r) _)
        (hπ_vac_bnd (z - y))
    have hnorm_diff_θ : ‖θ (β z) - θ (β y)‖ ≤ ‖z - y‖ := hθ_lip z y
    have hnorm_πz : ‖π_vac z‖ ≤ ‖π_vac y‖ + ‖z - y‖ := by
      calc ‖π_vac z‖ = ‖π_vac y + (π_vac z - π_vac y)‖ := by abel_nf
        _ ≤ ‖π_vac y‖ + ‖π_vac z - π_vac y‖ := norm_add_le _ _
        _ = ‖π_vac y‖ + ‖π_vac (z - y)‖ := by rw [← hπ_vac_sub]
        _ ≤ ‖π_vac y‖ + ‖z - y‖ := by linarith [hπ_vac_bnd (z - y)]
    have htri : ‖normalEnsembleExpect (w_seq r) (Φ_seq r) (π_vac y) - θ (β y)‖ ≤
        ‖normalEnsembleExpect (w_seq r) (Φ_seq r) (π_vac y) -
          normalEnsembleExpect (w_seq r) (Φ_seq r) (π_vac z)‖ +
        ‖normalEnsembleExpect (w_seq r) (Φ_seq r) (π_vac z) - θ (β z)‖ +
        ‖θ (β z) - θ (β y)‖ := by
      have hna := norm_add_le (normalEnsembleExpect (w_seq r) (Φ_seq r) (π_vac z) - θ (β z))
        (θ (β z) - θ (β y))
      calc ‖normalEnsembleExpect (w_seq r) (Φ_seq r) (π_vac y) - θ (β y)‖
          = ‖(normalEnsembleExpect (w_seq r) (Φ_seq r) (π_vac y) -
                normalEnsembleExpect (w_seq r) (Φ_seq r) (π_vac z)) +
              ((normalEnsembleExpect (w_seq r) (Φ_seq r) (π_vac z) - θ (β z)) +
                (θ (β z) - θ (β y)))‖ := by ring_nf
        _ ≤ ‖normalEnsembleExpect (w_seq r) (Φ_seq r) (π_vac y) -
              normalEnsembleExpect (w_seq r) (Φ_seq r) (π_vac z)‖ +
            ‖(normalEnsembleExpect (w_seq r) (Φ_seq r) (π_vac z) - θ (β z)) +
              (θ (β z) - θ (β y))‖ := norm_add_le _ _
        _ ≤ _ := by linarith
    have hcomb : ‖normalEnsembleExpect (w_seq r) (Φ_seq r) (π_vac y) - θ (β y)‖ ≤
        C_r * ‖π_vac y‖ + (2 + C_r) * ‖z - y‖ := by
      have h1 : C_r * ‖π_vac z‖ ≤ C_r * ‖π_vac y‖ + C_r * ‖z - y‖ := by
        have := mul_le_mul_of_nonneg_left hnorm_πz hCr_nn
        linarith
      linarith
    have hδ_mul : (2 + C_r) * ‖z - y‖ ≤ ε := by
      have hle : (2 + C_r) * ‖z - y‖ ≤ (2 + C_r) * δ :=
        mul_le_mul_of_nonneg_left (le_of_lt hX_near) (by linarith)
      have heq : (2 + C_r) * δ = ε := by
        dsimp only [δ]; field_simp [show (2 + C_r) ≠ 0 by linarith]
      linarith
    linarith
  -- Derive norm-Cauchy of the finite-box vacuum replacements `η_r` directly from `htail` and `htail_approx`!
  have hcauchy_vac : ∀ ε > 0, ∃ R₀ : ℕ, ∀ r ≥ R₀, ∀ r' ≥ R₀, ∀ y : E_dbl,
      ‖normalEnsembleExpect (w_seq r) (Φ_seq r) (π_vac y) -
        normalEnsembleExpect (w_seq r') (Φ_seq r') (π_vac y)‖ ≤ ε * ‖π_vac y‖ := by
    intro ε hε
    rw [Metric.tendsto_atTop] at htail
    obtain ⟨R₀, hR₀⟩ := htail (ε / 2) (half_pos hε)
    refine ⟨R₀, fun r hr r' hr' y => ?_⟩
    have h1 := htail_approx r y
    have h2 := htail_approx r' y
    have hr1 : 4 * Real.sqrt (∑' x : ℤ, if (r : ℤ) < |x| then ηQ x else 0) < ε / 2 := by
      have h := hR₀ r hr
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h
      exact h
    have hr2 : 4 * Real.sqrt (∑' x : ℤ, if (r' : ℤ) < |x| then ηQ x else 0) < ε / 2 := by
      have h := hR₀ r' hr'
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h
      exact h
    calc ‖normalEnsembleExpect (w_seq r) (Φ_seq r) (π_vac y) -
            normalEnsembleExpect (w_seq r') (Φ_seq r') (π_vac y)‖
        = ‖(normalEnsembleExpect (w_seq r) (Φ_seq r) (π_vac y) - θ (β y)) -
            (normalEnsembleExpect (w_seq r') (Φ_seq r') (π_vac y) - θ (β y))‖ := by ring_nf
      _ ≤ ‖normalEnsembleExpect (w_seq r) (Φ_seq r) (π_vac y) - θ (β y)‖ +
            ‖normalEnsembleExpect (w_seq r') (Φ_seq r') (π_vac y) - θ (β y)‖ := norm_sub_le _ _
      _ ≤ (4 * Real.sqrt (∑' x : ℤ, if (r : ℤ) < |x| then ηQ x else 0) +
            4 * Real.sqrt (∑' x : ℤ, if (r' : ℤ) < |x| then ηQ x else 0)) * ‖π_vac y‖ := by
            linarith
      _ ≤ ε * ‖π_vac y‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
  obtain ⟨w, Φ_vac, hw_nn, hnorm_vac_sum, hlim_vac⟩ := htc_complete hcauchy_vac
  -- Identify the normal limit `normalEnsembleExpect w Φ_vac (π_vac y)` with `θ (β y)` by uniqueness of limits!
  have hη_rep : ∀ y : E_dbl, θ (β y) = normalEnsembleExpect w Φ_vac (π_vac y) := by
    intro y
    have hlim_θ : Tendsto (fun r => normalEnsembleExpect (w_seq r) (Φ_seq r) (π_vac y)) atTop (nhds (θ (β y))) := by
      rw [Metric.tendsto_atTop] at htail ⊢
      intro ε hε
      let C : ℝ := ‖π_vac y‖ + 1
      have hC_pos : 0 < C := by dsimp only [C]; linarith [norm_nonneg (π_vac y)]
      obtain ⟨R₀, hR₀⟩ := htail (ε / C) (div_pos hε hC_pos)
      refine ⟨R₀, fun r hr => ?_⟩
      rw [dist_eq_norm]
      have h1 := htail_approx r y
      have h2 := hR₀ r hr
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h2
      have h3 : 4 * Real.sqrt (∑' x : ℤ, if (r : ℤ) < |x| then ηQ x else 0) * ‖π_vac y‖ ≤
          (ε / C) * ‖π_vac y‖ := mul_le_mul_of_nonneg_right (le_of_lt h2) (norm_nonneg _)
      have h4 : (ε / C) * ‖π_vac y‖ < ε := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ hC_pos]
        dsimp only [C]; nlinarith
      linarith
    exact tendsto_nhds_unique hlim_θ (hlim_vac y)
  -- Transport `(w, Φ_vac)` on `H_vac` via `U_gns : H_vac ≃ₗᵢ[ℂ] H_dbl` to `(w, Φ)` on `H_dbl` representing `θ = η ∘ α`!
  let Φ : ℕ → H_dbl := fun k => U_gns (Φ_vac k)
  have hnorm_sum : HasSum (fun k => w k * ‖Φ k‖ ^ 2) 1 := by
    simpa [Φ, U_gns.norm_map] using hnorm_vac_sum
  have hσ_dbl : ∀ a m A, σ.eval a m A = normalEnsembleExpect w Φ (lift₁ (π₁ a m A)) := by
    intro a m A
    rw [← hθ_copy1 a m A, ← hβα (lift₁_alg a m A), hη_rep (α (lift₁_alg a m A)), ← hπ_lift a m A]
    unfold normalEnsembleExpect
    congr 1; funext k
    dsimp only [Φ]
    rw [← hU_int (lift₁_alg a m A) (Φ_vac k), U_gns.inner_map_map]
  obtain ⟨hw'_nn, hhas', hpt_eq⟩ :=
    partialTrace_normalEnsemble_on_first_copy P lift₁ hparseval htrace w Φ hw_nn hnorm_sum
  have hσ_single : ∀ a m A, σ.eval a m A =
      normalEnsembleExpect (fun p : ℕ × ι₂ => w p.1) (fun p : ℕ × ι₂ => P p.2 (Φ p.1))
        (π₁ a m A) :=
    fun a m A => by rw [hσ_dbl a m A, ← hpt_eq (π₁ a m A)]
  -- Derive rank-one negative-frequency vanishing by composing Kaplansky (before smearing!) + `smear` + BR II 5.3.19!
  have hneg_freq : ∀ (a : α_idx) (v : H₁),
      normalEnsembleExpect (fun p : ℕ × ι₂ => w p.1) (fun p : ℕ × ι₂ => P p.2 (Φ p.1))
        (star (negFreqRankOneOp Ω v (FnegK a)) * negFreqRankOneOp Ω v (FnegK a)) = 0 := by
    intro a v
    obtain ⟨M, aSeq, mSeq, ASeq, hA_bnd, hA_str⟩ := hkaplansky v
    obtain ⟨M', hS_bnd, hS_str⟩ :=
      hsmear_str a (rankOneOp Ω v) (fun k => π₁ (aSeq k) (mSeq k) (ASeq k)) M hA_bnd hA_str
    rw [hsmear_r1 a v] at hS_str
    exact normalEnsembleExpect_sq_eq_zero_of_strong_approx
      (fun p : ℕ × ι₂ => w p.1) (fun p : ℕ × ι₂ => P p.2 (Φ p.1))
      hw'_nn hhas' (negFreqRankOneOp Ω v (FnegK a))
      (fun k => smear a (π₁ (aSeq k) (mSeq k) (ASeq k))) M' hS_bnd
      (fun k => hgs_neg σ hσ _ _ hw'_nn hhas' hσ_single a (aSeq k) (mSeq k) (ASeq k)) hS_str
  have hvac := (normalEnsembleExpect_eq_vacuum_of_negative_frequency_vanishing Ω hΩ FnegK hker_sep
    (fun p : ℕ × ι₂ => w p.1) (fun p : ℕ × ι₂ => P p.2 (Φ p.1))
    hw'_nn hhas' hneg_freq).2
  have heval_eq : ∀ (a : ℤ) (m : ℕ) (A : LocalObs spec.d m), σ.eval a m A = ω.eval a m A :=
    fun a m A => by rw [hσ_single a m A, hvac (π₁ a m A), hω_eq a m A]
  cases σ; cases ω
  congr 1
  funext a m A
  exact heval_eq a m A

end UniqueGroundState1DSpectralGap
