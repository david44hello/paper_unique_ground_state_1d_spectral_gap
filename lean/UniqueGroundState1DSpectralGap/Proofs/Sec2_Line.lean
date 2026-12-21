-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import UniqueGroundState1DSpectralGap.Defs.CitedInputs
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Topology.Algebra.InfiniteSum.Real

@[expose] public section

namespace UniqueGroundState1DSpectralGap

open scoped BigOperators
open Filter Topology

/-! ## Section 2: From periodic simplicity to unrestricted uniqueness

Contains the paper's own Section 2 deductions:
1. Uniform excess-energy bound `0 ≤ σ_L(H_L) - E_L ≤ 2‖B_L‖ + 2‖W_L‖ ≤ 6(r_b - 1)‖p_b‖` (Eq. (3)).
2. Norm-Cauchy convergence from two-sided exponential locality and mutual-inverse limit
   automorphisms `α ∘ β = id`.
3. Summability of the total defect expectation `∑' x : ℤ, η(Q_x) ≤ C₀ / κ` and convergence
   of the trace-norm replacement error `4 √(∑_{|x| > r} η(Q_x)) → 0`.
4. Proof of Proposition 2.1 (`prop_2_1_periodic_to_uniqueness_proof`). -/

/-- Exact Section 2 uniform excess-energy bound (Eq. (3)):
from `0 ≤ E_int - σ_int + Δ_B`, `|E_L - E_int| ≤ normW`, `|σ_L - σ_int| ≤ normW`,
`|Δ_B| ≤ 2 * normB`, `normB ≤ 2 * (r_b - 1) * normP`, and `normW ≤ (r_b - 1) * normP`,
we obtain `σ_L - E_L ≤ 2 * normB + 2 * normW ≤ 6 * (r_b - 1) * normP`. -/
theorem excess_energy_bound {σ_L E_L σ_int E_int Δ_B normB normW normP : ℝ} {r_b : ℕ}
    (hgs : 0 ≤ E_int - σ_int + Δ_B)
    (hW1 : |E_L - E_int| ≤ normW)
    (hW2 : |σ_L - σ_int| ≤ normW)
    (hB : |Δ_B| ≤ 2 * normB)
    (hB_term : normB ≤ 2 * ((r_b - 1 : ℕ) : ℝ) * normP)
    (hW_term : normW ≤ ((r_b - 1 : ℕ) : ℝ) * normP) :
    σ_L - E_L ≤ 2 * normB + 2 * normW ∧
    2 * normB + 2 * normW ≤ 6 * ((r_b - 1 : ℕ) : ℝ) * normP := by
  have h1 := abs_le.mp hW1
  have h2 := abs_le.mp hW2
  have h3 := abs_le.mp hB
  constructor <;> linarith

/-- Section 2 norm-Cauchy criterion from exponential locality:
if for every radius `R`, `‖χ L - E R L‖ ≤ C * exp (-c * R)` uniformly in `L` and
`L ↦ E R L` is Cauchy, then `L ↦ χ L` is Cauchy in any normed group. -/
theorem cauchy_of_exponential_locality {α : Type*} [SeminormedAddCommGroup α]
    (χ : ℕ → α) (E : ℕ → ℕ → α) (C c : ℝ) (hC : 0 ≤ C) (hc : 0 < c)
    (hloc : ∀ R L, ‖χ L - E R L‖ ≤ C * Real.exp (-c * (R : ℝ)))
    (hE : ∀ R, CauchySeq (E R)) :
    CauchySeq χ := by
  rw [Metric.cauchySeq_iff]
  intro ε hε
  have hexp : Tendsto (fun R : ℕ => 2 * C * Real.exp (-c * (R : ℝ))) atTop (nhds 0) := by
    have h1 : Tendsto (fun R : ℕ => -c * (R : ℝ)) atTop atBot := by
      have hpos : Tendsto (fun R : ℕ => c * (R : ℝ)) atTop atTop :=
        Tendsto.const_mul_atTop hc tendsto_natCast_atTop_atTop
      exact (tendsto_neg_atTop_atBot.comp hpos).congr (fun R => by dsimp; ring)
    have h2 : Tendsto (fun R : ℕ => Real.exp (-c * (R : ℝ))) atTop (nhds 0) :=
      Real.tendsto_exp_atBot.comp h1
    simpa using h2.const_mul (2 * C)
  have hEv := (Metric.tendsto_atTop.mp hexp) (ε / 2) (half_pos hε)
  obtain ⟨R, hR⟩ := hEv
  have hR_bound : 2 * C * Real.exp (-c * (R : ℝ)) < ε / 2 := by
    have h0 := hR R le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h0
    exact h0
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp (hE R) (ε / 2) (half_pos hε)
  refine ⟨N, fun m hm n hn => ?_⟩
  rw [dist_eq_norm]
  have htri :
      ‖χ m - χ n‖ ≤ ‖χ m - E R m‖ + ‖E R m - E R n‖ + ‖E R n - χ n‖ := by
    calc
      ‖χ m - χ n‖ = ‖(χ m - E R m) + (E R m - E R n) + (E R n - χ n)‖ := by
        congr 1; abel
      _ ≤ ‖(χ m - E R m) + (E R m - E R n)‖ + ‖E R n - χ n‖ := norm_add_le _ _
      _ ≤ ‖χ m - E R m‖ + ‖E R m - E R n‖ + ‖E R n - χ n‖ := by
        linarith [norm_add_le (χ m - E R m) (E R m - E R n)]
  have hm_loc := hloc R m
  have hn_loc : ‖E R n - χ n‖ ≤ C * Real.exp (-c * (R : ℝ)) := by
    rw [norm_sub_rev]; exact hloc R n
  have hE_mn : ‖E R m - E R n‖ < ε / 2 := by
    simpa [dist_eq_norm] using hN m hm n hn
  linarith

/-- Section 2 summability of total defect expectations `η(Q_x)` and convergence of the
trace-norm replacement error `4 √(∑_{|x| > r} η(Q_x)) → 0` (used to establish normality). -/
theorem summable_defects_and_tail_tendsto_zero (ηQ : ℤ → ℝ) (κ C₀ : ℝ)
    (hκ : 0 < κ) (hη_nonneg : ∀ x, 0 ≤ ηQ x)
    (hfin : ∀ F : Finset ℤ, κ * ∑ x ∈ F, ηQ x ≤ C₀) :
    Summable ηQ ∧
    (∑' x : ℤ, ηQ x ≤ C₀ / κ) ∧
    Tendsto (fun r : ℕ =>
      4 * Real.sqrt (∑' x : ℤ, if (r : ℤ) < |x| then ηQ x else 0)) atTop (nhds 0) := by
  have hbound : ∀ F : Finset ℤ, ∑ x ∈ F, ηQ x ≤ C₀ / κ := by
    intro F
    exact (le_div_iff₀' hκ).mpr (hfin F)
  have hsum : Summable ηQ := summable_of_sum_le hη_nonneg hbound
  have htsum_le : ∑' x : ℤ, ηQ x ≤ C₀ / κ := hsum.tsum_le_of_sum_le hbound
  -- Tail sum `p_r = ∑' x, if r < |x| then ηQ x else 0` tends to 0 as r → ∞.
  have htail : Tendsto (fun r : ℕ => ∑' x : ℤ, if (r : ℤ) < |x| then ηQ x else 0)
      atTop (nhds 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hHas : Tendsto (fun F : Finset ℤ => ∑ x ∈ F, ηQ x) atTop (nhds (∑' x : ℤ, ηQ x)) :=
      hsum.hasSum
    rw [Metric.tendsto_atTop] at hHas
    obtain ⟨F₀, hF₀⟩ := hHas (ε / 2) (half_pos hε)
    -- Choose R so that every x ∈ F₀ satisfies |x| ≤ R.
    let R : ℕ := F₀.sup (fun x => x.natAbs)
    refine ⟨R, fun r hr => ?_⟩
    let B : Finset ℤ := Finset.Icc (-(r : ℤ)) (r : ℤ)
    have hF₀_sub_B : F₀ ⊆ B := by
      intro x hx
      have habs : x.natAbs ≤ R := Finset.le_sup (f := fun z : ℤ => z.natAbs) hx
      have hle : |x| ≤ (r : ℤ) := by
        have h1 : (x.natAbs : ℤ) ≤ (r : ℤ) := Int.ofNat_le.mpr (le_trans habs hr)
        simpa [Int.natCast_natAbs] using h1
      exact Finset.mem_Icc.mpr (abs_le.mp hle)
    have hB_dist : |∑ x ∈ B, ηQ x - ∑' x : ℤ, ηQ x| < ε / 2 := by
      simpa [Real.dist_eq] using hF₀ B hF₀_sub_B
    have hsplit :
        (∑' x : ℤ, ηQ x) =
          (∑ x ∈ B, ηQ x) + (∑' x : ℤ, if (r : ℤ) < |x| then ηQ x else 0) := by
      have h1 : Summable (fun x : ℤ => if x ∈ B then ηQ x else 0) :=
        summable_of_ne_finset_zero (s := B) (fun x hx => by simp [hx])
      have h2 : Summable (fun x : ℤ => if (r : ℤ) < |x| then ηQ x else 0) := by
        refine Summable.of_nonneg_of_le (fun x => by split_ifs <;> [exact hη_nonneg x; exact le_rfl])
          (fun x => by split_ifs <;> [exact le_rfl; exact hη_nonneg x]) hsum
      have hpw : ∀ x : ℤ,
          ηQ x = (if x ∈ B then ηQ x else 0) + (if (r : ℤ) < |x| then ηQ x else 0) := by
        intro x
        by_cases hx : x ∈ B
        · have hnot : ¬ ((r : ℤ) < |x|) := by
            have := Finset.mem_Icc.mp hx
            exact not_lt.mpr (abs_le.mpr this)
          simp [hx, hnot]
        · have hgt : (r : ℤ) < |x| := by
            by_contra hle
            exact hx (Finset.mem_Icc.mpr (abs_le.mp (not_lt.mp hle)))
          simp [hx, hgt]
      calc
        ∑' x : ℤ, ηQ x
            = ∑' x : ℤ, ((if x ∈ B then ηQ x else 0) + (if (r : ℤ) < |x| then ηQ x else 0)) := by
              congr 1; ext x; exact hpw x
        _ = (∑' x : ℤ, if x ∈ B then ηQ x else 0) +
              (∑' x : ℤ, if (r : ℤ) < |x| then ηQ x else 0) := h1.tsum_add h2
        _ = (∑ x ∈ B, ηQ x) + (∑' x : ℤ, if (r : ℤ) < |x| then ηQ x else 0) := by
              rw [tsum_eq_sum (s := B) (fun x hx => by simp [hx])]
              congr 1
              exact Finset.sum_congr rfl (fun x hx => by simp [hx])
    have htail_nonneg : 0 ≤ ∑' x : ℤ, if (r : ℤ) < |x| then ηQ x else 0 :=
      tsum_nonneg (fun x => by split_ifs <;> [exact hη_nonneg x; exact le_rfl])
    have htail_eq :
        (∑' x : ℤ, if (r : ℤ) < |x| then ηQ x else 0) =
          (∑' x : ℤ, ηQ x) - (∑ x ∈ B, ηQ x) := by linarith
    rw [Real.dist_eq, sub_zero, abs_of_nonneg htail_nonneg, htail_eq]
    have : (∑' x : ℤ, ηQ x) - (∑ x ∈ B, ηQ x) ≤ |∑ x ∈ B, ηQ x - ∑' x : ℤ, ηQ x| := by
      rw [abs_sub_comm]; exact le_abs_self _
    linarith
  have hsqrt : Tendsto (fun r : ℕ =>
      4 * Real.sqrt (∑' x : ℤ, if (r : ℤ) < |x| then ηQ x else 0)) atTop (nhds 0) := by
    have h1 := (Real.continuous_sqrt.tendsto 0).comp htail
    have h2 := h1.const_mul 4
    simpa [Real.sqrt_zero] using h2
  exact ⟨hsum, htsum_le, hsqrt⟩

/-- Proof of **Proposition 2.1**: uniform spacing `≥ δ > 0` on all sufficiently large rings
divisible by `b ≥ 1` implies unrestricted ground-state uniqueness on the infinite line with
bulk gap `≥ δ`. -/
theorem prop_2_1_periodic_to_uniqueness_proof (spec : SpinChainSpec)
    (liZou : LiZouDisentanglingInput spec)
    (b : ℕ) (hb : 1 ≤ b) (δ : ℝ) (hδ : 0 < δ)
    (hper : ∃ N₀ : ℕ, ∀ (n : ℕ) (hn : 1 ≤ b * n), N₀ ≤ n → δ ≤ ringUntwistedGap spec (b * n) hn) :
    ∃ ω : InfiniteLineState spec.d,
      IsGroundState spec ω ∧ HasUniqueGroundState spec ∧ δ ≤ bulkGap spec ω := by
  obtain ⟨ω, hω, hgap, hdis⟩ := liZou.defect_disentangling b hb δ hδ hper
  refine ⟨ω, hω, ⟨ω, hω, fun σ hσ => ?_⟩, hgap⟩
  obtain ⟨κ, C₀, ηQ, hκ, _hC₀, hη_nonneg, hfin, hnorm⟩ := hdis σ hσ
  have ⟨hsum, _, htail⟩ := summable_defects_and_tail_tendsto_zero ηQ κ C₀ hκ hη_nonneg hfin
  exact hnorm hsum htail

end UniqueGroundState1DSpectralGap
