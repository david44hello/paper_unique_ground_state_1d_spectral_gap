-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import UniqueGroundState1DSpectralGap.Uniqueness.Blocking
public import UniqueGroundState1DSpectralGap.Uniqueness.VacReplace

@[expose] public section

namespace UniqueGroundState1DSpectralGap

open scoped BigOperators Matrix ComplexOrder

/-! # Operators on the first copy of a doubled ring -/

variable {d L : ℕ}

/-- The operator `h` on the first copy, the identity on the second one. -/
def firstCopy (h : LocalObs d L) : LocalObs (d * d) L :=
  fun σ τ => if (doubledRingConfigEquiv d L σ).2 = (doubledRingConfigEquiv d L τ).2 then
    h (doubledRingConfigEquiv d L σ).1 (doubledRingConfigEquiv d L τ).1 else 0

theorem firstCopy_actsOn {U : Finset (Fin L)} {h : LocalObs d L} (hh : ActsOn U h) : ActsOn U (firstCopy h) := by
  have hsite : ∀ (σ τ : Fin L → Fin (d * d)) (x : Fin L), σ x = τ x ↔
      (doubledRingConfigEquiv d L σ).1 x = (doubledRingConfigEquiv d L τ).1 x ∧
        (doubledRingConfigEquiv d L σ).2 x = (doubledRingConfigEquiv d L τ).2 x := by
    intro σ τ x
    rw [← (doubledSiteEquiv d).apply_eq_iff_eq, Prod.ext_iff]
    rfl
  constructor
  · rintro σ τ ⟨x, hx, hne⟩
    unfold firstCopy
    by_cases h2 : (doubledRingConfigEquiv d L σ).2 = (doubledRingConfigEquiv d L τ).2
    · rw [if_pos h2]
      refine hh.1 _ _ ⟨x, hx, fun h1 => hne ((hsite σ τ x).mpr ⟨h1, congrFun h2 x⟩)⟩
    · rw [if_neg h2]
  · intro σ τ σ' τ' h₁ h₂ h₃
    unfold firstCopy
    have hiff : (doubledRingConfigEquiv d L σ).2 = (doubledRingConfigEquiv d L τ).2 ↔
        (doubledRingConfigEquiv d L σ').2 = (doubledRingConfigEquiv d L τ').2 := by
      rw [funext_iff, funext_iff]
      refine forall_congr' fun x => ?_
      by_cases hx : x ∈ U
      · rw [((hsite σ σ' x).mp (h₃ x hx).1).2, ((hsite τ τ' x).mp (h₃ x hx).2).2]
      · exact iff_of_true ((hsite σ τ x).mp (h₁ x hx)).2 ((hsite σ' τ' x).mp (h₂ x hx)).2
    by_cases h2 : (doubledRingConfigEquiv d L σ).2 = (doubledRingConfigEquiv d L τ).2
    · rw [if_pos h2, if_pos (hiff.mp h2)]
      exact hh.2 _ _ _ _ (fun x hx => ((hsite σ τ x).mp (h₁ x hx)).1) (fun x hx => ((hsite σ' τ' x).mp (h₂ x hx)).1)
        fun x hx => ⟨((hsite σ σ' x).mp (h₃ x hx).1).1, ((hsite τ τ' x).mp (h₃ x hx).2).1⟩
    · rw [if_neg h2, if_neg fun h => h2 (hiff.mpr h)]

/-- A bound for the operator norm from the action on vectors. -/
theorem opNorm_le_of_vecNorm {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℂ} {c : ℝ} (hc : 0 ≤ c)
    (hA : ∀ v, vecNorm (A *ᵥ v) ≤ c * vecNorm v) : opNorm A ≤ c := by
  refine ContinuousLinearMap.opNorm_le_bound _ hc fun v => ?_
  exact hA v.ofLp

/-- A bound for the action of `h` on vectors is a bound for the norm on the first copy. -/
theorem opNorm_firstCopy_le {h : LocalObs d L} {c : ℝ} (hc : 0 ≤ c) (hh : ∀ u, vecNorm (h *ᵥ u) ≤ c * vecNorm u) :
    opNorm (firstCopy h) ≤ c := by
  refine opNorm_le_of_vecNorm hc fun v => ?_
  have hsq : ∀ w : (Fin L → Fin (d * d)) → ℂ, vecNorm w ^ 2 =
      ∑ s, vecNorm (fun r => w ((doubledRingConfigEquiv d L).symm (r, s))) ^ 2 := by
    intro w
    simp only [Joinring.vecNorm_sq_eq_sum]
    rw [← Equiv.sum_comp (doubledRingConfigEquiv d L).symm fun σ => ‖w σ‖ ^ 2, Fintype.sum_prod_type_right]
  have hact : ∀ s, (fun r => (firstCopy h *ᵥ v) ((doubledRingConfigEquiv d L).symm (r, s))) =
      h *ᵥ fun r => v ((doubledRingConfigEquiv d L).symm (r, s)) := by
    intro s
    funext r
    unfold Matrix.mulVec dotProduct
    rw [← Equiv.sum_comp (doubledRingConfigEquiv d L).symm, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun r' _ => ?_
    unfold firstCopy
    simp only [Equiv.apply_symm_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  refine le_of_sq_le_sq ?_ (mul_nonneg hc (Joinring.vecNorm_nonneg v))
  rw [mul_pow, hsq, hsq v, Finset.mul_sum]
  refine Finset.sum_le_sum fun s _ => ?_
  rw [hact, ← mul_pow]
  exact pow_le_pow_left₀ (Joinring.vecNorm_nonneg _) (hh _) 2

/-- The doubled ground isometry carries `h` to the first copy. -/
theorem firstCopy_mul_isometry (h : LocalObs d L) (ψ : (Fin L → Fin d) → ℂ) :
    firstCopy h * doubledGroundIsometry ψ = doubledGroundIsometry ψ * h := by
  ext σ τ
  rw [Matrix.mul_apply, Matrix.mul_apply, ← Equiv.sum_comp (doubledRingConfigEquiv d L).symm, Fintype.sum_prod_type]
  unfold firstCopy doubledGroundIsometry
  simp only [Equiv.apply_symm_apply, ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  exact mul_comm _ _

/-- The expectation of an operator on the first copy in the state paired with the conjugate ground vector. -/
theorem densityEval_firstCopy {ψ : (Fin L → Fin d) → ℂ} (hψ : star ψ ⬝ᵥ ψ = 1) (ρ h : LocalObs d L) :
    densityEval (doubledGroundIsometry ψ * ρ * (doubledGroundIsometry ψ)ᴴ) (firstCopy h) = densityEval ρ h := by
  unfold densityEval
  rw [Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc, ← Matrix.mul_assoc (firstCopy h), firstCopy_mul_isometry]
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, doubledGroundIsometry_isometry ψ hψ, Matrix.one_mul, Matrix.trace_mul_comm]

theorem actsOn_embedSubinterval {m : ℕ} (o : ℕ) (ho : o + m ≤ L) (A : LocalObs d m) :
    ActsOn (siteInterval L o (o + m)) (embedSubinterval o ho A) := by
  have hmem : ∀ k : Fin L, k ∉ siteInterval L o (o + m) ↔ (k.val < o ∨ o + m ≤ k.val) := by
    intro k
    simp only [siteInterval, Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  constructor
  · rintro σ τ ⟨x, hx, hne⟩
    exact if_neg fun h => hne (h x ((hmem x).mp hx))
  · intro σ τ σ' τ' h₁ h₂ h₃
    unfold embedSubinterval
    rw [if_pos fun k hk => h₁ k ((hmem k).mpr hk), if_pos fun k hk => h₂ k ((hmem k).mpr hk)]
    have hin : ∀ j : Fin m, (⟨o + j.val, by omega⟩ : Fin L) ∈ siteInterval L o (o + m) := by
      intro j
      by_contra hnot
      have := (hmem _).mp hnot
      simp only at this
      omega
    congr 1
    · funext j
      exact (h₃ _ (hin j)).1
    · funext j
      exact (h₃ _ (hin j)).2

/-- An operator of a window acts on the first copy with the same expectation. -/
theorem exists_doubled_window_observable (spec : SpinChainSpec) (a : ℤ) (m L o : ℕ) (hoff : o + m ≤ L) (A : LocalObs spec.d m)
    (ψ : (Fin L → Fin spec.d) → ℂ) (hψ : star ψ ⬝ᵥ ψ = 1) :
    ∃ P : LocalObs (spec.d * spec.d) L, ActsOn (siteInterval L o (o + m)) P ∧ opNorm P ≤ entrySum A ∧
      ∀ σ : InfiniteLineState spec.d,
        densityEval (doubledGroundIsometry ψ * stateDensityMatrix σ (a - (o : ℤ)) L * (doubledGroundIsometry ψ)ᴴ) P = σ.eval a m A := by
  refine ⟨firstCopy (embedSubinterval o hoff A), firstCopy_actsOn (actsOn_embedSubinterval o hoff A), ?_, fun σ => ?_⟩
  · refine opNorm_firstCopy_le (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) ?_
    rw [Blocking.embedSubinterval_eq_siteOp]
    refine vecNorm_siteOp_mulVec_le (fun i j h => ?_) A (vecNorm_mulVec_le_entrySum A)
    have := congrArg Fin.val h
    simp only at this
    exact Fin.ext (by omega)
  · rw [densityEval_firstCopy hψ, densityEval_stateDensityMatrix]
    exact Joinoperator.eval_embedSubinterval σ _ _ _ _ (by ring) A

end UniqueGroundState1DSpectralGap
