-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import UniqueGroundState1DSpectralGap.Joining.Defs
public import UniqueGroundState1DSpectralGap.Joining.RingBasics
public import UniqueGroundState1DSpectralGap.Proofs.Sec3_ReconnectionMath
public import UniqueGroundState1DSpectralGap.Proofs.Sec7_ThresholdLowerComplete

@[expose] public section

namespace UniqueGroundState1DSpectralGap

open scoped BigOperators Matrix ComplexOrder Kronecker
open Filter Topology

/-! # Two far windows of a ground vector of a long ring -/

namespace Twowindows

/-- Entrywise control of density matrices controls every expectation, with the
sum of the absolute values of the observable's entries as the weight. -/
theorem eval_sub_le_entrySum {d len : ℕ} (A B : TwoCopyObs d len) (τ : ℝ)
    (hAB : ∀ σ υ, ‖A σ υ - B σ υ‖ ≤ τ) (Y : TwoCopyObs d len) :
    ‖twoCopyEval A Y - twoCopyEval B Y‖ ≤ τ * entrySum Y := by
  classical
  have hexpand :
      twoCopyEval A Y - twoCopyEval B Y =
        ∑ σ, ∑ υ, (A σ υ - B σ υ) * Y υ σ := by
    simp only [twoCopyEval, Matrix.trace, Matrix.diag, Matrix.mul_apply,
      sub_mul, Finset.sum_sub_distrib]
  rw [hexpand]
  calc
    ‖∑ σ, ∑ υ, (A σ υ - B σ υ) * Y υ σ‖
        ≤ ∑ σ, ‖∑ υ, (A σ υ - B σ υ) * Y υ σ‖ := norm_sum_le _ _
    _ ≤ ∑ σ, ∑ υ, ‖(A σ υ - B σ υ) * Y υ σ‖ := by
      exact Finset.sum_le_sum (fun σ _ => norm_sum_le _ _)
    _ ≤ ∑ σ, ∑ υ, τ * ‖Y υ σ‖ := by
      apply Finset.sum_le_sum
      intro σ _
      apply Finset.sum_le_sum
      intro υ _
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hAB σ υ) (norm_nonneg _)
    _ = τ * entrySum Y := by
      simp only [entrySum, Finset.mul_sum]
      rw [Finset.sum_comm]

/-- Matrix convergence gives one eventual expectation bound valid simultaneously
for all observables. -/
theorem eventually_eval_sub_le_entrySum {d len : ℕ}
    (ASeq : ℕ → TwoCopyObs d len) (A : TwoCopyObs d len)
    (hlim : Tendsto ASeq atTop (nhds A)) (τ : ℝ) (hτ : 0 < τ) :
    ∀ᶠ k in atTop, ∀ Y : TwoCopyObs d len,
      ‖twoCopyEval (ASeq k) Y - twoCopyEval A Y‖ ≤ τ * entrySum Y := by
  classical
  have hentry :
      ∀ σ υ, ∀ᶠ k in atTop, ‖ASeq k σ υ - A σ υ‖ ≤ τ := by
    intro σ υ
    have hc : Continuous (fun B : TwoCopyObs d len => B σ υ) :=
      (continuous_apply υ).comp (continuous_apply σ)
    have hij :
        Tendsto (fun k => ASeq k σ υ) atTop (nhds (A σ υ)) :=
      (hc.tendsto A).comp hlim
    filter_upwards [Metric.tendsto_nhds.mp hij τ hτ] with k hk
    exact le_of_lt (by simpa only [dist_eq_norm] using hk)
  have hall :
      ∀ᶠ k in atTop, ∀ σ υ, ‖ASeq k σ υ - A σ υ‖ ≤ τ :=
    Filter.eventually_all.mpr (fun σ =>
      Filter.eventually_all.mpr (fun υ => hentry σ υ))
  filter_upwards [hall] with k hk
  intro Y
  exact eval_sub_le_entrySum (ASeq k) A τ hk Y

/-- Two-copy compactness implies uniform convergence of centered expectations
over all admissible density matrices at sufficiently large scales. -/
theorem admissible_uniform (spec : SpinChainSpec)
    (ω : InfiniteLineState spec.d) (hω : IsGroundState spec ω)
    (huniq : HasUniqueGroundState spec) (hpure : IsPureLineState ω)
    (K : ℕ) (τ : ℝ) (hτ : 0 < τ) :
    ∃ m₀ : ℕ, ∀ (m : ℕ) (hrm : spec.r ≤ m) (hKm : K ≤ m),
      m₀ ≤ m →
      ∀ η : TwoCopyObs spec.d (m + (2 * m + 1) + m),
        AdmissibleEta spec.d spec.r m spec.hr hrm spec.p η →
        ∀ Y : TwoCopyObs spec.d (2 * K + 1),
          ‖twoCopyEval
              (restrictTwoCopy (2 * m - K) (by omega) η) Y -
            twoCopyEval (prodDensity ω K) Y‖ ≤ τ * entrySum Y := by
  classical
  by_contra h
  have hbad :
      ∀ j : ℕ, ∃ (m : ℕ) (hrm : spec.r ≤ m) (hKm : K ≤ m),
        j ≤ m ∧
        ∃ η : TwoCopyObs spec.d (m + (2 * m + 1) + m),
          AdmissibleEta spec.d spec.r m spec.hr hrm spec.p η ∧
          ∃ Y : TwoCopyObs spec.d (2 * K + 1),
            τ * entrySum Y <
              ‖twoCopyEval
                  (restrictTwoCopy (2 * m - K) (by omega) η) Y -
                twoCopyEval (prodDensity ω K) Y‖ := by
    intro j
    by_contra hj
    apply h
    refine ⟨j, ?_⟩
    intro m hrm hKm hjm η hη Y
    by_contra hY
    apply hj
    refine ⟨m, hrm, hKm, hjm, η, hη, Y, ?_⟩
    exact lt_of_not_ge hY
  choose mSeq hm_r hm_K hm_lower ηSeq hη YSeq hY using hbad
  have hm_top : Tendsto mSeq atTop atTop := by
    refine tendsto_atTop.2 ?_
    intro b
    filter_upwards [eventually_ge_atTop b] with k hk
    exact hk.trans (hm_lower k)
  obtain ⟨φ, _, hlim⟩ :=
    twoCopy_diagonal_compactness spec ω hω huniq hpure
      mSeq hm_r hm_top (fun _ => spec.p) tendsto_const_nhds ηSeq hη
  have hlimK :
      Tendsto
        (fun k =>
          restrictTwoCopy (2 * mSeq (φ k) - K)
            (by have := hm_K (φ k); omega) (ηSeq (φ k)))
        atTop (nhds (prodDensity ω K)) := by
    simpa only [hm_K, dif_pos, prodDensity] using hlim K
  obtain ⟨k, hk⟩ :=
    (eventually_eval_sub_le_entrySum _ _ hlimK τ hτ).exists
  exact (not_lt_of_ge (hk (YSeq (φ k)))) (hY (φ k))

/-- The enlarged windows are disjoint, avoid the twist, and contain the
original windows at the centered restriction offset. -/
theorem enlarged_windows_geometry (r m K n o₁ o₂ : ℕ) (hKm : K ≤ m)
    (hleft : 4 * m + 2 * r + 1 ≤ o₁)
    (hsep : o₁ + (2 * K + 1) + (4 * m + 2 * r + 1) ≤ o₂)
    (hright : o₂ + (2 * K + 1) + (4 * m + 2 * r + 1) ≤ n) :
    r ≤ o₁ + K - 2 * m ∧
      (o₁ + K - 2 * m) + (m + (2 * m + 1) + m) ≤ o₂ + K - 2 * m ∧
      (o₂ + K - 2 * m) + (m + (2 * m + 1) + m) + r ≤ n ∧
      (o₁ + K - 2 * m) + (2 * m - K) = o₁ ∧
      (o₂ + K - 2 * m) + (2 * m - K) = o₂ := by
  omega

/-- Equal offsets give equal embeddings, independently of the bound proofs. -/
theorem embedTwoWindowsRing_congr {d len n : ℕ}
    {a a' b b' : ℕ} (ha : a = a') (hb : b = b')
    (h₁ : a + len ≤ n) (h₁' : a' + len ≤ n)
    (h₂ : b + len ≤ n) (h₂' : b' + len ≤ n)
    (Y : TwoCopyObs d len) :
    embedTwoWindowsRing a h₁ b h₂ Y =
      embedTwoWindowsRing a' h₁' b' h₂' Y := by
  cases ha
  cases hb
  rfl

/-- Embedding two windows is additive in the observable. -/
theorem embedTwoWindowsRing_add {d len n : ℕ}
    (o₁ : ℕ) (h₁ : o₁ + len ≤ n)
    (o₂ : ℕ) (h₂ : o₂ + len ≤ n)
    (A B : TwoCopyObs d len) :
    embedTwoWindowsRing o₁ h₁ o₂ h₂ (A + B) =
      embedTwoWindowsRing o₁ h₁ o₂ h₂ A +
        embedTwoWindowsRing o₁ h₁ o₂ h₂ B := by
  classical
  ext σ υ
  simp only [embedTwoWindowsRing, Matrix.add_apply]
  split_ifs <;> simp

/-- Embedding two windows respects scalar multiplication. -/
theorem embedTwoWindowsRing_smul {d len n : ℕ}
    (o₁ : ℕ) (h₁ : o₁ + len ≤ n)
    (o₂ : ℕ) (h₂ : o₂ + len ≤ n)
    (c : ℂ) (A : TwoCopyObs d len) :
    embedTwoWindowsRing o₁ h₁ o₂ h₂ (c • A) =
      c • embedTwoWindowsRing o₁ h₁ o₂ h₂ A := by
  classical
  ext σ υ
  simp only [embedTwoWindowsRing, Matrix.smul_apply, smul_eq_mul]
  split_ifs <;> simp

/-- Embedding two windows respects the adjoint. -/
theorem embedTwoWindowsRing_conjTranspose {d len n : ℕ}
    (o₁ : ℕ) (h₁ : o₁ + len ≤ n)
    (o₂ : ℕ) (h₂ : o₂ + len ≤ n)
    (A : TwoCopyObs d len) :
    (embedTwoWindowsRing o₁ h₁ o₂ h₂ A)ᴴ =
      embedTwoWindowsRing o₁ h₁ o₂ h₂ Aᴴ := by
  classical
  ext σ υ
  simp only [Matrix.conjTranspose_apply, embedTwoWindowsRing]
  split_ifs with hσυ hυσ hυσ
  · rfl
  · exact absurd (fun k hk₁ hk₂ => (hσυ k hk₁ hk₂).symm) hυσ
  · exact absurd (fun k hk₁ hk₂ => (hυσ k hk₁ hk₂).symm) hσυ
  · exact star_zero ℂ

/-- The vector expectation on two ring windows, as a linear functional. -/
noncomputable def twoWindowsVectorFunctional {d len n : ℕ}
    (o₁ : ℕ) (h₁ : o₁ + len ≤ n)
    (o₂ : ℕ) (h₂ : o₂ + len ≤ n)
    (ψ : (Fin n → Fin d) → ℂ) :
    TwoCopyObs d len →ₗ[ℂ] ℂ where
  toFun Y := star ψ ⬝ᵥ (embedTwoWindowsRing o₁ h₁ o₂ h₂ Y *ᵥ ψ)
  map_add' A B := by
    classical
    rw [embedTwoWindowsRing_add]
    change
      (∑ σ, star (ψ σ) *
        (∑ υ,
          (embedTwoWindowsRing o₁ h₁ o₂ h₂ A σ υ +
            embedTwoWindowsRing o₁ h₁ o₂ h₂ B σ υ) * ψ υ)) =
      (∑ σ, star (ψ σ) *
        (∑ υ, embedTwoWindowsRing o₁ h₁ o₂ h₂ A σ υ * ψ υ)) +
      (∑ σ, star (ψ σ) *
        (∑ υ, embedTwoWindowsRing o₁ h₁ o₂ h₂ B σ υ * ψ υ))
    simp only [add_mul, mul_add, Finset.sum_add_distrib]
  map_smul' c A := by
    classical
    rw [embedTwoWindowsRing_smul]
    change
      (∑ σ, star (ψ σ) *
        (∑ υ, (c * embedTwoWindowsRing o₁ h₁ o₂ h₂ A σ υ) * ψ υ)) =
      c * (∑ σ, star (ψ σ) *
        (∑ υ, embedTwoWindowsRing o₁ h₁ o₂ h₂ A σ υ * ψ υ))
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro σ _
    apply Finset.sum_congr rfl
    intro υ _
    ring

/-- Taking an adjoint conjugates the vector expectation. -/
theorem twoWindowsVectorFunctional_conjTranspose {d len n : ℕ}
    (o₁ : ℕ) (h₁ : o₁ + len ≤ n)
    (o₂ : ℕ) (h₂ : o₂ + len ≤ n)
    (ψ : (Fin n → Fin d) → ℂ) (Y : TwoCopyObs d len) :
    twoWindowsVectorFunctional o₁ h₁ o₂ h₂ ψ Yᴴ =
      star (twoWindowsVectorFunctional o₁ h₁ o₂ h₂ ψ Y) := by
  classical
  change
    star ψ ⬝ᵥ (embedTwoWindowsRing o₁ h₁ o₂ h₂ Yᴴ *ᵥ ψ) =
      star (star ψ ⬝ᵥ (embedTwoWindowsRing o₁ h₁ o₂ h₂ Y *ᵥ ψ))
  rw [← embedTwoWindowsRing_conjTranspose]
  simp only [dotProduct, Matrix.mulVec, Matrix.conjTranspose_apply,
    Pi.star_apply, Finset.mul_sum, star_sum, star_mul, star_star]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro σ _
  apply Finset.sum_congr rfl
  intro υ _
  ring

/-- The matrix representing the vector expectation on two ring windows. -/
noncomputable def twoWindowsVectorMarginal {d len n : ℕ}
    (o₁ : ℕ) (h₁ : o₁ + len ≤ n)
    (o₂ : ℕ) (h₂ : o₂ + len ≤ n)
    (ψ : (Fin n → Fin d) → ℂ) : TwoCopyObs d len :=
  fun σ υ =>
    twoWindowsVectorFunctional o₁ h₁ o₂ h₂ ψ (Matrix.single υ σ 1)

/-- The joint marginal is Hermitian. -/
theorem twoWindowsVectorMarginal_isHermitian {d len n : ℕ}
    (o₁ : ℕ) (h₁ : o₁ + len ≤ n)
    (o₂ : ℕ) (h₂ : o₂ + len ≤ n)
    (ψ : (Fin n → Fin d) → ℂ) :
    (twoWindowsVectorMarginal o₁ h₁ o₂ h₂ ψ).IsHermitian := by
  classical
  change
    (twoWindowsVectorMarginal o₁ h₁ o₂ h₂ ψ)ᴴ =
      twoWindowsVectorMarginal o₁ h₁ o₂ h₂ ψ
  ext σ υ
  change
    star (twoWindowsVectorFunctional o₁ h₁ o₂ h₂ ψ (Matrix.single σ υ 1)) =
      twoWindowsVectorFunctional o₁ h₁ o₂ h₂ ψ (Matrix.single υ σ 1)
  rw [← twoWindowsVectorFunctional_conjTranspose]
  apply congrArg (twoWindowsVectorFunctional o₁ h₁ o₂ h₂ ψ)
  ext i j
  change
    star (if σ = j ∧ υ = i then (1 : ℂ) else 0) =
      (if υ = i ∧ σ = j then 1 else 0)
  by_cases h : σ = j ∧ υ = i
  · have h' : υ = i ∧ σ = j := ⟨h.2, h.1⟩
    simp [h, h']
  · have h' : ¬ (υ = i ∧ σ = j) := fun ht => h ⟨ht.2, ht.1⟩
    simp [h, h']

/-- The joint marginal reproduces all two-window expectations. -/
theorem twoCopyEval_twoWindowsVectorMarginal {d len n : ℕ}
    (o₁ : ℕ) (h₁ : o₁ + len ≤ n)
    (o₂ : ℕ) (h₂ : o₂ + len ≤ n)
    (ψ : (Fin n → Fin d) → ℂ) (Y : TwoCopyObs d len) :
    twoCopyEval (twoWindowsVectorMarginal o₁ h₁ o₂ h₂ ψ) Y =
      star ψ ⬝ᵥ (embedTwoWindowsRing o₁ h₁ o₂ h₂ Y *ᵥ ψ) := by
  classical
  let f := twoWindowsVectorFunctional o₁ h₁ o₂ h₂ ψ
  have hY :
      (∑ σ, ∑ υ,
        Y σ υ • (Matrix.single σ υ 1 : TwoCopyObs d len)) = Y := by
    ext σ υ
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    change
      (∑ i, ∑ j,
        Y i j * (if i = σ ∧ j = υ then (1 : ℂ) else 0)) = Y σ υ
    simp [ite_and, mul_ite]
  have hrepr :
      f Y = ∑ σ, ∑ υ, Y σ υ * f (Matrix.single σ υ 1) := by
    calc
      f Y =
          f (∑ σ, ∑ υ,
            Y σ υ • (Matrix.single σ υ 1 : TwoCopyObs d len)) :=
        congrArg f hY.symm
      _ = _ := by
        simp only [map_sum, map_smul, smul_eq_mul]
  change
    (∑ σ, ∑ υ, f (Matrix.single υ σ 1) * Y υ σ) = f Y
  rw [hrepr]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro σ _
  apply Finset.sum_congr rfl
  intro υ _
  exact mul_comm _ _

/-- Pulling back a positive matrix and retaining only equal-environment
blocks preserves positivity. -/
private theorem block_pullback_posSemidef
    {ι κ ε : Type*} [Fintype ι] [Fintype κ] [Fintype ε]
    [DecidableEq ε]
    (f : κ → ι) (env : κ → ε)
    {A : Matrix ι ι ℂ} (hA : A.PosSemidef) :
    Matrix.PosSemidef
      (fun i j => if env i = env j then A (f i) (f j) else 0 :
        Matrix κ κ ℂ) := by
  classical
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
  · change
      (fun i j => if env i = env j then A (f i) (f j) else 0 :
        Matrix κ κ ℂ)ᴴ =
      (fun i j => if env i = env j then A (f i) (f j) else 0)
    ext i j
    change
      star (if env j = env i then A (f j) (f i) else 0) =
        (if env i = env j then A (f i) (f j) else 0)
    by_cases h : env i = env j
    · rw [if_pos h, if_pos h.symm]
      exact congrFun (congrFun hA.isHermitian (f i)) (f j)
    · rw [if_neg h, if_neg (Ne.symm h), star_zero]
  · intro v
    let T : Matrix κ κ ℂ := A.submatrix f f
    have hT : T.PosSemidef := hA.submatrix f
    let w : ε → κ → ℂ := fun t i => if env i = t then v i else 0
    have hentry (i j : κ) :
        star (v i) * (if env i = env j then A (f i) (f j) else 0) * v j =
          ∑ t : ε, star (w t i) * A (f i) (f j) * w t j := by
      rw [Finset.sum_eq_single (env i)]
      · by_cases h : env i = env j
        · simp [w, h]
        · simp [w, h, Ne.symm h]
      · intro t _ ht
        have hit : env i ≠ t := Ne.symm ht
        simp [w, hit]
      · intro hnot
        exact (hnot (Finset.mem_univ _)).elim
    have hquad :
        star v ⬝ᵥ
            ((fun i j => if env i = env j then A (f i) (f j) else 0 :
              Matrix κ κ ℂ) *ᵥ v) =
          ∑ t : ε, star (w t) ⬝ᵥ (T *ᵥ w t) := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
      calc
        _ = ∑ i, ∑ j, ∑ t : ε,
            star (w t i) * (A (f i) (f j) * w t j) := by
          apply Finset.sum_congr rfl
          intro i _
          apply Finset.sum_congr rfl
          intro j _
          simpa only [mul_assoc] using hentry i j
        _ = ∑ i, ∑ t : ε, ∑ j,
            star (w t i) * (A (f i) (f j) * w t j) := by
          apply Finset.sum_congr rfl
          intro i _
          rw [Finset.sum_comm]
        _ = _ := by
          change
            (∑ i, ∑ t : ε, ∑ j,
              star (w t i) * (A (f i) (f j) * w t j)) =
            (∑ t : ε, ∑ i, ∑ j,
              star (w t i) * (A (f i) (f j) * w t j))
          rw [Finset.sum_comm]
    rw [hquad]
    exact Finset.sum_nonneg (fun t _ => hT.dotProduct_mulVec_nonneg (w t))

/-- The two-window embedding preserves positive semidefiniteness. -/
theorem embedTwoWindowsRing_posSemidef {d len n : ℕ}
    (o₁ : ℕ) (h₁ : o₁ + len ≤ n)
    (o₂ : ℕ) (h₂ : o₂ + len ≤ n)
    {A : TwoCopyObs d len} (hA : A.PosSemidef) :
    (embedTwoWindowsRing o₁ h₁ o₂ h₂ A).PosSemidef := by
  classical
  let Outside : Type :=
    { k : Fin n //
      (k.val < o₁ ∨ o₁ + len ≤ k.val) ∧
        (k.val < o₂ ∨ o₂ + len ≤ k.val) }
  let env : (Fin n → Fin d) → (Outside → Fin d) :=
    fun σ k => σ k.1
  let f : (Fin n → Fin d) →
      ((Fin len → Fin d) × (Fin len → Fin d)) :=
    fun σ =>
      (fun j => σ ⟨o₁ + j.val, by have := j.isLt; omega⟩,
       fun j => σ ⟨o₂ + j.val, by have := j.isLt; omega⟩)
  have hcond (σ υ : Fin n → Fin d) :
      (∀ k : Fin n,
        (k.val < o₁ ∨ o₁ + len ≤ k.val) →
        (k.val < o₂ ∨ o₂ + len ≤ k.val) → σ k = υ k) ↔
      env σ = env υ := by
    constructor
    · intro h
      funext k
      exact h k.1 k.2.1 k.2.2
    · intro h k hk₁ hk₂
      exact congrFun h ⟨k, hk₁, hk₂⟩
  have hmatrix :
      embedTwoWindowsRing o₁ h₁ o₂ h₂ A =
        (fun σ υ => if env σ = env υ then A (f σ) (f υ) else 0) := by
    ext σ υ
    change
      (if ∀ k : Fin n,
          (k.val < o₁ ∨ o₁ + len ≤ k.val) →
          (k.val < o₂ ∨ o₂ + len ≤ k.val) → σ k = υ k
        then A (f σ) (f υ) else 0) =
      (if env σ = env υ then A (f σ) (f υ) else 0)
    by_cases he : env σ = env υ
    · rw [if_pos ((hcond σ υ).mpr he), if_pos he]
    · rw [if_neg (fun hc => he ((hcond σ υ).mp hc)), if_neg he]
  rw [hmatrix]
  exact block_pullback_posSemidef f env hA

/-- A vector outer product is positive semidefinite. -/
private theorem rankOne_posSemidef {ι : Type*} [Fintype ι] (v : ι → ℂ) :
    Matrix.PosSemidef
      (fun i j => v i * star (v j) : Matrix ι ι ℂ) := by
  classical
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
  · change
      (fun i j => v i * star (v j) : Matrix ι ι ℂ)ᴴ =
        (fun i j => v i * star (v j))
    ext i j
    change star (v j * star (v i)) = v i * star (v j)
    simp only [star_mul, star_star] <;> ring
  · intro w
    have hquad :
        star w ⬝ᵥ ((fun i j => v i * star (v j) : Matrix ι ι ℂ) *ᵥ w) =
          star (star v ⬝ᵥ w) * (star v ⬝ᵥ w) := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply,
        Finset.mul_sum, Finset.sum_mul, star_sum, star_mul, star_star]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [hquad]
    exact star_mul_self_nonneg _

/-- The matrix representing the two-window vector functional is positive
semidefinite. -/
theorem twoWindowsVectorMarginal_posSemidef {d len n : ℕ}
    (o₁ : ℕ) (h₁ : o₁ + len ≤ n)
    (o₂ : ℕ) (h₂ : o₂ + len ≤ n)
    (ψ : (Fin n → Fin d) → ℂ) :
    (twoWindowsVectorMarginal o₁ h₁ o₂ h₂ ψ).PosSemidef := by
  classical
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (twoWindowsVectorMarginal_isHermitian o₁ h₁ o₂ h₂ ψ)
  intro v
  let R : TwoCopyObs d len := fun σ υ => v σ * star (v υ)
  have hR : R.PosSemidef := rankOne_posSemidef v
  have hquad :
      star v ⬝ᵥ (twoWindowsVectorMarginal o₁ h₁ o₂ h₂ ψ *ᵥ v) =
        twoCopyEval (twoWindowsVectorMarginal o₁ h₁ o₂ h₂ ψ) R := by
    simp only [twoCopyEval, Matrix.trace, Matrix.diag, Matrix.mul_apply,
      dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum, R]
    apply Finset.sum_congr rfl
    intro σ _
    apply Finset.sum_congr rfl
    intro υ _
    ring
  rw [hquad, twoCopyEval_twoWindowsVectorMarginal]
  exact
    (embedTwoWindowsRing_posSemidef o₁ h₁ o₂ h₂ hR).dotProduct_mulVec_nonneg ψ

/-- Equality outside both windows and equality on both windows determine a
configuration, so the two-window embedding is unital. -/
theorem embedTwoWindowsRing_one {d len n : ℕ}
    (o₁ : ℕ) (h₁ : o₁ + len ≤ n)
    (o₂ : ℕ) (h₂ : o₂ + len ≤ n) :
    embedTwoWindowsRing o₁ h₁ o₂ h₂ (1 : TwoCopyObs d len) = 1 := by
  classical
  ext σ υ
  let f : (Fin n → Fin d) →
      ((Fin len → Fin d) × (Fin len → Fin d)) :=
    fun ζ =>
      (fun j => ζ ⟨o₁ + j.val, by have := j.isLt; omega⟩,
       fun j => ζ ⟨o₂ + j.val, by have := j.isLt; omega⟩)
  let P : Prop :=
    ∀ k : Fin n,
      (k.val < o₁ ∨ o₁ + len ≤ k.val) →
      (k.val < o₂ ∨ o₂ + len ≤ k.val) → σ k = υ k
  have hcover : P → f σ = f υ → σ = υ := by
    intro hP hf
    funext k
    by_cases hk₁ : o₁ ≤ k.val ∧ k.val < o₁ + len
    · let j : Fin len := ⟨k.val - o₁, by omega⟩
      have hj :
          (⟨o₁ + j.val, by have := j.isLt; omega⟩ : Fin n) = k := by
        apply Fin.ext
        dsimp only [j]
        omega
      have he := congrFun (congrArg Prod.fst hf) j
      change σ ⟨o₁ + j.val, _⟩ = υ ⟨o₁ + j.val, _⟩ at he
      simpa only [hj] using he
    · by_cases hk₂ : o₂ ≤ k.val ∧ k.val < o₂ + len
      · let j : Fin len := ⟨k.val - o₂, by omega⟩
        have hj :
            (⟨o₂ + j.val, by have := j.isLt; omega⟩ : Fin n) = k := by
          apply Fin.ext
          dsimp only [j]
          omega
        have he := congrFun (congrArg Prod.snd hf) j
        change σ ⟨o₂ + j.val, _⟩ = υ ⟨o₂ + j.val, _⟩ at he
        simpa only [hj] using he
      · exact hP k (by omega) (by omega)
  change
    (if P then (if f σ = f υ then (1 : ℂ) else 0) else 0) =
      (if σ = υ then 1 else 0)
  by_cases hP : P
  · by_cases hf : f σ = f υ
    · have hσυ : σ = υ := hcover hP hf
      rw [if_pos hP, if_pos hf, if_pos hσυ]
    · have hσυ : σ ≠ υ := fun h => hf (congrArg f h)
      rw [if_pos hP, if_neg hf, if_neg hσυ]
  · have hσυ : σ ≠ υ := by
      intro h
      apply hP
      intro k _ _
      exact congrFun h k
    rw [if_neg hP, if_neg hσυ]

/-- A normalized vector gives a positive joint marginal of trace one. -/
theorem twoWindowsVectorMarginal_isDensityMatrix {d len n : ℕ}
    (o₁ : ℕ) (h₁ : o₁ + len ≤ n)
    (o₂ : ℕ) (h₂ : o₂ + len ≤ n)
    (ψ : (Fin n → Fin d) → ℂ)
    (hnorm : star ψ ⬝ᵥ ψ = 1) :
    IsTwoCopyDensityMatrix (twoWindowsVectorMarginal o₁ h₁ o₂ h₂ ψ) := by
  refine ⟨twoWindowsVectorMarginal_posSemidef o₁ h₁ o₂ h₂ ψ, ?_⟩
  simpa only [twoCopyEval, mul_one, embedTwoWindowsRing_one,
    Matrix.one_mulVec, hnorm] using
    (twoCopyEval_twoWindowsVectorMarginal o₁ h₁ o₂ h₂ ψ
      (1 : TwoCopyObs d len))

/-- An observable on the first copy, tensored with the identity on the
second, acts only on the first of two disjoint ring windows. -/
theorem embedTwoWindowsRing_tensorTwoCopy_one_right {d len n : ℕ}
    (o₁ : ℕ) (h₁ : o₁ + len ≤ n)
    (o₂ : ℕ) (h₂ : o₂ + len ≤ n)
    (hdisj : o₁ + len ≤ o₂ ∨ o₂ + len ≤ o₁)
    (A : LocalObs d len) :
    embedTwoWindowsRing o₁ h₁ o₂ h₂ (tensorTwoCopy A 1) =
      embedSubinterval o₁ h₁ A := by
  classical
  ext σ υ
  let f₁ : (Fin n → Fin d) → (Fin len → Fin d) :=
    fun ζ j => ζ ⟨o₁ + j.val, by have := j.isLt; omega⟩
  let f₂ : (Fin n → Fin d) → (Fin len → Fin d) :=
    fun ζ j => ζ ⟨o₂ + j.val, by have := j.isLt; omega⟩
  let P : Prop :=
    ∀ k : Fin n,
      (k.val < o₁ ∨ o₁ + len ≤ k.val) →
      (k.val < o₂ ∨ o₂ + len ≤ k.val) → σ k = υ k
  let Q : Prop :=
    ∀ k : Fin n,
      (k.val < o₁ ∨ o₁ + len ≤ k.val) → σ k = υ k
  have hcond : Q ↔ P ∧ f₂ σ = f₂ υ := by
    constructor
    · intro hQ
      constructor
      · intro k hk₁ _
        exact hQ k hk₁
      · funext j
        apply hQ ⟨o₂ + j.val, by have := j.isLt; omega⟩
        change o₂ + j.val < o₁ ∨ o₁ + len ≤ o₂ + j.val
        rcases hdisj with hdisj | hdisj
        · omega
        · have := j.isLt
          omega
    · rintro ⟨hP, hf⟩ k hk₁
      by_cases hk₂ : o₂ ≤ k.val ∧ k.val < o₂ + len
      · let j : Fin len := ⟨k.val - o₂, by omega⟩
        have hj :
            (⟨o₂ + j.val, by have := j.isLt; omega⟩ : Fin n) = k := by
          apply Fin.ext
          dsimp only [j]
          omega
        have he := congrFun hf j
        change σ ⟨o₂ + j.val, _⟩ = υ ⟨o₂ + j.val, _⟩ at he
        simpa only [hj] using he
      · exact hP k hk₁ (by omega)
  change
    (if P then
      A (f₁ σ) (f₁ υ) * (if f₂ σ = f₂ υ then (1 : ℂ) else 0)
    else 0) =
      (if Q then A (f₁ σ) (f₁ υ) else 0)
  by_cases hP : P
  · by_cases hf : f₂ σ = f₂ υ
    · have hQ : Q := hcond.mpr ⟨hP, hf⟩
      rw [if_pos hP, if_pos hf, if_pos hQ, mul_one]
    · have hQ : ¬ Q := fun hQ => hf (hcond.mp hQ).2
      rw [if_pos hP, if_neg hf, if_neg hQ, mul_zero]
  · have hQ : ¬ Q := fun hQ => hP (hcond.mp hQ).1
    rw [if_neg hP, if_neg hQ]

/-- An observable on the second copy, tensored with the identity on the
first, acts only on the second of two disjoint ring windows. -/
theorem embedTwoWindowsRing_tensorTwoCopy_one_left {d len n : ℕ}
    (o₁ : ℕ) (h₁ : o₁ + len ≤ n)
    (o₂ : ℕ) (h₂ : o₂ + len ≤ n)
    (hdisj : o₁ + len ≤ o₂ ∨ o₂ + len ≤ o₁)
    (B : LocalObs d len) :
    embedTwoWindowsRing o₁ h₁ o₂ h₂ (tensorTwoCopy 1 B) =
      embedSubinterval o₂ h₂ B := by
  classical
  have hswap :
      embedTwoWindowsRing o₁ h₁ o₂ h₂ (tensorTwoCopy 1 B) =
        embedTwoWindowsRing o₂ h₂ o₁ h₁ (tensorTwoCopy B 1) := by
    ext σ υ
    let f₁ : (Fin n → Fin d) → (Fin len → Fin d) :=
      fun ζ j => ζ ⟨o₁ + j.val, by have := j.isLt; omega⟩
    let f₂ : (Fin n → Fin d) → (Fin len → Fin d) :=
      fun ζ j => ζ ⟨o₂ + j.val, by have := j.isLt; omega⟩
    let P : Prop :=
      ∀ k : Fin n,
        (k.val < o₁ ∨ o₁ + len ≤ k.val) →
        (k.val < o₂ ∨ o₂ + len ≤ k.val) → σ k = υ k
    let Q : Prop :=
      ∀ k : Fin n,
        (k.val < o₂ ∨ o₂ + len ≤ k.val) →
        (k.val < o₁ ∨ o₁ + len ≤ k.val) → σ k = υ k
    have hcond : P ↔ Q := by
      constructor <;> intro h k hk₁ hk₂ <;> exact h k hk₂ hk₁
    change
      (if P then
        (if f₁ σ = f₁ υ then (1 : ℂ) else 0) * B (f₂ σ) (f₂ υ)
      else 0) =
        (if Q then
          B (f₂ σ) (f₂ υ) * (if f₁ σ = f₁ υ then (1 : ℂ) else 0)
        else 0)
    by_cases hP : P
    · rw [if_pos hP, if_pos (hcond.mp hP)]
      exact mul_comm _ _
    · have hQ : ¬ Q := fun hQ => hP (hcond.mpr hQ)
      rw [if_neg hP, if_neg hQ]
  rw [hswap]
  exact embedTwoWindowsRing_tensorTwoCopy_one_right o₂ h₂ o₁ h₁
    (hdisj.elim Or.inr Or.inl) B

/-- The left marginal evaluates an observable by embedding it into the
first ring window. -/
theorem twoWindowsVectorMarginal_left_eval {d len n : ℕ}
    (o₁ : ℕ) (h₁ : o₁ + len ≤ n)
    (o₂ : ℕ) (h₂ : o₂ + len ≤ n)
    (hdisj : o₁ + len ≤ o₂ ∨ o₂ + len ≤ o₁)
    (ψ : (Fin n → Fin d) → ℂ) (A : LocalObs d len) :
    densityEval
        (twoCopyLeftMarginal (twoWindowsVectorMarginal o₁ h₁ o₂ h₂ ψ)) A =
      star ψ ⬝ᵥ (embedSubinterval o₁ h₁ A *ᵥ ψ) := by
  rw [← twoCopyEval_tensorTwoCopy_one_right,
    twoCopyEval_twoWindowsVectorMarginal,
    embedTwoWindowsRing_tensorTwoCopy_one_right o₁ h₁ o₂ h₂ hdisj A]

/-- The right marginal evaluates an observable by embedding it into the
second ring window. -/
theorem twoWindowsVectorMarginal_right_eval {d len n : ℕ}
    (o₁ : ℕ) (h₁ : o₁ + len ≤ n)
    (o₂ : ℕ) (h₂ : o₂ + len ≤ n)
    (hdisj : o₁ + len ≤ o₂ ∨ o₂ + len ≤ o₁)
    (ψ : (Fin n → Fin d) → ℂ) (A : LocalObs d len) :
    densityEval
        (twoCopyRightMarginal (twoWindowsVectorMarginal o₁ h₁ o₂ h₂ ψ)) A =
      star ψ ⬝ᵥ (embedSubinterval o₂ h₂ A *ᵥ ψ) := by
  rw [← twoCopyEval_tensorTwoCopy_one_left,
    twoCopyEval_twoWindowsVectorMarginal,
    embedTwoWindowsRing_tensorTwoCopy_one_left o₁ h₁ o₂ h₂ hdisj A]

/-- Centering an observable in two disjoint larger windows agrees with
embedding it directly into the corresponding smaller ring windows. -/
theorem embedTwoWindowsRing_embedTwoWindow {d m K n : ℕ}
    (hKm : K ≤ m)
    (a : ℕ) (ha : a + (m + (2 * m + 1) + m) ≤ n)
    (b : ℕ) (hb : b + (m + (2 * m + 1) + m) ≤ n)
    (hsep : a + (m + (2 * m + 1) + m) ≤ b)
    (Y : TwoCopyObs d (2 * K + 1)) :
    embedTwoWindowsRing a ha b hb (embedTwoWindow hKm Y) =
      embedTwoWindowsRing
        (a + (2 * m - K)) (by omega)
        (b + (2 * m - K)) (by omega) Y := by
  classical
  ext σ υ
  let L : ℕ := m + (2 * m + 1) + m
  let pad : ℕ := 2 * m - K
  have haL : a + L ≤ n := ha
  have hbL : b + L ≤ n := hb
  have hsepL : a + L ≤ b := hsep
  have hpad : pad + (2 * K + 1) ≤ L := by
    dsimp only [pad, L]
    omega
  let P : Prop :=
    ∀ k : Fin n,
      (k.val < a ∨ a + L ≤ k.val) →
      (k.val < b ∨ b + L ≤ k.val) →
      σ k = υ k
  let Q : Prop :=
    ∀ j : Fin L,
      (j.val < pad ∨ pad + (2 * K + 1) ≤ j.val) →
      σ ⟨a + j.val, by have := j.isLt; omega⟩ =
          υ ⟨a + j.val, by have := j.isLt; omega⟩ ∧
        σ ⟨b + j.val, by have := j.isLt; omega⟩ =
          υ ⟨b + j.val, by have := j.isLt; omega⟩
  let R : Prop :=
    ∀ k : Fin n,
      (k.val < a + pad ∨ a + pad + (2 * K + 1) ≤ k.val) →
      (k.val < b + pad ∨ b + pad + (2 * K + 1) ≤ k.val) →
      σ k = υ k
  have hcond : R ↔ P ∧ Q := by
    constructor
    · intro hR
      constructor
      · intro k hka hkb
        exact hR k (by omega) (by omega)
      · intro j hj
        constructor
        · apply hR ⟨a + j.val, by have := j.isLt; omega⟩
          · change
              a + j.val < a + pad ∨
                a + pad + (2 * K + 1) ≤ a + j.val
            omega
          · change
              a + j.val < b + pad ∨
                b + pad + (2 * K + 1) ≤ a + j.val
            have := j.isLt
            omega
        · apply hR ⟨b + j.val, by have := j.isLt; omega⟩
          · change
              b + j.val < a + pad ∨
                a + pad + (2 * K + 1) ≤ b + j.val
            have := j.isLt
            omega
          · change
              b + j.val < b + pad ∨
                b + pad + (2 * K + 1) ≤ b + j.val
            omega
    · rintro ⟨hP, hQ⟩
      intro k hka hkb
      by_cases hkA : a ≤ k.val ∧ k.val < a + L
      · let j : Fin L := ⟨k.val - a, by omega⟩
        have hj : j.val < pad ∨ pad + (2 * K + 1) ≤ j.val := by
          dsimp only [j]
          omega
        have hjk :
            (⟨a + j.val, by have := j.isLt; omega⟩ : Fin n) = k := by
          apply Fin.ext
          dsimp only [j]
          omega
        simpa only [hjk] using (hQ j hj).1
      · by_cases hkB : b ≤ k.val ∧ k.val < b + L
        · let j : Fin L := ⟨k.val - b, by omega⟩
          have hj : j.val < pad ∨ pad + (2 * K + 1) ≤ j.val := by
            dsimp only [j]
            omega
          have hjk :
              (⟨b + j.val, by have := j.isLt; omega⟩ : Fin n) = k := by
            apply Fin.ext
            dsimp only [j]
            omega
          simpa only [hjk] using (hQ j hj).2
        · exact hP k (by omega) (by omega)
  change
    (if P then (if Q then _ else 0) else 0) =
      (if R then _ else 0)
  by_cases hP : P
  · by_cases hQ : Q
    · have hR : R := hcond.mpr ⟨hP, hQ⟩
      rw [if_pos hP, if_pos hQ, if_pos hR]
      simp only [Nat.add_assoc]
    · have hR : ¬ R := fun hR => hQ (hcond.mp hR).2
      rw [if_pos hP, if_neg hQ, if_neg hR]
  · have hR : ¬ R := fun hR => hP (hcond.mp hR).1
    rw [if_neg hP, if_neg hR]

/-- The commutator in the large window is the commutator in the smallest window, embedded. -/
theorem commOnI_eq_embed (spec : SpinChainSpec) (m : ℕ) (hrm : spec.r ≤ m) (X : LocalObs spec.d (2 * m + 1)) :
    commOnI spec.d spec.r m spec.hr hrm spec.p X =
      embedSubinterval (m - (spec.r - 1)) (by have := spec.hr; omega) (localCommutator spec (2 * m + 1) X) := by
  have hr := spec.hr
  have hX : shiftEmbed m (2 * m + 1) m X = embedSubinterval (m - (spec.r - 1))
      (by omega : m - (spec.r - 1) + ((spec.r - 1) + (2 * m + 1) + (spec.r - 1)) ≤ m + (2 * m + 1) + m)
        (shiftEmbed (spec.r - 1) (2 * m + 1) (spec.r - 1) X) := by
    rw [shiftEmbed_eq_embedSubinterval, shiftEmbed_eq_embedSubinterval, embedSubinterval_comp]
    exact embedSubinterval_congr (by omega) _ _ X
  have hH : meetingHamOnI spec.d spec.r m spec.hr hrm spec.p = embedSubinterval (m - (spec.r - 1))
      (by omega : m - (spec.r - 1) + ((spec.r - 1) + (2 * m + 1) + (spec.r - 1)) ≤ m + (2 * m + 1) + m)
        (meetingHam spec (2 * m + 1)) := by
    unfold meetingHamOnI meetingHam
    rw [embedSubinterval_sum]
    refine Fintype.sum_equiv (finCongr (by omega)) _ _ fun j => ?_
    rw [embedSubinterval_comp]
    exact embedSubinterval_congr (by simp) _ _ spec.p
  unfold commOnI localCommutator
  dsimp only
  rw [hX, hH, embedSubinterval_sub, embedSubinterval_mul, embedSubinterval_mul]

/-- The local excitation energy of a ring ground vector is real and nonnegative on every window on which the commutator with the
Hamiltonian of the ring is the local commutator. -/
theorem window_ground_variational_of_commutator (spec : SpinChainSpec)
    (m : ℕ) (hrm : spec.r ≤ m)
    (n : ℕ) (hn : 1 ≤ n)
    (off : ℕ) (hoff : off + (m + (2 * m + 1) + m) ≤ n)
    (g : OnSiteSymmetry spec) (ψ : (Fin n → Fin spec.d) → ℂ)
    (heig :
      ringHamiltonian spec n (Nat.lt_of_lt_of_le Nat.zero_lt_one hn) g *ᵥ ψ =
        (ringGroundEnergy spec n hn g : ℂ) • ψ)
    (X : LocalObs spec.d (2 * m + 1))
    (hcomm : embedSubinterval off hoff (commOnI spec.d spec.r m spec.hr hrm spec.p X) =
      ringHamiltonian spec n (Nat.lt_of_lt_of_le Nat.zero_lt_one hn) g * embedSubinterval off hoff (shiftEmbed m (2 * m + 1) m X) -
        embedSubinterval off hoff (shiftEmbed m (2 * m + 1) m X) * ringHamiltonian spec n (Nat.lt_of_lt_of_le Nat.zero_lt_one hn) g) :
    let Xe := shiftEmbed m (2 * m + 1) m X
    let E := star ψ ⬝ᵥ
      (embedSubinterval off hoff
        (Xeᴴ * commOnI spec.d spec.r m spec.hr hrm spec.p X) *ᵥ ψ)
    E.im = 0 ∧ 0 ≤ E.re := by
  intro Xe E
  set H := ringHamiltonian spec n (Nat.lt_of_lt_of_le Nat.zero_lt_one hn) g with hH
  set XR : LocalObs spec.d n := embedSubinterval off hoff (shiftEmbed m (2 * m + 1) m X) with hXR
  have hstar : embedSubinterval off hoff Xeᴴ = XRᴴ := by
    rw [hXR, embedSubinterval_eq_embedRingWindow, embedSubinterval_eq_embedRingWindow, embedRingWindow_conjTranspose]
  set v := XR *ᵥ ψ with hv
  have hE : E = star v ⬝ᵥ (H *ᵥ v) - (ringGroundEnergy spec n hn g : ℂ) * (star v ⬝ᵥ v) := by
    change star ψ ⬝ᵥ (embedSubinterval off hoff (Xeᴴ * commOnI spec.d spec.r m spec.hr hrm spec.p X) *ᵥ ψ) = _
    rw [embedSubinterval_mul, hstar, hcomm, ← Matrix.mulVec_mulVec, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec, heig, Matrix.mulVec_smul, Matrix.dotProduct_mulVec, ← Matrix.star_mulVec, ← hv,
      dotProduct_sub, dotProduct_smul, smul_eq_mul]
  have hHh : H.IsHermitian := ringHamiltonian_isHermitian spec n _ g
  have him1 : (star v ⬝ᵥ (H *ᵥ v)).im = 0 := hHh.im_star_dotProduct_mulVec_self v
  have him2 : (star v ⬝ᵥ v).im = 0 := (Complex.nonneg_iff.mp (dotProduct_star_self_nonneg v)).2.symm
  rw [hE]
  constructor
  · rw [Complex.sub_im, him1, Complex.im_ofReal_mul, him2, mul_zero, sub_zero]
  · rw [Complex.sub_re, Complex.re_ofReal_mul]
    exact sub_nonneg.mpr (ringGroundEnergy_mul_le spec n hn g v)

/-- The local excitation energy of a ring ground vector is real and
nonnegative on a window separated from the twist. -/
theorem interior_window_ground_variational (spec : SpinChainSpec)
    (m : ℕ) (hrm : spec.r ≤ m)
    (n : ℕ) (hn : 1 ≤ n)
    (off : ℕ) (hoff : off + (m + (2 * m + 1) + m) ≤ n)
    (hleft : spec.r ≤ off)
    (hright : off + (m + (2 * m + 1) + m) + spec.r ≤ n)
    (g : OnSiteSymmetry spec) (ψ : (Fin n → Fin spec.d) → ℂ)
    (heig :
      ringHamiltonian spec n (Nat.lt_of_lt_of_le Nat.zero_lt_one hn) g *ᵥ ψ =
        (ringGroundEnergy spec n hn g : ℂ) • ψ)
    (X : LocalObs spec.d (2 * m + 1)) :
    let Xe := shiftEmbed m (2 * m + 1) m X
    let E := star ψ ⬝ᵥ
      (embedSubinterval off hoff
        (Xeᴴ * commOnI spec.d spec.r m spec.hr hrm spec.p X) *ᵥ ψ)
    E.im = 0 ∧ 0 ≤ E.re := by
  have hr := spec.hr
  refine window_ground_variational_of_commutator spec m hrm n hn off hoff g ψ heig X ?_
  have hbound : off + (m - (spec.r - 1)) + ((spec.r - 1) + (2 * m + 1) + (spec.r - 1)) ≤ n := by omega
  have hXe : embedSubinterval off hoff (shiftEmbed m (2 * m + 1) m X) =
      embedSubinterval (off + (m - (spec.r - 1))) hbound (shiftEmbed (spec.r - 1) (2 * m + 1) (spec.r - 1) X) := by
    rw [shiftEmbed_eq_embedSubinterval, shiftEmbed_eq_embedSubinterval, embedSubinterval_comp, embedSubinterval_comp]
    exact embedSubinterval_congr (by omega) _ _ X
  rw [hXe, commOnI_eq_embed, embedSubinterval_comp, embedSubinterval_eq_embedRingWindow, embedSubinterval_eq_embedRingWindow]
  exact (embedRingWindow_localCommutator spec (2 * m + 1) (off + (m - (spec.r - 1))) n _ (by omega) (by omega) g X).symm

/-- The two marginals on disjoint interior windows of a ring ground vector
satisfy the local ground-state variational condition. -/
theorem twoWindowsVectorMarginal_satisfiesEq14 (spec : SpinChainSpec)
    (m : ℕ) (hrm : spec.r ≤ m)
    (n : ℕ) (hn : 1 ≤ n)
    (a : ℕ) (ha : a + (m + (2 * m + 1) + m) ≤ n)
    (b : ℕ) (hb : b + (m + (2 * m + 1) + m) ≤ n)
    (hleft : spec.r ≤ a)
    (hsep : a + (m + (2 * m + 1) + m) ≤ b)
    (hright : b + (m + (2 * m + 1) + m) + spec.r ≤ n)
    (g : OnSiteSymmetry spec) (ψ : (Fin n → Fin spec.d) → ℂ)
    (heig :
      ringHamiltonian spec n (Nat.lt_of_lt_of_le Nat.zero_lt_one hn) g *ᵥ ψ =
        (ringGroundEnergy spec n hn g : ℂ) • ψ) :
    SatisfiesEq14 spec.d spec.r m spec.hr hrm spec.p
        (twoCopyLeftMarginal (twoWindowsVectorMarginal a ha b hb ψ)) 0 ∧
      SatisfiesEq14 spec.d spec.r m spec.hr hrm spec.p
        (twoCopyRightMarginal (twoWindowsVectorMarginal a ha b hb ψ)) 0 := by
  constructor
  · intro X
    dsimp only
    simpa only [zero_mul,
      twoWindowsVectorMarginal_left_eval a ha b hb (Or.inl hsep) ψ] using
      interior_window_ground_variational spec m hrm n hn a ha hleft
        (by omega) g ψ heig X
  · intro X
    dsimp only
    simpa only [zero_mul,
      twoWindowsVectorMarginal_right_eval a ha b hb (Or.inl hsep) ψ] using
      interior_window_ground_variational spec m hrm n hn b hb
        (by omega) hright g ψ heig X

/-- On disjoint interior windows, the joint marginal of a normalized ring
ground vector is a density matrix whose marginals satisfy the local
ground-state variational condition. -/
theorem twoWindowsVectorMarginal_admissible (spec : SpinChainSpec)
    (m : ℕ) (hrm : spec.r ≤ m)
    (n : ℕ) (hn : 1 ≤ n)
    (a : ℕ) (ha : a + (m + (2 * m + 1) + m) ≤ n)
    (b : ℕ) (hb : b + (m + (2 * m + 1) + m) ≤ n)
    (hleft : spec.r ≤ a)
    (hsep : a + (m + (2 * m + 1) + m) ≤ b)
    (hright : b + (m + (2 * m + 1) + m) + spec.r ≤ n)
    (g : OnSiteSymmetry spec) (ψ : (Fin n → Fin spec.d) → ℂ)
    (hnorm : star ψ ⬝ᵥ ψ = 1)
    (heig :
      ringHamiltonian spec n (Nat.lt_of_lt_of_le Nat.zero_lt_one hn) g *ᵥ ψ =
        (ringGroundEnergy spec n hn g : ℂ) • ψ) :
    AdmissibleEta spec.d spec.r m spec.hr hrm spec.p
      (twoWindowsVectorMarginal a ha b hb ψ) := by
  refine ⟨twoWindowsVectorMarginal_isDensityMatrix a ha b hb ψ hnorm, ?_⟩
  exact twoWindowsVectorMarginal_satisfiesEq14 spec m hrm n hn
    a ha b hb hleft hsep hright g ψ heig

/-- The joint marginal on two enlarged interior windows of a normalized ring
ground vector is admissible, and its centered restriction reproduces the
expectations on the original windows. -/
theorem ring_ground_admissible (spec : SpinChainSpec)
    (m K : ℕ) (hrm : spec.r ≤ m) (hKm : K ≤ m)
    (n : ℕ) (hn : 1 ≤ n)
    (o₁ : ℕ) (h₁ : o₁ + (2 * K + 1) ≤ n)
    (o₂ : ℕ) (h₂ : o₂ + (2 * K + 1) ≤ n)
    (hleft : 4 * m + 2 * spec.r + 1 ≤ o₁)
    (hsep : o₁ + (2 * K + 1) + (4 * m + 2 * spec.r + 1) ≤ o₂)
    (hright : o₂ + (2 * K + 1) + (4 * m + 2 * spec.r + 1) ≤ n)
    (g : OnSiteSymmetry spec) (ψ : (Fin n → Fin spec.d) → ℂ)
    (hnorm : star ψ ⬝ᵥ ψ = 1)
    (heig :
      ringHamiltonian spec n (Nat.lt_of_lt_of_le Nat.zero_lt_one hn) g *ᵥ ψ =
        (ringGroundEnergy spec n hn g : ℂ) • ψ) :
    ∃ η : TwoCopyObs spec.d (m + (2 * m + 1) + m),
      AdmissibleEta spec.d spec.r m spec.hr hrm spec.p η ∧
      ∀ Y : TwoCopyObs spec.d (2 * K + 1),
        twoCopyEval (restrictTwoCopy (2 * m - K) (by omega) η) Y =
          star ψ ⬝ᵥ (embedTwoWindowsRing o₁ h₁ o₂ h₂ Y *ᵥ ψ) := by
  classical
  obtain ⟨hleft', hsep', hright', hcenter₁, hcenter₂⟩ :=
    enlarged_windows_geometry spec.r m K n o₁ o₂ hKm hleft hsep hright
  let a : ℕ := o₁ + K - 2 * m
  let b : ℕ := o₂ + K - 2 * m
  have ha : a + (m + (2 * m + 1) + m) ≤ n := by
    dsimp only [a]
    omega
  have hb : b + (m + (2 * m + 1) + m) ≤ n := by
    dsimp only [b]
    omega
  refine ⟨twoWindowsVectorMarginal a ha b hb ψ,
    twoWindowsVectorMarginal_admissible spec m hrm n hn
      a ha b hb hleft' hsep' hright' g ψ hnorm heig, ?_⟩
  intro Y
  have hemb :
      embedTwoWindowsRing a ha b hb (embedTwoWindow hKm Y) =
        embedTwoWindowsRing o₁ h₁ o₂ h₂ Y := by
    have hca : a + (2 * m - K) = o₁ := hcenter₁
    have hcb : b + (2 * m - K) = o₂ := hcenter₂
    exact
      (embedTwoWindowsRing_embedTwoWindow hKm a ha b hb hsep' Y).trans
        (embedTwoWindowsRing_congr hca hcb
          (by omega) h₁ (by omega) h₂ Y)
  rw [twoCopyEval_restrictTwoCopy,
    ← embedTwoWindow_eq_embedTwoCopySub hKm Y,
    twoCopyEval_twoWindowsVectorMarginal, hemb]

end Twowindows

/-- A ground vector of a long ring looks like `ω ⊗ ω` in every pair of windows that are far from each other and from the twist. -/
theorem ground_two_windows (spec : SpinChainSpec) (ω : InfiniteLineState spec.d) (hω : IsGroundState spec ω)
    (huniq : HasUniqueGroundState spec) (hpure : IsPureLineState ω) (K : ℕ) (τ : ℝ) (hτ : 0 < τ) :
    ∃ M : ℕ, ∀ (n : ℕ) (hn : 1 ≤ n) (o₁ : ℕ) (h₁ : o₁ + (2 * K + 1) ≤ n) (o₂ : ℕ) (h₂ : o₂ + (2 * K + 1) ≤ n),
      M ≤ o₁ → o₁ + (2 * K + 1) + M ≤ o₂ → o₂ + (2 * K + 1) + M ≤ n →
      ∀ (g : OnSiteSymmetry spec) (ψ : (Fin n → Fin spec.d) → ℂ), star ψ ⬝ᵥ ψ = 1 →
        ringHamiltonian spec n (Nat.lt_of_lt_of_le Nat.zero_lt_one hn) g *ᵥ ψ = (ringGroundEnergy spec n hn g : ℂ) • ψ →
        ∀ Y : TwoCopyObs spec.d (2 * K + 1),
          ‖star ψ ⬝ᵥ (embedTwoWindowsRing o₁ h₁ o₂ h₂ Y *ᵥ ψ) - twoCopyEval (prodDensity ω K) Y‖ ≤ τ * entrySum Y := by
  obtain ⟨m₀, hm₀⟩ :=
    Twowindows.admissible_uniform spec ω hω huniq hpure K τ hτ
  let m : ℕ := m₀ + spec.r + K + 1
  have hrm : spec.r ≤ m := by
    dsimp [m]
    omega
  have hKm : K ≤ m := by
    dsimp [m]
    omega
  have hm₀m : m₀ ≤ m := by
    dsimp [m]
    omega
  refine ⟨4 * m + 2 * spec.r + 1, ?_⟩
  intro n hn o₁ h₁ o₂ h₂ hleft hsep hright g ψ hnorm heig Y
  obtain ⟨η, hη, heval⟩ :=
    Twowindows.ring_ground_admissible spec m K hrm hKm n hn
      o₁ h₁ o₂ h₂ hleft hsep hright g ψ hnorm heig
  rw [← heval Y]
  exact hm₀ m hrm hKm hm₀m η hη Y

end UniqueGroundState1DSpectralGap
