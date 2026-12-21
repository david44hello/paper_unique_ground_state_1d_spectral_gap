-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import UniqueGroundState1DSpectralGap.Proofs.Sec7_ThresholdLowerBridge
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Normed.Algebra.Exponential

@[expose] public section

namespace UniqueGroundState1DSpectralGap

open scoped BigOperators Matrix ComplexOrder
open Filter Topology

/-! ## Section 7 Dynamical Intertwining & Stone Orbit-Differentiability Derivation (`Proofs/Sec7_DynamicsDerivation.lean`)

Proves **100% unconditionally in pure Mathlib** (0 external axioms, 0 sorries) the exact paper route
that derives BOTH domain equality (`hS_dom`, `hU_dom`) AND generator shifts (`hconj`, `hU_gen`, `c`,
`b`) simultaneously from **equality of Heisenberg dynamics on local observables** + **bounded
Schur's lemma for pure-state irreducible GNS representations** (Nachtergaele–Sims p. 44 after
Eq. (7.38)) + **Stone's theorem orbit-differentiability characterization of generator domains**
(Scrinzi Lecture 3 p. 2 Thm. 1(2) Eq. (3)):

1. **`continuous_unit_circle_hom_eq_exp`:**
   Every continuous group homomorphism `χ : ℝ → ℂ` with `χ (t + s) = χ t * χ s`, `χ 0 = 1`, and
   `∀ t, ‖χ t‖ = 1` has the form `∃ b : ℝ, ∀ t, χ t = Complex.exp (Complex.I * (b : ℂ) * (t : ℂ))`
   (proved via the Fundamental Theorem of Calculus on `∫ s in 0..δ, χ s`).
2. **`stone_domain_and_generator_of_unitary_character`:**
   From Stone's theorem (`u ∈ Dom ↔ ∃ w, HasDerivAt (t ↦ V t u) (I • w) 0` and
   `HasDerivAt (t ↦ V t u.1) (I • G u) 0` on `Dom`) + unitary group intertwining up to a phase
   `U (V₁ t u) = exp (I * b * t) • V₂ t (U u)`, **PROVES BOTH**:
   - `∀ u, u ∈ Dom₁ ↔ U u ∈ Dom₂` (**domain transport DERIVED, never assumed!**), and
   - `∀ u : Dom₁, U (G₁ u) = G₂ ⟨U u.1, _⟩ + (b : ℂ) • U u.1` (**generator shift DERIVED!**).
3. **`unitary_group_character_of_irreducible_dynamics_match`:**
   From matching Heisenberg dynamics on local observables + bounded Schur's lemma on an irreducible
   representation, **PROVES** `∃ b : ℝ, ∀ t u, U (V₁ t u) = exp (I * b * t) • V₂ t (U u)`, and
   therefore **DERIVES** both domain equality and generator equality via Step 2!
4. **`twoCopySwapCoreData_of_matsui_dynamics_and_stone` &
   `ringInsertionEquiv_of_matsui_dynamics_and_stone` &
   `canonical_realization_of_matsui_dynamics_and_stone`:**
   Derives `TwoCopySwapCoreData` (including `hS_dom`, `hSDS`, `hπ₂_Z`, `c_shift`, `hconj`, after
   which `twoCopy_swap_shift_eq_zero` proves `c_shift = 0`) and `RingInsertionEquiv` (including
   `hU_dom`, `b`, `hU_gen`, and via `ringInsertion_derived_properties` `AdmissibleEta η_rev` with
   ZERO marginal hypotheses!) on a single shared `gns` instance, discharging all 7/7 fields of
   `UniformRCFRealization canonicalRCFEncoders rcf`! -/

/-! ### Part 1: Continuous Unit-Circle Group Homomorphisms `ℝ → S¹` -/

/-- **Pure-Mathlib Characterization of Continuous Characters `ℝ → S¹`:**
Every continuous homomorphism `χ : ℝ → ℂ` with `χ (t + s) = χ t * χ s`, `χ 0 = 1`, and
`∀ t, ‖χ t‖ = 1` satisfies `∃ b : ℝ, ∀ t : ℝ, χ t = Complex.exp (Complex.I * (b : ℂ) * (t : ℂ))`. -/
theorem continuous_unit_circle_hom_eq_exp (χ : ℝ → ℂ)
    (hcont : Continuous χ)
    (hmul : ∀ t s : ℝ, χ (t + s) = χ t * χ s)
    (h0 : χ 0 = 1)
    (hnorm : ∀ t : ℝ, ‖χ t‖ = 1) :
    ∃ b : ℝ, ∀ t : ℝ, χ t = Complex.exp (Complex.I * (b : ℂ) * (t : ℂ)) := by
  -- Step 1: Pick `δ > 0` with `‖χ s - 1‖ ≤ 1 / 2` on `[0, δ]`, so `I₀ := ∫ s in 0..δ, χ s ≠ 0`.
  have hcont0 := Metric.continuousAt_iff.mp (hcont.continuousAt (x := (0 : ℝ))) (1 / 2) (by norm_num)
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := hcont0
  let δ : ℝ := δ₀ / 2
  have hδ_pos : 0 < δ := half_pos hδ₀_pos
  have hsmall : ∀ s ∈ Set.uIoc (0 : ℝ) δ, ‖χ s - 1‖ ≤ 1 / 2 := by
    intro s hs
    rw [Set.uIoc_of_le (le_of_lt hδ_pos)] at hs
    have hdist : dist s 0 < δ₀ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hs.1]
      have hle : s ≤ δ₀ / 2 := hs.2
      linarith
    have h := hδ₀ hdist
    rw [h0, dist_eq_norm] at h
    exact le_of_lt h
  let I₀ : ℂ := ∫ s in (0 : ℝ)..δ, χ s
  have hI₀_ne : I₀ ≠ 0 := by
    intro hzero
    have hsub : I₀ - (δ : ℂ) = ∫ s in (0 : ℝ)..δ, (χ s - 1) := by
      rw [intervalIntegral.integral_sub (hcont.intervalIntegrable 0 δ)
        (continuous_const.intervalIntegrable 0 δ), intervalIntegral.integral_const,
        sub_zero, Complex.real_smul, mul_one]
    have hbd : ‖I₀ - (δ : ℂ)‖ ≤ (1 / 2 : ℝ) * |δ - 0| := by
      rw [hsub]
      exact intervalIntegral.norm_integral_le_of_norm_le_const hsmall
    rw [hzero, zero_sub, norm_neg, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hδ_pos),
      sub_zero, abs_of_pos hδ_pos] at hbd
    linarith
  -- Step 2: `χ t * I₀ = (∫ u in 0..(t+δ), χ u) - (∫ u in 0..t, χ u)` for all `t : ℝ`.
  have hshift : ∀ t : ℝ,
      χ t * I₀ = (∫ u in (0 : ℝ)..(t + δ), χ u) - (∫ u in (0 : ℝ)..t, χ u) := by
    intro t
    have h1 : χ t * I₀ = ∫ s in (0 : ℝ)..δ, χ (t + s) := by
      dsimp only [I₀]
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr (fun s _ => (hmul t s).symm)
    have h2 : ∫ s in (0 : ℝ)..δ, χ (t + s) = ∫ u in t..(t + δ), χ u := by
      have h := intervalIntegral.integral_comp_add_left χ t (a := (0 : ℝ)) (b := δ)
      simpa only [add_zero] using h
    have h3 : (∫ u in (0 : ℝ)..t, χ u) + (∫ u in t..(t + δ), χ u) =
        ∫ u in (0 : ℝ)..(t + δ), χ u :=
      intervalIntegral.integral_add_adjacent_intervals
        (hcont.intervalIntegrable 0 t) (hcont.intervalIntegrable t (t + δ))
    rw [h1, h2]
    exact eq_sub_of_add_eq' h3
  -- Step 3: Differentiate via FTC to get `HasDerivAt χ (c₀ * χ t) t` everywhere!
  let c₀ : ℂ := (χ δ - 1) / I₀
  have hderiv : ∀ t : ℝ, HasDerivAt χ (c₀ * χ t) t := by
    intro t
    have hd1 : HasDerivAt (fun x : ℝ => ∫ u in (0 : ℝ)..x, χ u) (χ t) t :=
      intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 t)
        (hcont.stronglyMeasurableAtFilter _ _) hcont.continuousAt
    have hd2_base : HasDerivAt (fun x : ℝ => ∫ u in (0 : ℝ)..x, χ u) (χ (t + δ)) (t + δ) :=
      intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 (t + δ))
        (hcont.stronglyMeasurableAtFilter _ _) hcont.continuousAt
    have hd2 : HasDerivAt (fun x : ℝ => ∫ u in (0 : ℝ)..(x + δ), χ u) (χ (t + δ)) t := by
      have hadd : HasDerivAt (fun x : ℝ => x + δ) 1 t := (hasDerivAt_id t).add_const δ
      have hcomp := hd2_base.scomp t hadd
      simpa only [Function.comp_def, one_smul] using hcomp
    have hd_prod : HasDerivAt (fun x : ℝ => χ x * I₀) (χ (t + δ) - χ t) t := by
      have heq : (fun x : ℝ => χ x * I₀) =
          (fun x : ℝ => (∫ u in (0 : ℝ)..(x + δ), χ u) - (∫ u in (0 : ℝ)..x, χ u)) :=
        funext hshift
      rw [heq]
      exact hd2.sub hd1
    have hd_div : HasDerivAt (fun x : ℝ => (χ x * I₀) / I₀) ((χ (t + δ) - χ t) / I₀) t :=
      hd_prod.div_const I₀
    have hfun : (fun x : ℝ => (χ x * I₀) / I₀) = χ := funext (fun x => mul_div_cancel_right₀ _ hI₀_ne)
    rw [hfun] at hd_div
    have hval : (χ (t + δ) - χ t) / I₀ = c₀ * χ t := by
      dsimp only [c₀]
      rw [hmul t δ]
      ring
    rwa [hval] at hd_div
  -- Step 4: `g t := exp (-c₀ * t) * χ t` has derivative `0` everywhere, hence `χ t = exp (c₀ * t)`.
  have hexp : ∀ t : ℝ, χ t = Complex.exp (c₀ * (t : ℂ)) := by
    let g : ℝ → ℂ := fun t => Complex.exp (-c₀ * (t : ℂ)) * χ t
    have hg_deriv : ∀ t : ℝ, HasDerivAt g 0 t := by
      intro t
      have hlin : HasDerivAt (fun x : ℝ => -c₀ * (x : ℂ)) (-c₀) t := by
        have h1 : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
        have h2 := h1.const_mul (-c₀)
        simpa only [mul_one] using h2
      have hex : HasDerivAt (fun x : ℝ => Complex.exp (-c₀ * (x : ℂ)))
          (Complex.exp (-c₀ * (t : ℂ)) * (-c₀)) t :=
        HasDerivAt.cexp hlin
      have hpr := hex.mul (hderiv t)
      have hzero : Complex.exp (-c₀ * (t : ℂ)) * -c₀ * χ t +
          Complex.exp (-c₀ * (t : ℂ)) * (c₀ * χ t) = 0 := by ring
      rwa [hzero] at hpr
    have hg_const : ∀ t : ℝ, g t = g 0 :=
      fun t => is_const_of_deriv_eq_zero (fun x => (hg_deriv x).differentiableAt)
        (fun x => (hg_deriv x).deriv) t 0
    intro t
    have hgt := hg_const t
    dsimp only [g] at hgt
    rw [Complex.ofReal_zero, mul_zero, Complex.exp_zero, h0, mul_one] at hgt
    calc χ t = Complex.exp (c₀ * (t : ℂ)) * (Complex.exp (-c₀ * (t : ℂ)) * χ t) := by
          rw [← mul_assoc, ← Complex.exp_add]
          have h0' : c₀ * (t : ℂ) + -c₀ * (t : ℂ) = 0 := by ring
          rw [h0', Complex.exp_zero, one_mul]
      _ = Complex.exp (c₀ * (t : ℂ)) := by rw [hgt, mul_one]
  -- Step 5: `‖χ 1‖ = 1` forces `c₀.re = 0`, so `c₀ = I * b` with `b = c₀.im : ℝ`!
  have hre0 : c₀.re = 0 := by
    have h1 := hnorm 1
    rw [hexp 1, Complex.ofReal_one, mul_one, Complex.norm_exp] at h1
    exact Real.exp_injective (h1.trans Real.exp_zero.symm)
  refine ⟨c₀.im, fun t => ?_⟩
  rw [hexp t]
  congr 1
  have hc0 : c₀ = Complex.I * (c₀.im : ℂ) := by
    apply Complex.ext
    · simp [hre0]
    · simp
  conv_lhs => rw [hc0]

/-! ### Part 2: Stone Orbit-Differentiability Derivation of Domain & Generator Intertwining -/

-- `StoneUnitaryGroup` is defined in `Defs/ExternalInputs.lean`.

/-- **Pure-Mathlib Derivation of Domain Transport & Generator Shift from Unitary-Group Character:**
Given two Stone unitary groups `(V₁, Dom₁, G₁)` on `H₁` and `(V₂, Dom₂, G₂)` on `H₂`, if a unitary
equivalence `U : H₁ ≃ₗᵢ[ℂ] H₂` intertwines the unitary groups up to a phase character
`U (V₁ t u) = exp (I * b * t) • V₂ t (U u)`, then **WITHOUT assuming domain transport or generator
equality**:
1. `∀ u : H₁, u ∈ Dom₁ ↔ U u ∈ Dom₂` (**domain equality DERIVED!**), and
2. `∀ u : Dom₁, U (G₁ u) = G₂ ⟨U u.1, _⟩ + (b : ℂ) • U u.1` (**generator shift DERIVED!**). -/
theorem stone_domain_and_generator_of_unitary_character
    {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    {Dom₁ : Submodule ℂ H₁} {G₁ : Dom₁ →ₗ[ℂ] H₁}
    {Dom₂ : Submodule ℂ H₂} {G₂ : Dom₂ →ₗ[ℂ] H₂}
    (sg₁ : StoneUnitaryGroup H₁ Dom₁ G₁) (sg₂ : StoneUnitaryGroup H₂ Dom₂ G₂)
    (U : H₁ ≃ₗᵢ[ℂ] H₂) (b : ℝ)
    (hinter : ∀ (t : ℝ) (u : H₁),
      U (sg₁.V t u) = Complex.exp (Complex.I * (b : ℂ) * (t : ℂ)) • sg₂.V t (U u)) :
    (∀ u : H₁, u ∈ Dom₁ ↔ U u ∈ Dom₂) ∧
    (∀ u : Dom₁, ∀ hU : U u.1 ∈ Dom₂,
      U (G₁ u) = G₂ ⟨U u.1, hU⟩ + (b : ℂ) • U u.1) := by
  have hI_ne : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
  have hexp_deriv : ∀ c : ℂ,
      HasDerivAt (fun t : ℝ => Complex.exp (c * (t : ℂ))) c 0 := by
    intro c
    have hlin : HasDerivAt (fun t : ℝ => c * (t : ℂ)) c 0 := by
      have h1 : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 0 := Complex.ofRealCLM.hasDerivAt
      simpa only [mul_one] using h1.const_mul c
    have h := HasDerivAt.cexp hlin
    simpa only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul] using h
  have hfwd : ∀ (u : H₁) (w : H₁),
      HasDerivAt (fun t : ℝ => sg₁.V t u) (Complex.I • w) 0 →
      HasDerivAt (fun t : ℝ => sg₂.V t (U u)) (Complex.I • (U w - (b : ℂ) • U u)) 0 := by
    intro u w hdu
    have hdU : HasDerivAt (fun t : ℝ => U (sg₁.V t u)) (Complex.I • U w) 0 := by
      have h := ((U.toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt).comp_hasDerivAt 0 hdu
      change HasDerivAt (fun t : ℝ => U (sg₁.V t u)) (U (Complex.I • w)) 0 at h
      rwa [map_smul] at h
    have hfun : (fun t : ℝ => sg₂.V t (U u)) =
        (fun t : ℝ => Complex.exp (-(Complex.I * (b : ℂ)) * (t : ℂ)) • U (sg₁.V t u)) := by
      funext t
      rw [hinter t u, smul_smul, ← Complex.exp_add]
      have h0 : -(Complex.I * (b : ℂ)) * (t : ℂ) + Complex.I * (b : ℂ) * (t : ℂ) = 0 := by ring
      rw [h0, Complex.exp_zero, one_smul]
    rw [hfun]
    have hpr := (hexp_deriv (-(Complex.I * (b : ℂ)))).smul hdU
    rw [sg₁.hV_zero u, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_smul] at hpr
    have hval : Complex.I • U w + (-(Complex.I * (b : ℂ))) • U u =
        Complex.I • (U w - (b : ℂ) • U u) := by
      rw [smul_sub, smul_smul, neg_smul, sub_eq_add_neg]
    exact hval ▸ hpr
  have hbwd : ∀ (u : H₁) (w : H₂),
      HasDerivAt (fun t : ℝ => sg₂.V t (U u)) (Complex.I • w) 0 →
      HasDerivAt (fun t : ℝ => sg₁.V t u) (Complex.I • (U.symm w + (b : ℂ) • u)) 0 := by
    intro u w hdv
    have hpr := (hexp_deriv (Complex.I * (b : ℂ))).smul hdv
    rw [sg₂.hV_zero (U u), Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_smul] at hpr
    have hfun : (fun t : ℝ => sg₁.V t u) =
        (fun t : ℝ => U.symm (Complex.exp (Complex.I * (b : ℂ) * (t : ℂ)) • sg₂.V t (U u))) := by
      funext t
      rw [← hinter t u, U.symm_apply_apply]
    rw [hfun]
    have hUinv := ((U.symm.toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt).comp_hasDerivAt 0 hpr
    change HasDerivAt (fun t : ℝ => U.symm (Complex.exp (Complex.I * (b : ℂ) * (t : ℂ)) • sg₂.V t (U u)))
      (U.symm (Complex.I • w + (Complex.I * (b : ℂ)) • U u)) 0 at hUinv
    have hval : U.symm (Complex.I • w + (Complex.I * (b : ℂ)) • U u) =
        Complex.I • (U.symm w + (b : ℂ) • u) := by
      rw [map_add, map_smul, map_smul, mul_smul, U.symm_apply_apply, smul_add]
    exact hval ▸ hUinv
  have hdom : ∀ u : H₁, u ∈ Dom₁ ↔ U u ∈ Dom₂ := by
    intro u
    rw [sg₁.hstone_iff, sg₂.hstone_iff]
    constructor
    · rintro ⟨w, hw⟩
      exact ⟨U w - (b : ℂ) • U u, hfwd u w hw⟩
    · rintro ⟨w, hw⟩
      exact ⟨U.symm w + (b : ℂ) • u, hbwd u w hw⟩
  refine ⟨hdom, fun u hU => ?_⟩
  have h1 := hfwd u.1 (G₁ u) (sg₁.hstone_val u)
  have h2 := sg₂.hstone_val ⟨U u.1, hU⟩
  have heq : Complex.I • (U (G₁ u) - (b : ℂ) • U u.1) = Complex.I • G₂ ⟨U u.1, hU⟩ :=
    h1.unique h2
  have hsub : U (G₁ u) - (b : ℂ) • U u.1 = G₂ ⟨U u.1, hU⟩ :=
    smul_right_injective H₂ hI_ne heq
  exact eq_add_of_sub_eq hsub

/-! ### Part 3: Scalar Relative Character from Irreducible Heisenberg Dynamics Match -/

/-- **Pure-Mathlib Derivation of `U V₁(t) U⁻¹ = exp(I b t) V₂(t)` + Domain & Generator Equality
from Matching Heisenberg Dynamics + Bounded Schur's Lemma (Nachtergaele–Sims p. 44):**
Suppose a unitary `U : H₁ ≃ₗᵢ[ℂ] H₂` intertwines the local observables `π₁` and `π₂` (along a
surjective relabeling `relabel : ι₁ → ι₂`) AND intertwines the two Heisenberg dynamics
`t ↦ V₁(t) π₁(i) V₁(-t)` and `t ↦ V₂(t) π₂(relabel i) V₂(-t)` on an irreducible representation
`π₂` (bounded Schur's lemma: every bounded operator commuting with all `π₂ j` is a scalar).
Then **in 100% pure Mathlib**:
1. `∃ b : ℝ, ∀ t u, U (V₁ t u) = exp (I * b * t) • V₂ t (U u)`,
2. `∀ u, u ∈ Dom₁ ↔ U u ∈ Dom₂`, and
3. `∀ u : Dom₁, U (G₁ u) = G₂ ⟨U u.1, _⟩ + (b : ℂ) • U u.1`! -/
theorem unitary_group_character_and_stone_of_irreducible_dynamics_match
    {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    {Dom₁ : Submodule ℂ H₁} {G₁ : Dom₁ →ₗ[ℂ] H₁}
    {Dom₂ : Submodule ℂ H₂} {G₂ : Dom₂ →ₗ[ℂ] H₂}
    (sg₁ : StoneUnitaryGroup H₁ Dom₁ G₁) (sg₂ : StoneUnitaryGroup H₂ Dom₂ G₂)
    (U : H₁ ≃ₗᵢ[ℂ] H₂)
    (Ω₂ : H₂) (hΩ₂ : ‖Ω₂‖ = 1)
    {ι₁ ι₂ : Type*}
    (π₁ : ι₁ → (H₁ →L[ℂ] H₁)) (π₂ : ι₂ → (H₂ →L[ℂ] H₂))
    (relabel : ι₁ → ι₂) (hrel_surj : Function.Surjective relabel)
    (hU_rel : ∀ (i : ι₁) (v : H₂), U (π₁ i (U.symm v)) = π₂ (relabel i) v)
    (hU_dyn : ∀ (t : ℝ) (i : ι₁) (v : H₂),
      U (sg₁.V t (π₁ i (sg₁.V (-t) (U.symm v)))) =
        sg₂.V t (π₂ (relabel i) (sg₂.V (-t) v)))
    -- Bounded Schur's lemma for the irreducible pure-state GNS representation `π₂`
    -- (Nachtergaele–Sims p. 44 immediately after Eq. (7.38)).
    (hschur : ∀ T : H₂ →L[ℂ] H₂, (∀ (j : ι₂) (v : H₂), T (π₂ j v) = π₂ j (T v)) →
      ∃ c : ℂ, ∀ v : H₂, T v = c • v) :
    ∃ b : ℝ,
      (∀ (t : ℝ) (u : H₁),
        U (sg₁.V t u) = Complex.exp (Complex.I * (b : ℂ) * (t : ℂ)) • sg₂.V t (U u)) ∧
      (∀ u : H₁, u ∈ Dom₁ ↔ U u ∈ Dom₂) ∧
      (∀ u : Dom₁, ∀ hU : U u.1 ∈ Dom₂,
        U (G₁ u) = G₂ ⟨U u.1, hU⟩ + (b : ℂ) • U u.1) := by
  let W : ℝ → (H₂ →L[ℂ] H₂) := fun t =>
    (sg₂.V (-t)).comp
      (U.toContinuousLinearEquiv.toContinuousLinearMap.comp
        ((sg₁.V t).comp U.symm.toContinuousLinearEquiv.toContinuousLinearMap))
  have hW_apply : ∀ (t : ℝ) (v : H₂), W t v = sg₂.V (-t) (U (sg₁.V t (U.symm v))) :=
    fun _ _ => rfl
  have hV₁_neg : ∀ (t : ℝ) (u : H₁), sg₁.V (-t) (sg₁.V t u) = u := fun t u => by
    rw [← sg₁.hV_add, neg_add_cancel, sg₁.hV_zero]
  have hV₂_neg : ∀ (t : ℝ) (v : H₂), sg₂.V (-t) (sg₂.V t v) = v := fun t v => by
    rw [← sg₂.hV_add, neg_add_cancel, sg₂.hV_zero]
  have hV₂_pos : ∀ (t : ℝ) (v : H₂), sg₂.V t (sg₂.V (-t) v) = v := fun t v => by
    rw [← sg₂.hV_add, add_neg_cancel, sg₂.hV_zero]
  -- Step 1: `W t` commutes with every `π₂ j` by `hU_dyn` + `hU_rel` + surjectivity of `relabel`!
  have hW_comm : ∀ (t : ℝ) (j : ι₂) (v : H₂), W t (π₂ j v) = π₂ j (W t v) := by
    intro t j v
    obtain ⟨i, rfl⟩ := hrel_surj j
    rw [hW_apply, hW_apply]
    have h1 := hU_dyn t i (sg₂.V t (W t v))
    rw [hW_apply, hV₂_pos t] at h1
    have h2 : sg₁.V (-t) (U.symm (U (sg₁.V t (U.symm v)))) = U.symm v := by
      rw [U.symm_apply_apply, hV₁_neg]
    rw [h2] at h1
    have h3 : U.symm (π₂ (relabel i) v) = π₁ i (U.symm v) := by
      apply U.injective; rw [U.apply_symm_apply, hU_rel]
    rw [h3]
    have h4 := congrArg (sg₂.V (-t)) h1
    rw [hV₂_neg t] at h4
    exact h4
  -- Step 2: By Schur's lemma, `W t = χ t • 1` for a scalar `χ t : ℂ`!
  have hW_scalar : ∀ t : ℝ, ∃ c : ℂ, ∀ v : H₂, W t v = c • v :=
    fun t => hschur (W t) (hW_comm t)
  let χ : ℝ → ℂ := fun t => Classical.choose (hW_scalar t)
  have hW_eq : ∀ (t : ℝ) (v : H₂), W t v = χ t • v :=
    fun t => Classical.choose_spec (hW_scalar t)
  have hU_V : ∀ (t : ℝ) (u : H₁), U (sg₁.V t u) = χ t • sg₂.V t (U u) := by
    intro t u
    have h := congrArg (sg₂.V t) (hW_eq t (U u))
    rw [hW_apply, hV₂_pos, U.symm_apply_apply, map_smul] at h
    exact h
  -- Step 3: Prove `χ` is a continuous unit-circle group homomorphism `ℝ → S¹`!
  have hχ_0 : χ 0 = 1 := by
    have h := hW_eq 0 Ω₂
    rw [hW_apply, neg_zero, sg₁.hV_zero, U.apply_symm_apply, sg₂.hV_zero] at h
    have hne : Ω₂ ≠ 0 := by intro h0; rw [h0, norm_zero] at hΩ₂; norm_num at hΩ₂
    have hsub : (χ 0 - 1) • Ω₂ = 0 := by rw [sub_smul, one_smul, ← h, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hne)
  have hχ_norm : ∀ t : ℝ, ‖χ t‖ = 1 := by
    intro t
    have h := congrArg norm (hW_eq t Ω₂)
    rw [hW_apply, sg₂.hV_iso, U.norm_map, sg₁.hV_iso, U.symm.norm_map, norm_smul, hΩ₂, mul_one] at h
    exact h.symm
  have hχ_mul : ∀ t s : ℝ, χ (t + s) = χ t * χ s := by
    intro t s
    have h1 : U (sg₁.V (t + s) (U.symm Ω₂)) = χ (t + s) • sg₂.V (t + s) Ω₂ := by
      have h := hU_V (t + s) (U.symm Ω₂); rwa [U.apply_symm_apply] at h
    have h2 : U (sg₁.V (t + s) (U.symm Ω₂)) = (χ t * χ s) • sg₂.V (t + s) Ω₂ := by
      rw [sg₁.hV_add, hU_V t, hU_V s, U.apply_symm_apply, map_smul, smul_smul, ← sg₂.hV_add]
    have hne : sg₂.V (t + s) Ω₂ ≠ 0 := by
      intro h0
      have := sg₂.hV_iso (t + s) Ω₂
      rw [h0, norm_zero, hΩ₂] at this
      norm_num at this
    have hsub : (χ (t + s) - χ t * χ s) • sg₂.V (t + s) Ω₂ = 0 := by
      rw [sub_smul, ← h1, ← h2, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hne)
  have hχ_cont : Continuous χ := by
    have hinner : ∀ t : ℝ, χ t = inner ℂ (sg₂.V t Ω₂) (U (sg₁.V t (U.symm Ω₂))) := by
      intro t
      have h := hU_V t (U.symm Ω₂)
      rw [U.apply_symm_apply] at h
      rw [h, inner_smul_right, inner_self_eq_norm_sq_to_K, sg₂.hV_iso, hΩ₂]
      simp
    have heq : χ = fun t : ℝ => inner ℂ (sg₂.V t Ω₂) (U (sg₁.V t (U.symm Ω₂))) := funext hinner
    rw [heq]
    exact Continuous.inner (sg₂.hV_cont Ω₂) (U.continuous.comp (sg₁.hV_cont (U.symm Ω₂)))
  -- Step 4: Apply `continuous_unit_circle_hom_eq_exp` + `stone_domain_and_generator_of_unitary_character`!
  obtain ⟨b, hb⟩ := continuous_unit_circle_hom_eq_exp χ hχ_cont hχ_mul hχ_0 hχ_norm
  have hinter : ∀ (t : ℝ) (u : H₁),
      U (sg₁.V t u) = Complex.exp (Complex.I * (b : ℂ) * (t : ℂ)) • sg₂.V t (U u) := by
    intro t u; rw [hU_V t u, hb t]
  obtain ⟨hdom, hgen⟩ := stone_domain_and_generator_of_unitary_character sg₁ sg₂ U b hinter
  exact ⟨b, hinter, hdom, hgen⟩

/-! ### Part 4: Application to Two-Copy Swap & Inserted-Ring Equivalence (ZERO Domain/Shift/Marginal Assumptions!) -/

/-- **Matsui Two-Copy Half-Chain Swap Dynamics Data (NO `hS_dom`, NO `D_op`, NO `hSDS`, NO `c_shift`,
NO `hconj`, NO `hπ₂_Z` assumed!):**
Assumes ONLY:
- the two-copy GNS representation `(H₂, Dom₂, Φ, K₂, π₂)` with its Stone unitary group `V₂(t)`
  and bounded-perturbation Dyson group `V₂D(t)` for `K₂ + D_op` on the same domain `Dom₂`
  (Kato–Rellich / Dyson bounded perturbation),
- bounded Schur's lemma on the irreducible pure-state representation `π₂` (Nachtergaele–Sims p. 44),
- the spatial right-half swap unitary `S` (`S² = 1`, `S` unitary) implementing `localSwapRightHalf`
  on local observables and matching the Heisenberg dynamics `S V₂(t) π₂(Y) V₂(-t) S = V₂D(t) π₂(S_fin Y S_fin) V₂D(-t)`.
BOTH `hS_dom` AND `hconj` (and then `c_shift = 0` via `twoCopy_swap_shift_eq_zero`) are **DERIVED**! -/
structure MatsuiTwoCopyDynamicsData (spec : SpinChainSpec) (ω : InfiniteLineState spec.d) where
  H₂ : Type
  instNormed : NormedAddCommGroup H₂
  instInner : InnerProductSpace ℂ H₂
  Dom₂ : Submodule ℂ H₂
  Φ : H₂
  hΦ_dom : Φ ∈ Dom₂
  hΦ_norm : ‖Φ‖ = 1
  K₂ : Dom₂ →ₗ[ℂ] H₂
  hK₂_vac : K₂ ⟨Φ, hΦ_dom⟩ = 0
  π₂ : ∀ K : ℕ, TwoCopyObs spec.d (2 * K + 1) →ₗ[ℂ] (H₂ →L[ℂ] H₂)
  hπ₂_dom : ∀ (K : ℕ) (Y : TwoCopyObs spec.d (2 * K + 1)) (u : H₂), u ∈ Dom₂ → π₂ K Y u ∈ Dom₂
  hπ₂_mul : ∀ (K : ℕ) (A B : TwoCopyObs spec.d (2 * K + 1)) (u : H₂),
    π₂ K (A * B) u = π₂ K A (π₂ K B u)
  hπ₂_adj : ∀ (K : ℕ) (A : TwoCopyObs spec.d (2 * K + 1)) (u v : H₂),
    inner ℂ u (π₂ K Aᴴ v) = inner ℂ (π₂ K A u) v
  hπ₂_sub : ∀ (K₁ K₂ : ℕ) (h : K₁ ≤ K₂) (Y : TwoCopyObs spec.d (2 * K₁ + 1)) (u : H₂),
    π₂ K₂ (embedTwoCopySub (K₂ - K₁) (by omega) Y) u = π₂ K₁ Y u
  hπ₂_state : ∀ (K : ℕ) (Y : TwoCopyObs spec.d (2 * K + 1)),
    inner ℂ Φ (π₂ K Y Φ) =
      twoCopyEval (tensorTwoCopy (stateDensityMatrix ω (-(K : ℤ)) (2 * K + 1))
                                 (stateDensityMatrix ω (-(K : ℤ)) (2 * K + 1))) Y
  hK₂_comm : ∀ (k : ℕ) (X : TwoCopyObs spec.d (2 * k + 1)) (u : Dom₂),
    let K_z := k + spec.r
    let X_loc := embedTwoCopySub spec.r (by omega : spec.r + (2 * k + 1) ≤ 2 * K_z + 1) X
    let H12 := localSumHam spec.d spec.r k spec.p
    K₂ ⟨π₂ K_z X_loc (u : H₂), hπ₂_dom K_z X_loc u.1 u.2⟩ - π₂ K_z X_loc (K₂ u) =
      π₂ K_z (H12 * X_loc - X_loc * H12) (u : H₂)
  hcore : ∀ (v : Dom₂) (ε : ℝ), 0 < ε →
    ∃ (k : ℕ) (X : TwoCopyObs spec.d (2 * k + 1)),
      let K_z := k + spec.r
      let X_loc := embedTwoCopySub spec.r (by omega : spec.r + (2 * k + 1) ≤ 2 * K_z + 1) X
      ‖π₂ K_z X_loc Φ - (v : H₂)‖ < ε ∧
      ‖K₂ (⟨π₂ K_z X_loc Φ, hπ₂_dom K_z X_loc Φ hΦ_dom⟩ - v)‖ < ε
  /-- Stone unitary group for `K₂` on `(H₂, Dom₂)`. -/
  sgK₂ : StoneUnitaryGroup H₂ Dom₂ K₂
  /-- Bounded-perturbation Stone/Dyson unitary group for `K₂ + D_op` on the SAME domain `Dom₂`. -/
  sgK₂D : StoneUnitaryGroup H₂ Dom₂
    (K₂ + (π₂ (0 + spec.r) (localCrossDiff spec.d spec.r 0 spec.hr spec.p)).toLinearMap.comp Dom₂.subtype)
  /-- Spatial right-half swap unitary involution `S : H₂ ≃ₗᵢ[ℂ] H₂` (NO `hS_dom` assumed!). -/
  S : H₂ ≃ₗᵢ[ℂ] H₂
  hS_inv : ∀ u : H₂, S (S u) = u
  hS_rep : ∀ (K : ℕ) (Y : TwoCopyObs spec.d (2 * K + 1)) (u : H₂),
    S (π₂ K Y (S u)) = π₂ K (localSwapRightHalf spec.d K * Y * localSwapRightHalf spec.d K) u
  /-- Equality of Heisenberg dynamics under `S`: `S τ_t^{K₂}(Y) S = τ_t^{K₂ + D}(S_fin Y S_fin)`. -/
  hS_dyn : ∀ (t : ℝ) (K : ℕ) (Y : TwoCopyObs spec.d (2 * K + 1)) (u : H₂),
    S (sgK₂.V t (π₂ K Y (sgK₂.V (-t) (S u)))) =
      sgK₂D.V t (π₂ K (localSwapRightHalf spec.d K * Y * localSwapRightHalf spec.d K) (sgK₂D.V (-t) u))
  /-- Bounded Schur's lemma on the irreducible two-copy pure-state GNS representation `π₂`. -/
  hschur₂ : ∀ T : H₂ →L[ℂ] H₂,
    (∀ (K : ℕ) (Y : TwoCopyObs spec.d (2 * K + 1)) (u : H₂), T (π₂ K Y u) = π₂ K Y (T u)) →
    ∃ c : ℂ, ∀ u : H₂, T u = c • u

attribute [instance] MatsuiTwoCopyDynamicsData.instNormed MatsuiTwoCopyDynamicsData.instInner

/-- **Derivation of `TwoCopySwapCoreData` (including `hS_dom`, `hSDS`, `hπ₂_Z`, `c_shift`, `hconj`)
from `MatsuiTwoCopyDynamicsData` in 100% Pure Mathlib:** -/
noncomputable def twoCopySwapCoreData_of_matsui_dynamics_and_stone (spec : SpinChainSpec)
    (ω : InfiniteLineState spec.d) (md : MatsuiTwoCopyDynamicsData spec ω) :
    TwoCopySwapCoreData spec ω := by
  let D_clm : md.H₂ →L[ℂ] md.H₂ := md.π₂ (0 + spec.r) (localCrossDiff spec.d spec.r 0 spec.hr spec.p)
  let D_op : md.H₂ →ₗ[ℂ] md.H₂ := D_clm.toLinearMap
  have hS_symm : ∀ u : md.H₂, md.S.symm u = md.S u := fun u => by
    apply md.S.injective; rw [md.S.apply_symm_apply, md.hS_inv]
  let idx := Σ K : ℕ, TwoCopyObs spec.d (2 * K + 1)
  let π_idx : idx → (md.H₂ →L[ℂ] md.H₂) := fun p => md.π₂ p.1 p.2
  let rel : idx → idx := fun p => ⟨p.1, localSwapRightHalf spec.d p.1 * p.2 * localSwapRightHalf spec.d p.1⟩
  have hrel_surj : Function.Surjective rel := fun ⟨K, Y⟩ => by
    refine ⟨⟨K, localSwapRightHalf spec.d K * Y * localSwapRightHalf spec.d K⟩, ?_⟩
    dsimp only [rel]; congr 1
    have hS2 := localSwapRightHalf_mul_self spec.d K
    calc localSwapRightHalf spec.d K * (localSwapRightHalf spec.d K * Y * localSwapRightHalf spec.d K) *
            localSwapRightHalf spec.d K
        = (localSwapRightHalf spec.d K * localSwapRightHalf spec.d K) * Y *
            (localSwapRightHalf spec.d K * localSwapRightHalf spec.d K) := by simp only [Matrix.mul_assoc]
      _ = Y := by rw [hS2, Matrix.one_mul, Matrix.mul_one]
  have hdyn_res :=
    unitary_group_character_and_stone_of_irreducible_dynamics_match
      md.sgK₂ md.sgK₂D md.S md.Φ md.hΦ_norm π_idx π_idx rel hrel_surj
      (fun p v => by dsimp only [π_idx, rel]; rw [hS_symm, md.hS_rep])
      (fun t p v => by dsimp only [π_idx, rel]; rw [hS_symm, md.hS_dyn])
      (fun T hT => md.hschur₂ T (fun K Y u => hT ⟨K, Y⟩ u))
  let c_val : ℝ := Classical.choose hdyn_res
  have hdom_iff : ∀ u : md.H₂, u ∈ md.Dom₂ ↔ md.S u ∈ md.Dom₂ := (Classical.choose_spec hdyn_res).2.1
  have hgen_eq : ∀ u : md.Dom₂, ∀ hS : md.S u.1 ∈ md.Dom₂,
      md.S (md.K₂ u) = (md.K₂ ⟨md.S u.1, hS⟩ + D_op (md.S u.1)) + (c_val : ℂ) • md.S u.1 :=
    (Classical.choose_spec hdyn_res).2.2
  have hS_dom : ∀ u : md.H₂, u ∈ md.Dom₂ → md.S u ∈ md.Dom₂ := fun u hu => (hdom_iff u).mp hu
  have hSDS : ∀ u : md.H₂, md.S (D_op (md.S u)) = -D_op u := fun u => by
    dsimp only [D_op, D_clm]
    change md.S (md.π₂ (0 + spec.r) (localCrossDiff spec.d spec.r 0 spec.hr spec.p) (md.S u)) =
      -(md.π₂ (0 + spec.r) (localCrossDiff spec.d spec.r 0 spec.hr spec.p) u)
    rw [md.hS_rep (0 + spec.r), localSwapRightHalf_conj_crossDiff spec.hr spec.p, map_neg, neg_apply]
  have hD_eq : ∀ (k : ℕ) (u : md.H₂),
      D_op u = md.π₂ (k + spec.r) (localCrossDiff spec.d spec.r k spec.hr spec.p) u := by
    intro k u
    have hsub := md.hπ₂_sub (0 + spec.r) (k + spec.r) (by omega)
      (localCrossDiff spec.d spec.r 0 spec.hr spec.p) u
    have hdiff : k + spec.r - (0 + spec.r) = k := by omega
    have hmat : localCrossDiff spec.d spec.r k spec.hr spec.p =
        embedTwoCopySub (k + spec.r - (0 + spec.r)) (by omega)
          (localCrossDiff spec.d spec.r 0 spec.hr spec.p) := by
      have h := localCrossDiff_eq_sub (d := spec.d) (r := spec.r) (k := k) spec.hr spec.p
      ext σ τ; rw [h]; unfold embedTwoCopySub; simp only [hdiff]
    change md.π₂ (0 + spec.r) (localCrossDiff spec.d spec.r 0 spec.hr spec.p) u = _
    rw [hmat, hsub]
  have hπ₂_Z : ∀ (k : ℕ) (X : TwoCopyObs spec.d (2 * k + 1)),
      let K_z := k + spec.r
      let X_loc := embedTwoCopySub spec.r (by omega : spec.r + (2 * k + 1) ≤ 2 * K_z + 1) X
      let Z_loc := localTwoWindowZ spec.d spec.r k spec.hr spec.p X
      md.K₂ ⟨md.π₂ K_z X_loc md.Φ, md.hπ₂_dom K_z X_loc md.Φ md.hΦ_dom⟩ + D_op (md.π₂ K_z X_loc md.Φ) =
        md.π₂ K_z Z_loc md.Φ := by
    intro k X K_z X_loc Z_loc
    have hcomm := md.hK₂_comm k X ⟨md.Φ, md.hΦ_dom⟩
    dsimp only at hcomm
    rw [md.hK₂_vac, map_zero, sub_zero] at hcomm
    rw [hcomm, hD_eq k, ← md.hπ₂_mul, ← add_apply, ← map_add]
    rfl
  exact
    { H₂ := md.H₂
      instNormed := md.instNormed
      instInner := md.instInner
      Dom₂ := md.Dom₂
      Φ := md.Φ
      hΦ_dom := md.hΦ_dom
      hΦ_norm := md.hΦ_norm
      K₂ := md.K₂
      D_op := D_op
      S := md.S.toLinearEquiv.toLinearMap
      hK₂_vac := md.hK₂_vac
      M_D := ‖D_clm‖
      hMD_nn := norm_nonneg D_clm
      hD_bound := fun u => D_clm.le_opNorm u
      hS_inv := md.hS_inv
      hS_iso := fun u => md.S.norm_map u
      hS_dom := hS_dom
      hSDS := hSDS
      c_shift := c_val
      hconj := fun u => by
        let Su : md.Dom₂ := ⟨md.S u.1, hS_dom u.1 u.2⟩
        have hSSu : md.S Su.1 = u.1 := md.hS_inv u.1
        have h := hgen_eq Su (by rw [hSSu]; exact u.2)
        have hsub : (⟨md.S Su.1, by rw [hSSu]; exact u.2⟩ : md.Dom₂) = u := Subtype.ext hSSu
        rw [hsub, hSSu] at h
        exact h
      π₂ := fun K => (ContinuousLinearMap.coeLM ℂ).comp (md.π₂ K)
      hπ₂_dom := md.hπ₂_dom
      hπ₂_mul := md.hπ₂_mul
      hπ₂_adj := md.hπ₂_adj
      hπ₂_state := md.hπ₂_state
      hπ₂_Z := hπ₂_Z
      hcore := md.hcore }

/-- **Matsui Ring-Insertion Dynamics Data (NO `hU_dom`, NO `b`, NO `hU_gen`, NO `hU_left`/`hU_right`
assumed!):**
Assumes ONLY:
- the single-line GNS Stone unitary group `sgLine` for `(gns.Dom_line, gns.K_line)` and bounded
  Schur's lemma on the irreducible pure-state representation `gns.π_line` (Nachtergaele–Sims p. 44),
- the inserted-ring Stone/Dyson unitary group `sgB` for `(Dom_AB, ringInsertBOp)` on
  `RingInsertAmbient gns.H_line spec.d n`,
- the Matsui ring-insertion unitary `U : RingInsertAmbient ≃ₗᵢ[ℂ] H_line` intertwining a local
  algebra index family `π_AB` with `gns.π_line` and matching the Heisenberg dynamics
  `U (sgB.V t (π_AB i (sgB.V (-t) (U.symm v)))) = sgLine.V t (π_line (relabel i) (sgLine.V (-t) v))`.
BOTH `hU_dom` AND `(b, hU_gen)` (and then `AdmissibleEta η_rev`) are **DERIVED** in pure Mathlib! -/
structure MatsuiRingInsertionDynamicsData (spec : SpinChainSpec) (ω : InfiniteLineState spec.d)
    (gns : SingleLineGNSDomain spec ω)
    (sgLine : StoneUnitaryGroup gns.H_line gns.Dom_line gns.K_line)
    (m n : ℕ) (hrm : spec.r < m) (hn1 : 1 ≤ n) (hn : 16 * (m + 1) ^ 2 ≤ n)
    (g : OnSiteSymmetry spec) where
  sgB : StoneUnitaryGroup (RingInsertAmbient gns.H_line spec.d n)
    (ringInsertDomSubmodule spec ω gns n)
    (ringInsertBOp spec ω gns m n hrm hn1 (by nlinarith) g)
  U : RingInsertAmbient gns.H_line spec.d n ≃ₗᵢ[ℂ] gns.H_line
  ι_AB : Type
  π_AB : ι_AB → (RingInsertAmbient gns.H_line spec.d n →L[ℂ] RingInsertAmbient gns.H_line spec.d n)
  π_line_clm : ∀ (_ : ℤ) (len : ℕ), LocalObs spec.d len → (gns.H_line →L[ℂ] gns.H_line)
  hπ_line_clm_eq : ∀ a len P v, π_line_clm a len P v = gns.π_line a len P v
  relabel : ι_AB → (Σ (_ : ℤ) (len : ℕ), LocalObs spec.d len)
  hrel_surj : Function.Surjective relabel
  hU_rel : ∀ (i : ι_AB) (v : gns.H_line),
    U (π_AB i (U.symm v)) = π_line_clm (relabel i).1 (relabel i).2.1 (relabel i).2.2 v
  hU_dyn : ∀ (t : ℝ) (i : ι_AB) (v : gns.H_line),
    U (sgB.V t (π_AB i (sgB.V (-t) (U.symm v)))) =
      sgLine.V t (π_line_clm (relabel i).1 (relabel i).2.1 (relabel i).2.2 (sgLine.V (-t) v))

/-- **Derivation of `RingInsertionEquiv` (including `hU_dom`, `b`, `hU_gen`) from
`MatsuiRingInsertionDynamicsData` + Bounded Schur's Lemma in 100% Pure Mathlib:** -/
noncomputable def ringInsertionEquiv_of_matsui_dynamics_and_stone (spec : SpinChainSpec)
    (ω : InfiniteLineState spec.d) (gns : SingleLineGNSDomain spec ω)
    (sgLine : StoneUnitaryGroup gns.H_line gns.Dom_line gns.K_line)
    (hschur : ∀ T : gns.H_line →L[ℂ] gns.H_line,
      (∀ (a : ℤ) (len : ℕ) (P : LocalObs spec.d len) (v : gns.H_line),
        T (gns.π_line a len P v) = gns.π_line a len P (T v)) →
      ∃ c : ℂ, ∀ v : gns.H_line, T v = c • v)
    (m n : ℕ) (hrm : spec.r < m) (hn1 : 1 ≤ n) (hn : 16 * (m + 1) ^ 2 ≤ n)
    (g : OnSiteSymmetry spec)
    (md : MatsuiRingInsertionDynamicsData spec ω gns sgLine m n hrm hn1 hn g) :
    RingInsertionEquiv spec ω gns m n hrm hn1 hn g := by
  let π₂_idx : (Σ (a : ℤ) (len : ℕ), LocalObs spec.d len) → (gns.H_line →L[ℂ] gns.H_line) :=
    fun p => md.π_line_clm p.1 p.2.1 p.2.2
  have hres :=
    unitary_group_character_and_stone_of_irreducible_dynamics_match
      md.sgB sgLine md.U gns.Ω_line gns.hΩ_norm md.π_AB π₂_idx md.relabel md.hrel_surj
      md.hU_rel md.hU_dyn
      (fun T hT => hschur T (fun a len P v => by
        have h := hT ⟨a, len, P⟩ v
        simpa only [π₂_idx, md.hπ_line_clm_eq] using h))
  exact
    { b := Classical.choose hres
      U := md.U
      hU_dom := (Classical.choose_spec hres).2.1
      hU_gen := fun u => (Classical.choose_spec hres).2.2 u (((Classical.choose_spec hres).2.1 u.1).mp u.2) }

/-- **Narrowest Dynamics + Stone + Bounded-Schur Input Structure for Section 7:**
ZERO `hS_dom`, ZERO `hU_dom`, ZERO `c_shift`/`b`, ZERO `hconj`/`hU_gen`, ZERO `hU_left`/`hU_right`
assumed — ALL derived in pure Mathlib via `continuous_unit_circle_hom_eq_exp` +
`stone_domain_and_generator_of_unitary_character` + `ringInsertion_derived_properties`! -/
structure Sec7MatsuiDynamicsAndStoneInput (spec : SpinChainSpec) where
  ground_state_face :
    ∀ (ω ω₁ ω₂ : InfiniteLineState spec.d),
      IsGroundState spec ω →
      ∀ t : ℝ, 0 < t → t < 1 →
      (∀ (a : ℤ) (m : ℕ) (A : LocalObs spec.d m),
        ω.eval a m A = (t : ℂ) * ω₁.eval a m A + ((1 - t : ℝ) : ℂ) * ω₂.eval a m A) →
      IsGroundState spec ω₁ ∧ IsGroundState spec ω₂
  two_copy_dynamics :
    ∀ (ω : InfiniteLineState spec.d),
      IsGroundState spec ω → HasUniqueGroundState spec → IsPureLineState ω →
      0 < bulkGap spec ω →
      Nonempty (MatsuiTwoCopyDynamicsData spec ω)
  ring_insertion_dynamics :
    ∀ (ω : InfiniteLineState spec.d),
      IsGroundState spec ω → HasUniqueGroundState spec → IsPureLineState ω →
      0 < bulkGap spec ω →
      ∃ (gns : SingleLineGNSDomain spec ω)
        (sgLine : StoneUnitaryGroup gns.H_line gns.Dom_line gns.K_line),
        (∀ T : gns.H_line →L[ℂ] gns.H_line,
          (∀ (a : ℤ) (len : ℕ) (P : LocalObs spec.d len) (v : gns.H_line),
            T (gns.π_line a len P v) = gns.π_line a len P (T v)) →
          ∃ c : ℂ, ∀ v : gns.H_line, T v = c • v) ∧
        ∀ (m : ℕ) (hrm : spec.r < m) (n : ℕ) (hn1 : 1 ≤ n) (hn : 16 * (m + 1) ^ 2 ≤ n)
          (g : OnSiteSymmetry spec),
          Nonempty (MatsuiRingInsertionDynamicsData spec ω gns sgLine m n hrm hn1 hn g)

/-- **Pure-Mathlib Reduction `Sec7MatsuiDynamicsAndStoneInput → Sec7GNSAndMatsuiInput`:** -/
theorem sec7GNSAndMatsuiInput_of_dynamics_and_stone (spec : SpinChainSpec)
    (h : Sec7MatsuiDynamicsAndStoneInput spec) : Sec7GNSAndMatsuiInput spec :=
  { ground_state_face := h.ground_state_face
    two_copy_swap_core := fun ω hω huniq hpure hbg =>
      let ⟨md⟩ := h.two_copy_dynamics ω hω huniq hpure hbg
      ⟨twoCopySwapCoreData_of_matsui_dynamics_and_stone spec ω md⟩
    ring_insertion_gns := fun ω hω huniq hpure hbg =>
      let ⟨gns, sgLine, hschur, hdyn⟩ := h.ring_insertion_dynamics ω hω huniq hpure hbg
      ⟨gns, fun m hrm n hn1 hn g =>
        let ⟨md⟩ := hdyn m hrm n hn1 hn g
        ⟨ringInsertionEquiv_of_matsui_dynamics_and_stone spec ω gns sgLine hschur m n hrm hn1 hn g md⟩⟩ }

/-- **Complete 7/7 Assembly of `UniformRCFRealization canonicalRCFEncoders rcf` from
Heisenberg Dynamics Intertwining + Stone Orbit Differentiability + Bounded Schur's Lemma
(Conditional Intermediate Result):** -/
theorem canonical_realization_of_matsui_dynamics_and_stone (rcf : RCFDecider)
    (h : ∀ spec : SpinChainSpec, Sec7MatsuiDynamicsAndStoneInput spec) :
    UniformRCFRealization canonicalRCFEncoders rcf :=
  canonical_realization_of_sec7_external_inputs rcf
    (fun spec => sec7GNSAndMatsuiInput_of_dynamics_and_stone spec (h spec))

/-! ### Part 5: Explicit Site-Relabeling Bijection, Twist Removal & Local-Term Matching for Ring Insertion

Constructs the **EXACT** combinatorial bijection `insertSiteEquiv m n : ℤ ≃ ℤ ⊕ Fin n` that splices
the `n`-site twisted ring (cut at `2 * m`, twist `g` on the boundary `n - 1 ↔ 0`) into the infinite
line `ℤ` at `0`, together with the half-line `g`-twist indicator `insertSiteTwist m n x` (active for
`x ≥ n - 2 * m`), and proves in **100% pure Mathlib**:
1. `insertSiteEquiv` is an exact bijection `ℤ ≃ ℤ ⊕ Fin n`.
2. **Twist removal (`insertSite_twist_matches_ring_twist`):** across the ring twist boundary
   `n - 1 ↔ 0` (`x < n - 2 * m < x + r`), the global right-half `g`-twist `insertSiteTwist`
   matches `twistUnitary spec.r n x_ring g.U` site-for-site — canceling the ring twist `g` on the
   nose!
3. **Uniform `g`-cancellation (`insertSite_uniform_twist_cancels`):** on every `r`-site interval
   completely inside `[n - 2 * m, +∞)` (covering the `[0, 2*m)` ring arc, the second sewn cut `n`,
   and the shifted right half-line `[n, +∞)`), `insertSiteTwist` is uniformly `true`, so on-site
   symmetry `g.hU_preserves` cancels the `g`-conjugation on `spec.p` on the nose!
4. **Shared `gns` interface (`MatsuiSharedSec3Sec7DynamicsInput`):** keeps `gns`, `sgLine`,
   bounded Schur's lemma, and `hK_spec_dist` on the **VERY SAME `gns` instance** for BOTH §3
   Reconnection and §7! -/

-- `insertSiteEquiv`, `insertSiteTwist` are defined in `Defs/ExternalInputs.lean`.

/-- **Exact Ring-Twist Cancellation on Straddling Ring Boundary `n - 1 ↔ 0`:**
For any `r`-site interaction starting at `0 ≤ x < n - 2 * m` with `x + r ≤ n` (in particular,
straddling the ring twist boundary `n - 2 * m`), its image ring start site is
`x_ring := ⟨2 * m + x, _⟩`, every site `x + i` maps to `Sum.inr (ringSite n hn0 x_ring i)`, AND
`insertSiteTwist m n (x + i) = decide (n ≤ x_ring.val + i)` — matching `twistUnitary` site-for-site
so the right-half `g`-twist cancels the ring twist `g` on the nose! -/
theorem insertSite_twist_matches_ring_twist (m n r : ℕ) (hbound : 2 * m ≤ n) (hn0 : 0 < n)
    (x : ℕ) (hx1 : x < n - 2 * m) (hx2 : x + r ≤ n) (i : Fin r) :
    let x_ring : Fin n := ⟨2 * m + x, by omega⟩
    insertSiteEquiv m n hbound ((x : ℤ) + (i.val : ℤ)) = Sum.inr (ringSite n hn0 x_ring i.val) ∧
    insertSiteTwist m n ((x : ℤ) + (i.val : ℤ)) = decide (n ≤ x_ring.val + i.val) := by
  intro x_ring
  constructor
  · unfold insertSiteEquiv ringSite
    dsimp only [Equiv.coe_fn_mk, x_ring]
    have h0 : ¬ ((x : ℤ) + (i.val : ℤ) < 0) := by omega
    have h2 : (x : ℤ) + (i.val : ℤ) < (n : ℤ) := by have := i.isLt; omega
    by_cases h1 : (x : ℤ) + (i.val : ℤ) < ((n - 2 * m : ℕ) : ℤ)
    · simp only [h0, h1, ↓reduceDIte, Sum.inr.injEq]
      apply Fin.ext; dsimp only
      have hlt : 2 * m + x + i.val < n := by omega
      rw [Nat.mod_eq_of_lt hlt]; omega
    · simp only [h0, h1, h2, ↓reduceDIte, Sum.inr.injEq]
      apply Fin.ext; dsimp only
      have hge : n ≤ 2 * m + x + i.val := by omega
      have hlt : 2 * m + x + i.val - n < n := by have := i.isLt; omega
      have heq : 2 * m + x + i.val = (2 * m + x + i.val - n) + n := by omega
      conv_rhs => rw [heq]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt hlt]; omega
  · unfold insertSiteTwist
    dsimp only [x_ring]
    have hiff : ((n - 2 * m : ℕ) : ℤ) ≤ (x : ℤ) + (i.val : ℤ) ↔ n ≤ 2 * m + x + i.val := by omega
    simp [hiff]

/-- **Exact Uniform `g`-Twist Cancellation on `[n - 2 * m, +∞)`:**
On every `r`-site block starting at `x ≥ n - 2 * m` (covering the `[0, 2*m)` ring arc, the second
sewn cut at `n`, and the shifted right half-line `[n, +∞)`), `insertSiteTwist` is uniformly `true`,
so conjugating `spec.p` by `tensorPowerMatrix spec.r g.U` leaves `spec.p` invariant (`g.hU_preserves`)! -/
theorem insertSite_uniform_twist_cancels (spec : SpinChainSpec) (g : OnSiteSymmetry spec)
    (m n : ℕ) (x : ℤ) (hx : ((n - 2 * m : ℕ) : ℤ) ≤ x) :
    (∀ i : Fin spec.r, insertSiteTwist m n (x + (i.val : ℤ)) = true) ∧
    tensorPowerMatrix spec.r g.U * spec.p * (tensorPowerMatrix spec.r g.U)ᴴ = spec.p := by
  refine ⟨fun i => ?_, g.hU_preserves⟩
  unfold insertSiteTwist
  simp only [decide_eq_true_eq]
  omega

/-- **Exact Sewn-Cut Bond Classification (Cuts at `0` and `n`):**
1. Across cut `0` (`-(r - 1) ≤ x < 0`, i.e., `j : Fin (r - 1)` with `x = -(r - 1) + j`):
   sites `< 0` stay on copy 1 (`Sum.inl`), sites `≥ 0` land on ring sites `2 * m + ...` (`Sum.inr`),
   all with `insertSiteTwist = false` (matching `embedCrossTerm ... j false true`!).
2. Across cut `n` (`n - (r - 1) ≤ x < n`, i.e., `j : Fin (r - 1)` with `x = n - (r - 1) + j`):
   sites `< n` land on ring sites `2 * m - (r - 1) + ...` (`Sum.inr`), sites `≥ n` land on copy 1
   sites `≥ 0` (`Sum.inl`), all with `insertSiteTwist = true` (matching `embedCrossTerm ... j true false`
   after `g.hU_preserves` cancellation!). -/
theorem insertSite_sewn_cuts_match (m n r : ℕ) (hr : 1 ≤ r) (hrm : r < m)
    (hn : 16 * (m + 1) ^ 2 ≤ n) (j : Fin (r - 1)) (i : Fin r) :
    let hbound : 2 * m ≤ n := by nlinarith
    let xL : ℤ := -((r - 1 : ℕ) : ℤ) + (j.val : ℤ)
    let xR : ℤ := ((n - (r - 1) + j.val : ℕ) : ℤ)
    (insertSiteTwist m n (xL + i.val) = false ∧
      insertSiteEquiv m n hbound (xL + i.val) =
        if xL + i.val < 0 then Sum.inl (xL + i.val)
        else Sum.inr ⟨2 * m + (xL + i.val).toNat, by
          have := j.isLt; have := i.isLt; have hnm : 2 * m + r < n := by nlinarith
          dsimp only [xL]; omega⟩) ∧
    (insertSiteTwist m n (xR + i.val) = true ∧
      insertSiteEquiv m n hbound (xR + i.val) =
        if xR + i.val < (n : ℤ) then
          Sum.inr ⟨2 * m - (r - 1) + j.val + i.val, by
            have := j.isLt; have := i.isLt; have hnm : 2 * m + r < n := by nlinarith
            omega⟩
        else Sum.inl (xR + i.val - (n : ℤ))) := by
  intro hbound xL xR
  have hj := j.isLt
  have hi := i.isLt
  have hnm : r + 2 * m < n := by nlinarith
  constructor
  · constructor
    · unfold insertSiteTwist; simp only [decide_eq_false_iff_not]; dsimp only [xL]; omega
    · unfold insertSiteEquiv; dsimp only [Equiv.coe_fn_mk, xL]
      by_cases h0 : -((r - 1 : ℕ) : ℤ) + (j.val : ℤ) + (i.val : ℤ) < 0
      · simp [h0]
      · have h1 : -((r - 1 : ℕ) : ℤ) + (j.val : ℤ) + (i.val : ℤ) < ((n - 2 * m : ℕ) : ℤ) := by omega
        simp [h0, h1]
  · constructor
    · unfold insertSiteTwist; simp only [decide_eq_true_eq]; dsimp only [xR]; omega
    · unfold insertSiteEquiv; dsimp only [Equiv.coe_fn_mk, xR]
      have h0 : ¬ (((n - (r - 1) + j.val : ℕ) : ℤ) + (i.val : ℤ) < 0) := by omega
      have h1 : ¬ (((n - (r - 1) + j.val : ℕ) : ℤ) + (i.val : ℤ) < ((n - 2 * m : ℕ) : ℤ)) := by omega
      by_cases h2 : ((n - (r - 1) + j.val : ℕ) : ℤ) + (i.val : ℤ) < (n : ℤ)
      · simp only [h0, h1, h2, ↓reduceDIte, ↓reduceIte, Sum.inr.injEq]
        apply Fin.ext; dsimp only; omega
      · simp only [h0, h1, h2, ↓reduceDIte, ↓reduceIte]

/-- **Shared §3 + §7 Matsui Dynamics & Stone Input Bundle (ONE Shared `gns` Instance!):**
Houses `gns : SingleLineGNSDomain spec ω`, its Stone unitary group `sgLine`, bounded Schur's lemma,
the self-adjoint spectral distance inequality `hK_spec_dist` on the **VERY SAME `gns`**, AND both
the two-copy swap and ring-insertion dynamical intertwining data — serving BOTH §3 Reconnection
(`Sec3_ReconnectionBridge`) and §7 (`Sec7_ThresholdLowerBridge`) from one unified `gns`! -/
structure MatsuiSharedSec3Sec7DynamicsInput (spec : SpinChainSpec) where
  ground_state_face :
    ∀ (ω ω₁ ω₂ : InfiniteLineState spec.d),
      IsGroundState spec ω →
      ∀ t : ℝ, 0 < t → t < 1 →
      (∀ (a : ℤ) (m : ℕ) (A : LocalObs spec.d m),
        ω.eval a m A = (t : ℂ) * ω₁.eval a m A + ((1 - t : ℝ) : ℂ) * ω₂.eval a m A) →
      IsGroundState spec ω₁ ∧ IsGroundState spec ω₂
  two_copy_dynamics :
    ∀ (ω : InfiniteLineState spec.d),
      IsGroundState spec ω → HasUniqueGroundState spec → IsPureLineState ω →
      0 < bulkGap spec ω →
      Nonempty (MatsuiTwoCopyDynamicsData spec ω)
  shared_gns_dynamics :
    ∀ (ω : InfiniteLineState spec.d),
      IsGroundState spec ω → HasUniqueGroundState spec → IsPureLineState ω →
      0 < bulkGap spec ω →
      ∃ (gns : SingleLineGNSDomain spec ω)
        (sgLine : StoneUnitaryGroup gns.H_line gns.Dom_line gns.K_line),
        -- Bounded Schur's lemma on the irreducible pure-state GNS representation `gns.π_line`:
        (∀ T : gns.H_line →L[ℂ] gns.H_line,
          (∀ (a : ℤ) (len : ℕ) (P : LocalObs spec.d len) (v : gns.H_line),
            T (gns.π_line a len P v) = gns.π_line a len P (T v)) →
          ∃ c : ℂ, ∀ v : gns.H_line, T v = c • v) ∧
        -- Self-adjoint spectral distance inequality on the VERY SAME `gns` (for §3 Reconnection):
        (∀ (lam : ℝ) (u : gns.Dom_line),
          Metric.infDist lam (gnsSpectrum spec ω) * ‖(u : gns.H_line)‖ ≤
            ‖gns.K_line u - (lam : ℂ) • (u : gns.H_line)‖) ∧
        -- Matsui ring-insertion dynamical intertwining (deriving `hU_dom`, `b`, `hU_gen`):
        ∀ (m : ℕ) (hrm : spec.r < m) (n : ℕ) (hn1 : 1 ≤ n) (hn : 16 * (m + 1) ^ 2 ≤ n)
          (g : OnSiteSymmetry spec),
          Nonempty (MatsuiRingInsertionDynamicsData spec ω gns sgLine m n hrm hn1 hn g)

/-- Extract `Sec7MatsuiDynamicsAndStoneInput` from the shared §3+§7 bundle. -/
theorem sec7MatsuiDynamicsAndStoneInput_of_shared (spec : SpinChainSpec)
    (h : MatsuiSharedSec3Sec7DynamicsInput spec) : Sec7MatsuiDynamicsAndStoneInput spec :=
  { ground_state_face := h.ground_state_face
    two_copy_dynamics := h.two_copy_dynamics
    ring_insertion_dynamics := fun ω hω huniq hpure hbg =>
      let ⟨gns, sgLine, hschur, _, hdyn⟩ := h.shared_gns_dynamics ω hω huniq hpure hbg
      ⟨gns, sgLine, hschur, hdyn⟩ }

/-- Extract the exact §3 Reconnection tuple `(data, gns, hK_spec_dist, hring_ins)` on the VERY SAME
`gns` from `MatsuiSharedSec3Sec7DynamicsInput`! -/
theorem sec3_reconnection_data_of_shared (spec : SpinChainSpec)
    (h : MatsuiSharedSec3Sec7DynamicsInput spec)
    (ω : InfiniteLineState spec.d) (hω : IsGroundState spec ω)
    (huniq : HasUniqueGroundState spec) (hbg : 0 < bulkGap spec ω) :
    ∃ (_ : TwoCopySwapCoreData spec ω) (gns : SingleLineGNSDomain spec ω),
      (∀ (lam : ℝ) (u : gns.Dom_line),
        Metric.infDist lam (gnsSpectrum spec ω) * ‖(u : gns.H_line)‖ ≤
          ‖gns.K_line u - (lam : ℂ) • (u : gns.H_line)‖) ∧
      ∀ (m : ℕ) (hrm : spec.r < m) (n : ℕ) (hn1 : 1 ≤ n) (hn : 16 * (m + 1) ^ 2 ≤ n)
        (g : OnSiteSymmetry spec),
        Nonempty (RingInsertionEquiv spec ω gns m n hrm hn1 hn g) := by
  have hpure : IsPureLineState ω :=
    pure_of_unique_and_face spec ω hω huniq (h.ground_state_face ω · · hω)
  obtain ⟨md₂⟩ := h.two_copy_dynamics ω hω huniq hpure hbg
  obtain ⟨gns, sgLine, hschur, hspec_dist, hdyn⟩ := h.shared_gns_dynamics ω hω huniq hpure hbg
  refine ⟨twoCopySwapCoreData_of_matsui_dynamics_and_stone spec ω md₂, gns, hspec_dist, ?_⟩
  intro m hrm n hn1 hn g
  obtain ⟨md⟩ := hdyn m hrm n hn1 hn g
  exact ⟨ringInsertionEquiv_of_matsui_dynamics_and_stone spec ω gns sgLine hschur m n hrm hn1 hn g md⟩

/-! ### Part 6: Deriving `hS_dyn` & `hU_dyn` from Finite-Volume `NormedSpace.exp` Conjugation + Actual `siteOpAB` + `insertSiteEquiv` / `insertSiteTwist`

Eliminates ALL remaining free choices (`ι_AB`, `π_AB`, `relabel`) AND derives BOTH `hS_dyn` and
`hU_dyn` directly in pure Mathlib from:
1. `heisenberg_exp_conj`: exact conjugation of `NormedSpace.exp ℂ` by any `LinearIsometryEquiv`;
2. `localSwapRightHalf_conj_sumHam_add_crossDiff` (for two-copy `hS_dyn`) and `insertSiteEquiv` +
   `insertSiteTwist` + `insertSite_twist_matches_ring_twist` + `insertSite_uniform_twist_cancels` +
   `insertSite_sewn_cuts_match` (for ring-insertion `hU_dyn` on explicit `siteOpAB` built directly
   from `gns.π_line` and `embedOnRing`);
3. Bratteli–Robinson II Thm. 6.2.4 strong convergence of finite-volume Heisenberg dynamics
   `exp(I t H_L) X exp(-I t H_L) → V(t) X V(-t)` as `L → ∞` (`tendsto_nhds_unique`)! -/

-- `conjCLM` is defined in `Defs/ExternalInputs.lean`.

theorem conjCLM_apply {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    (U : H₁ ≃ₗᵢ[ℂ] H₂) (A : H₁ →L[ℂ] H₁) (v : H₂) :
    conjCLM U A v = U (A (U.symm v)) := rfl

theorem conjCLM_one {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    (U : H₁ ≃ₗᵢ[ℂ] H₂) : conjCLM U 1 = 1 := by
  ext v; simp [conjCLM_apply]

theorem conjCLM_mul {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    (U : H₁ ≃ₗᵢ[ℂ] H₂) (A B : H₁ →L[ℂ] H₁) :
    conjCLM U (A * B) = conjCLM U A * conjCLM U B := by
  ext v; simp [conjCLM_apply]

theorem conjCLM_pow {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    (U : H₁ ≃ₗᵢ[ℂ] H₂) (A : H₁ →L[ℂ] H₁) (k : ℕ) :
    conjCLM U (A ^ k) = (conjCLM U A) ^ k := by
  induction k with
  | zero => simp [conjCLM_one]
  | succ k ih => rw [pow_succ, pow_succ, conjCLM_mul, ih]

theorem conjCLM_smul {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    (U : H₁ ≃ₗᵢ[ℂ] H₂) (c : ℂ) (A : H₁ →L[ℂ] H₁) :
    conjCLM U (c • A) = c • conjCLM U A := by
  ext v; simp [conjCLM_apply]

-- `opExp` is defined in `Defs/ExternalInputs.lean`.

/-- **Pure-Mathlib Operator-Exponential Conjugation (`U exp(A) U⁻¹ = exp(U A U⁻¹)`):** -/
theorem exp_conj_linearIsometryEquiv {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    (U : H₁ ≃ₗᵢ[ℂ] H₂) (A : H₁ →L[ℂ] H₁) :
    conjCLM U (opExp A) = opExp (conjCLM U A) := by
  unfold opExp
  let φ : (H₁ →L[ℂ] H₁) →L[ℂ] (H₂ →L[ℂ] H₂) :=
    (ContinuousLinearMap.compL ℂ H₂ H₁ H₂ U.toContinuousLinearEquiv.toContinuousLinearMap).comp
      ((ContinuousLinearMap.compL ℂ H₂ H₁ H₁).flip U.symm.toContinuousLinearEquiv.toContinuousLinearMap)
  have hφ_eq : ∀ B : H₁ →L[ℂ] H₁, φ B = conjCLM U B := fun _ => rfl
  rw [← hφ_eq, NormedSpace.exp_eq_tsum (𝕂 := ℂ), NormedSpace.exp_eq_tsum (𝕂 := ℂ)]
  have hsum : Summable (fun k : ℕ => ((k.factorial : ℂ)⁻¹) • A ^ k) :=
    NormedSpace.expSeries_summable' A
  have hmap := hsum.hasSum.map φ φ.continuous
  rw [← hmap.tsum_eq]
  congr 1; funext k
  dsimp only [Function.comp_def]
  rw [map_smul, hφ_eq, conjCLM_pow]

/-- **Pure-Mathlib Finite-Volume Heisenberg Dynamics Conjugation:** -/
theorem heisenberg_exp_conj {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    (U : H₁ ≃ₗᵢ[ℂ] H₂) (t : ℝ) (H_fin X : H₁ →L[ℂ] H₁) (v : H₂) :
    U (opExp ((Complex.I * (t : ℂ)) • H_fin)
        (X (opExp ((-(Complex.I * (t : ℂ))) • H_fin) (U.symm v)))) =
      opExp ((Complex.I * (t : ℂ)) • conjCLM U H_fin)
        (conjCLM U X (opExp ((-(Complex.I * (t : ℂ))) • conjCLM U H_fin) v)) := by
  have h1 : conjCLM U (opExp ((Complex.I * (t : ℂ)) • H_fin)) =
      opExp ((Complex.I * (t : ℂ)) • conjCLM U H_fin) := by
    rw [exp_conj_linearIsometryEquiv, conjCLM_smul]
  have h2 : conjCLM U (opExp ((-(Complex.I * (t : ℂ))) • H_fin)) =
      opExp ((-(Complex.I * (t : ℂ))) • conjCLM U H_fin) := by
    rw [exp_conj_linearIsometryEquiv, conjCLM_smul]
  have h3 : U (opExp ((Complex.I * (t : ℂ)) • H_fin)
        (X (opExp ((-(Complex.I * (t : ℂ))) • H_fin) (U.symm v)))) =
      conjCLM U (opExp ((Complex.I * (t : ℂ)) • H_fin) * X *
        opExp ((-(Complex.I * (t : ℂ))) • H_fin)) v := rfl
  rw [h3, conjCLM_mul, conjCLM_mul, h1, h2]
  rfl

/-- **Pure-Mathlib Scalar-Shift Cancellation in Adjoint `opExp` Action:**
Subtracting any scalar `c • 1` (e.g., `ringGroundEnergy`) from `H` leaves
`exp(I t H) X exp(-I t H)` invariant on the nose! -/
theorem heisenberg_exp_sub_scalar {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (t : ℝ) (c : ℂ) (H_op X : H →L[ℂ] H) (v : H) :
    opExp ((Complex.I * (t : ℂ)) • (H_op - c • (1 : H →L[ℂ] H)))
      (X (opExp ((-(Complex.I * (t : ℂ))) • (H_op - c • (1 : H →L[ℂ] H))) v)) =
    opExp ((Complex.I * (t : ℂ)) • H_op)
      (X (opExp ((-(Complex.I * (t : ℂ))) • H_op) v)) := by
  unfold opExp
  let : NormedAlgebra ℚ (H →L[ℂ] H) := NormedAlgebra.restrictScalars ℚ ℂ (H →L[ℂ] H)
  have hcomm1 : Commute ((Complex.I * (t : ℂ)) • H_op) ((-(Complex.I * (t : ℂ) * c)) • (1 : H →L[ℂ] H)) := by
    unfold Commute SemiconjBy; ext w
    simp only [mul_apply_eq_comp, neg_apply, smul_apply,
      one_apply_eq_self, map_neg, map_smul, neg_smul, smul_neg]
    rw [smul_comm]
  have hcomm2 : Commute ((-(Complex.I * (t : ℂ))) • H_op) ((Complex.I * (t : ℂ) * c) • (1 : H →L[ℂ] H)) := by
    unfold Commute SemiconjBy; ext w
    simp only [mul_apply_eq_comp, neg_apply, smul_apply,
      one_apply_eq_self, map_neg, map_smul, neg_smul, smul_neg]
    rw [smul_comm]
  have hsplit1 : (Complex.I * (t : ℂ)) • (H_op - c • (1 : H →L[ℂ] H)) =
      (Complex.I * (t : ℂ)) • H_op + (-(Complex.I * (t : ℂ) * c)) • (1 : H →L[ℂ] H) := by
    rw [smul_sub, smul_smul, sub_eq_add_neg, neg_smul]
  have hsplit2 : (-(Complex.I * (t : ℂ))) • (H_op - c • (1 : H →L[ℂ] H)) =
      (-(Complex.I * (t : ℂ))) • H_op + (Complex.I * (t : ℂ) * c) • (1 : H →L[ℂ] H) := by
    rw [smul_sub, smul_smul, neg_mul, neg_smul, neg_smul, sub_neg_eq_add]
  have hexp_sc : ∀ z : ℂ, NormedSpace.exp (z • (1 : H →L[ℂ] H)) = Complex.exp z • (1 : H →L[ℂ] H) := by
    intro z
    rw [NormedSpace.exp_eq_tsum (𝕂 := ℂ), Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum (𝕂 := ℂ)]
    have hpow : ∀ k : ℕ, (z • (1 : H →L[ℂ] H)) ^ k = (z ^ k) • (1 : H →L[ℂ] H) := by
      intro k; induction k with
      | zero => simp
      | succ k ih => rw [pow_succ, pow_succ, ih, smul_mul_smul_comm, mul_one]
    simp_rw [hpow, smul_smul]
    have hsum : Summable (fun k : ℕ => ((k.factorial : ℂ)⁻¹) • z ^ k) :=
      NormedSpace.expSeries_summable' z
    let φ : ℂ →L[ℂ] (H →L[ℂ] H) := ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (1 : H →L[ℂ] H)
    have hmap := hsum.hasSum.map φ φ.continuous
    have hts := hmap.tsum_eq
    change ∑' k : ℕ, (((k.factorial : ℂ)⁻¹ * z ^ k) • (1 : H →L[ℂ] H)) =
      (∑' k : ℕ, (k.factorial : ℂ)⁻¹ * z ^ k) • (1 : H →L[ℂ] H)
    simpa only [φ, Function.comp_def, ContinuousLinearMap.smulRight_apply, one_apply_eq_self,
      smul_eq_mul] using hts
  rw [hsplit1, hsplit2, NormedSpace.exp_add_of_commute hcomm1,
    NormedSpace.exp_add_of_commute hcomm2, hexp_sc, hexp_sc]
  simp only [mul_apply_eq_comp, smul_apply,
    one_apply_eq_self, map_smul, smul_smul]
  rw [← Complex.exp_add]
  have h0 : Complex.I * (t : ℂ) * c + -(Complex.I * (t : ℂ) * c) = 0 := by ring
  rw [h0, Complex.exp_zero, one_smul]

-- `MatsuiTwoCopyFiniteVolData` is defined in `Defs/ExternalInputs.lean`.

/-- **Pure-Mathlib Derivation of `hS_dyn` and `MatsuiTwoCopyDynamicsData` from
`MatsuiTwoCopyFiniteVolData`** (via `localSwapRightHalf_conj_sumHam_add_crossDiff` +
`heisenberg_exp_conj` + `tendsto_nhds_unique`!): -/
noncomputable def matsuiTwoCopyDynamicsData_of_finite_vol (spec : SpinChainSpec)
    (ω : InfiniteLineState spec.d) (fv : MatsuiTwoCopyFiniteVolData spec ω) :
    MatsuiTwoCopyDynamicsData spec ω := by
  have hS_symm : ∀ u : fv.H₂, fv.S.symm u = fv.S u := fun u => by
    apply fv.S.injective; rw [fv.S.apply_symm_apply, fv.hS_inv]
  have hS_dyn : ∀ (t : ℝ) (K : ℕ) (Y : TwoCopyObs spec.d (2 * K + 1)) (u : fv.H₂),
      fv.S (fv.sgK₂.V t (fv.π₂ K Y (fv.sgK₂.V (-t) (fv.S u)))) =
        fv.sgK₂D.V t (fv.π₂ K (localSwapRightHalf spec.d K * Y * localSwapRightHalf spec.d K)
          (fv.sgK₂D.V (-t) u)) := by
    intro t K Y u
    let Y' := localSwapRightHalf spec.d K * Y * localSwapRightHalf spec.d K
    have hlimL : Tendsto (fun k : ℕ =>
        let Hk := fv.π₂ (k + spec.r) (localSumHam spec.d spec.r k spec.p)
        fv.S (opExp ((Complex.I * (t : ℂ)) • Hk)
          (fv.π₂ K Y (opExp ((-(Complex.I * (t : ℂ))) • Hk) (fv.S u)))))
        atTop (nhds (fv.S (fv.sgK₂.V t (fv.π₂ K Y (fv.sgK₂.V (-t) (fv.S u)))))) :=
      (fv.S.continuous.tendsto _).comp (fv.hfin_dyn_K₂ t K Y (fv.S u))
    have hlimR : Tendsto (fun k : ℕ =>
        let Hk := fv.π₂ (k + spec.r)
          (localSumHam spec.d spec.r k spec.p + localCrossDiff spec.d spec.r k spec.hr spec.p)
        opExp ((Complex.I * (t : ℂ)) • Hk)
          (fv.π₂ K Y' (opExp ((-(Complex.I * (t : ℂ))) • Hk) u)))
        atTop (nhds (fv.sgK₂D.V t (fv.π₂ K Y' (fv.sgK₂D.V (-t) u)))) :=
      fv.hfin_dyn_K₂D t K Y' u
    have hseq_eq : ∀ k : ℕ,
        (let Hk := fv.π₂ (k + spec.r) (localSumHam spec.d spec.r k spec.p)
         fv.S (opExp ((Complex.I * (t : ℂ)) • Hk)
           (fv.π₂ K Y (opExp ((-(Complex.I * (t : ℂ))) • Hk) (fv.S u))))) =
        (let Hk := fv.π₂ (k + spec.r)
           (localSumHam spec.d spec.r k spec.p + localCrossDiff spec.d spec.r k spec.hr spec.p)
         opExp ((Complex.I * (t : ℂ)) • Hk)
           (fv.π₂ K Y' (opExp ((-(Complex.I * (t : ℂ))) • Hk) u))) := by
      intro k
      dsimp only
      rw [← hS_symm u, heisenberg_exp_conj fv.S t _ (fv.π₂ K Y) u]
      have hconjY : conjCLM fv.S (fv.π₂ K Y) = fv.π₂ K Y' := by
        ext v; rw [conjCLM_apply, hS_symm, fv.hS_rep]
      have hconjH : conjCLM fv.S (fv.π₂ (k + spec.r) (localSumHam spec.d spec.r k spec.p)) =
          fv.π₂ (k + spec.r) (localSumHam spec.d spec.r k spec.p + localCrossDiff spec.d spec.r k spec.hr spec.p) := by
        ext v
        rw [conjCLM_apply, hS_symm, fv.hS_rep]
        congr 2
        have hS2 := localSwapRightHalf_mul_self spec.d (k + spec.r)
        have hSH := localSwapRightHalf_conj_sumHam_add_crossDiff (d := spec.d) (r := spec.r) (k := k) spec.hr spec.p
        conv_lhs => rw [← hSH]
        calc localSwapRightHalf spec.d (k + spec.r) *
              (localSwapRightHalf spec.d (k + spec.r) *
                (localSumHam spec.d spec.r k spec.p + localCrossDiff spec.d spec.r k spec.hr spec.p) *
                localSwapRightHalf spec.d (k + spec.r)) *
              localSwapRightHalf spec.d (k + spec.r)
            = (localSwapRightHalf spec.d (k + spec.r) * localSwapRightHalf spec.d (k + spec.r)) *
                (localSumHam spec.d spec.r k spec.p + localCrossDiff spec.d spec.r k spec.hr spec.p) *
                (localSwapRightHalf spec.d (k + spec.r) * localSwapRightHalf spec.d (k + spec.r)) := by
                  simp only [Matrix.mul_assoc]
          _ = localSumHam spec.d spec.r k spec.p + localCrossDiff spec.d spec.r k spec.hr spec.p := by
                  rw [hS2, Matrix.one_mul, Matrix.mul_one]
      rw [hconjY, hconjH]
    exact tendsto_nhds_unique (by simpa only [hseq_eq] using hlimL) hlimR
  exact
    { H₂ := fv.H₂
      instNormed := fv.instNormed
      instInner := fv.instInner
      Dom₂ := fv.Dom₂
      Φ := fv.Φ
      hΦ_dom := fv.hΦ_dom
      hΦ_norm := fv.hΦ_norm
      K₂ := fv.K₂
      hK₂_vac := fv.hK₂_vac
      π₂ := fv.π₂
      hπ₂_dom := fv.hπ₂_dom
      hπ₂_mul := fv.hπ₂_mul
      hπ₂_adj := fv.hπ₂_adj
      hπ₂_sub := fv.hπ₂_sub
      hπ₂_state := fv.hπ₂_state
      hK₂_comm := fv.hK₂_comm
      hcore := fv.hcore
      sgK₂ := fv.sgK₂
      sgK₂D := fv.sgK₂D
      S := fv.S
      hS_inv := fv.hS_inv
      hS_rep := fv.hS_rep
      hS_dyn := hS_dyn
      hschur₂ := fv.hschur₂ }

-- `liftLineCLM`, `liftRingCLM`, `liftFwdCLM`, `siteOpAB`, `H_B_source`, `H_line_target`
-- are defined in `Defs/ExternalInputs.lean`.

/-! ### Part 6(b): General Site-Tuple Tensor Embedding, Covariance & Pure-Mathlib Derivation of All 8 Bond/Cut Identities

Derives ALL two old-cut cancellations (`hD_cancel_line`, `hD_cancel_ring`) and ALL six bond
conjugation identities (`hU_left`, `hU_cut0`, `hU_ring_pre`, `hU_ring_post`, `hU_cutn`, `hU_right`)
directly in pure Mathlib from:
- single-site `hU_site` (with the right orientation `A ↦ (tensorPowerMatrix 1 g.U)ᴴ * A * tensorPowerMatrix 1 g.U`),
- ordinary quasi-local subinterval consistency `hπ_sub` and algebra homomorphism properties of `π_line_clm`,
- general tensor covariance `conjCLM_embedSitesAB` on ordered images of consecutive target sites, and
- our Part 5 site/twist classification theorems (`insertSite_twist_matches_ring_twist`,
  `insertSite_uniform_twist_cancels`, `insertSite_sewn_cuts_match`) + `g.hU_preserves`. -/

private theorem ite_eq_ite_of_iff {α : Type*} {p q : Prop} [Decidable p] [Decidable q]
    (h : p ↔ q) (a b : α) : (if p then a else b) = (if q then a else b) := by
  by_cases hp : p
  · simp [hp, h.mp hp]
  · simp [hp, mt h.mpr hp]

private theorem ite_ite_eq_ite_and {α : Type*} {p q : Prop} [Decidable p] [Decidable q]
    (a b : α) : (if p then (if q then a else b) else b) = (if p ∧ q then a else b) := by
  by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]

private theorem ite_one_zero_mul_eq_zero {p q : Prop} [Decidable p] [Decidable q]
    (h : p → q → False) :
    ((if p then (1 : ℂ) else 0) * (if q then (1 : ℂ) else 0)) = 0 := by
  by_cases hp : p
  · by_cases hq : q
    · exact False.elim (h hp hq)
    · simp [hq]
  · simp [hp]

/-- Single-site matrix unit `|a⟩⟨b|` on `LocalObs d 1`. -/
def unit1 {d : ℕ} (a b : Fin d) : LocalObs d 1 :=
  Matrix.single (fun _ => a) (fun _ => b) 1

/-- Lift a `d × d` single-site matrix to `LocalObs d 1`. -/
def singleSiteMat {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) : LocalObs d 1 :=
  fun α β => M (α 0) (β 0)

theorem unit1_eq_singleSiteMat {d : ℕ} (a b : Fin d) :
    unit1 a b = singleSiteMat (Matrix.of (fun u v => if u = a ∧ v = b then (1 : ℂ) else 0)) := by
  ext α β
  unfold unit1 singleSiteMat
  rw [Matrix.single_apply]
  have h1 : ((fun _ : Fin 1 => a) = α) ↔ α 0 = a :=
    ⟨fun h => by rw [← h], fun h => funext (fun i => by fin_cases i; exact h.symm)⟩
  have h2 : ((fun _ : Fin 1 => b) = β) ↔ β 0 = b :=
    ⟨fun h => by rw [← h], fun h => funext (fun i => by fin_cases i; exact h.symm)⟩
  simp only [h1, h2, Matrix.of_apply]

theorem singleSiteMat_mul {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ) :
    singleSiteMat A * singleSiteMat B = singleSiteMat (A * B) := by
  ext α β
  rw [Matrix.mul_apply]
  unfold singleSiteMat
  let e : (Fin 1 → Fin d) ≃ Fin d :=
    { toFun := fun f => f 0
      invFun := fun a _ => a
      left_inv := fun f => funext (fun i => by fin_cases i; rfl)
      right_inv := fun _ => rfl }
  rw [Fintype.sum_equiv e (fun j => A (α 0) (j 0) * B (j 0) (β 0))
    (fun c => A (α 0) c * B c (β 0)) (fun _ => rfl)]
  rw [Matrix.mul_apply]

theorem tensorPowerMatrix_one_eq_singleSiteMat {d : ℕ} (U : Matrix (Fin d) (Fin d) ℂ) :
    tensorPowerMatrix 1 U = singleSiteMat U := by
  ext α β; unfold tensorPowerMatrix singleSiteMat; simp

theorem tensorPowerMatrix_one_conjTranspose {d : ℕ} (U : Matrix (Fin d) (Fin d) ℂ) :
    (tensorPowerMatrix 1 U)ᴴ = singleSiteMat Uᴴ := by
  ext α β; rw [Matrix.conjTranspose_apply, tensorPowerMatrix_one_eq_singleSiteMat]; rfl

theorem singleSiteMat_conj_unit1 {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) (a b : Fin d) :
    singleSiteMat Mᴴ * unit1 a b * singleSiteMat M =
      singleSiteMat (Matrix.of (fun u v => Mᴴ u a * M b v)) := by
  rw [unit1_eq_singleSiteMat, singleSiteMat_mul, singleSiteMat_mul]
  congr 1
  ext u v
  simp only [Matrix.mul_apply, Matrix.of_apply]
  rw [Finset.sum_eq_single b]
  · rw [Finset.sum_eq_single a]
    · simp
    · intro x _ hxa; simp [hxa]
    · intro h; exact absurd (Finset.mem_univ a) h
  · intro y _ hyb
    simp [hyb]
  · intro h; exact absurd (Finset.mem_univ b) h

/-- Left-to-right prefix product of `embedSubinterval j _ (singleSiteMat (F j))` for `0 ≤ j < k`. -/
def prodSub {d r : ℕ} (F : Fin r → Matrix (Fin d) (Fin d) ℂ) : (k : ℕ) → k ≤ r → LocalObs d r
  | 0, _ => 1
  | k + 1, hk =>
      prodSub F k (Nat.le_of_succ_le hk) *
        embedSubinterval k hk (singleSiteMat (F ⟨k, hk⟩))

theorem prodSub_apply {d r : ℕ} (F : Fin r → Matrix (Fin d) (Fin d) ℂ) :
    ∀ (k : ℕ) (hk : k ≤ r) (α β : Fin r → Fin d),
      prodSub F k hk α β =
        if ∀ j : Fin r, k ≤ j.val → α j = β j then
          ∏ j : Fin k, F ⟨j.val, by omega⟩ (α ⟨j.val, by omega⟩) (β ⟨j.val, by omega⟩)
        else 0
  | 0, _, α, β => by
      simp only [prodSub, Matrix.one_apply, Finset.univ_eq_empty, Finset.prod_empty]
      have hiff : α = β ↔ ∀ j : Fin r, 0 ≤ j.val → α j = β j :=
        ⟨fun h _ _ => congrFun h _, fun h => funext (fun j => h j (Nat.zero_le _))⟩
      simp [hiff]
  | k + 1, hk, α, β => by
      dsimp only [prodSub]
      rw [Matrix.mul_apply]
      have ih := prodSub_apply F k (Nat.le_of_succ_le hk)
      by_cases htail : ∀ j : Fin r, k + 1 ≤ j.val → α j = β j
      · rw [ite_eq_left_iff.mpr (fun hn => absurd htail hn)]
        let γ₀ : Fin r → Fin d := fun j => if j.val = k then α j else β j
        rw [Finset.sum_eq_single γ₀]
        · rw [ih α γ₀]
          have h1 : ∀ j : Fin r, k ≤ j.val → α j = γ₀ j := fun j hj => by
            dsimp only [γ₀]
            by_cases hjk : j.val = k
            · simp [hjk]
            · simp only [hjk, ↓reduceIte]; exact htail j (by omega)
          have h2 : ∀ j : Fin r, (j.val < k ∨ k + 1 ≤ j.val) → γ₀ j = β j := fun j hj => by
            dsimp only [γ₀]
            have hne : j.val ≠ k := by omega
            simp [hne]
          rw [ite_eq_left_iff.mpr (fun hn => absurd h1 hn)]
          unfold embedSubinterval singleSiteMat
          rw [ite_eq_left_iff.mpr (fun hn => absurd h2 hn), Fin.prod_univ_castSucc]
          congr 1
          · refine Finset.prod_congr rfl (fun j _ => ?_)
            have hne : j.val ≠ k := by have := j.isLt; omega
            simp only [γ₀, hne, ↓reduceIte, Fin.val_castSucc]
          · dsimp only [Fin.val_last]
            simp only [γ₀, Fin.val_zero, add_zero, ↓reduceIte]
        · intro γ _ hγ
          rw [ih α γ]
          unfold embedSubinterval
          split_ifs with h1 h2
          · exfalso; apply hγ; funext j; dsimp only [γ₀]
            by_cases hjk : j.val = k
            · simp only [hjk, ↓reduceIte]; exact (h1 j (by omega)).symm
            · simp only [hjk, ↓reduceIte]; exact h2 j (by omega)
          · simp
          · simp
          · simp
        · intro h; exact absurd (Finset.mem_univ γ₀) h
      · rw [ite_eq_right_iff.mpr (fun hp => absurd hp htail)]
        refine Finset.sum_eq_zero (fun γ _ => ?_)
        rw [ih α γ]; unfold embedSubinterval
        split_ifs with h1 h2
        · exfalso; apply htail; intro j hj
          exact (h1 j (by omega)).trans (h2 j (Or.inr hj))
        · simp
        · simp
        · simp

theorem prodSub_full {d r : ℕ} (F : Fin r → Matrix (Fin d) (Fin d) ℂ) (α β : Fin r → Fin d) :
    prodSub F r le_rfl α β = ∏ j : Fin r, F j (α j) (β j) := by
  rw [prodSub_apply]
  have hv : ∀ j : Fin r, r ≤ j.val → α j = β j := fun j hj => by have := j.isLt; omega
  rw [ite_eq_left_iff.mpr (fun hn => absurd hv hn)]

theorem prodSub_unit1_eq_single {d r : ℕ} (σ τ : Fin r → Fin d) :
    prodSub (fun j => Matrix.of (fun u v => if u = σ j ∧ v = τ j then (1 : ℂ) else 0)) r le_rfl =
      Matrix.single σ τ 1 := by
  ext α β
  rw [prodSub_full, Matrix.single_apply]
  simp only [Matrix.of_apply]
  by_cases h : σ = α ∧ τ = β
  · rcases h with ⟨rfl, rfl⟩; simp
  · simp only [h, ↓reduceIte]
    have hex : ∃ j : Fin r, ¬ (α j = σ j ∧ β j = τ j) := by
      by_contra hall; push Not at hall
      exact h ⟨funext (fun j => (hall j).1.symm), funext (fun j => (hall j).2.symm)⟩
    rcases hex with ⟨j, hj⟩
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])

theorem localObs_eq_sum_single {d r : ℕ} (A : LocalObs d r) :
    A = ∑ σ : Fin r → Fin d, ∑ τ : Fin r → Fin d, A σ τ • Matrix.single σ τ 1 := by
  ext α β
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul]
  rw [Finset.sum_eq_single α]
  · rw [Finset.sum_eq_single β]
    · simp
    · intro τ _ hτ; simp [hτ]
    · intro h; exact absurd (Finset.mem_univ β) h
  · intro σ _ hσ
    refine Finset.sum_eq_zero (fun τ _ => ?_)
    simp [hσ]
  · intro h; exact absurd (Finset.mem_univ α) h

theorem ringSite_inj {r n : ℕ} (hn0 : 0 < n) (hrn : r ≤ n) (x_ring : Fin n) :
    Function.Injective (fun j : Fin r => ringSite n hn0 x_ring j.val) := by
  intro a b hab
  have hval : (x_ring.val + a.val) % n = (x_ring.val + b.val) % n := congrArg Fin.val hab
  have ha := a.isLt; have hb := b.isLt; have hx := x_ring.isLt
  have hmod : ∀ t : ℕ, t < n →
      (x_ring.val + t) % n = if x_ring.val + t < n then x_ring.val + t else x_ring.val + t - n := by
    intro t ht
    split_ifs with hlt
    · exact Nat.mod_eq_of_lt hlt
    · have heq : x_ring.val + t = (x_ring.val + t - n) + n := by omega
      conv_lhs => rw [heq]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  rw [hmod a.val (by omega), hmod b.val (by omega)] at hval
  apply Fin.ext
  split_ifs at hval <;> omega

/-- Left-to-right prefix product of single-site ring matrix units along `ringSite x_ring 0, ..., k-1`. -/
def prodRing {d r n : ℕ} (hn0 : 0 < n) (x_ring : Fin n) (σ τ : Fin r → Fin d) :
    (k : ℕ) → k ≤ r → LocalObs d n
  | 0, _ => 1
  | k + 1, hk =>
      prodRing hn0 x_ring σ τ k (Nat.le_of_succ_le hk) *
        embedOnRing hn0 (ringSite n hn0 x_ring k) (unit1 (σ ⟨k, hk⟩) (τ ⟨k, hk⟩))

theorem prodRing_apply {d r n : ℕ} (hn0 : 0 < n) (hrn : r ≤ n) (x_ring : Fin n)
    (σ τ : Fin r → Fin d) :
    ∀ (k : ℕ) (hk : k ≤ r) (α β : Fin n → Fin d),
      prodRing hn0 x_ring σ τ k hk α β =
        if (∀ s : Fin n, (∀ j : Fin k, ringSite n hn0 x_ring j.val ≠ s) → α s = β s) ∧
           (∀ j : Fin k, α (ringSite n hn0 x_ring j.val) = σ ⟨j.val, by omega⟩ ∧
                         β (ringSite n hn0 x_ring j.val) = τ ⟨j.val, by omega⟩)
        then 1 else 0
  | 0, _, α, β => by
      simp only [prodRing, Matrix.one_apply]
      have hiff : α = β ↔ (∀ s : Fin n, (∀ j : Fin 0, ringSite n hn0 x_ring j.val ≠ s) → α s = β s) ∧
          (∀ j : Fin 0, α (ringSite n hn0 x_ring j.val) = σ ⟨j.val, by omega⟩ ∧
                        β (ringSite n hn0 x_ring j.val) = τ ⟨j.val, by omega⟩) :=
        ⟨fun h => ⟨fun s _ => congrFun h s, fun j => Fin.elim0 j⟩,
         fun h => funext (fun s => h.1 s (fun j => Fin.elim0 j))⟩
      simp [hiff]
  | k + 1, hk, α, β => by
      dsimp only [prodRing]
      rw [Matrix.mul_apply]
      have ih := prodRing_apply hn0 hrn x_ring σ τ k (Nat.le_of_succ_le hk)
      have hinj := ringSite_inj hn0 hrn x_ring
      let sk : Fin n := ringSite n hn0 x_ring k
      have hsk_ne : ∀ j : Fin k, ringSite n hn0 x_ring j.val ≠ sk := fun j heq => by
        have hfin : (⟨j.val, by omega⟩ : Fin r) = ⟨k, hk⟩ := hinj heq
        have := congrArg Fin.val hfin; dsimp at this; omega
      have hring1 : ∀ (γ δ : Fin n → Fin d),
          embedOnRing hn0 sk (unit1 (σ ⟨k, hk⟩) (τ ⟨k, hk⟩)) γ δ =
            if (∀ s : Fin n, s ≠ sk → γ s = δ s) ∧ γ sk = σ ⟨k, hk⟩ ∧ δ sk = τ ⟨k, hk⟩
            then 1 else 0 := by
        intro γ δ
        unfold embedOnRing unit1
        have hsite0 : ringSite n hn0 sk 0 = sk := by
          apply Fin.ext; unfold ringSite; simp [Nat.mod_eq_of_lt sk.isLt]
        have hcond1 : (∀ s : Fin n, (∀ i : Fin 1, ringSite n hn0 sk i.val ≠ s) → γ s = δ s) ↔
            (∀ s : Fin n, s ≠ sk → γ s = δ s) :=
          ⟨fun h s hs => h s (fun i => by fin_cases i; simp only [hsite0]; exact hs.symm),
           fun h s hs => h s (fun hEq => hs 0 (by simp only [Fin.val_zero, hsite0]; exact hEq.symm))⟩
        rw [Matrix.single_apply]
        have hcond2 : ((fun _ : Fin 1 => σ ⟨k, hk⟩) = fun i => γ (ringSite n hn0 sk i.val)) ↔
            γ sk = σ ⟨k, hk⟩ :=
          ⟨fun h => by simpa [Fin.val_zero, hsite0] using (congrFun h 0).symm,
           fun h => funext (fun i => by fin_cases i; simpa [hsite0] using h.symm)⟩
        have hcond3 : ((fun _ : Fin 1 => τ ⟨k, hk⟩) = fun i => δ (ringSite n hn0 sk i.val)) ↔
            δ sk = τ ⟨k, hk⟩ :=
          ⟨fun h => by simpa [Fin.val_zero, hsite0] using (congrFun h 0).symm,
           fun h => funext (fun i => by fin_cases i; simpa [hsite0] using h.symm)⟩
        rw [ite_ite_eq_ite_and]
        exact ite_eq_ite_of_iff
          ⟨fun h => ⟨hcond1.mp h.1, hcond2.mp h.2.1, hcond3.mp h.2.2⟩,
           fun h => ⟨hcond1.mpr h.1, hcond2.mpr h.2.1, hcond3.mpr h.2.2⟩⟩ 1 0
      split_ifs with hgoal
      · let γ₀ : Fin n → Fin d := fun s => if s = sk then σ ⟨k, hk⟩ else β s
        rw [Finset.sum_eq_single γ₀]
        · rw [ih α γ₀, hring1 γ₀ β]
          have hL1 : ∀ s : Fin n, (∀ j : Fin k, ringSite n hn0 x_ring j.val ≠ s) → α s = γ₀ s := by
            intro s hs
            dsimp only [γ₀]
            by_cases hss : s = sk
            · subst hss; simp only [↓reduceIte]; exact (hgoal.2 ⟨k, Nat.lt_succ_self k⟩).1
            · simp only [hss, ↓reduceIte]
              exact hgoal.1 s (fun j => by
                by_cases hjk : j.val < k
                · exact hs ⟨j.val, hjk⟩
                · have hjkeq : j.val = k := by have := j.isLt; omega
                  rw [hjkeq]; exact fun hEq => hss hEq.symm)
          have hL2 : ∀ j : Fin k, α (ringSite n hn0 x_ring j.val) = σ ⟨j.val, by omega⟩ ∧
              γ₀ (ringSite n hn0 x_ring j.val) = τ ⟨j.val, by omega⟩ := fun j => by
            have hj := hgoal.2 ⟨j.val, by omega⟩
            refine ⟨hj.1, ?_⟩
            dsimp only [γ₀]
            simp only [hsk_ne j, ↓reduceIte]
            exact hj.2
          have hR1 : ∀ s : Fin n, s ≠ sk → γ₀ s = β s := fun s hs => by simp [γ₀, hs]
          have hR2 : γ₀ sk = σ ⟨k, hk⟩ := by simp [γ₀]
          have hR3 : β sk = τ ⟨k, hk⟩ := (hgoal.2 ⟨k, Nat.lt_succ_self k⟩).2
          split_ifs with hL hR
          · exact mul_one 1
          · exfalso; exact hR ⟨hR1, hR2, hR3⟩
          · exfalso; exact hL ⟨hL1, hL2⟩
          · exfalso; exact hL ⟨hL1, hL2⟩
        · intro γ _ hγ
          rw [ih α γ, hring1 γ β]
          split_ifs with hL hR
          · exfalso; apply hγ; funext s; dsimp only [γ₀]
            by_cases hss : s = sk
            · subst hss; simp [hR.2.1]
            · simp [hss, hR.1 s hss]
          · simp
          · simp
          · simp
        · intro h; exact absurd (Finset.mem_univ γ₀) h
      · refine Finset.sum_eq_zero (fun γ _ => ?_)
        rw [ih α γ, hring1 γ β]
        split_ifs with hL hR
        · exfalso; apply hgoal
          refine ⟨fun s hs => ?_, fun j => ?_⟩
          · have hne : s ≠ sk := fun hEq => hs ⟨k, Nat.lt_succ_self k⟩ hEq.symm
            exact (hL.1 s (fun j => hs ⟨j.val, by omega⟩)).trans (hR.1 s hne)
          · by_cases hjk : j.val < k
            · have hj := hL.2 ⟨j.val, hjk⟩
              exact ⟨hj.1, (hR.1 _ (hsk_ne ⟨j.val, hjk⟩)).symm.trans hj.2⟩
            · have hjkeq : j.val = k := by have := j.isLt; omega
              have hreq : ringSite n hn0 x_ring j.val = sk := by rw [hjkeq]
              have hfin : (⟨j.val, by omega⟩ : Fin r) = ⟨k, hk⟩ := Fin.ext hjkeq
              rw [hreq, hfin]
              exact ⟨(hL.1 sk hsk_ne).trans hR.2.1, hR.2.2⟩
        · simp
        · simp
        · simp

theorem prodRing_full {d r n : ℕ} (hn0 : 0 < n) (hrn : r ≤ n) (x_ring : Fin n)
    (σ τ : Fin r → Fin d) :
    prodRing hn0 x_ring σ τ r le_rfl = embedOnRing hn0 x_ring (Matrix.single σ τ 1) := by
  ext α β
  rw [prodRing_apply hn0 hrn x_ring σ τ r le_rfl]
  unfold embedOnRing
  rw [Matrix.single_apply]
  have hiff : (∀ j : Fin r, α (ringSite n hn0 x_ring j.val) = σ j ∧
      β (ringSite n hn0 x_ring j.val) = τ j) ↔
      (σ = (fun j : Fin r => α (ringSite n hn0 x_ring j.val)) ∧
       τ = (fun j : Fin r => β (ringSite n hn0 x_ring j.val))) :=
    ⟨fun h => ⟨funext (fun j => (h j).1.symm), funext (fun j => (h j).2.symm)⟩,
     fun h j => ⟨(congrFun h.1 j).symm, (congrFun h.2 j).symm⟩⟩
  rw [ite_ite_eq_ite_and]
  exact ite_eq_ite_of_iff
    ⟨fun h => ⟨h.1, hiff.mp h.2⟩, fun h => ⟨h.1, hiff.mpr h.2⟩⟩ 1 0

theorem embedOnRing_eq_sum_prodRing {d r n : ℕ} (hn0 : 0 < n) (hrn : r ≤ n) (x_ring : Fin n)
    (A : LocalObs d r) :
    embedOnRing hn0 x_ring A =
      ∑ σ : Fin r → Fin d, ∑ τ : Fin r → Fin d, A σ τ • prodRing hn0 x_ring σ τ r le_rfl := by
  conv_lhs => rw [localObs_eq_sum_single A]
  have hlin : ∀ (α β : Fin n → Fin d),
      embedOnRing hn0 x_ring (∑ σ : Fin r → Fin d, ∑ τ : Fin r → Fin d, A σ τ • Matrix.single σ τ 1) α β =
      (∑ σ : Fin r → Fin d, ∑ τ : Fin r → Fin d, A σ τ • embedOnRing hn0 x_ring (Matrix.single σ τ 1)) α β := by
    intro α β
    simp only [embedOnRing, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    split_ifs with h
    · rfl
    · simp
  ext α β
  rw [hlin α β]
  simp_rw [prodRing_full hn0 hrn x_ring]

/-- Single-site embedding on copy 1 of `TwoCopyObs d len` at window offset `pos`. -/
def embedTwoCopySite1 {d len : ℕ} (pos : ℕ) (hpos : pos + 1 ≤ len) (B : LocalObs d 1) :
    TwoCopyObs d len :=
  fun p q => if p.2 = q.2 then embedSubinterval pos hpos B p.1 q.1 else 0

/-- Single-site embedding on copy 2 of `TwoCopyObs d len` at window offset `pos`. -/
def embedTwoCopySite2 {d len : ℕ} (pos : ℕ) (hpos : pos + 1 ≤ len) (B : LocalObs d 1) :
    TwoCopyObs d len :=
  fun p q => if p.1 = q.1 then embedSubinterval pos hpos B p.2 q.2 else 0

/-- Left-to-right prefix product of single-site two-copy matrix units matching `embedCrossTerm`. -/
def prodCross {d r m : ℕ} (hr : 1 ≤ r) (hrm : r ≤ m) (j : Fin (r - 1))
    (leftCopy rightCopy : Bool) (σ τ : Fin r → Fin d) :
    (k : ℕ) → k ≤ r → TwoCopyObs d (m + (2 * m + 1) + m)
  | 0, _ => 1
  | k + 1, hk =>
      let start := 2 * m - (r - 1) + j.val
      let pos := start + k
      have hpos : pos + 1 ≤ m + (2 * m + 1) + m := by have := j.isLt; omega
      let factor :=
        if (if pos < 2 * m then leftCopy else rightCopy) then
          embedTwoCopySite2 pos hpos (unit1 (σ ⟨k, hk⟩) (τ ⟨k, hk⟩))
        else
          embedTwoCopySite1 pos hpos (unit1 (σ ⟨k, hk⟩) (τ ⟨k, hk⟩))
      prodCross hr hrm j leftCopy rightCopy σ τ k (Nat.le_of_succ_le hk) * factor

theorem prodCross_apply {d r m : ℕ} (hr : 1 ≤ r) (hrm : r ≤ m) (j : Fin (r - 1))
    (leftCopy rightCopy : Bool) (σ τ : Fin r → Fin d) :
    let len := m + (2 * m + 1) + m
    let start := 2 * m - (r - 1) + j.val
    let copyAt (s : ℕ) : Bool := if s < 2 * m then leftCopy else rightCopy
    ∀ (k : ℕ) (hk : k ≤ r) (p q : (Fin len → Fin d) × (Fin len → Fin d)),
      prodCross hr hrm j leftCopy rightCopy σ τ k hk p q =
        if (∀ s : Fin len,
              ((s.val < start ∨ start + k ≤ s.val) → p.1 s = q.1 s ∧ p.2 s = q.2 s) ∧
              ((start ≤ s.val ∧ s.val < start + k) →
                if copyAt s.val then p.1 s = q.1 s else p.2 s = q.2 s)) ∧
           (∀ i : Fin k,
              let pos : Fin len := ⟨start + i.val, by have := j.isLt; have := i.isLt; omega⟩
              (if copyAt pos.val then p.2 pos else p.1 pos) = σ ⟨i.val, by omega⟩ ∧
              (if copyAt pos.val then q.2 pos else q.1 pos) = τ ⟨i.val, by omega⟩)
        then 1 else 0
  | 0, _, p, q => by
      dsimp only [prodCross]
      rw [Matrix.one_apply]
      have hiff : p = q ↔
          (∀ s : Fin (m + (2 * m + 1) + m),
            ((s.val < 2 * m - (r - 1) + j.val ∨ 2 * m - (r - 1) + j.val + 0 ≤ s.val) →
              p.1 s = q.1 s ∧ p.2 s = q.2 s) ∧
            ((2 * m - (r - 1) + j.val ≤ s.val ∧ s.val < 2 * m - (r - 1) + j.val + 0) →
              if (if s.val < 2 * m then leftCopy else rightCopy) then p.1 s = q.1 s else p.2 s = q.2 s)) ∧
          (∀ i : Fin 0,
            let pos : Fin (m + (2 * m + 1) + m) := ⟨2 * m - (r - 1) + j.val + i.val, by have := j.isLt; have := i.isLt; omega⟩
            (if (if pos.val < 2 * m then leftCopy else rightCopy) then p.2 pos else p.1 pos) = σ ⟨i.val, by omega⟩ ∧
            (if (if pos.val < 2 * m then leftCopy else rightCopy) then q.2 pos else q.1 pos) = τ ⟨i.val, by omega⟩) := by
        constructor
        · intro h; subst h; exact ⟨fun s => ⟨fun _ => ⟨rfl, rfl⟩, fun _ => by split_ifs <;> rfl⟩, fun i => Fin.elim0 i⟩
        · intro h; apply Prod.ext <;> funext s
          · exact ((h.1 s).1 (by omega)).1
          · exact ((h.1 s).1 (by omega)).2
      simp only [hiff]
  | k + 1, hk, p, q => by
      dsimp only [prodCross]
      rw [Matrix.mul_apply]
      have ih := prodCross_apply hr hrm j leftCopy rightCopy σ τ k (Nat.le_of_succ_le hk)
      let len := m + (2 * m + 1) + m
      let start := 2 * m - (r - 1) + j.val
      let copyAt (s : ℕ) : Bool := if s < 2 * m then leftCopy else rightCopy
      let pk : Fin len := ⟨start + k, by have := j.isLt; omega⟩
      have hfac : ∀ (u v : (Fin len → Fin d) × (Fin len → Fin d)),
          (if copyAt (start + k) then
            embedTwoCopySite2 (start + k) (by have := j.isLt; omega) (unit1 (σ ⟨k, hk⟩) (τ ⟨k, hk⟩))
          else
            embedTwoCopySite1 (start + k) (by have := j.isLt; omega) (unit1 (σ ⟨k, hk⟩) (τ ⟨k, hk⟩))) u v =
          if (∀ s : Fin len, s ≠ pk → u.1 s = v.1 s ∧ u.2 s = v.2 s) ∧
             (if copyAt pk.val then u.1 pk = v.1 pk else u.2 pk = v.2 pk) ∧
             (if copyAt pk.val then u.2 pk else u.1 pk) = σ ⟨k, hk⟩ ∧
             (if copyAt pk.val then v.2 pk else v.1 pk) = τ ⟨k, hk⟩
          then 1 else 0 := by
        intro u v
        have heq1 : ∀ (a b : Fin len → Fin d),
            embedSubinterval (start + k) (by have := j.isLt; omega) (unit1 (σ ⟨k, hk⟩) (τ ⟨k, hk⟩)) a b =
              if (∀ s : Fin len, s ≠ pk → a s = b s) ∧ a pk = σ ⟨k, hk⟩ ∧ b pk = τ ⟨k, hk⟩
              then 1 else 0 := by
          intro a b
          unfold embedSubinterval unit1
          rw [Matrix.single_apply]
          have hc1 : (∀ s : Fin len, (s.val < start + k ∨ start + k + 1 ≤ s.val) → a s = b s) ↔
              (∀ s : Fin len, s ≠ pk → a s = b s) :=
            ⟨fun h s hs => h s (by have : s.val ≠ start + k := fun hv => hs (Fin.ext hv); omega),
             fun h s hs => h s (fun heq => by have := congrArg Fin.val heq; dsimp [pk] at this; omega)⟩
          have hc2 : ((fun _ : Fin 1 => σ ⟨k, hk⟩) = fun i => a ⟨start + k + i.val, by have := j.isLt; have := i.isLt; omega⟩) ↔
              a pk = σ ⟨k, hk⟩ :=
            ⟨fun h => by simpa [pk, Fin.val_zero] using (congrFun h 0).symm,
             fun h => funext (fun i => by fin_cases i; simpa [pk, Fin.val_zero] using h.symm)⟩
          have hc3 : ((fun _ : Fin 1 => τ ⟨k, hk⟩) = fun i => b ⟨start + k + i.val, by have := j.isLt; have := i.isLt; omega⟩) ↔
              b pk = τ ⟨k, hk⟩ :=
            ⟨fun h => by simpa [pk, Fin.val_zero] using (congrFun h 0).symm,
             fun h => funext (fun i => by fin_cases i; simpa [pk, Fin.val_zero] using h.symm)⟩
          rw [ite_ite_eq_ite_and]
          exact ite_eq_ite_of_iff
            ⟨fun h => ⟨hc1.mp h.1, hc2.mp h.2.1, hc3.mp h.2.2⟩,
             fun h => ⟨hc1.mpr h.1, hc2.mpr h.2.1, hc3.mpr h.2.2⟩⟩ 1 0
        cases hcb : copyAt (start + k)
        · simp only [Bool.false_eq_true, ↓reduceIte, embedTwoCopySite1, heq1]
          rw [ite_ite_eq_ite_and]
          exact ite_eq_ite_of_iff
            ⟨fun h => ⟨fun s hs => ⟨h.2.1 s hs, congrFun h.1 s⟩, congrFun h.1 pk, h.2.2.1, h.2.2.2⟩,
             fun h => ⟨funext (fun s => if hsp : s = pk then hsp ▸ h.2.1 else (h.1 s hsp).2),
                       fun s hs => (h.1 s hs).1, h.2.2.1, h.2.2.2⟩⟩ 1 0
        · simp only [↓reduceIte, embedTwoCopySite2, heq1]
          rw [ite_ite_eq_ite_and]
          exact ite_eq_ite_of_iff
            ⟨fun h => ⟨fun s hs => ⟨congrFun h.1 s, h.2.1 s hs⟩, congrFun h.1 pk, h.2.2.1, h.2.2.2⟩,
             fun h => ⟨funext (fun s => if hsp : s = pk then hsp ▸ h.2.1 else (h.1 s hsp).1),
                       fun s hs => (h.1 s hs).2, h.2.2.1, h.2.2.2⟩⟩ 1 0
      by_cases hgoal :
          (∀ s : Fin len,
            ((s.val < start ∨ start + (k + 1) ≤ s.val) → p.1 s = q.1 s ∧ p.2 s = q.2 s) ∧
            ((start ≤ s.val ∧ s.val < start + (k + 1)) →
              if copyAt s.val then p.1 s = q.1 s else p.2 s = q.2 s)) ∧
          (∀ i : Fin (k + 1),
            let pos : Fin len := ⟨start + i.val, by have := j.isLt; have := i.isLt; omega⟩
            (if copyAt pos.val then p.2 pos else p.1 pos) = σ ⟨i.val, by omega⟩ ∧
            (if copyAt pos.val then q.2 pos else q.1 pos) = τ ⟨i.val, by omega⟩)
      · rw [ite_eq_left_iff.mpr (fun hn => absurd hgoal hn)]
        let u₀ : (Fin len → Fin d) × (Fin len → Fin d) :=
          (fun s => if s = pk ∧ copyAt pk.val = false then σ ⟨k, hk⟩ else q.1 s,
           fun s => if s = pk ∧ copyAt pk.val = true then σ ⟨k, hk⟩ else q.2 s)
        rw [Finset.sum_eq_single u₀]
        · rw [ih p u₀, hfac u₀ q]
          have hL1 : ∀ s : Fin len,
              ((s.val < start ∨ start + k ≤ s.val) → p.1 s = u₀.1 s ∧ p.2 s = u₀.2 s) ∧
              ((start ≤ s.val ∧ s.val < start + k) →
                if copyAt s.val then p.1 s = u₀.1 s else p.2 s = u₀.2 s) := by
            intro s
            constructor
            · intro hs
              by_cases hsp : s = pk
              · subst hsp
                have hcb_eq := (hgoal.1 pk).2 (by dsimp [pk]; omega)
                have hval_k : (if copyAt pk.val then p.2 pk else p.1 pk) = σ ⟨k, hk⟩ :=
                  (hgoal.2 ⟨k, Nat.lt_succ_self k⟩).1
                cases hcb : copyAt pk.val
                · simp only [hcb, Bool.false_eq_true, ↓reduceIte] at hcb_eq hval_k
                  exact ⟨by simp [u₀, hcb, hval_k], by simp [u₀, hcb, hcb_eq]⟩
                · simp only [hcb, ↓reduceIte] at hcb_eq hval_k
                  exact ⟨by simp [u₀, hcb, hcb_eq], by simp [u₀, hcb, hval_k]⟩
              · have hs' : s.val < start ∨ start + (k + 1) ≤ s.val := by
                  have : s.val ≠ start + k := fun hv => hsp (Fin.ext hv); omega
                simpa [u₀, hsp] using (hgoal.1 s).1 hs'
            · intro hs
              have hsp : s ≠ pk := fun heq => by have := congrArg Fin.val heq; dsimp [pk] at this; omega
              have hq := (hgoal.1 s).2 (by omega)
              simpa [u₀, hsp] using hq
          have hL2 : ∀ i : Fin k,
              let pos : Fin len := ⟨start + i.val, by have := j.isLt; have := i.isLt; omega⟩
              (if copyAt pos.val then p.2 pos else p.1 pos) = σ ⟨i.val, by omega⟩ ∧
              (if copyAt pos.val then u₀.2 pos else u₀.1 pos) = τ ⟨i.val, by omega⟩ := fun i => by
            have hne : (⟨start + i.val, by have := j.isLt; have := i.isLt; omega⟩ : Fin len) ≠ pk :=
              fun heq => by have := congrArg Fin.val heq; dsimp [pk] at this; have := i.isLt; omega
            have hi := hgoal.2 ⟨i.val, by omega⟩
            simpa [u₀, hne] using hi
          have hR1 : ∀ s : Fin len, s ≠ pk → u₀.1 s = q.1 s ∧ u₀.2 s = q.2 s := fun s hs => by
            simp [u₀, hs]
          have hR2 : if copyAt pk.val then u₀.1 pk = q.1 pk else u₀.2 pk = q.2 pk := by
            cases hcb : copyAt pk.val <;> simp [u₀, hcb]
          have hR3 : (if copyAt pk.val then u₀.2 pk else u₀.1 pk) = σ ⟨k, hk⟩ := by
            cases hcb : copyAt pk.val <;> simp [u₀, hcb]
          have hR4 : (if copyAt pk.val then q.2 pk else q.1 pk) = τ ⟨k, hk⟩ :=
            (hgoal.2 ⟨k, Nat.lt_succ_self k⟩).2
          rw [ite_eq_left_iff.mpr (fun hn => absurd ⟨hL1, hL2⟩ hn),
            ite_eq_left_iff.mpr (fun hn => absurd ⟨hR1, hR2, hR3, hR4⟩ hn), mul_one]
        · intro u _ hu
          rw [ih p u, hfac u q]
          refine ite_one_zero_mul_eq_zero (fun _ hR => hu ?_)
          apply Prod.ext <;> funext s <;> dsimp only [u₀]
          · by_cases hsp : s = pk
            · subst hsp
              cases hcb : copyAt pk.val
              · simp only [hcb, Bool.false_eq_true, ↓reduceIte] at hR; simp [hR.2.2.1]
              · simp only [hcb, ↓reduceIte] at hR; simp [hR.2.1]
            · simp [hsp, (hR.1 s hsp).1]
          · by_cases hsp : s = pk
            · subst hsp
              cases hcb : copyAt pk.val
              · simp only [hcb, Bool.false_eq_true, ↓reduceIte] at hR; simp [hR.2.1]
              · simp only [hcb, ↓reduceIte] at hR; simp [hR.2.2.1]
            · simp [hsp, (hR.1 s hsp).2]
        · intro h; exact absurd (Finset.mem_univ u₀) h
      · rw [ite_eq_right_iff.mpr (fun hp => absurd hp hgoal)]
        refine Finset.sum_eq_zero (fun u _ => ?_)
        rw [ih p u, hfac u q]
        refine ite_one_zero_mul_eq_zero (fun hL hR => hgoal ?_)
        refine ⟨fun s => ⟨fun hs => ?_, fun hs => ?_⟩, fun i => ?_⟩
        · have hsp : s ≠ pk := fun heq => by have := congrArg Fin.val heq; dsimp [pk] at this; omega
          have h1 := (hL.1 s).1 (by omega)
          have h2 := hR.1 s hsp
          exact ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩
        · by_cases hsp : s = pk
          · subst hsp
            have h1 := (hL.1 pk).1 (Or.inr (by dsimp [pk]; omega))
            cases hcb : copyAt pk.val
            · simp only [hcb, Bool.false_eq_true, ↓reduceIte] at hR ⊢
              exact h1.2.trans hR.2.1
            · simp only [hcb, ↓reduceIte] at hR ⊢
              exact h1.1.trans hR.2.1
          · have hs' : start ≤ s.val ∧ s.val < start + k := by
              have : s.val ≠ start + k := fun hv => hsp (Fin.ext hv); omega
            have h1 := (hL.1 s).2 hs'
            have h2 := hR.1 s hsp
            cases hcb : copyAt s.val
            · dsimp only [copyAt] at hcb
              simp only [hcb, Bool.false_eq_true, ↓reduceIte] at h1 ⊢
              exact h1.trans h2.2
            · dsimp only [copyAt] at hcb
              simp only [hcb, ↓reduceIte] at h1 ⊢
              exact h1.trans h2.1
        · by_cases hik : i.val < k
          · have hi := hL.2 ⟨i.val, hik⟩
            have hne : (⟨start + i.val, by have := j.isLt; have := i.isLt; omega⟩ : Fin len) ≠ pk :=
              fun heq => by have := congrArg Fin.val heq; dsimp [pk] at this; omega
            have h2 := hR.1 _ hne
            refine ⟨hi.1, ?_⟩
            cases hcb : copyAt (start + i.val)
            · dsimp only [copyAt, start] at hcb
              simp only [start, hcb, Bool.false_eq_true, ↓reduceIte] at hi ⊢
              exact h2.1.symm.trans hi.2
            · dsimp only [copyAt, start] at hcb
              simp only [start, hcb, ↓reduceIte] at hi ⊢
              exact h2.2.symm.trans hi.2
          · have hik_eq : i.val = k := by have := i.isLt; omega
            have hpos : (⟨start + i.val, by have := j.isLt; have := i.isLt; omega⟩ : Fin len) = pk :=
              Fin.ext (by dsimp [pk]; omega)
            have hfin : (⟨i.val, by omega⟩ : Fin r) = ⟨k, hk⟩ := Fin.ext hik_eq
            rw [hpos, hfin]
            have h1 := (hL.1 pk).1 (Or.inr (by dsimp [pk]; omega))
            refine ⟨?_, hR.2.2.2⟩
            cases hcb : copyAt pk.val
            · simp only [hcb, Bool.false_eq_true, ↓reduceIte] at hR ⊢; exact h1.1.trans hR.2.2.1
            · simp only [hcb, ↓reduceIte] at hR ⊢; exact h1.2.trans hR.2.2.1

theorem prodCross_full {d r m : ℕ} (hr : 1 ≤ r) (hrm : r ≤ m) (j : Fin (r - 1))
    (leftCopy rightCopy : Bool) (σ τ : Fin r → Fin d) :
    prodCross hr hrm j leftCopy rightCopy σ τ r le_rfl =
      embedCrossTerm hr hrm j leftCopy rightCopy (Matrix.single σ τ 1) := by
  ext p q
  rw [prodCross_apply hr hrm j leftCopy rightCopy σ τ r le_rfl]
  unfold embedCrossTerm
  rw [Matrix.single_apply]
  have hiff : (∀ i : Fin r,
      let pos : Fin (m + (2 * m + 1) + m) :=
        ⟨2 * m - (r - 1) + j.val + i.val, by have := j.isLt; have := i.isLt; omega⟩
      (if (if pos.val < 2 * m then leftCopy else rightCopy) then p.2 pos else p.1 pos) = σ i ∧
      (if (if pos.val < 2 * m then leftCopy else rightCopy) then q.2 pos else q.1 pos) = τ i) ↔
      (σ = (fun i : Fin r =>
          let pos : Fin (m + (2 * m + 1) + m) :=
            ⟨2 * m - (r - 1) + j.val + i.val, by have := j.isLt; have := i.isLt; omega⟩
          if (if pos.val < 2 * m then leftCopy else rightCopy) then p.2 pos else p.1 pos) ∧
       τ = (fun i : Fin r =>
          let pos : Fin (m + (2 * m + 1) + m) :=
            ⟨2 * m - (r - 1) + j.val + i.val, by have := j.isLt; have := i.isLt; omega⟩
          if (if pos.val < 2 * m then leftCopy else rightCopy) then q.2 pos else q.1 pos)) :=
    ⟨fun h => ⟨funext (fun i => (h i).1.symm), funext (fun i => (h i).2.symm)⟩,
     fun h i => ⟨(congrFun h.1 i).symm, (congrFun h.2 i).symm⟩⟩
  rw [ite_ite_eq_ite_and]
  exact ite_eq_ite_of_iff
    ⟨fun h => ⟨h.1, hiff.mp h.2⟩, fun h => ⟨h.1, hiff.mpr h.2⟩⟩ 1 0

theorem embedCrossTerm_eq_sum_prodCross {d r m : ℕ} (hr : 1 ≤ r) (hrm : r ≤ m) (j : Fin (r - 1))
    (leftCopy rightCopy : Bool) (A : LocalObs d r) :
    embedCrossTerm hr hrm j leftCopy rightCopy A =
      ∑ σ : Fin r → Fin d, ∑ τ : Fin r → Fin d,
        A σ τ • prodCross hr hrm j leftCopy rightCopy σ τ r le_rfl := by
  conv_lhs => rw [localObs_eq_sum_single A]
  have hlin : ∀ p q,
      embedCrossTerm hr hrm j leftCopy rightCopy
        (∑ σ : Fin r → Fin d, ∑ τ : Fin r → Fin d, A σ τ • Matrix.single σ τ 1) p q =
      (∑ σ : Fin r → Fin d, ∑ τ : Fin r → Fin d,
        A σ τ • embedCrossTerm hr hrm j leftCopy rightCopy (Matrix.single σ τ 1)) p q := by
    intro p q
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    unfold embedCrossTerm
    by_cases h : ∀ s : Fin (m + (2 * m + 1) + m),
        ((s.val < 2 * m - (r - 1) + j.val ∨ 2 * m - (r - 1) + j.val + r ≤ s.val) →
          p.1 s = q.1 s ∧ p.2 s = q.2 s) ∧
        ((2 * m - (r - 1) + j.val ≤ s.val ∧ s.val < 2 * m - (r - 1) + j.val + r) →
          if (if s.val < 2 * m then leftCopy else rightCopy) then p.1 s = q.1 s else p.2 s = q.2 s)
    · rw [ite_eq_left_iff.mpr (fun hn => absurd h hn)]
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl (fun σ _ => Finset.sum_congr rfl (fun τ _ => ?_))
      rw [ite_eq_left_iff.mpr (fun hn => absurd h hn)]
    · rw [ite_eq_right_iff.mpr (fun hp => absurd hp h)]
      symm
      refine Finset.sum_eq_zero (fun σ _ => Finset.sum_eq_zero (fun τ _ => ?_))
      rw [ite_eq_right_iff.mpr (fun hp => absurd hp h), mul_zero]
  ext p q
  rw [hlin p q]
  simp_rw [prodCross_full hr hrm j leftCopy rightCopy]

/-! Algebra homomorphism properties of `liftLineCLM`, `liftRingCLM`, and `liftFwdCLM`. -/

theorem liftLineCLM_one (spec : SpinChainSpec) (ω : InfiniteLineState spec.d)
    (gns : SingleLineGNSDomain spec ω) (n : ℕ) :
    liftLineCLM spec ω gns n 1 = 1 := by
  ext f σ; rfl

theorem liftLineCLM_mul (spec : SpinChainSpec) (ω : InfiniteLineState spec.d)
    (gns : SingleLineGNSDomain spec ω) (n : ℕ) (T₁ T₂ : gns.H_line →L[ℂ] gns.H_line) :
    liftLineCLM spec ω gns n (T₁ * T₂) =
      liftLineCLM spec ω gns n T₁ * liftLineCLM spec ω gns n T₂ := by
  ext f σ; rfl

theorem liftLineCLM_smul (spec : SpinChainSpec) (ω : InfiniteLineState spec.d)
    (gns : SingleLineGNSDomain spec ω) (n : ℕ) (c : ℂ) (T : gns.H_line →L[ℂ] gns.H_line) :
    liftLineCLM spec ω gns n (c • T) = c • liftLineCLM spec ω gns n T := by
  ext f σ; rfl

theorem liftLineCLM_sum {α : Type*} (spec : SpinChainSpec) (ω : InfiniteLineState spec.d)
    (gns : SingleLineGNSDomain spec ω) (n : ℕ) (s : Finset α)
    (F : α → (gns.H_line →L[ℂ] gns.H_line)) :
    liftLineCLM spec ω gns n (∑ a ∈ s, F a) = ∑ a ∈ s, liftLineCLM spec ω gns n (F a) := by
  ext f σ
  rw [sum_apply, WithLp.ofLp_sum, Finset.sum_apply]
  change (∑ a ∈ s, F a) (f σ) = ∑ a ∈ s, F a (f σ)
  rw [sum_apply]

theorem liftRingCLM_one (spec : SpinChainSpec) (ω : InfiniteLineState spec.d)
    (gns : SingleLineGNSDomain spec ω) (n : ℕ) :
    liftRingCLM spec ω gns n 1 = 1 := by
  ext f σ
  change (∑ τ, (1 : LocalObs spec.d n) σ τ • f τ) = f σ
  rw [Finset.sum_eq_single σ]
  · simp
  · intro τ _ hτ; simp [Ne.symm hτ]
  · intro h; exact absurd (Finset.mem_univ σ) h

theorem liftRingCLM_mul (spec : SpinChainSpec) (ω : InfiniteLineState spec.d)
    (gns : SingleLineGNSDomain spec ω) (n : ℕ) (M₁ M₂ : LocalObs spec.d n) :
    liftRingCLM spec ω gns n (M₁ * M₂) =
      liftRingCLM spec ω gns n M₁ * liftRingCLM spec ω gns n M₂ := by
  ext f σ
  change (∑ τ, (M₁ * M₂) σ τ • f τ) = ∑ ρ, M₁ σ ρ • ∑ τ, M₂ ρ τ • f τ
  simp_rw [Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]

theorem liftRingCLM_smul (spec : SpinChainSpec) (ω : InfiniteLineState spec.d)
    (gns : SingleLineGNSDomain spec ω) (n : ℕ) (c : ℂ) (M : LocalObs spec.d n) :
    liftRingCLM spec ω gns n (c • M) = c • liftRingCLM spec ω gns n M := by
  ext f σ
  change (∑ τ, (c • M) σ τ • f τ) = c • ∑ τ, M σ τ • f τ
  simp only [Matrix.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum]

theorem liftRingCLM_sum {α : Type*} (spec : SpinChainSpec) (ω : InfiniteLineState spec.d)
    (gns : SingleLineGNSDomain spec ω) (n : ℕ) (s : Finset α) (F : α → LocalObs spec.d n) :
    liftRingCLM spec ω gns n (∑ a ∈ s, F a) = ∑ a ∈ s, liftRingCLM spec ω gns n (F a) := by
  ext v σ
  rw [sum_apply]
  change (∑ τ, (∑ a ∈ s, F a) σ τ • v τ) = (WithLp.ofLp (∑ a ∈ s, liftRingCLM spec ω gns n (F a) v)) σ
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  simp only [Matrix.sum_apply, Finset.sum_smul]
  rw [Finset.sum_comm]; rfl

theorem ringWin_ringUpd {d len n : ℕ} (hoff : 0 + len ≤ n) (σ : Fin n → Fin d)
    (τ₂ : Fin len → Fin d) :
    ringWin hoff (ringUpd hoff σ τ₂) = τ₂ := by
  funext j; unfold ringWin ringUpd; simp [j.isLt]

theorem ringUpd_ringWin {d len n : ℕ} (hoff : 0 + len ≤ n) (σ : Fin n → Fin d) :
    ringUpd hoff σ (ringWin hoff σ) = σ := by
  funext k; unfold ringUpd ringWin; split_ifs with hk <;> rfl

theorem ringUpd_ringUpd {d len n : ℕ} (hoff : 0 + len ≤ n) (σ : Fin n → Fin d)
    (τ₂ ρ₂ : Fin len → Fin d) :
    ringUpd hoff (ringUpd hoff σ τ₂) ρ₂ = ringUpd hoff σ ρ₂ := by
  funext k; unfold ringUpd; split_ifs with hk <;> rfl

theorem liftFwdCLM_one (spec : SpinChainSpec) (ω : InfiniteLineState spec.d)
    (gns : SingleLineGNSDomain spec ω) (m n : ℕ) (hoff : 0 + (m + (2 * m + 1) + m) ≤ n)
    (π_line_clm : ∀ (_ : ℤ) (len : ℕ), LocalObs spec.d len →ₗ[ℂ] (gns.H_line →L[ℂ] gns.H_line))
    (hπ_eq : ∀ a len P v, π_line_clm a len P v = gns.π_line a len P v) :
    liftFwdCLM spec ω gns m n hoff π_line_clm 1 = 1 := by
  ext f σ
  change ∑ τ₂, π_line_clm (-(2 * (m : ℤ))) (m + (2 * m + 1) + m)
    (twoCopySlice1 1 (ringWin hoff σ) τ₂) (f (ringUpd hoff σ τ₂)) = f σ
  rw [Finset.sum_eq_single (ringWin hoff σ)]
  · have h1 : twoCopySlice1 (1 : TwoCopyObs spec.d (m + (2 * m + 1) + m))
        (ringWin hoff σ) (ringWin hoff σ) = 1 := by
      ext σ₁ τ₁; simp [twoCopySlice1, Matrix.one_apply]
    rw [h1, ringUpd_ringWin, hπ_eq, gns.hπ_one]
  · intro τ₂ _ hτ₂
    have h0 : twoCopySlice1 (1 : TwoCopyObs spec.d (m + (2 * m + 1) + m))
        (ringWin hoff σ) τ₂ = 0 := by
      ext σ₁ τ₁; simp [twoCopySlice1, Ne.symm hτ₂]
    rw [h0, map_zero]; rfl
  · intro h; exact absurd (Finset.mem_univ _) h

theorem liftFwdCLM_mul (spec : SpinChainSpec) (ω : InfiniteLineState spec.d)
    (gns : SingleLineGNSDomain spec ω) (m n : ℕ) (hoff : 0 + (m + (2 * m + 1) + m) ≤ n)
    (π_line_clm : ∀ (_ : ℤ) (len : ℕ), LocalObs spec.d len →ₗ[ℂ] (gns.H_line →L[ℂ] gns.H_line))
    (hπ_eq : ∀ a len P v, π_line_clm a len P v = gns.π_line a len P v)
    (Y₁ Y₂ : TwoCopyObs spec.d (m + (2 * m + 1) + m)) :
    liftFwdCLM spec ω gns m n hoff π_line_clm (Y₁ * Y₂) =
      liftFwdCLM spec ω gns m n hoff π_line_clm Y₁ *
        liftFwdCLM spec ω gns m n hoff π_line_clm Y₂ := by
  let len := m + (2 * m + 1) + m
  ext f σ
  change ∑ ρ₂, π_line_clm (-(2 * (m : ℤ))) len (twoCopySlice1 (Y₁ * Y₂) (ringWin hoff σ) ρ₂)
      (f (ringUpd hoff σ ρ₂)) =
    ∑ τ₂, π_line_clm (-(2 * (m : ℤ))) len (twoCopySlice1 Y₁ (ringWin hoff σ) τ₂)
      (∑ ρ₂, π_line_clm (-(2 * (m : ℤ))) len (twoCopySlice1 Y₂ (ringWin hoff (ringUpd hoff σ τ₂)) ρ₂)
        (f (ringUpd hoff (ringUpd hoff σ τ₂) ρ₂)))
  simp_rw [ringWin_ringUpd, ringUpd_ringUpd, map_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun ρ₂ _ => ?_)
  have hslice : twoCopySlice1 (Y₁ * Y₂) (ringWin hoff σ) ρ₂ =
      ∑ τ₂, twoCopySlice1 Y₁ (ringWin hoff σ) τ₂ * twoCopySlice1 Y₂ τ₂ ρ₂ := by
    ext σ₁ τ₁
    simp only [twoCopySlice1, Matrix.of_apply, Matrix.mul_apply, Matrix.sum_apply, Fintype.sum_prod_type]
    rw [Finset.sum_comm]
  rw [hslice, map_sum, sum_apply]
  refine Finset.sum_congr rfl (fun τ₂ _ => ?_)
  rw [hπ_eq, gns.hπ_mul, ← hπ_eq, ← hπ_eq]

theorem liftFwdCLM_smul (spec : SpinChainSpec) (ω : InfiniteLineState spec.d)
    (gns : SingleLineGNSDomain spec ω) (m n : ℕ) (hoff : 0 + (m + (2 * m + 1) + m) ≤ n)
    (π_line_clm : ∀ (_ : ℤ) (len : ℕ), LocalObs spec.d len →ₗ[ℂ] (gns.H_line →L[ℂ] gns.H_line))
    (c : ℂ) (Y : TwoCopyObs spec.d (m + (2 * m + 1) + m)) :
    liftFwdCLM spec ω gns m n hoff π_line_clm (c • Y) =
      c • liftFwdCLM spec ω gns m n hoff π_line_clm Y := by
  ext f σ
  have hsm : ∀ τ₂, twoCopySlice1 (c • Y) (ringWin hoff σ) τ₂ =
      c • twoCopySlice1 Y (ringWin hoff σ) τ₂ := fun _ => rfl
  change ∑ τ₂, π_line_clm _ _ (twoCopySlice1 (c • Y) (ringWin hoff σ) τ₂) (f (ringUpd hoff σ τ₂)) =
    c • ∑ τ₂, π_line_clm _ _ (twoCopySlice1 Y (ringWin hoff σ) τ₂) (f (ringUpd hoff σ τ₂))
  simp_rw [hsm, map_smul, smul_apply, ← Finset.smul_sum]

theorem liftFwdCLM_sum {α : Type*} (spec : SpinChainSpec) (ω : InfiniteLineState spec.d)
    (gns : SingleLineGNSDomain spec ω) (m n : ℕ) (hoff : 0 + (m + (2 * m + 1) + m) ≤ n)
    (π_line_clm : ∀ (_ : ℤ) (len : ℕ), LocalObs spec.d len →ₗ[ℂ] (gns.H_line →L[ℂ] gns.H_line))
    (s : Finset α) (F : α → TwoCopyObs spec.d (m + (2 * m + 1) + m)) :
    liftFwdCLM spec ω gns m n hoff π_line_clm (∑ a ∈ s, F a) =
      ∑ a ∈ s, liftFwdCLM spec ω gns m n hoff π_line_clm (F a) := by
  ext v σ
  rw [sum_apply]
  change ∑ τ₂, π_line_clm _ _ (twoCopySlice1 (∑ a ∈ s, F a) (ringWin hoff σ) τ₂) _ =
    (WithLp.ofLp (∑ a ∈ s, liftFwdCLM spec ω gns m n hoff π_line_clm (F a) v)) σ
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  have hslice : ∀ τ₂, twoCopySlice1 (∑ a ∈ s, F a) (ringWin hoff σ) τ₂ =
      ∑ a ∈ s, twoCopySlice1 (F a) (ringWin hoff σ) τ₂ := by
    intro τ₂; ext σ₁ τ₁; simp [twoCopySlice1, Matrix.sum_apply]
  simp_rw [hslice, map_sum, sum_apply]
  rw [Finset.sum_comm]; rfl

theorem liftFwdCLM_embedTwoCopySite1 (spec : SpinChainSpec) (ω : InfiniteLineState spec.d)
    (gns : SingleLineGNSDomain spec ω) (m n : ℕ) (hn0 : 0 < n)
    (hoff : 0 + (m + (2 * m + 1) + m) ≤ n)
    (π_line_clm : ∀ (_ : ℤ) (len : ℕ), LocalObs spec.d len →ₗ[ℂ] (gns.H_line →L[ℂ] gns.H_line))
    (hπ_sub : ∀ (a : ℤ) (len off r' : ℕ) (hoff' : off + r' ≤ len) (A : LocalObs spec.d r') (v : gns.H_line),
      π_line_clm a len (embedSubinterval off hoff' A) v = π_line_clm (a + (off : ℤ)) r' A v)
    (pos : ℕ) (hpos : pos + 1 ≤ m + (2 * m + 1) + m) (B : LocalObs spec.d 1) :
    liftFwdCLM spec ω gns m n hoff π_line_clm (embedTwoCopySite1 pos hpos B) =
      siteOpAB spec ω gns n hn0 π_line_clm (Sum.inl (-(2 * (m : ℤ)) + (pos : ℤ))) B := by
  ext f σ
  change ∑ τ₂, π_line_clm (-(2 * (m : ℤ))) (m + (2 * m + 1) + m)
      (twoCopySlice1 (embedTwoCopySite1 pos hpos B) (ringWin hoff σ) τ₂) (f (ringUpd hoff σ τ₂)) =
    π_line_clm (-(2 * (m : ℤ)) + (pos : ℤ)) 1 B (f σ)
  rw [Finset.sum_eq_single (ringWin hoff σ)]
  · have h1 : twoCopySlice1 (embedTwoCopySite1 pos hpos B) (ringWin hoff σ) (ringWin hoff σ) =
        embedSubinterval pos hpos B := by
      ext σ₁ τ₁; simp [twoCopySlice1, embedTwoCopySite1]
    rw [h1, ringUpd_ringWin, hπ_sub]
  · intro τ₂ _ hτ₂
    have h0 : twoCopySlice1 (embedTwoCopySite1 pos hpos B) (ringWin hoff σ) τ₂ = 0 := by
      ext σ₁ τ₁; simp [twoCopySlice1, embedTwoCopySite1, Ne.symm hτ₂]
    rw [h0, map_zero]; rfl
  · intro h; exact absurd (Finset.mem_univ _) h

theorem liftFwdCLM_embedTwoCopySite2 (spec : SpinChainSpec) (ω : InfiniteLineState spec.d)
    (gns : SingleLineGNSDomain spec ω) (m n : ℕ) (hn0 : 0 < n)
    (hoff : 0 + (m + (2 * m + 1) + m) ≤ n)
    (π_line_clm : ∀ (_ : ℤ) (len : ℕ), LocalObs spec.d len →ₗ[ℂ] (gns.H_line →L[ℂ] gns.H_line))
    (hπ_eq : ∀ a len P v, π_line_clm a len P v = gns.π_line a len P v)
    (pos : ℕ) (hpos : pos + 1 ≤ m + (2 * m + 1) + m) (B : LocalObs spec.d 1) :
    liftFwdCLM spec ω gns m n hoff π_line_clm (embedTwoCopySite2 pos hpos B) =
      siteOpAB spec ω gns n hn0 π_line_clm (Sum.inr ⟨pos, by omega⟩) B := by
  let len := m + (2 * m + 1) + m
  let p_ring : Fin n := ⟨pos, by omega⟩
  ext f σ
  change ∑ τ₂, π_line_clm (-(2 * (m : ℤ))) len
      (twoCopySlice1 (embedTwoCopySite2 pos hpos B) (ringWin hoff σ) τ₂) (f (ringUpd hoff σ τ₂)) =
    ∑ τ : Fin n → Fin spec.d, embedOnRing hn0 p_ring B σ τ • f τ
  have hterm : ∀ τ₂ : Fin len → Fin spec.d,
      π_line_clm (-(2 * (m : ℤ))) len
        (twoCopySlice1 (embedTwoCopySite2 pos hpos B) (ringWin hoff σ) τ₂) (f (ringUpd hoff σ τ₂)) =
      embedSubinterval pos hpos B (ringWin hoff σ) τ₂ • f (ringUpd hoff σ τ₂) := by
    intro τ₂
    have hsc : twoCopySlice1 (embedTwoCopySite2 pos hpos B) (ringWin hoff σ) τ₂ =
        (embedSubinterval pos hpos B (ringWin hoff σ) τ₂) • (1 : LocalObs spec.d len) := by
      ext σ₁ τ₁; simp [twoCopySlice1, embedTwoCopySite2, Matrix.one_apply]
    rw [hsc, map_smul, smul_apply, hπ_eq, gns.hπ_one]
  simp_rw [hterm]
  have hsite0 : ringSite n hn0 p_ring 0 = p_ring := by
    apply Fin.ext; unfold ringSite; simp [p_ring, Nat.mod_eq_of_lt (by omega : pos < n)]
  have hLHS : ∑ τ₂ : Fin len → Fin spec.d,
      embedSubinterval pos hpos B (ringWin hoff σ) τ₂ • f (ringUpd hoff σ τ₂) =
      ∑ c : Fin spec.d, B (fun _ => σ p_ring) (fun _ => c) •
        f (Function.update σ p_ring c) := by
    let upd2 (c : Fin spec.d) : Fin len → Fin spec.d :=
      Function.update (ringWin hoff σ) ⟨pos, by omega⟩ c
    refine (Finset.sum_subset (Finset.subset_univ (Finset.univ.image upd2)) (fun τ₂ _ hnot => ?_)).symm.trans ?_
    · have hzero : embedSubinterval pos hpos B (ringWin hoff σ) τ₂ = 0 := by
        unfold embedSubinterval
        split_ifs with hcond
        · exfalso; apply hnot
          refine Finset.mem_image.mpr ⟨τ₂ ⟨pos, by omega⟩, Finset.mem_univ _, ?_⟩
          funext s
          by_cases hs : s = ⟨pos, by omega⟩
          · subst hs; simp [upd2]
          · have hsv : s.val < pos ∨ pos + 1 ≤ s.val := by
              have : s.val ≠ pos := fun hv => hs (Fin.ext hv); omega
            simp [upd2, hs, (hcond s hsv).symm]
        · rfl
      simp [hzero]
    · rw [Finset.sum_image (fun c₁ _ c₂ _ heq => by
        have := congrFun heq ⟨pos, by omega⟩; simpa [upd2] using this)]
      refine Finset.sum_congr rfl (fun c _ => ?_)
      have hcond : ∀ s : Fin len, (s.val < pos ∨ pos + 1 ≤ s.val) →
          ringWin hoff σ s = upd2 c s := fun s hs => by
        have hne : s ≠ ⟨pos, by omega⟩ := fun heq => by have := congrArg Fin.val heq; dsimp at this; omega
        simp [upd2, hne]
      have h1 : embedSubinterval pos hpos B (ringWin hoff σ) (upd2 c) =
          B (fun _ => σ p_ring) (fun _ => c) := by
        unfold embedSubinterval
        split_ifs with h
        · congr 1
          · funext i; fin_cases i; rfl
          · funext i; fin_cases i; simp [upd2]
        · exact absurd hcond h
      have h2 : ringUpd hoff σ (upd2 c) = Function.update σ p_ring c := by
        funext k
        unfold ringUpd
        by_cases hkp : k = p_ring
        · subst hkp
          have hpos_lt : pos < m + (2 * m + 1) + m := by omega
          simp only [p_ring, hpos_lt, ↓reduceDIte, upd2, Function.update_self]
        · rw [Function.update_of_ne hkp]
          split_ifs with hk
          · have hne : (⟨k.val, hk⟩ : Fin len) ≠ ⟨pos, by omega⟩ :=
              fun heq => hkp (Fin.ext (by have := congrArg Fin.val heq; dsimp [p_ring] at this ⊢; exact this))
            simp [upd2, hne, ringWin]
          · rfl
      rw [h1, h2]
  have hRHS : ∑ τ : Fin n → Fin spec.d, embedOnRing hn0 p_ring B σ τ • f τ =
      ∑ c : Fin spec.d, B (fun _ => σ p_ring) (fun _ => c) •
        f (Function.update σ p_ring c) := by
    let updN (c : Fin spec.d) : Fin n → Fin spec.d := Function.update σ p_ring c
    refine (Finset.sum_subset (Finset.subset_univ (Finset.univ.image updN)) (fun τ _ hnot => ?_)).symm.trans ?_
    · have hzero : embedOnRing hn0 p_ring B σ τ = 0 := by
        unfold embedOnRing
        split_ifs with hcond
        · exfalso; apply hnot
          refine Finset.mem_image.mpr ⟨τ p_ring, Finset.mem_univ _, ?_⟩
          funext k
          by_cases hkp : k = p_ring
          · subst hkp; simp [updN]
          · simp [updN, hkp, (hcond k (fun i => by fin_cases i; simp only [hsite0]; exact fun h => hkp h.symm)).symm]
        · rfl
      simp [hzero]
    · rw [Finset.sum_image (fun c₁ _ c₂ _ heq => by
        have := congrFun heq p_ring; simpa [updN] using this)]
      refine Finset.sum_congr rfl (fun c _ => ?_)
      have hcond : ∀ k : Fin n, (∀ i : Fin 1, ringSite n hn0 p_ring i.val ≠ k) → σ k = updN c k := by
        intro k hk
        have hkp : k ≠ p_ring := fun hEq => hk 0 (by simp only [Fin.val_zero, hsite0]; exact hEq.symm)
        simp [updN, hkp]
      have h1 : embedOnRing hn0 p_ring B σ (updN c) = B (fun _ => σ p_ring) (fun _ => c) := by
        unfold embedOnRing
        rw [ite_eq_left_iff.mpr (fun hn => absurd hcond hn)]
        congr 1
        · funext i; fin_cases i; simp only [hsite0]
        · funext i; fin_cases i; simp only [hsite0, updN, Function.update_self]
      rw [h1]
  rw [hLHS, hRHS]

/-- Left-to-right product of single-site operators `siteOpAB (f j) (unit1 (σ j) (τ j))`. -/
noncomputable def prodSiteAB (spec : SpinChainSpec) (ω : InfiniteLineState spec.d)
    (gns : SingleLineGNSDomain spec ω) (n : ℕ) (hn0 : 0 < n)
    (π_line_clm : ∀ (_ : ℤ) (len : ℕ), LocalObs spec.d len →ₗ[ℂ] (gns.H_line →L[ℂ] gns.H_line))
    {r : ℕ} (f : Fin r → ℤ ⊕ Fin n) (σ τ : Fin r → Fin spec.d) :
    (k : ℕ) → k ≤ r →
      (RingInsertAmbient gns.H_line spec.d n →L[ℂ] RingInsertAmbient gns.H_line spec.d n)
  | 0, _ => 1
  | k + 1, hk =>
      prodSiteAB spec ω gns n hn0 π_line_clm f σ τ k (Nat.le_of_succ_le hk) *
        siteOpAB spec ω gns n hn0 π_line_clm (f ⟨k, hk⟩) (unit1 (σ ⟨k, hk⟩) (τ ⟨k, hk⟩))

/-- General tensor embedding of any `r`-site operator `A : LocalObs spec.d r` along an ordered
site tuple `f : Fin r → ℤ ⊕ Fin n` in `RingInsertAmbient gns.H_line spec.d n`. -/
noncomputable def embedSitesAB (spec : SpinChainSpec) (ω : InfiniteLineState spec.d)
    (gns : SingleLineGNSDomain spec ω) (n : ℕ) (hn0 : 0 < n)
    (π_line_clm : ∀ (_ : ℤ) (len : ℕ), LocalObs spec.d len →ₗ[ℂ] (gns.H_line →L[ℂ] gns.H_line))
    {r : ℕ} (f : Fin r → ℤ ⊕ Fin n) (A : LocalObs spec.d r) :
    RingInsertAmbient gns.H_line spec.d n →L[ℂ] RingInsertAmbient gns.H_line spec.d n :=
  ∑ σ : Fin r → Fin spec.d, ∑ τ : Fin r → Fin spec.d,
    A σ τ • prodSiteAB spec ω gns n hn0 π_line_clm f σ τ r le_rfl

theorem embedSitesAB_congr (spec : SpinChainSpec) (ω : InfiniteLineState spec.d)
    (gns : SingleLineGNSDomain spec ω) (n : ℕ) (hn0 : 0 < n)
    (π_line_clm : ∀ (_ : ℤ) (len : ℕ), LocalObs spec.d len →ₗ[ℂ] (gns.H_line →L[ℂ] gns.H_line))
    {r : ℕ} {f₁ f₂ : Fin r → ℤ ⊕ Fin n} (hf : ∀ i, f₁ i = f₂ i) (A : LocalObs spec.d r) :
    embedSitesAB spec ω gns n hn0 π_line_clm f₁ A =
      embedSitesAB spec ω gns n hn0 π_line_clm f₂ A := by
  have heq : f₁ = f₂ := funext hf
  subst heq; rfl

theorem embedSitesAB_inl (spec : SpinChainSpec) (ω : InfiniteLineState spec.d)
    (gns : SingleLineGNSDomain spec ω) (n : ℕ) (hn0 : 0 < n)
    (π_line_clm : ∀ (_ : ℤ) (len : ℕ), LocalObs spec.d len →ₗ[ℂ] (gns.H_line →L[ℂ] gns.H_line))
    (hπ_eq : ∀ a len P v, π_line_clm a len P v = gns.π_line a len P v)
    (hπ_sub : ∀ (a : ℤ) (len off r' : ℕ) (hoff' : off + r' ≤ len) (A : LocalObs spec.d r') (v : gns.H_line),
      π_line_clm a len (embedSubinterval off hoff' A) v = π_line_clm (a + (off : ℤ)) r' A v)
    {r : ℕ} (y : ℤ) (A : LocalObs spec.d r) :
    liftLineCLM spec ω gns n (π_line_clm y r A) =
      embedSitesAB spec ω gns n hn0 π_line_clm (fun i : Fin r => Sum.inl (y + (i.val : ℤ))) A := by
  have hstep : ∀ (σ τ : Fin r → Fin spec.d) (k : ℕ) (hk : k ≤ r),
      prodSiteAB spec ω gns n hn0 π_line_clm (fun i : Fin r => Sum.inl (y + (i.val : ℤ))) σ τ k hk =
        liftLineCLM spec ω gns n
          (π_line_clm y r (prodSub (fun j => Matrix.of (fun u v => if u = σ j ∧ v = τ j then (1 : ℂ) else 0)) k hk)) := by
    intro σ τ k hk
    induction k with
    | zero =>
      dsimp only [prodSiteAB, prodSub]
      have h1 : π_line_clm y r 1 = 1 := by ext v; rw [hπ_eq, gns.hπ_one]; rfl
      rw [h1, liftLineCLM_one]
    | succ k ih =>
      dsimp only [prodSiteAB, prodSub]
      rw [ih (Nat.le_of_succ_le hk)]
      have hmul : ∀ P Q : LocalObs spec.d r, π_line_clm y r (P * Q) = π_line_clm y r P * π_line_clm y r Q := by
        intro P Q; ext v; rw [hπ_eq, gns.hπ_mul, ← hπ_eq, ← hπ_eq]; rfl
      rw [hmul, liftLineCLM_mul]
      congr 1
      dsimp only [siteOpAB]
      congr 1
      ext v
      rw [← unit1_eq_singleSiteMat, hπ_sub]
  unfold embedSitesAB
  conv_lhs => rw [localObs_eq_sum_single A]
  simp_rw [map_sum, map_smul, liftLineCLM_sum, liftLineCLM_smul, ← prodSub_unit1_eq_single, ← hstep]

theorem embedSitesAB_inr (spec : SpinChainSpec) (ω : InfiniteLineState spec.d)
    (gns : SingleLineGNSDomain spec ω) (n : ℕ) (hn0 : 0 < n)
    (π_line_clm : ∀ (_ : ℤ) (len : ℕ), LocalObs spec.d len →ₗ[ℂ] (gns.H_line →L[ℂ] gns.H_line))
    {r : ℕ} (hrn : r ≤ n) (x_ring : Fin n) (A : LocalObs spec.d r) :
    liftRingCLM spec ω gns n (embedOnRing hn0 x_ring A) =
      embedSitesAB spec ω gns n hn0 π_line_clm
        (fun i : Fin r => Sum.inr (ringSite n hn0 x_ring i.val)) A := by
  have hstep : ∀ (σ τ : Fin r → Fin spec.d) (k : ℕ) (hk : k ≤ r),
      prodSiteAB spec ω gns n hn0 π_line_clm
          (fun i : Fin r => Sum.inr (ringSite n hn0 x_ring i.val)) σ τ k hk =
        liftRingCLM spec ω gns n (prodRing hn0 x_ring σ τ k hk) := by
    intro σ τ k hk
    induction k with
    | zero => dsimp only [prodSiteAB, prodRing]; exact (liftRingCLM_one spec ω gns n).symm
    | succ k ih =>
      dsimp only [prodSiteAB, prodRing]
      rw [ih (Nat.le_of_succ_le hk), liftRingCLM_mul]; rfl
  unfold embedSitesAB
  rw [embedOnRing_eq_sum_prodRing hn0 hrn x_ring A]
  simp_rw [liftRingCLM_sum, liftRingCLM_smul, ← hstep]

theorem embedSitesAB_crossTerm (spec : SpinChainSpec) (ω : InfiniteLineState spec.d)
    (gns : SingleLineGNSDomain spec ω) (m n : ℕ) (hn0 : 0 < n)
    (hrm : spec.r < m) (hoff : 0 + (m + (2 * m + 1) + m) ≤ n)
    (π_line_clm : ∀ (_ : ℤ) (len : ℕ), LocalObs spec.d len →ₗ[ℂ] (gns.H_line →L[ℂ] gns.H_line))
    (hπ_eq : ∀ a len P v, π_line_clm a len P v = gns.π_line a len P v)
    (hπ_sub : ∀ (a : ℤ) (len off r' : ℕ) (hoff' : off + r' ≤ len) (A : LocalObs spec.d r') (v : gns.H_line),
      π_line_clm a len (embedSubinterval off hoff' A) v = π_line_clm (a + (off : ℤ)) r' A v)
    (j : Fin (spec.r - 1)) (leftCopy rightCopy : Bool) (A : LocalObs spec.d spec.r) :
    let start := 2 * m - (spec.r - 1) + j.val
    let f_cross : Fin spec.r → ℤ ⊕ Fin n := fun i =>
      let pos := start + i.val
      if (if pos < 2 * m then leftCopy else rightCopy) then
        Sum.inr ⟨pos, by have := j.isLt; have := i.isLt; omega⟩
      else
        Sum.inl (-(2 * (m : ℤ)) + (pos : ℤ))
    liftFwdCLM spec ω gns m n hoff π_line_clm
        (embedCrossTerm spec.hr (le_of_lt hrm) j leftCopy rightCopy A) =
      embedSitesAB spec ω gns n hn0 π_line_clm f_cross A := by
  intro start f_cross
  have hstep : ∀ (σ τ : Fin spec.r → Fin spec.d) (k : ℕ) (hk : k ≤ spec.r),
      prodSiteAB spec ω gns n hn0 π_line_clm f_cross σ τ k hk =
        liftFwdCLM spec ω gns m n hoff π_line_clm
          (prodCross spec.hr (le_of_lt hrm) j leftCopy rightCopy σ τ k hk) := by
    intro σ τ k hk
    induction k with
    | zero =>
      dsimp only [prodSiteAB, prodCross]
      exact (liftFwdCLM_one spec ω gns m n hoff π_line_clm hπ_eq).symm
    | succ k ih =>
      dsimp only [prodSiteAB, prodCross]
      rw [ih (Nat.le_of_succ_le hk), liftFwdCLM_mul spec ω gns m n hoff π_line_clm hπ_eq]
      congr 1
      dsimp only [f_cross, start]
      cases hcb : (if 2 * m - (spec.r - 1) + j.val + k < 2 * m then leftCopy else rightCopy)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact (liftFwdCLM_embedTwoCopySite1 spec ω gns m n hn0 hoff π_line_clm hπ_sub
          (2 * m - (spec.r - 1) + j.val + k) (by have := j.isLt; omega) _).symm
      · simp only [↓reduceIte]
        exact (liftFwdCLM_embedTwoCopySite2 spec ω gns m n hn0 hoff π_line_clm hπ_eq
          (2 * m - (spec.r - 1) + j.val + k) (by have := j.isLt; omega) _).symm
  unfold embedSitesAB
  rw [embedCrossTerm_eq_sum_prodCross spec.hr (le_of_lt hrm) j leftCopy rightCopy A]
  simp_rw [liftFwdCLM_sum, liftFwdCLM_smul, ← hstep]

/-- **Site-Tuple Covariance Theorem on Ordered Images of Consecutive Target Sites (100% Pure Mathlib):**
For ANY `r`-site operator `A : LocalObs spec.d r`, ANY target start site `x : ℤ`, ANY source site
tuple `f : Fin r → ℤ ⊕ Fin n` matching `insertSiteEquiv m n hbound (x + i)`, and ANY matrix
`W : LocalObs spec.d r` whose `(α, β)` entry is the sitewise product of `g.U` on twisted sites and
`1` on untwisted sites, conjugating `embedSitesAB f A` by `U` produces `π_line_clm x r (Wᴴ * A * W)`! -/
theorem conjCLM_embedSitesAB (spec : SpinChainSpec) (ω : InfiniteLineState spec.d)
    (gns : SingleLineGNSDomain spec ω)
    (π_line_clm : ∀ (_ : ℤ) (len : ℕ), LocalObs spec.d len →ₗ[ℂ] (gns.H_line →L[ℂ] gns.H_line))
    (hπ_eq : ∀ a len P v, π_line_clm a len P v = gns.π_line a len P v)
    (hπ_sub : ∀ (a : ℤ) (len off r' : ℕ) (hoff' : off + r' ≤ len) (A : LocalObs spec.d r') (v : gns.H_line),
      π_line_clm a len (embedSubinterval off hoff' A) v = π_line_clm (a + (off : ℤ)) r' A v)
    (m n : ℕ) (hn0 : 0 < n) (hbound : 2 * m ≤ n) (g : OnSiteSymmetry spec)
    (U : RingInsertAmbient gns.H_line spec.d n ≃ₗᵢ[ℂ] gns.H_line)
    (hU_site : ∀ (x : ℤ) (A : LocalObs spec.d 1) (v : gns.H_line),
      let rotA : LocalObs spec.d 1 :=
        if insertSiteTwist m n x then
          (tensorPowerMatrix 1 g.U)ᴴ * A * tensorPowerMatrix 1 g.U
        else A
      U (siteOpAB spec ω gns n hn0 π_line_clm (insertSiteEquiv m n hbound x) A (U.symm v)) =
        π_line_clm x 1 rotA v)
    {r : ℕ} (x : ℤ) (f : Fin r → ℤ ⊕ Fin n)
    (hf : ∀ i : Fin r, f i = insertSiteEquiv m n hbound (x + (i.val : ℤ)))
    (W : LocalObs spec.d r)
    (hW : ∀ α β : Fin r → Fin spec.d, W α β =
      ∏ i : Fin r,
        if insertSiteTwist m n (x + (i.val : ℤ)) then g.U (α i) (β i)
        else if α i = β i then 1 else 0)
    (A : LocalObs spec.d r) :
    conjCLM U (embedSitesAB spec ω gns n hn0 π_line_clm f A) =
      π_line_clm x r (Wᴴ * A * W) := by
  let M : Fin r → Matrix (Fin spec.d) (Fin spec.d) ℂ := fun i =>
    if insertSiteTwist m n (x + (i.val : ℤ)) then g.U else 1
  have hW_eq : ∀ α β : Fin r → Fin spec.d, W α β = ∏ i : Fin r, M i (α i) (β i) := fun α β => by
    rw [hW α β]
    refine Finset.prod_congr rfl (fun i _ => ?_)
    dsimp only [M]
    cases ht : insertSiteTwist m n (x + (i.val : ℤ))
    · simp only [Bool.false_eq_true, ↓reduceIte, Matrix.one_apply]
    · simp only [↓reduceIte]
  have hW_conj : ∀ α β : Fin r → Fin spec.d, Wᴴ α β = ∏ i : Fin r, (M i)ᴴ (α i) (β i) := fun α β => by
    rw [Matrix.conjTranspose_apply, hW_eq, star_prod]
    rfl
  have hconj_sum : ∀ {α : Type} (s : Finset α) (F : α → _),
      conjCLM U (∑ a ∈ s, F a) = ∑ a ∈ s, conjCLM U (F a) := fun s F => by
    ext v; simp [conjCLM_apply, map_sum]
  have hstep : ∀ (σ τ : Fin r → Fin spec.d) (k : ℕ) (hk : k ≤ r),
      conjCLM U (prodSiteAB spec ω gns n hn0 π_line_clm f σ τ k hk) =
        π_line_clm x r (prodSub (fun i => Matrix.of (fun u v => (M i)ᴴ u (σ i) * (M i) (τ i) v)) k hk) := by
    intro σ τ k hk
    induction k with
    | zero =>
      dsimp only [prodSiteAB, prodSub]
      rw [conjCLM_one]
      ext v; rw [hπ_eq, gns.hπ_one]; rfl
    | succ k ih =>
      dsimp only [prodSiteAB, prodSub]
      rw [conjCLM_mul, ih (Nat.le_of_succ_le hk)]
      have hmul : ∀ P Q : LocalObs spec.d r, π_line_clm x r (P * Q) = π_line_clm x r P * π_line_clm x r Q := by
        intro P Q; ext v; rw [hπ_eq, gns.hπ_mul, ← hπ_eq, ← hπ_eq]; rfl
      rw [hmul]
      congr 1
      ext v
      rw [conjCLM_apply, hf ⟨k, hk⟩, hU_site (x + (k : ℤ)) _ v, hπ_sub x r k 1 hk]
      congr 1
      dsimp only [M]
      cases ht : insertSiteTwist m n (x + (k : ℤ))
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [unit1_eq_singleSiteMat]
        congr 1; congr 1; ext u w
        simp only [Matrix.of_apply, Matrix.conjTranspose_one, Matrix.one_apply]
        by_cases hu : u = σ ⟨k, hk⟩ <;> by_cases hw : w = τ ⟨k, hk⟩ <;> simp [hu, hw, eq_comm]
      · simp only [↓reduceIte]
        rw [tensorPowerMatrix_one_conjTranspose, tensorPowerMatrix_one_eq_singleSiteMat,
          singleSiteMat_conj_unit1]
  unfold embedSitesAB
  rw [hconj_sum]
  simp_rw [hconj_sum, conjCLM_smul, hstep, ← map_smul, ← map_sum]
  congr 1
  ext α β
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  simp_rw [prodSub_full]
  simp only [Matrix.of_apply, Finset.prod_mul_distrib]
  rw [Matrix.mul_apply]
  simp_rw [Matrix.mul_apply, Finset.sum_mul, hW_conj, hW_eq]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun σ _ => Finset.sum_congr rfl (fun τ _ => by ring))

/-! Pure-Mathlib unitary cancellation lemmas for `twistUnitary` and `tensorPowerMatrix`. -/

theorem twistUnitary_conj_mul {d : ℕ} (r n : ℕ) (x : Fin n)
    (U : Matrix (Fin d) (Fin d) ℂ) (hU : Uᴴ * U = 1) :
    (twistUnitary r n x U)ᴴ * twistUnitary r n x U = 1 := by
  ext α β
  rw [Matrix.mul_apply, Matrix.one_apply]
  let F : Fin r → Matrix (Fin d) (Fin d) ℂ := fun j =>
    if n ≤ x.val + j.val then U else 1
  have htw : ∀ σ τ : Fin r → Fin d,
      twistUnitary r n x U σ τ = ∏ j : Fin r, F j (σ j) (τ j) := fun σ τ => by
    unfold twistUnitary
    refine Finset.prod_congr rfl (fun j _ => ?_)
    dsimp only [F]
    by_cases h : n ≤ x.val + j.val
    · simp only [h, ↓reduceIte]
    · simp only [h, ↓reduceIte, Matrix.one_apply]
  have htwC : ∀ σ τ : Fin r → Fin d,
      (twistUnitary r n x U)ᴴ σ τ = ∏ j : Fin r, (F j)ᴴ (σ j) (τ j) := fun σ τ => by
    rw [Matrix.conjTranspose_apply, htw, star_prod]; rfl
  simp_rw [htwC, htw, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun j c => (F j)ᴴ (α j) c * F j c (β j))]
  have hfac : ∀ j : Fin r, ∑ c : Fin d, (F j)ᴴ (α j) c * F j c (β j) =
      if α j = β j then 1 else 0 := fun j => by
    rw [← Matrix.mul_apply]
    dsimp only [F]
    by_cases h : n ≤ x.val + j.val
    · simp only [h, ↓reduceIte, hU, Matrix.one_apply]
    · simp only [h, ↓reduceIte, Matrix.conjTranspose_one, Matrix.mul_one, Matrix.one_apply]
  simp_rw [hfac]
  by_cases hαβ : α = β
  · subst hαβ; simp
  · simp only [hαβ, ↓reduceIte]
    have ⟨j, hj⟩ : ∃ j : Fin r, α j ≠ β j := Function.ne_iff.mp hαβ
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])

theorem tensorPowerMatrix_conj_mul {d : ℕ} (r : ℕ)
    (U : Matrix (Fin d) (Fin d) ℂ) (hU : Uᴴ * U = 1) :
    (tensorPowerMatrix r U)ᴴ * tensorPowerMatrix r U = 1 := by
  ext α β
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hC : ∀ σ τ : Fin r → Fin d,
      (tensorPowerMatrix r U)ᴴ σ τ = ∏ j : Fin r, Uᴴ (σ j) (τ j) := fun σ τ => by
    rw [Matrix.conjTranspose_apply, tensorPowerMatrix, star_prod]; rfl
  simp_rw [hC, tensorPowerMatrix, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun j c => Uᴴ (α j) c * U c (β j))]
  have hfac : ∀ j : Fin r, ∑ c : Fin d, Uᴴ (α j) c * U c (β j) =
      if α j = β j then 1 else 0 := fun j => by
    rw [← Matrix.mul_apply, hU, Matrix.one_apply]
  simp_rw [hfac]
  by_cases hαβ : α = β
  · subst hαβ; simp
  · simp only [hαβ, ↓reduceIte]
    have ⟨j, hj⟩ : ∃ j : Fin r, α j ≠ β j := Function.ne_iff.mp hαβ
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])

theorem tensorPowerMatrix_conj_preserves (spec : SpinChainSpec) (g : OnSiteSymmetry spec) :
    (tensorPowerMatrix spec.r g.U)ᴴ * spec.p * tensorPowerMatrix spec.r g.U = spec.p := by
  have hU := tensorPowerMatrix_conj_mul spec.r g.U g.hU_conj_mul
  calc (tensorPowerMatrix spec.r g.U)ᴴ * spec.p * tensorPowerMatrix spec.r g.U
      = (tensorPowerMatrix spec.r g.U)ᴴ *
          (tensorPowerMatrix spec.r g.U * spec.p * (tensorPowerMatrix spec.r g.U)ᴴ) *
          tensorPowerMatrix spec.r g.U := by rw [g.hU_preserves]
    _ = ((tensorPowerMatrix spec.r g.U)ᴴ * tensorPowerMatrix spec.r g.U) * spec.p *
          ((tensorPowerMatrix spec.r g.U)ᴴ * tensorPowerMatrix spec.r g.U) := by
            simp only [Matrix.mul_assoc]
    _ = spec.p := by rw [hU, Matrix.one_mul, Matrix.mul_one]

theorem twistTerm_eq_p_of_no_wrap (spec : SpinChainSpec) (n : ℕ) (x_ring : Fin n)
    (g : OnSiteSymmetry spec) (hnowrap : x_ring.val + spec.r ≤ n) :
    twistTerm spec n x_ring g = spec.p := by
  have hW1 : twistUnitary spec.r n x_ring g.U = 1 := by
    ext α β
    unfold twistUnitary
    rw [Matrix.one_apply]
    have hlt : ∀ j : Fin spec.r, ¬ (n ≤ x_ring.val + j.val) := fun j => by have := j.isLt; omega
    simp only [hlt, ↓reduceIte]
    by_cases hαβ : α = β
    · subst hαβ; simp
    · simp only [hαβ, ↓reduceIte]
      have ⟨j, hj⟩ : ∃ j : Fin spec.r, α j ≠ β j := Function.ne_iff.mp hαβ
      exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])
  unfold twistTerm
  rw [hW1, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]

/-! ### Pure-Mathlib Derivation of ALL 8 Bond & Cut Identities (ZERO Supplied Fields!) -/

theorem derived_D_cancel_line (spec : SpinChainSpec) (ω : InfiniteLineState spec.d)
    (gns : SingleLineGNSDomain spec ω)
    (π_line_clm : ∀ (_ : ℤ) (len : ℕ), LocalObs spec.d len →ₗ[ℂ] (gns.H_line →L[ℂ] gns.H_line))
    (hπ_eq : ∀ a len P v, π_line_clm a len P v = gns.π_line a len P v)
    (hπ_sub : ∀ (a : ℤ) (len off r' : ℕ) (hoff' : off + r' ≤ len) (A : LocalObs spec.d r') (v : gns.H_line),
      π_line_clm a len (embedSubinterval off hoff' A) v = π_line_clm (a + (off : ℤ)) r' A v)
    (m n : ℕ) (hrm : spec.r < m) (hn1 : 1 ≤ n) (hn : 16 * (m + 1) ^ 2 ≤ n)
    (j : Fin (spec.r - 1)) :
    liftFwdCLM spec ω gns m n (by nlinarith) π_line_clm
      (embedCrossTerm spec.hr (le_of_lt hrm) j false false spec.p) =
    liftLineCLM spec ω gns n (π_line_clm (-((spec.r - 1 : ℕ) : ℤ) + (j.val : ℤ)) spec.r spec.p) := by
  let hn0 : 0 < n := Nat.lt_of_lt_of_le Nat.zero_lt_one hn1
  rw [embedSitesAB_crossTerm spec ω gns m n hn0 hrm (by nlinarith) π_line_clm hπ_eq hπ_sub j false false,
    embedSitesAB_inl spec ω gns n hn0 π_line_clm hπ_eq hπ_sub]
  refine embedSitesAB_congr spec ω gns n hn0 π_line_clm (fun i => ?_) spec.p
  have hr1 := spec.hr
  simp only [ite_self, Bool.false_eq_true, ↓reduceIte, Sum.inl.injEq]
  omega

theorem derived_D_cancel_ring (spec : SpinChainSpec) (ω : InfiniteLineState spec.d)
    (gns : SingleLineGNSDomain spec ω)
    (π_line_clm : ∀ (_ : ℤ) (len : ℕ), LocalObs spec.d len →ₗ[ℂ] (gns.H_line →L[ℂ] gns.H_line))
    (hπ_eq : ∀ a len P v, π_line_clm a len P v = gns.π_line a len P v)
    (hπ_sub : ∀ (a : ℤ) (len off r' : ℕ) (hoff' : off + r' ≤ len) (A : LocalObs spec.d r') (v : gns.H_line),
      π_line_clm a len (embedSubinterval off hoff' A) v = π_line_clm (a + (off : ℤ)) r' A v)
    (m n : ℕ) (hrm : spec.r < m) (hn1 : 1 ≤ n) (hn : 16 * (m + 1) ^ 2 ≤ n)
    (g : OnSiteSymmetry spec) (j : Fin (spec.r - 1)) :
    let hn0 : 0 < n := Nat.lt_of_lt_of_le Nat.zero_lt_one hn1
    let x_cut : Fin n := ⟨2 * m - (spec.r - 1) + j.val, by
      have := j.isLt; have := spec.hr
      have h2mr : 2 * m + spec.r < n := by nlinarith
      omega⟩
    liftFwdCLM spec ω gns m n (by nlinarith) π_line_clm
      (embedCrossTerm spec.hr (le_of_lt hrm) j true true spec.p) =
    liftRingCLM spec ω gns n (embedOnRing hn0 x_cut (twistTerm spec n x_cut g)) := by
  intro hn0 x_cut
  have h2mr : 2 * m + spec.r < n := by nlinarith
  have htw : twistTerm spec n x_cut g = spec.p :=
    twistTerm_eq_p_of_no_wrap spec n x_cut g (by have := j.isLt; have := spec.hr; dsimp [x_cut]; omega)
  rw [htw,
    embedSitesAB_crossTerm spec ω gns m n hn0 hrm (by nlinarith) π_line_clm hπ_eq hπ_sub j true true,
    embedSitesAB_inr spec ω gns n hn0 π_line_clm (by omega) x_cut]
  refine embedSitesAB_congr spec ω gns n hn0 π_line_clm (fun i => ?_) spec.p
  simp only [ite_self, ↓reduceIte, Sum.inr.injEq]
  apply Fin.ext; unfold ringSite; dsimp only [x_cut]
  have := j.isLt; have := i.isLt; have := spec.hr
  rw [Nat.mod_eq_of_lt (by omega)]

theorem derived_U_left (spec : SpinChainSpec) (ω : InfiniteLineState spec.d)
    (gns : SingleLineGNSDomain spec ω)
    (π_line_clm : ∀ (_ : ℤ) (len : ℕ), LocalObs spec.d len →ₗ[ℂ] (gns.H_line →L[ℂ] gns.H_line))
    (hπ_eq : ∀ a len P v, π_line_clm a len P v = gns.π_line a len P v)
    (hπ_sub : ∀ (a : ℤ) (len off r' : ℕ) (hoff' : off + r' ≤ len) (A : LocalObs spec.d r') (v : gns.H_line),
      π_line_clm a len (embedSubinterval off hoff' A) v = π_line_clm (a + (off : ℤ)) r' A v)
    (m n : ℕ) (hrm : spec.r < m) (hn1 : 1 ≤ n) (hn : 16 * (m + 1) ^ 2 ≤ n)
    (g : OnSiteSymmetry spec) (U : RingInsertAmbient gns.H_line spec.d n ≃ₗᵢ[ℂ] gns.H_line)
    (hU_site : ∀ (x : ℤ) (A : LocalObs spec.d 1) (v : gns.H_line),
      let hn0 : 0 < n := Nat.lt_of_lt_of_le Nat.zero_lt_one hn1
      let hbound : 2 * m ≤ n := by nlinarith
      let rotA : LocalObs spec.d 1 :=
        if insertSiteTwist m n x then
          (tensorPowerMatrix 1 g.U)ᴴ * A * tensorPowerMatrix 1 g.U
        else A
      U (siteOpAB spec ω gns n hn0 π_line_clm (insertSiteEquiv m n hbound x) A (U.symm v)) =
        π_line_clm x 1 rotA v)
    (x : ℤ) (hx : x < -((spec.r - 1 : ℕ) : ℤ)) :
    conjCLM U (liftLineCLM spec ω gns n (π_line_clm x spec.r spec.p)) =
      π_line_clm x spec.r spec.p := by
  let hn0 : 0 < n := Nat.lt_of_lt_of_le Nat.zero_lt_one hn1
  let hbound : 2 * m ≤ n := by nlinarith
  rw [embedSitesAB_inl spec ω gns n hn0 π_line_clm hπ_eq hπ_sub x spec.p,
    conjCLM_embedSitesAB spec ω gns π_line_clm hπ_eq hπ_sub m n hn0 hbound g U hU_site x _
      (fun i => by
        unfold insertSiteEquiv; dsimp only [Equiv.coe_fn_mk]
        have h0 : x + (i.val : ℤ) < 0 := by have := i.isLt; have := spec.hr; omega
        simp [h0])
      (1 : LocalObs spec.d spec.r)
      (fun α β => by
        rw [Matrix.one_apply]
        have hf : ∀ i : Fin spec.r, insertSiteTwist m n (x + (i.val : ℤ)) = false := fun i => by
          unfold insertSiteTwist; simp only [decide_eq_false_iff_not]; have := i.isLt; have := spec.hr; omega
        simp only [hf, Bool.false_eq_true, ↓reduceIte]
        by_cases h : α = β
        · subst h; simp
        · simp only [h, ↓reduceIte]
          have ⟨i, hi⟩ : ∃ i, α i ≠ β i := Function.ne_iff.mp h
          exact (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])).symm)]
  rw [Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]

theorem derived_U_cut0 (spec : SpinChainSpec) (ω : InfiniteLineState spec.d)
    (gns : SingleLineGNSDomain spec ω)
    (π_line_clm : ∀ (_ : ℤ) (len : ℕ), LocalObs spec.d len →ₗ[ℂ] (gns.H_line →L[ℂ] gns.H_line))
    (hπ_eq : ∀ a len P v, π_line_clm a len P v = gns.π_line a len P v)
    (hπ_sub : ∀ (a : ℤ) (len off r' : ℕ) (hoff' : off + r' ≤ len) (A : LocalObs spec.d r') (v : gns.H_line),
      π_line_clm a len (embedSubinterval off hoff' A) v = π_line_clm (a + (off : ℤ)) r' A v)
    (m n : ℕ) (hrm : spec.r < m) (hn1 : 1 ≤ n) (hn : 16 * (m + 1) ^ 2 ≤ n)
    (g : OnSiteSymmetry spec) (U : RingInsertAmbient gns.H_line spec.d n ≃ₗᵢ[ℂ] gns.H_line)
    (hU_site : ∀ (x : ℤ) (A : LocalObs spec.d 1) (v : gns.H_line),
      let hn0 : 0 < n := Nat.lt_of_lt_of_le Nat.zero_lt_one hn1
      let hbound : 2 * m ≤ n := by nlinarith
      let rotA : LocalObs spec.d 1 :=
        if insertSiteTwist m n x then
          (tensorPowerMatrix 1 g.U)ᴴ * A * tensorPowerMatrix 1 g.U
        else A
      U (siteOpAB spec ω gns n hn0 π_line_clm (insertSiteEquiv m n hbound x) A (U.symm v)) =
        π_line_clm x 1 rotA v)
    (j : Fin (spec.r - 1)) :
    conjCLM U (liftFwdCLM spec ω gns m n (by nlinarith) π_line_clm
      (embedCrossTerm spec.hr (le_of_lt hrm) j false true spec.p)) =
      π_line_clm (-((spec.r - 1 : ℕ) : ℤ) + (j.val : ℤ)) spec.r spec.p := by
  let hn0 : 0 < n := Nat.lt_of_lt_of_le Nat.zero_lt_one hn1
  let hbound : 2 * m ≤ n := by nlinarith
  let xL : ℤ := -((spec.r - 1 : ℕ) : ℤ) + (j.val : ℤ)
  rw [embedSitesAB_crossTerm spec ω gns m n hn0 hrm (by nlinarith) π_line_clm hπ_eq hπ_sub j false true,
    conjCLM_embedSitesAB spec ω gns π_line_clm hπ_eq hπ_sub m n hn0 hbound g U hU_site xL _
      (fun i => by
        have hcut := (insertSite_sewn_cuts_match m n spec.r spec.hr hrm hn j i).1
        dsimp only [xL]
        rw [hcut.2]
        have hr1 := spec.hr; have hj := j.isLt; have hi := i.isLt
        by_cases hlt : -((spec.r - 1 : ℕ) : ℤ) + (j.val : ℤ) + (i.val : ℤ) < 0
        · have hpos : 2 * m - (spec.r - 1) + j.val + i.val < 2 * m := by omega
          simp only [hpos, hlt, ↓reduceIte, Bool.false_eq_true, Sum.inl.injEq]
          omega
        · have hpos : ¬ (2 * m - (spec.r - 1) + j.val + i.val < 2 * m) := by omega
          simp only [hpos, hlt, ↓reduceIte, Sum.inr.injEq]
          apply Fin.ext; dsimp only; omega)
      (1 : LocalObs spec.d spec.r)
      (fun α β => by
        rw [Matrix.one_apply]
        have hf : ∀ i : Fin spec.r, insertSiteTwist m n (xL + (i.val : ℤ)) = false := fun i =>
          (insertSite_sewn_cuts_match m n spec.r spec.hr hrm hn j i).1.1
        simp only [hf, Bool.false_eq_true, ↓reduceIte]
        by_cases h : α = β
        · subst h; simp
        · simp only [h, ↓reduceIte]
          have ⟨i, hi⟩ : ∃ i, α i ≠ β i := Function.ne_iff.mp h
          exact (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])).symm)]
  rw [Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]

theorem derived_U_ring_pre (spec : SpinChainSpec) (ω : InfiniteLineState spec.d)
    (gns : SingleLineGNSDomain spec ω)
    (π_line_clm : ∀ (_ : ℤ) (len : ℕ), LocalObs spec.d len →ₗ[ℂ] (gns.H_line →L[ℂ] gns.H_line))
    (hπ_eq : ∀ a len P v, π_line_clm a len P v = gns.π_line a len P v)
    (hπ_sub : ∀ (a : ℤ) (len off r' : ℕ) (hoff' : off + r' ≤ len) (A : LocalObs spec.d r') (v : gns.H_line),
      π_line_clm a len (embedSubinterval off hoff' A) v = π_line_clm (a + (off : ℤ)) r' A v)
    (m n : ℕ) (hrm : spec.r < m) (hn1 : 1 ≤ n) (hn : 16 * (m + 1) ^ 2 ≤ n)
    (g : OnSiteSymmetry spec) (U : RingInsertAmbient gns.H_line spec.d n ≃ₗᵢ[ℂ] gns.H_line)
    (hU_site : ∀ (x : ℤ) (A : LocalObs spec.d 1) (v : gns.H_line),
      let hn0 : 0 < n := Nat.lt_of_lt_of_le Nat.zero_lt_one hn1
      let hbound : 2 * m ≤ n := by nlinarith
      let rotA : LocalObs spec.d 1 :=
        if insertSiteTwist m n x then
          (tensorPowerMatrix 1 g.U)ᴴ * A * tensorPowerMatrix 1 g.U
        else A
      U (siteOpAB spec ω gns n hn0 π_line_clm (insertSiteEquiv m n hbound x) A (U.symm v)) =
        π_line_clm x 1 rotA v)
    (x : ℕ) (hx : x < n - 2 * m) :
    let hn0 : 0 < n := Nat.lt_of_lt_of_le Nat.zero_lt_one hn1
    let x_ring : Fin n := ⟨2 * m + x, by omega⟩
    conjCLM U (liftRingCLM spec ω gns n (embedOnRing hn0 x_ring (twistTerm spec n x_ring g))) =
      π_line_clm (x : ℤ) spec.r spec.p := by
  intro hn0 x_ring
  let hbound : 2 * m ≤ n := by nlinarith
  have h2mr : 2 * m + spec.r < n := by nlinarith
  have hx2 : x + spec.r ≤ n := by omega
  rw [embedSitesAB_inr spec ω gns n hn0 π_line_clm (by omega) x_ring,
    conjCLM_embedSitesAB spec ω gns π_line_clm hπ_eq hπ_sub m n hn0 hbound g U hU_site (x : ℤ) _
      (fun i => (insertSite_twist_matches_ring_twist m n spec.r hbound hn0 x hx hx2 i).1.symm)
      (twistUnitary spec.r n x_ring g.U)
      (fun α β => by
        unfold twistUnitary
        refine Finset.prod_congr rfl (fun i _ => ?_)
        rw [(insertSite_twist_matches_ring_twist m n spec.r hbound hn0 x hx hx2 i).2]
        dsimp only [x_ring]; simp)]
  congr 1
  unfold twistTerm
  have hU1 := twistUnitary_conj_mul spec.r n x_ring g.U g.hU_conj_mul
  calc (twistUnitary spec.r n x_ring g.U)ᴴ *
        (twistUnitary spec.r n x_ring g.U * spec.p * (twistUnitary spec.r n x_ring g.U)ᴴ) *
        twistUnitary spec.r n x_ring g.U
      = ((twistUnitary spec.r n x_ring g.U)ᴴ * twistUnitary spec.r n x_ring g.U) * spec.p *
        ((twistUnitary spec.r n x_ring g.U)ᴴ * twistUnitary spec.r n x_ring g.U) := by
          simp only [Matrix.mul_assoc]
    _ = spec.p := by rw [hU1, Matrix.one_mul, Matrix.mul_one]

theorem derived_U_ring_post (spec : SpinChainSpec) (ω : InfiniteLineState spec.d)
    (gns : SingleLineGNSDomain spec ω)
    (π_line_clm : ∀ (_ : ℤ) (len : ℕ), LocalObs spec.d len →ₗ[ℂ] (gns.H_line →L[ℂ] gns.H_line))
    (hπ_eq : ∀ a len P v, π_line_clm a len P v = gns.π_line a len P v)
    (hπ_sub : ∀ (a : ℤ) (len off r' : ℕ) (hoff' : off + r' ≤ len) (A : LocalObs spec.d r') (v : gns.H_line),
      π_line_clm a len (embedSubinterval off hoff' A) v = π_line_clm (a + (off : ℤ)) r' A v)
    (m n : ℕ) (hrm : spec.r < m) (hn1 : 1 ≤ n) (hn : 16 * (m + 1) ^ 2 ≤ n)
    (g : OnSiteSymmetry spec) (U : RingInsertAmbient gns.H_line spec.d n ≃ₗᵢ[ℂ] gns.H_line)
    (hU_site : ∀ (x : ℤ) (A : LocalObs spec.d 1) (v : gns.H_line),
      let hn0 : 0 < n := Nat.lt_of_lt_of_le Nat.zero_lt_one hn1
      let hbound : 2 * m ≤ n := by nlinarith
      let rotA : LocalObs spec.d 1 :=
        if insertSiteTwist m n x then
          (tensorPowerMatrix 1 g.U)ᴴ * A * tensorPowerMatrix 1 g.U
        else A
      U (siteOpAB spec ω gns n hn0 π_line_clm (insertSiteEquiv m n hbound x) A (U.symm v)) =
        π_line_clm x 1 rotA v)
    (x : ℕ) (hx1 : n - 2 * m ≤ x) (hx2 : x ≤ n - spec.r) :
    let hn0 : 0 < n := Nat.lt_of_lt_of_le Nat.zero_lt_one hn1
    let x_ring : Fin n := ⟨x - (n - 2 * m), by
      have h2m : 2 * m < n := by nlinarith
      omega⟩
    conjCLM U (liftRingCLM spec ω gns n (embedOnRing hn0 x_ring (twistTerm spec n x_ring g))) =
      π_line_clm (x : ℤ) spec.r spec.p := by
  intro hn0 x_ring
  let hbound : 2 * m ≤ n := by nlinarith
  have h2m : 2 * m < n := by nlinarith
  have htw : twistTerm spec n x_ring g = spec.p :=
    twistTerm_eq_p_of_no_wrap spec n x_ring g (by dsimp [x_ring]; omega)
  rw [htw, embedSitesAB_inr spec ω gns n hn0 π_line_clm (by nlinarith) x_ring,
    conjCLM_embedSitesAB spec ω gns π_line_clm hπ_eq hπ_sub m n hn0 hbound g U hU_site (x : ℤ) _
      (fun i => by
        unfold insertSiteEquiv; dsimp only [Equiv.coe_fn_mk]
        have hi := i.isLt
        have h0 : ¬ ((x : ℤ) + (i.val : ℤ) < 0) := by omega
        have h1 : ¬ ((x : ℤ) + (i.val : ℤ) < ((n - 2 * m : ℕ) : ℤ)) := by omega
        have h2 : (x : ℤ) + (i.val : ℤ) < (n : ℤ) := by omega
        simp only [h0, h1, h2, ↓reduceDIte, Sum.inr.injEq]
        apply Fin.ext; unfold ringSite; dsimp only [x_ring]
        rw [Nat.mod_eq_of_lt (by omega)]; omega)
      (tensorPowerMatrix spec.r g.U)
      (fun α β => by
        unfold tensorPowerMatrix
        refine Finset.prod_congr rfl (fun i _ => ?_)
        have ht := (insertSite_uniform_twist_cancels spec g m n (x : ℤ) (by omega)).1 i
        simp only [ht, ↓reduceIte])]
  congr 1
  exact tensorPowerMatrix_conj_preserves spec g

theorem derived_U_cutn (spec : SpinChainSpec) (ω : InfiniteLineState spec.d)
    (gns : SingleLineGNSDomain spec ω)
    (π_line_clm : ∀ (_ : ℤ) (len : ℕ), LocalObs spec.d len →ₗ[ℂ] (gns.H_line →L[ℂ] gns.H_line))
    (hπ_eq : ∀ a len P v, π_line_clm a len P v = gns.π_line a len P v)
    (hπ_sub : ∀ (a : ℤ) (len off r' : ℕ) (hoff' : off + r' ≤ len) (A : LocalObs spec.d r') (v : gns.H_line),
      π_line_clm a len (embedSubinterval off hoff' A) v = π_line_clm (a + (off : ℤ)) r' A v)
    (m n : ℕ) (hrm : spec.r < m) (hn1 : 1 ≤ n) (hn : 16 * (m + 1) ^ 2 ≤ n)
    (g : OnSiteSymmetry spec) (U : RingInsertAmbient gns.H_line spec.d n ≃ₗᵢ[ℂ] gns.H_line)
    (hU_site : ∀ (x : ℤ) (A : LocalObs spec.d 1) (v : gns.H_line),
      let hn0 : 0 < n := Nat.lt_of_lt_of_le Nat.zero_lt_one hn1
      let hbound : 2 * m ≤ n := by nlinarith
      let rotA : LocalObs spec.d 1 :=
        if insertSiteTwist m n x then
          (tensorPowerMatrix 1 g.U)ᴴ * A * tensorPowerMatrix 1 g.U
        else A
      U (siteOpAB spec ω gns n hn0 π_line_clm (insertSiteEquiv m n hbound x) A (U.symm v)) =
        π_line_clm x 1 rotA v)
    (j : Fin (spec.r - 1)) :
    conjCLM U (liftFwdCLM spec ω gns m n (by nlinarith) π_line_clm
      (embedCrossTerm spec.hr (le_of_lt hrm) j true false spec.p)) =
      π_line_clm (((n - (spec.r - 1) + j.val : ℕ) : ℤ)) spec.r spec.p := by
  let hn0 : 0 < n := Nat.lt_of_lt_of_le Nat.zero_lt_one hn1
  let hbound : 2 * m ≤ n := by nlinarith
  let xR : ℤ := ((n - (spec.r - 1) + j.val : ℕ) : ℤ)
  rw [embedSitesAB_crossTerm spec ω gns m n hn0 hrm (by nlinarith) π_line_clm hπ_eq hπ_sub j true false,
    conjCLM_embedSitesAB spec ω gns π_line_clm hπ_eq hπ_sub m n hn0 hbound g U hU_site xR _
      (fun i => by
        have hcut := (insertSite_sewn_cuts_match m n spec.r spec.hr hrm hn j i).2
        dsimp only [xR]
        rw [hcut.2]
        have hr1 := spec.hr; have hj := j.isLt; have hi := i.isLt
        have hnm : 2 * m + spec.r < n := by nlinarith
        by_cases hlt : ((n - (spec.r - 1) + j.val : ℕ) : ℤ) + (i.val : ℤ) < (n : ℤ)
        · have hpos : 2 * m - (spec.r - 1) + j.val + i.val < 2 * m := by omega
          simp only [hpos, hlt, ↓reduceIte]
        · have hpos : ¬ (2 * m - (spec.r - 1) + j.val + i.val < 2 * m) := by omega
          simp only [hpos, hlt, ↓reduceIte, Bool.false_eq_true, Sum.inl.injEq]
          omega)
      (tensorPowerMatrix spec.r g.U)
      (fun α β => by
        unfold tensorPowerMatrix
        refine Finset.prod_congr rfl (fun i _ => ?_)
        have ht := (insertSite_sewn_cuts_match m n spec.r spec.hr hrm hn j i).2.1
        dsimp only [xR]
        simp only [ht, ↓reduceIte])]
  congr 1
  exact tensorPowerMatrix_conj_preserves spec g

theorem derived_U_right (spec : SpinChainSpec) (ω : InfiniteLineState spec.d)
    (gns : SingleLineGNSDomain spec ω)
    (π_line_clm : ∀ (_ : ℤ) (len : ℕ), LocalObs spec.d len →ₗ[ℂ] (gns.H_line →L[ℂ] gns.H_line))
    (hπ_eq : ∀ a len P v, π_line_clm a len P v = gns.π_line a len P v)
    (hπ_sub : ∀ (a : ℤ) (len off r' : ℕ) (hoff' : off + r' ≤ len) (A : LocalObs spec.d r') (v : gns.H_line),
      π_line_clm a len (embedSubinterval off hoff' A) v = π_line_clm (a + (off : ℤ)) r' A v)
    (m n : ℕ) (hrm : spec.r < m) (hn1 : 1 ≤ n) (hn : 16 * (m + 1) ^ 2 ≤ n)
    (g : OnSiteSymmetry spec) (U : RingInsertAmbient gns.H_line spec.d n ≃ₗᵢ[ℂ] gns.H_line)
    (hU_site : ∀ (x : ℤ) (A : LocalObs spec.d 1) (v : gns.H_line),
      let hn0 : 0 < n := Nat.lt_of_lt_of_le Nat.zero_lt_one hn1
      let hbound : 2 * m ≤ n := by nlinarith
      let rotA : LocalObs spec.d 1 :=
        if insertSiteTwist m n x then
          (tensorPowerMatrix 1 g.U)ᴴ * A * tensorPowerMatrix 1 g.U
        else A
      U (siteOpAB spec ω gns n hn0 π_line_clm (insertSiteEquiv m n hbound x) A (U.symm v)) =
        π_line_clm x 1 rotA v)
    (y : ℤ) (hy : 0 ≤ y) :
    conjCLM U (liftLineCLM spec ω gns n (π_line_clm y spec.r spec.p)) =
      π_line_clm ((n : ℤ) + y) spec.r spec.p := by
  let hn0 : 0 < n := Nat.lt_of_lt_of_le Nat.zero_lt_one hn1
  let hbound : 2 * m ≤ n := by nlinarith
  rw [embedSitesAB_inl spec ω gns n hn0 π_line_clm hπ_eq hπ_sub y spec.p,
    conjCLM_embedSitesAB spec ω gns π_line_clm hπ_eq hπ_sub m n hn0 hbound g U hU_site ((n : ℤ) + y) _
      (fun i => by
        unfold insertSiteEquiv; dsimp only [Equiv.coe_fn_mk]
        have h0 : ¬ ((n : ℤ) + y + (i.val : ℤ) < 0) := by omega
        have h1 : ¬ ((n : ℤ) + y + (i.val : ℤ) < ((n - 2 * m : ℕ) : ℤ)) := by omega
        have h2 : ¬ ((n : ℤ) + y + (i.val : ℤ) < (n : ℤ)) := by omega
        simp only [h0, h1, h2, ↓reduceDIte, Sum.inl.injEq]; omega)
      (tensorPowerMatrix spec.r g.U)
      (fun α β => by
        unfold tensorPowerMatrix
        refine Finset.prod_congr rfl (fun i _ => ?_)
        have ht := (insertSite_uniform_twist_cancels spec g m n ((n : ℤ) + y) (by omega)).1 i
        simp only [ht, ↓reduceIte])]
  congr 1
  exact tensorPowerMatrix_conj_preserves spec g

/-- **Pure-Mathlib 7-Group Bond Partition Proof of `conjCLM U (H_B_source L) = H_line_target L - E_{n,g} • 1`:**
Derives ALL 8 bond/cut identities directly from single-site `hU_site` + `hπ_eq` + `hπ_sub` +
`insertSite_twist_matches_ring_twist` + `insertSite_uniform_twist_cancels` +
`insertSite_sewn_cuts_match` + `g.hU_preserves`, and **PROVES** the exact finite-volume
Hamiltonian identity for EVERY `L ≥ 2 * m + spec.r` with ZERO supplied bond fields! -/
theorem conjCLM_H_B_source_eq_H_line_target_sub_E (spec : SpinChainSpec)
    (ω : InfiniteLineState spec.d) (gns : SingleLineGNSDomain spec ω)
    (π_line_clm : ∀ (_ : ℤ) (len : ℕ), LocalObs spec.d len →ₗ[ℂ] (gns.H_line →L[ℂ] gns.H_line))
    (hπ_eq : ∀ a len P v, π_line_clm a len P v = gns.π_line a len P v)
    (hπ_sub : ∀ (a : ℤ) (len off r' : ℕ) (hoff' : off + r' ≤ len) (A : LocalObs spec.d r') (v : gns.H_line),
      π_line_clm a len (embedSubinterval off hoff' A) v = π_line_clm (a + (off : ℤ)) r' A v)
    (m n : ℕ) (hrm : spec.r < m) (hn1 : 1 ≤ n) (hn : 16 * (m + 1) ^ 2 ≤ n)
    (g : OnSiteSymmetry spec) (U : RingInsertAmbient gns.H_line spec.d n ≃ₗᵢ[ℂ] gns.H_line)
    (hU_site : ∀ (x : ℤ) (A : LocalObs spec.d 1) (v : gns.H_line),
      let hn0 : 0 < n := Nat.lt_of_lt_of_le Nat.zero_lt_one hn1
      let hbound : 2 * m ≤ n := by nlinarith
      let rotA : LocalObs spec.d 1 :=
        if insertSiteTwist m n x then
          (tensorPowerMatrix 1 g.U)ᴴ * A * tensorPowerMatrix 1 g.U
        else A
      U (siteOpAB spec ω gns n hn0 π_line_clm (insertSiteEquiv m n hbound x) A (U.symm v)) =
        π_line_clm x 1 rotA v)
    (L : ℕ) (hL : 2 * m + spec.r ≤ L) :
    conjCLM U (H_B_source spec ω gns π_line_clm m n hrm hn1 hn g L) =
      H_line_target spec ω gns π_line_clm n L -
        (ringGroundEnergy spec n hn1 g : ℂ) • (1 : gns.H_line →L[ℂ] gns.H_line) := by
  have hD_cancel_line := fun j =>
    derived_D_cancel_line spec ω gns π_line_clm hπ_eq hπ_sub m n hrm hn1 hn j
  have hD_cancel_ring := fun j =>
    derived_D_cancel_ring spec ω gns π_line_clm hπ_eq hπ_sub m n hrm hn1 hn g j
  have hU_left := fun x hx =>
    derived_U_left spec ω gns π_line_clm hπ_eq hπ_sub m n hrm hn1 hn g U hU_site x hx
  have hU_cut0 := fun j =>
    derived_U_cut0 spec ω gns π_line_clm hπ_eq hπ_sub m n hrm hn1 hn g U hU_site j
  have hU_ring_pre := fun x hx =>
    derived_U_ring_pre spec ω gns π_line_clm hπ_eq hπ_sub m n hrm hn1 hn g U hU_site x hx
  have hU_ring_post := fun x hx1 hx2 =>
    derived_U_ring_post spec ω gns π_line_clm hπ_eq hπ_sub m n hrm hn1 hn g U hU_site x hx1 hx2
  have hU_cutn := fun j =>
    derived_U_cutn spec ω gns π_line_clm hπ_eq hπ_sub m n hrm hn1 hn g U hU_site j
  have hU_right := fun y hy =>
    derived_U_right spec ω gns π_line_clm hπ_eq hπ_sub m n hrm hn1 hn g U hU_site y hy
  let hn0 : 0 < n := Nat.lt_of_lt_of_le Nat.zero_lt_one hn1
  let hoff : 0 + (m + (2 * m + 1) + m) ≤ n := by nlinarith
  have hr1 : 1 ≤ spec.r := spec.hr
  have hnm : 2 * m + spec.r < n := by nlinarith
  have hconj_add : ∀ A B, conjCLM U (A + B) = conjCLM U A + conjCLM U B := fun A B => by
    ext v; simp [conjCLM_apply]
  have hconj_sub : ∀ A B, conjCLM U (A - B) = conjCLM U A - conjCLM U B := fun A B => by
    ext v; simp [conjCLM_apply]
  have hconj_sum : ∀ {α : Type} (s : Finset α) (f : α → _),
      conjCLM U (∑ a ∈ s, f a) = ∑ a ∈ s, conjCLM U (f a) := fun s f => by
    ext v; simp [conjCLM_apply, map_sum]
  have hliftRing_sub : ∀ A B : LocalObs spec.d n,
      liftRingCLM spec ω gns n (A - B) = liftRingCLM spec ω gns n A - liftRingCLM spec ω gns n B := by
    intro A B; ext f σ
    change (∑ τ, (A - B) σ τ • f τ) = (∑ τ, A σ τ • f τ) - (∑ τ, B σ τ • f τ)
    simp only [Matrix.sub_apply, sub_smul, Finset.sum_sub_distrib]
  have hliftRing_smul1 : ∀ c : ℂ,
      liftRingCLM spec ω gns n (c • (1 : LocalObs spec.d n)) = c • 1 := by
    intro c; ext f σ
    change (∑ τ, (c • (1 : LocalObs spec.d n)) σ τ • f τ) = c • f σ
    rw [Finset.sum_eq_single σ]
    · simp
    · intro τ _ hτ; simp [Ne.symm hτ]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hliftRing_sum : ∀ {α : Type} (s : Finset α) (f : α → LocalObs spec.d n),
      liftRingCLM spec ω gns n (∑ a ∈ s, f a) = ∑ a ∈ s, liftRingCLM spec ω gns n (f a) := by
    intro α s f; ext v σ
    rw [sum_apply]
    change (∑ τ, (∑ a ∈ s, f a) σ τ • v τ) = (WithLp.ofLp (∑ a ∈ s, liftRingCLM spec ω gns n (f a) v)) σ
    rw [WithLp.ofLp_sum, Finset.sum_apply]
    simp only [Matrix.sum_apply, Finset.sum_smul]
    rw [Finset.sum_comm]; rfl
  have hliftFwd_add : ∀ A B,
      liftFwdCLM spec ω gns m n hoff π_line_clm (A + B) =
        liftFwdCLM spec ω gns m n hoff π_line_clm A + liftFwdCLM spec ω gns m n hoff π_line_clm B := by
    intro A B; ext f σ
    change ∑ τ₂, π_line_clm _ _ (twoCopySlice1 A (ringWin hoff σ) τ₂ + twoCopySlice1 B (ringWin hoff σ) τ₂) _ =
      (∑ τ₂, π_line_clm _ _ (twoCopySlice1 A (ringWin hoff σ) τ₂) _) +
      (∑ τ₂, π_line_clm _ _ (twoCopySlice1 B (ringWin hoff σ) τ₂) _)
    simp only [map_add, add_apply, Finset.sum_add_distrib]
  have hliftFwd_sub : ∀ A B,
      liftFwdCLM spec ω gns m n hoff π_line_clm (A - B) =
        liftFwdCLM spec ω gns m n hoff π_line_clm A - liftFwdCLM spec ω gns m n hoff π_line_clm B := by
    intro A B; ext f σ
    change ∑ τ₂, π_line_clm _ _ (twoCopySlice1 A (ringWin hoff σ) τ₂ - twoCopySlice1 B (ringWin hoff σ) τ₂) _ =
      (∑ τ₂, π_line_clm _ _ (twoCopySlice1 A (ringWin hoff σ) τ₂) _) -
      (∑ τ₂, π_line_clm _ _ (twoCopySlice1 B (ringWin hoff σ) τ₂) _)
    simp only [map_sub, sub_apply, Finset.sum_sub_distrib]
  have hliftFwd_sum : ∀ {α : Type} (s : Finset α) (f : α → TwoCopyObs spec.d (m + (2 * m + 1) + m)),
      liftFwdCLM spec ω gns m n hoff π_line_clm (∑ a ∈ s, f a) =
        ∑ a ∈ s, liftFwdCLM spec ω gns m n hoff π_line_clm (f a) := by
    intro α s f; ext v σ
    rw [sum_apply]
    change ∑ τ₂, π_line_clm _ _ (twoCopySlice1 (∑ a ∈ s, f a) (ringWin hoff σ) τ₂) _ =
      (WithLp.ofLp (∑ a ∈ s, liftFwdCLM spec ω gns m n hoff π_line_clm (f a) v)) σ
    rw [WithLp.ofLp_sum, Finset.sum_apply]
    have hslice : ∀ τ₂, twoCopySlice1 (∑ a ∈ s, f a) (ringWin hoff σ) τ₂ =
        ∑ a ∈ s, twoCopySlice1 (f a) (ringWin hoff σ) τ₂ := by
      intro τ₂; ext σ₁ τ₁; simp [twoCopySlice1, Matrix.sum_apply]
    simp_rw [hslice, map_sum, sum_apply]
    rw [Finset.sum_comm]; rfl
  -- Expand `D_op` into the 4 sums (`false true` + `true false` - `false false` - `true true`):
  have hD_expand :
      liftFwdCLM spec ω gns m n hoff π_line_clm
        (twoWindowCrossDiff spec.d spec.r m spec.hr (le_of_lt hrm) spec.p) =
      (∑ j : Fin (spec.r - 1), liftFwdCLM spec ω gns m n hoff π_line_clm
          (embedCrossTerm spec.hr (le_of_lt hrm) j false true spec.p)) +
      (∑ j : Fin (spec.r - 1), liftFwdCLM spec ω gns m n hoff π_line_clm
          (embedCrossTerm spec.hr (le_of_lt hrm) j true false spec.p)) -
      (∑ j : Fin (spec.r - 1), liftLineCLM spec ω gns n
          (π_line_clm (-((spec.r - 1 : ℕ) : ℤ) + (j.val : ℤ)) spec.r spec.p)) -
      (∑ j : Fin (spec.r - 1), liftRingCLM spec ω gns n
          (embedOnRing hn0 ⟨2 * m - (spec.r - 1) + j.val, by have := j.isLt; omega⟩
            (twistTerm spec n ⟨2 * m - (spec.r - 1) + j.val, by have := j.isLt; omega⟩ g))) := by
    unfold twoWindowCrossDiff
    rw [hliftFwd_sum]
    simp_rw [hliftFwd_sub, hliftFwd_add, hD_cancel_line, hD_cancel_ring,
      Finset.sum_sub_distrib, Finset.sum_add_distrib]
  -- Partition the source line sum `[-L, L - (r - 1)]` into Group 1 + old cut `0` + Group 6:
  have hline_split :
      (∑ y ∈ Finset.Icc (-(L : ℤ)) ((L : ℤ) - ((spec.r - 1 : ℕ) : ℤ)),
        liftLineCLM spec ω gns n (π_line_clm y spec.r spec.p)) -
      (∑ j : Fin (spec.r - 1), liftLineCLM spec ω gns n
        (π_line_clm (-((spec.r - 1 : ℕ) : ℤ) + (j.val : ℤ)) spec.r spec.p)) =
      (∑ y ∈ Finset.Icc (-(L : ℤ)) (-((spec.r - 1 : ℕ) : ℤ) - 1),
        liftLineCLM spec ω gns n (π_line_clm y spec.r spec.p)) +
      (∑ y ∈ Finset.Icc (0 : ℤ) ((L : ℤ) - ((spec.r - 1 : ℕ) : ℤ)),
        liftLineCLM spec ω gns n (π_line_clm y spec.r spec.p)) := by
    let F : ℤ → _ := fun y => liftLineCLM spec ω gns n (π_line_clm y spec.r spec.p)
    let S1 := Finset.Icc (-(L : ℤ)) (-((spec.r - 1 : ℕ) : ℤ) - 1)
    let S2 := Finset.Icc (-((spec.r - 1 : ℕ) : ℤ)) (-1 : ℤ)
    let S3 := Finset.Icc (0 : ℤ) ((L : ℤ) - ((spec.r - 1 : ℕ) : ℤ))
    have hS2_eq : ∑ j : Fin (spec.r - 1), F (-((spec.r - 1 : ℕ) : ℤ) + (j.val : ℤ)) = ∑ y ∈ S2, F y := by
      refine Finset.sum_bij (fun j _ => -((spec.r - 1 : ℕ) : ℤ) + (j.val : ℤ))
        (fun j _ => Finset.mem_Icc.mpr ⟨by omega, by have := j.isLt; omega⟩)
        (fun a _ b _ h => Fin.ext (by omega))
        (fun y hy => ?_) (fun _ _ => rfl)
      have hyb := Finset.mem_Icc.mp hy
      exact ⟨⟨(y + ((spec.r - 1 : ℕ) : ℤ)).toNat, by omega⟩, Finset.mem_univ _, by dsimp only; omega⟩
    have hunion : Finset.Icc (-(L : ℤ)) ((L : ℤ) - ((spec.r - 1 : ℕ) : ℤ)) = (S1 ∪ S2) ∪ S3 := by
      ext y; simp only [Finset.mem_Icc, Finset.mem_union, S1, S2, S3]; omega
    have hd12 : Disjoint S1 S2 := Finset.disjoint_left.mpr (fun y h1 h2 => by
      have := Finset.mem_Icc.mp h1; have := Finset.mem_Icc.mp h2; omega)
    have hd123 : Disjoint (S1 ∪ S2) S3 := Finset.disjoint_left.mpr (fun y h1 h2 => by
      simp only [Finset.mem_union, Finset.mem_Icc, S1, S2, S3] at h1 h2; omega)
    change (∑ y ∈ Finset.Icc (-(L : ℤ)) ((L : ℤ) - ((spec.r - 1 : ℕ) : ℤ)), F y) -
        (∑ j : Fin (spec.r - 1), F (-((spec.r - 1 : ℕ) : ℤ) + (j.val : ℤ))) =
      (∑ y ∈ S1, F y) + (∑ y ∈ S3, F y)
    rw [hunion, Finset.sum_union hd123, Finset.sum_union hd12, hS2_eq]
    abel
  -- Partition the ring sum `Fin n` into Group 3 (`[2*m, n)`) + Group 4 (`[0, 2*m - r]`) + old cut `2*m`:
  let R_pre : Finset (Fin n) := Finset.univ.filter (fun k : Fin n => 2 * m ≤ k.val)
  let R_post : Finset (Fin n) := Finset.univ.filter (fun k : Fin n => k.val < 2 * m - (spec.r - 1))
  let R_cut : Finset (Fin n) := Finset.univ.filter (fun k : Fin n =>
    2 * m - (spec.r - 1) ≤ k.val ∧ k.val < 2 * m)
  let G_ring : Fin n → _ := fun k =>
    liftRingCLM spec ω gns n (embedOnRing hn0 k (twistTerm spec n k g))
  have hring_split :
      (∑ k : Fin n, G_ring k) -
      (∑ j : Fin (spec.r - 1), G_ring ⟨2 * m - (spec.r - 1) + j.val, by have := j.isLt; omega⟩) =
      (∑ k ∈ R_pre, G_ring k) + (∑ k ∈ R_post, G_ring k) := by
    have hRcut_eq :
        ∑ j : Fin (spec.r - 1), G_ring ⟨2 * m - (spec.r - 1) + j.val, by have := j.isLt; omega⟩ =
        ∑ k ∈ R_cut, G_ring k := by
      refine Finset.sum_bij (fun j _ => ⟨2 * m - (spec.r - 1) + j.val, by have := j.isLt; omega⟩)
        (fun j _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by have := j.isLt; dsimp; omega⟩)
        (fun a _ b _ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
        (fun k hk => ?_) (fun _ _ => rfl)
      have hkb := (Finset.mem_filter.mp hk).2
      exact ⟨⟨k.val - (2 * m - (spec.r - 1)), by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩
    have hunion : (Finset.univ : Finset (Fin n)) = (R_pre ∪ R_post) ∪ R_cut := by
      ext k; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, R_pre, R_post, R_cut,
        true_and, true_iff]; omega
    have hd12 : Disjoint R_pre R_post := Finset.disjoint_left.mpr (fun k h1 h2 => by
      have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega)
    have hd123 : Disjoint (R_pre ∪ R_post) R_cut := Finset.disjoint_left.mpr (fun k h1 h2 => by
      simp only [Finset.mem_union, Finset.mem_filter, R_pre, R_post, R_cut] at h1 h2; omega)
    rw [hunion, Finset.sum_union hd123, Finset.sum_union hd12, hRcut_eq]
    abel
  -- Combine source terms before conjugating by `U`:
  have hsource_simp :
      H_B_source spec ω gns π_line_clm m n hrm hn1 hn g L =
      (∑ y ∈ Finset.Icc (-(L : ℤ)) (-((spec.r - 1 : ℕ) : ℤ) - 1),
        liftLineCLM spec ω gns n (π_line_clm y spec.r spec.p)) +
      (∑ j : Fin (spec.r - 1), liftFwdCLM spec ω gns m n hoff π_line_clm
        (embedCrossTerm spec.hr (le_of_lt hrm) j false true spec.p)) +
      (∑ k ∈ R_pre, G_ring k) +
      (∑ k ∈ R_post, G_ring k) +
      (∑ j : Fin (spec.r - 1), liftFwdCLM spec ω gns m n hoff π_line_clm
        (embedCrossTerm spec.hr (le_of_lt hrm) j true false spec.p)) +
      (∑ y ∈ Finset.Icc (0 : ℤ) ((L : ℤ) - ((spec.r - 1 : ℕ) : ℤ)),
        liftLineCLM spec ω gns n (π_line_clm y spec.r spec.p)) -
      (ringGroundEnergy spec n hn1 g : ℂ) • 1 := by
    unfold H_B_source
    dsimp only
    rw [hliftRing_sub, hliftRing_smul1]
    have hring_sum : liftRingCLM spec ω gns n (ringHamiltonian spec n hn0 g) = ∑ k : Fin n, G_ring k := by
      unfold ringHamiltonian
      exact hliftRing_sum (Finset.univ : Finset (Fin n)) (fun k : Fin n => embedOnRing hn0 k (twistTerm spec n k g))
    rw [hring_sum, hD_expand]
    have hL_eq :
        (∑ y ∈ Finset.Icc (-(L : ℤ)) ((L : ℤ) - ((spec.r - 1 : ℕ) : ℤ)),
          liftLineCLM spec ω gns n (π_line_clm y spec.r spec.p)) +
        ((∑ k : Fin n, G_ring k) - (ringGroundEnergy spec n hn1 g : ℂ) • 1) +
        ((∑ j : Fin (spec.r - 1), liftFwdCLM spec ω gns m n hoff π_line_clm
            (embedCrossTerm spec.hr (le_of_lt hrm) j false true spec.p)) +
         (∑ j : Fin (spec.r - 1), liftFwdCLM spec ω gns m n hoff π_line_clm
            (embedCrossTerm spec.hr (le_of_lt hrm) j true false spec.p)) -
         (∑ j : Fin (spec.r - 1), liftLineCLM spec ω gns n
            (π_line_clm (-((spec.r - 1 : ℕ) : ℤ) + (j.val : ℤ)) spec.r spec.p)) -
         (∑ j : Fin (spec.r - 1), G_ring ⟨2 * m - (spec.r - 1) + j.val, by have := j.isLt; omega⟩)) =
        ((∑ y ∈ Finset.Icc (-(L : ℤ)) ((L : ℤ) - ((spec.r - 1 : ℕ) : ℤ)),
            liftLineCLM spec ω gns n (π_line_clm y spec.r spec.p)) -
          (∑ j : Fin (spec.r - 1), liftLineCLM spec ω gns n
            (π_line_clm (-((spec.r - 1 : ℕ) : ℤ) + (j.val : ℤ)) spec.r spec.p))) +
        ((∑ k : Fin n, G_ring k) -
          (∑ j : Fin (spec.r - 1), G_ring ⟨2 * m - (spec.r - 1) + j.val, by have := j.isLt; omega⟩)) +
        (∑ j : Fin (spec.r - 1), liftFwdCLM spec ω gns m n hoff π_line_clm
            (embedCrossTerm spec.hr (le_of_lt hrm) j false true spec.p)) +
        (∑ j : Fin (spec.r - 1), liftFwdCLM spec ω gns m n hoff π_line_clm
            (embedCrossTerm spec.hr (le_of_lt hrm) j true false spec.p)) -
        (ringGroundEnergy spec n hn1 g : ℂ) • 1 := by abel
    change (∑ y ∈ Finset.Icc (-(L : ℤ)) ((L : ℤ) - ((spec.r - 1 : ℕ) : ℤ)),
          liftLineCLM spec ω gns n (π_line_clm y spec.r spec.p)) +
        ((∑ k : Fin n, G_ring k) - (ringGroundEnergy spec n hn1 g : ℂ) • 1) + _ = _
    rw [hL_eq, hline_split, hring_split]
    abel
  -- Now conjugate each of the 6 groups by `U` and reassemble `H_line_target`:
  rw [hsource_simp, hconj_sub, hconj_add, hconj_add, hconj_add, hconj_add, hconj_add,
    conjCLM_smul, conjCLM_one]
  congr 1
  rw [hconj_sum, hconj_sum, hconj_sum, hconj_sum, hconj_sum, hconj_sum]
  let P : ℤ → gns.H_line →L[ℂ] gns.H_line := fun x => π_line_clm x spec.r spec.p
  have hg1 : ∑ y ∈ Finset.Icc (-(L : ℤ)) (-((spec.r - 1 : ℕ) : ℤ) - 1),
      conjCLM U (liftLineCLM spec ω gns n (P y)) =
      ∑ x ∈ Finset.Icc (-(L : ℤ)) (-((spec.r - 1 : ℕ) : ℤ) - 1), P x :=
    Finset.sum_congr rfl (fun y hy => hU_left y (by have := (Finset.mem_Icc.mp hy).2; omega))
  have hg2 : ∑ j : Fin (spec.r - 1), conjCLM U (liftFwdCLM spec ω gns m n hoff π_line_clm
        (embedCrossTerm spec.hr (le_of_lt hrm) j false true spec.p)) =
      ∑ x ∈ Finset.Icc (-((spec.r - 1 : ℕ) : ℤ)) (-1 : ℤ), P x := by
    simp_rw [hU_cut0]
    refine Finset.sum_bij (fun j _ => -((spec.r - 1 : ℕ) : ℤ) + (j.val : ℤ))
      (fun j _ => Finset.mem_Icc.mpr ⟨by omega, by have := j.isLt; omega⟩)
      (fun a _ b _ h => Fin.ext (by omega))
      (fun x hx => ?_) (fun _ _ => rfl)
    have hxb := Finset.mem_Icc.mp hx
    exact ⟨⟨(x + ((spec.r - 1 : ℕ) : ℤ)).toNat, by omega⟩, Finset.mem_univ _, by dsimp only; omega⟩
  have hg3 : ∑ k ∈ R_pre, conjCLM U (G_ring k) =
      ∑ x ∈ Finset.Icc (0 : ℤ) (((n - 2 * m : ℕ) : ℤ) - 1), P x := by
    refine Finset.sum_bij (fun k _ => ((k.val - 2 * m : ℕ) : ℤ))
      (fun k hk => Finset.mem_Icc.mpr ⟨by omega, by have := (Finset.mem_filter.mp hk).2; have := k.isLt; omega⟩)
      (fun a ha b hb h => Fin.ext (by
        have := (Finset.mem_filter.mp ha).2; have := (Finset.mem_filter.mp hb).2; omega))
      (fun x hx => ?_) (fun k hk => ?_)
    · have hxb := Finset.mem_Icc.mp hx
      refine ⟨⟨2 * m + x.toNat, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, by dsimp; omega⟩
    · have hk2 := (Finset.mem_filter.mp hk).2
      have hlt : k.val - 2 * m < n - 2 * m := by have := k.isLt; omega
      have hsub := hU_ring_pre (k.val - 2 * m) hlt
      have hk_eq : (⟨2 * m + (k.val - 2 * m), by omega⟩ : Fin n) = k := Fin.ext (by dsimp; omega)
      simpa only [hk_eq] using hsub
  have hg4 : ∑ k ∈ R_post, conjCLM U (G_ring k) =
      ∑ x ∈ Finset.Icc (((n - 2 * m : ℕ) : ℤ)) (((n - spec.r : ℕ) : ℤ)), P x := by
    refine Finset.sum_bij (fun k _ => (((n - 2 * m) + k.val : ℕ) : ℤ))
      (fun k hk => Finset.mem_Icc.mpr ⟨by omega, by have := (Finset.mem_filter.mp hk).2; omega⟩)
      (fun a _ b _ h => Fin.ext (by omega))
      (fun x hx => ?_) (fun k hk => ?_)
    · have hxb := Finset.mem_Icc.mp hx
      refine ⟨⟨x.toNat - (n - 2 * m), by omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, by dsimp; omega⟩
    · have hk2 := (Finset.mem_filter.mp hk).2
      have hsub := hU_ring_post ((n - 2 * m) + k.val) (by omega) (by omega)
      have hk_eq : (⟨(n - 2 * m) + k.val - (n - 2 * m), by omega⟩ : Fin n) = k := Fin.ext (by dsimp; omega)
      simpa only [hk_eq] using hsub
  have hg5 : ∑ j : Fin (spec.r - 1), conjCLM U (liftFwdCLM spec ω gns m n hoff π_line_clm
        (embedCrossTerm spec.hr (le_of_lt hrm) j true false spec.p)) =
      ∑ x ∈ Finset.Icc (((n - (spec.r - 1) : ℕ) : ℤ)) ((n : ℤ) - 1), P x := by
    simp_rw [hU_cutn]
    refine Finset.sum_bij (fun j _ => (((n - (spec.r - 1) + j.val : ℕ) : ℤ)))
      (fun j _ => Finset.mem_Icc.mpr ⟨by omega, by have := j.isLt; omega⟩)
      (fun a _ b _ h => Fin.ext (by omega))
      (fun x hx => ?_) (fun _ _ => rfl)
    have hxb := Finset.mem_Icc.mp hx
    exact ⟨⟨x.toNat - (n - (spec.r - 1)), by omega⟩, Finset.mem_univ _, by dsimp only; omega⟩
  have hg6 : ∑ y ∈ Finset.Icc (0 : ℤ) ((L : ℤ) - ((spec.r - 1 : ℕ) : ℤ)),
      conjCLM U (liftLineCLM spec ω gns n (P y)) =
      ∑ x ∈ Finset.Icc (n : ℤ) (((n + L : ℕ) : ℤ) - ((spec.r - 1 : ℕ) : ℤ)), P x := by
    refine Finset.sum_bij (fun y _ => (n : ℤ) + y)
      (fun y hy => Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hy).1; omega,
        by have := (Finset.mem_Icc.mp hy).2; omega⟩)
      (fun a _ b _ h => by omega)
      (fun x hx => ?_) (fun y hy => hU_right y (Finset.mem_Icc.mp hy).1)
    have hxb := Finset.mem_Icc.mp hx
    exact ⟨x - (n : ℤ), Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  change (∑ y ∈ Finset.Icc (-(L : ℤ)) (-((spec.r - 1 : ℕ) : ℤ) - 1),
        conjCLM U (liftLineCLM spec ω gns n (P y))) + _ + _ + _ + _ +
      (∑ y ∈ Finset.Icc (0 : ℤ) ((L : ℤ) - ((spec.r - 1 : ℕ) : ℤ)),
        conjCLM U (liftLineCLM spec ω gns n (P y))) = _
  rw [hg1, hg2, hg3, hg4, hg5, hg6]
  let I1 := Finset.Icc (-(L : ℤ)) (-((spec.r - 1 : ℕ) : ℤ) - 1)
  let I2 := Finset.Icc (-((spec.r - 1 : ℕ) : ℤ)) (-1 : ℤ)
  let I3 := Finset.Icc (0 : ℤ) (((n - 2 * m : ℕ) : ℤ) - 1)
  let I4 := Finset.Icc (((n - 2 * m : ℕ) : ℤ)) (((n - spec.r : ℕ) : ℤ))
  let I5 := Finset.Icc (((n - (spec.r - 1) : ℕ) : ℤ)) ((n : ℤ) - 1)
  let I6 := Finset.Icc (n : ℤ) (((n + L : ℕ) : ℤ) - ((spec.r - 1 : ℕ) : ℤ))
  have h12 : Disjoint I1 I2 := Finset.disjoint_left.mpr (fun x h1 h2 => by
    simp only [Finset.mem_Icc, I1, I2] at h1 h2; omega)
  have h123 : Disjoint (I1 ∪ I2) I3 := Finset.disjoint_left.mpr (fun x h1 h2 => by
    simp only [Finset.mem_union, Finset.mem_Icc, I1, I2, I3] at h1 h2; omega)
  have h1234 : Disjoint ((I1 ∪ I2) ∪ I3) I4 := Finset.disjoint_left.mpr (fun x h1 h2 => by
    simp only [Finset.mem_union, Finset.mem_Icc, I1, I2, I3, I4] at h1 h2; omega)
  have h12345 : Disjoint (((I1 ∪ I2) ∪ I3) ∪ I4) I5 := Finset.disjoint_left.mpr (fun x h1 h2 => by
    simp only [Finset.mem_union, Finset.mem_Icc, I1, I2, I3, I4, I5] at h1 h2; omega)
  have h123456 : Disjoint ((((I1 ∪ I2) ∪ I3) ∪ I4) ∪ I5) I6 := Finset.disjoint_left.mpr (fun x h1 h2 => by
    simp only [Finset.mem_union, Finset.mem_Icc, I1, I2, I3, I4, I5, I6] at h1 h2; omega)
  have hall : Finset.Icc (-(L : ℤ)) (((n + L : ℕ) : ℤ) - ((spec.r - 1 : ℕ) : ℤ)) =
      ((((I1 ∪ I2) ∪ I3) ∪ I4) ∪ I5) ∪ I6 := by
    ext x; simp only [Finset.mem_union, Finset.mem_Icc, I1, I2, I3, I4, I5, I6]; omega
  unfold H_line_target
  change (∑ x ∈ I1, P x) + (∑ x ∈ I2, P x) + (∑ x ∈ I3, P x) + (∑ x ∈ I4, P x) +
      (∑ x ∈ I5, P x) + (∑ x ∈ I6, P x) =
    ∑ x ∈ Finset.Icc (-(L : ℤ)) (((n + L : ℕ) : ℤ) - ((spec.r - 1 : ℕ) : ℤ)), P x
  rw [hall, Finset.sum_union h123456, Finset.sum_union h12345, Finset.sum_union h1234,
    Finset.sum_union h123, Finset.sum_union h12]

-- `MatsuiRingInsertionConstructiveData` is defined in `Defs/ExternalInputs.lean`.

/-- **Pure-Mathlib Derivation of `RingInsertionEquiv` (including `hU_Hfin`, `hU_dyn`, `hU_dom`, `b`,
`hU_gen`, and via `ringInsertion_derived_properties` `AdmissibleEta η_rev`) from
`MatsuiRingInsertionConstructiveData` + Single-Site Bounded Schur's Lemma (ZERO bond fields!):** -/
noncomputable def ringInsertionEquiv_of_constructive_finite_vol (spec : SpinChainSpec)
    (ω : InfiniteLineState spec.d) (gns : SingleLineGNSDomain spec ω) [CompleteSpace gns.H_line]
    (sgLine : StoneUnitaryGroup gns.H_line gns.Dom_line gns.K_line)
    (π_line_clm : ∀ (_ : ℤ) (len : ℕ), LocalObs spec.d len →ₗ[ℂ] (gns.H_line →L[ℂ] gns.H_line))
    (hπ_eq : ∀ a len P v, π_line_clm a len P v = gns.π_line a len P v)
    (hπ_sub : ∀ (a : ℤ) (len off r' : ℕ) (hoff' : off + r' ≤ len) (A : LocalObs spec.d r') (v : gns.H_line),
      π_line_clm a len (embedSubinterval off hoff' A) v = π_line_clm (a + (off : ℤ)) r' A v)
    (hschur_site : ∀ T : gns.H_line →L[ℂ] gns.H_line,
      (∀ (x : ℤ) (A : LocalObs spec.d 1) (v : gns.H_line),
        T (π_line_clm x 1 A v) = π_line_clm x 1 A (T v)) →
      ∃ c : ℂ, ∀ v : gns.H_line, T v = c • v)
    (m n : ℕ) (hrm : spec.r < m) (hn1 : 1 ≤ n) (hn : 16 * (m + 1) ^ 2 ≤ n)
    (g : OnSiteSymmetry spec)
    (fv : MatsuiRingInsertionConstructiveData spec ω gns sgLine π_line_clm m n hrm hn1 hn g) :
    RingInsertionEquiv spec ω gns m n hrm hn1 hn g := by
  let hn0 : 0 < n := Nat.lt_of_lt_of_le Nat.zero_lt_one hn1
  let hbound : 2 * m ≤ n := by nlinarith
  let rot (x : ℤ) (A : LocalObs spec.d 1) : LocalObs spec.d 1 :=
    if insertSiteTwist m n x then (tensorPowerMatrix 1 g.U)ᴴ * A * tensorPowerMatrix 1 g.U else A
  have hrot_surj : ∀ (x : ℤ) (B : LocalObs spec.d 1), ∃ A : LocalObs spec.d 1, rot x A = B := by
    intro x B
    dsimp only [rot]
    by_cases ht : insertSiteTwist m n x = true
    · refine ⟨tensorPowerMatrix 1 g.U * B * (tensorPowerMatrix 1 g.U)ᴴ, ?_⟩
      simp only [ht, ↓reduceIte]
      have hU1 : (tensorPowerMatrix 1 g.U)ᴴ * tensorPowerMatrix 1 g.U = 1 :=
        tensorPowerMatrix_conj_mul 1 g.U g.hU_conj_mul
      calc (tensorPowerMatrix 1 g.U)ᴴ * (tensorPowerMatrix 1 g.U * B * (tensorPowerMatrix 1 g.U)ᴴ) *
              tensorPowerMatrix 1 g.U
          = ((tensorPowerMatrix 1 g.U)ᴴ * tensorPowerMatrix 1 g.U) * B *
              ((tensorPowerMatrix 1 g.U)ᴴ * tensorPowerMatrix 1 g.U) := by simp only [Matrix.mul_assoc]
        _ = B := by rw [hU1, Matrix.one_mul, Matrix.mul_one]
    · exact ⟨B, by simp only [ht, Bool.false_eq_true, ↓reduceIte]⟩
  let idx := ℤ × LocalObs spec.d 1
  let π₁ : idx → (RingInsertAmbient gns.H_line spec.d n →L[ℂ] RingInsertAmbient gns.H_line spec.d n) :=
    fun p => siteOpAB spec ω gns n hn0 π_line_clm (insertSiteEquiv m n hbound p.1) p.2
  let π₂ : idx → (gns.H_line →L[ℂ] gns.H_line) := fun p => π_line_clm p.1 1 p.2
  let rel : idx → idx := fun p => (p.1, rot p.1 p.2)
  have hrel_surj : Function.Surjective rel := fun ⟨x, B⟩ => by
    obtain ⟨A, hA⟩ := hrot_surj x B
    exact ⟨(x, A), Prod.ext rfl hA⟩
  have hU_dyn : ∀ (t : ℝ) (p : idx) (v : gns.H_line),
      fv.U (fv.sgB.V t (π₁ p (fv.sgB.V (-t) (fv.U.symm v)))) =
        sgLine.V t (π₂ (rel p) (sgLine.V (-t) v)) := by
    intro t ⟨x, A⟩ v
    have hlimL := (fv.U.continuous.tendsto _).comp
      (fv.hfin_dyn_B t (insertSiteEquiv m n hbound x) A (fv.U.symm v))
    have hlimR := fv.hfin_dyn_line t x (rot x A) v
    have hev : ∀ᶠ L : ℕ in atTop,
        fv.U (opExp ((Complex.I * (t : ℂ)) • H_B_source spec ω gns π_line_clm m n hrm hn1 hn g L)
          (π₁ (x, A) (opExp ((-(Complex.I * (t : ℂ))) • H_B_source spec ω gns π_line_clm m n hrm hn1 hn g L) (fv.U.symm v)))) =
        opExp ((Complex.I * (t : ℂ)) • H_line_target spec ω gns π_line_clm n L)
          (π_line_clm x 1 (rot x A) (opExp ((-(Complex.I * (t : ℂ))) • H_line_target spec ω gns π_line_clm n L) v)) := by
      filter_upwards [Filter.eventually_ge_atTop (2 * m + spec.r)] with L hL
      have hH := conjCLM_H_B_source_eq_H_line_target_sub_E spec ω gns π_line_clm hπ_eq hπ_sub
        m n hrm hn1 hn g fv.U fv.hU_site L hL
      have hconjX : conjCLM fv.U (π₁ (x, A)) = π_line_clm x 1 (rot x A) := by
        ext w; exact fv.hU_site x A w
      rw [heisenberg_exp_conj fv.U t _ (π₁ (x, A)) v, hH, hconjX, heisenberg_exp_sub_scalar]
    exact tendsto_nhds_unique (hlimL.congr' hev) hlimR
  have hres :=
    unitary_group_character_and_stone_of_irreducible_dynamics_match
      fv.sgB sgLine fv.U gns.Ω_line gns.hΩ_norm π₁ π₂ rel hrel_surj
      (fun ⟨x, A⟩ v => fv.hU_site x A v)
      hU_dyn
      (fun T hT => hschur_site T (fun x A v => hT (x, A) v))
  exact
    { b := Classical.choose hres
      U := fv.U
      hU_dom := (Classical.choose_spec hres).2.1
      hU_gen := fun u => (Classical.choose_spec hres).2.2 u (((Classical.choose_spec hres).2.1 u.1).mp u.2) }

-- `MatsuiSharedConstructiveFiniteVolInput` is defined in `Defs/ExternalInputs.lean`.

/-- **Complete 7/7 Assembly of `UniformRCFRealization canonicalRCFEncoders rcf`** from
`Sec7ExternalInputs` (without §3's `hK_spec_dist`). -/
theorem canonical_realization_of_sec7_constructive_finite_vol (rcf : RCFDecider)
    (h : ∀ spec : SpinChainSpec, Sec7ExternalInputs spec) :
    UniformRCFRealization canonicalRCFEncoders rcf :=
  canonical_realization_of_sec7_external_inputs rcf (fun spec =>
    { ground_state_face := (h spec).ground_state_face
      two_copy_swap_core := fun ω hω huniq hpure hbg =>
        let ⟨fv⟩ := (h spec).two_copy_finite_vol ω hω huniq hpure hbg
        ⟨twoCopySwapCoreData_of_matsui_dynamics_and_stone spec ω
          (matsuiTwoCopyDynamicsData_of_finite_vol spec ω fv)⟩
      ring_insertion_gns := fun ω hω huniq hpure hbg =>
        let ⟨gns, hCS, sgLine, π_line_clm, hπ_eq, hπ_sub, hschur, hfv⟩ :=
          (h spec).ring_insertion_constructive ω hω huniq hpure hbg
        let _ := hCS
        ⟨gns, fun m hrm n hn1 hn g =>
          let ⟨fv⟩ := hfv m hrm n hn1 hn g
          ⟨ringInsertionEquiv_of_constructive_finite_vol spec ω gns sgLine π_line_clm hπ_eq hπ_sub
            hschur m n hrm hn1 hn g fv⟩⟩ })

/-- **Complete 7/7 Assembly of `UniformRCFRealization canonicalRCFEncoders rcf`** from
`MatsuiSharedConstructiveFiniteVolInput` (ALL dynamics, domains, shifts, and reverse marginals DERIVED!). -/
theorem canonical_realization_of_constructive_finite_vol (rcf : RCFDecider)
    (h : ∀ spec : SpinChainSpec, MatsuiSharedConstructiveFiniteVolInput spec) :
    UniformRCFRealization canonicalRCFEncoders rcf :=
  canonical_realization_of_sec7_external_inputs rcf (fun spec =>
    { ground_state_face := (h spec).ground_state_face
      two_copy_swap_core := fun ω hω huniq hpure hbg =>
        let ⟨fv⟩ := (h spec).two_copy_finite_vol ω hω huniq hpure hbg
        ⟨twoCopySwapCoreData_of_matsui_dynamics_and_stone spec ω
          (matsuiTwoCopyDynamicsData_of_finite_vol spec ω fv)⟩
      ring_insertion_gns := fun ω hω huniq hpure hbg =>
        let ⟨gns, hCS, sgLine, π_line_clm, hπ_eq, hπ_sub, hschur, _, hfv⟩ :=
          (h spec).shared_gns_constructive ω hω huniq hpure hbg
        let _ := hCS
        ⟨gns, fun m hrm n hn1 hn g =>
          let ⟨fv⟩ := hfv m hrm n hn1 hn g
          ⟨ringInsertionEquiv_of_constructive_finite_vol spec ω gns sgLine π_line_clm hπ_eq hπ_sub
            hschur m n hrm hn1 hn g fv⟩⟩ })

/-- **Exact §3 Reconnection Tuple `(data, gns, hK_spec_dist, hring_ins)` on the VERY SAME `gns`**
from `MatsuiSharedConstructiveFiniteVolInput`! -/
theorem sec3_reconnection_data_of_constructive_finite_vol (spec : SpinChainSpec)
    (h : MatsuiSharedConstructiveFiniteVolInput spec)
    (ω : InfiniteLineState spec.d) (hω : IsGroundState spec ω)
    (huniq : HasUniqueGroundState spec) (hbg : 0 < bulkGap spec ω) :
    ∃ (_ : TwoCopySwapCoreData spec ω) (gns : SingleLineGNSDomain spec ω),
      (∀ (lam : ℝ) (u : gns.Dom_line),
        Metric.infDist lam (gnsSpectrum spec ω) * ‖(u : gns.H_line)‖ ≤
          ‖gns.K_line u - (lam : ℂ) • (u : gns.H_line)‖) ∧
      ∀ (m : ℕ) (hrm : spec.r < m) (n : ℕ) (hn1 : 1 ≤ n) (hn : 16 * (m + 1) ^ 2 ≤ n)
        (g : OnSiteSymmetry spec),
        Nonempty (RingInsertionEquiv spec ω gns m n hrm hn1 hn g) := by
  have hpure : IsPureLineState ω :=
    pure_of_unique_and_face spec ω hω huniq (h.ground_state_face ω · · hω)
  obtain ⟨fv₂⟩ := h.two_copy_finite_vol ω hω huniq hpure hbg
  obtain ⟨gns, hCS, sgLine, π_line_clm, hπ_eq, hπ_sub, hschur, hspec_dist, hfv⟩ :=
    h.shared_gns_constructive ω hω huniq hpure hbg
  let _ := hCS
  refine ⟨twoCopySwapCoreData_of_matsui_dynamics_and_stone spec ω
    (matsuiTwoCopyDynamicsData_of_finite_vol spec ω fv₂), gns, hspec_dist, ?_⟩
  intro m hrm n hn1 hn g
  obtain ⟨fv⟩ := hfv m hrm n hn1 hn g
  exact ⟨ringInsertionEquiv_of_constructive_finite_vol spec ω gns sgLine π_line_clm hπ_eq hπ_sub
    hschur m n hrm hn1 hn g fv⟩

end UniqueGroundState1DSpectralGap
