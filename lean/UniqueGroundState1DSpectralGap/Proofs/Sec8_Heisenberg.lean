-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import UniqueGroundState1DSpectralGap.Defs.CitedInputs
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

namespace UniqueGroundState1DSpectralGap

open scoped BigOperators Matrix ComplexOrder
open Filter Topology

/-! ## Section 8: Concrete spin-one Heisenberg antiferromagnet

Verifies unconditionally on the concrete `spinOneHeisenberg : SpinChainSpec` (`d = 3`, `r = 2`,
standard spin-1 weight basis `{|1⟩, |0⟩, |-1⟩}`):
1. `S^x² + S^y² + S^z² = 2 I₃`.
2. Every entry of `p = ∑_{a=1}^3 S^a ⊗ S^a` equals the exact integer `spinOneHeisenbergIntEntry σ τ`,
   hence `NamesInteraction spinOneHeisenberg spinOneHeisenbergName` (independent of any algorithm).
3. Every spin-1 rotation `U` (`IsSpinOneRotation U`) preserves `spinOneHeisenberg.p` and
   therefore defines an `OnSiteSymmetry spinOneHeisenberg`.
4. `0 < Real.log 20 / 784`.
5. Full application of Proposition 2.1 (`b = 2`), Theorem 3.1, Theorem 1.1, and Theorem 7.1
   given OpenAI Theorem 1.1 (`OpenAISpinOneEvenRingInput`). -/

private theorem sqrt_two_sq_complex : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = (2 : ℂ) := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

private theorem inv_sqrt_two_sq_complex : (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) ^ 2 = (1 / 2 : ℂ) := by
  rw [← Complex.ofReal_pow, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

/-- Normalization `∑_{a=1}^3 (S^a)^2 = 2 I₃` in the standard spin-1 weight basis. -/
theorem spinOne_casimir_eq_two :
    spinOneSx * spinOneSx + spinOneSy * spinOneSy + spinOneSz * spinOneSz = (2 : ℂ) • 1 := by
  ext i j
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply,
    Fin.sum_univ_three, smul_eq_mul]
  fin_cases i <;> fin_cases j <;>
    simp [spinOneSx, spinOneSy, spinOneSz] <;>
    ring_nf <;>
    simp [Complex.I_sq, inv_pow, sqrt_two_sq_complex] <;>
    norm_num

/-- Exact entry evaluation: in `{|1⟩, |0⟩, |-1⟩}`, every entry of
`spinOneHeisenbergP = ∑_{a=1}^3 S^a ⊗ S^a` equals the exact integer `spinOneHeisenbergIntEntry σ τ`. -/
theorem spinOneHeisenbergP_eq_int (σ τ : Fin 2 → Fin 3) :
    spinOneHeisenbergP σ τ = (spinOneHeisenbergIntEntry σ τ : ℂ) := by
  have hσ : σ = ![σ 0, σ 1] := by ext i; fin_cases i <;> rfl
  have hτ : τ = ![τ 0, τ 1] := by ext i; fin_cases i <;> rfl
  generalize ha : σ 0 = a
  generalize hb : σ 1 = b
  generalize hc : τ 0 = c
  generalize hd : τ 1 = d
  rw [hσ, hτ, ha, hb, hc, hd]
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [spinOneHeisenbergP, spinOneHeisenbergIntEntry, spinOneSx, spinOneSy, spinOneSz] <;>
    ring_nf <;>
    simp [Complex.I_sq, sqrt_two_sq_complex] <;>
    norm_num

/-- `spinOneHeisenbergName` is a valid certified rational entry name for `spinOneHeisenberg`. -/
theorem spinOneHeisenberg_namesInteraction :
    NamesInteraction spinOneHeisenberg spinOneHeisenbergName := by
  intro m σ τ
  change (RatComplexBox.ofInt (spinOneHeisenbergIntEntry σ τ)).Mem (spinOneHeisenbergP σ τ)
  rw [spinOneHeisenbergP_eq_int σ τ]
  simp [RatComplexBox.Mem, RatComplexBox.ofInt]

/-- Every spin-1 rotation `U` (`IsSpinOneRotation U`) preserves `spinOneHeisenberg.p` and
therefore defines an `OnSiteSymmetry spinOneHeisenberg`. -/
theorem spinOne_rotation_preserves_heisenberg (U : Matrix (Fin 3) (Fin 3) ℂ)
    (hU : IsSpinOneRotation U) :
    ∃ g : OnSiteSymmetry spinOneHeisenberg, g.U = U := by
  obtain ⟨hU1, hU2, R, hR_orth, hR_act⟩ := hU
  refine ⟨⟨U, hU1, hU2, ?_⟩, rfl⟩
  -- Prove `(U ⊗ U) * (∑ a, S^a ⊗ S^a) * (U ⊗ U)ᴴ = ∑ a, (U S^a Uᴴ) ⊗ (U S^a Uᴴ) = ∑ b, S^b ⊗ S^b`.
  change tensorPowerMatrix 2 U * spinOneHeisenbergP * (tensorPowerMatrix 2 U)ᴴ =
    spinOneHeisenbergP
  ext σ τ
  have htp_conj : (tensorPowerMatrix 2 U)ᴴ = tensorPowerMatrix 2 Uᴴ := by
    ext x y
    simp [Matrix.conjTranspose_apply, tensorPowerMatrix, Fin.prod_univ_two]
  rw [htp_conj]
  -- Expand `(tensorPowerMatrix 2 U * p * tensorPowerMatrix 2 Uᴴ) σ τ`:
  have hterm_eq : ∀ a : Fin 3,
      ∑ x : Fin 2 → Fin 3, ∑ y : Fin 2 → Fin 3,
        tensorPowerMatrix 2 U σ x *
          (spinOneGen a (x 0) (y 0) * spinOneGen a (x 1) (y 1)) *
          tensorPowerMatrix 2 Uᴴ y τ =
      (U * spinOneGen a * Uᴴ) (σ 0) (τ 0) * (U * spinOneGen a * Uᴴ) (σ 1) (τ 1) := by
    intro a
    have hsplit : ∀ (f : Fin 3 → Fin 3 → ℂ),
        ∑ x : Fin 2 → Fin 3, f (x 0) (x 1) = ∑ i : Fin 3, ∑ j : Fin 3, f i j := by
      intro f
      let e : (Fin 2 → Fin 3) ≃ Fin 3 × Fin 3 :=
        { toFun := fun x => (x 0, x 1)
          invFun := fun p k => if k = 0 then p.1 else p.2
          left_inv := fun x => by ext k; fin_cases k <;> rfl
          right_inv := fun ⟨_, _⟩ => rfl }
      rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
      rfl
    simp only [tensorPowerMatrix, Fin.prod_univ_two]
    have h1 := hsplit (fun i j => ∑ y : Fin 2 → Fin 3,
      U (σ 0) i * U (σ 1) j * (spinOneGen a i (y 0) * spinOneGen a j (y 1)) *
        (Uᴴ (y 0) (τ 0) * Uᴴ (y 1) (τ 1)))
    rw [h1]
    have h2 : ∀ i j : Fin 3,
        ∑ y : Fin 2 → Fin 3,
          U (σ 0) i * U (σ 1) j * (spinOneGen a i (y 0) * spinOneGen a j (y 1)) *
            (Uᴴ (y 0) (τ 0) * Uᴴ (y 1) (τ 1)) =
        ∑ k : Fin 3, ∑ l : Fin 3,
          U (σ 0) i * U (σ 1) j * (spinOneGen a i k * spinOneGen a j l) *
            (Uᴴ k (τ 0) * Uᴴ l (τ 1)) :=
      fun i j => hsplit (fun k l =>
        U (σ 0) i * U (σ 1) j * (spinOneGen a i k * spinOneGen a j l) *
          (Uᴴ k (τ 0) * Uᴴ l (τ 1)))
    simp_rw [h2]
    simp only [Matrix.mul_apply]
    -- Factor double sum `(∑ i k, U σ0 i * S i k * Uᴴ k τ0) * (∑ j l, U σ1 j * S j l * Uᴴ l τ1)`
    calc
      ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
          U (σ 0) i * U (σ 1) j * (spinOneGen a i k * spinOneGen a j l) *
            (Uᴴ k (τ 0) * Uᴴ l (τ 1))
          = ∑ i : Fin 3, ∑ k : Fin 3, ∑ j : Fin 3, ∑ l : Fin 3,
              (U (σ 0) i * spinOneGen a i k * Uᴴ k (τ 0)) *
              (U (σ 1) j * spinOneGen a j l * Uᴴ l (τ 1)) := by
            refine Finset.sum_congr rfl (fun i _ => ?_)
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun j _ =>
              Finset.sum_congr rfl (fun l _ => by ring)))
      _ = (∑ i : Fin 3, ∑ k : Fin 3, U (σ 0) i * spinOneGen a i k * Uᴴ k (τ 0)) *
          (∑ j : Fin 3, ∑ l : Fin 3, U (σ 1) j * spinOneGen a j l * Uᴴ l (τ 1)) := by
            simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
      _ = (∑ k : Fin 3, (∑ i : Fin 3, U (σ 0) i * spinOneGen a i k) * Uᴴ k (τ 0)) *
          (∑ l : Fin 3, (∑ j : Fin 3, U (σ 1) j * spinOneGen a j l) * Uᴴ l (τ 1)) := by
            congr 1
            · rw [Finset.sum_comm]; refine Finset.sum_congr rfl (fun k _ => ?_); rw [Finset.sum_mul]
            · rw [Finset.sum_comm]; refine Finset.sum_congr rfl (fun l _ => ?_); rw [Finset.sum_mul]
  have hp_sum : ∀ x y : Fin 2 → Fin 3,
      spinOneHeisenbergP x y = ∑ a : Fin 3, spinOneGen a (x 0) (y 0) * spinOneGen a (x 1) (y 1) := by
    intro x y
    simp [spinOneHeisenbergP, Fin.sum_univ_three, spinOneGen]
  have hlhs :
      (tensorPowerMatrix 2 U * spinOneHeisenbergP * tensorPowerMatrix 2 Uᴴ) σ τ =
      ∑ a : Fin 3, (U * spinOneGen a * Uᴴ) (σ 0) (τ 0) * (U * spinOneGen a * Uᴴ) (σ 1) (τ 1) := by
    simp only [Matrix.mul_apply, hp_sum]
    calc
      ∑ y : Fin 2 → Fin 3,
          (∑ x : Fin 2 → Fin 3, tensorPowerMatrix 2 U σ x *
            ∑ a : Fin 3, spinOneGen a (x 0) (y 0) * spinOneGen a (x 1) (y 1)) *
          tensorPowerMatrix 2 Uᴴ y τ
          = ∑ a : Fin 3, ∑ x : Fin 2 → Fin 3, ∑ y : Fin 2 → Fin 3,
              tensorPowerMatrix 2 U σ x *
                (spinOneGen a (x 0) (y 0) * spinOneGen a (x 1) (y 1)) *
                tensorPowerMatrix 2 Uᴴ y τ := by
            simp_rw [Finset.mul_sum, Finset.sum_mul]
            rw [Finset.sum_comm]
            have hsw : ∀ y : Fin 2 → Fin 3,
                ∑ x : Fin 2 → Fin 3, ∑ a : Fin 3,
                  tensorPowerMatrix 2 U σ x *
                    (spinOneGen a (x 0) (y 0) * spinOneGen a (x 1) (y 1)) *
                    tensorPowerMatrix 2 Uᴴ y τ =
                ∑ a : Fin 3, ∑ x : Fin 2 → Fin 3,
                  tensorPowerMatrix 2 U σ x *
                    (spinOneGen a (x 0) (y 0) * spinOneGen a (x 1) (y 1)) *
                    tensorPowerMatrix 2 Uᴴ y τ :=
              fun _ => Finset.sum_comm
            calc
              ∑ x : Fin 2 → Fin 3, ∑ y : Fin 2 → Fin 3, ∑ a : Fin 3,
                  tensorPowerMatrix 2 U σ x *
                    (spinOneGen a (x 0) (y 0) * spinOneGen a (x 1) (y 1)) *
                    tensorPowerMatrix 2 Uᴴ y τ
                  = ∑ y : Fin 2 → Fin 3, ∑ x : Fin 2 → Fin 3, ∑ a : Fin 3,
                      tensorPowerMatrix 2 U σ x *
                        (spinOneGen a (x 0) (y 0) * spinOneGen a (x 1) (y 1)) *
                        tensorPowerMatrix 2 Uᴴ y τ := Finset.sum_comm
              _ = ∑ y : Fin 2 → Fin 3, ∑ a : Fin 3, ∑ x : Fin 2 → Fin 3,
                    tensorPowerMatrix 2 U σ x *
                      (spinOneGen a (x 0) (y 0) * spinOneGen a (x 1) (y 1)) *
                      tensorPowerMatrix 2 Uᴴ y τ :=
                    Finset.sum_congr rfl (fun y _ => hsw y)
              _ = ∑ a : Fin 3, ∑ y : Fin 2 → Fin 3, ∑ x : Fin 2 → Fin 3,
                    tensorPowerMatrix 2 U σ x *
                      (spinOneGen a (x 0) (y 0) * spinOneGen a (x 1) (y 1)) *
                      tensorPowerMatrix 2 Uᴴ y τ := Finset.sum_comm
              _ = ∑ a : Fin 3, ∑ x : Fin 2 → Fin 3, ∑ y : Fin 2 → Fin 3,
                    tensorPowerMatrix 2 U σ x *
                      (spinOneGen a (x 0) (y 0) * spinOneGen a (x 1) (y 1)) *
                      tensorPowerMatrix 2 Uᴴ y τ :=
                    Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
      _ = ∑ a : Fin 3, (U * spinOneGen a * Uᴴ) (σ 0) (τ 0) * (U * spinOneGen a * Uᴴ) (σ 1) (τ 1) :=
            Finset.sum_congr rfl (fun a _ => hterm_eq a)
  rw [hlhs, hp_sum σ τ]
  simp_rw [hR_act, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  -- Now use orthogonality `∑_a R_{a,b} R_{a,c} = δ_{b,c}` from `Rᵀ * R = 1`:
  have horth : ∀ b c : Fin 3, ∑ a : Fin 3, (R a b : ℂ) * (R a c : ℂ) = if b = c then 1 else 0 := by
    intro b c
    have hreal : ∑ a : Fin 3, R a b * R a c = if b = c then 1 else 0 := by
      have hbc := congrFun (congrFun hR_orth b) c
      simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using hbc
    have hc_cast := congrArg (fun r : ℝ => (r : ℂ)) hreal
    by_cases hbc : b = c
    · simp only [hbc, ↓reduceIte] at hc_cast ⊢
      simpa [Complex.ofReal_sum] using hc_cast
    · simp only [hbc, ↓reduceIte] at hc_cast ⊢
      simpa [Complex.ofReal_sum] using hc_cast
  calc
    ∑ a : Fin 3,
        (∑ b : Fin 3, (R a b : ℂ) * spinOneGen b (σ 0) (τ 0)) *
        (∑ c : Fin 3, (R a c : ℂ) * spinOneGen c (σ 1) (τ 1))
        = ∑ b : Fin 3, ∑ c : Fin 3,
            (∑ a : Fin 3, (R a b : ℂ) * (R a c : ℂ)) *
              (spinOneGen b (σ 0) (τ 0) * spinOneGen c (σ 1) (τ 1)) := by
          simp_rw [Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun b _ => ?_)
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun c _ => ?_)
          refine Finset.sum_congr rfl (fun a _ => by ring)
    _ = ∑ b : Fin 3, spinOneGen b (σ 0) (τ 0) * spinOneGen b (σ 1) (τ 1) := by
          refine Finset.sum_congr rfl (fun b _ => ?_)
          simp_rw [horth]
          simp

/-- Positivity of the OpenAI Theorem 1.1 lower bound `(log 20) / 784 > 0`. -/
theorem log_twenty_div_784_pos : 0 < Real.log 20 / 784 := by
  have hlog : 0 < Real.log 20 := Real.log_pos (by norm_num : (1 : ℝ) < 20)
  linarith

/-- Proof of **Section 8 (Spin-One Heisenberg Antiferromagnet)** given Proposition 2.1,
Theorem 3.1 (pos), Theorem 1.1 (computable), and Theorem 7.1. -/
theorem thm_8_1_spin_one_heisenberg_of
    (hProp21 : ∀ (spec : SpinChainSpec) (_liZou : LiZouDisentanglingInput spec)
      (b : ℕ) (_hb : 1 ≤ b) (δ : ℝ) (_hδ : 0 < δ),
      (∃ N₀ : ℕ, ∀ (n : ℕ) (hn : 1 ≤ b * n), N₀ ≤ n → δ ≤ ringUntwistedGap spec (b * n) hn) →
      ∃ ω : InfiniteLineState spec.d,
        IsGroundState spec ω ∧ HasUniqueGroundState spec ∧ δ ≤ bulkGap spec ω)
    (hThm31 : ∀ (spec : SpinChainSpec) (_ukai : UkaiFactorizationInput spec)
      (_recon : ReconnectionBridgeInput spec) (ω : InfiniteLineState spec.d),
      IsGroundState spec ω → HasUniqueGroundState spec → 0 < bulkGap spec ω →
      (∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ (n : ℕ) (hn : 1 ≤ n), N₀ ≤ n →
        ∀ g : OnSiteSymmetry spec, |ringGap spec n hn g - bulkGap spec ω| < ε) ∧
      (∃ K₀ : ℕ, ∀ k : ℕ, K₀ ≤ k → ∀ g : OnSiteSymmetry spec,
        0 < ringGap spec (2 * k + 1) (Nat.succ_le_succ (Nat.zero_le (2 * k))) g))
    (hComp : ∀ (enc : RCFEncoders) (rcf : RCFDecider),
      UniformRCFRealization enc rcf →
      let alg := buildUniformAlgorithms enc rcf
      ∀ (spec : SpinChainSpec) (_bg : ChainBackgroundInputs spec)
        (name : EntryName spec.d spec.r),
        NamesInteraction spec name →
        ∀ (ω : InfiniteLineState spec.d),
          IsGroundState spec ω → HasUniqueGroundState spec →
          ∀ (δ : ℚ), 0 < δ →
            (∃ t : ℕ, ∃ q : ℚ, alg.computeGapStep spec.d spec.r name δ t = some q) ∧
            (∀ t : ℕ, ∀ q : ℚ, alg.computeGapStep spec.d spec.r name δ t = some q →
              |(q : ℝ) - bulkGap spec ω| < (δ : ℝ)))
    (hRate : ∀ (enc : RCFEncoders) (rcf : RCFDecider),
      UniformRCFRealization enc rcf →
      let alg := buildUniformAlgorithms enc rcf
      ∀ (spec : SpinChainSpec) (_bg : ChainBackgroundInputs spec)
        (name : EntryName spec.d spec.r),
        NamesInteraction spec name →
        ∀ (ω : InfiniteLineState spec.d),
          IsGroundState spec ω → HasUniqueGroundState spec →
          ∀ (δ : ℚ), 0 < δ →
            (∃ t : ℕ, ∃ n₀ : ℕ, alg.computeThresholdStep spec.d spec.r name δ t = some n₀) ∧
            (∀ t : ℕ, ∀ n₀ : ℕ, alg.computeThresholdStep spec.d spec.r name δ t = some n₀ →
              ∀ (n : ℕ) (hn : 1 ≤ n), n₀ ≤ n → ∀ g : OnSiteSymmetry spec,
                |ringGap spec n hn g - bulkGap spec ω| < (δ : ℝ)))
    (oai : OpenAISpinOneEvenRingInput)
    (bg : ChainBackgroundInputs spinOneHeisenberg)
    (enc : RCFEncoders) (rcf : RCFDecider)
    (real : UniformRCFRealization enc rcf) :
    (spinOneSx * spinOneSx + spinOneSy * spinOneSy + spinOneSz * spinOneSz = (2 : ℂ) • 1) ∧
    NamesInteraction spinOneHeisenberg spinOneHeisenbergName ∧
    (∀ U : Matrix (Fin 3) (Fin 3) ℂ, IsSpinOneRotation U →
      ∃ g : OnSiteSymmetry spinOneHeisenberg, g.U = U) ∧
    0 < Real.log 20 / 784 ∧
    ∃ ω : InfiniteLineState 3,
      IsGroundState spinOneHeisenberg ω ∧
      HasUniqueGroundState spinOneHeisenberg ∧
      Real.log 20 / 784 ≤ bulkGap spinOneHeisenberg ω ∧
      (∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ (n : ℕ) (hn : 1 ≤ n), N₀ ≤ n →
        ∀ g : OnSiteSymmetry spinOneHeisenberg,
          |ringGap spinOneHeisenberg n hn g - bulkGap spinOneHeisenberg ω| < ε) ∧
      (∃ K₀ : ℕ, ∀ k : ℕ, K₀ ≤ k → ∀ g : OnSiteSymmetry spinOneHeisenberg,
        0 < ringGap spinOneHeisenberg (2 * k + 1)
          (Nat.succ_le_succ (Nat.zero_le (2 * k))) g) ∧
      (let alg := buildUniformAlgorithms enc rcf
       ∀ δ : ℚ, 0 < δ →
        (∃ t : ℕ, ∃ q : ℚ, alg.computeGapStep 3 2 spinOneHeisenbergName δ t = some q) ∧
        (∀ t : ℕ, ∀ q : ℚ, alg.computeGapStep 3 2 spinOneHeisenbergName δ t = some q →
          |(q : ℝ) - bulkGap spinOneHeisenberg ω| < (δ : ℝ)) ∧
        (∃ t : ℕ, ∃ n₀ : ℕ, alg.computeThresholdStep 3 2 spinOneHeisenbergName δ t = some n₀) ∧
        (∀ t : ℕ, ∀ n₀ : ℕ, alg.computeThresholdStep 3 2 spinOneHeisenbergName δ t = some n₀ →
          ∀ (n : ℕ) (hn : 1 ≤ n), n₀ ≤ n → ∀ g : OnSiteSymmetry spinOneHeisenberg,
            |ringGap spinOneHeisenberg n hn g - bulkGap spinOneHeisenberg ω| < (δ : ℝ))) := by
  have hpos_bound : 0 < Real.log 20 / 784 := log_twenty_div_784_pos
  have hper2 : ∃ N₀ : ℕ, ∀ (n : ℕ) (hn : 1 ≤ 2 * n), N₀ ≤ n →
      Real.log 20 / 784 ≤ ringUntwistedGap spinOneHeisenberg (2 * n) hn :=
    ⟨1152, fun n hn hle => le_of_lt (oai.even_ring_gap n hn (by omega))⟩
  obtain ⟨ω, hω, huniq, hgap_ge⟩ :=
    hProp21 spinOneHeisenberg bg.liZou 2 (by norm_num) (Real.log 20 / 784) hpos_bound hper2
  have hgap_pos : 0 < bulkGap spinOneHeisenberg ω := lt_of_lt_of_le hpos_bound hgap_ge
  obtain ⟨hconv, hodd⟩ := hThm31 spinOneHeisenberg bg.ukai bg.reconnection ω hω huniq hgap_pos
  refine ⟨spinOne_casimir_eq_two, spinOneHeisenberg_namesInteraction,
    spinOne_rotation_preserves_heisenberg, hpos_bound,
    ω, hω, huniq, hgap_ge, hconv, hodd, fun δ hδ => ?_⟩
  obtain ⟨hc1, hc2⟩ :=
    hComp enc rcf real spinOneHeisenberg bg spinOneHeisenbergName
      spinOneHeisenberg_namesInteraction ω hω huniq δ hδ
  obtain ⟨hr1, hr2⟩ :=
    hRate enc rcf real spinOneHeisenberg bg spinOneHeisenbergName
      spinOneHeisenberg_namesInteraction ω hω huniq δ hδ
  exact ⟨hc1, hc2, hr1, hr2⟩

end UniqueGroundState1DSpectralGap
