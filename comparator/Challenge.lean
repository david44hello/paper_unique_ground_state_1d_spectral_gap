-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import UniqueGroundState1DSpectralGap.Defs.SpinChain
public import UniqueGroundState1DSpectralGap.Defs.CertificatesAndAlgorithms
public import UniqueGroundState1DSpectralGap.Defs.CitedInputs
public import UniqueGroundState1DSpectralGap.Defs.ExternalInputs

@[expose] public section

namespace UniqueGroundState1DSpectralGap

open scoped BigOperators Matrix ComplexOrder
open Filter Topology

theorem thm_1_1_equivalence (spec : SpinChainSpec) (bg : ChainBackgroundInputs spec) :
    let cond1 : Prop :=
      ∃ ω : InfiniteLineState spec.d,
        IsGroundState spec ω ∧ HasUniqueGroundState spec ∧ 0 < bulkGap spec ω
    let cond2 : Prop :=
      ∃ δ : ℝ, 0 < δ ∧ ∃ N₀ : ℕ, ∀ (n : ℕ) (hn : 1 ≤ n), N₀ ≤ n →
        δ ≤ ringUntwistedGap spec n hn
    let cond3 : Prop :=
      ∃ b : ℕ, 1 ≤ b ∧ ∃ δ : ℝ, 0 < δ ∧ ∃ N₀ : ℕ, ∀ (n : ℕ) (hn : 1 ≤ b * n), N₀ ≤ n →
        δ ≤ ringUntwistedGap spec (b * n) hn
    let cond4 : Prop :=
      ∃ h : ℚ, 0 < h ∧ HasFiniteCertificate spec h
    (cond1 ↔ cond2) ∧ (cond2 ↔ cond3) ∧ (cond3 ↔ cond4) := by
  sorry

theorem thm_1_1_certificate_iff (spec : SpinChainSpec) (bg : ChainBackgroundInputs spec)
    (h : ℚ) (hh : 0 < h) :
    HasFiniteCertificate spec h ↔
      ∃ ω : InfiniteLineState spec.d,
        IsGroundState spec ω ∧ HasUniqueGroundState spec ∧ (h : ℝ) < bulkGap spec ω := by
  sorry

theorem thm_1_1_semidecidable (enc : RCFEncoders) (rcf : RCFDecider)
    (real : UniformRCFRealization enc rcf) :
    let alg := buildUniformAlgorithms enc rcf
    ∀ (spec : SpinChainSpec) (bg : ChainBackgroundInputs spec)
      (name : EntryName spec.d spec.r),
      NamesInteraction spec name →
      (((∃ t : ℕ, alg.existsCertStep spec.d spec.r name t = true) ↔
        ∃ ω : InfiniteLineState spec.d,
          IsGroundState spec ω ∧ HasUniqueGroundState spec ∧ 0 < bulkGap spec ω) ∧
      (∀ t₁ t₂ : ℕ, t₁ ≤ t₂ →
        alg.runningLower spec.d spec.r name t₁ ≤ alg.runningLower spec.d spec.r name t₂) ∧
      (∀ ω : InfiniteLineState spec.d,
        IsGroundState spec ω → HasUniqueGroundState spec →
          Tendsto (fun t => (alg.runningLower spec.d spec.r name t : ℝ))
            atTop (nhds (bulkGap spec ω))) ∧
      (¬ HasUniqueGroundState spec →
        ∀ t : ℕ, alg.runningLower spec.d spec.r name t = 0)) := by
  sorry

theorem thm_1_1_gap_computable (enc : RCFEncoders) (rcf : RCFDecider)
    (real : UniformRCFRealization enc rcf) :
    let alg := buildUniformAlgorithms enc rcf
    ∀ (spec : SpinChainSpec) (bg : ChainBackgroundInputs spec)
      (name : EntryName spec.d spec.r),
      NamesInteraction spec name →
      ∀ (ω : InfiniteLineState spec.d),
        IsGroundState spec ω → HasUniqueGroundState spec →
        ∀ (δ : ℚ), 0 < δ →
          (∃ t : ℕ, ∃ q : ℚ, alg.computeGapStep spec.d spec.r name δ t = some q) ∧
          (∀ t : ℕ, ∀ q : ℚ, alg.computeGapStep spec.d spec.r name δ t = some q →
            |(q : ℝ) - bulkGap spec ω| < (δ : ℝ)) := by
  sorry

theorem sec_6_promise_decision (enc : RCFEncoders) (rcf : RCFDecider)
    (real : UniformRCFRealization enc rcf) :
    let alg := buildUniformAlgorithms enc rcf
    ∀ (spec : SpinChainSpec) (bg : ChainBackgroundInputs spec)
      (name : EntryName spec.d spec.r),
      NamesInteraction spec name →
      ∀ (ω : InfiniteLineState spec.d),
        IsGroundState spec ω → HasUniqueGroundState spec →
        ∀ (h : ℚ), 0 < h →
          (bulkGap spec ω = 0 ∨ (h : ℝ) ≤ bulkGap spec ω) →
          (∃ t : ℕ, ∃ b : Bool, alg.promiseDecideStep spec.d spec.r name h t = some b) ∧
          (∀ t : ℕ, ∀ b : Bool, alg.promiseDecideStep spec.d spec.r name h t = some b →
            (b = false ↔ bulkGap spec ω = 0) ∧ (b = true ↔ (h : ℝ) ≤ bulkGap spec ω)) := by
  sorry

theorem prop_2_1_periodic_to_uniqueness (spec : SpinChainSpec)
    (liZou : LiZouDisentanglingInput spec)
    (b : ℕ) (hb : 1 ≤ b) (δ : ℝ) (hδ : 0 < δ)
    (hper : ∃ N₀ : ℕ, ∀ (n : ℕ) (hn : 1 ≤ b * n), N₀ ≤ n → δ ≤ ringUntwistedGap spec (b * n) hn) :
    ∃ ω : InfiniteLineState spec.d,
      IsGroundState spec ω ∧ HasUniqueGroundState spec ∧ δ ≤ bulkGap spec ω := by
  sorry

theorem thm_3_1_twisted_ring_convergence_pos (spec : SpinChainSpec)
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
  sorry

theorem thm_3_1_twisted_ring_convergence_zero (spec : SpinChainSpec)
    (ω : InfiniteLineState spec.d) (hω : IsGroundState spec ω)
    (huniq : HasUniqueGroundState spec) (hzero : bulkGap spec ω = 0) :
    ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ (n : ℕ) (hn : 1 ≤ n), N₀ ≤ n →
      ∀ g : OnSiteSymmetry spec, |ringGap spec n hn g| < ε := by
  sorry

theorem thm_4_1_effective_perturbation_stability (P : ProductFrameRing)
    (hB : P.SatisfiesBounds) (h : ℝ) (hh : 0 < h) (hhg : h < P.g)
    (hsmall : P.ε * flowConstC P.M h < min 1 (P.k * (1 - h / P.g))) :
    ∀ s ∈ Set.Icc (0 : ℝ) 1,
      h < P.g * (1 - s * P.ε * flowConstC P.M h / P.k) ∧
      P.g * (1 - s * P.ε * flowConstC P.M h / P.k) ≤ P.gap s ∧
      0 < P.gap s := by
  sorry

theorem thm_5_0_circuit_ring_gap (spec : SpinChainSpec) (circ : PeriodicCircuit spec)
    (L : ℕ) (hL : 3 ≤ L) :
    ∃ (hH : (blockRingSum hL (computedEdgeMatrix spec circ)).IsHermitian),
      blockRingGap (block_dim_ge_two spec.hd circ.hb_pos) hL hH =
        ringUntwistedGap spec (circ.b * L)
          (Nat.mul_pos (Nat.lt_of_lt_of_le Nat.zero_lt_one circ.hb_pos)
            (Nat.lt_of_lt_of_le (Nat.succ_pos 2) hL)) := by
  sorry

theorem prop_5_1_certificate_soundness (spec : SpinChainSpec) (bg : ChainBackgroundInputs spec)
    (h : ℚ) (hcert : HasFiniteCertificate spec h) :
    ∃ ω : InfiniteLineState spec.d,
      IsGroundState spec ω ∧ HasUniqueGroundState spec ∧ (h : ℝ) < bulkGap spec ω := by
  sorry

theorem thm_5_2_certificate_completeness (spec : SpinChainSpec) (bg : ChainBackgroundInputs spec)
    (ω : InfiniteLineState spec.d) (hω : IsGroundState spec ω)
    (huniq : HasUniqueGroundState spec)
    (h : ℚ) (hh : 0 < h) (hgap : (h : ℝ) < bulkGap spec ω) :
    HasFiniteCertificate spec h := by
  sorry

theorem thm_7_1_effective_size_threshold (enc : RCFEncoders) (rcf : RCFDecider)
    (real : UniformRCFRealization enc rcf) :
    let alg := buildUniformAlgorithms enc rcf
    ∀ (spec : SpinChainSpec) (bg : ChainBackgroundInputs spec)
      (name : EntryName spec.d spec.r),
      NamesInteraction spec name →
      ∀ (ω : InfiniteLineState spec.d),
        IsGroundState spec ω → HasUniqueGroundState spec →
        ∀ (δ : ℚ), 0 < δ →
          (∃ t : ℕ, ∃ n₀ : ℕ, alg.computeThresholdStep spec.d spec.r name δ t = some n₀) ∧
          (∀ t : ℕ, ∀ n₀ : ℕ, alg.computeThresholdStep spec.d spec.r name δ t = some n₀ →
            ∀ (n : ℕ) (hn : 1 ≤ n), n₀ ≤ n → ∀ g : OnSiteSymmetry spec,
              |ringGap spec n hn g - bulkGap spec ω| < (δ : ℝ)) := by
  sorry

theorem thm_8_1_spin_one_heisenberg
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
  sorry

theorem sec_1_xu_contrast_and_nonvacuity :
    (∀ (spec : SpinChainSpec) (ω : InfiniteLineState spec.d),
      IsGroundState spec ω → HasUniqueGroundState spec →
        xuSupGap spec = bulkGap spec ω) ∧
    (∀ (n : ℕ) (hn : 2 ≤ n),
      ringUntwistedGap classicalIsingFerromagnet n (Nat.le_trans (Nat.le_succ 1) hn) = 0) ∧
    (∃ ω₀ ω₁ : InfiniteLineState 2,
      ω₀ ≠ ω₁ ∧
      IsGroundState classicalIsingFerromagnet ω₀ ∧
      IsGroundState classicalIsingFerromagnet ω₁ ∧
      2 ≤ bulkGap classicalIsingFerromagnet ω₀ ∧
      2 ≤ bulkGap classicalIsingFerromagnet ω₁) ∧
    (¬ HasUniqueGroundState classicalIsingFerromagnet) ∧
    (∀ (n : ℕ) (hn : 1 ≤ n) (g : OnSiteSymmetry trivialGappedChain),
      ringGap trivialGappedChain n hn g = 1) ∧
    (∃ P : ProductFrameRing,
      P.L = 3 ∧
      (∀ x, P.D x = 2) ∧
      P.SatisfiesBounds ∧
      P.k = 1 ∧ P.g = 1 ∧
      P.gap 0 = ringUntwistedGap trivialGappedChain 3 (Nat.succ_le_succ (Nat.zero_le 2))) := by
  sorry

theorem app_1_chain_background_inputs (spec : SpinChainSpec)
    (hExt : ExternalPhysicsInputs spec) :
    Nonempty (ChainBackgroundInputs spec) := by
  sorry

theorem app_2_effective_uniform_rcf_realization (rcf : RCFDecider)
    (hcomp : IsComputableRCFDecider rcf)
    (hSec7 : ∀ spec : SpinChainSpec, Sec7ExternalInputs spec) :
    ∃ enc : RCFEncoders,
      IsComputableRCFEncoders enc ∧ UniformRCFRealization enc rcf := by
  sorry

end UniqueGroundState1DSpectralGap
