-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import UniqueGroundState1DSpectralGap.Defs.Windows
public import UniqueGroundState1DSpectralGap.Defs.Copies
public import UniqueGroundState1DSpectralGap.Proofs.Sec2_CommonLimit
public import UniqueGroundState1DSpectralGap.Proofs.Sec2_DoubledDefectCompression
public import UniqueGroundState1DSpectralGap.Proofs.Sec3_ReconnectionBridge
public import UniqueGroundState1DSpectralGap.Proofs.Sec3_Sew
public import UniqueGroundState1DSpectralGap.Proofs.Sec3_StripEntropyLimit
public import UniqueGroundState1DSpectralGap.Proofs.Sec4_Relative
public import UniqueGroundState1DSpectralGap.Proofs.Sec5_CircuitGap
public import UniqueGroundState1DSpectralGap.Proofs.Sec5_DyadicFamily
public import UniqueGroundState1DSpectralGap.Proofs.Sec5_Window
public import UniqueGroundState1DSpectralGap.Proofs.Sec7_Rate
public import UniqueGroundState1DSpectralGap.Proofs.Sec7_ThresholdLowerBridge
public import UniqueGroundState1DSpectralGap.Threshold.Circuits
public import UniqueGroundState1DSpectralGap.Threshold.LowerSound
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Topology.Algebra.InfiniteSum.Real

@[expose] public section

namespace UniqueGroundState1DSpectralGap

open scoped BigOperators Matrix ComplexOrder

/-! # Theorem 7.1 and the computability of the gap, from two outside results

For a chain with a unique ground state the soundness of the finite certificate needs no input: the long rings give a ground state with a
gap above the certified number, and by uniqueness it is the ground state. So Proposition 2.1 is not used here. The completeness needs the
theorem of Li and Zou and Theorem 3.1. -/

/-- A finite certificate gives a ground state of the line with a larger gap. No input. -/
theorem exists_groundState_of_certificate (spec : SpinChainSpec) (h : ℚ) (hcert : HasFiniteCertificate spec h) :
    ∃ ω : InfiniteLineState spec.d, IsGroundState spec ω ∧ (h : ℝ) < bulkGap spec ω := by
  obtain ⟨b, hb, δ, hδ, hhδ, hring⟩ := prop_5_1_certificate_to_periodic_spacing_proof spec
    thm_4_1_effective_perturbation_stability_proof (thm_5_0_circuit_ring_gap_proof spec) h hcert
  obtain ⟨ω, hω, hgap⟩ := periodic_ring_limit_groundState spec b hb δ hδ hring
  exact ⟨ω, hω, hhδ.trans_le hgap⟩

/-- **The certificate under uniqueness.** For a chain with a unique ground state a positive rational `h` has a finite certificate if and
only if `h < γ`. Inputs: Ukai's bound for the entropies and the theorem of Li and Zou. -/
theorem certificate_iff_of_unique (liZou : LiZouTheorem) (spec : SpinChainSpec) (ukai : UkaiEntropyBound spec)
    (huniq : HasUniqueGroundState spec) (h : ℚ) (hh : 0 < h) :
    HasFiniteCertificate spec h ↔
      ∃ ω : InfiniteLineState spec.d, IsGroundState spec ω ∧ HasUniqueGroundState spec ∧ (h : ℝ) < bulkGap spec ω := by
  constructor
  · intro hcert
    obtain ⟨ω, hω, hlt⟩ := exists_groundState_of_certificate spec h hcert
    exact ⟨ω, hω, huniq, hlt⟩
  · rintro ⟨ω, hω, -, hlt⟩
    exact thm_5_2_certificate_completeness liZou spec ukai ω hω huniq h hh hlt

/-- **Theorem 1.1, computability of the gap under uniqueness.** One procedure, fixed before the chain, computes the gap `γ` of every chain
with a unique ground state to any precision `δ`, also for `γ = 0`: it stops, and every number that it returns is within `δ` of `γ`.
Inputs: Ukai's bound for the entropies of intervals and the theorem of Li and Zou. -/
theorem thm_1_1_gap_computable_of_cited (rcf : RCFDecider) (liZou : LiZouTheorem) (ukai : ∀ spec : SpinChainSpec, UkaiEntropyBound spec) :
    let alg := buildUniformAlgorithms canonicalRCFEncoders rcf
    ∀ (spec : SpinChainSpec) (name : EntryName spec.d spec.r), NamesInteraction spec name →
      ∀ (ω : InfiniteLineState spec.d), IsGroundState spec ω → HasUniqueGroundState spec → ∀ (δ : ℚ), 0 < δ →
        (∃ t : ℕ, ∃ q : ℚ, alg.computeGapStep spec.d spec.r name δ t = some q) ∧
        (∀ t : ℕ, ∀ q : ℚ, alg.computeGapStep spec.d spec.r name δ t = some q → |(q : ℝ) - bulkGap spec ω| < (δ : ℝ)) := by
  intro alg spec name hname ω hω huniq δ hδ
  exact thm_1_1_gap_computable_of (Bg := HasUniqueGroundState)
    (fun s huniq h hh => certificate_iff_of_unique liZou s (ukai s) huniq h hh) canonicalRCFEncoders rcf (canonical_realization rcf ukai)
    spec huniq name hname ω hω huniq δ hδ

/-- **Theorem 7.1 (effective size threshold, uniform in all on-site symmetry twists).** One procedure, fixed before the chain, computes for
every chain with a unique ground state and every rational `δ > 0` a size `n₀` such that `|γ_{n,g} - γ| < δ` for all rings of `n ≥ n₀` sites
and all on-site symmetries `g`. It stops, and every number that it returns is right.
Inputs: Ukai's bound for the entropies of intervals and the theorem of Li and Zou. -/
theorem thm_7_1_effective_size_threshold_of_cited (rcf : RCFDecider) (liZou : LiZouTheorem) (ukai : ∀ spec : SpinChainSpec, UkaiEntropyBound spec) :
    let alg := buildUniformAlgorithms canonicalRCFEncoders rcf
    ∀ (spec : SpinChainSpec) (name : EntryName spec.d spec.r), NamesInteraction spec name →
      ∀ (ω : InfiniteLineState spec.d), IsGroundState spec ω → HasUniqueGroundState spec → ∀ (δ : ℚ), 0 < δ →
        (∃ t : ℕ, ∃ n₀ : ℕ, alg.computeThresholdStep spec.d spec.r name δ t = some n₀) ∧
        (∀ t : ℕ, ∀ n₀ : ℕ, alg.computeThresholdStep spec.d spec.r name δ t = some n₀ →
          ∀ (n : ℕ) (hn : 1 ≤ n), n₀ ≤ n → ∀ g : OnSiteSymmetry spec, |ringGap spec n hn g - bulkGap spec ω| < (δ : ℝ)) := by
  intro alg spec name hname ω hω huniq δ hδ
  exact thm_7_1_effective_size_threshold_of (Bg := HasUniqueGroundState)
    (fun s huniq h hh => certificate_iff_of_unique liZou s (ukai s) huniq h hh) canonicalRCFEncoders rcf (canonical_realization rcf ukai)
    spec huniq name hname ω hω huniq δ hδ

end UniqueGroundState1DSpectralGap
