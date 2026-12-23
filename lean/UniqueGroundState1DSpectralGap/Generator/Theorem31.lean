-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import UniqueGroundState1DSpectralGap.Generator.Main
public import UniqueGroundState1DSpectralGap.Joining.Theorem31

@[expose] public section

namespace UniqueGroundState1DSpectralGap

open scoped BigOperators Matrix ComplexOrder

/-! # Theorem 3.1
`thm_3_1_twisted_ring_convergence` proves uniform convergence of twisted-ring gaps to the positive bulk gap.
It assumes `UkaiEntropyBound` and a unique ground state. -/

/-- `UkaiEntropyBound` states a uniform bound on interval entropies for each pure gapped ground state.
The bound is from Ayumi Ukai's preprint arXiv:2407.12324v1, Corollary 3.2 and Proposition 4.3 for a chain. -/
structure UkaiEntropyBound (spec : SpinChainSpec) : Prop where
  entropy_bounded : ∀ ω : InfiniteLineState spec.d, IsGappedGroundState spec ω → IsPureLineState ω →
    ∃ C : ℝ, ∀ (a : ℤ) (m : ℕ),
      vnEntropy (stateDensityMatrix ω a m) (stateDensityMatrix_isHermitian ω a m) ≤ C

/-- Converts `UkaiEntropyBound` into an interval entropy bound for a chain with a unique ground state
and a positive bulk gap. -/
theorem UkaiEntropyBound.toInput {spec : SpinChainSpec} (h : UkaiEntropyBound spec) (huniq : HasUniqueGroundState spec) :
    UkaiBoundedEntropyInput spec :=
  ⟨fun ω hω hpure hgap => h.entropy_bounded ω (isGappedGroundState_of_bulkGap_pos spec ω hω huniq hgap) hpure⟩

/-- **Theorem 3.1 (positive gap).** Let `ω` be the only ground state on the line, with a gap `γ > 0`. Uniformly in the on-site symmetry `g`:
(a) the first spacings `γ_{n,g}` converge to `γ`, (b) the ground level of every long ring is simple, (c) the distance functions of the
shifted ring spectra converge on bounded intervals to that of `gnsSpectrum`. (d) `γ` is the lowest point of `gnsSpectrum` above `0`. -/
theorem thm_3_1_twisted_ring_convergence (spec : SpinChainSpec) (ukai : UkaiEntropyBound spec)
    (ω : InfiniteLineState spec.d) (hω : IsGroundState spec ω)
    (huniq : HasUniqueGroundState spec) (hpos : 0 < bulkGap spec ω) :
    (∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ (n : ℕ) (hn : 1 ≤ n), N₀ ≤ n →
      ∀ g : OnSiteSymmetry spec, |ringGap spec n hn g - bulkGap spec ω| < ε) ∧
    (∃ N₀ : ℕ, ∀ (n : ℕ) (hn : 1 ≤ n), N₀ ≤ n → ∀ g : OnSiteSymmetry spec, 0 < ringGap spec n hn g) ∧
    (∀ R : ℝ, ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ (n : ℕ) (hn : 1 ≤ n), N₀ ≤ n →
      ∀ g : OnSiteSymmetry spec, ∀ x ∈ Set.Icc (-R) R,
        |Metric.infDist x (ringShiftedSpectrum spec n hn g) - Metric.infDist x (gnsSpectrum spec ω)| < ε) ∧
    IsLeast (gnsSpectrum spec ω \ {0}) (bulkGap spec ω) :=
  thm_3_1_twisted_ring_convergence_pos_of_entropy spec (ukai.toInput huniq) ω hω huniq hpos

end UniqueGroundState1DSpectralGap
