-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import UniqueGroundState1DSpectralGap.Proofs.RCF_LowerEncoder
public import UniqueGroundState1DSpectralGap.Proofs.RCF_UpperEncoders
public import UniqueGroundState1DSpectralGap.Proofs.Sec7_ThresholdLowerComplete

@[expose] public section

namespace UniqueGroundState1DSpectralGap

/-! ## Complete Uniform Computable RCF Encoder Suite (`canonicalRCFEncoders`)

Assembles ALL FOUR genuine `Primrec` (`Computable`) RCF syntax encoders into the single
uniform suite `canonicalRCFEncoders : RCFEncoders`:
1. `canonicalEncodeLower` (`Proofs/RCF_LowerEncoder.lean`, `primrec_encodeLowerCode`)
2. `canonicalEncodeUpper` (`Proofs/RCF_UpperEncoders.lean`, `primrec_encodeUpperCode`)
3. `canonicalEncodeThresholdUpper` (`Proofs/RCF_UpperEncoders.lean`, `primrec_encodeThresholdUpperCode`)
4. `canonicalEncodeThresholdLower` (`Proofs/RCF_ThresholdLowerEncoder.lean`, `primrec_encodeThresholdLowerCode`)

Proves **in pure Mathlib (0 external physics inputs, standard 3 axioms only)**:
- `isComputable_canonicalRCFEncoders : IsComputableRCFEncoders canonicalRCFEncoders` (unconditionally)
- **5/7 fields of `UniformRCFRealization canonicalRCFEncoders rcf` given an `RCFDecider` (without any physics hypotheses):**
  `lower_iff`, `upper_sound`, `upper_complete`, `threshold_upper_sound`, `threshold_upper_complete`
- `canonical_realization_of_threshold_lower`: reduces the entire `UniformRCFRealization`
  obligation (and hence `app_2_effective_uniform_rcf_realization`) solely to the Section 7
  infinite-volume GNS/Matsui sewing witness and reverse-shift identification (`threshold_lower_witness`
  and `threshold_lower_complete`, where `Sec7_ThresholdLowerComplete.lean` already supplies the
  unconditional finite soundness extraction, second-coordinate forward bound, two-copy
  compactness, purity from face property, and completeness from any local sewing witness). -/

/-- The single concrete, uniform, Turing-computable RCF encoder suite covering all four
finite-query tests of Sections 5–7. -/
def canonicalRCFEncoders : RCFEncoders where
  encodeLower := canonicalEncodeLower
  encodeUpper := canonicalEncodeUpper
  encodeThresholdUpper := canonicalEncodeThresholdUpper
  encodeThresholdLower := canonicalEncodeThresholdLower

/-- **100% Unconditional Pure-Mathlib Turing Computability of ALL FOUR RCF Encoders:**
Every encoder in `canonicalRCFEncoders` is primitive recursive (`Primrec.to_comp`). -/
theorem isComputable_canonicalRCFEncoders :
    IsComputableRCFEncoders canonicalRCFEncoders :=
  ⟨⟨encodeLowerCode, primrec_encodeLowerCode.to_comp, codeRCFFormula_canonicalEncodeLower⟩,
   ⟨encodeUpperCode, primrec_encodeUpperCode.to_comp, codeRCFFormula_canonicalEncodeUpper⟩,
   ⟨encodeThresholdUpperCode, primrec_encodeThresholdUpperCode.to_comp,
     codeRCFFormula_canonicalEncodeThresholdUpper⟩,
   ⟨encodeThresholdLowerCode, primrec_encodeThresholdLowerCode.to_comp,
     codeRCFFormula_canonicalEncodeThresholdLower⟩⟩

/-- Field 1/7 of `UniformRCFRealization` — pure Mathlib given `rcf : RCFDecider` (no physics hypotheses). -/
theorem canonical_realization_lower_iff (rcf : RCFDecider)
    (spec : SpinChainSpec) (name : EntryName spec.d spec.r) (hname : NamesInteraction spec name)
    (h : ℚ) (hh : 0 < h) :
    (∃ t : ℕ, (buildUniformAlgorithms canonicalRCFEncoders rcf).lowerTest spec.d spec.r (name.box t) h t = true) ↔
      HasFiniteCertificate spec h :=
  canonical_lower_iff rcf spec name hname h hh

/-- Field 2/7 of `UniformRCFRealization` — pure Mathlib given `rcf : RCFDecider` (no physics hypotheses). -/
theorem canonical_realization_upper_sound (rcf : RCFDecider)
    (spec : SpinChainSpec) (name : EntryName spec.d spec.r) (hname : NamesInteraction spec name)
    (ω : InfiniteLineState spec.d) (hω : IsGroundState spec ω)
    (u : ℚ) (hu : 0 < u) (m : ℕ)
    (hacc : (buildUniformAlgorithms canonicalRCFEncoders rcf).upperTest spec.d spec.r (name.box m) u m = true) :
    bulkGap spec ω < (u : ℝ) :=
  canonical_upper_sound rcf spec name hname ω hω u hu m hacc

/-- Field 3/7 of `UniformRCFRealization` — pure Mathlib given `rcf : RCFDecider` (no physics hypotheses). -/
theorem canonical_realization_upper_complete (rcf : RCFDecider)
    (spec : SpinChainSpec) (name : EntryName spec.d spec.r) (hname : NamesInteraction spec name)
    (ω : InfiniteLineState spec.d) (hω : IsGroundState spec ω) (huniq : HasUniqueGroundState spec)
    (u : ℚ) (hgap : bulkGap spec ω < (u : ℝ)) :
    ∃ m : ℕ, (buildUniformAlgorithms canonicalRCFEncoders rcf).upperTest spec.d spec.r (name.box m) u m = true :=
  canonical_upper_complete rcf spec name hname ω hω huniq u hgap

/-- Field 4/7 of `UniformRCFRealization` — pure Mathlib given `rcf : RCFDecider` (no physics hypotheses). -/
theorem canonical_realization_threshold_upper_sound (rcf : RCFDecider)
    (spec : SpinChainSpec) (name : EntryName spec.d spec.r) (hname : NamesInteraction spec name)
    (u : ℚ) (s m₁ : ℕ)
    (hacc : (buildUniformAlgorithms canonicalRCFEncoders rcf).thresholdUpperTest spec.d spec.r (name.box s) u s = some m₁)
    (n : ℕ) (hn : 1 ≤ n) (hsize : 16 * (m₁ + 1) ^ 2 ≤ n) (g : OnSiteSymmetry spec) :
    ringGap spec n hn g < (u : ℝ) :=
  canonical_threshold_upper_sound rcf spec name hname u s m₁ hacc n hn hsize g

/-- Field 5/7 of `UniformRCFRealization` — pure Mathlib given `rcf : RCFDecider` (no physics hypotheses). -/
theorem canonical_realization_threshold_upper_complete (rcf : RCFDecider)
    (spec : SpinChainSpec) (name : EntryName spec.d spec.r) (hname : NamesInteraction spec name)
    (ω : InfiniteLineState spec.d) (hω : IsGroundState spec ω) (huniq : HasUniqueGroundState spec)
    (u : ℚ) (hgap : bulkGap spec ω < (u : ℝ)) :
    ∃ s m₁ : ℕ, (buildUniformAlgorithms canonicalRCFEncoders rcf).thresholdUpperTest spec.d spec.r (name.box s) u s = some m₁ :=
  canonical_threshold_upper_complete rcf spec name hname ω hω huniq u hgap

/-- Complete assembly of `UniformRCFRealization canonicalRCFEncoders rcf`:
5/7 fields are discharged in pure Mathlib given `rcf : RCFDecider` (no physics hypotheses);
only the Section 7 lower-threshold GNS/Matsui sewing witness and reverse-shift bridge remain. -/
theorem canonical_realization_of_threshold_lower (rcf : RCFDecider)
    (hth_lo_wit : ∀ (spec : SpinChainSpec) (name : EntryName spec.d spec.r),
      NamesInteraction spec name →
      ∀ (ω : InfiniteLineState spec.d), IsGroundState spec ω → HasUniqueGroundState spec →
      ∀ l q : ℚ, 0 < l → l < q → (q : ℝ) < bulkGap spec ω →
      ∀ s m₂ : ℕ,
        (buildUniformAlgorithms canonicalRCFEncoders rcf).thresholdLowerTest spec.d spec.r (name.box s) l q s = some m₂ →
        ∃ (a c e : ℝ), 0 < a ∧ a < 1 ∧ 1 < c ∧ 0 < e ∧
          c * (l : ℝ) + 2 * e < a * (q : ℝ) ∧
          ∀ (n : ℕ) (hn : 1 ≤ n), 16 * (m₂ + 1) ^ 2 ≤ n → ∀ g : OnSiteSymmetry spec,
            ringGap spec n hn g ≤ (l : ℝ) →
              ∃ (b normBWv : ℝ),
                -e / a ≤ b ∧
                (b + bulkGap spec ω) * a ≤ normBWv ∧
                normBWv < c * ringGap spec n hn g + e)
    (hth_lo_comp : ∀ (spec : SpinChainSpec) (name : EntryName spec.d spec.r),
      NamesInteraction spec name →
      ∀ (ω : InfiniteLineState spec.d), IsGroundState spec ω → HasUniqueGroundState spec →
      ∀ l q : ℚ, 0 < l → l < q → (q : ℝ) < bulkGap spec ω →
        ∃ s m₂ : ℕ,
          (buildUniformAlgorithms canonicalRCFEncoders rcf).thresholdLowerTest spec.d spec.r (name.box s) l q s = some m₂) :
    UniformRCFRealization canonicalRCFEncoders rcf where
  lower_iff := canonical_realization_lower_iff rcf
  upper_sound := canonical_realization_upper_sound rcf
  upper_complete := canonical_realization_upper_complete rcf
  threshold_upper_sound := canonical_realization_threshold_upper_sound rcf
  threshold_upper_complete := canonical_realization_threshold_upper_complete rcf
  threshold_lower_witness := hth_lo_wit
  threshold_lower_complete := hth_lo_comp

end UniqueGroundState1DSpectralGap
