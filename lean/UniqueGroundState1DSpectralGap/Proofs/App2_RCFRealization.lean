-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import UniqueGroundState1DSpectralGap.Defs.ExternalInputs
public import UniqueGroundState1DSpectralGap.Proofs.Sec7_DynamicsDerivation

@[expose] public section

namespace UniqueGroundState1DSpectralGap

/-! ## Application Target 2 Assembly (`Proofs/App2_RCFRealization.lean`)

Constructs the single genuinely Turing-computable encoder suite `canonicalRCFEncoders`
(`isComputable_canonicalRCFEncoders`, proved 100% unconditionally in pure Mathlib) and proves
all 7/7 fields of `UniformRCFRealization canonicalRCFEncoders rcf` from `Sec7ExternalInputs`
(5/7 semantic fields hold given a correct `RCFDecider` with zero physics hypotheses; the remaining
2/7 Section 7 lower-threshold fields are derived via
`Sec7_DynamicsDerivation.canonical_realization_of_sec7_constructive_finite_vol`). -/

/-- **Complete Proof of Application Target 2 (`app_2_effective_uniform_rcf_realization`):** -/
theorem app_2_effective_uniform_rcf_realization_proof (rcf : RCFDecider)
    (_hcomp : IsComputableRCFDecider rcf)
    (hSec7 : ∀ spec : SpinChainSpec, Sec7ExternalInputs spec) :
    ∃ enc : RCFEncoders,
      IsComputableRCFEncoders enc ∧ UniformRCFRealization enc rcf :=
  ⟨canonicalRCFEncoders, isComputable_canonicalRCFEncoders,
    canonical_realization_of_sec7_constructive_finite_vol rcf hSec7⟩

end UniqueGroundState1DSpectralGap
