-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import UniqueGroundState1DSpectralGap.Defs.ExternalInputs
public import UniqueGroundState1DSpectralGap.Proofs.Sec2_NormalityBridge
public import UniqueGroundState1DSpectralGap.Proofs.Sec3_StripEntropyLimit
public import UniqueGroundState1DSpectralGap.Proofs.Sec3_ReconnectionBridge
public import UniqueGroundState1DSpectralGap.Proofs.Sec5_DyadicFamily
public import UniqueGroundState1DSpectralGap.Proofs.Sec7_DynamicsDerivation

@[expose] public section

namespace UniqueGroundState1DSpectralGap

open scoped BigOperators Matrix ComplexOrder
open Filter Topology

/-! ## Application Target 1 Assembly (`Proofs/App1_Background.lean`)

Constructs `LiZouDisentanglingInput spec`, `UkaiFactorizationInput spec`, and
`ReconnectionBridgeInput spec` (combining into `Nonempty (ChainBackgroundInputs spec)`)
purely from our narrowed external physics & operator-algebraic input interfaces in
`Defs/ExternalInputs.lean` by composing all pure-Mathlib paper deductions in
`Proofs/Sec2_*.lean`, `Proofs/Sec3_*.lean`, `Proofs/Sec5_*.lean`, and `Proofs/Sec7_*.lean`. -/

/-- **Section 2 + Section 5 Assembly → `LiZouDisentanglingInput spec`:** -/
theorem liZouDisentanglingInput_of_external (spec : SpinChainSpec)
    (hSec2 : LiZouSec2ExternalInput spec)
    (hSec5 : LiZouSec5ExternalInput spec) :
    Nonempty (LiZouDisentanglingInput spec) := by
  refine ⟨⟨?_, ?_⟩⟩
  · intro b hb δ hδ hper
    exact defect_disentangling_of_subseq_and_normal_partialTrace spec b hb δ hδ hper
      (hSec2.disentangling_normality_data b hb δ hδ hper)
  · intro ω hω huniq g₁ hg₁ hgap hring_ex
    obtain ⟨N₀, hring⟩ := hring_ex
    obtain ⟨κ, C₁, c₁, q, r₀, hκ, hC₁, hc₁, hq, hr₀, hbulk⟩ :=
      hSec5.periodic_bulk_disentanglers ω hω huniq g₁ hg₁ hgap N₀ hring
    let fam := uniformLiZouFamily_of_lizou_448s_486s_periodic_bulk spec g₁ N₀ κ C₁ c₁ q r₀
      hκ hC₁ hc₁ hq hr₀ (fun k hsN0 => by
        obtain ⟨circ₀, T_L, V_layers, hper_eq, hb_eq, hT1, hT2, hvac, hdef, hVlen, hVbulk, hper⟩ :=
          hbulk k hsN0
        exact ⟨circ₀, T_L, V_layers, hper_eq, hb_eq, hT1, hT2, hvac, hdef, hVlen, hVbulk, hper⟩)
    exact truncated_periodic_circuits_of_uniform_lizou_family spec hg₁ hring fam

/-- **Section 3 Ukai + Watrous QIT + Nachtergaele–Sims Clustering → `UkaiFactorizationInput spec`:** -/
theorem ukaiFactorizationInput_of_external (spec : SpinChainSpec)
    (hUkai : UkaiAndQITExternalInput spec) :
    Nonempty (UkaiFactorizationInput spec) := by
  refine ⟨⟨?_⟩⟩
  intro ω hω huniq hgap_pos
  obtain ⟨C_u, c_u, hCu, hcu, hclust, hukai_raw⟩ :=
    hUkai.clustering_and_ukai_factorization ω hω huniq hgap_pos
  exact ukai_factorization_of_raw_ukai_poly_and_qit spec hUkai.qit ω hω huniq hgap_pos
    C_u c_u hCu hcu hclust hukai_raw

/-- **Section 3 Matsui Reconnection Assembly → `ReconnectionBridgeInput spec`:** -/
theorem reconnectionBridgeInput_of_external (spec : SpinChainSpec)
    (hMatsui : MatsuiSharedConstructiveFiniteVolInput spec) :
    Nonempty (ReconnectionBridgeInput spec) := by
  refine ⟨⟨?_⟩⟩
  intro ω hω huniq hgap_pos _hoverlap
  obtain ⟨data, gns, hK_spec_dist, hins⟩ :=
    sec3_reconnection_data_of_constructive_finite_vol spec hMatsui ω hω huniq hgap_pos
  exact reconnection_estimates_of_physical_insertion spec ω hω huniq hgap_pos
    (hMatsui.ground_state_face ω · · hω) data gns hK_spec_dist hins

/-- **Complete Proof of Application Target 1 (`app_1_chain_background_inputs`):** -/
theorem app_1_chain_background_inputs_proof (spec : SpinChainSpec)
    (hExt : ExternalPhysicsInputs spec) :
    Nonempty (ChainBackgroundInputs spec) := by
  obtain ⟨hLZ⟩ := liZouDisentanglingInput_of_external spec hExt.sec2 hExt.sec5
  obtain ⟨hUk⟩ := ukaiFactorizationInput_of_external spec hExt.sec3_ukai
  obtain ⟨hRec⟩ := reconnectionBridgeInput_of_external spec hExt.matsui
  exact ⟨⟨hLZ, hUk, hRec⟩⟩

end UniqueGroundState1DSpectralGap
