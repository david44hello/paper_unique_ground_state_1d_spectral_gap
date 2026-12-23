-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import UniqueGroundState1DSpectralGap.Threshold.Theorem71
public import UniqueGroundState1DSpectralGap.Uniqueness.Proposition21

@[expose] public section

namespace UniqueGroundState1DSpectralGap

open scoped BigOperators Matrix ComplexOrder
open Filter Topology

/-! # Theorem 1.1 in full

Without uniqueness as a hypothesis: the finite certificate forces uniqueness, by Proposition 2.1. -/

/-- **Proposition 5.1 (soundness).** A certificate at `h` forces a unique ground state on the line with a gap above `h`. -/
theorem prop_5_1_of_cited (liZou : LiZouTheorem) (spec : SpinChainSpec) (h : ℚ) (hcert : HasFiniteCertificate spec h) :
    ∃ ω : InfiniteLineState spec.d, IsGroundState spec ω ∧ HasUniqueGroundState spec ∧ (h : ℝ) < bulkGap spec ω := by
  obtain ⟨b, hb, δ, hδ, hhδ, hring⟩ := prop_5_1_certificate_to_periodic_spacing_proof spec
    thm_4_1_effective_perturbation_stability_proof (thm_5_0_circuit_ring_gap_proof spec) h hcert
  obtain ⟨ω, hω, huniq, hgap⟩ := prop_2_1_periodic_to_uniqueness_of_cited liZou spec b hb δ hδ hring
  exact ⟨ω, hω, huniq, hhδ.trans_le hgap⟩

/-- **The certificate.** A positive rational `h` has a finite certificate if and only if the chain has a unique ground state with a gap
above `h`. Uniqueness is a conclusion here, not a hypothesis. -/
theorem certificate_iff_of_cited (liZou : LiZouTheorem) (spec : SpinChainSpec) (ukai : UkaiEntropyBound spec)
    (h : ℚ) (hh : 0 < h) :
    HasFiniteCertificate spec h ↔
      ∃ ω : InfiniteLineState spec.d, IsGroundState spec ω ∧ HasUniqueGroundState spec ∧ (h : ℝ) < bulkGap spec ω := by
  refine ⟨prop_5_1_of_cited liZou spec h, ?_⟩
  rintro ⟨ω, hω, huniq, hlt⟩
  exact (certificate_iff_of_unique liZou spec ukai huniq h hh).mpr ⟨ω, hω, huniq, hlt⟩

/-- **Theorem 1.1, the equivalence of (1) to (4).**
(1) The infinite line has a unique ground state, and its gap is positive.
(2) The rings of all large lengths have a uniform first spacing.
(3) For some `b ≥ 1` the rings of `b n` sites, `n` large, have a uniform first spacing.
(4) Some positive rational has a finite certificate. -/
theorem thm_1_1_equivalence_of_cited (liZou : LiZouTheorem) (spec : SpinChainSpec) (ukai : UkaiEntropyBound spec) :
    let cond1 : Prop := ∃ ω : InfiniteLineState spec.d, IsGroundState spec ω ∧ HasUniqueGroundState spec ∧ 0 < bulkGap spec ω
    let cond2 : Prop := ∃ δ : ℝ, 0 < δ ∧ ∃ N₀ : ℕ, ∀ (n : ℕ) (hn : 1 ≤ n), N₀ ≤ n → δ ≤ ringUntwistedGap spec n hn
    let cond3 : Prop := ∃ b : ℕ, 1 ≤ b ∧ ∃ δ : ℝ, 0 < δ ∧ ∃ N₀ : ℕ, ∀ (n : ℕ) (hn : 1 ≤ b * n), N₀ ≤ n →
      δ ≤ ringUntwistedGap spec (b * n) hn
    let cond4 : Prop := ∃ h : ℚ, 0 < h ∧ HasFiniteCertificate spec h
    (cond1 ↔ cond2) ∧ (cond2 ↔ cond3) ∧ (cond3 ↔ cond4) := by
  intro cond1 cond2 cond3 cond4
  have h12 : cond1 → cond2 := by
    rintro ⟨ω, hω, huniq, hpos⟩
    obtain ⟨N₀, hN₀⟩ := (thm_3_1_twisted_ring_convergence spec ukai ω hω huniq hpos).1 _ (half_pos hpos)
    refine ⟨bulkGap spec ω / 2, half_pos hpos, N₀, fun n hn hle => ?_⟩
    have hlo := (abs_lt.mp (hN₀ n hn hle (OnSiteSymmetry.one spec))).1
    unfold ringUntwistedGap
    linarith
  have h23 : cond2 → cond3 := by
    rintro ⟨δ, hδ, N₀, hN₀⟩
    refine ⟨1, le_rfl, δ, hδ, N₀, fun n hn hle => ?_⟩
    simpa [one_mul n] using hN₀ n (by omega) hle
  have h31 : cond3 → cond1 := by
    rintro ⟨b, hb, δ, hδ, hring⟩
    obtain ⟨ω, hω, huniq, hgap⟩ := prop_2_1_periodic_to_uniqueness_of_cited liZou spec b hb δ hδ hring
    exact ⟨ω, hω, huniq, hδ.trans_le hgap⟩
  have h14 : cond1 ↔ cond4 := by
    constructor
    · rintro ⟨ω, hω, huniq, hpos⟩
      obtain ⟨h, hh0, hlt⟩ := exists_rat_btwn hpos
      have hh : 0 < h := by exact_mod_cast hh0
      exact ⟨h, hh, (certificate_iff_of_cited liZou spec ukai h hh).mpr ⟨ω, hω, huniq, hlt⟩⟩
    · rintro ⟨h, hh, hcert⟩
      obtain ⟨ω, hω, huniq, hlt⟩ := (certificate_iff_of_cited liZou spec ukai h hh).mp hcert
      exact ⟨ω, hω, huniq, (Rat.cast_pos.mpr hh).trans hlt⟩
  exact ⟨⟨h12, fun h2 => h31 (h23 h2)⟩, ⟨h23, fun h3 => h12 (h31 h3)⟩, ⟨fun h3 => h14.mp (h31 h3), fun h4 => h23 (h12 (h14.mpr h4))⟩⟩

/-- **Theorem 1.1, the search without a promise.** One procedure, fixed before the chain. It accepts at some stage if and only if the
chain has a unique ground state with a positive gap. Its running lower bound never decreases, converges to the gap of every chain with a
unique ground state, and stays `0` if the ground state is not unique. -/
theorem thm_1_1_semidecidable_of_cited (rcf : RCFDecider) (liZou : LiZouTheorem)
    (ukai : ∀ spec : SpinChainSpec, UkaiEntropyBound spec) :
    let alg := buildUniformAlgorithms canonicalRCFEncoders rcf
    ∀ (spec : SpinChainSpec) (name : EntryName spec.d spec.r), NamesInteraction spec name →
      ((∃ t : ℕ, alg.existsCertStep spec.d spec.r name t = true) ↔
        ∃ ω : InfiniteLineState spec.d, IsGroundState spec ω ∧ HasUniqueGroundState spec ∧ 0 < bulkGap spec ω) ∧
      (∀ t₁ t₂ : ℕ, t₁ ≤ t₂ → alg.runningLower spec.d spec.r name t₁ ≤ alg.runningLower spec.d spec.r name t₂) ∧
      (∀ ω : InfiniteLineState spec.d, IsGroundState spec ω → HasUniqueGroundState spec →
        Tendsto (fun t => (alg.runningLower spec.d spec.r name t : ℝ)) atTop (nhds (bulkGap spec ω))) ∧
      (¬ HasUniqueGroundState spec → ∀ t : ℕ, alg.runningLower spec.d spec.r name t = 0) :=
  fun spec name hname => thm_1_1_semidecidable_of (Bg := fun _ => True)
    (fun s _ h hh => certificate_iff_of_cited liZou s (ukai s) h hh) canonicalRCFEncoders rcf (canonical_realization rcf ukai)
    spec trivial name hname

end UniqueGroundState1DSpectralGap
