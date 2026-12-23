-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import UniqueGroundState1DSpectralGap.Proofs.Eq14_Compactness
public import UniqueGroundState1DSpectralGap.Uniqueness.Blocking
public import UniqueGroundState1DSpectralGap.Uniqueness.OneSite

@[expose] public section

namespace UniqueGroundState1DSpectralGap

/-! # Proposition 2.1 -/

/-- **Proposition 2.1 (from the gap of periodic rings to uniqueness on the line).** Suppose that for some `b ≥ 1` the rings of `b n` sites
have a first spacing of at least `δ > 0` for all large `n`. Then the infinite line has a unique ground state, among all states, and its
gap is at least `δ`. The only input is `LiZouTheorem`. The proof uses only its first part, the disentangler. -/
theorem prop_2_1_periodic_to_uniqueness_of_cited (liZou : LiZouTheorem) (spec : SpinChainSpec) (b : ℕ) (hb : 1 ≤ b) (δ : ℝ)
    (hδ : 0 < δ) (hring : ∃ N₀ : ℕ, ∀ (n : ℕ) (hn : 1 ≤ b * n), N₀ ≤ n → δ ≤ ringUntwistedGap spec (b * n) hn) :
    ∃ ω : InfiniteLineState spec.d, IsGroundState spec ω ∧ HasUniqueGroundState spec ∧ δ ≤ bulkGap spec ω := by
  obtain ⟨N₀, hN₀⟩ := hring
  obtain ⟨ω, hω, hgap⟩ := periodic_ring_limit_groundState spec b hb δ hδ ⟨N₀, hN₀⟩
  obtain ⟨T, hT, -⟩ : ∃ T : ∀ L : ℕ, LocalObs ((blockSpec spec b hb).d * (blockSpec spec b hb).d) L,
      IsDisentangler (blockSpec spec b hb) T ∧ HasTruncatedCircuits T := by
    refine liZou (blockSpec spec b hb) δ (N₀ + spec.r) hδ fun n hn hle => ?_
    rw [ringUntwistedGap_blockSpec spec b hb n hn (by omega) (Nat.mul_pos hb hn)]
    exact hN₀ n (Nat.mul_pos hb hn) (by omega)
  have huniq : ∀ σ₁ σ₂ : InfiniteLineState spec.d, IsGroundState spec σ₁ → IsGroundState spec σ₂ → σ₁ = σ₂ :=
    groundState_eq_of_blockSpec spec b hb (groundState_eq_of_disentangler (blockSpec spec b hb) hT)
  exact ⟨ω, hω, ⟨ω, hω, fun σ hσ => huniq σ ω hσ hω⟩, hgap⟩

end UniqueGroundState1DSpectralGap
