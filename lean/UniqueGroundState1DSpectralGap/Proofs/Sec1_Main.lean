-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import UniqueGroundState1DSpectralGap.Proofs.Sec2_Line
public import UniqueGroundState1DSpectralGap.Proofs.Sec3_Sew

@[expose] public section

namespace UniqueGroundState1DSpectralGap

open scoped BigOperators
open Filter Topology

/-! ## Section 1: Main equivalence assembly (`Theorem 1.1 (1)–(4)` and `cert_iff`)

Assembles `thm_1_1_equivalence` and `thm_1_1_certificate_iff` cleanly from Proposition 2.1,
Theorem 3.1 (pos), Proposition 5.1 (Soundness), and Theorem 5.2 (Completeness). -/

/-- Proof of **Theorem 1.1 (Threshold certificate equivalence)** from Proposition 5.1 & Theorem 5.2. -/
theorem thm_1_1_certificate_iff_of
    (hSound : ∀ (spec : SpinChainSpec) (_bg : ChainBackgroundInputs spec) (h : ℚ),
      HasFiniteCertificate spec h →
      ∃ ω : InfiniteLineState spec.d,
        IsGroundState spec ω ∧ HasUniqueGroundState spec ∧ (h : ℝ) < bulkGap spec ω)
    (hComp : ∀ (spec : SpinChainSpec) (_bg : ChainBackgroundInputs spec)
      (ω : InfiniteLineState spec.d),
      IsGroundState spec ω → HasUniqueGroundState spec →
      ∀ (h : ℚ), 0 < h → (h : ℝ) < bulkGap spec ω → HasFiniteCertificate spec h)
    (spec : SpinChainSpec) (bg : ChainBackgroundInputs spec) (h : ℚ) (hh : 0 < h) :
    HasFiniteCertificate spec h ↔
      ∃ ω : InfiniteLineState spec.d,
        IsGroundState spec ω ∧ HasUniqueGroundState spec ∧ (h : ℝ) < bulkGap spec ω := by
  constructor
  · exact hSound spec bg h
  · rintro ⟨ω, hω, huniq, hgap⟩
    exact hComp spec bg ω hω huniq h hh hgap

/-- Proof of **Theorem 1.1 (Equivalence of (1)–(4))** from Proposition 2.1, Theorem 3.1 (pos),
Proposition 5.1, and Theorem 5.2. -/
theorem thm_1_1_equivalence_of
    (hSound : ∀ (spec : SpinChainSpec) (_bg : ChainBackgroundInputs spec) (h : ℚ),
      HasFiniteCertificate spec h →
      ∃ ω : InfiniteLineState spec.d,
        IsGroundState spec ω ∧ HasUniqueGroundState spec ∧ (h : ℝ) < bulkGap spec ω)
    (hComp : ∀ (spec : SpinChainSpec) (_bg : ChainBackgroundInputs spec)
      (ω : InfiniteLineState spec.d),
      IsGroundState spec ω → HasUniqueGroundState spec →
      ∀ (h : ℚ), 0 < h → (h : ℝ) < bulkGap spec ω → HasFiniteCertificate spec h)
    (spec : SpinChainSpec) (bg : ChainBackgroundInputs spec) :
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
  dsimp only
  -- (1) → (2) via Theorem 3.1 (pos) at twist `OnSiteSymmetry.one spec`:
  have h12 :
      (∃ ω : InfiniteLineState spec.d,
        IsGroundState spec ω ∧ HasUniqueGroundState spec ∧ 0 < bulkGap spec ω) →
      (∃ δ : ℝ, 0 < δ ∧ ∃ N₀ : ℕ, ∀ (n : ℕ) (hn : 1 ≤ n), N₀ ≤ n →
        δ ≤ ringUntwistedGap spec n hn) := by
    rintro ⟨ω, hω, huniq, hpos⟩
    have h31 := (thm_3_1_twisted_ring_convergence_pos_proof spec bg.ukai bg.reconnection
      ω hω huniq hpos).1
    obtain ⟨N₀, hN₀⟩ := h31 (bulkGap spec ω / 2) (half_pos hpos)
    refine ⟨bulkGap spec ω / 2, half_pos hpos, N₀, fun n hn hle => ?_⟩
    have hlt := hN₀ n hn hle (OnSiteSymmetry.one spec)
    have hlo := (abs_lt.mp hlt).1
    unfold ringUntwistedGap
    linarith
  -- (2) → (3) with `b = 1`:
  have h23 :
      (∃ δ : ℝ, 0 < δ ∧ ∃ N₀ : ℕ, ∀ (n : ℕ) (hn : 1 ≤ n), N₀ ≤ n →
        δ ≤ ringUntwistedGap spec n hn) →
      (∃ b : ℕ, 1 ≤ b ∧ ∃ δ : ℝ, 0 < δ ∧ ∃ N₀ : ℕ, ∀ (n : ℕ) (hn : 1 ≤ b * n), N₀ ≤ n →
        δ ≤ ringUntwistedGap spec (b * n) hn) := by
    rintro ⟨δ, hδ, N₀, hN₀⟩
    refine ⟨1, le_rfl, δ, hδ, N₀, fun n hn hle => ?_⟩
    have h1n : 1 * n = n := one_mul n
    simpa [h1n] using hN₀ n (by omega) hle
  -- (3) → (1) via Proposition 2.1:
  have h31 :
      (∃ b : ℕ, 1 ≤ b ∧ ∃ δ : ℝ, 0 < δ ∧ ∃ N₀ : ℕ, ∀ (n : ℕ) (hn : 1 ≤ b * n), N₀ ≤ n →
        δ ≤ ringUntwistedGap spec (b * n) hn) →
      (∃ ω : InfiniteLineState spec.d,
        IsGroundState spec ω ∧ HasUniqueGroundState spec ∧ 0 < bulkGap spec ω) := by
    rintro ⟨b, hb, δ, hδ, N₀, hN₀⟩
    obtain ⟨ω, hω, huniq, hgap⟩ :=
      prop_2_1_periodic_to_uniqueness_proof spec bg.liZou b hb δ hδ ⟨N₀, hN₀⟩
    exact ⟨ω, hω, huniq, lt_of_lt_of_le hδ hgap⟩
  -- (1) ↔ (4) via Proposition 5.1 & Theorem 5.2:
  have h14 :
      (∃ ω : InfiniteLineState spec.d,
        IsGroundState spec ω ∧ HasUniqueGroundState spec ∧ 0 < bulkGap spec ω) ↔
      (∃ h : ℚ, 0 < h ∧ HasFiniteCertificate spec h) := by
    constructor
    · rintro ⟨ω, hω, huniq, hpos⟩
      obtain ⟨h, hh0, hhgap⟩ := exists_rat_btwn hpos
      have hh : 0 < h := by exact_mod_cast hh0
      exact ⟨h, hh, hComp spec bg ω hω huniq h hh hhgap⟩
    · rintro ⟨h, hh, hcert⟩
      obtain ⟨ω, hω, huniq, hgap⟩ := hSound spec bg h hcert
      exact ⟨ω, hω, huniq, lt_trans (Rat.cast_pos.mpr hh) hgap⟩
  exact ⟨⟨h12, fun h2 => h31 (h23 h2)⟩, ⟨h23, fun h3 => h12 (h31 h3)⟩,
    ⟨fun h3 => h14.mp (h31 h3), fun h4 => h23 (h12 (h14.mpr h4))⟩⟩

end UniqueGroundState1DSpectralGap
