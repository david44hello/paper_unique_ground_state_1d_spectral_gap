-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import UniqueGroundState1DSpectralGap.Proofs.Sec3_UkaiMeasurement
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

@[expose] public section

namespace UniqueGroundState1DSpectralGap

open scoped BigOperators Matrix ComplexOrder
open Filter Topology

/-!
This file proves translation invariance of a unique infinite-line ground state.
The main result is `unique_groundState_translationInvariant`.
The definition `shiftLineState` translates states by an integer offset.
-/

/-! ### Part 2: Finite-Dimensional Von Neumann Entropy — Multiset Uniqueness, Tensor Additivity & Continuity -/

-- The next definition is `shiftLineState`. It translates an infinite-line state by an integer offset.

/-! The following definition, `shiftLineState`, translates an infinite-line state by an integer offset. -/

/-! ### Part 4: Translation Invariance, Subadditivity & Direct Hilbert-Space Wiring -/

/-- Translate an infinite-line state `ω` by integer offset `k : ℤ`. -/
def shiftLineState {d : ℕ} (k : ℤ) (ω : InfiniteLineState d) : InfiniteLineState d where
  eval a m X := ω.eval (a + k) m X
  map_add a m X Y := ω.map_add (a + k) m X Y
  map_smul a m c X := ω.map_smul (a + k) m c X
  map_one a m := ω.map_one (a + k) m
  map_conjTranspose a m X := ω.map_conjTranspose (a + k) m X
  map_pos a m X := ω.map_pos (a + k) m X
  map_shiftEmbed a leftPad m rightPad X := by
    have hidx : (a - ↑leftPad) + k = (a + k) - ↑leftPad := by omega
    rw [hidx]
    exact ω.map_shiftEmbed (a + k) leftPad m rightPad X

/-- **Translation invariance of a unique infinite-line ground state:**
Every translate of a ground state of a translation-invariant `SpinChainSpec` is a ground state;
under `HasUniqueGroundState spec`, `ω` is therefore translation-invariant on all finite blocks. -/
theorem unique_groundState_translationInvariant (spec : SpinChainSpec)
    (ω : InfiniteLineState spec.d) (hω : IsGroundState spec ω) (huniq : HasUniqueGroundState spec) :
    ∀ (a b : ℤ) (m : ℕ), stateDensityMatrix ω a m = stateDensityMatrix ω b m := by
  have hshift_eq : ∀ k : ℤ, shiftLineState k ω = ω := by
    intro k
    have hgs : IsGroundState spec (shiftLineState k ω) := by
      intro a m X
      have hle : localEnergy spec (shiftLineState k ω) a m X =
          localEnergy spec ω (a + k) m X := by
        unfold localEnergy shiftLineState
        dsimp only
        have hidx : (a - ↑(spec.r - 1)) + k = (a + k) - ↑(spec.r - 1) := by omega
        rw [hidx]
      rw [hle]
      exact hω (a + k) m X
    rcases huniq with ⟨ω₀, _, hω₀_uniq⟩
    exact (hω₀_uniq _ hgs).trans (hω₀_uniq _ hω).symm
  intro a b m
  have heq := hshift_eq (a - b)
  ext σ τ
  change ω.eval a m (Matrix.single τ σ 1) = ω.eval b m (Matrix.single τ σ 1)
  have h1 := congrArg (fun s : InfiniteLineState spec.d => s.eval b m (Matrix.single τ σ 1)) heq
  dsimp only [shiftLineState] at h1
  have hab : b + (a - b) = a := by omega
  rwa [hab] at h1

/-! ### Part 5: Marginals of `ω` on two intervals -/

-- Close the namespace.

end UniqueGroundState1DSpectralGap
