-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import UniqueGroundState1DSpectralGap.Defs.Copies
public import UniqueGroundState1DSpectralGap.Paper.Definitions
public import UniqueGroundState1DSpectralGap.Proofs.Sec4_Twirl

@[expose] public section

namespace UniqueGroundState1DSpectralGap

open scoped BigOperators Matrix ComplexOrder

/-! # Uniqueness on the line from a disentangler: definitions

A ring has the sites `0, …, L - 1`, and every site has `D` levels. The level `z` is the vacuum of a site. -/

/-- The configuration with the vacuum on `U`. -/
def vacOn {D L : ℕ} (z : Fin D) (U : Finset (Fin L)) (σ : Fin L → Fin D) : Fin L → Fin D :=
  fun x => if x ∈ U then z else σ x

/-- Replacing the sites in `U` by the vacuum, as a map of operators: `⟨z_U| A |z_U⟩ ⊗ 1_U`. -/
def vacReplace {D L : ℕ} (z : Fin D) (U : Finset (Fin L)) (A : LocalObs D L) : LocalObs D L :=
  fun σ τ => if ∀ x ∈ U, σ x = τ x then A (vacOn z U σ) (vacOn z U τ) else 0

/-- The sites `m₀, …, m₁ - 1`. -/
def siteInterval (L m₀ m₁ : ℕ) : Finset (Fin L) := Finset.univ.filter fun x => m₀ ≤ x.val ∧ x.val < m₁

end UniqueGroundState1DSpectralGap
