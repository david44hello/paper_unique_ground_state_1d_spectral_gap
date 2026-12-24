-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import UniqueGroundState1DSpectralGap.Joining.Defs
public import UniqueGroundState1DSpectralGap.Proofs.Sec7_ThresholdLowerBridge

@[expose] public section

namespace UniqueGroundState1DSpectralGap

open scoped BigOperators Matrix ComplexOrder Kronecker
open Filter Topology

/-! # Ground energy and ground vectors of a ring -/

/-- The ground energy is the least energy. -/
theorem ringGroundEnergy_mul_le (spec : SpinChainSpec) (n : ℕ) (hn : 1 ≤ n) (g : OnSiteSymmetry spec)
    (v : (Fin n → Fin spec.d) → ℂ) :
    ringGroundEnergy spec n hn g * (star v ⬝ᵥ v).re ≤
      (star v ⬝ᵥ (ringHamiltonian spec n (Nat.lt_of_lt_of_le Nat.zero_lt_one hn) g *ᵥ v)).re := by
  have key := ringHamiltonian_sub_groundEnergy_tensor_nonneg spec n hn g (E := ℂ) v
  have hsum : (∑ σ : Fin n → Fin spec.d, ∑ τ : Fin n → Fin spec.d,
      (ringHamiltonian spec n (Nat.lt_of_lt_of_le Nat.zero_lt_one hn) g -
        (ringGroundEnergy spec n hn g : ℂ) • (1 : LocalObs spec.d n)) σ τ * inner ℂ (v σ) (v τ)) =
      star v ⬝ᵥ (ringHamiltonian spec n (Nat.lt_of_lt_of_le Nat.zero_lt_one hn) g *ᵥ v) -
        (ringGroundEnergy spec n hn g : ℂ) * (star v ⬝ᵥ v) := by
    have h1 : star v ⬝ᵥ (ringHamiltonian spec n (Nat.lt_of_lt_of_le Nat.zero_lt_one hn) g *ᵥ v) -
        (ringGroundEnergy spec n hn g : ℂ) * (star v ⬝ᵥ v) =
        star v ⬝ᵥ ((ringHamiltonian spec n (Nat.lt_of_lt_of_le Nat.zero_lt_one hn) g -
        (ringGroundEnergy spec n hn g : ℂ) • (1 : LocalObs spec.d n)) *ᵥ v) := by
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul]
    rw [h1]
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Pi.star_apply]
    refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun τ _ => ?_
    simp only [RCLike.inner_apply, RCLike.star_def]
    ring
  simp only at key
  rw [hsum, Complex.sub_re, Complex.re_ofReal_mul] at key
  linarith

/-- Every ring has a ground vector of norm one. -/
theorem exists_ring_ground_vector (spec : SpinChainSpec) (n : ℕ) (hn : 1 ≤ n) (g : OnSiteSymmetry spec) :
    ∃ ψ : (Fin n → Fin spec.d) → ℂ, star ψ ⬝ᵥ ψ = 1 ∧
      ringHamiltonian spec n (Nat.lt_of_lt_of_le Nat.zero_lt_one hn) g *ᵥ ψ = (ringGroundEnergy spec n hn g : ℂ) • ψ := by
  have h := exists_two_joint_eigenvectors (T := 1)
    (ringHamiltonian_isHermitian spec n (Nat.lt_of_lt_of_le Nat.zero_lt_one hn) g) (two_le_card_ringConfig spec n hn)
    (by simp) (by simp) (by simp)
  obtain ⟨ψ, lam, h1, h2, -⟩ := h
  exact ⟨ψ 0, by simpa using h1 0 0, h2⟩

end UniqueGroundState1DSpectralGap
