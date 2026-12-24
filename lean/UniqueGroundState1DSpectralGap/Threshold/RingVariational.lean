-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import UniqueGroundState1DSpectralGap.Joining.RingGap

@[expose] public section

namespace UniqueGroundState1DSpectralGap

open scoped BigOperators Matrix ComplexOrder

/-! # The gap of a ring as a variational quantity -/

/-- The energy of a vector in the eigenbasis of a Hermitian matrix. -/
theorem energy_eq_sum_eigenvalues {ι : Type*} [Fintype ι] [DecidableEq ι] {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (w : ι → ℂ) :
    (star w ⬝ᵥ (H *ᵥ w)).re = ∑ j, hH.eigenvalues j * ‖inner ℂ (hH.eigenvectorBasis j) (WithLp.toLp 2 w)‖ ^ 2 := by
  have hcoef : ∀ j, inner ℂ (hH.eigenvectorBasis j) (WithLp.toLp 2 (H *ᵥ w) : EuclideanSpace ℂ ι) =
      (hH.eigenvalues j : ℂ) * inner ℂ (hH.eigenvectorBasis j) (WithLp.toLp 2 w) := by
    intro j
    have h1 := hH.mulVec_eigenvectorBasis j
    have h2 : star (hH.eigenvectorBasis j).ofLp ⬝ᵥ (H *ᵥ w) = star (H *ᵥ (hH.eigenvectorBasis j).ofLp) ⬝ᵥ w := by
      rw [Matrix.star_mulVec, hH.eq, Matrix.dotProduct_mulVec]
    have h3 : inner ℂ (hH.eigenvectorBasis j) (WithLp.toLp 2 (H *ᵥ w) : EuclideanSpace ℂ ι) =
        star (hH.eigenvectorBasis j).ofLp ⬝ᵥ (H *ᵥ w) := by rw [star_dotProduct_eq_inner]
    have h4 : inner ℂ (hH.eigenvectorBasis j) (WithLp.toLp 2 w : EuclideanSpace ℂ ι) =
        star (hH.eigenvectorBasis j).ofLp ⬝ᵥ w := by rw [star_dotProduct_eq_inner]
    rw [h3, h4, h2, h1]
    simp [dotProduct, Finset.mul_sum, mul_assoc]
  rw [star_dotProduct_eq_inner, ← hH.eigenvectorBasis.sum_inner_mul_inner, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hcoef, ← inner_conj_symm, mul_left_comm, Complex.conj_mul', Complex.re_ofReal_mul, ← Complex.ofReal_pow, Complex.ofReal_re]

theorem norm_sq_eq_sum_eigenvectors {ι : Type*} [Fintype ι] [DecidableEq ι] {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (w : ι → ℂ) :
    (star w ⬝ᵥ w).re = ∑ j, ‖inner ℂ (hH.eigenvectorBasis j) (WithLp.toLp 2 w)‖ ^ 2 := by
  rw [star_dotProduct_eq_inner, ← hH.eigenvectorBasis.sum_inner_mul_inner, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← inner_conj_symm, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]

/-- Every ring has a ground vector such that all vectors orthogonal to it have at least the excess energy `ringGap`. -/
theorem exists_ring_ground_vector_gap (spec : SpinChainSpec) (n : ℕ) (hn : 1 ≤ n) (g : OnSiteSymmetry spec) :
    ∃ φ : (Fin n → Fin spec.d) → ℂ, star φ ⬝ᵥ φ = 1 ∧
      ringHamiltonian spec n (Nat.lt_of_lt_of_le Nat.zero_lt_one hn) g *ᵥ φ = (ringGroundEnergy spec n hn g : ℂ) • φ ∧
      ∀ w : (Fin n → Fin spec.d) → ℂ, star φ ⬝ᵥ w = 0 →
        (ringGroundEnergy spec n hn g + ringGap spec n hn g) * (star w ⬝ᵥ w).re ≤
          (star w ⬝ᵥ (ringHamiltonian spec n (Nat.lt_of_lt_of_le Nat.zero_lt_one hn) g *ᵥ w)).re := by
  set H := ringHamiltonian spec n (Nat.lt_of_lt_of_le Nat.zero_lt_one hn) g with hHdef
  have hH : H.IsHermitian := ringHamiltonian_isHermitian spec n _ g
  have hcard := two_le_card_ringConfig spec n hn
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n → Fin spec.d)))
  let i₀ := e ⟨Fintype.card (Fin n → Fin spec.d) - 1, by omega⟩
  have hval : ∀ i, hH.eigenvalues (e i) = hH.eigenvalues₀ i := fun i => by
    simp [Matrix.IsHermitian.eigenvalues, e]
  refine ⟨(hH.eigenvectorBasis i₀).ofLp, ?_, ?_, fun w hw => ?_⟩
  · rw [star_dotProduct_eq_inner]
    exact inner_self_eq_one_of_norm_eq_one (𝕜 := ℂ) (hH.eigenvectorBasis.orthonormal.1 i₀)
  · rw [hH.mulVec_eigenvectorBasis i₀]
    change (hH.eigenvalues i₀ : ℝ) • _ = _
    rw [hval]
    rfl
  · rw [energy_eq_sum_eigenvalues hH, norm_sq_eq_sum_eigenvectors hH, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    by_cases hj : j = i₀
    · have h0 : inner ℂ (hH.eigenvectorBasis i₀) (WithLp.toLp 2 w : EuclideanSpace ℂ (Fin n → Fin spec.d)) = 0 := by
        rw [← hw, star_dotProduct_eq_inner]
      rw [hj, h0]
      simp
    · refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      obtain ⟨i, rfl⟩ := e.surjective j
      rw [hval]
      have hi : i.val ≠ Fintype.card (Fin n → Fin spec.d) - 1 := fun h => hj (congrArg e (Fin.ext h))
      have h1 : ringGroundEnergy spec n hn g + ringGap spec n hn g = ringSecondEnergy spec n hn g := by
        rw [ringGap]; ring
      rw [h1]
      refine hH.eigenvalues₀_antitone ?_
      exact Fin.le_def.mpr (by have := i.isLt; simp only; omega)

end UniqueGroundState1DSpectralGap
