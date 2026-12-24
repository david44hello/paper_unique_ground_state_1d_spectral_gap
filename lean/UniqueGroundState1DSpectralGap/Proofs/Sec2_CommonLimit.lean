-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import UniqueGroundState1DSpectralGap.Proofs.Sec2_ExcessEnergy
public import UniqueGroundState1DSpectralGap.Proofs.Sec3_UkaiMeasurement

@[expose] public section

namespace UniqueGroundState1DSpectralGap

open scoped BigOperators Matrix ComplexOrder
open Filter Topology

/-! This file proves trace estimates and a finite-set defect bound from excess energy.
`trace_posSemidef_mul_re_nonneg` proves that the trace of a product of positive semidefinite matrices has nonnegative real part.
`trace_density_contraction_norm_le_one` bounds the magnitude of the trace of a density matrix times a contraction by one.
`finite_defect_sum_le_of_excess_energy` bounds finite defect sums. -/

/-! ### Part 1: Whole-Added-Shell Defect Projection & the bound `4 √(∑_x η(Q_x))` -/

private theorem trace_posSemidef_mul_re_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ A : Matrix ι ι ℂ} (hρ : ρ.PosSemidef) (hA : A.PosSemidef) :
    0 ≤ (Matrix.trace (ρ * A)).re := by
  let hH := hρ.isHermitian
  let U := (hH.eigenvectorUnitary : Matrix ι ι ℂ)
  have hst : ρ = U * Matrix.diagonal (fun k => ((hH.eigenvalues k : ℝ) : ℂ)) * Uᴴ := by
    simpa [U, Unitary.conjStarAlgAut_apply, Function.comp_def, Matrix.star_eq_conjTranspose]
      using hH.spectral_theorem
  have htr : Matrix.trace (ρ * A) =
      ∑ k, ((hH.eigenvalues k : ℝ) : ℂ) * (star (fun σ => U σ k) ⬝ᵥ (A *ᵥ (fun σ => U σ k))) := by
    conv_lhs => rw [hst]
    rw [Matrix.mul_assoc, Matrix.trace_mul_cycle]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.diagonal_apply,
      Matrix.conjTranspose_apply, dotProduct, Matrix.mulVec, Pi.star_apply]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [Finset.sum_eq_single k]
    · simp only [↓reduceIte, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun σ _ => Finset.sum_congr rfl (fun τ _ => by ring))
    · intro j _ hjk; simp [hjk]
    · intro h; exact absurd (Finset.mem_univ k) h
  rw [htr, Complex.re_sum]
  refine Finset.sum_nonneg (fun k _ => ?_)
  have hq := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hA).2 (fun σ => U σ k)
  rw [Complex.le_def] at hq
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  exact mul_nonneg (hρ.eigenvalues_nonneg k) hq.1

/-- For any density matrix `ρ` and any contraction `X` (`1 - Xᴴ * X ≥ 0`), `‖Tr(ρ * X)‖ ≤ 1`. -/
theorem trace_density_contraction_norm_le_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ X : Matrix ι ι ℂ} (hρ_psd : ρ.PosSemidef) (hρ_tr : Matrix.trace ρ = 1)
    (hX : ((1 : Matrix ι ι ℂ) - Xᴴ * X).PosSemidef) :
    ‖Matrix.trace (ρ * X)‖ ≤ 1 := by
  have hcs := state_cauchy_schwarz hρ_psd 1 X
  rw [Matrix.conjTranspose_one, Matrix.one_mul] at hcs
  have h1 : stateSemiNorm ρ 1 = 1 := by
    unfold stateSemiNorm
    rw [Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one, hρ_tr, Complex.one_re, Real.sqrt_one]
  have hXle : stateSemiNorm ρ X ≤ 1 := by
    have hcontr := stateSemiNorm_mul_le_of_contraction hρ_psd hX 1
    rwa [Matrix.mul_one, h1] at hcontr
  rw [h1, one_mul] at hcs
  exact le_trans hcs hXle

/-! ### Part 2: Excess Energy → Uniform Finite Defect Sum → Summable Receding-Shell Tail -/

/-- **Excess energy → uniform finite-set defect bound:**
Combines `Sec2_ExcessEnergy.sec2_excess_energy_bound_translated` (`0 ≤ σ_a(H_n) - E_n ≤ 6(r-1)M_p`)
with any local defect-energy lower bound `κ • ∑_{x ∈ F} Q x ≤ H_n - E_n • 1` (`κ > 0`) on `[a, a+n)`
to bound the sum of defect expectations uniformly by `6(r - 1) M_p / κ`. -/
theorem finite_defect_sum_le_of_excess_energy (spec : SpinChainSpec)
    (σ : InfiniteLineState spec.d) (hσ : IsGroundState spec σ)
    (a : ℤ) (n : ℕ) (hn : 2 * spec.r < n)
    (M_p : ℝ) (hMp_nn : 0 ≤ M_p)
    (hMp_up : ((M_p : ℂ) • (1 : LocalObs spec.d spec.r) - spec.p).PosSemidef)
    (hMp_lo : ((M_p : ℂ) • (1 : LocalObs spec.d spec.r) + spec.p).PosSemidef)
    {ι : Type*} (F : Finset ι) (Q : ι → LocalObs spec.d n)
    {κ : ℝ} (hκ : 0 < κ)
    (hgap :
      have hn1 : 1 ≤ n := by have := spec.hr; omega
      have hn0 : 0 < n := Nat.lt_of_lt_of_le Nat.zero_lt_one hn1
      ((ringHamiltonian spec n hn0 (OnSiteSymmetry.one spec) -
        ((ringGroundEnergy spec n hn1 (OnSiteSymmetry.one spec) : ℝ) : ℂ) • (1 : LocalObs spec.d n)) -
        (κ : ℂ) • (∑ x ∈ F, Q x)).PosSemidef) :
    ∑ x ∈ F, (densityEval (stateDensityMatrix σ a n) (Q x)).re ≤
      6 * ((spec.r - 1 : ℕ) : ℝ) * M_p / κ := by
  have hn1 : 1 ≤ n := by have := spec.hr; omega
  have hn0 : 0 < n := Nat.lt_of_lt_of_le Nat.zero_lt_one hn1
  have hexcess := (sec2_excess_energy_bound_translated spec σ hσ a n hn M_p hMp_nn hMp_up hMp_lo).2
  set ρ := stateDensityMatrix σ a n
  set Hn := ringHamiltonian spec n hn0 (OnSiteSymmetry.one spec)
  set En := ringGroundEnergy spec n hn1 (OnSiteSymmetry.one spec)
  have hρ_dens : IsDensityMatrix ρ := stateDensityMatrix_isDensityMatrix σ a n
  have hnn : 0 ≤ (densityEval ρ ((Hn - (En : ℂ) • 1) - (κ : ℂ) • (∑ x ∈ F, Q x))).re :=
    trace_posSemidef_mul_re_nonneg hρ_dens.1 hgap
  have hlin : densityEval ρ ((Hn - (En : ℂ) • 1) - (κ : ℂ) • (∑ x ∈ F, Q x)) =
      densityEval ρ Hn - (En : ℂ) - (κ : ℂ) * ∑ x ∈ F, densityEval ρ (Q x) := by
    unfold densityEval
    rw [Matrix.mul_sub, Matrix.trace_sub, Matrix.mul_sub, Matrix.trace_sub,
      Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, hρ_dens.2, smul_eq_mul, mul_one,
      Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Matrix.mul_sum, Matrix.trace_sum]
  rw [hlin, Complex.sub_re, Complex.sub_re, Complex.ofReal_re, Complex.re_ofReal_mul,
    Complex.re_sum] at hnn
  have hmul_le : κ * ∑ x ∈ F, (densityEval ρ (Q x)).re ≤ 6 * ((spec.r - 1 : ℕ) : ℝ) * M_p := by
    linarith
  exact (le_div_iff₀' hκ).mpr hmul_le

end UniqueGroundState1DSpectralGap
