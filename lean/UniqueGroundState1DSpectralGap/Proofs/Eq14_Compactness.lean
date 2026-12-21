-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import UniqueGroundState1DSpectralGap.Defs.ExternalInputs
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Topology.MetricSpace.ProperSpace.Real

@[expose] public section

namespace UniqueGroundState1DSpectralGap

open scoped BigOperators Matrix ComplexOrder
open Filter Topology

/-! ## Section 6 Eq. (14) Finite Variational Inequality & Diagonal Compactness

Unconditional pure-Mathlib proofs (zero external inputs):
1. Density-matrix trace expectation `densityEval α A = Matrix.trace (α * A)` and its
   exact match with `InfiniteLineState.eval` and `stateDensityMatrix`.
2. Finite-interval Eq. (14) variational inequality predicate `SatisfiesEq14`.
3. `line_state_satisfies_eq14`: any infinite-line ground state `ω` with `u ≤ bulkGap spec ω`
   satisfies `SatisfiesEq14` on `I = [-2m, 2m]` for every `m ≥ spec.r`.
4. `ring_marginal_satisfies_eq14`: for ANY `m ≥ spec.r`, ANY `n` with `4 * m + 2 * spec.r + 1 ≤ n`
   (in particular `16 * (m + 1) ^ 2 ≤ n`), ANY twist `g : OnSiteSymmetry spec`, and ANY `u ≤ ringGap spec n hn g`,
   the reduced density matrix of a ground vector of `H_{n,g}` on an interval of length `4 * m + 1`
   away from the twist cut satisfies `SatisfiesEq14` at `u`.
5. `diagonal_compactness_eq14`: if `pSeq k → spec.p` and density matrices `α_k` on `[-2 m_k, 2 m_k]`
   (with `m_k → ∞`) satisfy `SatisfiesEq14` at `u ≥ 0`, then diagonal extraction yields an
   `ω₀ : InfiniteLineState spec.d` satisfying `IsGroundState spec ω₀` and `u ≤ bulkGap spec ω₀`.
6. Unconditional corollaries:
   - `ringGap_upper_unconditional`: under uniqueness, `∀ u > bulkGap spec ω, ∃ N₀, ∀ n ≥ N₀, ∀ g, ringGap < u`.
   - `zero_gap_variational_unconditional`: discharges `thm_3_1_twisted_ring_convergence_zero` unconditionally!
   - `periodic_ring_limit_groundState`: uniform spacing `≥ δ` on rings divisible by `b` unconditionally
     yields an infinite-line ground state `ω` with `δ ≤ bulkGap spec ω`! -/

/-! ### Part 1: Density matrices, trace expectations, and entry bounds -/

theorem densityEval_add {d len : ℕ} (α A B : LocalObs d len) :
    densityEval α (A + B) = densityEval α A + densityEval α B := by
  simp [densityEval, mul_add, Matrix.trace_add]

theorem densityEval_smul {d len : ℕ} (α : LocalObs d len) (c : ℂ) (A : LocalObs d len) :
    densityEval α (c • A) = c * densityEval α A := by
  simp [densityEval, Matrix.trace_smul, smul_eq_mul]

theorem densityEval_one {d len : ℕ} {α : LocalObs d len} (hα : IsDensityMatrix α) :
    densityEval α 1 = 1 := by
  simp [densityEval, hα.2]

theorem densityEval_conjTranspose {d len : ℕ} {α : LocalObs d len} (hα : α.IsHermitian)
    (A : LocalObs d len) :
    densityEval α Aᴴ = star (densityEval α A) := by
  unfold densityEval
  rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hα.eq, Matrix.trace_mul_comm]

theorem densityEval_pos {d len : ℕ} {α : LocalObs d len} (hα : α.PosSemidef)
    (A : LocalObs d len) :
    (densityEval α (Aᴴ * A)).im = 0 ∧ 0 ≤ (densityEval α (Aᴴ * A)).re := by
  have hH := hα.isHermitian
  have hsum : densityEval α (Aᴴ * A) =
      ∑ j : Fin len → Fin d, (hH.eigenvalues j : ℂ) *
        (star (A *ᵥ ⇑(hH.eigenvectorBasis j)) ⬝ᵥ (A *ᵥ ⇑(hH.eigenvectorBasis j))) := by
    have hspec : α = ∑ j : Fin len → Fin d, (hH.eigenvalues j : ℂ) •
        Matrix.vecMulVec ⇑(hH.eigenvectorBasis j) (star ⇑(hH.eigenvectorBasis j)) := by
      ext σ τ
      have hU := hH.spectral_theorem
      have h1 := congrFun (congrFun hU σ) τ
      rw [Unitary.conjStarAlgAut_apply] at h1
      simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.star_eq_conjTranspose,
        Matrix.conjTranspose_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
        Pi.star_apply, smul_eq_mul] at h1 ⊢
      rw [h1]
      simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      have hU_entry : ∀ x, (hH.eigenvectorUnitary : Matrix _ _ ℂ) x j =
          (hH.eigenvectorBasis j) x := fun x => by
        simp [Matrix.IsHermitian.eigenvectorUnitary_apply]
      rw [hU_entry σ, hU_entry τ]
      change ((hH.eigenvectorBasis j) σ * (hH.eigenvalues j : ℂ)) *
          star ((hH.eigenvectorBasis j) τ) =
        (hH.eigenvalues j : ℂ) * ((hH.eigenvectorBasis j) σ * star ((hH.eigenvectorBasis j) τ))
      ring
    unfold densityEval
    conv_lhs => rw [hspec]
    rw [Finset.sum_mul, Matrix.trace_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
    congr 1
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.vecMulVec_apply,
      Matrix.mulVec, dotProduct, Pi.star_apply, Matrix.conjTranspose_apply]
    calc
      ∑ σ, ∑ ρ, (hH.eigenvectorBasis j σ * star (hH.eigenvectorBasis j ρ)) *
          ∑ τ, star (A τ ρ) * A τ σ
          = ∑ τ, (∑ ρ, star (hH.eigenvectorBasis j ρ) * star (A τ ρ)) *
              (∑ σ, A τ σ * hH.eigenvectorBasis j σ) := by
            simp_rw [Finset.mul_sum, Finset.sum_mul]
            rw [Finset.sum_comm]
            conv_lhs =>
              arg 2; ext ρ
              rw [Finset.sum_comm]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl (fun τ _ => ?_)
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl (fun ρ _ => ?_)
            refine Finset.sum_congr rfl (fun σ _ => ?_)
            ring
      _ = ∑ τ, star (∑ ρ, A τ ρ * hH.eigenvectorBasis j ρ) *
            (∑ σ, A τ σ * hH.eigenvectorBasis j σ) := by
          refine Finset.sum_congr rfl (fun τ _ => ?_)
          rw [star_sum]
          congr 1
          refine Finset.sum_congr rfl (fun ρ _ => ?_)
          rw [star_mul, mul_comm]
  rw [hsum, Complex.im_sum, Complex.re_sum]
  constructor
  · refine Finset.sum_eq_zero (fun j _ => ?_)
    have hdot : star (A *ᵥ ⇑(hH.eigenvectorBasis j)) ⬝ᵥ (A *ᵥ ⇑(hH.eigenvectorBasis j)) =
        ((∑ σ, ‖(A *ᵥ ⇑(hH.eigenvectorBasis j)) σ‖ ^ 2 : ℝ) : ℂ) := by
      simp only [dotProduct, Pi.star_apply, Complex.ofReal_sum]
      refine Finset.sum_congr rfl (fun σ _ => ?_)
      rw [Complex.star_def, Complex.conj_mul']
      norm_cast
    rw [hdot, ← Complex.ofReal_mul, Complex.ofReal_im]
  · refine Finset.sum_nonneg (fun j _ => ?_)
    have hdot : star (A *ᵥ ⇑(hH.eigenvectorBasis j)) ⬝ᵥ (A *ᵥ ⇑(hH.eigenvectorBasis j)) =
        ((∑ σ, ‖(A *ᵥ ⇑(hH.eigenvectorBasis j)) σ‖ ^ 2 : ℝ) : ℂ) := by
      simp only [dotProduct, Pi.star_apply, Complex.ofReal_sum]
      refine Finset.sum_congr rfl (fun σ _ => ?_)
      rw [Complex.star_def, Complex.conj_mul']
      norm_cast
    rw [hdot, ← Complex.ofReal_mul, Complex.ofReal_re]
    exact mul_nonneg (hα.eigenvalues_nonneg j) (Finset.sum_nonneg (fun _ _ => sq_nonneg _))

/-- Entry bound for any density matrix: `‖α σ τ‖ ≤ 1`. -/
theorem densityMatrix_entry_norm_le_one {d len : ℕ} {α : LocalObs d len}
    (hα : IsDensityMatrix α) (σ τ : Fin len → Fin d) :
    ‖α σ τ‖ ≤ 1 := by
  have hpsd_dot : ∀ v : (Fin len → Fin d) → ℂ, 0 ≤ star v ⬝ᵥ (α *ᵥ v) :=
    (Matrix.posSemidef_iff_dotProduct_mulVec.mp hα.1).2
  have hdiag_nn : ∀ ρ, 0 ≤ (α ρ ρ).re ∧ (α ρ ρ).im = 0 := by
    intro ρ
    let e : (Fin len → Fin d) → ℂ := Pi.single ρ 1
    have hq := hpsd_dot e
    have hval : star e ⬝ᵥ (α *ᵥ e) = α ρ ρ := by
      simp [e, dotProduct, Matrix.mulVec, Pi.single_apply]
    rw [hval] at hq
    exact ⟨(Complex.le_def.mp hq).1, (Complex.le_def.mp hq).2.symm⟩
  have hsum_re : ∑ ρ : Fin len → Fin d, (α ρ ρ).re = 1 := by
    have htr := congrArg Complex.re hα.2
    simpa [Matrix.trace, Matrix.diag, Complex.re_sum] using htr
  have hdiag_le : ∀ ρ, (α ρ ρ).re ≤ 1 := by
    intro ρ
    have hle : (α ρ ρ).re ≤ ∑ ρ' : Fin len → Fin d, (α ρ' ρ').re :=
      Finset.single_le_sum (fun ρ' _ => (hdiag_nn ρ').1) (Finset.mem_univ ρ)
    linarith
  by_cases hστ : σ = τ
  · subst hστ
    have hre := (hdiag_nn σ).1
    have him := (hdiag_nn σ).2
    have hnorm : ‖α σ σ‖ = (α σ σ).re := by
      rw [Complex.norm_def, Complex.normSq_apply, him, mul_zero, add_zero,
        Real.sqrt_mul_self hre]
    rw [hnorm]; exact hdiag_le σ
  · have hcs : ‖α σ τ‖ ^ 2 ≤ (α σ σ).re * (α τ τ).re := by
      by_cases hzero : α σ τ = 0
      · rw [hzero, norm_zero, sq, zero_mul]
        exact mul_nonneg (hdiag_nn σ).1 (hdiag_nn τ).1
      · let u : ℂ := α σ τ / (‖α σ τ‖ : ℂ)
        have hu_norm : ‖u‖ = 1 := by
          simp [u, norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.mpr hzero)]
        have hu_mul : star u * α σ τ = (‖α σ τ‖ : ℂ) := by
          have hne : (‖α σ τ‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hzero)
          dsimp only [u]
          rw [star_div₀, Complex.star_def, Complex.conj_ofReal, div_mul_eq_mul_div,
            Complex.conj_mul', sq, mul_div_cancel_right₀ _ hne]
        have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * (α σ σ).re - 2 * t * ‖α σ τ‖ + (α τ τ).re := by
          intro t
          let v : (Fin len → Fin d) → ℂ := fun ρ =>
            if ρ = σ then (t : ℂ) else if ρ = τ then -star u else 0
          have hv := (Complex.le_def.mp (hpsd_dot v)).1
          have hexp : star v ⬝ᵥ (α *ᵥ v) =
              ((t ^ 2 : ℝ) : ℂ) * α σ σ - (t : ℂ) * (star u * α σ τ) -
              (t : ℂ) * (u * α τ σ) + (u * star u) * α τ τ := by
            have hsum_v : ∀ f : (Fin len → Fin d) → ℂ,
                ∑ ρ : Fin len → Fin d, v ρ * f ρ = (t : ℂ) * f σ + (-star u) * f τ := by
              intro f
              rw [Finset.sum_eq_add σ τ hστ (fun ρ _ ⟨hρσ, hρτ⟩ => by simp [v, hρσ, hρτ])
                (fun h => absurd (Finset.mem_univ σ) h) (fun h => absurd (Finset.mem_univ τ) h)]
              simp [v, hστ, Ne.symm hστ]
            have hsum_sv : ∀ f : (Fin len → Fin d) → ℂ,
                ∑ ρ : Fin len → Fin d, star (v ρ) * f ρ = (t : ℂ) * f σ + (-u) * f τ := by
              intro f
              rw [Finset.sum_eq_add σ τ hστ (fun ρ _ ⟨hρσ, hρτ⟩ => by simp [v, hρσ, hρτ])
                (fun h => absurd (Finset.mem_univ σ) h) (fun h => absurd (Finset.mem_univ τ) h)]
              simp [v, hστ, Ne.symm hστ, Complex.star_def]
            change ∑ ρ, star (v ρ) * (∑ ρ', α ρ ρ' * v ρ') = _
            rw [hsum_sv]
            have hmul_comm : ∀ ρ, ∑ ρ', α ρ ρ' * v ρ' = ∑ ρ', v ρ' * α ρ ρ' :=
              fun ρ => Finset.sum_congr rfl (fun ρ' _ => mul_comm _ _)
            rw [hmul_comm σ, hmul_comm τ, hsum_v, hsum_v]
            push_cast
            ring
          have hατσ : α τ σ = star (α σ τ) := by
            have h := congrFun (congrFun hα.1.isHermitian.eq τ) σ
            simpa [Matrix.conjTranspose_apply] using h.symm
          have hu_mul2 : u * α τ σ = (‖α σ τ‖ : ℂ) := by
            calc u * α τ σ = u * star (α σ τ) := by rw [hατσ]
              _ = star (star u * α σ τ) := by rw [star_mul, star_star, mul_comm]
              _ = star (‖α σ τ‖ : ℂ) := by rw [hu_mul]
              _ = (‖α σ τ‖ : ℂ) := by rw [Complex.star_def, Complex.conj_ofReal]
          have huu : u * star u = 1 := by
            rw [mul_comm, Complex.star_def, Complex.conj_mul', hu_norm]; norm_num
          rw [hexp, hu_mul, hu_mul2, huu, one_mul] at hv
          have hre_sq : (((t ^ 2 : ℝ) : ℂ) * α σ σ).re = t ^ 2 * (α σ σ).re := by
            rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
          simp only [Complex.add_re, Complex.sub_re, hre_sq, Complex.mul_re, Complex.ofReal_re,
            Complex.ofReal_im, zero_mul, sub_zero, Complex.zero_re] at hv
          linarith
        by_cases hσ0 : (α σ σ).re = 0
        · exfalso
          have h1 := hquad (((α τ τ).re + 1) / (2 * ‖α σ τ‖))
          rw [hσ0, mul_zero, zero_sub] at h1
          have hne : ‖α σ τ‖ ≠ 0 := norm_ne_zero_iff.mpr hzero
          have hsimp : 2 * (((α τ τ).re + 1) / (2 * ‖α σ τ‖)) * ‖α σ τ‖ = (α τ τ).re + 1 := by
            field_simp [hne]
          linarith
        · have hσ_pos : 0 < (α σ σ).re := lt_of_le_of_ne (hdiag_nn σ).1 (Ne.symm hσ0)
          have h1 := hquad (‖α σ τ‖ / (α σ σ).re)
          have h2 := mul_le_mul_of_nonneg_right h1 (le_of_lt hσ_pos)
          have hsimp :
              ((‖α σ τ‖ / (α σ σ).re) ^ 2 * (α σ σ).re -
                2 * (‖α σ τ‖ / (α σ σ).re) * ‖α σ τ‖ + (α τ τ).re) * (α σ σ).re =
              (α σ σ).re * (α τ τ).re - ‖α σ τ‖ ^ 2 := by
            field_simp [ne_of_gt hσ_pos]
            ring
          linarith
    have hprod_le : (α σ σ).re * (α τ τ).re ≤ 1 := by
      calc (α σ σ).re * (α τ τ).re ≤ 1 * 1 :=
            mul_le_mul (hdiag_le σ) (hdiag_le τ) (hdiag_nn τ).1 zero_le_one
        _ = 1 := one_mul 1
    nlinarith [norm_nonneg (α σ τ)]

/-- Match between `densityEval (stateDensityMatrix ω a len) A` and `ω.eval a len A`. -/
theorem densityEval_stateDensityMatrix {d : ℕ} (ω : InfiniteLineState d) (a : ℤ) (len : ℕ)
    (A : LocalObs d len) :
    densityEval (stateDensityMatrix ω a len) A = ω.eval a len A := by
  unfold densityEval Matrix.trace Matrix.diag
  simp only [Matrix.mul_apply, stateDensityMatrix]
  have hA : A = ∑ σ : Fin len → Fin d, ∑ τ : Fin len → Fin d,
      A σ τ • Matrix.single σ τ (1 : ℂ) := by
    ext x y
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul]
    rw [Finset.sum_eq_single x]
    · rw [Finset.sum_eq_single y]
      · simp
      · intro τ _ hτ; simp [hτ]
      · intro h; exact absurd (Finset.mem_univ y) h
    · intro σ _ hσ
      refine Finset.sum_eq_zero (fun τ _ => ?_)
      simp [hσ]
    · intro h; exact absurd (Finset.mem_univ x) h
  have heval_sum : ∀ {ι : Type} (s : Finset ι) (f : ι → LocalObs d len),
      ω.eval a len (∑ i ∈ s, f i) = ∑ i ∈ s, ω.eval a len (f i) := by
    intro ι s f
    classical
    induction s using Finset.induction with
    | empty =>
      have h0 : ω.eval a len (0 : LocalObs d len) = 0 := by
        have := ω.map_smul a len 0 0
        simpa using this
      simpa using h0
    | insert x s hx ih =>
      rw [Finset.sum_insert hx, ω.map_add, ih, Finset.sum_insert hx]
  conv_rhs => rw [hA, heval_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun σ _ => ?_)
  rw [heval_sum]
  refine Finset.sum_congr rfl (fun τ _ => ?_)
  rw [ω.map_smul, mul_comm]

theorem stateDensityMatrix_isDensityMatrix {d : ℕ} (ω : InfiniteLineState d) (a : ℤ) (len : ℕ) :
    IsDensityMatrix (stateDensityMatrix ω a len) := by
  constructor
  · rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨stateDensityMatrix_isHermitian ω a len, fun v => ?_⟩
    by_cases hne : Nonempty (Fin len → Fin d)
    · obtain ⟨σ₀⟩ := hne
      let X : LocalObs d len := fun ρ τ => if ρ = σ₀ then star (v τ) else 0
      have hXX : Xᴴ * X = fun σ τ => v σ * star (v τ) := by
        ext σ τ
        rw [Matrix.mul_apply]
        simp only [Matrix.conjTranspose_apply]
        dsimp only [X]
        rw [Finset.sum_eq_single σ₀]
        · simp [Complex.star_def]
        · intro ρ _ hρ; simp [hρ]
        · intro h; exact absurd (Finset.mem_univ σ₀) h
      have hquad : star v ⬝ᵥ (stateDensityMatrix ω a len *ᵥ v) =
          densityEval (stateDensityMatrix ω a len) (Xᴴ * X) := by
        unfold densityEval Matrix.trace Matrix.diag
        rw [hXX]
        simp only [Matrix.mul_apply, dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun σ _ => Finset.sum_congr rfl (fun τ _ => by ring))
      rw [hquad, densityEval_stateDensityMatrix]
      have hp := ω.map_pos a len X
      rw [Complex.le_def]
      exact ⟨hp.2, hp.1.symm⟩
    · haveI : IsEmpty (Fin len → Fin d) := not_nonempty_iff.mp hne
      simp [dotProduct]
  · have h := densityEval_stateDensityMatrix ω a len 1
    rw [ω.map_one] at h
    simpa [densityEval] using h

/-- Nonnegativity of `localVariance ω a m X` for any `InfiniteLineState`. -/
theorem localVariance_nonneg {d : ℕ} (ω : InfiniteLineState d) (a : ℤ) (m : ℕ)
    (X : LocalObs d m) : 0 ≤ localVariance ω a m X := by
  let c : ℂ := ω.eval a m X
  let Y : LocalObs d m := X - c • (1 : LocalObs d m)
  have hY : Yᴴ * Y = Xᴴ * X - c • Xᴴ - star c • X + (star c * c) • (1 : LocalObs d m) := by
    dsimp only [Y]
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_one]
    simp only [sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one,
      smul_smul]
    ext σ τ
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hsub : ∀ A B : LocalObs d m, ω.eval a m (A - B) = ω.eval a m A - ω.eval a m B := by
    intro A B
    have h1 := ω.map_add a m A ((-1 : ℂ) • B)
    rw [ω.map_smul] at h1
    simpa [sub_eq_add_neg] using h1
  have heval : ω.eval a m (Yᴴ * Y) =
      ω.eval a m (Xᴴ * X) - ((‖c‖ ^ 2 : ℝ) : ℂ) := by
    rw [hY, ω.map_add, hsub, hsub, ω.map_smul, ω.map_smul, ω.map_smul, ω.map_one,
      ω.map_conjTranspose]
    have hcc : star c * c = ((‖c‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
    dsimp only [c] at hcc ⊢
    rw [mul_one, ← hcc]
    ring
  have hpos := (ω.map_pos a m Y).2
  rw [heval] at hpos
  simp only [Complex.sub_re, Complex.ofReal_re] at hpos
  exact hpos

/-! ### Part 2: Finite-interval Eq. (14) commutator and variational predicate -/

/-! ### Part 3: `shiftEmbed` algebra and `line_state_satisfies_eq14` -/

theorem shiftEmbed_conjTranspose {d leftPad len rightPad : ℕ} (A : LocalObs d len) :
    (shiftEmbed leftPad len rightPad A)ᴴ = shiftEmbed leftPad len rightPad Aᴴ := by
  ext σ τ
  simp only [Matrix.conjTranspose_apply, shiftEmbed]
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (fun k hk => (h1 k hk).symm) h2
  · exact absurd (fun k hk => (h2 k hk).symm) h1
  · exact star_zero ℂ

theorem shiftEmbed_mul {d leftPad len rightPad : ℕ} (A B : LocalObs d len) :
    shiftEmbed leftPad len rightPad (A * B) =
      shiftEmbed leftPad len rightPad A * shiftEmbed leftPad len rightPad B := by
  ext σ τ
  rw [Matrix.mul_apply]
  dsimp only [shiftEmbed]
  by_cases hστ : ∀ k : Fin (leftPad + len + rightPad),
      (k.val < leftPad ∨ leftPad + len ≤ k.val) → σ k = τ k
  · rw [if_pos hστ, Matrix.mul_apply]
    let S := Finset.univ.filter (fun ρ : Fin (leftPad + len + rightPad) → Fin d =>
      ∀ k : Fin (leftPad + len + rightPad),
        (k.val < leftPad ∨ leftPad + len ≤ k.val) → σ k = ρ k)
    have hfilt :
        ∑ ρ : Fin (leftPad + len + rightPad) → Fin d,
          (if ∀ k, (k.val < leftPad ∨ leftPad + len ≤ k.val) → σ k = ρ k then
            A (fun j => σ ⟨leftPad + j.val, by omega⟩) (fun j => ρ ⟨leftPad + j.val, by omega⟩)
          else 0) *
          (if ∀ k, (k.val < leftPad ∨ leftPad + len ≤ k.val) → ρ k = τ k then
            B (fun j => ρ ⟨leftPad + j.val, by omega⟩) (fun j => τ ⟨leftPad + j.val, by omega⟩)
          else 0) =
        ∑ ρ ∈ S,
          A (fun j => σ ⟨leftPad + j.val, by omega⟩) (fun j => ρ ⟨leftPad + j.val, by omega⟩) *
          B (fun j => ρ ⟨leftPad + j.val, by omega⟩) (fun j => τ ⟨leftPad + j.val, by omega⟩) := by
      rw [← Finset.sum_subset (Finset.subset_univ S)]
      · refine Finset.sum_congr rfl (fun ρ hρ => ?_)
        have h1 := (Finset.mem_filter.mp hρ).2
        have h2 : ∀ k, (k.val < leftPad ∨ leftPad + len ≤ k.val) → ρ k = τ k :=
          fun k hk => (h1 k hk).symm.trans (hστ k hk)
        rw [if_pos h1, if_pos h2]
      · intro ρ _ hρ
        have hnot : ¬ ∀ k, (k.val < leftPad ∨ leftPad + len ≤ k.val) → σ k = ρ k :=
          fun h => hρ (Finset.mem_filter.mpr ⟨Finset.mem_univ ρ, h⟩)
        rw [if_neg hnot, zero_mul]
    rw [hfilt]
    symm
    refine Finset.sum_bij (fun ρ _ => fun j : Fin len => ρ ⟨leftPad + j.val, by omega⟩)
      (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ => rfl)
    · intro ρ₁ hρ₁ ρ₂ hρ₂ heq
      have h1 := (Finset.mem_filter.mp hρ₁).2
      have h2 := (Finset.mem_filter.mp hρ₂).2
      funext k
      by_cases hk : k.val < leftPad ∨ leftPad + len ≤ k.val
      · exact (h1 k hk).symm.trans (h2 k hk)
      · have hlo : leftPad ≤ k.val := by omega
        have hhi : k.val < leftPad + len := by omega
        have hj := congrFun heq ⟨k.val - leftPad, by omega⟩
        have hidx : (⟨leftPad + (k.val - leftPad), by have := k.isLt; omega⟩ : Fin (leftPad + len + rightPad)) = k :=
          Fin.ext (Nat.add_sub_of_le hlo)
        simpa [hidx] using hj
    · intro c _
      let ρ : Fin (leftPad + len + rightPad) → Fin d := fun k =>
        if hk : leftPad ≤ k.val ∧ k.val < leftPad + len then
          c ⟨k.val - leftPad, by omega⟩ else σ k
      refine ⟨ρ, Finset.mem_filter.mpr ⟨Finset.mem_univ ρ, fun k hk => ?_⟩, ?_⟩
      · have hnot : ¬ (leftPad ≤ k.val ∧ k.val < leftPad + len) := by omega
        simp [ρ, hnot]
      · ext j
        have hcond : leftPad ≤ leftPad + j.val ∧ leftPad + j.val < leftPad + len :=
          ⟨Nat.le_add_right _ _, Nat.add_lt_add_left j.isLt leftPad⟩
        simp [ρ, hcond]
  · rw [if_neg hστ]
    symm
    refine Finset.sum_eq_zero (fun ρ _ => ?_)
    by_cases h1 : ∀ k : Fin (leftPad + len + rightPad),
        (k.val < leftPad ∨ leftPad + len ≤ k.val) → σ k = ρ k
    · have h2 : ¬ ∀ k : Fin (leftPad + len + rightPad),
          (k.val < leftPad ∨ leftPad + len ≤ k.val) → ρ k = τ k :=
        fun h => hστ (fun k hk => (h1 k hk).trans (h k hk))
      rw [if_neg h2, mul_zero]
    · rw [if_neg h1, zero_mul]

theorem eval_congr {d m₁ m₂ : ℕ} (h : m₁ = m₂) (ω : InfiniteLineState d) (a : ℤ)
    (A : LocalObs d m₁) (B : LocalObs d m₂)
    (hAB : ∀ σ τ : Fin m₂ → Fin d,
      B σ τ = A (fun i => σ (i.cast h)) (fun i => τ (i.cast h))) :
    ω.eval a m₂ B = ω.eval a m₁ A := by
  subst h
  congr 1
  ext σ τ
  exact hAB σ τ

theorem shiftEmbed_sub {d leftPad len rightPad : ℕ} (A B : LocalObs d len) :
    shiftEmbed leftPad len rightPad (A - B) =
      shiftEmbed leftPad len rightPad A - shiftEmbed leftPad len rightPad B := by
  ext σ τ; simp [shiftEmbed]; split_ifs <;> simp

theorem shiftEmbed_sum {d leftPad len rightPad : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → LocalObs d len) :
    shiftEmbed leftPad len rightPad (∑ i ∈ s, f i) =
      ∑ i ∈ s, shiftEmbed leftPad len rightPad (f i) := by
  ext σ τ
  simp only [shiftEmbed, Matrix.sum_apply]
  split_ifs <;> simp

/-- Any infinite-line ground state `ω` with `u ≤ bulkGap spec ω` satisfies Eq. (14) on `[-2m, 2m]`. -/
theorem line_state_satisfies_eq14 (spec : SpinChainSpec) (ω : InfiniteLineState spec.d)
    (hω : IsGroundState spec ω) (u : ℝ) (hu : u ≤ bulkGap spec ω)
    (m : ℕ) (hrm : spec.r ≤ m) :
    SatisfiesEq14 spec.d spec.r m spec.hr hrm spec.p
      (stateDensityMatrix ω (-(2 * (m : ℤ))) (m + (2 * m + 1) + m)) u := by
  intro X
  set α := stateDensityMatrix ω (-(2 * (m : ℤ))) (m + (2 * m + 1) + m)
  set Xe := shiftEmbed m (2 * m + 1) m X
  have ha_eq : (-(m : ℤ)) - (m : ℤ) = -(2 * (m : ℤ)) := by omega
  have hXe_eval : densityEval α Xe = ω.eval (-(m : ℤ)) (2 * m + 1) X := by
    rw [densityEval_stateDensityMatrix, ← ha_eq]
    exact ω.map_shiftEmbed (-(m : ℤ)) m (2 * m + 1) m X
  have hXX_eval : densityEval α (Xeᴴ * Xe) = ω.eval (-(m : ℤ)) (2 * m + 1) (Xᴴ * X) := by
    rw [shiftEmbed_conjTranspose, ← shiftEmbed_mul, densityEval_stateDensityMatrix, ← ha_eq]
    exact ω.map_shiftEmbed (-(m : ℤ)) m (2 * m + 1) m (Xᴴ * X)
  -- Identify `densityEval α (Xeᴴ * commOnI ... spec.p X)` with `localEnergy spec ω (-m) (2*m+1) X`.
  have hE_eval : densityEval α (Xeᴴ * commOnI spec.d spec.r m spec.hr hrm spec.p X) =
      localEnergy spec ω (-(m : ℤ)) (2 * m + 1) X := by
    let pad : ℕ := m - (spec.r - 1)
    have hlen : pad + ((spec.r - 1) + (2 * m + 1) + (spec.r - 1)) + pad = m + (2 * m + 1) + m := by
      have hr := spec.hr; dsimp only [pad]; omega
    have ha2 : (-(m : ℤ)) - ↑(spec.r - 1) - (pad : ℤ) = -(2 * (m : ℤ)) := by
      have hr := spec.hr; dsimp only [pad]; omega
    let Xsmall := shiftEmbed (spec.r - 1) (2 * m + 1) (spec.r - 1) X
    let Msmall := Xsmallᴴ * localCommutator spec (2 * m + 1) X
    -- Show `Xeᴴ * commOnI ...` matches `shiftEmbed pad _ pad Msmall` via `finCongr hlen`.
    have hmatch : ∀ (σ τ : Fin (m + (2 * m + 1) + m) → Fin spec.d),
        (Xeᴴ * commOnI spec.d spec.r m spec.hr hrm spec.p X) σ τ =
        (shiftEmbed pad ((spec.r - 1) + (2 * m + 1) + (spec.r - 1)) pad Msmall)
          (fun i => σ (i.cast hlen)) (fun i => τ (i.cast hlen)) := by
      -- Prove entrywise match for `shiftEmbed pad _ pad Xsmall` and `shiftEmbed pad _ pad (meetingHam spec (2*m+1))`
      have hX_eq : ∀ (σ τ : Fin (m + (2 * m + 1) + m) → Fin spec.d),
          Xe σ τ = (shiftEmbed pad ((spec.r - 1) + (2 * m + 1) + (spec.r - 1)) pad Xsmall)
            (fun i => σ (i.cast hlen)) (fun i => τ (i.cast hlen)) := by
        intro σ τ
        dsimp only [Xe, Xsmall, shiftEmbed]
        have hcond :
            (∀ k : Fin (m + (2 * m + 1) + m), (k.val < m ∨ m + (2 * m + 1) ≤ k.val) → σ k = τ k) ↔
            ((∀ k : Fin (pad + ((spec.r - 1) + (2 * m + 1) + (spec.r - 1)) + pad),
              (k.val < pad ∨ pad + ((spec.r - 1) + (2 * m + 1) + (spec.r - 1)) ≤ k.val) →
              σ (k.cast hlen) = τ (k.cast hlen)) ∧
             (∀ k : Fin ((spec.r - 1) + (2 * m + 1) + (spec.r - 1)),
              (k.val < spec.r - 1 ∨ spec.r - 1 + (2 * m + 1) ≤ k.val) →
              σ ⟨pad + k.val, by have := k.isLt; dsimp only [pad]; omega⟩ =
              τ ⟨pad + k.val, by have := k.isLt; dsimp only [pad]; omega⟩)) := by
          have hr := spec.hr
          constructor
          · intro h
            refine ⟨fun k hk => h (k.cast hlen) (by simp only [Fin.val_cast]; dsimp only [pad] at hk ⊢; omega),
              fun k hk => h ⟨pad + k.val, by have := k.isLt; dsimp only [pad]; omega⟩
                (by dsimp only [pad] at hk ⊢; omega)⟩
          · rintro ⟨h1, h2⟩ k hk
            have hklt := k.isLt
            by_cases hmid : pad ≤ k.val ∧ k.val < pad + ((spec.r - 1) + (2 * m + 1) + (spec.r - 1))
            · have h2' := h2 ⟨k.val - pad, by dsimp only [pad] at hmid ⊢; omega⟩ (by dsimp only [pad] at hk hmid ⊢; omega)
              have hidx : (⟨pad + (k.val - pad), by dsimp only [pad] at hmid ⊢; omega⟩ : Fin (m + (2 * m + 1) + m)) = k :=
                Fin.ext (Nat.add_sub_of_le hmid.1)
              simpa [hidx] using h2'
            · have h1' := h1 (k.cast hlen.symm) (by simp only [Fin.val_cast]; dsimp only [pad] at hmid ⊢; omega)
              simpa using h1'
        by_cases hL : ∀ k : Fin (m + (2 * m + 1) + m),
            (k.val < m ∨ m + (2 * m + 1) ≤ k.val) → σ k = τ k
        · obtain ⟨h1, h2⟩ := hcond.mp hL
          rw [if_pos hL, if_pos h1]
          have h2' : ∀ k : Fin ((spec.r - 1) + (2 * m + 1) + (spec.r - 1)),
              (k.val < spec.r - 1 ∨ spec.r - 1 + (2 * m + 1) ≤ k.val) →
              σ (Fin.cast hlen ⟨pad + k.val, by have := k.isLt; omega⟩) =
              τ (Fin.cast hlen ⟨pad + k.val, by have := k.isLt; omega⟩) :=
            fun k hk => h2 k hk
          rw [if_pos h2']
          congr 1 <;> (funext j; congr 1; apply Fin.ext; dsimp only [Fin.val_cast, pad]; have := spec.hr; omega)
        · rw [if_neg hL]
          by_cases h1 : ∀ k : Fin (pad + ((spec.r - 1) + (2 * m + 1) + (spec.r - 1)) + pad),
              (k.val < pad ∨ pad + ((spec.r - 1) + (2 * m + 1) + (spec.r - 1)) ≤ k.val) →
              σ (k.cast hlen) = τ (k.cast hlen)
          · have h2 : ¬ ∀ k : Fin ((spec.r - 1) + (2 * m + 1) + (spec.r - 1)),
                (k.val < spec.r - 1 ∨ spec.r - 1 + (2 * m + 1) ≤ k.val) →
                σ (Fin.cast hlen ⟨pad + k.val, by have := k.isLt; omega⟩) =
                τ (Fin.cast hlen ⟨pad + k.val, by have := k.isLt; omega⟩) :=
              fun h => hL (hcond.mpr ⟨h1, fun k hk => h k hk⟩)
            rw [if_pos h1, if_neg h2]
          · rw [if_neg h1]
      have hH_eq : ∀ (σ τ : Fin (m + (2 * m + 1) + m) → Fin spec.d),
          meetingHamOnI spec.d spec.r m spec.hr hrm spec.p σ τ =
          (shiftEmbed pad ((spec.r - 1) + (2 * m + 1) + (spec.r - 1)) pad (meetingHam spec (2 * m + 1)))
            (fun i => σ (i.cast hlen)) (fun i => τ (i.cast hlen)) := by
        intro σ τ
        unfold meetingHamOnI meetingHam
        rw [shiftEmbed_sum]
        simp only [Matrix.sum_apply]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        dsimp only [embedSubinterval, shiftEmbed]
        have hr := spec.hr
        have hj := j.isLt
        have hcond :
            (∀ k : Fin (m + (2 * m + 1) + m),
              (k.val < m - (spec.r - 1) + j.val ∨ m - (spec.r - 1) + j.val + spec.r ≤ k.val) → σ k = τ k) ↔
            ((∀ k : Fin (pad + ((spec.r - 1) + (2 * m + 1) + (spec.r - 1)) + pad),
              (k.val < pad ∨ pad + ((spec.r - 1) + (2 * m + 1) + (spec.r - 1)) ≤ k.val) →
              σ (k.cast hlen) = τ (k.cast hlen)) ∧
             (∀ k : Fin ((spec.r - 1) + (2 * m + 1) + (spec.r - 1)),
              (k.val < j.val ∨ j.val + spec.r ≤ k.val) →
              σ ⟨pad + k.val, by have := k.isLt; dsimp only [pad]; omega⟩ =
              τ ⟨pad + k.val, by have := k.isLt; dsimp only [pad]; omega⟩)) := by
          constructor
          · intro h
            refine ⟨fun k hk => h (k.cast hlen) (by simp only [Fin.val_cast]; dsimp only [pad] at hk ⊢; omega),
              fun k hk => h ⟨pad + k.val, by have := k.isLt; dsimp only [pad]; omega⟩
                (by dsimp only [pad] at hk ⊢; omega)⟩
          · rintro ⟨h1, h2⟩ k hk
            have hklt := k.isLt
            by_cases hmid : pad ≤ k.val ∧ k.val < pad + ((spec.r - 1) + (2 * m + 1) + (spec.r - 1))
            · have h2' := h2 ⟨k.val - pad, by dsimp only [pad] at hmid ⊢; omega⟩ (by dsimp only [pad] at hk hmid ⊢; omega)
              have hidx : (⟨pad + (k.val - pad), by dsimp only [pad] at hmid ⊢; omega⟩ : Fin (m + (2 * m + 1) + m)) = k :=
                Fin.ext (Nat.add_sub_of_le hmid.1)
              simpa [hidx] using h2'
            · have h1' := h1 (k.cast hlen.symm) (by simp only [Fin.val_cast]; dsimp only [pad] at hmid ⊢; omega)
              simpa using h1'
        by_cases hL : ∀ k : Fin (m + (2 * m + 1) + m),
            (k.val < m - (spec.r - 1) + j.val ∨ m - (spec.r - 1) + j.val + spec.r ≤ k.val) → σ k = τ k
        · obtain ⟨h1, h2⟩ := hcond.mp hL
          rw [if_pos hL, if_pos h1]
          have h2' : ∀ k : Fin ((spec.r - 1) + (2 * m + 1) + (spec.r - 1)),
              (k.val < j.val ∨ j.val + spec.r ≤ k.val) →
              σ (Fin.cast hlen ⟨pad + k.val, by have := k.isLt; omega⟩) =
              τ (Fin.cast hlen ⟨pad + k.val, by have := k.isLt; omega⟩) :=
            fun k hk => h2 k hk
          rw [if_pos h2']
          congr 1 <;> (funext k; congr 1; apply Fin.ext; dsimp only [Fin.val_cast, pad]; omega)
        · rw [if_neg hL]
          by_cases h1 : ∀ k : Fin (pad + ((spec.r - 1) + (2 * m + 1) + (spec.r - 1)) + pad),
              (k.val < pad ∨ pad + ((spec.r - 1) + (2 * m + 1) + (spec.r - 1)) ≤ k.val) →
              σ (k.cast hlen) = τ (k.cast hlen)
          · have h2 : ¬ ∀ k : Fin ((spec.r - 1) + (2 * m + 1) + (spec.r - 1)),
                (k.val < j.val ∨ j.val + spec.r ≤ k.val) →
                σ (Fin.cast hlen ⟨pad + k.val, by have := k.isLt; omega⟩) =
                τ (Fin.cast hlen ⟨pad + k.val, by have := k.isLt; omega⟩) :=
              fun h => hL (hcond.mpr ⟨h1, fun k hk => h k hk⟩)
            rw [if_pos h1, if_neg h2]
          · rw [if_neg h1]
      -- Combine via `Matrix.reindex`!
      let eCfg : (Fin (pad + ((spec.r - 1) + (2 * m + 1) + (spec.r - 1)) + pad) → Fin spec.d) ≃
          (Fin (m + (2 * m + 1) + m) → Fin spec.d) :=
        Equiv.arrowCongr (finCongr hlen) (Equiv.refl (Fin spec.d))
      have hX_mat : Xe = Matrix.reindex eCfg eCfg
          (shiftEmbed pad ((spec.r - 1) + (2 * m + 1) + (spec.r - 1)) pad Xsmall) := by
        ext σ τ
        exact hX_eq σ τ
      have hH_mat : meetingHamOnI spec.d spec.r m spec.hr hrm spec.p = Matrix.reindex eCfg eCfg
          (shiftEmbed pad ((spec.r - 1) + (2 * m + 1) + (spec.r - 1)) pad (meetingHam spec (2 * m + 1))) := by
        ext σ τ
        exact hH_eq σ τ
      have hM_mat : Xeᴴ * commOnI spec.d spec.r m spec.hr hrm spec.p X = Matrix.reindex eCfg eCfg
          (shiftEmbed pad ((spec.r - 1) + (2 * m + 1) + (spec.r - 1)) pad Msmall) := by
        dsimp only [commOnI, Msmall, localCommutator]
        change Xeᴴ * (meetingHamOnI spec.d spec.r m spec.hr hrm spec.p * Xe -
            Xe * meetingHamOnI spec.d spec.r m spec.hr hrm spec.p) = _
        rw [hX_mat, hH_mat, shiftEmbed_mul, ← shiftEmbed_conjTranspose, shiftEmbed_sub,
          shiftEmbed_mul, shiftEmbed_mul]
        have hsub : ∀ A B : LocalObs spec.d (pad + ((spec.r - 1) + (2 * m + 1) + (spec.r - 1)) + pad),
            Matrix.reindex eCfg eCfg A * Matrix.reindex eCfg eCfg B = Matrix.reindex eCfg eCfg (A * B) :=
          fun A B => by simp only [Matrix.reindex_apply]; exact Matrix.submatrix_mul_equiv A B eCfg.symm eCfg.symm eCfg.symm
        have hconj : ∀ A : LocalObs spec.d (pad + ((spec.r - 1) + (2 * m + 1) + (spec.r - 1)) + pad),
            (Matrix.reindex eCfg eCfg A)ᴴ = Matrix.reindex eCfg eCfg Aᴴ :=
          fun A => by simp only [Matrix.reindex_apply, Matrix.conjTranspose_submatrix]
        have hminus : ∀ A B : LocalObs spec.d (pad + ((spec.r - 1) + (2 * m + 1) + (spec.r - 1)) + pad),
            Matrix.reindex eCfg eCfg A - Matrix.reindex eCfg eCfg B = Matrix.reindex eCfg eCfg (A - B) :=
          fun A B => by ext σ τ; rfl
        rw [hconj, hsub, hsub, hminus, hsub]
      intro σ τ
      rw [hM_mat]
      rfl
    rw [densityEval_stateDensityMatrix]
    have hcongr := eval_congr hlen ω (-(2 * (m : ℤ)))
      (shiftEmbed pad ((spec.r - 1) + (2 * m + 1) + (spec.r - 1)) pad Msmall)
      (Xeᴴ * commOnI spec.d spec.r m spec.hr hrm spec.p X)
      hmatch
    rw [hcongr, ← ha2]
    exact ω.map_shiftEmbed (-(m : ℤ) - ↑(spec.r - 1)) pad
      ((spec.r - 1) + (2 * m + 1) + (spec.r - 1)) pad Msmall
  dsimp only
  rw [hXe_eval, hXX_eval, hE_eval]
  have hgs := hω (-(m : ℤ)) (2 * m + 1) X
  refine ⟨hgs.1, ?_⟩
  change u * localVariance ω (-(m : ℤ)) (2 * m + 1) X ≤ (localEnergy spec ω (-(m : ℤ)) (2 * m + 1) X).re
  have hv_nn := localVariance_nonneg ω (-(m : ℤ)) (2 * m + 1) X
  by_cases hv_pos : 0 < localVariance ω (-(m : ℤ)) (2 * m + 1) X
  · have hbdd : BddBelow { v : ℝ | ∃ (a : ℤ) (len : ℕ) (Y : LocalObs spec.d len),
        0 < localVariance ω a len Y ∧ v = (localEnergy spec ω a len Y).re / localVariance ω a len Y } := by
      refine ⟨0, ?_⟩
      rintro v ⟨a, len, Y, hv, rfl⟩
      exact div_nonneg (hω a len Y).2 (le_of_lt hv)
    have hle : bulkGap spec ω ≤
        (localEnergy spec ω (-(m : ℤ)) (2 * m + 1) X).re / localVariance ω (-(m : ℤ)) (2 * m + 1) X :=
      csInf_le hbdd ⟨-(m : ℤ), 2 * m + 1, X, hv_pos, rfl⟩
    have hule := le_trans hu hle
    exact (le_div_iff₀ hv_pos).mp hule
  · have hv0 : localVariance ω (-(m : ℤ)) (2 * m + 1) X = 0 := le_antisymm (not_lt.mp hv_pos) hv_nn
    rw [hv0, mul_zero]
    exact hgs.2

/-! ### Part 4: Finite twisted-ring variational inequality (`ring_marginal_satisfies_eq14`) -/

private theorem hermitian_dotProduct_mulVec' {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (x y : ι → ℂ) :
    star (H *ᵥ x) ⬝ᵥ y = star x ⬝ᵥ (H *ᵥ y) := by
  calc
    star (H *ᵥ x) ⬝ᵥ y = (star x ᵥ* Hᴴ) ⬝ᵥ y := by rw [Matrix.star_mulVec]
    _ = (star x ᵥ* H) ⬝ᵥ y := by rw [hH.eq]
    _ = star x ⬝ᵥ (H *ᵥ y) := (Matrix.dotProduct_mulVec (star x) H y).symm

private theorem hermitian_quadForm_im_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (x : ι → ℂ) :
    (star x ⬝ᵥ (H *ᵥ x)).im = 0 := by
  have hconj : star (star x ⬝ᵥ (H *ᵥ x)) = star x ⬝ᵥ (H *ᵥ x) := by
    calc
      star (star x ⬝ᵥ (H *ᵥ x)) = star (H *ᵥ x) ⬝ᵥ x := by
        simp only [dotProduct, star_sum, star_mul, Pi.star_apply, star_star]
      _ = star x ⬝ᵥ (H *ᵥ x) := hermitian_dotProduct_mulVec' hH x x
  have him := congrArg Complex.im hconj
  simp only [Complex.star_def, Complex.conj_im] at him
  linarith

private theorem quadForm_re_spectral' {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (u : ι → ℂ) :
    (star u ⬝ᵥ (H *ᵥ u)).re =
      ∑ j : ι, hH.eigenvalues j * ‖inner ℂ (hH.eigenvectorBasis j) (WithLp.toLp 2 u)‖ ^ 2 := by
  let uE : EuclideanSpace ℂ ι := WithLp.toLp 2 u
  have hrepr : u = ∑ j : ι, inner ℂ (hH.eigenvectorBasis j) uE • ⇑(hH.eigenvectorBasis j) := by
    ext σ
    have h := congrArg (fun x : EuclideanSpace ℂ ι => x σ) (hH.eigenvectorBasis.sum_repr' uE).symm
    simpa [uE, Finset.sum_apply] using h
  have hHu : H *ᵥ u = ∑ j : ι, (hH.eigenvalues j : ℂ) •
      (inner ℂ (hH.eigenvectorBasis j) uE • ⇑(hH.eigenvectorBasis j)) := by
    conv_lhs => rw [hrepr]
    rw [Matrix.mulVec_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    have h1 := hH.mulVec_eigenvectorBasis j
    rw [Matrix.mulVec_smul, h1, RCLike.real_smul_eq_coe_smul (K := ℂ), smul_comm]; rfl
  rw [hHu, dotProduct_sum, Complex.re_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  have hdot : star u ⬝ᵥ ⇑(hH.eigenvectorBasis j) =
      star (inner ℂ (hH.eigenvectorBasis j) uE) := by
    have h := inner_conj_symm (𝕜 := ℂ) (hH.eigenvectorBasis j) uE
    rw [← h, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    exact (star_star (⇑(hH.eigenvectorBasis j) ⬝ᵥ star u)).symm
  rw [hdot]
  have hmul :
      (hH.eigenvalues j : ℂ) * (inner ℂ (hH.eigenvectorBasis j) uE *
        star (inner ℂ (hH.eigenvectorBasis j) uE)) =
      (hH.eigenvalues j : ℂ) *
        (starRingEnd ℂ (inner ℂ (hH.eigenvectorBasis j) uE) *
          inner ℂ (hH.eigenvectorBasis j) uE) := by
    rw [Complex.star_def]; ring
  rw [hmul, Complex.conj_mul']
  norm_cast

private theorem parseval_dotProduct_re {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (u : ι → ℂ) :
    (star u ⬝ᵥ u).re =
      ∑ j : ι, ‖inner ℂ (hH.eigenvectorBasis j) (WithLp.toLp 2 u)‖ ^ 2 := by
  let uE : EuclideanSpace ℂ ι := WithLp.toLp 2 u
  have hrepr : u = ∑ j : ι, inner ℂ (hH.eigenvectorBasis j) uE • ⇑(hH.eigenvectorBasis j) := by
    ext σ
    have h := congrArg (fun x : EuclideanSpace ℂ ι => x σ) (hH.eigenvectorBasis.sum_repr' uE).symm
    simpa [uE, Finset.sum_apply] using h
  conv_lhs => arg 1; rhs; rw [hrepr]
  rw [dotProduct_sum, Complex.re_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [dotProduct_smul, smul_eq_mul]
  have hdot : star u ⬝ᵥ ⇑(hH.eigenvectorBasis j) =
      star (inner ℂ (hH.eigenvectorBasis j) uE) := by
    have h := inner_conj_symm (𝕜 := ℂ) (hH.eigenvectorBasis j) uE
    rw [← h, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    exact (star_star (⇑(hH.eigenvectorBasis j) ⬝ᵥ star u)).symm
  rw [hdot, mul_comm, Complex.star_def, Complex.conj_mul']
  norm_cast

/-- Embed an observable `A` on `len` sites into an `n`-site ring starting at offset `off`
(`off + len ≤ n`, no wrap-around). -/
def embedRingWindow {d len n : ℕ} (off : ℕ) (hbound : off + len ≤ n)
    (A : LocalObs d len) : LocalObs d n :=
  fun σ τ =>
    if ∀ k : Fin n, (k.val < off ∨ off + len ≤ k.val) → σ k = τ k then
      A (fun j => σ ⟨off + j.val, Nat.lt_of_lt_of_le (Nat.add_lt_add_left j.isLt off) hbound⟩)
        (fun j => τ ⟨off + j.val, Nat.lt_of_lt_of_le (Nat.add_lt_add_left j.isLt off) hbound⟩)
    else 0

theorem embedRingWindow_conjTranspose {d len n : ℕ} (off : ℕ) (hbound : off + len ≤ n)
    (A : LocalObs d len) :
    (embedRingWindow off hbound A)ᴴ = embedRingWindow off hbound Aᴴ := by
  ext σ τ
  simp only [Matrix.conjTranspose_apply, embedRingWindow]
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (fun k hk => (h1 k hk).symm) h2
  · exact absurd (fun k hk => (h2 k hk).symm) h1
  · exact star_zero ℂ

theorem embedRingWindow_mul {d len n : ℕ} (off : ℕ) (hbound : off + len ≤ n)
    (A B : LocalObs d len) :
    embedRingWindow off hbound (A * B) =
      embedRingWindow off hbound A * embedRingWindow off hbound B := by
  ext σ τ
  rw [Matrix.mul_apply]
  dsimp only [embedRingWindow]
  by_cases hστ : ∀ k : Fin n, (k.val < off ∨ off + len ≤ k.val) → σ k = τ k
  · rw [if_pos hστ, Matrix.mul_apply]
    let S := Finset.univ.filter (fun ρ : Fin n → Fin d =>
      ∀ k : Fin n, (k.val < off ∨ off + len ≤ k.val) → σ k = ρ k)
    have hfilt :
        ∑ ρ : Fin n → Fin d,
          (if ∀ k : Fin n, (k.val < off ∨ off + len ≤ k.val) → σ k = ρ k then
            A (fun j => σ ⟨off + j.val, by omega⟩) (fun j => ρ ⟨off + j.val, by omega⟩)
          else 0) *
          (if ∀ k : Fin n, (k.val < off ∨ off + len ≤ k.val) → ρ k = τ k then
            B (fun j => ρ ⟨off + j.val, by omega⟩) (fun j => τ ⟨off + j.val, by omega⟩)
          else 0) =
        ∑ ρ ∈ S,
          A (fun j => σ ⟨off + j.val, by omega⟩) (fun j => ρ ⟨off + j.val, by omega⟩) *
          B (fun j => ρ ⟨off + j.val, by omega⟩) (fun j => τ ⟨off + j.val, by omega⟩) := by
      rw [← Finset.sum_subset (Finset.subset_univ S)]
      · refine Finset.sum_congr rfl (fun ρ hρ => ?_)
        have h1 := (Finset.mem_filter.mp hρ).2
        have h2 : ∀ k : Fin n, (k.val < off ∨ off + len ≤ k.val) → ρ k = τ k :=
          fun k hk => (h1 k hk).symm.trans (hστ k hk)
        rw [if_pos h1, if_pos h2]
      · intro ρ _ hρ
        have hnot : ¬ ∀ k : Fin n, (k.val < off ∨ off + len ≤ k.val) → σ k = ρ k :=
          fun h => hρ (Finset.mem_filter.mpr ⟨Finset.mem_univ ρ, h⟩)
        rw [if_neg hnot, zero_mul]
    rw [hfilt]
    symm
    refine Finset.sum_bij (fun ρ _ => fun j : Fin len => ρ ⟨off + j.val, by omega⟩)
      (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ => rfl)
    · intro ρ₁ hρ₁ ρ₂ hρ₂ heq
      have h1 := (Finset.mem_filter.mp hρ₁).2
      have h2 := (Finset.mem_filter.mp hρ₂).2
      funext k
      by_cases hk : k.val < off ∨ off + len ≤ k.val
      · exact (h1 k hk).symm.trans (h2 k hk)
      · have hlo : off ≤ k.val := by omega
        have hhi : k.val < off + len := by omega
        have hj := congrFun heq ⟨k.val - off, by omega⟩
        have hidx : (⟨off + (k.val - off), by have := k.isLt; omega⟩ : Fin n) = k :=
          Fin.ext (Nat.add_sub_of_le hlo)
        simpa [hidx] using hj
    · intro c _
      let ρ : Fin n → Fin d := fun k =>
        if hk : off ≤ k.val ∧ k.val < off + len then c ⟨k.val - off, by omega⟩ else σ k
      refine ⟨ρ, Finset.mem_filter.mpr ⟨Finset.mem_univ ρ, fun k hk => ?_⟩, ?_⟩
      · have hnot : ¬ (off ≤ k.val ∧ k.val < off + len) := by omega
        simp [ρ, hnot]
      · ext j
        have hcond : off ≤ off + j.val ∧ off + j.val < off + len :=
          ⟨Nat.le_add_right _ _, Nat.add_lt_add_left j.isLt off⟩
        simp [ρ, hcond]
  · rw [if_neg hστ]
    symm
    refine Finset.sum_eq_zero (fun ρ _ => ?_)
    by_cases h1 : ∀ k : Fin n, (k.val < off ∨ off + len ≤ k.val) → σ k = ρ k
    · have h2 : ¬ ∀ k : Fin n, (k.val < off ∨ off + len ≤ k.val) → ρ k = τ k :=
        fun h => hστ (fun k hk => (h1 k hk).trans (h k hk))
      rw [if_neg h2, mul_zero]
    · rw [if_neg h1, zero_mul]

theorem embedRingWindow_sub {d len n : ℕ} (off : ℕ) (hbound : off + len ≤ n)
    (A B : LocalObs d len) :
    embedRingWindow off hbound (A - B) =
      embedRingWindow off hbound A - embedRingWindow off hbound B := by
  ext σ τ; simp [embedRingWindow]; split_ifs <;> simp

theorem embedRingWindow_sum {d len n : ℕ} (off : ℕ) (hbound : off + len ≤ n)
    {ι : Type*} (s : Finset ι) (f : ι → LocalObs d len) :
    embedRingWindow off hbound (∑ i ∈ s, f i) =
      ∑ i ∈ s, embedRingWindow off hbound (f i) := by
  ext σ τ; simp only [embedRingWindow, Matrix.sum_apply]; split_ifs <;> simp

/-- Reduced density matrix of a unit vector `v` on an `n`-site ring onto the `len`-site
window `[off, off + len)`. -/
-- `vectorRingMarginal` is defined in `Defs/ExternalInputs.lean`.

theorem vectorRingMarginal_isDensityMatrix {d len n : ℕ} (off : ℕ) (hbound : off + len ≤ n)
    {v : (Fin n → Fin d) → ℂ} (hv : star v ⬝ᵥ v = 1) :
    IsDensityMatrix (vectorRingMarginal off hbound v) := by
  let lift (env : { k : Fin n // k.val < off ∨ off + len ≤ k.val } → Fin d)
      (c : Fin len → Fin d) : Fin n → Fin d := fun k =>
    if hk : off ≤ k.val ∧ k.val < off + len then c ⟨k.val - off, by omega⟩
    else env ⟨k, by omega⟩
  constructor
  · rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun w => ?_⟩
    · ext σ τ
      simp only [Matrix.conjTranspose_apply, vectorRingMarginal, star_sum, star_mul, star_star]
    · have hexp : star w ⬝ᵥ (vectorRingMarginal off hbound v *ᵥ w) =
          ∑ env : { k : Fin n // k.val < off ∨ off + len ≤ k.val } → Fin d,
            star (∑ τ, star (v (lift env τ)) * w τ) * (∑ σ, star (v (lift env σ)) * w σ) := by
        simp only [dotProduct, Matrix.mulVec, vectorRingMarginal, Pi.star_apply,
          Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        conv_lhs =>
          arg 2; ext τ
          rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun env _ => ?_)
        symm
        simp only [star_sum, star_mul, star_star, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun σ _ => Finset.sum_congr rfl (fun τ _ => by dsimp only [lift]; ring))
      rw [hexp]
      have hreal : (∑ env : { k : Fin n // k.val < off ∨ off + len ≤ k.val } → Fin d,
            star (∑ τ, star (v (lift env τ)) * w τ) * (∑ σ, star (v (lift env σ)) * w σ)) =
          ((∑ env : { k : Fin n // k.val < off ∨ off + len ≤ k.val } → Fin d,
            ‖∑ σ, star (v (lift env σ)) * w σ‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.ofReal_sum]
        refine Finset.sum_congr rfl (fun env _ => ?_)
        rw [Complex.star_def, Complex.conj_mul']; norm_cast
      rw [hreal, Complex.le_def]
      simp only [Complex.ofReal_re, Complex.ofReal_im]
      exact ⟨Finset.sum_nonneg (fun _ _ => sq_nonneg _), rfl⟩
  · -- Trace equals `∑ ρ, v ρ * star (v ρ) = star v ⬝ᵥ v = 1`.
    unfold Matrix.trace Matrix.diag vectorRingMarginal
    rw [← hv]
    simp only [dotProduct, Pi.star_apply]
    rw [← Fintype.sum_prod_type']
    refine Finset.sum_bij (fun p _ => lift p.2 p.1) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
    · intro p₁ _ p₂ _ heq
      apply Prod.ext
      · funext k
        have h := congrFun heq ⟨off + k.val, by omega⟩
        have hcond : off ≤ off + k.val ∧ off + k.val < off + len :=
          ⟨Nat.le_add_right _ _, Nat.add_lt_add_left k.isLt off⟩
        simpa [lift, hcond] using h
      · funext k
        have h := congrFun heq k.val
        have hnot : ¬ (off ≤ k.val.val ∧ k.val.val < off + len) := by have := k.property; omega
        simpa [lift, hnot] using h
    · intro ρ _
      refine ⟨(fun j => ρ ⟨off + j.val, by omega⟩, fun k => ρ k.val), Finset.mem_univ _, ?_⟩
      funext k
      dsimp only [lift]
      split_ifs with hk
      · congr 1; apply Fin.ext; exact Nat.add_sub_of_le hk.1
      · rfl
    · intro p _; exact mul_comm _ _

theorem densityEval_vectorRingMarginal {d len n : ℕ} (off : ℕ) (hbound : off + len ≤ n)
    (v : (Fin n → Fin d) → ℂ) (A : LocalObs d len) :
    densityEval (vectorRingMarginal off hbound v) A =
      star v ⬝ᵥ (embedRingWindow off hbound A *ᵥ v) := by
  let lift (env : { k : Fin n // k.val < off ∨ off + len ≤ k.val } → Fin d)
      (c : Fin len → Fin d) : Fin n → Fin d := fun k =>
    if hk : off ≤ k.val ∧ k.val < off + len then c ⟨k.val - off, by omega⟩
    else env ⟨k, by omega⟩
  let e : (Fin len → Fin d) × ({ k : Fin n // k.val < off ∨ off + len ≤ k.val } → Fin d) ≃
      (Fin n → Fin d) :=
    { toFun := fun p => lift p.2 p.1
      invFun := fun ρ => (fun j => ρ ⟨off + j.val, by omega⟩, fun k => ρ k.val)
      left_inv := fun ⟨c, env⟩ => by
        apply Prod.ext
        · funext k
          have hcond : off ≤ off + k.val ∧ off + k.val < off + len :=
            ⟨Nat.le_add_right _ _, Nat.add_lt_add_left k.isLt off⟩
          simp [lift, hcond]
        · funext k
          have hnot : ¬ (off ≤ k.val.val ∧ k.val.val < off + len) := by have := k.property; omega
          simp [lift, hnot]
      right_inv := fun ρ => by
        funext k; dsimp only [lift]; split_ifs with hk
        · congr 1; apply Fin.ext; exact Nat.add_sub_of_le hk.1
        · rfl }
  unfold densityEval Matrix.trace Matrix.diag
  simp only [Matrix.mul_apply, vectorRingMarginal, dotProduct, Matrix.mulVec, Pi.star_apply,
    Finset.mul_sum, Finset.sum_mul]
  symm
  conv_lhs =>
    rw [← e.sum_comp]
    arg 2; ext p₁
    rw [← e.sum_comp]
  rw [Fintype.sum_prod_type]
  conv_lhs =>
    arg 2; ext σ₁
    arg 2; ext env₁
    rw [Fintype.sum_prod_type]
  -- For fixed `σ₁, env₁, σ₂`: the inner sum over `env₂` picks out ONLY `env₂ = env₁`!
  have hinner : ∀ σ₁ env₁ σ₂,
      ∑ env₂ : { k : Fin n // k.val < off ∨ off + len ≤ k.val } → Fin d,
        star (v (e (σ₁, env₁))) * (embedRingWindow off hbound A (e (σ₁, env₁)) (e (σ₂, env₂)) *
          v (e (σ₂, env₂))) =
      star (v (lift env₁ σ₁)) * (A σ₁ σ₂ * v (lift env₁ σ₂)) := by
    intro σ₁ env₁ σ₂
    rw [Finset.sum_eq_single env₁]
    · have hcond : ∀ k : Fin n, (k.val < off ∨ off + len ≤ k.val) →
          e (σ₁, env₁) k = e (σ₂, env₁) k := by
        intro k hk
        have hnot : ¬ (off ≤ k.val ∧ k.val < off + len) := by omega
        simp [e, lift, hnot]
      have hA : embedRingWindow off hbound A (e (σ₁, env₁)) (e (σ₂, env₁)) = A σ₁ σ₂ := by
        unfold embedRingWindow
        rw [if_pos hcond]
        congr 1 <;> (ext j; have hc : off ≤ off + j.val ∧ off + j.val < off + len :=
          ⟨Nat.le_add_right _ _, Nat.add_lt_add_left j.isLt off⟩; simp [e, lift, hc])
      rw [hA]; rfl
    · intro env₂ _ hne
      have hnot : ¬ ∀ k : Fin n, (k.val < off ∨ off + len ≤ k.val) →
          e (σ₁, env₁) k = e (σ₂, env₂) k := by
        intro hall
        apply hne; funext k
        have hk := hall k.val k.property
        have hnf : ¬ (off ≤ k.val.val ∧ k.val.val < off + len) := by have := k.property; omega
        simpa [e, lift, hnf] using hk.symm
      simp [embedRingWindow, hnot]
    · intro h; exact absurd (Finset.mem_univ env₁) h
  conv_lhs =>
    arg 2; ext σ₁
    arg 2; ext env₁
    arg 2; ext σ₂
    rw [hinner]
  rw [Finset.sum_comm]
  conv_lhs =>
    arg 2; ext env₁
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun σ₂ _ => ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun σ₁ _ => ?_)
  refine Finset.sum_congr rfl (fun env₁ _ => by ring)

/-- Disjoint-support commutation on an `n`-site ring: an `r`-site ring term `embedOnRing hn0 x T`
whose sites are disjoint from `[lo, hi)` commutes with any operator supported inside `[lo, hi)`. -/
private theorem embedOnRing_comm_of_disjoint {d r n : ℕ} (hn0 : 0 < n) (x : Fin n)
    (T : LocalObs d r) (lo hi : ℕ) (hhi : hi ≤ n)
    (B : LocalObs d n)
    (hB_supp : ∀ σ τ : Fin n → Fin d,
      (¬ ∀ k : Fin n, (k.val < lo ∨ hi ≤ k.val) → σ k = τ k) → B σ τ = 0)
    (hB_indep : ∀ σ₁ τ₁ σ₂ τ₂ : Fin n → Fin d,
      (∀ k : Fin n, lo ≤ k.val → k.val < hi → σ₁ k = σ₂ k ∧ τ₁ k = τ₂ k) →
      (∀ k : Fin n, (k.val < lo ∨ hi ≤ k.val) → σ₁ k = τ₁ k) →
      (∀ k : Fin n, (k.val < lo ∨ hi ≤ k.val) → σ₂ k = τ₂ k) →
      B σ₁ τ₁ = B σ₂ τ₂)
    (hdisj : ∀ j : Fin r, (ringSite n hn0 x j.val).val < lo ∨ hi ≤ (ringSite n hn0 x j.val).val) :
    embedOnRing hn0 x T * B = B * embedOnRing hn0 x T := by
  ext σ τ
  simp only [Matrix.mul_apply]
  -- Both sides vanish unless `σ k = τ k` outside `(supp T) ∪ [lo, hi)`.
  let inT (k : Fin n) : Prop := ∃ j : Fin r, ringSite n hn0 x j.val = k
  let inB (k : Fin n) : Prop := lo ≤ k.val ∧ k.val < hi
  have hdisj' : ∀ k : Fin n, inT k → ¬ inB k := by
    rintro k ⟨j, rfl⟩ ⟨h1, h2⟩
    rcases hdisj j with h | h <;> omega
  by_cases hout : ∀ k : Fin n, ¬ inT k → ¬ inB k → σ k = τ k
  · -- Construct the unique intermediate configuration `ρ₁` (for `T * B`: agrees with `τ` on `inT`, `σ` on `inB` and outside)
    -- and `ρ₂` (for `B * T`: agrees with `τ` on `inB`, `σ` on `inT` and outside).
    let ρ₁ : Fin n → Fin d := fun k => if lo ≤ k.val ∧ k.val < hi then σ k else τ k
    let ρ₂ : Fin n → Fin d := fun k => if lo ≤ k.val ∧ k.val < hi then τ k else σ k
    have hLHS : ∑ ρ : Fin n → Fin d, embedOnRing hn0 x T σ ρ * B ρ τ =
        embedOnRing hn0 x T σ ρ₁ * B ρ₁ τ := by
      refine Finset.sum_eq_single ρ₁ ?_ (fun h => absurd (Finset.mem_univ ρ₁) h)
      intro ρ _ hne
      by_cases hT : ∀ k : Fin n, (∀ j : Fin r, ringSite n hn0 x j.val ≠ k) → σ k = ρ k
      · by_cases hB : ∀ k : Fin n, (k.val < lo ∨ hi ≤ k.val) → ρ k = τ k
        · exfalso; apply hne; funext k
          by_cases hk : lo ≤ k.val ∧ k.val < hi
          · have hnotT : ∀ j : Fin r, ringSite n hn0 x j.val ≠ k :=
              fun j heq => hdisj' k ⟨j, heq⟩ hk
            dsimp only [ρ₁]; rw [if_pos hk]
            exact (hT k hnotT).symm
          · dsimp only [ρ₁]; rw [if_neg hk]
            exact hB k (by omega)
        · rw [hB_supp ρ τ hB, mul_zero]
      · simp [embedOnRing, hT]
    have hRHS : ∑ ρ : Fin n → Fin d, B σ ρ * embedOnRing hn0 x T ρ τ =
        B σ ρ₂ * embedOnRing hn0 x T ρ₂ τ := by
      refine Finset.sum_eq_single ρ₂ ?_ (fun h => absurd (Finset.mem_univ ρ₂) h)
      intro ρ _ hne
      by_cases hB : ∀ k : Fin n, (k.val < lo ∨ hi ≤ k.val) → σ k = ρ k
      · by_cases hT : ∀ k : Fin n, (∀ j : Fin r, ringSite n hn0 x j.val ≠ k) → ρ k = τ k
        · exfalso; apply hne; funext k
          by_cases hk : lo ≤ k.val ∧ k.val < hi
          · have hnotT : ∀ j : Fin r, ringSite n hn0 x j.val ≠ k :=
              fun j heq => hdisj' k ⟨j, heq⟩ hk
            dsimp only [ρ₂]; rw [if_pos hk]
            exact hT k hnotT
          · dsimp only [ρ₂]; rw [if_neg hk]
            exact (hB k (by omega)).symm
        · simp [embedOnRing, hT]
      · rw [hB_supp σ ρ hB, zero_mul]
    rw [hLHS, hRHS, mul_comm]
    congr 1
    · exact hB_indep ρ₁ τ σ ρ₂
        (fun k h1 h2 => ⟨by dsimp only [ρ₁]; rw [if_pos ⟨h1, h2⟩], by dsimp only [ρ₂]; rw [if_pos ⟨h1, h2⟩]⟩)
        (fun k hk => by dsimp only [ρ₁]; rw [if_neg (by omega)])
        (fun k hk => by dsimp only [ρ₂]; rw [if_neg (by omega)])
    · have hT1 : ∀ k : Fin n, (∀ j : Fin r, ringSite n hn0 x j.val ≠ k) → σ k = ρ₁ k := by
        intro k hnotT
        dsimp only [ρ₁]
        split_ifs with hk
        · rfl
        · exact hout k (fun ⟨j, hj⟩ => hnotT j hj) hk
      have hT2 : ∀ k : Fin n, (∀ j : Fin r, ringSite n hn0 x j.val ≠ k) → ρ₂ k = τ k := by
        intro k hnotT
        dsimp only [ρ₂]
        split_ifs with hk
        · rfl
        · exact hout k (fun ⟨j, hj⟩ => hnotT j hj) hk
      unfold embedOnRing
      rw [if_pos hT1, if_pos hT2]
      congr 1
      · funext j
        have hnotB : ¬ (lo ≤ (ringSite n hn0 x j.val).val ∧ (ringSite n hn0 x j.val).val < hi) :=
          hdisj' _ ⟨j, rfl⟩
        dsimp only [ρ₂]; rw [if_neg hnotB]
      · funext j
        have hnotB : ¬ (lo ≤ (ringSite n hn0 x j.val).val ∧ (ringSite n hn0 x j.val).val < hi) :=
          hdisj' _ ⟨j, rfl⟩
        dsimp only [ρ₁]; rw [if_neg hnotB]
  · push Not at hout
    obtain ⟨k₀, hnotT, hnotB, hne⟩ := hout
    have hL0 : ∑ ρ : Fin n → Fin d, embedOnRing hn0 x T σ ρ * B ρ τ = 0 := by
      refine Finset.sum_eq_zero (fun ρ _ => ?_)
      by_cases hT : ∀ k : Fin n, (∀ j : Fin r, ringSite n hn0 x j.val ≠ k) → σ k = ρ k
      · have hB : ¬ ∀ k : Fin n, (k.val < lo ∨ hi ≤ k.val) → ρ k = τ k := by
          intro h
          have h1 := hT k₀ (fun j hj => hnotT ⟨j, hj⟩)
          have h2 := h k₀ (by dsimp only [inB] at hnotB; omega)
          exact hne (h1.trans h2)
        rw [hB_supp ρ τ hB, mul_zero]
      · simp [embedOnRing, hT]
    have hR0 : ∑ ρ : Fin n → Fin d, B σ ρ * embedOnRing hn0 x T ρ τ = 0 := by
      refine Finset.sum_eq_zero (fun ρ _ => ?_)
      by_cases hB : ∀ k : Fin n, (k.val < lo ∨ hi ≤ k.val) → σ k = ρ k
      · have hT : ¬ ∀ k : Fin n, (∀ j : Fin r, ringSite n hn0 x j.val ≠ k) → ρ k = τ k := by
          intro h
          have h1 := hB k₀ (by dsimp only [inB] at hnotB; omega)
          have h2 := h k₀ (fun j hj => hnotT ⟨j, hj⟩)
          exact hne (h1.trans h2)
        simp [embedOnRing, hT]
      · rw [hB_supp σ ρ hB, zero_mul]
    rw [hL0, hR0]

/-- **Finite twisted-ring variational inequality with explicit ground-eigenvector witness:**
For any `spec`, `m ≥ spec.r`, `n` with `m + (2 * m + 1) + m + 2 * spec.r ≤ n`
(satisfied whenever `16 * (m + 1) ^ 2 ≤ n`), any twist `g : OnSiteSymmetry spec`, and any
`u ≤ ringGap spec n hn g`, there exists a unit ground eigenvector `v₀` of `H_{n,g}` whose
actual reduced density matrix `vectorRingMarginal spec.r _ v₀` on `[spec.r, spec.r + 4*m]`
satisfies `IsDensityMatrix` and `SatisfiesEq14 spec.d spec.r m spec.hr hrm spec.p _ u`. -/
theorem ring_marginal_satisfies_eq14_witness (spec : SpinChainSpec)
    (m : ℕ) (hrm : spec.r ≤ m) (n : ℕ) (hn : 1 ≤ n)
    (hsize : m + (2 * m + 1) + m + 2 * spec.r ≤ n)
    (g : OnSiteSymmetry spec) (u : ℝ) (hu : u ≤ ringGap spec n hn g) :
    ∃ v₀ : (Fin n → Fin spec.d) → ℂ,
      star v₀ ⬝ᵥ v₀ = 1 ∧
      ringHamiltonian spec n (Nat.lt_of_lt_of_le Nat.zero_lt_one hn) g *ᵥ v₀ =
        (ringGroundEnergy spec n hn g : ℂ) • v₀ ∧
      IsDensityMatrix (vectorRingMarginal spec.r (by omega : spec.r + (m + (2 * m + 1) + m) ≤ n) v₀) ∧
      SatisfiesEq14 spec.d spec.r m spec.hr hrm spec.p
        (vectorRingMarginal spec.r (by omega : spec.r + (m + (2 * m + 1) + m) ≤ n) v₀) u := by
  have hn0 : 0 < n := Nat.lt_of_lt_of_le Nat.zero_lt_one hn
  have hboundI : spec.r + (m + (2 * m + 1) + m) ≤ n := by omega
  let H := ringHamiltonian spec n hn0 g
  have hH : H.IsHermitian := ringHamiltonian_isHermitian spec n hn0 g
  let ι := Fin n → Fin spec.d
  have hcard2 : 2 ≤ Fintype.card ι := two_le_card_ringConfig spec n hn
  have h1lt : Fintype.card ι - 1 < Fintype.card ι := by omega
  have h2lt : Fintype.card ι - 2 < Fintype.card ι := by omega
  let e : ι ≃ Fin (Fintype.card ι) := (Fintype.equivOfCardEq (Fintype.card_fin _)).symm
  let i₀ : ι := e.symm ⟨Fintype.card ι - 1, h1lt⟩
  let v₀ : ι → ℂ := ⇑(hH.eigenvectorBasis i₀)
  have hv₀_eig : H *ᵥ v₀ = (ringGroundEnergy spec n hn g : ℂ) • v₀ := by
    have hmul := hH.mulVec_eigenvectorBasis i₀
    have hval : hH.eigenvalues i₀ = ringGroundEnergy spec n hn g := by
      unfold ringGroundEnergy
      change hH.eigenvalues₀ (e i₀) = _
      have hei : e i₀ = ⟨Fintype.card ι - 1, h1lt⟩ := by simp [i₀]
      rw [hei]
    rw [hval] at hmul
    simpa [v₀, RCLike.real_smul_eq_coe_smul] using hmul
  have hv₀_unit : star v₀ ⬝ᵥ v₀ = 1 := by
    have hnorm := hH.eigenvectorBasis.orthonormal.1 i₀
    have h1 := EuclideanSpace.inner_eq_star_dotProduct (hH.eigenvectorBasis i₀) (hH.eigenvectorBasis i₀)
    have h2 : inner ℂ (hH.eigenvectorBasis i₀) (hH.eigenvectorBasis i₀) = (1 : ℂ) := by
      rw [inner_self_eq_norm_sq_to_K, hnorm]; simp
    rw [h2, dotProduct_comm] at h1
    exact h1.symm
  let α := vectorRingMarginal spec.r hboundI v₀
  refine ⟨v₀, hv₀_unit, hv₀_eig, vectorRingMarginal_isDensityMatrix spec.r hboundI hv₀_unit, ?_⟩
  intro X
  set Xe := shiftEmbed m (2 * m + 1) m X
  set XR : LocalObs spec.d n := embedRingWindow spec.r hboundI Xe
  -- Key commutator identity: `H * XR - XR * H = embedRingWindow spec.r hboundI (commOnI ... spec.p X)`.
  have hcomm : H * XR - XR * H =
      embedRingWindow spec.r hboundI (commOnI spec.d spec.r m spec.hr hrm spec.p X) := by
    dsimp only [H, ringHamiltonian, commOnI, meetingHamOnI]
    rw [embedRingWindow_sub, embedRingWindow_mul, embedRingWindow_mul, embedRingWindow_sum]
    rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib,
      Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    let loJ : ℕ := spec.r + m
    let hiJ : ℕ := spec.r + m + (2 * m + 1)
    let active : Finset (Fin n) :=
      (Finset.univ : Finset (Fin (2 * m + spec.r))).map
        ⟨fun j => ⟨spec.r + (m - (spec.r - 1) + j.val), by have := j.isLt; have := spec.hr; omega⟩,
         fun j₁ j₂ h => Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega)⟩
    -- All terms outside `active` commute with `XR`!
    have hzero_out : ∀ x : Fin n, x ∉ active →
        embedOnRing hn0 x (twistTerm spec n x g) * XR -
        XR * embedOnRing hn0 x (twistTerm spec n x g) = 0 := by
      intro x hx
      refine sub_eq_zero.mpr (embedOnRing_comm_of_disjoint hn0 x _ loJ hiJ (by omega) XR ?_ ?_ ?_)
      · intro σ τ hnot
        unfold XR embedRingWindow Xe shiftEmbed
        by_cases hI : ∀ k : Fin n, (k.val < spec.r ∨ spec.r + (m + (2 * m + 1) + m) ≤ k.val) → σ k = τ k
        · rw [if_pos hI]
          have hJ : ¬ ∀ k : Fin (m + (2 * m + 1) + m),
              (k.val < m ∨ m + (2 * m + 1) ≤ k.val) →
              σ ⟨spec.r + k.val, by have := k.isLt; omega⟩ = τ ⟨spec.r + k.val, by have := k.isLt; omega⟩ := by
            intro hJ; apply hnot; intro k hk
            have hklt := k.isLt
            by_cases hmid : spec.r ≤ k.val ∧ k.val < spec.r + (m + (2 * m + 1) + m)
            · have h2 := hJ ⟨k.val - spec.r, by omega⟩ (by dsimp only [loJ, hiJ] at hk ⊢; omega)
              have hidx : (⟨spec.r + (k.val - spec.r), by rw [Nat.add_sub_of_le hmid.1]; exact hklt⟩ : Fin n) = k :=
                Fin.ext (Nat.add_sub_of_le hmid.1)
              simpa [hidx] using h2
            · exact hI k (by omega)
          rw [if_neg hJ]
        · rw [if_neg hI]
      · intro σ₁ τ₁ σ₂ τ₂ hJ h1 h2
        have hI1 : ∀ k : Fin n, (k.val < spec.r ∨ spec.r + (m + (2 * m + 1) + m) ≤ k.val) → σ₁ k = τ₁ k :=
          fun k hk => h1 k (by dsimp only [loJ, hiJ]; omega)
        have hI2 : ∀ k : Fin n, (k.val < spec.r ∨ spec.r + (m + (2 * m + 1) + m) ≤ k.val) → σ₂ k = τ₂ k :=
          fun k hk => h2 k (by dsimp only [loJ, hiJ]; omega)
        have hS1 : ∀ k : Fin (m + (2 * m + 1) + m),
            (k.val < m ∨ m + (2 * m + 1) ≤ k.val) →
            σ₁ ⟨spec.r + k.val, by have := k.isLt; omega⟩ = τ₁ ⟨spec.r + k.val, by have := k.isLt; omega⟩ :=
          fun k hk => h1 ⟨spec.r + k.val, by have := k.isLt; omega⟩ (by dsimp only [loJ, hiJ]; omega)
        have hS2 : ∀ k : Fin (m + (2 * m + 1) + m),
            (k.val < m ∨ m + (2 * m + 1) ≤ k.val) →
            σ₂ ⟨spec.r + k.val, by have := k.isLt; omega⟩ = τ₂ ⟨spec.r + k.val, by have := k.isLt; omega⟩ :=
          fun k hk => h2 ⟨spec.r + k.val, by have := k.isLt; omega⟩ (by dsimp only [loJ, hiJ]; omega)
        unfold XR embedRingWindow Xe shiftEmbed
        rw [if_pos hI1, if_pos hI2, if_pos hS1, if_pos hS2]
        congr 1
        · funext j; exact (hJ ⟨spec.r + (m + j.val), by have := j.isLt; omega⟩ (by dsimp only [loJ]; omega)
            (by dsimp only [hiJ]; have := j.isLt; omega)).1
        · funext j; exact (hJ ⟨spec.r + (m + j.val), by have := j.isLt; omega⟩ (by dsimp only [loJ]; omega)
            (by dsimp only [hiJ]; have := j.isLt; omega)).2
      · intro j
        by_contra hmem
        push Not at hmem
        have hj := j.isLt
        have hxlt := x.isLt
        have hnowrap : x.val + j.val < n := by
          by_contra hge
          push Not at hge
          have hmod : (x.val + j.val) % n = x.val + j.val - n :=
            (Nat.mod_eq_sub_mod hge).trans (Nat.mod_eq_of_lt (by omega))
          simp only [ringSite, hmod] at hmem
          dsimp only [loJ] at hmem
          omega
        have hmod : (x.val + j.val) % n = x.val + j.val := Nat.mod_eq_of_lt hnowrap
        simp only [ringSite, hmod] at hmem
        dsimp only [loJ, hiJ] at hmem
        have hr := spec.hr
        apply hx
        rw [Finset.mem_map]
        refine ⟨⟨x.val - (spec.r + (m - (spec.r - 1))), by omega⟩, Finset.mem_univ _, ?_⟩
        apply Fin.ext
        change spec.r + (m - (spec.r - 1) + (x.val - (spec.r + (m - (spec.r - 1))))) = x.val
        omega
    rw [← Finset.sum_subset (Finset.subset_univ active) (fun x _ hx => hzero_out x hx)]
    rw [Finset.sum_map]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    -- Show `embedOnRing hn0 x_j (twistTerm ... x_j g) = embedRingWindow spec.r hboundI (embedSubinterval ... spec.p)`!
    let xj : Fin n := ⟨spec.r + (m - (spec.r - 1) + j.val), by have := j.isLt; have := spec.hr; omega⟩
    have hterm : embedOnRing hn0 xj (twistTerm spec n xj g) =
        embedRingWindow spec.r hboundI (embedSubinterval (m - (spec.r - 1) + j.val) (commOnI_bound spec.hr hrm j) spec.p) := by
      have htwist1 : twistUnitary spec.r n xj g.U = 1 := by
        ext σ τ
        unfold twistUnitary
        have hlt : ∀ k : Fin spec.r, ¬ (n ≤ xj.val + k.val) := by
          intro k; have := k.isLt; have := j.isLt; have := spec.hr; dsimp only [xj]; omega
        simp only [hlt, ↓reduceIte]
        by_cases hστ : σ = τ
        · subst hστ; simp
        · rw [Matrix.one_apply_ne hστ]
          obtain ⟨k, hk⟩ := Function.ne_iff.mp hστ
          exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hk])
      have htw : twistTerm spec n xj g = spec.p := by
        unfold twistTerm; rw [htwist1]; simp
      rw [htw]
      ext σ τ
      unfold embedOnRing embedRingWindow embedSubinterval
      have hj := j.isLt
      have hr := spec.hr
      have hsite : ∀ k : Fin spec.r, ringSite n hn0 xj k.val =
          ⟨spec.r + (m - (spec.r - 1) + j.val + k.val), by have := k.isLt; omega⟩ := by
        intro k
        apply Fin.ext
        dsimp only [ringSite, xj]
        have hlt : spec.r + (m - (spec.r - 1) + j.val) + k.val < n := by have := k.isLt; omega
        rw [Nat.mod_eq_of_lt hlt]; omega
      have hcond :
          (∀ k : Fin n, (∀ l : Fin spec.r, ringSite n hn0 xj l.val ≠ k) → σ k = τ k) ↔
          ((∀ k : Fin n, (k.val < spec.r ∨ spec.r + (m + (2 * m + 1) + m) ≤ k.val) → σ k = τ k) ∧
           (∀ k : Fin (m + (2 * m + 1) + m),
             (k.val < m - (spec.r - 1) + j.val ∨ m - (spec.r - 1) + j.val + spec.r ≤ k.val) →
             σ ⟨spec.r + k.val, by have := k.isLt; omega⟩ = τ ⟨spec.r + k.val, by have := k.isLt; omega⟩)) := by
        constructor
        · intro h
          refine ⟨fun k hk => h k (fun l heq => by rw [hsite l] at heq; have := congrArg Fin.val heq; dsimp only at this; have := l.isLt; omega),
            fun k hk => h ⟨spec.r + k.val, by have := k.isLt; omega⟩
              (fun l heq => by rw [hsite l] at heq; have := congrArg Fin.val heq; dsimp only at this; have := l.isLt; omega)⟩
        · rintro ⟨h1, h2⟩ k hk
          have hklt := k.isLt
          by_cases hmid : spec.r ≤ k.val ∧ k.val < spec.r + (m + (2 * m + 1) + m)
          · have hnot : k.val - spec.r < m - (spec.r - 1) + j.val ∨
                m - (spec.r - 1) + j.val + spec.r ≤ k.val - spec.r := by
              by_contra hcontr
              push Not at hcontr
              have hl := hk ⟨k.val - (spec.r + (m - (spec.r - 1) + j.val)), by omega⟩
              apply hl
              rw [hsite]
              apply Fin.ext; dsimp only; omega
            have h2' := h2 ⟨k.val - spec.r, by omega⟩ hnot
            have hidx : (⟨spec.r + (k.val - spec.r), by rw [Nat.add_sub_of_le hmid.1]; exact hklt⟩ : Fin n) = k :=
              Fin.ext (Nat.add_sub_of_le hmid.1)
            simpa [hidx] using h2'
          · exact h1 k (by omega)
      by_cases hL : ∀ k : Fin n, (∀ l : Fin spec.r, ringSite n hn0 xj l.val ≠ k) → σ k = τ k
      · obtain ⟨h1, h2⟩ := hcond.mp hL
        rw [if_pos hL, if_pos h1, if_pos h2]
        congr 1 <;> (ext l; rw [hsite l])
      · rw [if_neg hL]
        by_cases h1 : ∀ k : Fin n, (k.val < spec.r ∨ spec.r + (m + (2 * m + 1) + m) ≤ k.val) → σ k = τ k
        · have h2 : ¬ ∀ k : Fin (m + (2 * m + 1) + m),
              (k.val < m - (spec.r - 1) + j.val ∨ m - (spec.r - 1) + j.val + spec.r ≤ k.val) →
              σ ⟨spec.r + k.val, by omega⟩ = τ ⟨spec.r + k.val, by omega⟩ :=
            fun h => hL (hcond.mpr ⟨h1, h⟩)
          rw [if_pos h1, if_neg h2]
        · rw [if_neg h1]
    change embedOnRing hn0 xj (twistTerm spec n xj g) * XR -
        XR * embedOnRing hn0 xj (twistTerm spec n xj g) = _
    rw [hterm]
  -- Now set `w = XR *ᵥ v₀`, `c = star v₀ ⬝ᵥ w`, and `φ = w - c • v₀`.
  let w : ι → ℂ := XR *ᵥ v₀
  let c : ℂ := star v₀ ⬝ᵥ w
  let φ : ι → ℂ := w - c • v₀
  have hφ_orth : star v₀ ⬝ᵥ φ = 0 := by
    dsimp only [φ, c]
    rw [dotProduct_sub, dotProduct_smul, hv₀_unit, smul_eq_mul, mul_one, sub_self]
  have hφ_norm : (star φ ⬝ᵥ φ).re =
      (densityEval α (Xeᴴ * Xe)).re - ‖densityEval α Xe‖ ^ 2 := by
    have h1 : densityEval α Xe = c := densityEval_vectorRingMarginal spec.r hboundI v₀ Xe
    have h2 : densityEval α (Xeᴴ * Xe) = star w ⬝ᵥ w := by
      rw [densityEval_vectorRingMarginal, embedRingWindow_mul, ← embedRingWindow_conjTranspose]
      have hmul : ∀ (A : LocalObs spec.d n) (u : ι → ℂ),
          star u ⬝ᵥ ((Aᴴ * A) *ᵥ u) = star (A *ᵥ u) ⬝ᵥ (A *ᵥ u) := fun A u => by
        rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.star_mulVec]
      exact hmul XR v₀
    have h3 : star φ ⬝ᵥ φ = star w ⬝ᵥ w - ((‖c‖ ^ 2 : ℝ) : ℂ) := by
      have hgen : ∀ (u z : ι → ℂ), star u ⬝ᵥ u = 1 →
          let cc := star u ⬝ᵥ z
          star (z - cc • u) ⬝ᵥ (z - cc • u) = star z ⬝ᵥ z - ((‖cc‖ ^ 2 : ℝ) : ℂ) := by
        intro u z hu1 cc
        rw [star_sub, star_smul, sub_dotProduct, dotProduct_sub, dotProduct_sub,
          smul_dotProduct, dotProduct_smul, dotProduct_smul, smul_dotProduct, hu1]
        have hdot1 : star z ⬝ᵥ u = star cc := by
          dsimp only [cc]
          simp only [dotProduct, star_sum, star_mul, Pi.star_apply, star_star]
        have hdot2 : star u ⬝ᵥ z = cc := rfl
        rw [hdot1, hdot2, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
        have hcc : star cc * cc = ((‖cc‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow]
        rw [mul_one, ← hcc]; ring
      exact hgen v₀ w hv₀_unit
    rw [h1, h2, h3]
    simp only [Complex.sub_re, Complex.ofReal_re]
  -- Compute `densityEval α (Xeᴴ * commOnI ...)` = `star φ ⬝ᵥ ((H - E₀ • 1) *ᵥ φ)`!
  let E₀ : ℝ := ringGroundEnergy spec n hn g
  have hE_eq : densityEval α (Xeᴴ * commOnI spec.d spec.r m spec.hr hrm spec.p X) =
      star φ ⬝ᵥ ((H - (E₀ : ℂ) • (1 : LocalObs spec.d n)) *ᵥ φ) := by
    rw [densityEval_vectorRingMarginal, embedRingWindow_mul, ← embedRingWindow_conjTranspose, ← hcomm]
    have hHφ : (H - (E₀ : ℂ) • (1 : LocalObs spec.d n)) *ᵥ φ = (H * XR - XR * H) *ᵥ v₀ := by
      have hgen : ∀ (A B : LocalObs spec.d n) (u : ι → ℂ) (E : ℂ) (cc : ℂ),
          A *ᵥ u = E • u →
          (A - E • 1) *ᵥ (B *ᵥ u - cc • u) = (A * B - B * A) *ᵥ u := by
        intro A B u E cc hAu
        rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
          Matrix.mulVec_sub, Matrix.mulVec_smul, hAu,
          Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hAu,
          Matrix.mulVec_smul]
        funext σ; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
      exact hgen H XR v₀ (E₀ : ℂ) c hv₀_eig
    rw [hHφ]
    have hvan : star v₀ ⬝ᵥ ((H * XR - XR * H) *ᵥ v₀) = 0 := by
      rw [Matrix.sub_mulVec, dotProduct_sub, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        ← hermitian_dotProduct_mulVec' hH, hv₀_eig,
        star_smul, smul_dotProduct, Matrix.mulVec_smul, dotProduct_smul,
        Complex.star_def, Complex.conj_ofReal, smul_eq_mul, sub_self]
    have hfin : ∀ (A C : LocalObs spec.d n) (u : ι → ℂ) (cc : ℂ),
        star u ⬝ᵥ (C *ᵥ u) = 0 →
        star u ⬝ᵥ ((Aᴴ * C) *ᵥ u) = star (A *ᵥ u - cc • u) ⬝ᵥ (C *ᵥ u) := by
      intro A C u cc h0
      rw [star_sub, star_smul, sub_dotProduct, smul_dotProduct, h0, smul_zero, sub_zero,
        ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.star_mulVec]
    exact hfin XR (H * XR - XR * H) v₀ c hvan
  -- Spectral lower bound on `star φ ⬝ᵥ ((H - E₀ • 1) *ᵥ φ)` since `φ ⊥ v₀`!
  have hHshift_herm : (H - (E₀ : ℂ) • (1 : LocalObs spec.d n)).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_one, Complex.star_def, Complex.conj_ofReal, hH.eq]
  dsimp only
  rw [hE_eq]
  refine ⟨hermitian_quadForm_im_zero hHshift_herm φ, ?_⟩
  rw [← hφ_norm]
  have hspec_H := quadForm_re_spectral' hH φ
  have hpars := parseval_dotProduct_re hH φ
  have hquad_shift : (star φ ⬝ᵥ ((H - (E₀ : ℂ) • (1 : LocalObs spec.d n)) *ᵥ φ)).re =
      ∑ j : ι, (hH.eigenvalues j - E₀) *
        ‖inner ℂ (hH.eigenvectorBasis j) (WithLp.toLp 2 φ)‖ ^ 2 := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub, dotProduct_smul,
      smul_eq_mul, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, hspec_H, hpars, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun j _ => by ring)
  rw [hquad_shift, hpars, Finset.mul_sum]
  refine Finset.sum_le_sum (fun j _ => ?_)
  by_cases hj : j = i₀
  · subst hj
    have hinner0 : inner ℂ (hH.eigenvectorBasis i₀) (WithLp.toLp 2 φ) = 0 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
      exact hφ_orth
    simp [hinner0]
  · have hj_idx : e j ≠ ⟨Fintype.card ι - 1, h1lt⟩ := fun heq =>
      hj (e.injective (by simp [i₀, heq]))
    have hj_le : e j ≤ ⟨Fintype.card ι - 2, h2lt⟩ := by
      have hlt' : (e j).val < Fintype.card ι := (e j).isLt
      have hne' : (e j).val ≠ Fintype.card ι - 1 := fun h => hj_idx (Fin.ext h)
      change (e j).val ≤ Fintype.card ι - 2; omega
    have hge : ringSecondEnergy spec n hn g ≤ hH.eigenvalues j := by
      have hanti := hH.eigenvalues₀_antitone hj_le
      change ringSecondEnergy spec n hn g ≤ hH.eigenvalues j at hanti
      exact hanti
    have hgap_le : u ≤ hH.eigenvalues j - E₀ := by
      unfold ringGap at hu
      dsimp only [E₀]
      linarith
    exact mul_le_mul_of_nonneg_right hgap_le (sq_nonneg _)

/-- **Finite twisted-ring variational inequality (Eq. (14) on twisted rings, existential wrapper).** -/
theorem ring_marginal_satisfies_eq14 (spec : SpinChainSpec)
    (m : ℕ) (hrm : spec.r ≤ m) (n : ℕ) (hn : 1 ≤ n)
    (hsize : m + (2 * m + 1) + m + 2 * spec.r ≤ n)
    (g : OnSiteSymmetry spec) (u : ℝ) (hu : u ≤ ringGap spec n hn g) :
    ∃ α : LocalObs spec.d (m + (2 * m + 1) + m),
      IsDensityMatrix α ∧ SatisfiesEq14 spec.d spec.r m spec.hr hrm spec.p α u := by
  obtain ⟨v₀, _, _, hdens, heq14⟩ :=
    ring_marginal_satisfies_eq14_witness spec m hrm n hn hsize g u hu
  exact ⟨vectorRingMarginal spec.r (by omega) v₀, hdens, heq14⟩

/-! ### Part 5: `embedSubinterval` algebra, partial trace, & Diagonal compactness (`diagonal_compactness_eq14`) -/

theorem embedSubinterval_congr {d len r : ℕ} {off₁ off₂ : ℕ} (h : off₁ = off₂)
    (h₁ : off₁ + r ≤ len) (h₂ : off₂ + r ≤ len) (A : LocalObs d r) :
    embedSubinterval off₁ h₁ A = embedSubinterval off₂ h₂ A := by
  subst h; rfl

theorem embedSubinterval_eq_embedRingWindow {d len n : ℕ} (off : ℕ) (hbound : off + len ≤ n)
    (A : LocalObs d len) :
    embedSubinterval off hbound A = embedRingWindow off hbound A := rfl

theorem embedSubinterval_mul {d len n : ℕ} (off : ℕ) (hbound : off + len ≤ n)
    (A B : LocalObs d len) :
    embedSubinterval off hbound (A * B) =
      embedSubinterval off hbound A * embedSubinterval off hbound B :=
  embedRingWindow_mul off hbound A B

theorem embedSubinterval_conjTranspose {d len n : ℕ} (off : ℕ) (hbound : off + len ≤ n)
    (A : LocalObs d len) :
    (embedSubinterval off hbound A)ᴴ = embedSubinterval off hbound Aᴴ :=
  embedRingWindow_conjTranspose off hbound A

theorem embedSubinterval_add {d len n : ℕ} (off : ℕ) (hbound : off + len ≤ n)
    (A B : LocalObs d len) :
    embedSubinterval off hbound (A + B) =
      embedSubinterval off hbound A + embedSubinterval off hbound B := by
  ext σ τ; simp only [embedSubinterval, Matrix.add_apply]; split_ifs <;> simp

theorem embedSubinterval_sub {d len n : ℕ} (off : ℕ) (hbound : off + len ≤ n)
    (A B : LocalObs d len) :
    embedSubinterval off hbound (A - B) =
      embedSubinterval off hbound A - embedSubinterval off hbound B :=
  embedRingWindow_sub off hbound A B

theorem embedSubinterval_smul {d len n : ℕ} (off : ℕ) (hbound : off + len ≤ n)
    (c : ℂ) (A : LocalObs d len) :
    embedSubinterval off hbound (c • A) = c • embedSubinterval off hbound A := by
  ext σ τ; simp only [embedSubinterval, Matrix.smul_apply, smul_eq_mul]; split_ifs <;> simp

theorem embedSubinterval_sum {d len n : ℕ} (off : ℕ) (hbound : off + len ≤ n)
    {ι : Type*} (s : Finset ι) (f : ι → LocalObs d len) :
    embedSubinterval off hbound (∑ i ∈ s, f i) =
      ∑ i ∈ s, embedSubinterval off hbound (f i) :=
  embedRingWindow_sum off hbound s f

theorem embedSubinterval_one {d len n : ℕ} (off : ℕ) (hbound : off + len ≤ n) :
    embedSubinterval off hbound (1 : LocalObs d len) = 1 := by
  ext σ τ
  unfold embedSubinterval
  by_cases hστ : σ = τ
  · subst hστ; simp
  · rw [Matrix.one_apply_ne hστ]
    split_ifs with hout
    · have hne : (fun j : Fin len => σ ⟨off + j.val, by have := j.isLt; omega⟩) ≠
          (fun j : Fin len => τ ⟨off + j.val, by have := j.isLt; omega⟩) := by
        intro heq; apply hστ; funext k
        have hklt := k.isLt
        by_cases hk : off ≤ k.val ∧ k.val < off + len
        · have hj := congrFun heq ⟨k.val - off, by omega⟩
          have hidx : (⟨off + (k.val - off), by omega⟩ : Fin n) = k := Fin.ext (Nat.add_sub_of_le hk.1)
          simpa [hidx] using hj
        · exact hout k (by omega)
      exact Matrix.one_apply_ne hne
    · rfl

theorem shiftEmbed_eq_embedSubinterval {d l m r : ℕ} (A : LocalObs d m) :
    shiftEmbed l m r A = embedSubinterval l (by omega : l + m ≤ l + m + r) A := rfl

/-- Composition of two `embedSubinterval` calls collapses to a single `embedSubinterval` —
ZERO `Matrix.reindex` needed anywhere! -/
theorem embedSubinterval_comp {d l₁ l₂ l₃ : ℕ}
    (off₁ : ℕ) (h₁ : off₁ + l₁ ≤ l₂) (off₂ : ℕ) (h₂ : off₂ + l₂ ≤ l₃)
    (A : LocalObs d l₁) :
    embedSubinterval off₂ h₂ (embedSubinterval off₁ h₁ A) =
      embedSubinterval (off₂ + off₁) (by omega) A := by
  ext σ τ
  unfold embedSubinterval
  have hcond :
      ((∀ k : Fin l₃, (k.val < off₂ ∨ off₂ + l₂ ≤ k.val) → σ k = τ k) ∧
       (∀ k : Fin l₂, (k.val < off₁ ∨ off₁ + l₁ ≤ k.val) →
         σ ⟨off₂ + k.val, by have := k.isLt; omega⟩ = τ ⟨off₂ + k.val, by have := k.isLt; omega⟩)) ↔
      (∀ k : Fin l₃, (k.val < off₂ + off₁ ∨ off₂ + off₁ + l₁ ≤ k.val) → σ k = τ k) := by
    constructor
    · rintro ⟨ha, hb⟩ k hk
      have hklt := k.isLt
      by_cases hmid : off₂ ≤ k.val ∧ k.val < off₂ + l₂
      · have hb' := hb ⟨k.val - off₂, by omega⟩ (by dsimp only; omega)
        have hidx : (⟨off₂ + (k.val - off₂), by rw [Nat.add_sub_of_le hmid.1]; exact hklt⟩ : Fin l₃) = k :=
          Fin.ext (Nat.add_sub_of_le hmid.1)
        simpa [hidx] using hb'
      · exact ha k (by omega)
    · intro h
      refine ⟨fun k hk => h k (by omega),
        fun k hk => h ⟨off₂ + k.val, by have := k.isLt; omega⟩ (by dsimp only; omega)⟩
  by_cases hR : ∀ k : Fin l₃, (k.val < off₂ + off₁ ∨ off₂ + off₁ + l₁ ≤ k.val) → σ k = τ k
  · obtain ⟨ha, hb⟩ := hcond.mpr hR
    rw [if_pos ha, if_pos hb, if_pos hR]
    congr 1 <;> (funext j; exact congrArg _ (Fin.ext (Nat.add_assoc off₂ off₁ j.val).symm))
  · rw [if_neg hR]
    by_cases ha : ∀ k : Fin l₃, (k.val < off₂ ∨ off₂ + l₂ ≤ k.val) → σ k = τ k
    · have hb : ¬ ∀ k : Fin l₂, (k.val < off₁ ∨ off₁ + l₁ ≤ k.val) →
          σ ⟨off₂ + k.val, by have := k.isLt; omega⟩ = τ ⟨off₂ + k.val, by have := k.isLt; omega⟩ :=
        fun h => hR (hcond.mp ⟨ha, h⟩)
      rw [if_pos ha, if_neg hb]
    · rw [if_neg ha]

/-- Disjoint subintervals commute! -/
theorem embedSubinterval_comm_of_disjoint {d l₁ l₂ n : ℕ}
    (off₁ : ℕ) (h₁ : off₁ + l₁ ≤ n) (off₂ : ℕ) (h₂ : off₂ + l₂ ≤ n)
    (hdisj : off₁ + l₁ ≤ off₂ ∨ off₂ + l₂ ≤ off₁)
    (A : LocalObs d l₁) (B : LocalObs d l₂) :
    embedSubinterval off₁ h₁ A * embedSubinterval off₂ h₂ B =
      embedSubinterval off₂ h₂ B * embedSubinterval off₁ h₁ A := by
  ext σ τ
  simp only [Matrix.mul_apply]
  let in1 (k : Fin n) : Prop := off₁ ≤ k.val ∧ k.val < off₁ + l₁
  let in2 (k : Fin n) : Prop := off₂ ≤ k.val ∧ k.val < off₂ + l₂
  have hdisj' : ∀ k : Fin n, in1 k → ¬ in2 k := fun k h1 h2 => by
    dsimp only [in1, in2] at h1 h2; omega
  by_cases hout : ∀ k : Fin n, ¬ in1 k → ¬ in2 k → σ k = τ k
  · let ρ₁ : Fin n → Fin d := fun k => if off₂ ≤ k.val ∧ k.val < off₂ + l₂ then σ k else τ k
    let ρ₂ : Fin n → Fin d := fun k => if off₂ ≤ k.val ∧ k.val < off₂ + l₂ then τ k else σ k
    have hLHS : ∑ ρ : Fin n → Fin d, embedSubinterval off₁ h₁ A σ ρ * embedSubinterval off₂ h₂ B ρ τ =
        embedSubinterval off₁ h₁ A σ ρ₁ * embedSubinterval off₂ h₂ B ρ₁ τ := by
      refine Finset.sum_eq_single ρ₁ ?_ (fun h => absurd (Finset.mem_univ ρ₁) h)
      intro ρ _ hne
      by_cases hA : ∀ k : Fin n, (k.val < off₁ ∨ off₁ + l₁ ≤ k.val) → σ k = ρ k
      · by_cases hB : ∀ k : Fin n, (k.val < off₂ ∨ off₂ + l₂ ≤ k.val) → ρ k = τ k
        · exfalso; apply hne; funext k
          by_cases hk : off₂ ≤ k.val ∧ k.val < off₂ + l₂
          · dsimp only [ρ₁]; rw [if_pos hk]
            exact (hA k (by omega)).symm
          · dsimp only [ρ₁]; rw [if_neg hk]
            exact hB k (by omega)
        · simp [embedSubinterval, hB]
      · simp [embedSubinterval, hA]
    have hRHS : ∑ ρ : Fin n → Fin d, embedSubinterval off₂ h₂ B σ ρ * embedSubinterval off₁ h₁ A ρ τ =
        embedSubinterval off₂ h₂ B σ ρ₂ * embedSubinterval off₁ h₁ A ρ₂ τ := by
      refine Finset.sum_eq_single ρ₂ ?_ (fun h => absurd (Finset.mem_univ ρ₂) h)
      intro ρ _ hne
      by_cases hB : ∀ k : Fin n, (k.val < off₂ ∨ off₂ + l₂ ≤ k.val) → σ k = ρ k
      · by_cases hA : ∀ k : Fin n, (k.val < off₁ ∨ off₁ + l₁ ≤ k.val) → ρ k = τ k
        · exfalso; apply hne; funext k
          by_cases hk : off₂ ≤ k.val ∧ k.val < off₂ + l₂
          · dsimp only [ρ₂]; rw [if_pos hk]
            exact hA k (by omega)
          · dsimp only [ρ₂]; rw [if_neg hk]
            exact (hB k (by omega)).symm
        · simp [embedSubinterval, hA]
      · simp [embedSubinterval, hB]
    rw [hLHS, hRHS, mul_comm]
    congr 1
    · have hB1 : ∀ k : Fin n, (k.val < off₂ ∨ off₂ + l₂ ≤ k.val) → ρ₁ k = τ k :=
        fun k hk => by dsimp only [ρ₁]; rw [if_neg (by omega)]
      have hB2 : ∀ k : Fin n, (k.val < off₂ ∨ off₂ + l₂ ≤ k.val) → σ k = ρ₂ k :=
        fun k hk => by dsimp only [ρ₂]; rw [if_neg (by omega)]
      unfold embedSubinterval
      rw [if_pos hB1, if_pos hB2]
      congr 1
      · funext j; dsimp only [ρ₁]; rw [if_pos ⟨Nat.le_add_right _ _, Nat.add_lt_add_left j.isLt off₂⟩]
      · funext j; dsimp only [ρ₂]; rw [if_pos ⟨Nat.le_add_right _ _, Nat.add_lt_add_left j.isLt off₂⟩]
    · have hA1 : ∀ k : Fin n, (k.val < off₁ ∨ off₁ + l₁ ≤ k.val) → σ k = ρ₁ k := by
        intro k hk; dsimp only [ρ₁]; split_ifs with hk2
        · rfl
        · exact hout k (by dsimp only [in1]; omega) hk2
      have hA2 : ∀ k : Fin n, (k.val < off₁ ∨ off₁ + l₁ ≤ k.val) → ρ₂ k = τ k := by
        intro k hk; dsimp only [ρ₂]; split_ifs with hk2
        · rfl
        · exact hout k (by dsimp only [in1]; omega) hk2
      unfold embedSubinterval
      rw [if_pos hA1, if_pos hA2]
      congr 1
      · funext j; dsimp only [ρ₂]; rw [if_neg (by have := j.isLt; omega)]
      · funext j; dsimp only [ρ₁]; rw [if_neg (by have := j.isLt; omega)]
  · push Not at hout
    obtain ⟨k₀, hnot1, hnot2, hne⟩ := hout
    have hL0 : ∑ ρ : Fin n → Fin d, embedSubinterval off₁ h₁ A σ ρ * embedSubinterval off₂ h₂ B ρ τ = 0 := by
      refine Finset.sum_eq_zero (fun ρ _ => ?_)
      by_cases hA : ∀ k : Fin n, (k.val < off₁ ∨ off₁ + l₁ ≤ k.val) → σ k = ρ k
      · have hB : ¬ ∀ k : Fin n, (k.val < off₂ ∨ off₂ + l₂ ≤ k.val) → ρ k = τ k := by
          intro hB
          exact hne ((hA k₀ (by dsimp only [in1] at hnot1; omega)).trans (hB k₀ (by dsimp only [in2] at hnot2; omega)))
        simp [embedSubinterval, hB]
      · simp [embedSubinterval, hA]
    have hR0 : ∑ ρ : Fin n → Fin d, embedSubinterval off₂ h₂ B σ ρ * embedSubinterval off₁ h₁ A ρ τ = 0 := by
      refine Finset.sum_eq_zero (fun ρ _ => ?_)
      by_cases hB : ∀ k : Fin n, (k.val < off₂ ∨ off₂ + l₂ ≤ k.val) → σ k = ρ k
      · have hA : ¬ ∀ k : Fin n, (k.val < off₁ ∨ off₁ + l₁ ≤ k.val) → ρ k = τ k := by
          intro hA
          exact hne ((hB k₀ (by dsimp only [in2] at hnot2; omega)).trans (hA k₀ (by dsimp only [in1] at hnot1; omega)))
        simp [embedSubinterval, hA]
      · simp [embedSubinterval, hB]
    rw [hL0, hR0]

/-- Partial trace of a density matrix `α` on `n` sites onto `[off, off + len)` (`off + len ≤ n`). -/
def restrictSubinterval {d len n : ℕ} (off : ℕ) (hbound : off + len ≤ n)
    (α : LocalObs d n) : LocalObs d len :=
  fun σ τ =>
    ∑ env : { k : Fin n // k.val < off ∨ off + len ≤ k.val } → Fin d,
      let lift (c : Fin len → Fin d) : Fin n → Fin d := fun k =>
        if hk : off ≤ k.val ∧ k.val < off + len then c ⟨k.val - off, by omega⟩
        else env ⟨k, by omega⟩
      α (lift σ) (lift τ)

theorem densityEval_restrictSubinterval {d len n : ℕ} (off : ℕ) (hbound : off + len ≤ n)
    (α : LocalObs d n) (A : LocalObs d len) :
    densityEval (restrictSubinterval off hbound α) A =
      densityEval α (embedSubinterval off hbound A) := by
  let lift (env : { k : Fin n // k.val < off ∨ off + len ≤ k.val } → Fin d)
      (c : Fin len → Fin d) : Fin n → Fin d := fun k =>
    if hk : off ≤ k.val ∧ k.val < off + len then c ⟨k.val - off, by omega⟩
    else env ⟨k, by omega⟩
  let e : (Fin len → Fin d) × ({ k : Fin n // k.val < off ∨ off + len ≤ k.val } → Fin d) ≃
      (Fin n → Fin d) :=
    { toFun := fun p => lift p.2 p.1
      invFun := fun ρ => (fun j => ρ ⟨off + j.val, by have := j.isLt; omega⟩, fun k => ρ k.val)
      left_inv := fun ⟨c, env⟩ => by
        apply Prod.ext
        · funext j
          have hc : off ≤ off + j.val ∧ off + j.val < off + len :=
            ⟨Nat.le_add_right _ _, Nat.add_lt_add_left j.isLt off⟩
          simp [lift, hc]
        · funext k
          have hnf : ¬ (off ≤ k.val.val ∧ k.val.val < off + len) := by have := k.property; omega
          simp [lift, hnf]
      right_inv := fun ρ => by
        funext k; dsimp only [lift]; split_ifs with hk
        · congr 1; apply Fin.ext; exact Nat.add_sub_of_le hk.1
        · rfl }
  unfold densityEval Matrix.trace Matrix.diag
  simp only [Matrix.mul_apply, restrictSubinterval, Finset.sum_mul]
  symm
  conv_lhs =>
    rw [← e.sum_comp]
    arg 2; ext p₁
    rw [← e.sum_comp]
  rw [Fintype.sum_prod_type]
  conv_lhs =>
    arg 2; ext σ₁
    arg 2; ext env₁
    rw [Fintype.sum_prod_type]
  have hinner : ∀ σ₁ env₁ σ₂,
      ∑ env₂ : { k : Fin n // k.val < off ∨ off + len ≤ k.val } → Fin d,
        α (e (σ₁, env₁)) (e (σ₂, env₂)) *
          embedSubinterval off hbound A (e (σ₂, env₂)) (e (σ₁, env₁)) =
      α (lift env₁ σ₁) (lift env₁ σ₂) * A σ₂ σ₁ := by
    intro σ₁ env₁ σ₂
    rw [Finset.sum_eq_single env₁]
    · have hcond : ∀ k : Fin n, (k.val < off ∨ off + len ≤ k.val) →
          e (σ₂, env₁) k = e (σ₁, env₁) k := by
        intro k hk
        have hnf : ¬ (off ≤ k.val ∧ k.val < off + len) := by omega
        simp [e, lift, hnf]
      have hA : embedSubinterval off hbound A (e (σ₂, env₁)) (e (σ₁, env₁)) = A σ₂ σ₁ := by
        unfold embedSubinterval; rw [if_pos hcond]
        congr 1 <;> (funext j; have hc : off ≤ off + j.val ∧ off + j.val < off + len :=
          ⟨Nat.le_add_right _ _, Nat.add_lt_add_left j.isLt off⟩; simp [e, lift, hc])
      rw [hA]; rfl
    · intro env₂ _ hne
      have hnot : ¬ ∀ k : Fin n, (k.val < off ∨ off + len ≤ k.val) →
          e (σ₂, env₂) k = e (σ₁, env₁) k := by
        intro hall; apply hne; funext k
        have hk := hall k.val k.property
        have hnf : ¬ (off ≤ k.val.val ∧ k.val.val < off + len) := by have := k.property; omega
        simpa [e, lift, hnf] using hk
      simp [embedSubinterval, hnot]
    · intro h; exact absurd (Finset.mem_univ env₁) h
  conv_lhs =>
    arg 2; ext σ₁
    arg 2; ext env₁
    arg 2; ext σ₂
    rw [hinner]
  refine Finset.sum_congr rfl (fun σ₁ _ => ?_)
  rw [Finset.sum_comm]

theorem restrictSubinterval_isDensityMatrix {d len n : ℕ} (off : ℕ) (hbound : off + len ≤ n)
    {α : LocalObs d n} (hα : IsDensityMatrix α) :
    IsDensityMatrix (restrictSubinterval off hbound α) := by
  let lift (env : { k : Fin n // k.val < off ∨ off + len ≤ k.val } → Fin d)
      (c : Fin len → Fin d) : Fin n → Fin d := fun k =>
    if hk : off ≤ k.val ∧ k.val < off + len then c ⟨k.val - off, by omega⟩
    else env ⟨k, by omega⟩
  constructor
  · rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun w => ?_⟩
    · ext σ τ
      simp only [Matrix.conjTranspose_apply, restrictSubinterval, star_sum]
      refine Finset.sum_congr rfl (fun env _ => ?_)
      have h := congrFun (congrFun hα.1.isHermitian.eq (lift env σ)) (lift env τ)
      change star (α (lift env τ) (lift env σ)) = α (lift env σ) (lift env τ)
      simpa [Matrix.conjTranspose_apply] using h
    · have hexp : star w ⬝ᵥ (restrictSubinterval off hbound α *ᵥ w) =
          ∑ env : { k : Fin n // k.val < off ∨ off + len ≤ k.val } → Fin d,
            let wExt : (Fin n → Fin d) → ℂ := fun ρ =>
              if ∀ k : { k : Fin n // k.val < off ∨ off + len ≤ k.val },
                  ρ k.val = env k then w (fun j => ρ ⟨off + j.val, by have := j.isLt; omega⟩) else 0
            star wExt ⬝ᵥ (α *ᵥ wExt) := by
        simp only [dotProduct, Matrix.mulVec, restrictSubinterval, Pi.star_apply,
          Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        conv_lhs =>
          arg 2; ext τ
          rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun env _ => ?_)
        symm
        let S := Finset.univ.filter (fun ρ : Fin n → Fin d =>
          ∀ k : { k : Fin n // k.val < off ∨ off + len ≤ k.val }, ρ k.val = env k)
        have hsumS : ∀ f : (Fin n → Fin d) → ℂ,
            (∑ ρ : Fin n → Fin d,
              (if ∀ k : { k : Fin n // k.val < off ∨ off + len ≤ k.val }, ρ k.val = env k then
                f ρ else 0)) =
            ∑ c : Fin len → Fin d, f (lift env c) := by
          intro f
          rw [← Finset.sum_subset (Finset.subset_univ S)]
          · refine Finset.sum_bij (fun ρ _ => fun j : Fin len => ρ ⟨off + j.val, by have := j.isLt; omega⟩)
              (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
            · intro ρ₁ hρ₁ ρ₂ hρ₂ heq
              have h1 := (Finset.mem_filter.mp hρ₁).2
              have h2 := (Finset.mem_filter.mp hρ₂).2
              funext k
              have hklt := k.isLt
              by_cases hk : off ≤ k.val ∧ k.val < off + len
              · have hj := congrFun heq ⟨k.val - off, by omega⟩
                have hidx : (⟨off + (k.val - off), by omega⟩ : Fin n) = k := Fin.ext (Nat.add_sub_of_le hk.1)
                simpa [hidx] using hj
              · exact (h1 ⟨k, by omega⟩).trans (h2 ⟨k, by omega⟩).symm
            · intro c _
              refine ⟨lift env c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun k => ?_⟩, ?_⟩
              · have hnf : ¬ (off ≤ k.val.val ∧ k.val.val < off + len) := by have := k.property; omega
                simp [lift, hnf]
              · funext j
                have hc : off ≤ off + j.val ∧ off + j.val < off + len :=
                  ⟨Nat.le_add_right _ _, Nat.add_lt_add_left j.isLt off⟩
                simp [lift, hc]
            · intro ρ hρ
              have h1 := (Finset.mem_filter.mp hρ).2
              rw [if_pos h1]
              congr 1; funext k; dsimp only [lift]
              split_ifs with hk
              · congr 1; apply Fin.ext; exact (Nat.add_sub_of_le hk.1).symm
              · exact h1 ⟨k, by omega⟩
          · intro ρ _ hρ
            have hnot : ¬ ∀ k : { k : Fin n // k.val < off ∨ off + len ≤ k.val }, ρ k.val = env k :=
              fun h => hρ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
            rw [if_neg hnot]
        have hstep1 :
            ∑ ρ₁, ∑ ρ₂,
                star (if ∀ k : { k : Fin n // k.val < off ∨ off + len ≤ k.val }, ρ₁ k.val = env k
                  then w (fun j => ρ₁ ⟨off + j.val, by have := j.isLt; omega⟩) else 0) *
                (α ρ₁ ρ₂ *
                  (if ∀ k : { k : Fin n // k.val < off ∨ off + len ≤ k.val }, ρ₂ k.val = env k
                  then w (fun j => ρ₂ ⟨off + j.val, by have := j.isLt; omega⟩) else 0)) =
            ∑ ρ₁, if ∀ k : { k : Fin n // k.val < off ∨ off + len ≤ k.val }, ρ₁ k.val = env k then
              star (w (fun j => ρ₁ ⟨off + j.val, by have := j.isLt; omega⟩)) *
                ∑ ρ₂, if ∀ k : { k : Fin n // k.val < off ∨ off + len ≤ k.val }, ρ₂ k.val = env k then
                  α ρ₁ ρ₂ * w (fun j => ρ₂ ⟨off + j.val, by have := j.isLt; omega⟩) else 0
            else 0 := by
          refine Finset.sum_congr rfl (fun ρ₁ _ => ?_)
          split_ifs with h1
          · rw [Finset.mul_sum]
            refine Finset.sum_congr rfl (fun ρ₂ _ => by split_ifs <;> simp)
          · refine Finset.sum_eq_zero (fun ρ₂ _ => by simp)
        rw [hstep1, hsumS]
        conv_lhs =>
          arg 2; ext σ
          rw [hsumS, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun σ _ => ?_)
        refine Finset.sum_congr rfl (fun τ _ => ?_)
        have hc : ∀ j : Fin len, off ≤ off + j.val ∧ off + j.val < off + len :=
          fun j => ⟨Nat.le_add_right _ _, Nat.add_lt_add_left j.isLt off⟩
        have hσ : (fun j : Fin len => lift env σ ⟨off + j.val, by have := j.isLt; omega⟩) = σ := by
          funext j; simp [lift, hc j]
        have hτ : (fun j : Fin len => lift env τ ⟨off + j.val, by have := j.isLt; omega⟩) = τ := by
          funext j; simp [lift, hc j]
        rw [hσ, hτ]
      rw [hexp]
      refine Finset.sum_nonneg (fun env _ => (Matrix.posSemidef_iff_dotProduct_mulVec.mp hα.1).2 _)
  · have h1 := densityEval_restrictSubinterval off hbound α 1
    rw [embedSubinterval_one] at h1
    simpa [densityEval, hα.2] using h1

/-- Noncomputable helper building nested subsequences for diagonal extraction. -/
private noncomputable def diagonalBuild {α : ℕ → Type*} [∀ K, MetricSpace (α K)]
    (S : ∀ K, Set (α K)) (hcomp : ∀ K, IsCompact (S K))
    (x : ∀ K, ℕ → α K) (hmem : ∀ K n, x K n ∈ S K) :
    (K : ℕ) → { p : (ℕ → ℕ) × α K // StrictMono p.1 ∧ Tendsto (fun n => x K (p.1 n)) atTop (nhds p.2) }
  | 0 =>
    let h := (hcomp 0).tendsto_subseq (fun n => hmem 0 n)
    let l := Classical.choose h
    let hl := Classical.choose_spec h
    let g := Classical.choose hl.2
    let hg := Classical.choose_spec hl.2
    ⟨(g, l), hg.1, hg.2⟩
  | K + 1 =>
    let prev := diagonalBuild S hcomp x hmem K
    let h := (hcomp (K + 1)).tendsto_subseq (fun n => hmem (K + 1) (prev.val.1 n))
    let l := Classical.choose h
    let hl := Classical.choose_spec h
    let g := Classical.choose hl.2
    let hg := Classical.choose_spec hl.2
    ⟨(prev.val.1 ∘ g, l), prev.property.1.comp hg.1, hg.2⟩

/-- General diagonal subsequence extraction for a countable family of sequences in compact sets. -/
private theorem diagonal_subseq_compact {α : ℕ → Type*} [∀ K, MetricSpace (α K)]
    (S : ∀ K, Set (α K)) (hcomp : ∀ K, IsCompact (S K))
    (x : ∀ K, ℕ → α K) (hmem : ∀ K n, x K n ∈ S K) :
    ∃ (φ : ℕ → ℕ) (L : ∀ K, α K),
      StrictMono φ ∧ ∀ K, Tendsto (fun n => x K (φ n)) atTop (nhds (L K)) := by
  let build := diagonalBuild S hcomp x hmem
  have hfactor : ∀ K j, ∃ g : ℕ → ℕ, StrictMono g ∧ (build (K + j)).val.1 = (build K).val.1 ∘ g := by
    intro K j
    induction j with
    | zero => exact ⟨id, strictMono_id, rfl⟩
    | succ j ih =>
      obtain ⟨g₁, hg₁, heq₁⟩ := ih
      let h := (hcomp (K + j + 1)).tendsto_subseq (fun n => hmem (K + j + 1) ((build (K + j)).val.1 n))
      let g₂ := Classical.choose (Classical.choose_spec h).2
      have hg₂ : StrictMono g₂ := (Classical.choose_spec (Classical.choose_spec h).2).1
      refine ⟨g₁ ∘ g₂, hg₁.comp hg₂, ?_⟩
      have hstep : (build (K + (j + 1))).val.1 = (build (K + j)).val.1 ∘ g₂ := by
        rw [← Nat.add_assoc]; rfl
      rw [hstep, heq₁]; rfl
  let φ : ℕ → ℕ := fun n => (build n).val.1 n
  have hφ_strict : StrictMono φ := by
    refine strictMono_nat_of_lt_succ (fun n => ?_)
    obtain ⟨g, hg, heq⟩ := hfactor n 1
    have hgn : n < g (n + 1) := lt_of_le_of_lt (hg.id_le n) (hg (Nat.lt_succ_self n))
    change (build n).val.1 n < (build (n + 1)).val.1 (n + 1)
    rw [heq]
    exact (build n).property.1 hgn
  refine ⟨φ, fun K => (build K).val.2, hφ_strict, fun K => ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp (build K).property.2 ε hε
  refine ⟨max K N₀, fun n hn => ?_⟩
  have hnK : K ≤ n := le_trans (le_max_left _ _) hn
  have hnN : N₀ ≤ n := le_trans (le_max_right _ _) hn
  obtain ⟨g, hg, heq⟩ := hfactor K (n - K)
  have hkn : K + (n - K) = n := Nat.add_sub_of_le hnK
  have hφn : φ n = (build K).val.1 (g n) := by
    dsimp only [φ]
    have h1 := congrArg (fun k => (build k).val.1 n) hkn.symm
    rw [h1, heq]; rfl
  rw [hφn]
  exact hN₀ (g n) (le_trans hnN (hg.id_le n))

/-- Construct an `InfiniteLineState d` from a consistent sequence of density matrices `ρ K`
on `[-K, K]` (length `2*K + 1`), using `embedSubinterval` directly (zero `Matrix.reindex`!). -/
def stateOfConsistentDensities {d : ℕ}
    (ρ : ∀ K : ℕ, LocalObs d (2 * K + 1))
    (hρ_dens : ∀ K, IsDensityMatrix (ρ K))
    (hρ_cons : ∀ (K₁ K₂ : ℕ) (h : K₁ ≤ K₂) (A : LocalObs d (2 * K₁ + 1)),
      densityEval (ρ K₂) (embedSubinterval (K₂ - K₁) (by omega) A) = densityEval (ρ K₁) A) :
    InfiniteLineState d :=
  let radius (a : ℤ) (m : ℕ) : ℕ := a.natAbs + m
  have heval_mono : ∀ (K₁ K₂ : ℕ) (hK : K₁ ≤ K₂) (a : ℤ) (m : ℕ)
      (hL₁ : (-(K₁ : ℤ)) ≤ a) (hR₁ : a + (m : ℤ) ≤ (K₁ : ℤ) + 1) (X : LocalObs d m),
      densityEval (ρ K₂) (embedSubinterval (a + (K₂ : ℤ)).toNat (by omega) X) =
        densityEval (ρ K₁) (embedSubinterval (a + (K₁ : ℤ)).toNat (by omega) X) := by
    intro K₁ K₂ hK a m hL₁ hR₁ X
    rw [← hρ_cons K₁ K₂ hK, embedSubinterval_comp]
    congr 1
    have hoff : (K₂ - K₁) + (a + (K₁ : ℤ)).toNat = (a + (K₂ : ℤ)).toNat := by omega
    ext σ τ; simp [embedSubinterval, hoff]
  { eval := fun a m X =>
      densityEval (ρ (radius a m)) (embedSubinterval (a + (radius a m : ℤ)).toNat (by dsimp only [radius]; omega) X)
    map_add := fun a m X Y => by rw [embedSubinterval_add, densityEval_add]
    map_smul := fun a m c X => by rw [embedSubinterval_smul, densityEval_smul]
    map_one := fun a m => by rw [embedSubinterval_one, densityEval_one (hρ_dens _)]
    map_conjTranspose := fun a m X => by
      rw [← embedSubinterval_conjTranspose, densityEval_conjTranspose (hρ_dens _).1.isHermitian]
    map_pos := fun a m X => by
      rw [embedSubinterval_mul, ← embedSubinterval_conjTranspose]
      exact densityEval_pos (hρ_dens _).1 _
    map_shiftEmbed := fun a leftPad m rightPad X => by
      let K := max (radius (a - ↑leftPad) (leftPad + m + rightPad)) (radius a m)
      have h1 := heval_mono (radius (a - ↑leftPad) (leftPad + m + rightPad)) K (le_max_left _ _)
        (a - ↑leftPad) (leftPad + m + rightPad) (by dsimp only [radius]; omega)
        (by dsimp only [radius]; omega) (shiftEmbed leftPad m rightPad X)
      have h2 := heval_mono (radius a m) K (le_max_right _ _) a m
        (by dsimp only [radius]; omega) (by dsimp only [radius]; omega) X
      rw [← h1, ← h2, shiftEmbed_eq_embedSubinterval, embedSubinterval_comp]
      congr 1
      have hoff : (a - ↑leftPad + (K : ℤ)).toNat + leftPad = (a + (K : ℤ)).toNat := by
        dsimp only [K, radius]; omega
      ext σ τ; simp [embedSubinterval, hoff] }

/-- Evaluation of `stateOfConsistentDensities` on any interval inside `[-K, K]` equals
`densityEval (ρ K)` on the `embedSubinterval` lift! -/
theorem stateOfConsistentDensities_eval_eq {d : ℕ}
    (ρ : ∀ K : ℕ, LocalObs d (2 * K + 1))
    (hρ_dens : ∀ K, IsDensityMatrix (ρ K))
    (hρ_cons : ∀ (K₁ K₂ : ℕ) (h : K₁ ≤ K₂) (A : LocalObs d (2 * K₁ + 1)),
      densityEval (ρ K₂) (embedSubinterval (K₂ - K₁) (by omega) A) = densityEval (ρ K₁) A)
    (K : ℕ) (a : ℤ) (m : ℕ) (hL : (-(K : ℤ)) ≤ a) (hR : a + (m : ℤ) ≤ (K : ℤ) + 1)
    (X : LocalObs d m) :
    (stateOfConsistentDensities ρ hρ_dens hρ_cons).eval a m X =
      densityEval (ρ K) (embedSubinterval (a + (K : ℤ)).toNat (by omega) X) := by
  let K_r := a.natAbs + m
  let K_big := max K K_r
  have h1 : densityEval (ρ K_big) (embedSubinterval (a + (K_big : ℤ)).toNat (by dsimp only [K_big, K_r]; omega) X) =
      densityEval (ρ K) (embedSubinterval (a + (K : ℤ)).toNat (by omega) X) := by
    rw [← hρ_cons K K_big (le_max_left _ _), embedSubinterval_comp]
    congr 1
    have hoff : (K_big - K) + (a + (K : ℤ)).toNat = (a + (K_big : ℤ)).toNat := by
      dsimp only [K_big]; omega
    ext σ τ; simp [embedSubinterval, hoff]
  have h2 : densityEval (ρ K_big) (embedSubinterval (a + (K_big : ℤ)).toNat (by dsimp only [K_big, K_r]; omega) X) =
      densityEval (ρ K_r) (embedSubinterval (a + (K_r : ℤ)).toNat (by dsimp only [K_r]; omega) X) := by
    rw [← hρ_cons K_r K_big (le_max_right _ _), embedSubinterval_comp]
    congr 1
    have hoff : (K_big - K_r) + (a + (K_r : ℤ)).toNat = (a + (K_big : ℤ)).toNat := by
      dsimp only [K_big, K_r]; omega
    ext σ τ; simp [embedSubinterval, hoff]
  exact h2.symm.trans h1

/-- **Diagonal weak-* compactness for Eq. (14) preserving the actual subsequence `φ`:**
Given `pSeq k → spec.p`, scales `mSeq k → ∞` (with `spec.r ≤ mSeq k`), and density matrices
`αSeq k` on `[-2 mSeq k, 2 mSeq k]` satisfying `SatisfiesEq14 ... (pSeq k) (αSeq k) u` (`0 ≤ u`),
returns an infinite-line ground state `ω₀` AND a strictly increasing subsequence `φ : ℕ → ℕ`
such that `IsGroundState spec ω₀`, `u ≤ bulkGap spec ω₀`, AND for every fixed `m ≥ spec.r` the
shifted restricted marginals of `αSeq (φ (k + k₀))` satisfy `SatisfiesEq14` and converge to
`stateDensityMatrix ω₀ (-(2 * m)) (m + (2 * m + 1) + m)` (binding `ω₀` to the exact subsequence!). -/
theorem diagonal_compactness_eq14_with_subseq (spec : SpinChainSpec) (u : ℝ) (hu : 0 ≤ u)
    (mSeq : ℕ → ℕ) (hm_ge : ∀ k, spec.r ≤ mSeq k) (hm_top : Tendsto mSeq atTop atTop)
    (pSeq : ℕ → LocalObs spec.d spec.r) (hp_lim : Tendsto pSeq atTop (nhds spec.p))
    (αSeq : ∀ k, LocalObs spec.d (mSeq k + (2 * mSeq k + 1) + mSeq k))
    (hα_dens : ∀ k, IsDensityMatrix (αSeq k))
    (hα_eq14 : ∀ k, SatisfiesEq14 spec.d spec.r (mSeq k) spec.hr (hm_ge k) (pSeq k) (αSeq k) u) :
    ∃ (ω₀ : InfiniteLineState spec.d) (φ : ℕ → ℕ),
      StrictMono φ ∧
      IsGroundState spec ω₀ ∧
      u ≤ bulkGap spec ω₀ ∧
      (∀ (m : ℕ) (hm : spec.r ≤ m),
        ∃ (k₀ : ℕ) (hm_shift : ∀ k, m ≤ mSeq (φ (k + k₀))),
          let βSeq : ℕ → LocalObs spec.d (m + (2 * m + 1) + m) := fun k =>
            restrictSubinterval (2 * mSeq (φ (k + k₀)) - 2 * m)
              (by have := hm_shift k; omega) (αSeq (φ (k + k₀)))
          (∀ k, IsDensityMatrix (βSeq k) ∧
            SatisfiesEq14 spec.d spec.r m spec.hr hm (pSeq (φ (k + k₀))) (βSeq k) u) ∧
          Tendsto βSeq atTop (nhds (stateDensityMatrix ω₀ (-(2 * (m : ℤ))) (m + (2 * m + 1) + m)))) := by
  have hK_ev : ∀ K : ℕ, ∃ k₀, ∀ k ≥ k₀, K ≤ 2 * mSeq k := by
    intro K
    obtain ⟨k₀, hk₀⟩ := (Filter.tendsto_atTop_atTop.mp hm_top) K
    exact ⟨k₀, fun k hk => by have := hk₀ k hk; omega⟩
  have hd0 : 0 < spec.d := Nat.lt_of_lt_of_le (Nat.succ_pos 1) spec.hd
  let dummy (K : ℕ) : LocalObs spec.d (2 * K + 1) :=
    fun σ τ => if σ = (fun _ => ⟨0, hd0⟩) ∧ τ = (fun _ => ⟨0, hd0⟩) then 1 else 0
  have hdummy_dens : ∀ K, IsDensityMatrix (dummy K) := by
    intro K; constructor
    · rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨?_, fun v => ?_⟩
      · ext σ τ
        change star (dummy K τ σ) = dummy K σ τ
        unfold dummy
        split_ifs with h1 h2 h2
        · simp
        · exact absurd ⟨h1.2, h1.1⟩ h2
        · exact absurd ⟨h2.2, h2.1⟩ h1
        · simp
      · have hq : star v ⬝ᵥ (dummy K *ᵥ v) = ((‖v (fun _ => ⟨0, hd0⟩)‖ ^ 2 : ℝ) : ℂ) := by
          simp only [dotProduct, Matrix.mulVec, dummy, Pi.star_apply]
          rw [Finset.sum_eq_single (fun _ => ⟨0, hd0⟩)]
          · rw [Finset.sum_eq_single (fun _ => ⟨0, hd0⟩)]
            · simp [Complex.conj_mul', Complex.ofReal_pow]
            · intro τ _ hτ; simp [hτ]
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro σ _ hσ
            have : ∑ τ, (if σ = (fun _ => ⟨0, hd0⟩) ∧ τ = (fun _ => ⟨0, hd0⟩) then (1 : ℂ) else 0) * v τ = 0 :=
              Finset.sum_eq_zero (fun τ _ => by simp [hσ])
            rw [this, mul_zero]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hq, Complex.le_def]
        simp only [Complex.ofReal_re, Complex.ofReal_im]
        exact ⟨sq_nonneg _, rfl⟩
    · unfold Matrix.trace Matrix.diag dummy
      rw [Finset.sum_eq_single (fun _ => ⟨0, hd0⟩)]
      · simp
      · intro σ _ hσ; simp [hσ]
      · intro h; exact absurd (Finset.mem_univ _) h
  let x : ∀ K : ℕ, ℕ → LocalObs spec.d (2 * K + 1) := fun K k =>
    if h : K ≤ 2 * mSeq k then
      restrictSubinterval (2 * mSeq k - K) (by omega) (αSeq k)
    else dummy K
  have hx_dens : ∀ K k, IsDensityMatrix (x K k) := by
    intro K k; dsimp only [x]; split_ifs with h
    · exact restrictSubinterval_isDensityMatrix _ _ (hα_dens k)
    · exact hdummy_dens K
  let xFun : ∀ K : ℕ, ℕ → (Fin (2 * K + 1) → Fin spec.d) → (Fin (2 * K + 1) → Fin spec.d) → ℂ :=
    fun K k σ τ => x K k σ τ
  let ballSet (K : ℕ) : Set ((Fin (2 * K + 1) → Fin spec.d) → (Fin (2 * K + 1) → Fin spec.d) → ℂ) :=
    Metric.closedBall 0 1
  have hx_mem : ∀ K k, xFun K k ∈ ballSet K := by
    intro K k
    rw [Metric.mem_closedBall, dist_zero_right]
    refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr (fun σ => ?_)
    refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr (fun τ => ?_)
    exact densityMatrix_entry_norm_le_one (hx_dens K k) σ τ
  obtain ⟨φ, ρFun, hφ_strict, hρ_lim⟩ :=
    diagonal_subseq_compact ballSet (fun K => isCompact_closedBall _ _) xFun hx_mem
  let ρ : ∀ K : ℕ, LocalObs spec.d (2 * K + 1) := fun K => Matrix.of (ρFun K)
  have hρ_dens : ∀ K, IsDensityMatrix (ρ K) := by
    intro K
    have hcont_entry : ∀ σ τ, Tendsto (fun k => x K (φ k) σ τ) atTop (nhds (ρ K σ τ)) := by
      intro σ τ
      have hc : Continuous (fun M : (Fin (2 * K + 1) → Fin spec.d) → (Fin (2 * K + 1) → Fin spec.d) → ℂ => M σ τ) :=
        (continuous_apply τ).comp (continuous_apply σ)
      exact (hc.tendsto (ρFun K)).comp (hρ_lim K)
    constructor
    · rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨?_, fun v => ?_⟩
      · ext σ τ
        have h1 : Tendsto (fun k => star (x K (φ k) τ σ)) atTop (nhds (star (ρ K τ σ))) :=
          continuous_star.tendsto _ |>.comp (hcont_entry τ σ)
        have h2 := hcont_entry σ τ
        have heq : (fun k => star (x K (φ k) τ σ)) = (fun k => x K (φ k) σ τ) := by
          ext k
          have hh := congrFun (congrFun (hx_dens K (φ k)).1.isHermitian.eq σ) τ
          simpa [Matrix.conjTranspose_apply] using hh
        rw [heq] at h1
        exact tendsto_nhds_unique h1 h2
      · have hq_tend : Tendsto (fun k => star v ⬝ᵥ (x K (φ k) *ᵥ v)) atTop (nhds (star v ⬝ᵥ (ρ K *ᵥ v))) := by
          simp only [dotProduct, Matrix.mulVec]
          exact tendsto_finset_sum _ (fun σ _ => tendsto_const_nhds.mul
            (tendsto_finset_sum _ (fun τ _ => (hcont_entry σ τ).mul tendsto_const_nhds)))
        have hre_tend : Tendsto (fun k => (star v ⬝ᵥ (x K (φ k) *ᵥ v)).re) atTop (nhds (star v ⬝ᵥ (ρ K *ᵥ v)).re) :=
          (Complex.continuous_re.tendsto _).comp hq_tend
        have him_tend : Tendsto (fun k => (star v ⬝ᵥ (x K (φ k) *ᵥ v)).im) atTop (nhds (star v ⬝ᵥ (ρ K *ᵥ v)).im) :=
          (Complex.continuous_im.tendsto _).comp hq_tend
        have hre_nn : 0 ≤ (star v ⬝ᵥ (ρ K *ᵥ v)).re :=
          ge_of_tendsto' hre_tend (fun k => (Complex.le_def.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.mp (hx_dens K (φ k)).1).2 v)).1)
        have him_0 : (star v ⬝ᵥ (ρ K *ᵥ v)).im = 0 := by
          have hconst : (fun k => (star v ⬝ᵥ (x K (φ k) *ᵥ v)).im) = fun _ => 0 := by
            ext k; exact (Complex.le_def.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.mp (hx_dens K (φ k)).1).2 v)).2.symm
          rw [hconst] at him_tend
          exact tendsto_nhds_unique him_tend tendsto_const_nhds
        rw [Complex.le_def]; exact ⟨hre_nn, him_0.symm⟩
    · have htr_tend : Tendsto (fun k => Matrix.trace (x K (φ k))) atTop (nhds (Matrix.trace (ρ K))) := by
        unfold Matrix.trace Matrix.diag
        exact tendsto_finset_sum _ (fun σ _ => hcont_entry σ σ)
      have hconst : (fun k => Matrix.trace (x K (φ k))) = fun _ => 1 := by
        ext k; exact (hx_dens K (φ k)).2
      rw [hconst] at htr_tend
      exact tendsto_nhds_unique htr_tend tendsto_const_nhds
  have heval_tend : ∀ K (A : LocalObs spec.d (2 * K + 1)),
      Tendsto (fun k => densityEval (x K (φ k)) A) atTop (nhds (densityEval (ρ K) A)) := by
    intro K A
    unfold densityEval Matrix.trace Matrix.diag
    simp only [Matrix.mul_apply]
    refine tendsto_finset_sum _ (fun σ _ => tendsto_finset_sum _ (fun τ _ => ?_))
    exact (((continuous_apply τ).comp (continuous_apply σ)).tendsto (ρFun K) |>.comp (hρ_lim K)).mul
      tendsto_const_nhds
  have hρ_cons : ∀ (K₁ K₂ : ℕ) (h : K₁ ≤ K₂) (A : LocalObs spec.d (2 * K₁ + 1)),
      densityEval (ρ K₂) (embedSubinterval (K₂ - K₁) (by omega) A) = densityEval (ρ K₁) A := by
    intro K₁ K₂ h A
    have ht1 := heval_tend K₂ (embedSubinterval (K₂ - K₁) (by omega) A)
    have ht2 := heval_tend K₁ A
    obtain ⟨k₀, hk₀⟩ := hK_ev K₂
    have hev : ∀ᶠ k in atTop,
        densityEval (x K₂ (φ k)) (embedSubinterval (K₂ - K₁) (by omega) A) =
        densityEval (x K₁ (φ k)) A := by
      filter_upwards [eventually_ge_atTop k₀] with k hk
      have h2m : K₂ ≤ 2 * mSeq (φ k) := hk₀ (φ k) (le_trans hk (hφ_strict.id_le k))
      have h1m : K₁ ≤ 2 * mSeq (φ k) := le_trans h h2m
      dsimp only [x]
      rw [dif_pos h2m, dif_pos h1m, densityEval_restrictSubinterval, densityEval_restrictSubinterval,
        embedSubinterval_comp]
      congr 1
      have hoff : (2 * mSeq (φ k) - K₂) + (K₂ - K₁) = 2 * mSeq (φ k) - K₁ := by omega
      ext σ τ; simp [embedSubinterval, hoff]
    exact tendsto_nhds_unique (ht1.congr' hev) ht2
  let ω₀ := stateOfConsistentDensities ρ hρ_dens hρ_cons
  -- Pass Eq. (14) to the limit for every local `(a, len, X)` using `embedSubinterval` directly!
  have hω₀_eq14 : ∀ (a : ℤ) (len : ℕ) (X : LocalObs spec.d len),
      (localEnergy spec ω₀ a len X).im = 0 ∧
      u * localVariance ω₀ a len X ≤ (localEnergy spec ω₀ a len X).re := by
    intro a len X
    let M : ℕ := max (a.natAbs + len) spec.r
    let K₀ : ℕ := 2 * M
    have hM_r : spec.r ≤ M := le_max_right _ _
    let lPad : ℕ := (a + (M : ℤ)).toNat
    have hlPad : lPad + len ≤ 2 * M + 1 := by dsimp only [lPad, M]; omega
    let XM : LocalObs spec.d (2 * M + 1) := embedSubinterval lPad hlPad X
    let XMe : LocalObs spec.d (2 * K₀ + 1) := embedSubinterval M (by dsimp only [K₀]; omega) XM
    let commK₀ (p : LocalObs spec.d spec.r) : LocalObs spec.d (2 * K₀ + 1) :=
      let H_M : LocalObs spec.d (2 * K₀ + 1) :=
        ∑ j : Fin (2 * M + spec.r),
          embedSubinterval (M - (spec.r - 1) + j.val) (by have := j.isLt; have := spec.hr; dsimp only [K₀]; omega) p
      XMeᴴ * (H_M * XMe - XMe * H_M)
    have hX_id : ω₀.eval a len X = densityEval (ρ K₀) XMe := by
      rw [stateOfConsistentDensities_eval_eq ρ hρ_dens hρ_cons K₀ a len (by dsimp only [K₀, M]; omega)
        (by dsimp only [K₀, M]; omega) X]
      dsimp only [XMe, XM]
      rw [embedSubinterval_comp]
      congr 1
      have hoff : M + lPad = (a + (K₀ : ℤ)).toNat := by dsimp only [K₀, lPad, M]; omega
      ext σ τ; simp [embedSubinterval, hoff]
    have hXX_id : ω₀.eval a len (Xᴴ * X) = densityEval (ρ K₀) (XMeᴴ * XMe) := by
      have hM1 : a.natAbs + len ≤ M := le_max_left _ _
      rw [stateOfConsistentDensities_eval_eq ρ hρ_dens hρ_cons K₀ a len (by dsimp only [K₀]; omega)
        (by dsimp only [K₀]; omega) (Xᴴ * X)]
      dsimp only [XMe, XM]
      rw [embedSubinterval_comp, embedSubinterval_mul, ← embedSubinterval_conjTranspose]
      congr 1
      have hoff : (a + (K₀ : ℤ)).toNat = M + lPad := by dsimp only [K₀, lPad]; omega
      have hb1 : (a + (K₀ : ℤ)).toNat + len ≤ 2 * K₀ + 1 := by dsimp only [K₀]; omega
      have hb2 : (M + lPad) + len ≤ 2 * K₀ + 1 := by have := hlPad; dsimp only [K₀]; omega
      have hsame : embedSubinterval (len := 2 * K₀ + 1) (a + (K₀ : ℤ)).toNat hb1 X =
          embedSubinterval (len := 2 * K₀ + 1) (M + lPad) hb2 X :=
        embedSubinterval_congr hoff hb1 hb2 X
      rw [hsame]
    have hE_id : localEnergy spec ω₀ a len X = densityEval (ρ K₀) (commK₀ spec.p) := by
      unfold localEnergy
      rw [stateOfConsistentDensities_eval_eq ρ hρ_dens hρ_cons K₀
        (a - ↑(spec.r - 1)) ((spec.r - 1) + len + (spec.r - 1))
        (by dsimp only [K₀, M]; have := spec.hr; omega)
        (by dsimp only [K₀, M]; have := spec.hr; omega)]
      congr 1
      let lp := (a - ↑(spec.r - 1) + (K₀ : ℤ)).toNat
      have hlp_b : lp + ((spec.r - 1) + len + (spec.r - 1)) ≤ 2 * K₀ + 1 := by
        dsimp only [lp, K₀, M]; have := spec.hr; omega
      have hXMe_lift : embedSubinterval lp hlp_b (shiftEmbed (spec.r - 1) len (spec.r - 1) X) = XMe := by
        rw [shiftEmbed_eq_embedSubinterval, embedSubinterval_comp]
        dsimp only [XMe, XM]
        rw [embedSubinterval_comp]
        have hoff : lp + (spec.r - 1) = M + lPad := by dsimp only [lp, lPad, K₀, M]; have := spec.hr; omega
        ext σ τ; simp [embedSubinterval, hoff]
      dsimp only [localCommutator, commK₀]
      rw [embedSubinterval_mul, ← embedSubinterval_conjTranspose, embedSubinterval_sub,
        embedSubinterval_mul, embedSubinterval_mul, hXMe_lift]
      congr 1
      cases len with
      | zero =>
        have hscalar : ∃ c : ℂ, XMe = c • (1 : LocalObs spec.d (2 * K₀ + 1)) := by
          refine ⟨X Fin.elim0 Fin.elim0, ?_⟩
          dsimp only [XMe, XM]; rw [embedSubinterval_comp]
          ext σ τ; unfold embedSubinterval
          by_cases hστ : σ = τ
          · subst hστ; simp; congr 1 <;> (funext j; exact Fin.elim0 j)
          · rw [Matrix.smul_apply, Matrix.one_apply_ne hστ, smul_zero]
            have hnot : ¬ ∀ k : Fin (2 * K₀ + 1), (k.val < M + lPad ∨ M + lPad + 0 ≤ k.val) → σ k = τ k := by
              intro h; apply hστ; funext k; exact h k (by omega)
            rw [if_neg hnot]
        obtain ⟨c, hc⟩ := hscalar
        rw [hc]; simp [Matrix.mul_smul, Matrix.smul_mul]
      | succ len' =>
        unfold meetingHam
        rw [embedSubinterval_sum]
        simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
        let active : Finset (Fin (2 * M + spec.r)) :=
          (Finset.univ : Finset (Fin (len' + spec.r))).map
            ⟨fun j => ⟨lPad + j.val, by have := j.isLt; dsimp only [lPad, M]; omega⟩,
             fun j₁ j₂ h => Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega)⟩
        have hzero_out : ∀ j : Fin (2 * M + spec.r), j ∉ active →
            embedSubinterval (M - (spec.r - 1) + j.val) (by have := j.isLt; have := spec.hr; dsimp only [K₀]; omega) spec.p * XMe -
            XMe * embedSubinterval (M - (spec.r - 1) + j.val) (by have := j.isLt; have := spec.hr; dsimp only [K₀]; omega) spec.p = 0 := by
          intro j hj
          have hdisj : (M - (spec.r - 1) + j.val) + spec.r ≤ M + lPad ∨
              (M + lPad) + (len' + 1) ≤ M - (spec.r - 1) + j.val := by
            by_contra hcontr; push Not at hcontr
            have hr := spec.hr; have hjlt := j.isLt
            apply hj; rw [Finset.mem_map]
            refine ⟨⟨j.val - lPad, by have := hlPad; omega⟩, Finset.mem_univ _, ?_⟩
            apply Fin.ext; change lPad + (j.val - lPad) = j.val; omega
          have hXMe_eq : XMe = embedSubinterval (M + lPad) (by have := hlPad; dsimp only [K₀]; omega) X := by
            dsimp only [XMe, XM]; exact embedSubinterval_comp _ _ _ _ _
          rw [hXMe_eq]
          exact sub_eq_zero.mpr (embedSubinterval_comm_of_disjoint _ _ _ _ hdisj spec.p X)
        symm
        rw [← Finset.sum_subset (Finset.subset_univ active) (fun j _ hj => hzero_out j hj)]
        rw [Finset.sum_map]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [embedSubinterval_comp]
        have hM1 : a.natAbs + (len' + 1) ≤ M := le_max_left _ _
        have hoff : M - (spec.r - 1) + (lPad + j.val) = lp + j.val := by
          dsimp only [lp, lPad, K₀]; have := spec.hr; omega
        have hb1 : M - (spec.r - 1) + (lPad + j.val) + spec.r ≤ 2 * K₀ + 1 := by
          have := j.isLt; have := hlPad; have := spec.hr; dsimp only [K₀]; omega
        have hb2 : (lp + j.val) + spec.r ≤ 2 * K₀ + 1 := by
          have := j.isLt; have := spec.hr; dsimp only [lp, K₀]; omega
        have hteq : embedSubinterval (len := 2 * K₀ + 1) (M - (spec.r - 1) + (lPad + j.val)) hb1 spec.p =
            embedSubinterval (len := 2 * K₀ + 1) (lp + j.val) hb2 spec.p :=
          embedSubinterval_congr hoff hb1 hb2 spec.p
        change embedSubinterval (M - (spec.r - 1) + (lPad + j.val)) _ spec.p * XMe -
            XMe * embedSubinterval (M - (spec.r - 1) + (lPad + j.val)) _ spec.p = _
        rw [hteq]
    -- For every `k` with `M ≤ mSeq (φ k)`, apply `hα_eq14 (φ k)` to `embedSubinterval (m_k - M) _ XM`!
    obtain ⟨k₁, hk₁⟩ := (Filter.tendsto_atTop_atTop.mp hm_top) M
    have hfin_eq14 : ∀ k ≥ k₁,
        (densityEval (x K₀ (φ k)) (commK₀ (pSeq (φ k)))).im = 0 ∧
        u * ((densityEval (x K₀ (φ k)) (XMeᴴ * XMe)).re - ‖densityEval (x K₀ (φ k)) XMe‖ ^ 2) ≤
          (densityEval (x K₀ (φ k)) (commK₀ (pSeq (φ k)))).re := by
      intro k hk
      have hmk : M ≤ mSeq (φ k) := hk₁ (φ k) (le_trans hk (hφ_strict.id_le k))
      have hK₀_le : K₀ ≤ 2 * mSeq (φ k) := by dsimp only [K₀]; omega
      let m_k := mSeq (φ k)
      let dM : ℕ := m_k - M
      let Xbig : LocalObs spec.d (2 * m_k + 1) := embedSubinterval dM (by dsimp only [dM]; omega) XM
      have hstep := hα_eq14 (φ k) Xbig
      have hx_eq : x K₀ (φ k) = restrictSubinterval (2 * m_k - K₀) (by dsimp only [K₀, m_k]; omega) (αSeq (φ k)) := by
        dsimp only [x]; rw [dif_pos hK₀_le]
      rw [hx_eq, densityEval_restrictSubinterval, densityEval_restrictSubinterval, densityEval_restrictSubinterval]
      have hXbig_lift : embedSubinterval (2 * m_k - K₀) (by dsimp only [K₀, m_k]; omega) XMe =
          shiftEmbed m_k (2 * m_k + 1) m_k Xbig := by
        have hbL1 : M + (2 * M + 1) ≤ 2 * K₀ + 1 := by dsimp only [K₀]; omega
        have hbL2 : (2 * m_k - K₀) + (2 * K₀ + 1) ≤ m_k + (2 * m_k + 1) + m_k := by
          have := hmk; dsimp only [K₀, m_k]; omega
        have hbR1 : dM + (2 * M + 1) ≤ 2 * m_k + 1 := by have := hmk; dsimp only [dM, m_k]; omega
        have hbR2 : m_k + (2 * m_k + 1) ≤ m_k + (2 * m_k + 1) + m_k := by omega
        have hL : embedSubinterval (2 * m_k - K₀) hbL2 XMe =
            embedSubinterval (len := m_k + (2 * m_k + 1) + m_k) ((2 * m_k - K₀) + M) (by omega) XM :=
          embedSubinterval_comp M hbL1 (2 * m_k - K₀) hbL2 XM
        have hR : shiftEmbed m_k (2 * m_k + 1) m_k Xbig =
            embedSubinterval (len := m_k + (2 * m_k + 1) + m_k) (m_k + dM) (by omega) XM := by
          rw [shiftEmbed_eq_embedSubinterval]
          exact embedSubinterval_comp dM hbR1 m_k hbR2 XM
        have hoff : (2 * m_k - K₀) + M = m_k + dM := by have := hmk; dsimp only [K₀, dM, m_k]; omega
        rw [hL, hR]
        exact embedSubinterval_congr hoff _ _ XM
      have hXX_lift : embedSubinterval (2 * m_k - K₀) (by dsimp only [K₀, m_k]; omega) (XMeᴴ * XMe) =
          (shiftEmbed m_k (2 * m_k + 1) m_k Xbig)ᴴ * shiftEmbed m_k (2 * m_k + 1) m_k Xbig := by
        rw [embedSubinterval_mul, ← embedSubinterval_conjTranspose, hXbig_lift]
      have hcomm_lift : embedSubinterval (2 * m_k - K₀) (by dsimp only [K₀, m_k]; omega) (commK₀ (pSeq (φ k))) =
          (shiftEmbed m_k (2 * m_k + 1) m_k Xbig)ᴴ *
          commOnI spec.d spec.r m_k spec.hr (hm_ge (φ k)) (pSeq (φ k)) Xbig := by
        dsimp only [commK₀, commOnI, meetingHamOnI]
        rw [embedSubinterval_mul, ← embedSubinterval_conjTranspose, embedSubinterval_sub,
          embedSubinterval_mul, embedSubinterval_mul, hXbig_lift, embedSubinterval_sum]
        congr 1
        simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
        let active : Finset (Fin (2 * m_k + spec.r)) :=
          (Finset.univ : Finset (Fin (2 * M + spec.r))).map
            ⟨fun j => ⟨dM + j.val, by have := j.isLt; dsimp only [dM, m_k]; omega⟩,
             fun j₁ j₂ h => Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega)⟩
        have hzero_out : ∀ j : Fin (2 * m_k + spec.r), j ∉ active →
            embedSubinterval (m_k - (spec.r - 1) + j.val) (commOnI_bound spec.hr (hm_ge (φ k)) j) (pSeq (φ k)) *
              shiftEmbed m_k (2 * m_k + 1) m_k Xbig -
            shiftEmbed m_k (2 * m_k + 1) m_k Xbig *
              embedSubinterval (m_k - (spec.r - 1) + j.val) (commOnI_bound spec.hr (hm_ge (φ k)) j) (pSeq (φ k)) = 0 := by
          intro j hj
          have hdisj : (m_k - (spec.r - 1) + j.val) + spec.r ≤ m_k + dM ∨
              (m_k + dM) + (2 * M + 1) ≤ m_k - (spec.r - 1) + j.val := by
            by_contra hc; push Not at hc
            have hr := spec.hr; have hjlt := j.isLt
            apply hj; rw [Finset.mem_map]
            refine ⟨⟨j.val - dM, by dsimp only [dM] at hc ⊢; omega⟩, Finset.mem_univ _, ?_⟩
            apply Fin.ext; change dM + (j.val - dM) = j.val; omega
          have hXbig_sub : shiftEmbed m_k (2 * m_k + 1) m_k Xbig =
              embedSubinterval (m_k + dM) (by dsimp only [dM]; omega) XM := by
            dsimp only [Xbig]; rw [shiftEmbed_eq_embedSubinterval, embedSubinterval_comp]
          rw [hXbig_sub]
          exact sub_eq_zero.mpr (embedSubinterval_comm_of_disjoint _ _ _ _ hdisj (pSeq (φ k)) XM)
        symm
        rw [← Finset.sum_subset (Finset.subset_univ active) (fun j _ hj => hzero_out j hj)]
        rw [Finset.sum_map]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [embedSubinterval_comp]
        have hoff : m_k - (spec.r - 1) + (dM + j.val) = (2 * m_k - K₀) + (M - (spec.r - 1) + j.val) := by
          dsimp only [dM, K₀, m_k]; have := spec.hr; omega
        have hteq : embedSubinterval (m_k - (spec.r - 1) + (dM + j.val))
            (commOnI_bound spec.hr (hm_ge (φ k)) ⟨dM + j.val, by have := j.isLt; dsimp only [dM]; omega⟩) (pSeq (φ k)) =
            embedSubinterval ((2 * m_k - K₀) + (M - (spec.r - 1) + j.val))
            (by have := j.isLt; have := spec.hr; dsimp only [K₀, m_k]; omega) (pSeq (φ k)) := by
          ext σ τ; simp [embedSubinterval, hoff]
        change embedSubinterval (m_k - (spec.r - 1) + (dM + j.val)) _ (pSeq (φ k)) * _ -
            _ * embedSubinterval (m_k - (spec.r - 1) + (dM + j.val)) _ (pSeq (φ k)) = _
        rw [hteq]
      rw [hcomm_lift, hXbig_lift, hXX_lift]
      exact hstep
    -- Pass to the limit `k → ∞`!
    have hE_tend : Tendsto (fun k => densityEval (x K₀ (φ k)) (commK₀ (pSeq (φ k))))
        atTop (nhds (densityEval (ρ K₀) (commK₀ spec.p))) := by
      have hp_phi : Tendsto (fun k => pSeq (φ k)) atTop (nhds spec.p) :=
        hp_lim.comp hφ_strict.tendsto_atTop
      have hcomm_cont : Continuous (fun p : (Fin spec.r → Fin spec.d) → (Fin spec.r → Fin spec.d) → ℂ =>
          (commK₀ p : (Fin (2 * K₀ + 1) → Fin spec.d) → (Fin (2 * K₀ + 1) → Fin spec.d) → ℂ)) := by
        refine continuous_pi (fun σ => continuous_pi (fun τ => ?_))
        dsimp only [commK₀]
        simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.sum_apply]
        refine continuous_finset_sum _ (fun ρ₁ _ => continuous_const.mul
          (Continuous.sub
            (continuous_finset_sum _ (fun ρ₂ _ =>
              (continuous_finset_sum _ (fun j _ => by
                dsimp only [embedSubinterval]
                split_ifs
                · exact (continuous_apply _).comp (continuous_apply _)
                · exact continuous_const)).mul continuous_const))
            (continuous_finset_sum _ (fun ρ₂ _ =>
              continuous_const.mul (continuous_finset_sum _ (fun j _ => by
                dsimp only [embedSubinterval]
                split_ifs
                · exact (continuous_apply _).comp (continuous_apply _)
                · exact continuous_const))))))
      have hC_tend : Tendsto (fun k => (commK₀ (pSeq (φ k)) :
            (Fin (2 * K₀ + 1) → Fin spec.d) → (Fin (2 * K₀ + 1) → Fin spec.d) → ℂ))
          atTop (nhds (commK₀ spec.p)) :=
        hcomm_cont.tendsto spec.p |>.comp hp_phi
      unfold densityEval Matrix.trace Matrix.diag
      simp only [Matrix.mul_apply]
      refine tendsto_finset_sum _ (fun σ _ => tendsto_finset_sum _ (fun τ _ => ?_))
      exact (((continuous_apply τ).comp (continuous_apply σ)).tendsto (ρFun K₀) |>.comp (hρ_lim K₀)).mul
        (((continuous_apply σ).comp (continuous_apply τ)).tendsto (commK₀ spec.p) |>.comp hC_tend)
    have hX_tend := heval_tend K₀ XMe
    have hXX_tend := heval_tend K₀ (XMeᴴ * XMe)
    rw [hE_id, localVariance, hXX_id, hX_id]
    constructor
    · have him_tend := Complex.continuous_im.tendsto _ |>.comp hE_tend
      have hev0 : ∀ᶠ k in atTop, (densityEval (x K₀ (φ k)) (commK₀ (pSeq (φ k)))).im = 0 := by
        filter_upwards [eventually_ge_atTop k₁] with k hk; exact (hfin_eq14 k hk).1
      exact tendsto_nhds_unique (him_tend.congr' hev0) tendsto_const_nhds
    · have hLHS_tend : Tendsto (fun k => u * ((densityEval (x K₀ (φ k)) (XMeᴴ * XMe)).re -
          ‖densityEval (x K₀ (φ k)) XMe‖ ^ 2)) atTop
          (nhds (u * ((densityEval (ρ K₀) (XMeᴴ * XMe)).re - ‖densityEval (ρ K₀) XMe‖ ^ 2))) :=
        tendsto_const_nhds.mul
          ((Complex.continuous_re.tendsto _ |>.comp hXX_tend).sub
            ((continuous_norm.tendsto _ |>.comp hX_tend).pow 2))
      have hRHS_tend := Complex.continuous_re.tendsto _ |>.comp hE_tend
      refine le_of_tendsto_of_tendsto hLHS_tend hRHS_tend ?_
      filter_upwards [eventually_ge_atTop k₁] with k hk
      exact (hfin_eq14 k hk).2
  have hgs : IsGroundState spec ω₀ := by
    intro a len X
    have h14 := hω₀_eq14 a len X
    have hv_nn := localVariance_nonneg ω₀ a len X
    exact ⟨h14.1, le_trans (mul_nonneg hu hv_nn) h14.2⟩
  have hset_ne : { v : ℝ | ∃ (a : ℤ) (len : ℕ) (X : LocalObs spec.d len),
      0 < localVariance ω₀ a len X ∧ v = (localEnergy spec ω₀ a len X).re / localVariance ω₀ a len X }.Nonempty := by
    have hd2 : 2 ≤ spec.d := spec.hd
    let s0 : Fin 1 → Fin spec.d := fun _ => ⟨0, by omega⟩
    let s1 : Fin 1 → Fin spec.d := fun _ => ⟨1, by omega⟩
    have hs01 : s0 ≠ s1 := fun h => by
      have := congrArg Fin.val (congrFun h 0); dsimp only [s0, s1] at this; omega
    let P0 : LocalObs spec.d 1 := Matrix.single s0 s0 1
    let P1 : LocalObs spec.d 1 := Matrix.single s1 s1 1
    by_cases hvar0 : 0 < localVariance ω₀ 0 1 P0
    · exact ⟨_, 0, 1, P0, hvar0, rfl⟩
    · have hp0_sq : P0ᴴ * P0 = P0 := by
        ext σ τ; rw [Matrix.mul_apply]
        simp only [P0, Matrix.conjTranspose_apply, Matrix.single_apply]
        by_cases h1 : s0 = σ ∧ s0 = τ
        · rcases h1 with ⟨rfl, rfl⟩
          rw [if_pos ⟨rfl, rfl⟩, Finset.sum_eq_single s0]
          · simp
          · intro ρ _ hρ; simp [hρ.symm]
          · intro h; exact absurd (Finset.mem_univ s0) h
        · rw [if_neg h1]
          refine Finset.sum_eq_zero (fun ρ _ => ?_)
          by_cases hρ : s0 = ρ
          · subst hρ
            by_cases h2 : s0 = σ
            · subst h2
              have h3 : s0 ≠ τ := fun h => h1 ⟨rfl, h⟩
              simp [h3]
            · simp [h2]
          · simp [hρ]
      have hP0_re_nn : 0 ≤ (ω₀.eval 0 1 P0).re ∧ (ω₀.eval 0 1 P0).im = 0 := by
        have h := ω₀.map_pos 0 1 P0; rw [hp0_sq] at h; exact ⟨h.2, h.1⟩
      have hP0_val : (ω₀.eval 0 1 P0).re = 0 ∨ (ω₀.eval 0 1 P0).re = 1 := by
        have hv0 : localVariance ω₀ 0 1 P0 = 0 :=
          le_antisymm (not_lt.mp hvar0) (localVariance_nonneg ω₀ 0 1 P0)
        unfold localVariance at hv0
        rw [hp0_sq] at hv0
        have hnorm : ‖ω₀.eval 0 1 P0‖ ^ 2 = (ω₀.eval 0 1 P0).re ^ 2 := by
          rw [Complex.sq_norm, Complex.normSq_apply, hP0_re_nn.2]; ring
        rw [hnorm] at hv0
        have hfac : (ω₀.eval 0 1 P0).re * (1 - (ω₀.eval 0 1 P0).re) = 0 := by linarith
        rcases mul_eq_zero.mp hfac with h0 | h1
        · exact Or.inl h0
        · exact Or.inr (by linarith)
      have hflip_var : ∀ (σ τ : Fin 1 → Fin spec.d), σ ≠ τ →
          (ω₀.eval 0 1 (Matrix.single τ τ 1)).re = 0 →
          0 < (ω₀.eval 0 1 (Matrix.single σ σ 1)).re →
          0 < localVariance ω₀ 0 1 (Matrix.single τ σ 1) := by
        intro σ τ hστ hτ0 hσpos
        let X : LocalObs spec.d 1 := Matrix.single τ σ 1
        have hXX : Xᴴ * X = Matrix.single σ σ 1 := by
          ext a b; rw [Matrix.mul_apply]
          simp only [X, Matrix.conjTranspose_apply, Matrix.single_apply]
          by_cases hab : σ = a ∧ σ = b
          · rcases hab with ⟨rfl, rfl⟩
            rw [if_pos ⟨rfl, rfl⟩, Finset.sum_eq_single τ]
            · simp
            · intro ρ _ hρ; simp [hρ.symm]
            · intro h; exact absurd (Finset.mem_univ τ) h
          · rw [if_neg hab]
            refine Finset.sum_eq_zero (fun ρ _ => ?_)
            by_cases hρ : τ = ρ
            · subst hρ
              by_cases h2 : σ = a
              · subst h2
                have h3 : σ ≠ b := fun h => hab ⟨rfl, h⟩
                simp [h3]
              · simp [h2]
            · simp [hρ]
        have hXX' : X * Xᴴ = Matrix.single τ τ 1 := by
          ext a b; rw [Matrix.mul_apply]
          simp only [X, Matrix.conjTranspose_apply, Matrix.single_apply]
          by_cases hab : τ = a ∧ τ = b
          · rcases hab with ⟨rfl, rfl⟩
            rw [if_pos ⟨rfl, rfl⟩, Finset.sum_eq_single σ]
            · simp
            · intro ρ _ hρ; simp [hρ.symm]
            · intro h; exact absurd (Finset.mem_univ σ) h
          · rw [if_neg hab]
            refine Finset.sum_eq_zero (fun ρ _ => ?_)
            by_cases hρ : σ = ρ
            · subst hρ
              by_cases h2 : τ = a
              · subst h2
                have h3 : τ ≠ b := fun h => hab ⟨rfl, h⟩
                simp [h3]
              · simp [h2]
            · simp [hρ]
        have hX0 : ω₀.eval 0 1 X = 0 := by
          have hv := localVariance_nonneg ω₀ 0 1 Xᴴ
          unfold localVariance at hv
          rw [Matrix.conjTranspose_conjTranspose, hXX', hτ0, ω₀.map_conjTranspose, norm_star] at hv
          have hnorm0 : ‖ω₀.eval 0 1 X‖ = 0 := by nlinarith [norm_nonneg (ω₀.eval 0 1 X)]
          exact norm_eq_zero.mp hnorm0
        unfold localVariance
        rw [hXX, hX0, norm_zero]
        linarith
      rcases hP0_val with h0 | h1
      · have hsum1 : ∑ σ : Fin 1 → Fin spec.d, (ω₀.eval 0 1 (Matrix.single σ σ 1)).re = 1 := by
          have h := congrArg Complex.re (stateDensityMatrix_isDensityMatrix ω₀ 0 1).2
          simpa [Matrix.trace, Matrix.diag, stateDensityMatrix, Complex.re_sum] using h
        have hex : ∃ σ : Fin 1 → Fin spec.d, 0 < (ω₀.eval 0 1 (Matrix.single σ σ 1)).re := by
          by_contra hall; push Not at hall
          have hle0 : ∑ σ : Fin 1 → Fin spec.d, (ω₀.eval 0 1 (Matrix.single σ σ 1)).re ≤ 0 :=
            Finset.sum_nonpos (fun σ _ => hall σ)
          linarith
        obtain ⟨σ, hσpos⟩ := hex
        have hσne : σ ≠ s0 := fun heq => by rw [heq] at hσpos; linarith
        exact ⟨_, 0, 1, Matrix.single s0 σ 1, hflip_var σ s0 hσne h0 hσpos, rfl⟩
      · have hdiag_nn : ∀ σ : Fin 1 → Fin spec.d, 0 ≤ (ω₀.eval 0 1 (Matrix.single σ σ 1)).re := by
          intro σ
          have h := (Matrix.posSemidef_iff_dotProduct_mulVec.mp (stateDensityMatrix_isDensityMatrix ω₀ 0 1).1).2 (Pi.single σ 1)
          have hv : star (Pi.single σ (1 : ℂ)) ⬝ᵥ (stateDensityMatrix ω₀ 0 1 *ᵥ Pi.single σ 1) =
              ω₀.eval 0 1 (Matrix.single σ σ 1) := by
            simp [stateDensityMatrix, dotProduct, Matrix.mulVec, Pi.single_apply]
          rw [hv] at h
          exact (Complex.le_def.mp h).1
        have hsum1 : ∑ σ : Fin 1 → Fin spec.d, (ω₀.eval 0 1 (Matrix.single σ σ 1)).re = 1 := by
          have h := congrArg Complex.re (stateDensityMatrix_isDensityMatrix ω₀ 0 1).2
          simpa [Matrix.trace, Matrix.diag, stateDensityMatrix, Complex.re_sum] using h
        have hP1_0 : (ω₀.eval 0 1 P1).re = 0 := by
          have hle : (ω₀.eval 0 1 P0).re + (ω₀.eval 0 1 P1).re ≤
              ∑ σ : Fin 1 → Fin spec.d, (ω₀.eval 0 1 (Matrix.single σ σ 1)).re := by
            have hsub : ({s0, s1} : Finset (Fin 1 → Fin spec.d)) ⊆ Finset.univ := Finset.subset_univ _
            have hsum_pair : ∑ σ ∈ ({s0, s1} : Finset _), (ω₀.eval 0 1 (Matrix.single σ σ 1)).re =
                (ω₀.eval 0 1 P0).re + (ω₀.eval 0 1 P1).re := by
              rw [Finset.sum_pair hs01]
            rw [← hsum_pair]
            exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun σ _ _ => hdiag_nn σ)
          linarith [hdiag_nn s1]
        exact ⟨_, 0, 1, Matrix.single s1 s0 1, hflip_var s0 s1 hs01 hP1_0 (by linarith), rfl⟩
  have hbulk_ge : u ≤ bulkGap spec ω₀ := by
    refine le_csInf hset_ne ?_
    rintro v ⟨a, len, X, hvar, rfl⟩
    exact (le_div_iff₀ hvar).mpr (hω₀_eq14 a len X).2
  refine ⟨ω₀, φ, hφ_strict, hgs, hbulk_ge, fun m hm => ?_⟩
  obtain ⟨k₀, hk₀⟩ := (Filter.tendsto_atTop_atTop.mp hm_top) m
  have hm_shift : ∀ k : ℕ, m ≤ mSeq (φ (k + k₀)) := fun k =>
    hk₀ (φ (k + k₀)) (le_trans (by omega : k₀ ≤ k + k₀) (hφ_strict.id_le (k + k₀)))
  let βSeq : ℕ → LocalObs spec.d (m + (2 * m + 1) + m) := fun k =>
    restrictSubinterval (2 * mSeq (φ (k + k₀)) - 2 * m)
      (by have := hm_shift k; omega) (αSeq (φ (k + k₀)))
  refine ⟨k₀, hm_shift, fun k => ?_, ?_⟩
  · refine ⟨restrictSubinterval_isDensityMatrix _ _ (hα_dens (φ (k + k₀))), fun X => ?_⟩
    let m_k := mSeq (φ (k + k₀))
    have hmk : m ≤ m_k := hm_shift k
    let dM := m_k - m
    let Xbig : LocalObs spec.d (2 * m_k + 1) := embedSubinterval dM (by dsimp only [dM]; omega) X
    have hstep := hα_eq14 (φ (k + k₀)) Xbig
    dsimp only [βSeq]
    rw [densityEval_restrictSubinterval, densityEval_restrictSubinterval, densityEval_restrictSubinterval]
    have hX_lift : embedSubinterval (2 * m_k - 2 * m) (by omega) (shiftEmbed m (2 * m + 1) m X) =
        shiftEmbed m_k (2 * m_k + 1) m_k Xbig := by
      rw [shiftEmbed_eq_embedSubinterval, shiftEmbed_eq_embedSubinterval,
        embedSubinterval_comp, embedSubinterval_comp]
      exact embedSubinterval_congr (by dsimp only [dM]; omega) _ _ X
    have hXX_lift : embedSubinterval (2 * m_k - 2 * m) (by omega)
          ((shiftEmbed m (2 * m + 1) m X)ᴴ * shiftEmbed m (2 * m + 1) m X) =
        (shiftEmbed m_k (2 * m_k + 1) m_k Xbig)ᴴ * shiftEmbed m_k (2 * m_k + 1) m_k Xbig := by
      rw [embedSubinterval_mul, ← embedSubinterval_conjTranspose, hX_lift]
    have hcomm_lift : embedSubinterval (2 * m_k - 2 * m) (by omega)
          ((shiftEmbed m (2 * m + 1) m X)ᴴ * commOnI spec.d spec.r m spec.hr hm (pSeq (φ (k + k₀))) X) =
        (shiftEmbed m_k (2 * m_k + 1) m_k Xbig)ᴴ *
          commOnI spec.d spec.r m_k spec.hr (hm_ge (φ (k + k₀))) (pSeq (φ (k + k₀))) Xbig := by
      dsimp only [commOnI, meetingHamOnI]
      rw [embedSubinterval_mul, ← embedSubinterval_conjTranspose, embedSubinterval_sub,
        embedSubinterval_mul, embedSubinterval_mul, hX_lift, embedSubinterval_sum]
      congr 1
      simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
      let active : Finset (Fin (2 * m_k + spec.r)) :=
        (Finset.univ : Finset (Fin (2 * m + spec.r))).map
          ⟨fun j => ⟨dM + j.val, by have := j.isLt; dsimp only [dM]; omega⟩,
           fun j₁ j₂ h => Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega)⟩
      have hzero_out : ∀ j : Fin (2 * m_k + spec.r), j ∉ active →
          embedSubinterval (m_k - (spec.r - 1) + j.val)
            (commOnI_bound spec.hr (hm_ge (φ (k + k₀))) j) (pSeq (φ (k + k₀))) *
            shiftEmbed m_k (2 * m_k + 1) m_k Xbig -
          shiftEmbed m_k (2 * m_k + 1) m_k Xbig *
            embedSubinterval (m_k - (spec.r - 1) + j.val)
            (commOnI_bound spec.hr (hm_ge (φ (k + k₀))) j) (pSeq (φ (k + k₀))) = 0 := by
        intro j hj
        have hdisj : (m_k - (spec.r - 1) + j.val) + spec.r ≤ m_k + dM ∨
            (m_k + dM) + (2 * m + 1) ≤ m_k - (spec.r - 1) + j.val := by
          by_contra hc; push Not at hc
          have hr := spec.hr; have hjlt := j.isLt
          apply hj; rw [Finset.mem_map]
          refine ⟨⟨j.val - dM, by dsimp only [dM] at hc ⊢; omega⟩, Finset.mem_univ _, ?_⟩
          apply Fin.ext; change dM + (j.val - dM) = j.val; omega
        have hXbig_sub : shiftEmbed m_k (2 * m_k + 1) m_k Xbig =
            embedSubinterval (m_k + dM) (by dsimp only [dM]; omega) X := by
          dsimp only [Xbig]; rw [shiftEmbed_eq_embedSubinterval, embedSubinterval_comp]
        rw [hXbig_sub]
        exact sub_eq_zero.mpr (embedSubinterval_comm_of_disjoint _ _ _ _ hdisj (pSeq (φ (k + k₀))) X)
      symm
      rw [← Finset.sum_subset (Finset.subset_univ active) (fun j _ hj => hzero_out j hj)]
      rw [Finset.sum_map]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [embedSubinterval_comp]
      have hoff : m_k - (spec.r - 1) + (dM + j.val) = (2 * m_k - 2 * m) + (m - (spec.r - 1) + j.val) := by
        dsimp only [dM]; have := spec.hr; omega
      have hteq := embedSubinterval_congr hoff
        (commOnI_bound spec.hr (hm_ge (φ (k + k₀))) ⟨dM + j.val, by have := j.isLt; dsimp only [dM]; omega⟩)
        (by have := j.isLt; have := spec.hr; omega) (pSeq (φ (k + k₀)))
      change embedSubinterval (m_k - (spec.r - 1) + (dM + j.val)) _ (pSeq (φ (k + k₀))) * _ -
          _ * embedSubinterval (m_k - (spec.r - 1) + (dM + j.val)) _ (pSeq (φ (k + k₀))) = _
      rw [hteq]
    rw [hcomm_lift, hX_lift, hXX_lift]
    exact hstep
  · refine tendsto_pi_nhds.mpr (fun σ => tendsto_pi_nhds.mpr (fun τ => ?_))
    let Eτσ : LocalObs spec.d (m + (2 * m + 1) + m) := Matrix.single τ σ 1
    have hE_beta : ∀ k, βSeq k σ τ = densityEval (βSeq k) Eτσ := by
      intro k
      unfold densityEval Matrix.trace Matrix.diag
      simp only [Matrix.mul_apply, Eτσ, Matrix.single_apply]
      rw [Finset.sum_eq_single σ]
      · rw [Finset.sum_eq_single τ]
        · simp
        · intro y _ hy; simp [hy.symm]
        · intro h; exact absurd (Finset.mem_univ τ) h
      · intro x _ hx
        refine Finset.sum_eq_zero (fun y _ => ?_)
        simp [hx.symm]
      · intro h; exact absurd (Finset.mem_univ σ) h
    have hE_lim : stateDensityMatrix ω₀ (-(2 * (m : ℤ))) (m + (2 * m + 1) + m) σ τ =
        densityEval (ρ (2 * m)) (embedSubinterval 0 (by omega) Eτσ) := by
      unfold stateDensityMatrix
      have h1 := stateOfConsistentDensities_eval_eq ρ hρ_dens hρ_cons (2 * m)
        (-(2 * (m : ℤ))) (m + (2 * m + 1) + m) (by omega) (by omega) Eτσ
      change ω₀.eval (-(2 * (m : ℤ))) (m + (2 * m + 1) + m) Eτσ = _
      rw [h1]
      congr 1
      exact embedSubinterval_congr (by omega) _ _ Eτσ
    have hE_x : ∀ k, densityEval (βSeq k) Eτσ =
        densityEval (x (2 * m) (φ (k + k₀))) (embedSubinterval 0 (by omega) Eτσ) := by
      intro k
      have hmk : 2 * m ≤ 2 * mSeq (φ (k + k₀)) := by have := hm_shift k; omega
      dsimp only [βSeq, x]
      rw [dif_pos hmk, densityEval_restrictSubinterval, densityEval_restrictSubinterval,
        embedSubinterval_comp]
      congr 1
    have hshift : Tendsto (fun k : ℕ => densityEval (x (2 * m) (φ (k + k₀))) (embedSubinterval 0 (by omega) Eτσ))
        atTop (nhds (densityEval (ρ (2 * m)) (embedSubinterval 0 (by omega) Eτσ))) :=
      (heval_tend (2 * m) (embedSubinterval 0 (by omega) Eτσ)).comp (tendsto_add_atTop_nat k₀)
    change Tendsto (fun k => βSeq k σ τ) atTop
      (nhds (stateDensityMatrix ω₀ (-(2 * (m : ℤ))) (m + (2 * m + 1) + m) σ τ))
    simpa [hE_beta, hE_lim, hE_x] using hshift

/-- **Diagonal weak-* compactness for Eq. (14)** (wrapper dropping the subsequence `φ`). -/
theorem diagonal_compactness_eq14 (spec : SpinChainSpec) (u : ℝ) (hu : 0 ≤ u)
    (mSeq : ℕ → ℕ) (hm_ge : ∀ k, spec.r ≤ mSeq k) (hm_top : Tendsto mSeq atTop atTop)
    (pSeq : ℕ → LocalObs spec.d spec.r) (hp_lim : Tendsto pSeq atTop (nhds spec.p))
    (αSeq : ∀ k, LocalObs spec.d (mSeq k + (2 * mSeq k + 1) + mSeq k))
    (hα_dens : ∀ k, IsDensityMatrix (αSeq k))
    (hα_eq14 : ∀ k, SatisfiesEq14 spec.d spec.r (mSeq k) spec.hr (hm_ge k) (pSeq k) (αSeq k) u) :
    ∃ ω₀ : InfiniteLineState spec.d, IsGroundState spec ω₀ ∧ u ≤ bulkGap spec ω₀ := by
  obtain ⟨ω₀, _, _, hgs, hgap, _⟩ :=
    diagonal_compactness_eq14_with_subseq spec u hu mSeq hm_ge hm_top pSeq hp_lim αSeq hα_dens hα_eq14
  exact ⟨ω₀, hgs, hgap⟩

/-! ### Part 6: Four Unconditional Pure-Mathlib Corollaries -/

/-- **Unconditional Corollary 1 (Finite Eq. (14) infeasibility under uniqueness):**
If `spec` has a unique ground state `ω` and `bulkGap spec ω < u` (with `0 ≤ u`), then for some
`m > spec.r`, NO density matrix on `m + (2 * m + 1) + m` sites satisfies Eq. (14) at `u`. -/
theorem eq14_infeasible_of_unique_lt (spec : SpinChainSpec) (ω : InfiniteLineState spec.d)
    (hω : IsGroundState spec ω) (huniq : HasUniqueGroundState spec)
    (u : ℝ) (hu_nn : 0 ≤ u) (hu_gt : bulkGap spec ω < u) :
    ∃ (m : ℕ) (hm : spec.r < m),
      ∀ α : LocalObs spec.d (m + (2 * m + 1) + m),
        IsDensityMatrix α → ¬ SatisfiesEq14 spec.d spec.r m spec.hr (le_of_lt hm) spec.p α u := by
  by_contra hno
  push Not at hno
  have hex : ∀ k : ℕ, ∃ α : LocalObs spec.d ((spec.r + 1 + k) + (2 * (spec.r + 1 + k) + 1) + (spec.r + 1 + k)),
      IsDensityMatrix α ∧
      SatisfiesEq14 spec.d spec.r (spec.r + 1 + k) spec.hr (by omega) spec.p α u := by
    intro k
    exact hno (spec.r + 1 + k) (by omega)
  choose αSeq hα_dens hα_eq14 using hex
  have hm_top : Tendsto (fun k : ℕ => spec.r + 1 + k) atTop atTop :=
    tendsto_atTop_mono (fun k => by omega : ∀ k, k ≤ spec.r + 1 + k) tendsto_id
  obtain ⟨ω₀, hω₀, hgap_ge⟩ := diagonal_compactness_eq14 spec u hu_nn
    (fun k => spec.r + 1 + k) (fun k => by omega) hm_top
    (fun _ => spec.p) tendsto_const_nhds αSeq hα_dens hα_eq14
  obtain ⟨ω', _, hunique⟩ := huniq
  have heq : ω₀ = ω := (hunique ω₀ hω₀).trans (hunique ω hω).symm
  rw [heq] at hgap_ge
  linarith

/-- **Unconditional Corollary 2 (Uniform upper bound on twisted ring spacings under uniqueness):**
Under uniqueness alone (NO operator-algebra or reconnection input), for every `u > bulkGap spec ω`,
there exists `N₀` such that `ringGap spec n hn g < u` for all `n ≥ N₀` and EVERY twist `g`. -/
theorem ringGap_upper_unconditional (spec : SpinChainSpec) (ω : InfiniteLineState spec.d)
    (hω : IsGroundState spec ω) (huniq : HasUniqueGroundState spec)
    (u : ℝ) (hu_nn : 0 ≤ u) (hu_gt : bulkGap spec ω < u) :
    ∃ N₀ : ℕ, ∀ (n : ℕ) (hn : 1 ≤ n), N₀ ≤ n → ∀ g : OnSiteSymmetry spec,
      ringGap spec n hn g < u := by
  obtain ⟨m, hm_gt, hinf⟩ := eq14_infeasible_of_unique_lt spec ω hω huniq u hu_nn hu_gt
  refine ⟨16 * (m + 1) ^ 2, fun n hn hle g => ?_⟩
  by_contra hge
  push Not at hge
  have hsize : m + (2 * m + 1) + m + 2 * spec.r ≤ n := by nlinarith
  obtain ⟨α, hα_dens, hα_eq14⟩ :=
    ring_marginal_satisfies_eq14 spec m (le_of_lt hm_gt) n hn hsize g u hge
  exact hinf α hα_dens hα_eq14

/-- **Unconditional Corollary 3 (Zero-gap case of Theorem 3.1 — ZERO external inputs):**
If the infinite line has a unique ground state `ω` with `bulkGap spec ω = 0`, then `|ringGap spec n hn g| < ε`
uniformly over all twists `g` for all sufficiently large `n`. -/
theorem zero_gap_variational_unconditional (spec : SpinChainSpec) (ω : InfiniteLineState spec.d)
    (hω : IsGroundState spec ω) (huniq : HasUniqueGroundState spec)
    (hzero : bulkGap spec ω = 0) :
    ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ (n : ℕ) (hn : 1 ≤ n), N₀ ≤ n →
      ∀ g : OnSiteSymmetry spec, |ringGap spec n hn g| < ε := by
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := ringGap_upper_unconditional spec ω hω huniq ε (le_of_lt hε) (by linarith)
  refine ⟨N₀, fun n hn hle g => ?_⟩
  rw [abs_of_nonneg (ringGap_nonneg spec n hn g)]
  exact hN₀ n hn hle g

/-- **Unconditional Corollary 4 (Periodic ring lower bound yields an infinite-line ground state
with bulk gap `≥ δ` AND preserves the actual ring-length subsequence `ψ`, unit ground eigenvectors
`vSeq`, and exact marginal convergence).** -/
theorem periodic_ring_limit_groundState_with_subseq (spec : SpinChainSpec)
    (b : ℕ) (hb : 1 ≤ b) (δ : ℝ) (hδ : 0 < δ) (N₀ : ℕ)
    (hper : ∀ (n : ℕ) (hn : 1 ≤ b * n), N₀ ≤ n → δ ≤ ringUntwistedGap spec (b * n) hn) :
    ∃ (ω : InfiniteLineState spec.d) (ψ : ℕ → ℕ) (hψ_pos : ∀ k, 1 ≤ b * ψ k)
      (vSeq : ∀ k, (Fin (b * ψ k) → Fin spec.d) → ℂ),
      StrictMono ψ ∧
      (∀ k, N₀ ≤ ψ k) ∧
      (∀ k, star (vSeq k) ⬝ᵥ vSeq k = 1 ∧
        ringHamiltonian spec (b * ψ k) (Nat.lt_of_lt_of_le Nat.zero_lt_one (hψ_pos k))
          (OnSiteSymmetry.one spec) *ᵥ vSeq k =
          (ringGroundEnergy spec (b * ψ k) (hψ_pos k) (OnSiteSymmetry.one spec) : ℂ) • vSeq k) ∧
      IsGroundState spec ω ∧
      δ ≤ bulkGap spec ω ∧
      (∀ (m : ℕ) (hm : spec.r ≤ m),
        ∃ (k₀ : ℕ) (off : ℕ → ℕ) (hoff : ∀ k, off k + (m + (2 * m + 1) + m) ≤ b * ψ (k + k₀)),
          let βSeq : ℕ → LocalObs spec.d (m + (2 * m + 1) + m) := fun k =>
            vectorRingMarginal (off k) (hoff k) (vSeq (k + k₀))
          (∀ k, IsDensityMatrix (βSeq k) ∧
            SatisfiesEq14 spec.d spec.r m spec.hr hm spec.p (βSeq k) δ) ∧
          Tendsto βSeq atTop (nhds (stateDensityMatrix ω (-(2 * (m : ℤ))) (m + (2 * m + 1) + m)))) := by
  let mSeq : ℕ → ℕ := fun k => spec.r + 1 + k
  let nSeq : ℕ → ℕ := fun k => N₀ + 16 * (mSeq k + 1) ^ 2
  have hn_strict : StrictMono nSeq := by
    intro i j hij
    dsimp only [nSeq, mSeq]
    have h1 : spec.r + 1 + i + 1 < spec.r + 1 + j + 1 := by omega
    have h2 : (spec.r + 1 + i + 1) ^ 2 < (spec.r + 1 + j + 1) ^ 2 :=
      Nat.pow_lt_pow_left h1 (by norm_num)
    omega
  have hbn_pos : ∀ k, 1 ≤ b * nSeq k := fun k => by
    have h16 : 1 ≤ 16 * (mSeq k + 1) ^ 2 := Nat.succ_le_of_lt (by positivity)
    have hn1 : 1 ≤ nSeq k := le_trans h16 (Nat.le_add_left _ _)
    exact Nat.succ_le_of_lt (Nat.mul_pos (Nat.lt_of_lt_of_le Nat.zero_lt_one hb) (Nat.lt_of_lt_of_le Nat.zero_lt_one hn1))
  have hsize : ∀ k, mSeq k + (2 * mSeq k + 1) + mSeq k + 2 * spec.r ≤ b * nSeq k := fun k => by
    have h1 : 16 * (mSeq k + 1) ^ 2 ≤ nSeq k := Nat.le_add_left _ _
    have h2 : nSeq k ≤ b * nSeq k := Nat.le_mul_of_pos_left (nSeq k) (Nat.lt_of_lt_of_le Nat.zero_lt_one hb)
    dsimp only [mSeq] at h1 ⊢
    nlinarith
  have hex : ∀ k : ℕ, ∃ v₀ : (Fin (b * nSeq k) → Fin spec.d) → ℂ,
      star v₀ ⬝ᵥ v₀ = 1 ∧
      ringHamiltonian spec (b * nSeq k) (Nat.lt_of_lt_of_le Nat.zero_lt_one (hbn_pos k))
        (OnSiteSymmetry.one spec) *ᵥ v₀ =
        (ringGroundEnergy spec (b * nSeq k) (hbn_pos k) (OnSiteSymmetry.one spec) : ℂ) • v₀ ∧
      IsDensityMatrix (vectorRingMarginal spec.r
        (by have := hsize k; omega : spec.r + (mSeq k + (2 * mSeq k + 1) + mSeq k) ≤ b * nSeq k) v₀) ∧
      SatisfiesEq14 spec.d spec.r (mSeq k) spec.hr (by dsimp only [mSeq]; omega) spec.p
        (vectorRingMarginal spec.r
          (by have := hsize k; omega : spec.r + (mSeq k + (2 * mSeq k + 1) + mSeq k) ≤ b * nSeq k) v₀) δ := by
    intro k
    have hgap_k : δ ≤ ringGap spec (b * nSeq k) (hbn_pos k) (OnSiteSymmetry.one spec) :=
      hper (nSeq k) (hbn_pos k) (Nat.le_add_right _ _)
    exact ring_marginal_satisfies_eq14_witness spec (mSeq k) (by dsimp only [mSeq]; omega)
      (b * nSeq k) (hbn_pos k) (hsize k) (OnSiteSymmetry.one spec) δ hgap_k
  choose vRaw hv_unit hv_eig hα_dens hα_eq14 using hex
  let αSeq : ∀ k, LocalObs spec.d (mSeq k + (2 * mSeq k + 1) + mSeq k) := fun k =>
    vectorRingMarginal spec.r (by have := hsize k; omega) (vRaw k)
  have hm_top : Tendsto mSeq atTop atTop :=
    tendsto_atTop_mono (fun k => by dsimp only [mSeq]; omega : ∀ k, k ≤ mSeq k) tendsto_id
  obtain ⟨ω, φ, hφ_strict, hgs, hgap, hmarg⟩ :=
    diagonal_compactness_eq14_with_subseq spec δ (le_of_lt hδ) mSeq (fun k => by dsimp only [mSeq]; omega)
      hm_top (fun _ => spec.p) tendsto_const_nhds αSeq hα_dens hα_eq14
  have hrestrict_vm : ∀ {len₁ len₂ n : ℕ} (off₁ : ℕ) (h₁ : off₁ + len₁ ≤ len₂)
      (off₂ : ℕ) (h₂ : off₂ + len₂ ≤ n) (v : (Fin n → Fin spec.d) → ℂ),
      restrictSubinterval off₁ h₁ (vectorRingMarginal off₂ h₂ v) =
        vectorRingMarginal (off₂ + off₁) (by omega) v := by
    intro len₁ len₂ n off₁ h₁ off₂ h₂ v
    ext σ τ
    let Eτσ : LocalObs spec.d len₁ := Matrix.single τ σ 1
    have hpick : ∀ α : LocalObs spec.d len₁, α σ τ = densityEval α Eτσ := by
      intro α; unfold densityEval Matrix.trace Matrix.diag
      simp only [Matrix.mul_apply, Eτσ, Matrix.single_apply]
      rw [Finset.sum_eq_single σ]
      · rw [Finset.sum_eq_single τ]
        · simp
        · intro y _ hy; simp [hy.symm]
        · intro h; exact absurd (Finset.mem_univ τ) h
      · intro x _ hx; exact Finset.sum_eq_zero (fun y _ => by simp [hx.symm])
      · intro h; exact absurd (Finset.mem_univ σ) h
    rw [hpick (restrictSubinterval off₁ h₁ (vectorRingMarginal off₂ h₂ v)),
      hpick (vectorRingMarginal (off₂ + off₁) (by omega) v),
      densityEval_restrictSubinterval, densityEval_vectorRingMarginal,
      densityEval_vectorRingMarginal, ← embedSubinterval_eq_embedRingWindow,
      ← embedSubinterval_eq_embedRingWindow, embedSubinterval_comp]
  refine ⟨ω, fun k => nSeq (φ k), fun k => hbn_pos (φ k), fun k => vRaw (φ k),
    hn_strict.comp hφ_strict, fun k => Nat.le_add_right _ _,
    fun k => ⟨hv_unit (φ k), hv_eig (φ k)⟩, hgs, hgap, fun m hm => ?_⟩
  obtain ⟨k₀, hm_shift, hβ, htend⟩ := hmarg m hm
  let off : ℕ → ℕ := fun k => spec.r + (2 * mSeq (φ (k + k₀)) - 2 * m)
  have hoff : ∀ k, off k + (m + (2 * m + 1) + m) ≤ b * nSeq (φ (k + k₀)) := fun k => by
    have := hm_shift k; have := hsize (φ (k + k₀)); dsimp only [off]; omega
  have hβ_eq : ∀ k, restrictSubinterval (2 * mSeq (φ (k + k₀)) - 2 * m)
      (by have := hm_shift k; omega) (αSeq (φ (k + k₀))) =
      vectorRingMarginal (off k) (hoff k) (vRaw (φ (k + k₀))) := fun k =>
    hrestrict_vm (2 * mSeq (φ (k + k₀)) - 2 * m) (by have := hm_shift k; omega)
      spec.r (by have := hsize (φ (k + k₀)); omega) (vRaw (φ (k + k₀)))
  refine ⟨k₀, off, hoff, fun k => ?_, ?_⟩
  · simpa [hβ_eq k] using hβ k
  · simpa [hβ_eq] using htend

/-- **Unconditional Corollary 4 (wrapper dropping subsequence).** -/
theorem periodic_ring_limit_groundState (spec : SpinChainSpec)
    (b : ℕ) (hb : 1 ≤ b) (δ : ℝ) (hδ : 0 < δ)
    (hper : ∃ N₀ : ℕ, ∀ (n : ℕ) (hn : 1 ≤ b * n), N₀ ≤ n → δ ≤ ringUntwistedGap spec (b * n) hn) :
    ∃ ω : InfiniteLineState spec.d, IsGroundState spec ω ∧ δ ≤ bulkGap spec ω := by
  obtain ⟨N₀, hN₀⟩ := hper
  obtain ⟨ω, _, _, _, _, _, _, hgs, hgap, _⟩ :=
    periodic_ring_limit_groundState_with_subseq spec b hb δ hδ N₀ hN₀
  exact ⟨ω, hgs, hgap⟩

end UniqueGroundState1DSpectralGap
