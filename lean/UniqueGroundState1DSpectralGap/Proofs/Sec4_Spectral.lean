-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import UniqueGroundState1DSpectralGap.Proofs.Sec4_Twirl
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum

@[expose] public section

namespace UniqueGroundState1DSpectralGap

open scoped BigOperators Matrix ComplexOrder

/-! ## Section 4 (Part 2): Spectral bounds, Weyl's inequality, `P.gap` continuity & `e₁` min-max

Proves completely from first principles on finite-dimensional `Matrix ι ι ℂ`:
1. `opNorm` ↔ `PosSemidef` equivalence for Hermitian matrices, `opNorm Aᴴ = opNorm A`,
   and `opNorm (embedEdgeGeneral hL D x A) ≤ M` from `± A ≤ M • 1`.
2. Spectral Rayleigh expansion for `hA.eigenvalues₀`, Courant–Fischer characterization of the
   two lowest eigenvalues `e₀` and `e₁`, and Weyl's perturbation inequality
   `|e₀(A) - e₀(B)| ≤ opNorm (A - B)` and `|e₁(A) - e₁(B)| ≤ opNorm (A - B)`.
3. For any `P : ProductFrameRing` with `P.SatisfiesBounds`:
   - `P.gap` is `2 * opNorm P.V`-Lipschitz, hence `ContinuousOn P.gap (Set.Icc 0 1)`.
   - `P.groundEnergy 0 = 0` and `P.g ≤ P.gap 0`.
   - Unitary lower bound transfer: if `U` is unitary and `U (H_s - e₀(s) 1) Uᴴ ≥ c G` with
     `0 ≤ c`, then `c * P.g ≤ P.gap s`.
-/

/-! ### Part 1: Euclidean quadratic forms and `opNorm` ↔ `PosSemidef` -/

/-- Squared Euclidean `ℓ²` norm of a vector `v : ι → ℂ`. -/
noncomputable def vecNormSq {ι : Type*} [Fintype ι] (v : ι → ℂ) : ℝ :=
  ∑ i : ι, ‖v i‖ ^ 2

theorem vecNormSq_nonneg {ι : Type*} [Fintype ι] (v : ι → ℂ) : 0 ≤ vecNormSq v :=
  Finset.sum_nonneg (fun _ _ => sq_nonneg _)

theorem vecNormSq_eq_norm_sq {ι : Type*} [Fintype ι] (v : ι → ℂ) :
    vecNormSq v = ‖(WithLp.toLp 2 v : EuclideanSpace ℂ ι)‖ ^ 2 := by
  rw [euclidean_norm_sq_eq]
  rfl

theorem star_dotProduct_self_eq {ι : Type*} [Fintype ι] (v : ι → ℂ) :
    star v ⬝ᵥ v = (vecNormSq v : ℂ) := by
  simp only [dotProduct, Pi.star_apply, vecNormSq, Complex.ofReal_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow]

theorem star_dotProduct_self_re {ι : Type*} [Fintype ι] (v : ι → ℂ) :
    (star v ⬝ᵥ v).re = vecNormSq v := by
  rw [star_dotProduct_self_eq, Complex.ofReal_re]

theorem vecNormSq_eq_zero_iff {ι : Type*} [Fintype ι] (v : ι → ℂ) :
    vecNormSq v = 0 ↔ v = 0 := by
  rw [vecNormSq_eq_norm_sq, sq_eq_zero_iff, norm_eq_zero]
  constructor
  · intro h; ext i; exact congrArg (fun x : EuclideanSpace ℂ ι => x.ofLp i) h
  · intro h; ext i; simpa [h]

theorem norm_star_dotProduct_le {ι : Type*} [Fintype ι] (u v : ι → ℂ) :
    ‖star u ⬝ᵥ v‖ ≤ Real.sqrt (vecNormSq u) * Real.sqrt (vecNormSq v) := by
  let eu : EuclideanSpace ℂ ι := WithLp.toLp 2 u
  let ev : EuclideanSpace ℂ ι := WithLp.toLp 2 v
  have hinner : @inner ℂ (EuclideanSpace ℂ ι) _ eu ev = star u ⬝ᵥ v := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  rw [← hinner]
  have hcs := @norm_inner_le_norm ℂ (EuclideanSpace ℂ ι) _ _ _ eu ev
  have hnu : ‖eu‖ = Real.sqrt (vecNormSq u) := by
    rw [vecNormSq_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
  have hnv : ‖ev‖ = Real.sqrt (vecNormSq v) := by
    rw [vecNormSq_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
  rwa [hnu, hnv] at hcs

theorem norm_star_dotProduct_mulVec_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (u v : ι → ℂ) :
    ‖star u ⬝ᵥ (A *ᵥ v)‖ ≤ opNorm A * Real.sqrt (vecNormSq u) * Real.sqrt (vecNormSq v) := by
  have hcs := norm_star_dotProduct_le u (A *ᵥ v)
  have hAv : Real.sqrt (vecNormSq (A *ᵥ v)) ≤ opNorm A * Real.sqrt (vecNormSq v) := by
    let ev : EuclideanSpace ℂ ι := WithLp.toLp 2 v
    have h1 : Real.sqrt (vecNormSq (A *ᵥ v)) = ‖(Matrix.toEuclideanLin A).toContinuousLinearMap ev‖ := by
      rw [vecNormSq_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
      rfl
    have h2 : Real.sqrt (vecNormSq v) = ‖ev‖ := by
      rw [vecNormSq_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
    rw [h1, h2]
    exact ContinuousLinearMap.le_opNorm _ ev
  calc ‖star u ⬝ᵥ (A *ᵥ v)‖
      ≤ Real.sqrt (vecNormSq u) * Real.sqrt (vecNormSq (A *ᵥ v)) := hcs
    _ ≤ Real.sqrt (vecNormSq u) * (opNorm A * Real.sqrt (vecNormSq v)) :=
        mul_le_mul_of_nonneg_left hAv (Real.sqrt_nonneg _)
    _ = opNorm A * Real.sqrt (vecNormSq u) * Real.sqrt (vecNormSq v) := by ring

theorem abs_re_star_dotProduct_mulVec_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (v : ι → ℂ) :
    |(star v ⬝ᵥ (A *ᵥ v)).re| ≤ opNorm A * vecNormSq v := by
  have h1 : |(star v ⬝ᵥ (A *ᵥ v)).re| ≤ ‖star v ⬝ᵥ (A *ᵥ v)‖ := Complex.abs_re_le_norm _
  have h2 := norm_star_dotProduct_mulVec_le A v v
  have hsq : Real.sqrt (vecNormSq v) * Real.sqrt (vecNormSq v) = vecNormSq v :=
    Real.mul_self_sqrt (vecNormSq_nonneg v)
  calc |(star v ⬝ᵥ (A *ᵥ v)).re|
      ≤ ‖star v ⬝ᵥ (A *ᵥ v)‖ := h1
    _ ≤ opNorm A * Real.sqrt (vecNormSq v) * Real.sqrt (vecNormSq v) := h2
    _ = opNorm A * (Real.sqrt (vecNormSq v) * Real.sqrt (vecNormSq v)) := by ring
    _ = opNorm A * vecNormSq v := by rw [hsq]

/-- `opNorm` is bounded by `C` whenever `‖star u ⬝ᵥ (A *ᵥ v)‖ ≤ C * ‖u‖ * ‖v‖`. -/
theorem opNorm_le_of_bilinear_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) {C : ℝ} (hC : 0 ≤ C)
    (hbil : ∀ u v : ι → ℂ,
      ‖star u ⬝ᵥ (A *ᵥ v)‖ ≤ C * Real.sqrt (vecNormSq u) * Real.sqrt (vecNormSq v)) :
    opNorm A ≤ C := by
  unfold opNorm
  refine ContinuousLinearMap.opNorm_le_bound _ hC (fun ev => ?_)
  let v : ι → ℂ := ev.ofLp
  let w : ι → ℂ := A *ᵥ v
  have hnw : ‖(Matrix.toEuclideanLin A).toContinuousLinearMap ev‖ = Real.sqrt (vecNormSq w) := by
    rw [vecNormSq_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
    rfl
  have hnv : ‖ev‖ = Real.sqrt (vecNormSq v) := by
    rw [vecNormSq_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
  rw [hnw, hnv]
  by_cases hw : Real.sqrt (vecNormSq w) = 0
  · rw [hw]; exact mul_nonneg hC (Real.sqrt_nonneg _)
  · have hw_pos : 0 < Real.sqrt (vecNormSq w) := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hw)
    have hdot : ‖star w ⬝ᵥ (A *ᵥ v)‖ = vecNormSq w := by
      change ‖star w ⬝ᵥ w‖ = vecNormSq w
      rw [star_dotProduct_self_eq, Complex.norm_real, Real.norm_of_nonneg (vecNormSq_nonneg w)]
    have hb := hbil w v
    rw [hdot] at hb
    have hsq : vecNormSq w = Real.sqrt (vecNormSq w) * Real.sqrt (vecNormSq w) :=
      (Real.mul_self_sqrt (vecNormSq_nonneg w)).symm
    have hb' : Real.sqrt (vecNormSq w) * Real.sqrt (vecNormSq w) ≤
        Real.sqrt (vecNormSq w) * (C * Real.sqrt (vecNormSq v)) := by
      calc Real.sqrt (vecNormSq w) * Real.sqrt (vecNormSq w)
          = vecNormSq w := hsq.symm
        _ ≤ C * Real.sqrt (vecNormSq w) * Real.sqrt (vecNormSq v) := hb
        _ = Real.sqrt (vecNormSq w) * (C * Real.sqrt (vecNormSq v)) := by ring
    exact le_of_mul_le_mul_left hb' hw_pos

theorem opNorm_conjTranspose {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) :
    opNorm Aᴴ = opNorm A := by
  have hle : ∀ B : Matrix ι ι ℂ, opNorm Bᴴ ≤ opNorm B := by
    intro B
    refine opNorm_le_of_bilinear_bound Bᴴ (opNorm_nonneg B) (fun u v => ?_)
    have hadj : star u ⬝ᵥ (Bᴴ *ᵥ v) = star (star v ⬝ᵥ (B *ᵥ u)) := by
      simp only [dotProduct, Matrix.mulVec, Matrix.conjTranspose_apply, Pi.star_apply,
        Finset.mul_sum, star_sum, star_mul', star_star]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by ring))
    rw [hadj, norm_star]
    have hb := norm_star_dotProduct_mulVec_le B v u
    linarith
  exact le_antisymm (hle A) (by simpa using hle Aᴴ)

/-- If `A` is Hermitian and `opNorm A ≤ M`, then `M • 1 - A` and `M • 1 + A` are positive semidefinite. -/
theorem posSemidef_bounds_of_opNorm_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) {M : ℝ} (hM : opNorm A ≤ M) :
    (((M : ℂ) • (1 : Matrix ι ι ℂ) - A).PosSemidef) ∧
    (((M : ℂ) • (1 : Matrix ι ι ℂ) + A).PosSemidef) := by
  have h1_herm : ((M : ℂ) • (1 : Matrix ι ι ℂ) - A).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_one, Complex.star_def, Complex.conj_ofReal, hA.eq]
  have h2_herm : ((M : ℂ) • (1 : Matrix ι ι ℂ) + A).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_one, Complex.star_def, Complex.conj_ofReal, hA.eq]
  have him : ∀ v : ι → ℂ, (star v ⬝ᵥ (A *ᵥ v)).im = 0 := by
    intro v
    have hconj : star (star v ⬝ᵥ (A *ᵥ v)) = star v ⬝ᵥ (A *ᵥ v) := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum, star_sum, star_mul',
        star_star]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
      have hEntry : star (A j i) = A i j := by
        simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hA.eq i) j
      rw [hEntry]; ring
    exact Complex.conj_eq_iff_im.mp hconj
  constructor
  · rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨h1_herm, fun v => ?_⟩
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
      dotProduct_smul, smul_eq_mul, star_dotProduct_self_eq]
    rw [Complex.le_def]
    simp only [Complex.zero_re, Complex.zero_im, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, zero_mul, sub_zero, add_zero, him v]
    have habs := abs_re_star_dotProduct_mulVec_le A v
    have hle : (star v ⬝ᵥ (A *ᵥ v)).re ≤ opNorm A * vecNormSq v := (abs_le.mp habs).2
    have hmul : opNorm A * vecNormSq v ≤ M * vecNormSq v :=
      mul_le_mul_of_nonneg_right hM (vecNormSq_nonneg v)
    exact ⟨by linarith, trivial⟩
  · rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨h2_herm, fun v => ?_⟩
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add,
      dotProduct_smul, smul_eq_mul, star_dotProduct_self_eq]
    rw [Complex.le_def]
    simp only [Complex.zero_re, Complex.zero_im, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, zero_mul, sub_zero, add_zero, him v]
    have habs := abs_re_star_dotProduct_mulVec_le A v
    have hge : -(opNorm A * vecNormSq v) ≤ (star v ⬝ᵥ (A *ᵥ v)).re := (abs_le.mp habs).1
    have hmul : opNorm A * vecNormSq v ≤ M * vecNormSq v :=
      mul_le_mul_of_nonneg_right hM (vecNormSq_nonneg v)
    exact ⟨by linarith, trivial⟩

/-- If `A` is Hermitian and `± A ≤ M • 1` (as `PosSemidef`) with `0 ≤ M`, then `opNorm A ≤ M`. -/
theorem opNorm_le_of_posSemidef_bounds {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) {M : ℝ} (hM : 0 ≤ M)
    (hsub : ((M : ℂ) • (1 : Matrix ι ι ℂ) - A).PosSemidef)
    (hadd : ((M : ℂ) • (1 : Matrix ι ι ℂ) + A).PosSemidef) :
    opNorm A ≤ M := by
  let U : Matrix ι ι ℂ := (hA.eigenvectorUnitary : Matrix ι ι ℂ)
  have hU1 : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hA.eigenvectorUnitary.property
  have hU2 : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hA.eigenvectorUnitary.property
  let Dmat : Matrix ι ι ℂ := Matrix.diagonal (fun i => ((hA.eigenvalues i : ℝ) : ℂ))
  have hspec : A = U * Dmat * Uᴴ := by
    have hst := hA.spectral_theorem
    simpa [U, Dmat, Unitary.conjStarAlgAut_apply, Function.comp_def, Matrix.star_eq_conjTranspose] using hst
  rw [hspec, opNorm_conj_unitary hU1 hU2]
  have heig_le : ∀ i : ι, |hA.eigenvalues i| ≤ M := by
    intro i
    let vi : ι → ℂ := ⇑(hA.eigenvectorBasis i)
    have hnorm : vecNormSq vi = 1 := by
      rw [vecNormSq_eq_norm_sq]
      have h1 : ‖hA.eigenvectorBasis i‖ = 1 := hA.eigenvectorBasis.orthonormal.1 i
      simpa [vi] using congrArg (· ^ 2) h1
    have hray : star vi ⬝ᵥ (A *ᵥ vi) = (hA.eigenvalues i : ℂ) := by
      have hmv := hA.mulVec_eigenvectorBasis i
      rw [hmv, dotProduct_smul, star_dotProduct_self_eq, hnorm]
      simp [RCLike.real_smul_eq_coe_smul]
    have hsub_v := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hsub).2 vi
    have hadd_v := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hadd).2 vi
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
      dotProduct_smul, smul_eq_mul, star_dotProduct_self_eq, hnorm, hray] at hsub_v
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add,
      dotProduct_smul, smul_eq_mul, star_dotProduct_self_eq, hnorm, hray] at hadd_v
    have h1 : 0 ≤ M - hA.eigenvalues i := by
      have := (Complex.le_def.mp hsub_v).1
      simpa using this
    have h2 : 0 ≤ M + hA.eigenvalues i := by
      have := (Complex.le_def.mp hadd_v).1
      simpa using this
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  unfold opNorm
  refine ContinuousLinearMap.opNorm_le_bound _ hM (fun ev => ?_)
  have hsq : ‖(Matrix.toEuclideanLin Dmat).toContinuousLinearMap ev‖ ^ 2 ≤
      (M * ‖ev‖) ^ 2 := by
    rw [mul_pow, euclidean_norm_sq_eq, euclidean_norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_le_sum (fun i _ => ?_)
    have hentry :
        ((Matrix.toEuclideanLin Dmat).toContinuousLinearMap ev).ofLp i =
        ((hA.eigenvalues i : ℝ) : ℂ) * ev.ofLp i := by
      change (Dmat *ᵥ ev.ofLp) i = _
      simp [Dmat, Matrix.mulVec_diagonal]
    rw [hentry, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs]
    have habs2 : |hA.eigenvalues i| ^ 2 ≤ M ^ 2 :=
      sq_le_sq.mpr (by rw [abs_abs, abs_of_nonneg hM]; exact heig_le i)
    exact mul_le_mul_of_nonneg_right habs2 (sq_nonneg _)
  have hnonneg : 0 ≤ M * ‖ev‖ := mul_nonneg hM (norm_nonneg _)
  nlinarith [sq_nonneg (‖(Matrix.toEuclideanLin Dmat).toContinuousLinearMap ev‖ - M * ‖ev‖),
    norm_nonneg ((Matrix.toEuclideanLin Dmat).toContinuousLinearMap ev)]

/-- `embedEdgeGeneral` preserves `PosSemidef`. -/
theorem embedEdgeGeneral_posSemidef {L : ℕ} (hL : 3 ≤ L) (D : Fin L → ℕ) (x : Fin L)
    {A : Matrix (Fin (D x) × Fin (D (ringSite L (Nat.lt_of_lt_of_le (Nat.succ_pos 2) hL) x 1)))
                (Fin (D x) × Fin (D (ringSite L (Nat.lt_of_lt_of_le (Nat.succ_pos 2) hL) x 1))) ℂ}
    (hA : A.PosSemidef) :
    (embedEdgeGeneral (Nat.lt_of_lt_of_le (Nat.succ_pos 2) hL) D x A).PosSemidef := by
  let hL0 : 0 < L := Nat.lt_of_lt_of_le (Nat.succ_pos 2) hL
  let x1 : Fin L := ringSite L hL0 x 1
  have hxx1 : x ≠ x1 := by
    intro heq
    have hval : x.val = (x.val + 1) % L := congrArg Fin.val heq
    have hxlt : x.val < L := x.isLt
    by_cases hlast : x.val + 1 < L
    · rw [Nat.mod_eq_of_lt hlast] at hval; omega
    · have hEq : x.val + 1 = L := by omega
      rw [hEq, Nat.mod_self] at hval; omega
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨embedEdgeGeneral_isHermitian hL0 D x hA.isHermitian, fun v => ?_⟩
  -- Group configurations by their values outside `{x, x1}` via equivalence.
  let outType := { y : Fin L // y ≠ x ∧ y ≠ x1 } → Σ y : { y : Fin L // y ≠ x ∧ y ≠ x1 }, Fin (D y.1)
  -- Easier: use `Fintype` equivalence `((y : Fin L) → Fin (D y)) ≃ ((y : {y // y ≠ x ∧ y ≠ x1}) → Fin (D y.1)) × (Fin (D x) × Fin (D x1))`.
  let splitEquiv :
      ((y : Fin L) → Fin (D y)) ≃
      ((y : { y : Fin L // y ≠ x ∧ y ≠ x1 }) → Fin (D y.1)) × (Fin (D x) × Fin (D x1)) :=
    { toFun := fun σ => (fun y => σ y.1, (σ x, σ x1))
      invFun := fun p y =>
        if hy : y = x then cast (by rw [hy]) p.2.1
        else if hy1 : y = x1 then cast (by rw [hy1]) p.2.2
        else p.1 ⟨y, hy, hy1⟩
      left_inv := fun σ => by
        funext y
        by_cases hy : y = x
        · subst hy; simp
        · by_cases hy1 : y = x1
          · subst hy1; simp [hy]
          · simp [hy, hy1]
      right_inv := fun p => by
        rcases p with ⟨rest, a, b⟩
        ext y
        · simp [y.2.1, y.2.2]
        · simp
        · simp [hxx1.symm] }
  have hsum :
      star v ⬝ᵥ (embedEdgeGeneral hL0 D x A *ᵥ v) =
      ∑ rest : (y : { y : Fin L // y ≠ x ∧ y ≠ x1 }) → Fin (D y.1),
        let w : Fin (D x) × Fin (D x1) → ℂ := fun ab => v (splitEquiv.symm (rest, ab))
        star w ⬝ᵥ (A *ᵥ w) := by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
    rw [Fintype.sum_equiv splitEquiv _ (fun p =>
      ∑ τ : (y : Fin L) → Fin (D y),
        star (v (splitEquiv.symm p)) * (embedEdgeGeneral hL0 D x A (splitEquiv.symm p) τ * v τ))
      (fun σ => by simp)]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun rest _ => ?_)
    refine Finset.sum_congr rfl (fun ab _ => ?_)
    rw [Fintype.sum_equiv splitEquiv _ (fun q =>
      star (v (splitEquiv.symm (rest, ab))) *
        (embedEdgeGeneral hL0 D x A (splitEquiv.symm (rest, ab)) (splitEquiv.symm q) *
          v (splitEquiv.symm q)))
      (fun τ => by simp)]
    rw [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single rest]
    · refine Finset.sum_congr rfl (fun cd _ => ?_)
      have hout : ∀ y : Fin L, y ≠ x → y ≠ x1 →
          splitEquiv.symm (rest, ab) y = splitEquiv.symm (rest, cd) y := by
        intro y hy hy1
        have h1 : splitEquiv (splitEquiv.symm (rest, ab)) = (rest, ab) := splitEquiv.apply_symm_apply _
        have h2 : splitEquiv (splitEquiv.symm (rest, cd)) = (rest, cd) := splitEquiv.apply_symm_apply _
        have he1 := congrFun (congrArg Prod.fst h1) ⟨y, hy, hy1⟩
        have he2 := congrFun (congrArg Prod.fst h2) ⟨y, hy, hy1⟩
        exact he1.trans he2.symm
      have hab1 : splitEquiv.symm (rest, ab) x = ab.1 := by
        have h1 := congrArg (fun p => p.2.1) (splitEquiv.apply_symm_apply (rest, ab))
        simpa [splitEquiv] using h1
      have hab2 : splitEquiv.symm (rest, ab) x1 = ab.2 := by
        have h1 := congrArg (fun p => p.2.2) (splitEquiv.apply_symm_apply (rest, ab))
        simpa [splitEquiv] using h1
      have hcd1 : splitEquiv.symm (rest, cd) x = cd.1 := by
        have h1 := congrArg (fun p => p.2.1) (splitEquiv.apply_symm_apply (rest, cd))
        simpa [splitEquiv] using h1
      have hcd2 : splitEquiv.symm (rest, cd) x1 = cd.2 := by
        have h1 := congrArg (fun p => p.2.2) (splitEquiv.apply_symm_apply (rest, cd))
        simpa [splitEquiv] using h1
      have hemb : embedEdgeGeneral hL0 D x A (splitEquiv.symm (rest, ab)) (splitEquiv.symm (rest, cd)) =
          A ab cd := by
        dsimp only [embedEdgeGeneral]
        have hout' : ∀ y : Fin L, y ≠ x → y ≠ ringSite L hL0 x 1 →
            splitEquiv.symm (rest, ab) y = splitEquiv.symm (rest, cd) y := hout
        rw [if_pos hout']
        change A (splitEquiv.symm (rest, ab) x, splitEquiv.symm (rest, ab) x1)
                 (splitEquiv.symm (rest, cd) x, splitEquiv.symm (rest, cd) x1) = A ab cd
        rw [hab1, hab2, hcd1, hcd2]
      rw [hemb]
    · intro rest' _ hne
      refine Finset.sum_eq_zero (fun cd _ => ?_)
      have hnot : ¬ ∀ y : Fin L, y ≠ x → y ≠ x1 →
          splitEquiv.symm (rest, ab) y = splitEquiv.symm (rest', cd) y := by
        intro hall
        apply hne
        funext y
        have h1 := congrFun (congrArg Prod.fst (splitEquiv.apply_symm_apply (rest, ab))) y
        have h2 := congrFun (congrArg Prod.fst (splitEquiv.apply_symm_apply (rest', cd))) y
        exact h2.symm.trans ((hall y.1 y.2.1 y.2.2).symm.trans h1)
      have hnot' : ¬ ∀ y : Fin L, y ≠ x → y ≠ ringSite L hL0 x 1 →
          splitEquiv.symm (rest, ab) y = splitEquiv.symm (rest', cd) y := hnot
      simp [embedEdgeGeneral, hnot']
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  rw [hsum]
  exact Finset.sum_nonneg (fun rest _ => (Matrix.posSemidef_iff_dotProduct_mulVec.mp hA).2 _)

theorem embedEdgeGeneral_one {L : ℕ} (hL : 3 ≤ L) (D : Fin L → ℕ) (x : Fin L) :
    embedEdgeGeneral (Nat.lt_of_lt_of_le (Nat.succ_pos 2) hL) D x 1 = 1 := by
  ext σ τ
  simp only [embedEdgeGeneral, Matrix.one_apply]
  by_cases h : σ = τ
  · subst h; simp
  · rw [if_neg h]
    split_ifs with hout heq
    · exfalso; apply h; funext y
      by_cases hy1 : y = x
      · subst hy1; exact congrArg Prod.fst heq
      · by_cases hy2 : y = ringSite L (Nat.lt_of_lt_of_le (Nat.succ_pos 2) hL) x 1
        · subst hy2; exact congrArg Prod.snd heq
        · exact hout y hy1 hy2
    · rfl
    · rfl

theorem embedEdgeGeneral_add {L : ℕ} (hL : 0 < L) (D : Fin L → ℕ) (x : Fin L)
    (A B : Matrix (Fin (D x) × Fin (D (ringSite L hL x 1)))
                  (Fin (D x) × Fin (D (ringSite L hL x 1))) ℂ) :
    embedEdgeGeneral hL D x (A + B) = embedEdgeGeneral hL D x A + embedEdgeGeneral hL D x B := by
  ext σ τ; simp only [embedEdgeGeneral, Matrix.add_apply]; split_ifs <;> simp

theorem embedEdgeGeneral_sub {L : ℕ} (hL : 0 < L) (D : Fin L → ℕ) (x : Fin L)
    (A B : Matrix (Fin (D x) × Fin (D (ringSite L hL x 1)))
                  (Fin (D x) × Fin (D (ringSite L hL x 1))) ℂ) :
    embedEdgeGeneral hL D x (A - B) = embedEdgeGeneral hL D x A - embedEdgeGeneral hL D x B := by
  ext σ τ; simp only [embedEdgeGeneral, Matrix.sub_apply]; split_ifs <;> simp

theorem embedEdgeGeneral_smul {L : ℕ} (hL : 0 < L) (D : Fin L → ℕ) (x : Fin L) (c : ℂ)
    (A : Matrix (Fin (D x) × Fin (D (ringSite L hL x 1)))
                (Fin (D x) × Fin (D (ringSite L hL x 1))) ℂ) :
    embedEdgeGeneral hL D x (c • A) = c • embedEdgeGeneral hL D x A := by
  ext σ τ; simp only [embedEdgeGeneral, Matrix.smul_apply, smul_eq_mul]; split_ifs <;> simp

theorem opNorm_embedEdgeGeneral_le {L : ℕ} (hL : 3 ≤ L) (D : Fin L → ℕ) (x : Fin L)
    {A : Matrix (Fin (D x) × Fin (D (ringSite L (Nat.lt_of_lt_of_le (Nat.succ_pos 2) hL) x 1)))
                (Fin (D x) × Fin (D (ringSite L (Nat.lt_of_lt_of_le (Nat.succ_pos 2) hL) x 1))) ℂ}
    (hA : A.IsHermitian) {M : ℝ} (hM : 0 ≤ M)
    (hsub : ((M : ℂ) • 1 - A).PosSemidef) (hadd : ((M : ℂ) • 1 + A).PosSemidef) :
    opNorm (embedEdgeGeneral (Nat.lt_of_lt_of_le (Nat.succ_pos 2) hL) D x A) ≤ M := by
  let hL0 := Nat.lt_of_lt_of_le (Nat.succ_pos 2) hL
  refine opNorm_le_of_posSemidef_bounds (embedEdgeGeneral_isHermitian hL0 D x hA) hM ?_ ?_
  · have h1 := embedEdgeGeneral_posSemidef hL D x hsub
    rwa [embedEdgeGeneral_sub, embedEdgeGeneral_smul, embedEdgeGeneral_one hL] at h1
  · have h2 := embedEdgeGeneral_posSemidef hL D x hadd
    rwa [embedEdgeGeneral_add, embedEdgeGeneral_smul, embedEdgeGeneral_one hL] at h2

theorem ProductFrameRing.opNorm_Gterm_embed_le (P : ProductFrameRing) (x : Fin P.L) :
    opNorm (embedEdgeGeneral (Nat.lt_of_lt_of_le (Nat.succ_pos 2) P.hL) P.D x (P.Gterm x)) ≤ P.M :=
  opNorm_embedEdgeGeneral_le P.hL P.D x (P.hG_herm x) P.hM (P.hG_bound x).1 (P.hG_bound x).2

theorem ProductFrameRing.opNorm_Vterm_embed_le (P : ProductFrameRing) (x : Fin P.L) :
    opNorm (embedEdgeGeneral (Nat.lt_of_lt_of_le (Nat.succ_pos 2) P.hL) P.D x (P.Vterm x)) ≤ P.ε :=
  opNorm_embedEdgeGeneral_le P.hL P.D x (P.hV_herm x) P.hε (P.hV_bound x).1 (P.hV_bound x).2

/-! ### Part 2: Spectral Rayleigh expansion, Courant–Fischer for `e₀, e₁`, and Weyl's inequality -/

/-- The `k`-th sorted orthonormal eigenvector (ordered so `eigenvalues₀` is antitone). -/
noncomputable def sortedEigenvector {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (k : Fin (Fintype.card ι)) : ι → ℂ :=
  ⇑(hA.eigenvectorBasis ((Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))) k))

theorem mulVec_sortedEigenvector {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (k : Fin (Fintype.card ι)) :
    A *ᵥ sortedEigenvector hA k = (hA.eigenvalues₀ k : ℂ) • sortedEigenvector hA k := by
  unfold sortedEigenvector
  rw [hA.mulVec_eigenvectorBasis]
  simp [Matrix.IsHermitian.eigenvalues, RCLike.real_smul_eq_coe_smul]

theorem sortedEigenvector_orthonormal {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (j k : Fin (Fintype.card ι)) :
    star (sortedEigenvector hA j) ⬝ᵥ sortedEigenvector hA k = if j = k then 1 else 0 := by
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))
  have hinner :
      star (sortedEigenvector hA j) ⬝ᵥ sortedEigenvector hA k =
      @inner ℂ (EuclideanSpace ℂ ι) _ (hA.eigenvectorBasis (e j)) (hA.eigenvectorBasis (e k)) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    rfl
  rw [hinner]
  by_cases hjk : j = k
  · subst hjk
    rw [if_pos rfl, inner_self_eq_norm_sq_to_K, hA.eigenvectorBasis.orthonormal.1]
    simp
  · rw [if_neg hjk]
    exact hA.eigenvectorBasis.orthonormal.2 (fun h => hjk (e.injective h))

theorem vecNormSq_sortedEigenvector {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (k : Fin (Fintype.card ι)) :
    vecNormSq (sortedEigenvector hA k) = 1 := by
  have h := sortedEigenvector_orthonormal hA k k
  rw [if_pos rfl, star_dotProduct_self_eq] at h
  exact_mod_cast h

/-- Parseval & Rayleigh expansion in the sorted eigenbasis of `A`. -/
theorem spectral_rayleigh_expansion {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (w : ι → ℂ) :
    vecNormSq w = ∑ k : Fin (Fintype.card ι), ‖star (sortedEigenvector hA k) ⬝ᵥ w‖ ^ 2 ∧
    (star w ⬝ᵥ (A *ᵥ w)).re =
      ∑ k : Fin (Fintype.card ι), hA.eigenvalues₀ k * ‖star (sortedEigenvector hA k) ⬝ᵥ w‖ ^ 2 := by
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))
  let ew : EuclideanSpace ℂ ι := WithLp.toLp 2 w
  let c : Fin (Fintype.card ι) → ℂ := fun k => star (sortedEigenvector hA k) ⬝ᵥ w
  have hc_repr : ∀ k, hA.eigenvectorBasis.repr ew (e k) = c k := by
    intro k
    rw [OrthonormalBasis.repr_apply_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    rfl
  have hw_eq : w = ∑ k : Fin (Fintype.card ι), c k • sortedEigenvector hA k := by
    have hsum := hA.eigenvectorBasis.sum_repr ew
    have hsum' : ∑ k : Fin (Fintype.card ι), c k • hA.eigenvectorBasis (e k) = ew := by
      rw [Fintype.sum_equiv e (fun k => c k • hA.eigenvectorBasis (e k))
        (fun i => (hA.eigenvectorBasis.repr ew i) • hA.eigenvectorBasis i)
        (fun k => by rw [hc_repr])]
      exact hsum
    ext i
    have hi := congrArg (fun x : EuclideanSpace ℂ ι => x.ofLp i) hsum'.symm
    simpa [ew, sortedEigenvector, Finset.sum_apply] using hi
  have hAw : A *ᵥ w = ∑ k : Fin (Fintype.card ι), (c k * (hA.eigenvalues₀ k : ℂ)) • sortedEigenvector hA k := by
    conv_lhs => rw [hw_eq]
    rw [Matrix.mulVec_sum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [Matrix.mulVec_smul, mulVec_sortedEigenvector, smul_smul]
  have hnorm : vecNormSq w = ∑ k : Fin (Fintype.card ι), ‖c k‖ ^ 2 := by
    have hdot : star w ⬝ᵥ w = ∑ k : Fin (Fintype.card ι), ((‖c k‖ ^ 2 : ℝ) : ℂ) := by
      conv_lhs => rw [hw_eq]
      rw [star_sum, sum_dotProduct]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [star_smul, smul_dotProduct, dotProduct_sum, smul_eq_mul]
      rw [Finset.sum_eq_single j]
      · rw [dotProduct_smul, smul_eq_mul, sortedEigenvector_orthonormal, if_pos rfl, mul_one,
          Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow]
      · intro k _ hkj
        rw [dotProduct_smul, smul_eq_mul, sortedEigenvector_orthonormal, if_neg (Ne.symm hkj), mul_zero]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    rw [star_dotProduct_self_eq, ← Complex.ofReal_sum] at hdot
    exact_mod_cast hdot
  have hray : (star w ⬝ᵥ (A *ᵥ w)).re = ∑ k : Fin (Fintype.card ι), hA.eigenvalues₀ k * ‖c k‖ ^ 2 := by
    have hdot : star w ⬝ᵥ (A *ᵥ w) =
        ∑ k : Fin (Fintype.card ι), ((hA.eigenvalues₀ k * ‖c k‖ ^ 2 : ℝ) : ℂ) := by
      rw [hAw]
      conv_lhs => rw [hw_eq]
      rw [star_sum, sum_dotProduct]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [star_smul, smul_dotProduct, dotProduct_sum, smul_eq_mul]
      rw [Finset.sum_eq_single j]
      · rw [dotProduct_smul, smul_eq_mul, sortedEigenvector_orthonormal, if_pos rfl, mul_one]
        calc star (c j) * (c j * (hA.eigenvalues₀ j : ℂ))
            = (hA.eigenvalues₀ j : ℂ) * (star (c j) * c j) := by ring
          _ = (hA.eigenvalues₀ j : ℂ) * ((‖c j‖ ^ 2 : ℝ) : ℂ) := by
              rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow]
          _ = ((hA.eigenvalues₀ j * ‖c j‖ ^ 2 : ℝ) : ℂ) := by push_cast; ring
      · intro k _ hkj
        rw [dotProduct_smul, smul_eq_mul, sortedEigenvector_orthonormal, if_neg (Ne.symm hkj), mul_zero]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    rw [hdot, ← Complex.ofReal_sum, Complex.ofReal_re]
  exact ⟨hnorm, hray⟩

/-- Lowest eigenvalue lower bound on Rayleigh quotients. -/
theorem eigenvalues₀_min_le_rayleigh {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (hcard : 1 ≤ Fintype.card ι) (w : ι → ℂ) :
    hA.eigenvalues₀ ⟨Fintype.card ι - 1, Nat.sub_lt hcard Nat.zero_lt_one⟩ * vecNormSq w ≤
      (star w ⬝ᵥ (A *ᵥ w)).re := by
  rcases spectral_rayleigh_expansion hA w with ⟨hnorm, hray⟩
  rw [hnorm, hray, Finset.mul_sum]
  refine Finset.sum_le_sum (fun k _ => ?_)
  have hk_le : k ≤ ⟨Fintype.card ι - 1, Nat.sub_lt hcard Nat.zero_lt_one⟩ := by
    change k.val ≤ Fintype.card ι - 1
    omega
  exact mul_le_mul_of_nonneg_right (hA.eigenvalues₀_antitone hk_le) (sq_nonneg _)

/-- Second-lowest eigenvalue lower bound on vectors orthogonal to the lowest eigenvector. -/
theorem eigenvalues₀_second_le_rayleigh_of_orth {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (hcard : 2 ≤ Fintype.card ι) (w : ι → ℂ)
    (horth : star (sortedEigenvector hA ⟨Fintype.card ι - 1, by omega⟩) ⬝ᵥ w = 0) :
    hA.eigenvalues₀ ⟨Fintype.card ι - 2, by omega⟩ * vecNormSq w ≤
      (star w ⬝ᵥ (A *ᵥ w)).re := by
  rcases spectral_rayleigh_expansion hA w with ⟨hnorm, hray⟩
  rw [hnorm, hray, Finset.mul_sum]
  refine Finset.sum_le_sum (fun k _ => ?_)
  by_cases hlast : k = ⟨Fintype.card ι - 1, by omega⟩
  · subst hlast; simp [horth]
  · have hk_le : k ≤ ⟨Fintype.card ι - 2, by omega⟩ := by
      change k.val ≤ Fintype.card ι - 2
      have hne : k.val ≠ Fintype.card ι - 1 := fun h => hlast (Fin.ext h)
      omega
    exact mul_le_mul_of_nonneg_right (hA.eigenvalues₀_antitone hk_le) (sq_nonneg _)

/-- Courant–Fischer max-min lower bound for the second-lowest eigenvalue `e₁`:
if `A ≥ c` on the orthogonal complement of some vector `u`, then `c ≤ e₁`. -/
theorem le_eigenvalues₀_second_of_orth {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (hcard : 2 ≤ Fintype.card ι)
    (u : ι → ℂ) (c : ℝ)
    (hbound : ∀ w : ι → ℂ, star u ⬝ᵥ w = 0 → c * vecNormSq w ≤ (star w ⬝ᵥ (A *ᵥ w)).re) :
    c ≤ hA.eigenvalues₀ ⟨Fintype.card ι - 2, by omega⟩ := by
  let k0 : Fin (Fintype.card ι) := ⟨Fintype.card ι - 1, by omega⟩
  let k1 : Fin (Fintype.card ι) := ⟨Fintype.card ι - 2, by omega⟩
  have hk01 : k0 ≠ k1 := by
    intro h; have := congrArg Fin.val h; dsimp [k0, k1] at this; omega
  let v0 := sortedEigenvector hA k0
  let v1 := sortedEigenvector hA k1
  let a0 : ℂ := star u ⬝ᵥ v0
  let a1 : ℂ := star u ⬝ᵥ v1
  -- Pick `(α, β) ≠ (0, 0)` with `α * a0 + β * a1 = 0`.
  let α : ℂ := if a0 = 0 ∧ a1 = 0 then 1 else a1
  let β : ℂ := if a0 = 0 ∧ a1 = 0 then 0 else -a0
  let w : ι → ℂ := α • v0 + β • v1
  have horth : star u ⬝ᵥ w = 0 := by
    dsimp only [w]
    rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    change α * a0 + β * a1 = 0
    by_cases h00 : a0 = 0 ∧ a1 = 0
    · simp [α, β, h00]
    · simp only [α, β, h00, ↓reduceIte]; ring
  have hnorm_w : vecNormSq w = ‖α‖ ^ 2 + ‖β‖ ^ 2 := by
    have hdot : star w ⬝ᵥ w = ((‖α‖ ^ 2 + ‖β‖ ^ 2 : ℝ) : ℂ) := by
      dsimp only [w]
      rw [star_add, star_smul, star_smul, add_dotProduct, smul_dotProduct, smul_dotProduct,
        dotProduct_add, dotProduct_add, dotProduct_smul, dotProduct_smul, dotProduct_smul,
        dotProduct_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
        smul_eq_mul, smul_eq_mul]
      have h00 := sortedEigenvector_orthonormal hA k0 k0
      have h11 := sortedEigenvector_orthonormal hA k1 k1
      have h01 := sortedEigenvector_orthonormal hA k0 k1
      have h10 := sortedEigenvector_orthonormal hA k1 k0
      rw [if_pos rfl] at h00 h11
      rw [if_neg hk01] at h01
      rw [if_neg hk01.symm] at h10
      change star α * (α * (star v0 ⬝ᵥ v0) + β * (star v0 ⬝ᵥ v1)) +
        star β * (α * (star v1 ⬝ᵥ v0) + β * (star v1 ⬝ᵥ v1)) = _
      rw [h00, h11, h01, h10]
      simp only [mul_one, mul_zero, add_zero, zero_add, Complex.star_def, Complex.conj_mul',
        ← Complex.ofReal_pow, Complex.ofReal_add]
    rw [star_dotProduct_self_eq] at hdot
    exact_mod_cast hdot
  have hnorm_pos : 0 < vecNormSq w := by
    rw [hnorm_w]
    by_cases h00 : a0 = 0 ∧ a1 = 0
    · simp [α, β, h00]
    · simp only [α, β, h00, ↓reduceIte, norm_neg]
      by_cases ha0 : a0 = 0
      · have ha1 : a1 ≠ 0 := fun h => h00 ⟨ha0, h⟩
        have hpos : 0 < ‖a1‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr ha1)
        linarith [sq_nonneg ‖a0‖]
      · have hpos : 0 < ‖a0‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr ha0)
        linarith [sq_nonneg ‖a1‖]
  have hray_w : (star w ⬝ᵥ (A *ᵥ w)).re =
      hA.eigenvalues₀ k0 * ‖α‖ ^ 2 + hA.eigenvalues₀ k1 * ‖β‖ ^ 2 := by
    have hAw : A *ᵥ w = (α * (hA.eigenvalues₀ k0 : ℂ)) • v0 + (β * (hA.eigenvalues₀ k1 : ℂ)) • v1 := by
      dsimp only [w]
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
        mulVec_sortedEigenvector, mulVec_sortedEigenvector, smul_smul, smul_smul]
    have hdot : star w ⬝ᵥ (A *ᵥ w) =
        ((hA.eigenvalues₀ k0 * ‖α‖ ^ 2 + hA.eigenvalues₀ k1 * ‖β‖ ^ 2 : ℝ) : ℂ) := by
      rw [hAw]
      dsimp only [w]
      rw [star_add, star_smul, star_smul, add_dotProduct, smul_dotProduct, smul_dotProduct,
        dotProduct_add, dotProduct_add, dotProduct_smul, dotProduct_smul, dotProduct_smul,
        dotProduct_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
        smul_eq_mul, smul_eq_mul]
      have h00 := sortedEigenvector_orthonormal hA k0 k0
      have h11 := sortedEigenvector_orthonormal hA k1 k1
      have h01 := sortedEigenvector_orthonormal hA k0 k1
      have h10 := sortedEigenvector_orthonormal hA k1 k0
      rw [if_pos rfl] at h00 h11
      rw [if_neg hk01] at h01
      rw [if_neg hk01.symm] at h10
      change star α * (α * (hA.eigenvalues₀ k0 : ℂ) * (star v0 ⬝ᵥ v0) +
          β * (hA.eigenvalues₀ k1 : ℂ) * (star v0 ⬝ᵥ v1)) +
        star β * (α * (hA.eigenvalues₀ k0 : ℂ) * (star v1 ⬝ᵥ v0) +
          β * (hA.eigenvalues₀ k1 : ℂ) * (star v1 ⬝ᵥ v1)) = _
      rw [h00, h11, h01, h10]
      simp only [mul_one, mul_zero, add_zero, zero_add]
      calc star α * (α * (hA.eigenvalues₀ k0 : ℂ)) + star β * (β * (hA.eigenvalues₀ k1 : ℂ))
          = (hA.eigenvalues₀ k0 : ℂ) * (star α * α) + (hA.eigenvalues₀ k1 : ℂ) * (star β * β) := by ring
        _ = (hA.eigenvalues₀ k0 : ℂ) * ((‖α‖ ^ 2 : ℝ) : ℂ) +
            (hA.eigenvalues₀ k1 : ℂ) * ((‖β‖ ^ 2 : ℝ) : ℂ) := by
            rw [Complex.star_def, Complex.conj_mul', Complex.conj_mul',
              ← Complex.ofReal_pow, ← Complex.ofReal_pow]
        _ = _ := by push_cast; ring
    rw [hdot, Complex.ofReal_re]
  have hk_le : k1 ≤ k0 := by change Fintype.card ι - 2 ≤ Fintype.card ι - 1; omega
  have he0_le_e1 : hA.eigenvalues₀ k0 ≤ hA.eigenvalues₀ k1 := hA.eigenvalues₀_antitone hk_le
  have hupper : (star w ⬝ᵥ (A *ᵥ w)).re ≤ hA.eigenvalues₀ k1 * vecNormSq w := by
    rw [hray_w, hnorm_w]
    nlinarith [sq_nonneg ‖α‖]
  have hlower := hbound w horth
  nlinarith

/-- Weyl's perturbation inequality for the lowest eigenvalue `e₀`. -/
theorem abs_eigenvalues₀_min_sub_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) (hcard : 1 ≤ Fintype.card ι) :
    |hA.eigenvalues₀ ⟨Fintype.card ι - 1, Nat.sub_lt hcard Nat.zero_lt_one⟩ -
     hB.eigenvalues₀ ⟨Fintype.card ι - 1, Nat.sub_lt hcard Nat.zero_lt_one⟩| ≤
      opNorm (A - B) := by
  have hone : ∀ {X Y : Matrix ι ι ℂ} (hX : X.IsHermitian) (hY : Y.IsHermitian),
      hX.eigenvalues₀ ⟨Fintype.card ι - 1, Nat.sub_lt hcard Nat.zero_lt_one⟩ -
      hY.eigenvalues₀ ⟨Fintype.card ι - 1, Nat.sub_lt hcard Nat.zero_lt_one⟩ ≤ opNorm (X - Y) := by
    intro X Y hX hY
    let v := sortedEigenvector hY ⟨Fintype.card ι - 1, Nat.sub_lt hcard Nat.zero_lt_one⟩
    have hv1 : vecNormSq v = 1 := vecNormSq_sortedEigenvector hY _
    have hXv := eigenvalues₀_min_le_rayleigh hX hcard v
    rw [hv1, mul_one] at hXv
    have hYv : (star v ⬝ᵥ (Y *ᵥ v)).re = hY.eigenvalues₀ ⟨Fintype.card ι - 1, Nat.sub_lt hcard Nat.zero_lt_one⟩ := by
      rw [mulVec_sortedEigenvector, dotProduct_smul, smul_eq_mul, star_dotProduct_self_eq, hv1]
      simp
    have hdiff : (star v ⬝ᵥ (X *ᵥ v)).re - (star v ⬝ᵥ (Y *ᵥ v)).re =
        (star v ⬝ᵥ ((X - Y) *ᵥ v)).re := by
      rw [Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re]
    have habs := abs_re_star_dotProduct_mulVec_le (X - Y) v
    rw [hv1, mul_one] at habs
    linarith [(abs_le.mp habs).2]
  have h1 := hone hA hB
  have h2 := hone hB hA
  have hsym : opNorm (B - A) = opNorm (A - B) := by
    rw [← neg_sub A B, opNorm_neg]
  rw [hsym] at h2
  exact abs_le.mpr ⟨by linarith, h1⟩

/-- Weyl's perturbation inequality for the second-lowest eigenvalue `e₁`. -/
theorem abs_eigenvalues₀_second_sub_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) (hcard : 2 ≤ Fintype.card ι) :
    |hA.eigenvalues₀ ⟨Fintype.card ι - 2, by omega⟩ -
     hB.eigenvalues₀ ⟨Fintype.card ι - 2, by omega⟩| ≤
      opNorm (A - B) := by
  have hone : ∀ {X Y : Matrix ι ι ℂ} (hX : X.IsHermitian) (hY : Y.IsHermitian),
      hY.eigenvalues₀ ⟨Fintype.card ι - 2, by omega⟩ - opNorm (X - Y) ≤
      hX.eigenvalues₀ ⟨Fintype.card ι - 2, by omega⟩ := by
    intro X Y hX hY
    refine le_eigenvalues₀_second_of_orth hX hcard
      (sortedEigenvector hY ⟨Fintype.card ι - 1, by omega⟩) _ (fun w horth => ?_)
    have hYw := eigenvalues₀_second_le_rayleigh_of_orth hY hcard w horth
    have hdiff : (star w ⬝ᵥ (X *ᵥ w)).re - (star w ⬝ᵥ (Y *ᵥ w)).re =
        (star w ⬝ᵥ ((X - Y) *ᵥ w)).re := by
      rw [Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re]
    have habs := abs_re_star_dotProduct_mulVec_le (X - Y) w
    have hge : -(opNorm (X - Y) * vecNormSq w) ≤ (star w ⬝ᵥ ((X - Y) *ᵥ w)).re := (abs_le.mp habs).1
    nlinarith
  have h1 := hone hA hB
  have h2 := hone hB hA
  have hsym : opNorm (B - A) = opNorm (A - B) := by
    rw [← neg_sub A B, opNorm_neg]
  rw [hsym] at h2
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-! ### Part 3: Consequences for `ProductFrameRing` -/

theorem ProductFrameRing.gap_nonneg (P : ProductFrameRing) (s : ℝ) : 0 ≤ P.gap s := by
  unfold ProductFrameRing.gap ProductFrameRing.secondEnergy ProductFrameRing.groundEnergy
  have hle :
      (⟨Fintype.card ((x : Fin P.L) → Fin (P.D x)) - 2, card_sites_sub_two_lt P.hCard⟩ :
        Fin (Fintype.card ((x : Fin P.L) → Fin (P.D x)))) ≤
      ⟨Fintype.card ((x : Fin P.L) → Fin (P.D x)) - 1, card_sites_sub_one_lt P.hCard⟩ := by
    change Fintype.card _ - 2 ≤ Fintype.card _ - 1; omega
  exact sub_nonneg.mpr ((P.H_isHermitian s).eigenvalues₀_antitone hle)

theorem ProductFrameRing.abs_groundEnergy_sub_le (P : ProductFrameRing) (s t : ℝ) :
    |P.groundEnergy s - P.groundEnergy t| ≤ opNorm P.V * |s - t| := by
  have hdiff : P.H s - P.H t = ((s - t : ℝ) : ℂ) • P.V := by
    unfold ProductFrameRing.H
    push_cast
    rw [sub_smul]
    abel
  have hweyl := abs_eigenvalues₀_min_sub_le (P.H_isHermitian s) (P.H_isHermitian t)
    (le_trans (Nat.succ_le_succ (Nat.zero_le 1)) P.hCard)
  rw [hdiff, opNorm_smul, Complex.norm_real, Real.norm_eq_abs, mul_comm] at hweyl
  exact hweyl

theorem ProductFrameRing.abs_gap_sub_le (P : ProductFrameRing) (s t : ℝ) :
    |P.gap s - P.gap t| ≤ 2 * opNorm P.V * |s - t| := by
  have hdiff : P.H s - P.H t = ((s - t : ℝ) : ℂ) • P.V := by
    unfold ProductFrameRing.H
    push_cast
    rw [sub_smul]
    abel
  have h0 := abs_eigenvalues₀_min_sub_le (P.H_isHermitian s) (P.H_isHermitian t)
    (le_trans (Nat.succ_le_succ (Nat.zero_le 1)) P.hCard)
  have h1 := abs_eigenvalues₀_second_sub_le (P.H_isHermitian s) (P.H_isHermitian t) P.hCard
  rw [hdiff, opNorm_smul, Complex.norm_real, Real.norm_eq_abs, mul_comm] at h0 h1
  unfold ProductFrameRing.gap ProductFrameRing.secondEnergy ProductFrameRing.groundEnergy
  have htri :
      |(P.H_isHermitian s).eigenvalues₀ ⟨_, card_sites_sub_two_lt P.hCard⟩ -
       (P.H_isHermitian s).eigenvalues₀ ⟨_, card_sites_sub_one_lt P.hCard⟩ -
       ((P.H_isHermitian t).eigenvalues₀ ⟨_, card_sites_sub_two_lt P.hCard⟩ -
        (P.H_isHermitian t).eigenvalues₀ ⟨_, card_sites_sub_one_lt P.hCard⟩)| ≤
      |(P.H_isHermitian s).eigenvalues₀ ⟨_, card_sites_sub_two_lt P.hCard⟩ -
       (P.H_isHermitian t).eigenvalues₀ ⟨_, card_sites_sub_two_lt P.hCard⟩| +
      |(P.H_isHermitian s).eigenvalues₀ ⟨_, card_sites_sub_one_lt P.hCard⟩ -
       (P.H_isHermitian t).eigenvalues₀ ⟨_, card_sites_sub_one_lt P.hCard⟩| := by
    have : (P.H_isHermitian s).eigenvalues₀ ⟨_, card_sites_sub_two_lt P.hCard⟩ -
        (P.H_isHermitian s).eigenvalues₀ ⟨_, card_sites_sub_one_lt P.hCard⟩ -
        ((P.H_isHermitian t).eigenvalues₀ ⟨_, card_sites_sub_two_lt P.hCard⟩ -
         (P.H_isHermitian t).eigenvalues₀ ⟨_, card_sites_sub_one_lt P.hCard⟩) =
        ((P.H_isHermitian s).eigenvalues₀ ⟨_, card_sites_sub_two_lt P.hCard⟩ -
         (P.H_isHermitian t).eigenvalues₀ ⟨_, card_sites_sub_two_lt P.hCard⟩) -
        ((P.H_isHermitian s).eigenvalues₀ ⟨_, card_sites_sub_one_lt P.hCard⟩ -
         (P.H_isHermitian t).eigenvalues₀ ⟨_, card_sites_sub_one_lt P.hCard⟩) := by ring
    rw [this]
    exact abs_sub _ _
  linarith

theorem ProductFrameRing.gap_continuousOn (P : ProductFrameRing) :
    ContinuousOn P.gap (Set.Icc 0 1) := by
  have hcont : Continuous P.gap := by
    rw [Metric.continuous_iff]
    intro s ε hε
    refine ⟨ε / (2 * opNorm P.V + 1), div_pos hε (by linarith [opNorm_nonneg P.V]), fun t ht => ?_⟩
    rw [Real.dist_eq] at ht ⊢
    have hlip := P.abs_gap_sub_le t s
    have hpos : 0 < 2 * opNorm P.V + 1 := by linarith [opNorm_nonneg P.V]
    have hmul : 2 * opNorm P.V * |t - s| < (2 * opNorm P.V + 1) * (ε / (2 * opNorm P.V + 1)) := by
      calc 2 * opNorm P.V * |t - s|
          ≤ (2 * opNorm P.V + 1) * |t - s| :=
            mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
        _ < (2 * opNorm P.V + 1) * (ε / (2 * opNorm P.V + 1)) :=
            mul_lt_mul_of_pos_left ht hpos
    rw [mul_div_cancel₀ _ (ne_of_gt hpos)] at hmul
    linarith
  exact hcont.continuousOn

theorem ProductFrameRing.vecNormSq_omega (P : ProductFrameRing) :
    vecNormSq P.omega = 1 := by
  unfold vecNormSq ProductFrameRing.omega
  have hprod :
      ∑ σ : (x : Fin P.L) → Fin (P.D x), ‖∏ x : Fin P.L, P.omegaSite x (σ x)‖ ^ 2 =
      ∏ x : Fin P.L, ∑ a : Fin (P.D x), ‖P.omegaSite x a‖ ^ 2 := by
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl (fun σ _ => ?_)
    rw [norm_prod, Finset.prod_pow]
  rw [hprod]
  exact Finset.prod_eq_one (fun x _ => P.hOmegaUnit x)

theorem ProductFrameRing.vacProj_mulVec (P : ProductFrameRing) (w : ((x : Fin P.L) → Fin (P.D x)) → ℂ) :
    P.vacProj *ᵥ w = (star P.omega ⬝ᵥ w) • P.omega := by
  ext σ
  simp only [Matrix.mulVec, dotProduct, ProductFrameRing.vacProj, Pi.smul_apply, smul_eq_mul,
    Pi.star_apply, Finset.mul_sum]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl (fun τ _ => by ring)

theorem ProductFrameRing.rayleigh_G_ge_g_of_orth (P : ProductFrameRing) (hB : P.SatisfiesBounds)
    (w : ((x : Fin P.L) → Fin (P.D x)) → ℂ) (horth : star P.omega ⬝ᵥ w = 0) :
    P.g * vecNormSq w ≤ (star w ⬝ᵥ (P.G *ᵥ w)).re := by
  have hpsd := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hB.gap_bound).2 w
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec,
    P.vacProj_mulVec, horth, zero_smul, sub_zero, dotProduct_sub, dotProduct_smul,
    smul_eq_mul, star_dotProduct_self_eq] at hpsd
  have hre := (Complex.le_def.mp hpsd).1
  simp only [Complex.zero_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero] at hre
  linarith

theorem ProductFrameRing.rayleigh_G_nonneg (P : ProductFrameRing) (hB : P.SatisfiesBounds)
    (w : ((x : Fin P.L) → Fin (P.D x)) → ℂ) :
    0 ≤ (star w ⬝ᵥ (P.G *ᵥ w)).re := by
  have hpsd := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hB.gap_bound).2 w
  have hre := (Complex.le_def.mp hpsd).1
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec,
    P.vacProj_mulVec, dotProduct_sub, dotProduct_smul, dotProduct_sub, dotProduct_smul,
    smul_eq_mul, smul_eq_mul, star_dotProduct_self_eq] at hre
  have hcs := norm_star_dotProduct_le P.omega w
  rw [P.vecNormSq_omega, Real.sqrt_one, one_mul] at hcs
  have hnorm_le : ‖star P.omega ⬝ᵥ w‖ ^ 2 ≤ vecNormSq w := by
    have hsq := mul_self_le_mul_self (norm_nonneg _) hcs
    rwa [Real.mul_self_sqrt (vecNormSq_nonneg w), ← sq] at hsq
  have hprod : (star w ⬝ᵥ P.omega) * (star P.omega ⬝ᵥ w) = ((‖star P.omega ⬝ᵥ w‖ ^ 2 : ℝ) : ℂ) := by
    have hstar : star w ⬝ᵥ P.omega = star (star P.omega ⬝ᵥ w) := by
      simp [dotProduct, mul_comm]
    rw [hstar, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow]
  have hterm : ((star P.omega ⬝ᵥ w) * (star w ⬝ᵥ P.omega)) = ((‖star P.omega ⬝ᵥ w‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_comm, hprod]
  rw [hterm] at hre
  simp only [Complex.zero_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im] at hre
  nlinarith [P.hg]

theorem ProductFrameRing.groundEnergy_zero (P : ProductFrameRing) (hB : P.SatisfiesBounds) :
    P.groundEnergy 0 = 0 := by
  have hH0 : P.H 0 = P.G := by simp [ProductFrameRing.H]
  have hle : P.groundEnergy 0 ≤ 0 := by
    have hmin := eigenvalues₀_min_le_rayleigh (P.H_isHermitian 0)
      (le_trans (Nat.succ_le_succ (Nat.zero_le 1)) P.hCard) P.omega
    have hzero : (star P.omega ⬝ᵥ (P.H 0 *ᵥ P.omega)).re = 0 := by
      rw [hH0, hB.annihilates, dotProduct_zero, Complex.zero_re]
    rw [P.vecNormSq_omega, mul_one, hzero] at hmin
    exact hmin
  have hge : 0 ≤ P.groundEnergy 0 := by
    let v := sortedEigenvector (P.H_isHermitian 0) ⟨_, card_sites_sub_one_lt P.hCard⟩
    have hv1 : vecNormSq v = 1 := vecNormSq_sortedEigenvector (P.H_isHermitian 0) _
    have hray : (star v ⬝ᵥ (P.G *ᵥ v)).re = P.groundEnergy 0 := by
      rw [← hH0, mulVec_sortedEigenvector, dotProduct_smul, smul_eq_mul,
        star_dotProduct_self_eq, hv1]
      simp [ProductFrameRing.groundEnergy]
    rw [← hray]
    exact P.rayleigh_G_nonneg hB v
  linarith

theorem ProductFrameRing.gap_zero_ge (P : ProductFrameRing) (hB : P.SatisfiesBounds) :
    P.g ≤ P.gap 0 := by
  unfold ProductFrameRing.gap
  rw [P.groundEnergy_zero hB, sub_zero]
  unfold ProductFrameRing.secondEnergy
  refine le_eigenvalues₀_second_of_orth (P.H_isHermitian 0) P.hCard P.omega P.g (fun w horth => ?_)
  have hH0 : P.H 0 = P.G := by simp [ProductFrameRing.H]
  rw [hH0]
  exact P.rayleigh_G_ge_g_of_orth hB w horth

/-- Key gap lower bound from unitary conjugation:
if `U` is unitary, `0 ≤ c`, and `U (H_s - e₀(s) 1) Uᴴ ≥ c G` in quadratic form,
then `c * P.g ≤ P.gap s`. -/
theorem ProductFrameRing.gap_ge_of_unitary_lower_bound (P : ProductFrameRing)
    (hB : P.SatisfiesBounds) (s c : ℝ) (hc : 0 ≤ c)
    (U : Matrix ((x : Fin P.L) → Fin (P.D x)) ((x : Fin P.L) → Fin (P.D x)) ℂ)
    (hU1 : U * Uᴴ = 1) (hU2 : Uᴴ * U = 1)
    (hbound : ∀ w : ((x : Fin P.L) → Fin (P.D x)) → ℂ,
      c * (star w ⬝ᵥ (P.G *ᵥ w)).re ≤
        (star w ⬝ᵥ ((U * (P.H s - (P.groundEnergy s : ℂ) • 1) * Uᴴ) *ᵥ w)).re) :
    c * P.g ≤ P.gap s := by
  unfold ProductFrameRing.gap
  have hsecond : P.groundEnergy s + c * P.g ≤ P.secondEnergy s := by
    unfold ProductFrameRing.secondEnergy
    refine le_eigenvalues₀_second_of_orth (P.H_isHermitian s) P.hCard (Uᴴ *ᵥ P.omega) _
      (fun v horth => ?_)
    let w := U *ᵥ v
    have hw_orth : star P.omega ⬝ᵥ w = 0 := by
      dsimp only [w]
      have h1 : star (Uᴴ *ᵥ P.omega) ⬝ᵥ v = star P.omega ⬝ᵥ (U *ᵥ v) := by
        rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose, Matrix.dotProduct_mulVec]
      rw [← h1]
      exact horth
    have hnorm : vecNormSq w = vecNormSq v := by
      rw [vecNormSq_eq_norm_sq, vecNormSq_eq_norm_sq]
      have h := unitary_preserves_euclidean_norm hU2 (WithLp.toLp 2 v)
      exact congrArg (· ^ 2) h
    have hquad :
        (star w ⬝ᵥ ((U * (P.H s - (P.groundEnergy s : ℂ) • 1) * Uᴴ) *ᵥ w)).re =
        (star v ⬝ᵥ (P.H s *ᵥ v)).re - P.groundEnergy s * vecNormSq v := by
      have h1 : star w ⬝ᵥ ((U * (P.H s - (P.groundEnergy s : ℂ) • 1) * Uᴴ) *ᵥ w) =
          star v ⬝ᵥ ((P.H s - (P.groundEnergy s : ℂ) • 1) *ᵥ v) := by
        dsimp only [w]
        rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc, hU2, Matrix.mul_one,
          Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
          ← Matrix.mul_assoc Uᴴ U, hU2, Matrix.one_mul]
      rw [h1, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        dotProduct_sub, dotProduct_smul, smul_eq_mul, star_dotProduct_self_eq]
      simp [Complex.sub_re, Complex.mul_re]
    have hG := P.rayleigh_G_ge_g_of_orth hB w hw_orth
    have hb := hbound w
    rw [hquad] at hb
    rw [hnorm] at hG
    have hcg : c * P.g * vecNormSq v ≤ c * (star w ⬝ᵥ (P.G *ᵥ w)).re := by
      have := mul_le_mul_of_nonneg_left hG hc
      linarith
    nlinarith
  linarith

end UniqueGroundState1DSpectralGap
