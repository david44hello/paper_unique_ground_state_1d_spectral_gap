-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import UniqueGroundState1DSpectralGap.Joining.Defs
public import UniqueGroundState1DSpectralGap.Proofs.Sec7_ThresholdLowerBridge
public import UniqueGroundState1DSpectralGap.Proofs.Sec7_ThresholdLowerComplete

@[expose] public section

namespace UniqueGroundState1DSpectralGap

open scoped BigOperators Matrix ComplexOrder Kronecker
open Filter Topology

/-! # The state `ω ⊗ ω` on two lines -/

namespace Joinoperator

/-- A positive semidefinite matrix is of the form `Bᴴ B`. -/
theorem exists_eq_conjTranspose_mul_self {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℂ}
    (hA : A.PosSemidef) : ∃ B : Matrix ι ι ℂ, A = Bᴴ * B := by
  let hH := hA.isHermitian
  let U : Matrix ι ι ℂ := (hH.eigenvectorUnitary : Matrix ι ι ℂ)
  have hst : A = U * Matrix.diagonal (fun k => ((hH.eigenvalues k : ℝ) : ℂ)) * Uᴴ := by
    simpa [U, Unitary.conjStarAlgAut_apply, Function.comp_def, Matrix.star_eq_conjTranspose]
      using hH.spectral_theorem
  refine ⟨Matrix.diagonal (fun k => ((Real.sqrt (hH.eigenvalues k) : ℝ) : ℂ)) * Uᴴ, ?_⟩
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.diagonal_conjTranspose,
    Matrix.mul_assoc, ← Matrix.mul_assoc (Matrix.diagonal _), Matrix.diagonal_mul_diagonal]
  conv_lhs => rw [hst]
  rw [Matrix.mul_assoc]
  congr 1; congr 1; ext a b; simp only [Matrix.diagonal_apply]
  split_ifs with hab
  · subst hab
    simp only [Pi.star_apply, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (hA.eigenvalues_nonneg a)]
  · rfl

/-! ### Products of two local operators -/

section
variable {d len : ℕ}

theorem tensor_add_left (A A' B : LocalObs d len) :
    tensorTwoCopy (A + A') B = tensorTwoCopy A B + tensorTwoCopy A' B := by
  ext σ τ; simp only [tensorTwoCopy, Matrix.add_apply, add_mul]

theorem tensor_add_right (A B B' : LocalObs d len) :
    tensorTwoCopy A (B + B') = tensorTwoCopy A B + tensorTwoCopy A B' := by
  ext σ τ; simp only [tensorTwoCopy, Matrix.add_apply, mul_add]

theorem tensor_smul_left (c : ℂ) (A B : LocalObs d len) :
    tensorTwoCopy (c • A) B = c • tensorTwoCopy A B := by
  ext σ τ; simp only [tensorTwoCopy, Matrix.smul_apply, smul_eq_mul, mul_assoc]

theorem tensor_smul_right (c : ℂ) (A B : LocalObs d len) :
    tensorTwoCopy A (c • B) = c • tensorTwoCopy A B := by
  ext σ τ; simp only [tensorTwoCopy, Matrix.smul_apply, smul_eq_mul]; ring

theorem tensor_one : tensorTwoCopy (1 : LocalObs d len) (1 : LocalObs d len) = 1 := by
  ext ⟨σ₁, σ₂⟩ ⟨τ₁, τ₂⟩
  simp only [tensorTwoCopy, Matrix.one_apply, Prod.mk.injEq]
  by_cases h₁ : σ₁ = τ₁ <;> by_cases h₂ : σ₂ = τ₂ <;> simp [h₁, h₂]

theorem tensor_conjTranspose (A B : LocalObs d len) :
    (tensorTwoCopy A B)ᴴ = tensorTwoCopy Aᴴ Bᴴ := by
  ext σ τ; simp only [tensorTwoCopy, Matrix.conjTranspose_apply, star_mul']

theorem tensor_mul (A A' B B' : LocalObs d len) :
    tensorTwoCopy A B * tensorTwoCopy A' B' = tensorTwoCopy (A * A') (B * B') := by
  ext σ τ
  simp only [tensorTwoCopy, Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => by ring))

theorem eval_tensor (α β A B : LocalObs d len) :
    twoCopyEval (tensorTwoCopy α β) (tensorTwoCopy A B) = densityEval α A * densityEval β B := by
  unfold twoCopyEval densityEval
  rw [tensor_mul]
  simp only [Matrix.trace, Matrix.diag_apply, tensorTwoCopy, Fintype.sum_prod_type, Finset.sum_mul_sum]

theorem embed_one {N : ℕ} (off : ℕ) (hoff : off + len ≤ N) :
    embedTwoCopySub off hoff (1 : TwoCopyObs d len) = 1 := by
  rw [← tensor_one, embedTwoCopySub_tensorTwoCopy, embedSubinterval_one, tensor_one]

end

/-! ### The state `ω ⊗ ω` -/

section
variable {d : ℕ}

theorem eval_prodDensity_tensor (ω : InfiniteLineState d) (K : ℕ) (A B : LocalObs d (2 * K + 1)) :
    twoCopyEval (prodDensity ω K) (tensorTwoCopy A B) =
      ω.eval (-(K : ℤ)) (2 * K + 1) A * ω.eval (-(K : ℤ)) (2 * K + 1) B := by
  unfold prodDensity
  rw [eval_tensor, densityEval_stateDensityMatrix, densityEval_stateDensityMatrix]

theorem eval_embedSubinterval (ω : InfiniteLineState d) {len N : ℕ} (a b : ℤ) (off : ℕ) (hoff : off + len ≤ N)
    (hab : a + (off : ℤ) = b) (A : LocalObs d len) :
    ω.eval a N (embedSubinterval off hoff A) = ω.eval b len A := by
  subst hab
  rw [← densityEval_stateDensityMatrix, ← densityEval_restrictSubinterval,
    restrictSubinterval_stateDensityMatrix, densityEval_stateDensityMatrix]

theorem prodDensity_posSemidef (ω : InfiniteLineState d) (K : ℕ) : (prodDensity ω K).PosSemidef :=
  tensorTwoCopy_posSemidef (stateDensityMatrix_isDensityMatrix ω _ _).1 (stateDensityMatrix_isDensityMatrix ω _ _).1

/-- `ω ⊗ ω` as a linear functional on the operators of the window `[-K, K]`. -/
noncomputable def prodState (ω : InfiniteLineState d) (K : ℕ) : TwoCopyObs d (2 * K + 1) →ₗ[ℂ] ℂ where
  toFun Y := twoCopyEval (prodDensity ω K) Y
  map_add' := twoCopyEval_add _
  map_smul' := twoCopyEval_smul _

theorem prodState_apply (ω : InfiniteLineState d) (K : ℕ) (Y : TwoCopyObs d (2 * K + 1)) :
    prodState ω K Y = twoCopyEval (prodDensity ω K) Y := rfl

theorem prodState_one (ω : InfiniteLineState d) (K : ℕ) : prodState ω K 1 = 1 := by
  rw [prodState_apply, ← tensor_one, eval_prodDensity_tensor, ω.map_one, one_mul]

/-- Two linear functionals that agree on products are equal. -/
theorem linearMap_ext_tensor {len : ℕ} {f g : TwoCopyObs d len →ₗ[ℂ] ℂ}
    (h : ∀ A B, f (tensorTwoCopy A B) = g (tensorTwoCopy A B)) (Y : TwoCopyObs d len) : f Y = g Y := by
  rw [twoCopyObs_eq_sum_single_tensor Y]
  simp only [map_sum, map_smul, h]

theorem prodState_embed (ω : InfiniteLineState d) (K j : ℕ) (Y : TwoCopyObs d (2 * K + 1)) :
    prodState ω (K + j) (embedTwoCopySub j (by omega : j + (2 * K + 1) ≤ 2 * (K + j) + 1) Y) = prodState ω K Y := by
  let E : TwoCopyObs d (2 * K + 1) →ₗ[ℂ] TwoCopyObs d (2 * (K + j) + 1) :=
    { toFun := embedTwoCopySub j (by omega : j + (2 * K + 1) ≤ 2 * (K + j) + 1)
      map_add' := embedTwoCopySub_add _ _
      map_smul' := embedTwoCopySub_smul _ _ }
  refine linearMap_ext_tensor (f := (prodState ω (K + j)).comp E) (g := prodState ω K) (fun A B => ?_) Y
  change prodState ω (K + j) (embedTwoCopySub j (by omega : j + (2 * K + 1) ≤ 2 * (K + j) + 1) (tensorTwoCopy A B)) = _
  rw [embedTwoCopySub_tensorTwoCopy, prodState_apply, prodState_apply, eval_prodDensity_tensor,
    eval_prodDensity_tensor, eval_embedSubinterval ω _ (-(K : ℤ)) j _ (by push_cast; ring),
    eval_embedSubinterval ω _ (-(K : ℤ)) j _ (by push_cast; ring)]

theorem prodState_star (ω : InfiniteLineState d) (K : ℕ) (Y : TwoCopyObs d (2 * K + 1)) :
    prodState ω K Yᴴ = star (prodState ω K Y) :=
  twoCopyEval_conjTranspose (prodDensity_posSemidef ω K).isHermitian Y

theorem prodState_pos (ω : InfiniteLineState d) (K : ℕ) (Y : TwoCopyObs d (2 * K + 1)) :
    0 ≤ (prodState ω K (Yᴴ * Y)).re :=
  (twoCopyEval_pos (prodDensity_posSemidef ω K) (Matrix.posSemidef_conjTranspose_mul_self Y)).2

end

/-! ### Local operators placed in a symmetric window -/

section
variable {d : ℕ}

/-- The window `[a, a + m)` lies in `[-K, K]`. -/
def Fits (K : ℕ) (a : ℤ) (m : ℕ) : Prop := 0 ≤ a + K ∧ a + m ≤ K + 1

/-- The operator `A` of the window `[a, a + m)`, seen in the window `[-K, K]`. -/
noncomputable def place (K : ℕ) (a : ℤ) (m : ℕ) (h : Fits K a m) (A : LocalObs d m) : LocalObs d (2 * K + 1) :=
  embedSubinterval (a + K).toNat (by obtain ⟨h₁, h₂⟩ := h; omega) A

theorem place_embed {K a m} (h : Fits K a m) (j : ℕ) (h' : Fits (K + j) a m) (A : LocalObs d m) :
    embedSubinterval j (by omega : j + (2 * K + 1) ≤ 2 * (K + j) + 1) (place K a m h A) = place (K + j) a m h' A := by
  unfold place
  rw [embedSubinterval_comp]
  exact embedSubinterval_congr (by obtain ⟨h₁, h₂⟩ := h; push_cast; omega) _ _ A

theorem place_shift {K : ℕ} {a : ℤ} {l m r : ℕ} (h : Fits K (a - l) (l + m + r)) (h' : Fits K a m) (A : LocalObs d m) :
    place K (a - l) (l + m + r) h (shiftEmbed l m r A) = place K a m h' A := by
  unfold place
  rw [shiftEmbed_eq_embedSubinterval, embedSubinterval_comp]
  exact embedSubinterval_congr (by obtain ⟨h₁, h₂⟩ := h; omega) _ _ A

theorem eval_place (ω : InfiniteLineState d) {K a m} (h : Fits K a m) (A : LocalObs d m) :
    ω.eval (-(K : ℤ)) (2 * K + 1) (place K a m h A) = ω.eval a m A :=
  eval_embedSubinterval ω _ _ _ _ (by obtain ⟨h₁, h₂⟩ := h; omega) A

theorem place_one {K a m} (h : Fits K a m) : place K a m h (1 : LocalObs d m) = 1 := embedSubinterval_one _ _

theorem place_posSemidef {K a m} (h : Fits K a m) {A : LocalObs d m} (hA : A.PosSemidef) :
    (place K a m h A).PosSemidef := by
  obtain ⟨B, rfl⟩ := exists_eq_conjTranspose_mul_self hA
  unfold place
  rw [embedSubinterval_mul, ← embedSubinterval_conjTranspose]
  exact Matrix.posSemidef_conjTranspose_mul_self _

end

end Joinoperator

end UniqueGroundState1DSpectralGap
