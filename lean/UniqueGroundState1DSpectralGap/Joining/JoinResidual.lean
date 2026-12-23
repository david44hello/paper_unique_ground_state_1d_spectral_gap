-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import UniqueGroundState1DSpectralGap.Joining.Gns
public import UniqueGroundState1DSpectralGap.Joining.ProductState

@[expose] public section

namespace UniqueGroundState1DSpectralGap

open scoped BigOperators Matrix ComplexOrder Kronecker InnerProductSpace
open Filter Topology

/-! # The residual of a local operator on two lines

The residual `joinZ` is linear, it does not depend on the window in which the operator is seen, and in a ground state of both
lines its expectation against the operator itself is real. -/

namespace Joinoperator

section
variable {spec : SpinChainSpec}

theorem joinX_add (k : ℕ) (X Y : TwoCopyObs spec.d (2 * k + 1)) :
    joinX spec k (X + Y) = joinX spec k X + joinX spec k Y := embedTwoCopySub_add _ _ X Y

theorem joinX_smul (k : ℕ) (c : ℂ) (X : TwoCopyObs spec.d (2 * k + 1)) :
    joinX spec k (c • X) = c • joinX spec k X := embedTwoCopySub_smul _ _ c X

theorem joinX_mul (k : ℕ) (X Y : TwoCopyObs spec.d (2 * k + 1)) :
    joinX spec k (X * Y) = joinX spec k X * joinX spec k Y := embedTwoCopySub_mul _ _ X Y

theorem joinX_conjTranspose (k : ℕ) (X : TwoCopyObs spec.d (2 * k + 1)) :
    (joinX spec k X)ᴴ = joinX spec k Xᴴ := embedTwoCopySub_conjTranspose _ _ X

theorem joinZ_add (k : ℕ) (X Y : TwoCopyObs spec.d (2 * k + 1)) :
    joinZ spec k (X + Y) = joinZ spec k X + joinZ spec k Y := by
  unfold joinZ
  rw [joinX_add]
  simp only [Matrix.mul_add, Matrix.add_mul]
  abel

theorem joinZ_smul (k : ℕ) (c : ℂ) (X : TwoCopyObs spec.d (2 * k + 1)) :
    joinZ spec k (c • X) = c • joinZ spec k X := by
  unfold joinZ
  rw [joinX_smul]
  simp only [Matrix.mul_smul, Matrix.smul_mul, smul_add, smul_sub]

/-- In a large window the residual does not see how the operator was placed. -/
theorem embed_joinZ_embed (K j : ℕ) (hj : j + (2 * K + 1) ≤ 2 * (K + j) + 1) (X : TwoCopyObs spec.d (2 * K + 1))
    (m : ℕ) (hm : K + j + spec.r ≤ m) :
    embedTwoCopySub (2 * m - (K + j + spec.r))
        (by omega : (2 * m - (K + j + spec.r)) + (2 * (K + j + spec.r) + 1) ≤ m + (2 * m + 1) + m)
        (joinZ spec (K + j) (embedTwoCopySub j hj X)) =
      embedTwoCopySub (2 * m - (K + spec.r))
        (by omega : (2 * m - (K + spec.r)) + (2 * (K + spec.r) + 1) ≤ m + (2 * m + 1) + m) (joinZ spec K X) := by
  have h1 := twoWindowZ_eq_embedTwoCopySub_local (d := spec.d) (r := spec.r) (k := K + j) (m := m) spec.hr hm spec.p
    (embedTwoCopySub j hj X)
  have h2 := twoWindowZ_eq_embedTwoCopySub_local (d := spec.d) (r := spec.r) (k := K) (m := m) spec.hr (by omega) spec.p X
  have h3 : embedTwoWindow (by omega : K + j ≤ m) (embedTwoCopySub j hj X) = embedTwoWindow (by omega : K ≤ m) X := by
    rw [embedTwoWindow_eq_embedTwoCopySub, embedTwoWindow_eq_embedTwoCopySub, embedTwoCopySub_comp]
    exact embedTwoCopySub_congr (by omega) _ _ X
  refine h1.symm.trans (Eq.trans ?_ h2)
  unfold twoWindowZ
  rw [h3]

/-! ### Commutators in a ground state -/

/-- In a ground state of the line the commutator of the Hamiltonian with a local operator has expectation zero. -/
theorem groundState_commutator {ω : InfiniteLineState spec.d} (hω : IsGroundState spec ω) (a : ℤ) (m : ℕ)
    (A : LocalObs spec.d m) :
    ω.eval (a - ↑(spec.r - 1)) ((spec.r - 1) + m + (spec.r - 1)) (localCommutator spec m A) = 0 := by
  set z := ω.eval (a - ↑(spec.r - 1)) ((spec.r - 1) + m + (spec.r - 1)) (localCommutator spec m A) with hz
  have key : ∀ c : ℂ, localEnergy spec ω a m (1 + c • A) = c * z + star c * c * localEnergy spec ω a m A := by
    intro c
    have he : shiftEmbed (spec.r - 1) m (spec.r - 1) (1 + c • A) =
        1 + c • shiftEmbed (spec.r - 1) m (spec.r - 1) A := by
      simp only [shiftEmbed_eq_embedSubinterval, embedSubinterval_add, embedSubinterval_smul, embedSubinterval_one]
    have hcomm : localCommutator spec m (1 + c • A) = c • localCommutator spec m A := by
      simp only [localCommutator, he, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.one_mul,
        Matrix.mul_smul, Matrix.smul_mul, smul_sub]
      abel
    simp only [localEnergy, he, hcomm]
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_one, Matrix.conjTranspose_smul, Matrix.add_mul, Matrix.one_mul,
      Matrix.mul_smul, Matrix.smul_mul, smul_smul, ω.map_add, ω.map_smul, ω.map_smul, mul_comm c (star c)]
  have h0 := (hω a m A).1
  have h1 := (hω a m (1 + (1 : ℂ) • A)).1
  have h2 := (hω a m (1 + Complex.I • A)).1
  rw [key] at h1 h2
  have hI : star Complex.I * Complex.I = 1 := by
    rw [Complex.star_def, Complex.conj_I, neg_mul, Complex.I_mul_I, neg_neg]
  rw [star_one, one_mul, one_mul, one_mul, Complex.add_im, h0, add_zero] at h1
  rw [hI, one_mul, Complex.add_im, h0, add_zero, Complex.I_mul_im] at h2
  exact Complex.ext h2 h1

/-- The interaction terms of one line that meet the window `[-k, k]`. -/
def lineHam (spec : SpinChainSpec) (k : ℕ) : LocalObs spec.d (2 * (k + spec.r) + 1) :=
  ∑ t : Fin (2 * k + spec.r), embedSubinterval (t.val + 1) (localSumHam_bound t) spec.p

theorem localSumHam_eq (k : ℕ) :
    localSumHam spec.d spec.r k spec.p = tensorTwoCopy (lineHam spec k) 1 + tensorTwoCopy 1 (lineHam spec k) := rfl

theorem lineHam_isHermitian (k : ℕ) : (lineHam spec k)ᴴ = lineHam spec k := by
  unfold lineHam
  rw [Matrix.conjTranspose_sum]
  exact Finset.sum_congr rfl (fun t _ => by rw [embedSubinterval_conjTranspose, spec.hp_herm.eq])

theorem localSumHam_isHermitian (k : ℕ) :
    (localSumHam spec.d spec.r k spec.p)ᴴ = localSumHam spec.d spec.r k spec.p := by
  rw [localSumHam_eq, Matrix.conjTranspose_add, tensor_conjTranspose, tensor_conjTranspose, lineHam_isHermitian,
    Matrix.conjTranspose_one]

theorem eval_lineHam_commutator {ω : InfiniteLineState spec.d} (hω : IsGroundState spec ω) (k : ℕ)
    (A : LocalObs spec.d (2 * k + 1)) :
    let Ae := embedSubinterval spec.r (by omega : spec.r + (2 * k + 1) ≤ 2 * (k + spec.r) + 1) A
    ω.eval (-((k + spec.r : ℕ) : ℤ)) (2 * (k + spec.r) + 1) (lineHam spec k * Ae - Ae * lineHam spec k) = 0 := by
  intro Ae
  have hr := spec.hr
  have hoff : 1 + ((spec.r - 1) + (2 * k + 1) + (spec.r - 1)) ≤ 2 * (k + spec.r) + 1 := by omega
  have hH : embedSubinterval 1 hoff (meetingHam spec (2 * k + 1)) = lineHam spec k := by
    unfold meetingHam lineHam
    simp only [embedSubinterval_sum]
    refine Finset.sum_congr rfl (fun t _ => ?_)
    rw [embedSubinterval_comp]
    exact embedSubinterval_congr (Nat.add_comm _ _) _ _ _
  have hA : embedSubinterval 1 hoff (shiftEmbed (spec.r - 1) (2 * k + 1) (spec.r - 1) A) = Ae := by
    rw [shiftEmbed_eq_embedSubinterval, embedSubinterval_comp]
    exact embedSubinterval_congr (by omega) _ _ _
  have hC : lineHam spec k * Ae - Ae * lineHam spec k =
      embedSubinterval 1 hoff (localCommutator spec (2 * k + 1) A) := by
    simp only [localCommutator]
    rw [embedSubinterval_sub, embedSubinterval_mul, embedSubinterval_mul, hH, hA]
  rw [hC, eval_embedSubinterval ω _ (-(k : ℤ) - ↑(spec.r - 1)) 1 hoff (by push_cast [Nat.cast_sub hr]; ring)]
  exact groundState_commutator hω _ _ A

/-- The commutator with the Hamiltonian of both lines, as a linear map. -/
noncomputable def commMap (spec : SpinChainSpec) (k : ℕ) :
    TwoCopyObs spec.d (2 * k + 1) →ₗ[ℂ] TwoCopyObs spec.d (2 * (k + spec.r) + 1) where
  toFun Y := localSumHam spec.d spec.r k spec.p * joinX spec k Y - joinX spec k Y * localSumHam spec.d spec.r k spec.p
  map_add' X Y := by
    rw [joinX_add]; simp only [Matrix.mul_add, Matrix.add_mul]; abel
  map_smul' c X := by
    rw [joinX_smul]; simp only [Matrix.mul_smul, Matrix.smul_mul, smul_sub, RingHom.id_apply]

/-- In `ω ⊗ ω` the commutator of the Hamiltonian of both lines with a local operator has expectation zero. -/
theorem prodState_commutator {ω : InfiniteLineState spec.d} (hω : IsGroundState spec ω) (k : ℕ)
    (Y : TwoCopyObs spec.d (2 * k + 1)) : prodState ω (k + spec.r) (commMap spec k Y) = 0 := by
  refine linearMap_ext_tensor (f := (prodState ω (k + spec.r)).comp (commMap spec k)) (g := 0) (fun A B => ?_) Y
  change prodState ω (k + spec.r) (localSumHam spec.d spec.r k spec.p * joinX spec k (tensorTwoCopy A B) -
    joinX spec k (tensorTwoCopy A B) * localSumHam spec.d spec.r k spec.p) = 0
  have hX : joinX spec k (tensorTwoCopy A B) = tensorTwoCopy
      (embedSubinterval spec.r (by omega : spec.r + (2 * k + 1) ≤ 2 * (k + spec.r) + 1) A)
      (embedSubinterval spec.r (by omega : spec.r + (2 * k + 1) ≤ 2 * (k + spec.r) + 1) B) :=
    embedTwoCopySub_tensorTwoCopy _ _ A B
  have hA := eval_lineHam_commutator hω k A
  have hB := eval_lineHam_commutator hω k B
  rw [hX, localSumHam_eq]
  set Ae := embedSubinterval spec.r (by omega : spec.r + (2 * k + 1) ≤ 2 * (k + spec.r) + 1) A
  set Be := embedSubinterval spec.r (by omega : spec.r + (2 * k + 1) ≤ 2 * (k + spec.r) + 1) B
  have hsub : ∀ C E : LocalObs spec.d (2 * (k + spec.r) + 1), C = (C - E) + E := fun C E => (sub_add_cancel C E).symm
  have hsplit : (tensorTwoCopy (lineHam spec k) 1 + tensorTwoCopy 1 (lineHam spec k)) * tensorTwoCopy Ae Be -
      tensorTwoCopy Ae Be * (tensorTwoCopy (lineHam spec k) 1 + tensorTwoCopy 1 (lineHam spec k)) =
      tensorTwoCopy (lineHam spec k * Ae - Ae * lineHam spec k) Be +
        tensorTwoCopy Ae (lineHam spec k * Be - Be * lineHam spec k) := by
    rw [Matrix.add_mul, Matrix.mul_add, tensor_mul, tensor_mul, tensor_mul, tensor_mul, Matrix.one_mul, Matrix.one_mul,
      Matrix.mul_one, Matrix.mul_one]
    conv_lhs => rw [hsub (lineHam spec k * Ae) (Ae * lineHam spec k), hsub (lineHam spec k * Be) (Be * lineHam spec k),
      tensor_add_left, tensor_add_right]
    abel
  rw [hsplit, map_add, prodState_apply, prodState_apply, eval_prodDensity_tensor, eval_prodDensity_tensor, hA, hB,
    zero_mul, mul_zero, add_zero]

/-- The expectation of the residual against the operator itself is real. -/
theorem prodState_residual_im {ω : InfiniteLineState spec.d} (hω : IsGroundState spec ω) (k : ℕ)
    (X : TwoCopyObs spec.d (2 * k + 1)) :
    (prodState ω (k + spec.r) ((joinX spec k X)ᴴ * joinZ spec k X)).im = 0 := by
  set W := (joinX spec k X)ᴴ * joinZ spec k X with hW
  have hdiff : W - Wᴴ = commMap spec k (Xᴴ * X) := by
    change _ = localSumHam spec.d spec.r k spec.p * joinX spec k (Xᴴ * X) -
      joinX spec k (Xᴴ * X) * localSumHam spec.d spec.r k spec.p
    have hH := localSumHam_isHermitian (spec := spec) k
    have hD : (localCrossDiff spec.d spec.r k spec.hr spec.p)ᴴ = localCrossDiff spec.d spec.r k spec.hr spec.p :=
      localCrossDiff_isHermitian spec.hr spec.hp_herm
    rw [hW]
    unfold joinZ
    rw [joinX_mul, ← joinX_conjTranspose]
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_add, Matrix.conjTranspose_sub,
      Matrix.conjTranspose_conjTranspose, hH, hD, Matrix.mul_add, Matrix.mul_sub, Matrix.add_mul, Matrix.sub_mul,
      Matrix.mul_assoc]
    abel
  have h1 := prodState_commutator hω k (Xᴴ * X)
  rw [← hdiff, map_sub, prodState_star] at h1
  have h2 := congrArg Complex.im (sub_eq_zero.mp h1)
  rw [Complex.star_def, Complex.conj_im] at h2
  linarith

end

end Joinoperator

end UniqueGroundState1DSpectralGap
