-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import UniqueGroundState1DSpectralGap.Joining.ProductState
public import UniqueGroundState1DSpectralGap.Proofs.Sec2_CommonLimit
public import UniqueGroundState1DSpectralGap.Proofs.Sec2_DoubledDefectCompression
public import UniqueGroundState1DSpectralGap.Proofs.Sec3_UkaiMeasurement
public import UniqueGroundState1DSpectralGap.Proofs.Sec4_Spectral
public import UniqueGroundState1DSpectralGap.Uniqueness.Defs

@[expose] public section

namespace UniqueGroundState1DSpectralGap

open scoped BigOperators Matrix ComplexOrder

/-! # Replacing sites by the vacuum -/

variable {D L : ℕ}

namespace Vacreplace

theorem eq_of_vacOn_eq (z : Fin D) (U : Finset (Fin L))
    {σ τ : Fin L → Fin D}
    (hU : ∀ x ∈ U, σ x = τ x)
    (hv : vacOn z U σ = vacOn z U τ) :
    σ = τ := by
  classical
  funext x
  by_cases hx : x ∈ U
  · exact hU x hx
  · have hh := congrFun hv x
    simpa [vacOn, hx] using hh

theorem vacOn_compl_eq_iff (z : Fin D) (U : Finset (Fin L))
    (σ τ : Fin L → Fin D) :
    vacOn z Uᶜ σ = vacOn z Uᶜ τ ↔ ∀ x ∈ U, σ x = τ x := by
  classical
  constructor
  · intro h x hx
    have hh := congrFun h x
    simpa [vacOn, Finset.mem_compl, hx] using hh
  · intro h
    funext x
    by_cases hx : x ∈ U
    · simpa [vacOn, Finset.mem_compl, hx] using h x hx
    · simp [vacOn, Finset.mem_compl, hx]

theorem norm_apply_le_euclidean {ι : Type*} [Fintype ι]
    (v : EuclideanSpace ℂ ι) (i : ι) :
    ‖v.ofLp i‖ ≤ ‖v‖ := by
  classical
  have hsq : ‖v.ofLp i‖ ^ 2 ≤ ‖v‖ ^ 2 := by
    rw [euclidean_norm_sq_eq]
    exact Finset.single_le_sum
      (fun j _ => sq_nonneg ‖v.ofLp j‖) (Finset.mem_univ i)
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

theorem contraction_of_opNorm_le_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X : Matrix ι ι ℂ} (hX : opNorm X ≤ 1) :
    ((1 : Matrix ι ι ℂ) - Xᴴ * X).PosSemidef := by
  have hXX : (Xᴴ * X).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose]
  have hbound : opNorm (Xᴴ * X) ≤ (1 : ℝ) := by
    calc
      opNorm (Xᴴ * X) ≤ opNorm Xᴴ * opNorm X := opNorm_mul_le _ _
      _ = opNorm X * opNorm X := by rw [opNorm_conjTranspose]
      _ ≤ 1 * 1 := mul_le_mul hX hX (opNorm_nonneg X) (by norm_num)
      _ = 1 := by norm_num
  simpa only [Complex.ofReal_one, one_smul] using
    (posSemidef_bounds_of_opNorm_le hXX hbound).1

end Vacreplace

theorem ActsOn.mono {U U' : Finset (Fin L)} {A : LocalObs D L} (h : ActsOn U A) (hU : U ⊆ U') : ActsOn U' A := by
  classical
  rcases h with ⟨hzero, hsame⟩
  constructor
  · intro σ τ hdiff
    obtain ⟨x, hx, hne⟩ := hdiff
    exact hzero σ τ ⟨x, (fun hxU => hx (hU hxU)), hne⟩
  · intro σ τ σ' τ' hστ hστ' hloc
    by_cases hoff : ∀ x, x ∉ U → σ x = τ x
    · have hoff' : ∀ x, x ∉ U → σ' x = τ' x := by
        intro x hx
        by_cases hx' : x ∈ U'
        · exact (hloc x hx').1.symm.trans
            ((hoff x hx).trans (hloc x hx').2)
        · exact hστ' x hx'
      exact hsame σ τ σ' τ' hoff hoff'
        (fun x hx => hloc x (hU hx))
    · push_neg at hoff
      obtain ⟨x, hx, hne⟩ := hoff
      have hx' : x ∈ U' := by
        by_contra hx'
        exact hne (hστ x hx')
      have hne' : σ' x ≠ τ' x := by
        intro he
        exact hne ((hloc x hx').1.trans
          (he.trans (hloc x hx').2.symm))
      exact (hzero σ τ ⟨x, hx, hne⟩).trans
        (hzero σ' τ' ⟨x, hx, hne'⟩).symm

theorem actsOn_one (U : Finset (Fin L)) : ActsOn U (1 : LocalObs D L) := by
  classical
  constructor
  · intro σ τ hdiff
    obtain ⟨x, _, hne⟩ := hdiff
    have hστ : σ ≠ τ := by
      intro he
      exact hne (congrFun he x)
    simp [Matrix.one_apply, hστ]
  · intro σ τ σ' τ' hoff hoff' hloc
    have heq : σ = τ ↔ σ' = τ' := by
      constructor
      · intro h
        funext x
        by_cases hx : x ∈ U
        · exact (hloc x hx).1.symm.trans
            ((congrFun h x).trans (hloc x hx).2)
        · exact hoff' x hx
      · intro h
        funext x
        by_cases hx : x ∈ U
        · exact (hloc x hx).1.trans
            ((congrFun h x).trans (hloc x hx).2.symm)
        · exact hoff x hx
    simp only [Matrix.one_apply, heq]

theorem vacReplace_add (z : Fin D) (U : Finset (Fin L)) (A B : LocalObs D L) :
    vacReplace z U (A + B) = vacReplace z U A + vacReplace z U B := by
  classical
  ext σ τ
  by_cases h : ∀ x ∈ U, σ x = τ x
  · simp only [vacReplace, Matrix.add_apply, if_pos h]
  · simp only [vacReplace, Matrix.add_apply, if_neg h, add_zero]

theorem vacReplace_sub (z : Fin D) (U : Finset (Fin L)) (A B : LocalObs D L) :
    vacReplace z U (A - B) = vacReplace z U A - vacReplace z U B := by
  classical
  ext σ τ
  by_cases h : ∀ x ∈ U, σ x = τ x
  · simp only [vacReplace, Matrix.sub_apply, if_pos h]
  · simp only [vacReplace, Matrix.sub_apply, if_neg h, sub_self]

theorem vacReplace_smul (z : Fin D) (U : Finset (Fin L)) (c : ℂ) (A : LocalObs D L) :
    vacReplace z U (c • A) = c • vacReplace z U A := by
  classical
  ext σ τ
  by_cases h : ∀ x ∈ U, σ x = τ x <;> simp [vacReplace, h]

theorem vacReplace_sum {ι : Type*} (z : Fin D) (U : Finset (Fin L)) (s : Finset ι) (A : ι → LocalObs D L) :
    vacReplace z U (∑ i ∈ s, A i) = ∑ i ∈ s, vacReplace z U (A i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      ext σ τ
      simp [vacReplace]
  | @insert i s hi ih =>
      simp only [Finset.sum_insert hi, vacReplace_add, ih]

theorem vacReplace_one (z : Fin D) (U : Finset (Fin L)) : vacReplace z U (1 : LocalObs D L) = 1 := by
  classical
  ext σ τ
  by_cases hστ : σ = τ
  · subst τ
    simp [vacReplace]
  · by_cases hU : ∀ x ∈ U, σ x = τ x
    · have hv : vacOn z U σ ≠ vacOn z U τ := by
        intro hv
        exact hστ (Vacreplace.eq_of_vacOn_eq z U hU hv)
      simp [vacReplace, Matrix.one_apply, hστ, hU, hv]
    · simp [vacReplace, Matrix.one_apply, hστ, hU]

/-- The Kraus operators of the replacement: `a_i = |z_U⟩⟨i_U| ⊗ 1`, indexed by the configurations that are vacuum off `U`. -/
def vacKraus (z : Fin D) (U : Finset (Fin L)) (i : Fin L → Fin D) : LocalObs D L :=
  fun σ τ => if σ = vacOn z U τ ∧ i = vacOn z Uᶜ τ then 1 else 0

namespace Vacreplace

theorem kraus_sandwich_apply (z : Fin D) (U : Finset (Fin L))
    (i : Fin L → Fin D) (A : LocalObs D L) (σ τ : Fin L → Fin D) :
    ((vacKraus z U i)ᴴ * A * vacKraus z U i) σ τ =
      if i = vacOn z Uᶜ σ ∧ i = vacOn z Uᶜ τ then
        A (vacOn z U σ) (vacOn z U τ)
      else 0 := by
  classical
  rw [Matrix.mul_apply]
  rw [Finset.sum_eq_single (vacOn z U τ)]
  · rw [Matrix.mul_apply]
    rw [Finset.sum_eq_single (vacOn z U σ)]
    · by_cases hiσ : i = vacOn z Uᶜ σ <;>
        by_cases hiτ : i = vacOn z Uᶜ τ <;>
        simp [Matrix.conjTranspose_apply, vacKraus, hiσ, hiτ]
    · intro b _ hb
      simp [Matrix.conjTranspose_apply, vacKraus, hb]
    · intro hmem
      exact (hmem (Finset.mem_univ _)).elim
  · intro b _ hb
    have hK : vacKraus z U i b τ = 0 := by
      simp [vacKraus, hb]
    rw [hK, mul_zero]
  · intro hmem
    exact (hmem (Finset.mem_univ _)).elim

end Vacreplace

theorem vacReplace_eq_sum (z : Fin D) (U : Finset (Fin L)) (A : LocalObs D L) :
    vacReplace z U A = ∑ i : Fin L → Fin D, (vacKraus z U i)ᴴ * A * vacKraus z U i := by
  classical
  ext σ τ
  rw [Matrix.sum_apply, Finset.sum_congr rfl fun i _ => Vacreplace.kraus_sandwich_apply z U i A σ τ]
  by_cases h : ∀ x ∈ U, σ x = τ x
  · have heq := (Vacreplace.vacOn_compl_eq_iff z U σ τ).mpr h
    rw [Finset.sum_eq_single (vacOn z Uᶜ σ), if_pos ⟨rfl, heq⟩]
    · exact if_pos h
    · intro i _ hi
      exact if_neg fun hi' => hi hi'.1
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  · rw [Finset.sum_eq_zero fun i _ => if_neg fun hi => h ((Vacreplace.vacOn_compl_eq_iff z U σ τ).mp (hi.1.symm.trans hi.2))]
    exact if_neg h

theorem vacReplace_posSemidef (z : Fin D) (U : Finset (Fin L)) {A : LocalObs D L} (hA : A.PosSemidef) :
    (vacReplace z U A).PosSemidef := by
  classical
  rw [vacReplace_eq_sum]
  have hsum : ∀ s : Finset (Fin L → Fin D),
      (∑ i ∈ s, (vacKraus z U i)ᴴ * A * vacKraus z U i).PosSemidef := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
        simpa using
          (Matrix.PosSemidef.zero : (0 : LocalObs D L).PosSemidef)
    | @insert i s hi ih =>
        rw [Finset.sum_insert hi]
        exact (hA.conjTranspose_mul_mul_same (vacKraus z U i)).add ih
  exact hsum Finset.univ

namespace Vacreplace

theorem bilinear_sum {ι κ : Type*} [Fintype κ]
    (s : Finset ι) (B : ι → Matrix κ κ ℂ) (u v : κ → ℂ) :
    star u ⬝ᵥ ((∑ i ∈ s, B i) *ᵥ v) =
      ∑ i ∈ s, star u ⬝ᵥ (B i *ᵥ v) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
      simp only [Finset.sum_insert hi, Matrix.add_mulVec, dotProduct_add, ih]

theorem star_mulVec_dot {ι : Type*} [Fintype ι]
    (K : Matrix ι ι ℂ) (u w : ι → ℂ) :
    star (K *ᵥ u) ⬝ᵥ w = star u ⬝ᵥ (Kᴴ *ᵥ w) := by
  classical
  simp only [dotProduct, Matrix.mulVec, Matrix.conjTranspose_apply,
    Pi.star_apply, star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ =>
    Finset.sum_congr rfl (fun j _ => ?_))
  ring

/-- Unitality of the replacement preserves the total squared norm of its Kraus images. -/
theorem kraus_normSq_sum (z : Fin D) (U : Finset (Fin L))
    (v : (Fin L → Fin D) → ℂ) :
    (∑ i : Fin L → Fin D, vecNormSq (vacKraus z U i *ᵥ v)) =
      vecNormSq v := by
  classical
  have hK :
      (∑ i : Fin L → Fin D, (vacKraus z U i)ᴴ * vacKraus z U i) =
        (1 : LocalObs D L) := by
    simpa only [Matrix.mul_one, vacReplace_one] using
      (vacReplace_eq_sum z U (1 : LocalObs D L)).symm
  have h :
      (∑ i : Fin L → Fin D, (vecNormSq (vacKraus z U i *ᵥ v) : ℂ)) =
        (vecNormSq v : ℂ) := by
    calc
      _ = ∑ i : Fin L → Fin D,
          star v ⬝ᵥ (((vacKraus z U i)ᴴ * vacKraus z U i) *ᵥ v) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [← star_dotProduct_self_eq, star_mulVec_dot]
        simp only [Matrix.mulVec_mulVec]
      _ = star v ⬝ᵥ
          ((∑ i : Fin L → Fin D,
            (vacKraus z U i)ᴴ * vacKraus z U i) *ᵥ v) :=
        (bilinear_sum Finset.univ
          (fun i : Fin L → Fin D => (vacKraus z U i)ᴴ * vacKraus z U i)
          v v).symm
      _ = (vecNormSq v : ℂ) := by
        rw [hK, Matrix.one_mulVec, star_dotProduct_self_eq]
  simpa using congrArg Complex.re h

end Vacreplace

theorem opNorm_vacReplace_le (z : Fin D) (U : Finset (Fin L)) (A : LocalObs D L) :
    opNorm (vacReplace z U A) ≤ opNorm A := by
  classical
  apply opNorm_le_of_bilinear_bound _ (opNorm_nonneg A)
  intro u v
  have hbil :
      star u ⬝ᵥ (vacReplace z U A *ᵥ v) =
        ∑ i : Fin L → Fin D,
          star (vacKraus z U i *ᵥ u) ⬝ᵥ
            (A *ᵥ (vacKraus z U i *ᵥ v)) := by
    rw [vacReplace_eq_sum, Vacreplace.bilinear_sum]
    apply Finset.sum_congr rfl
    intro i _
    calc
      _ = star u ⬝ᵥ
          ((vacKraus z U i)ᴴ *ᵥ (A *ᵥ (vacKraus z U i *ᵥ v))) := by
        simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = _ := (Vacreplace.star_mulVec_dot (vacKraus z U i) u
        (A *ᵥ (vacKraus z U i *ᵥ v))).symm
  rw [hbil]
  calc
    ‖∑ i : Fin L → Fin D,
        star (vacKraus z U i *ᵥ u) ⬝ᵥ
          (A *ᵥ (vacKraus z U i *ᵥ v))‖
        ≤ ∑ i : Fin L → Fin D,
          ‖star (vacKraus z U i *ᵥ u) ⬝ᵥ
            (A *ᵥ (vacKraus z U i *ᵥ v))‖ :=
      norm_sum_le _ _
    _ ≤ ∑ i : Fin L → Fin D,
        opNorm A * Real.sqrt (vecNormSq (vacKraus z U i *ᵥ u)) *
          Real.sqrt (vecNormSq (vacKraus z U i *ᵥ v)) := by
      apply Finset.sum_le_sum
      intro i _
      exact norm_star_dotProduct_mulVec_le A
        (vacKraus z U i *ᵥ u) (vacKraus z U i *ᵥ v)
    _ = opNorm A *
        (∑ i : Fin L → Fin D,
          Real.sqrt (vecNormSq (vacKraus z U i *ᵥ u)) *
            Real.sqrt (vecNormSq (vacKraus z U i *ᵥ v))) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ ≤ opNorm A *
        (Real.sqrt
            (∑ i : Fin L → Fin D, vecNormSq (vacKraus z U i *ᵥ u)) *
          Real.sqrt
            (∑ i : Fin L → Fin D, vecNormSq (vacKraus z U i *ᵥ v))) := by
      apply mul_le_mul_of_nonneg_left _ (opNorm_nonneg A)
      exact Real.sum_sqrt_mul_sqrt_le Finset.univ
        (fun i => vecNormSq_nonneg (vacKraus z U i *ᵥ u))
        (fun i => vecNormSq_nonneg (vacKraus z U i *ᵥ v))
    _ = opNorm A * Real.sqrt (vecNormSq u) * Real.sqrt (vecNormSq v) := by
      rw [Vacreplace.kraus_normSq_sum z U u,
        Vacreplace.kraus_normSq_sum z U v]
      ring

/-- Only the sites on which the operator acts matter. -/
theorem vacReplace_inter (z : Fin D) (U W : Finset (Fin L)) {A : LocalObs D L} (hA : ActsOn W A) :
    vacReplace z U A = vacReplace z (U ∩ W) A := by
  classical
  ext σ τ
  by_cases hU : ∀ x ∈ U, σ x = τ x
  · have hI : ∀ x ∈ U ∩ W, σ x = τ x := by
      intro x hx
      exact hU x (Finset.mem_inter.mp hx).1
    simp only [vacReplace, if_pos hU, if_pos hI]
    by_cases hoff : ∀ x, x ∉ W → σ x = τ x
    · apply hA.2
      · intro x hx
        by_cases hxU : x ∈ U
        · simp [vacOn, hxU]
        · simpa [vacOn, hxU] using hoff x hx
      · intro x hx
        by_cases hxI : x ∈ U ∩ W
        · simp [vacOn, hxI]
        · simpa [vacOn, hxI] using hoff x hx
      · intro x hx
        constructor <;> simp [vacOn, Finset.mem_inter, hx]
    · push_neg at hoff
      obtain ⟨x, hxW, hne⟩ := hoff
      have hxU : x ∉ U := by
        intro hx
        exact hne (hU x hx)
      have hxI : x ∉ U ∩ W := by
        intro hx
        exact hxW (Finset.mem_inter.mp hx).2
      have hzU : A (vacOn z U σ) (vacOn z U τ) = 0 :=
        hA.1 _ _ ⟨x, hxW, by simpa [vacOn, hxU] using hne⟩
      have hzI : A (vacOn z (U ∩ W) σ) (vacOn z (U ∩ W) τ) = 0 :=
        hA.1 _ _ ⟨x, hxW, by simpa [vacOn, hxI] using hne⟩
      exact hzU.trans hzI.symm
  · by_cases hI : ∀ x ∈ U ∩ W, σ x = τ x
    · simp only [vacReplace, if_neg hU, if_pos hI]
      push_neg at hU
      obtain ⟨x, hxU, hne⟩ := hU
      have hxW : x ∉ W := by
        intro hx
        exact hne (hI x (Finset.mem_inter.mpr ⟨hxU, hx⟩))
      have hxI : x ∉ U ∩ W := by
        intro hx
        exact hxW (Finset.mem_inter.mp hx).2
      symm
      exact hA.1 _ _ ⟨x, hxW, by simpa [vacOn, hxI] using hne⟩
    · simp only [vacReplace, if_neg hU, if_neg hI]

theorem vacReplace_empty (z : Fin D) (A : LocalObs D L) : vacReplace z ∅ A = A := by
  classical
  have hv : ∀ ρ : Fin L → Fin D, vacOn z ∅ ρ = ρ := by
    intro ρ
    funext x
    simp [vacOn]
  ext σ τ
  change
    (if ∀ x ∈ (∅ : Finset (Fin L)), σ x = τ x then
      A (vacOn z ∅ σ) (vacOn z ∅ τ) else 0) = A σ τ
  rw [if_pos (by simp), hv σ, hv τ]

/-- If all sites of the operator are replaced, its vacuum expectation remains. -/
theorem vacReplace_of_subset (z : Fin D) (U W : Finset (Fin L)) {A : LocalObs D L} (hA : ActsOn W A) (hW : W ⊆ U) :
    vacReplace z U A = A (fun _ => z) (fun _ => z) • 1 := by
  classical
  have hUW : U ∩ W = W := by
    ext x
    constructor
    · intro hx
      exact (Finset.mem_inter.mp hx).2
    · intro hx
      exact Finset.mem_inter.mpr ⟨hW hx, hx⟩
  rw [vacReplace_inter z U W hA, hUW]
  ext σ τ
  by_cases hστ : σ = τ
  · subst τ
    have hval :
        A (vacOn z W σ) (vacOn z W σ) =
          A (fun _ => z) (fun _ => z) := by
      apply hA.2
      · intro x hx
        rfl
      · intro x hx
        rfl
      · intro x hx
        constructor <;> simp [vacOn, hx]
    simpa [vacReplace, Matrix.one_apply] using hval
  · by_cases hloc : ∀ x ∈ W, σ x = τ x
    · obtain ⟨x, hne⟩ := Function.ne_iff.mp hστ
      have hxW : x ∉ W := by
        intro hx
        exact hne (hloc x hx)
      have hz : A (vacOn z W σ) (vacOn z W τ) = 0 :=
        hA.1 _ _ ⟨x, hxW, by simpa [vacOn, hxW] using hne⟩
      simp [vacReplace, hloc, hz, Matrix.one_apply, hστ]
    · simp [vacReplace, hloc, Matrix.one_apply, hστ]

theorem vacReplace_siteDefect (z : Fin D) (U : Finset (Fin L)) (x : Fin L) :
    vacReplace z U (siteDefect z x) = if x ∈ U then 0 else siteDefect z x := by
  classical
  by_cases hx : x ∈ U
  · ext σ τ
    simp [vacReplace, siteDefect, vacOn, hx]
  · simp only [if_neg hx]
    ext σ τ
    by_cases hστ : σ = τ
    · subst τ
      simp [vacReplace, siteDefect, vacOn, hx]
    · by_cases hU : ∀ y ∈ U, σ y = τ y
      · have hv : vacOn z U σ ≠ vacOn z U τ := by
          intro hv
          exact hστ (Vacreplace.eq_of_vacOn_eq z U hU hv)
        simp [vacReplace, siteDefect, hU, hστ, hv]
      · simp [vacReplace, siteDefect, hU, hστ]

theorem siteDefect_posSemidef (z : Fin D) (x : Fin L) : (siteDefect (L := L) z x).PosSemidef := by
  classical
  have hdiag :
      siteDefect (L := L) z x =
        Matrix.diagonal (fun σ : Fin L → Fin D =>
          if σ x ≠ z then (1 : ℂ) else 0) := by
    ext σ τ
    by_cases hστ : σ = τ
    · subst τ
      simp [siteDefect, Matrix.diagonal]
    · simp [siteDefect, Matrix.diagonal, hστ, Ne.symm hστ]
  rw [hdiag]
  apply Matrix.PosSemidef.diagonal
  intro σ
  change (0 : ℂ) ≤ if σ x ≠ z then 1 else 0
  split_ifs <;> simp

theorem norm_entry_le_opNorm (A : LocalObs D L) (σ τ : Fin L → Fin D) : ‖A σ τ‖ ≤ opNorm A := by
  classical
  let e : EuclideanSpace ℂ (Fin L → Fin D) :=
    WithLp.toLp 2
      (fun j : Fin L → Fin D => if j = τ then (1 : ℂ) else 0)
  have he2 : ‖e‖ ^ 2 = 1 := by
    rw [euclidean_norm_sq_eq]
    rw [Finset.sum_eq_single τ]
    · simp [e]
    · intro b _ hb
      simp [e, hb]
    · intro hmem
      exact (hmem (Finset.mem_univ _)).elim
  have he : ‖e‖ = 1 := by
    nlinarith [norm_nonneg e]
  have hAe : (Matrix.toEuclideanLin A e).ofLp σ = A σ τ := by
    rw [toEuclideanLin_ofLp]
    change
      (∑ j : Fin L → Fin D,
        A σ j * (if j = τ then (1 : ℂ) else 0)) = A σ τ
    rw [Finset.sum_eq_single τ]
    · simp
    · intro b _ hb
      simp [hb]
    · intro hmem
      exact (hmem (Finset.mem_univ _)).elim
  calc
    ‖A σ τ‖ = ‖(Matrix.toEuclideanLin A e).ofLp σ‖ := by rw [hAe]
    _ ≤ ‖Matrix.toEuclideanLin A e‖ :=
      Vacreplace.norm_apply_le_euclidean _ _
    _ ≤ opNorm A * ‖e‖ := by
      exact (Matrix.toEuclideanLin A).toContinuousLinearMap.le_opNorm e
    _ = opNorm A := by rw [he, mul_one]

theorem norm_densityEval_le {η : LocalObs D L} (hη : IsDensityMatrix η) (A : LocalObs D L) :
    ‖densityEval η A‖ ≤ opNorm A := by
  classical
  by_cases hM : opNorm A = 0
  · have hA : A = 0 := by
      ext σ τ
      apply norm_eq_zero.mp
      apply le_antisymm
      · simpa only [hM] using norm_entry_le_opNorm A σ τ
      · exact norm_nonneg _
    simp [hA, densityEval, opNorm_zero]
  · let X : LocalObs D L := (((opNorm A)⁻¹ : ℝ) : ℂ) • A
    have hX : opNorm X ≤ 1 := by
      dsimp only [X]
      rw [opNorm_smul, Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.mpr (opNorm_nonneg A)),
        inv_mul_cancel₀ hM]
    have htr : ‖densityEval η X‖ ≤ 1 :=
      trace_density_contraction_norm_le_one hη.1 hη.2
        (Vacreplace.contraction_of_opNorm_le_one hX)
    have hAX : A = (opNorm A : ℂ) • X := by
      dsimp only [X]
      rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hM,
        Complex.ofReal_one, one_smul]
    have heval :
        densityEval η A = (opNorm A : ℂ) * densityEval η X := by
      calc
        densityEval η A = densityEval η ((opNorm A : ℂ) • X) :=
          congrArg (densityEval η) hAX
        _ = _ := by
          simp only [densityEval, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
    calc
      ‖densityEval η A‖ = opNorm A * ‖densityEval η X‖ := by
        rw [heval, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (opNorm_nonneg A)]
      _ ≤ opNorm A * 1 :=
        mul_le_mul_of_nonneg_left htr (opNorm_nonneg A)
      _ = opNorm A := mul_one _

namespace Vacreplace

/-- The projection onto the configurations that are vacuum on `U`. -/
def vacuumOn (z : Fin D) (U : Finset (Fin L)) : LocalObs D L :=
  Matrix.diagonal fun σ => if ∀ x ∈ U, σ x = z then 1 else 0

theorem vacuumOn_conjTranspose (z : Fin D) (U : Finset (Fin L)) : (vacuumOn z U)ᴴ = vacuumOn z U := by
  unfold vacuumOn
  rw [Matrix.diagonal_conjTranspose]
  congr 1
  funext σ
  simp only [Pi.star_apply]
  split_ifs <;> simp

theorem vacuumOn_mul_self (z : Fin D) (U : Finset (Fin L)) : vacuumOn z U * vacuumOn z U = vacuumOn z U := by
  unfold vacuumOn
  rw [Matrix.diagonal_mul_diagonal]
  congr 1
  funext σ
  split_ifs <;> simp

/-- Between vacuum configurations the replacement changes nothing. -/
theorem vacuumOn_block (z : Fin D) (U : Finset (Fin L)) (A : LocalObs D L) :
    vacuumOn z U * (A - vacReplace z U A) * vacuumOn z U = 0 := by
  ext σ τ
  unfold vacuumOn
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.zero_apply]
  by_cases hσ : ∀ x ∈ U, σ x = z
  · by_cases hτ : ∀ x ∈ U, τ x = z
    · have h₁ : vacOn z U σ = σ := by
        funext x
        by_cases hx : x ∈ U
        · simp [vacOn, hx, hσ x hx]
        · simp [vacOn, hx]
      have h₂ : vacOn z U τ = τ := by
        funext x
        by_cases hx : x ∈ U
        · simp [vacOn, hx, hτ x hx]
        · simp [vacOn, hx]
      rw [Matrix.sub_apply]
      unfold vacReplace
      rw [if_pos fun x hx => (hσ x hx).trans (hτ x hx).symm, h₁, h₂, sub_self, mul_zero, zero_mul]
    · rw [if_neg hτ, mul_zero]
  · rw [if_neg hσ, zero_mul, zero_mul]

/-- The weight of the configurations that are not vacuum on `U` is at most the number of defects in `U`. -/
theorem defect_weight (z : Fin D) (U : Finset (Fin L)) {η : LocalObs D L} (hη : IsDensityMatrix η) :
    (densityEval η (1 - vacuumOn z U)).re ≤ ∑ x ∈ U, (densityEval η (siteDefect z x)).re := by
  have hpos : (∑ x ∈ U, siteDefect z x - (1 - vacuumOn z U)).PosSemidef := by
    have hdiag : ∑ x ∈ U, siteDefect z x - (1 - vacuumOn z U) =
        Matrix.diagonal fun σ : Fin L → Fin D => (((∑ x ∈ U, if σ x ≠ z then (1 : ℝ) else 0) - (1 - if ∀ x ∈ U, σ x = z then 1 else 0) : ℝ) : ℂ) := by
      ext σ τ
      rw [Matrix.sub_apply, Matrix.sum_apply, Matrix.sub_apply]
      unfold vacuumOn siteDefect
      by_cases h : σ = τ
      · subst h
        simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, true_and]
        push_cast
        simp only [apply_ite Complex.ofReal, Complex.ofReal_one, Complex.ofReal_zero]
      · rw [Matrix.diagonal_apply_ne _ h, Matrix.diagonal_apply_ne _ h, Matrix.one_apply_ne h]
        simp [h]
    rw [hdiag]
    refine Matrix.PosSemidef.diagonal fun σ => ?_
    rw [Pi.zero_apply]
    refine Complex.zero_le_real.mpr ?_
    by_cases hσ : ∀ x ∈ U, σ x = z
    · rw [if_pos hσ, sub_self, sub_zero]
      exact Finset.sum_nonneg fun x _ => by split_ifs <;> norm_num
    · rw [if_neg hσ, sub_zero]
      push Not at hσ
      obtain ⟨x, hx, hne⟩ := hσ
      have := Finset.single_le_sum (f := fun x => if σ x ≠ z then (1 : ℝ) else 0) (fun y _ => by split_ifs <;> norm_num) hx
      simp only [ne_eq, hne, not_false_eq_true, if_true] at this
      simp only [ne_eq]
      linarith
  obtain ⟨B, hB⟩ := Joinoperator.exists_eq_conjTranspose_mul_self hpos
  have hre := (densityEval_pos hη.1 B).2
  rw [← hB] at hre
  simp only [densityEval, Matrix.mul_sub, Matrix.mul_sum, Matrix.trace_sub, Matrix.trace_sum, Complex.sub_re, Complex.re_sum] at hre ⊢
  linarith

/-- The Cauchy-Schwarz inequality of a density matrix, with a norm for the second factor. -/
theorem norm_eval_mul_le {η : LocalObs D L} (hη : IsDensityMatrix η) (B C : LocalObs D L) :
    ‖densityEval η (Bᴴ * C)‖ ≤ Real.sqrt (densityEval η (Bᴴ * B)).re * opNorm C := by
  have h := state_cauchy_schwarz hη.1 B C
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
  refine Real.sqrt_le_iff.mpr ⟨opNorm_nonneg C, ?_⟩
  calc (Matrix.trace (η * (Cᴴ * C))).re ≤ ‖densityEval η (Cᴴ * C)‖ := Complex.re_le_norm _
    _ ≤ opNorm (Cᴴ * C) := norm_densityEval_le hη _
    _ ≤ opNorm Cᴴ * opNorm C := opNorm_mul_le _ _
    _ = opNorm C ^ 2 := by rw [opNorm_conjTranspose, sq]

end Vacreplace

/-- If the sites in `U` are almost in the vacuum, replacing them changes no expectation by much. -/
theorem norm_densityEval_sub_vacReplace_le (z : Fin D) (U : Finset (Fin L)) {η : LocalObs D L} (hη : IsDensityMatrix η)
    (A : LocalObs D L) :
    ‖densityEval η A - densityEval η (vacReplace z U A)‖ ≤
      4 * Real.sqrt (∑ x ∈ U, (densityEval η (siteDefect z x)).re) * opNorm A := by
  set Q := Vacreplace.vacuumOn z U with hQ
  set X := A - vacReplace z U A with hX
  have hQh : Qᴴ = Q := Vacreplace.vacuumOn_conjTranspose z U
  have hQQ : Q * Q = Q := Vacreplace.vacuumOn_mul_self z U
  have hblock : Q * X * Q = 0 := Vacreplace.vacuumOn_block z U A
  have hPh : (1 - Q)ᴴ = 1 - Q := by rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hQh]
  have hPP : (1 - Q) * (1 - Q) = 1 - Q := by rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, Matrix.one_mul, hQQ, sub_self, sub_zero]
  have hXnorm : opNorm X ≤ 2 * opNorm A := by
    have := opNorm_sub_le A (vacReplace z U A)
    have h2 := opNorm_vacReplace_le z U A
    linarith
  have hweight : Real.sqrt (densityEval η ((1 - Q)ᴴ * (1 - Q))).re ≤ Real.sqrt (∑ x ∈ U, (densityEval η (siteDefect z x)).re) := by
    rw [hPh, hPP]
    exact Real.sqrt_le_sqrt (Vacreplace.defect_weight z U hη)
  have hQnorm : opNorm Q ≤ 1 := by
    have h1 : (Q - 0).PosSemidef := by
      rw [sub_zero, ← hQQ]
      nth_rewrite 1 [← hQh]
      exact Matrix.posSemidef_conjTranspose_mul_self Q
    have h2 : (1 - Q).PosSemidef := by
      rw [← hPP]
      nth_rewrite 1 [← hPh]
      exact Matrix.posSemidef_conjTranspose_mul_self (1 - Q)
    refine opNorm_le_of_posSemidef_bounds hQh zero_le_one ?_ ?_
    · simpa using h2
    · simpa using (Matrix.PosSemidef.one).add (by simpa using h1)
  have hsplit : X = (1 - Q)ᴴ * X + ((1 - Q)ᴴ * (Xᴴ * Q))ᴴ := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_conjTranspose, hPh, hQh]
    rw [Matrix.sub_mul 1 Q X, Matrix.one_mul, Matrix.mul_sub (Q * X) 1 Q, Matrix.mul_one, hblock, sub_zero, sub_add_cancel]
  have hstar : ∀ Y : LocalObs D L, ‖densityEval η Yᴴ‖ = ‖densityEval η Y‖ := by
    intro Y
    have : densityEval η Yᴴ = star (densityEval η Y) := by
      unfold densityEval
      rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hη.1.isHermitian.eq, Matrix.trace_mul_comm]
    rw [this, norm_star]
  have h1 := Vacreplace.norm_eval_mul_le hη (1 - Q) X
  have h2 := Vacreplace.norm_eval_mul_le hη (1 - Q) (Xᴴ * Q)
  have h3 : opNorm (Xᴴ * Q) ≤ 2 * opNorm A := by
    calc opNorm (Xᴴ * Q) ≤ opNorm Xᴴ * opNorm Q := opNorm_mul_le _ _
      _ ≤ (2 * opNorm A) * 1 := mul_le_mul (by rw [opNorm_conjTranspose]; exact hXnorm) hQnorm (opNorm_nonneg _)
          (mul_nonneg zero_le_two (opNorm_nonneg A))
      _ = 2 * opNorm A := mul_one _
  have hdiff : densityEval η A - densityEval η (vacReplace z U A) = densityEval η X := by
    simp only [hX, densityEval, Matrix.mul_sub, Matrix.trace_sub]
  have hadd : densityEval η X = densityEval η ((1 - Q)ᴴ * X) + densityEval η ((1 - Q)ᴴ * (Xᴴ * Q))ᴴ := by
    conv_lhs => rw [hsplit]
    simp only [densityEval, Matrix.mul_add, Matrix.trace_add]
  rw [hdiff, hadd]
  refine (norm_add_le _ _).trans ?_
  rw [hstar]
  set S := Real.sqrt (∑ x ∈ U, (densityEval η (siteDefect z x)).re)
  have hS : 0 ≤ S := Real.sqrt_nonneg _
  have h4 := h1.trans (mul_le_mul hweight hXnorm (opNorm_nonneg _) hS)
  have h5 := h2.trans (mul_le_mul hweight h3 (opNorm_nonneg _) hS)
  linarith

end UniqueGroundState1DSpectralGap
