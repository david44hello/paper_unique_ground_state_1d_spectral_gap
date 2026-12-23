-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import UniqueGroundState1DSpectralGap.Joining.RingGap

@[expose] public section

namespace UniqueGroundState1DSpectralGap

open scoped BigOperators Matrix ComplexOrder

/-! # The lower test bounds the gap of a joined ring: the argument for matrices -/

theorem star_dotProduct_conjTranspose_mulVec {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ) (u v : ι → ℂ) :
    star u ⬝ᵥ (Aᴴ *ᵥ v) = star (A *ᵥ u) ⬝ᵥ v := by
  rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec]

/-- `HP` is the Hamiltonian of two separate systems with ground energy `E₁₂`, `HN` the Hamiltonian of the joined system with ground
vector `φ`, ground energy `EN` and gap `γN`. The operator `F Xe` carries the separate systems to the joined one with residual `F Z`,
and `G Xe` carries them back with residual `G Z`. `J 0` is a ground vector of the separate systems and `J 1` an eigenvector of excess
energy `γn`. If the norms satisfy the inequalities of the lower test, then `γN` is not much larger than `γn`. -/
theorem ring_test_core {ι : Type*} [Fintype ι] [DecidableEq ι] {d len n : ℕ} (HN HP : Matrix ι ι ℂ) (EN E₁₂ γN γn : ℝ)
    (F G : TwoCopyObs d len →ₗ[ℂ] Matrix ι ι ℂ)
    (hFmul : ∀ A B, F (A * B) = F A * F B) (hFstar : ∀ A, F Aᴴ = (F A)ᴴ)
    (hGmul : ∀ A B, G (A * B) = G A * G B) (hGstar : ∀ A, G Aᴴ = (G A)ᴴ)
    (Xe Z : TwoCopyObs d len) (hF : HN * F Xe = F Xe * HP + F Z) (hG : HP * G Xe = G Xe * HN + G Z)
    (hHP : ∀ v : ι → ℂ, E₁₂ * (star v ⬝ᵥ v).re ≤ (star v ⬝ᵥ (HP *ᵥ v)).re)
    (φ : ι → ℂ) (hφ : HN *ᵥ φ = (EN : ℂ) • φ)
    (hgap : ∀ w : ι → ℂ, star φ ⬝ᵥ w = 0 → (EN + γN) * (star w ⬝ᵥ w).re ≤ (star w ⬝ᵥ (HN *ᵥ w)).re)
    (off : ℕ) (hbound : off + len ≤ n) (α : LocalObs d len) (ψ : Fin 2 → (Fin n → Fin d) → ℂ) (J : Fin 2 → ι → ℂ)
    (hJ0 : HP *ᵥ J 0 = (E₁₂ : ℂ) • J 0) (hJ1 : HP *ᵥ J 1 = ((E₁₂ + γn : ℝ) : ℂ) • J 1)
    (hJ : ∀ (A B : LocalObs d len) (i j : Fin 2), star (J i) ⬝ᵥ (F (tensorTwoCopy A B) *ᵥ J j) =
      densityEval α A * (star (ψ i) ⬝ᵥ (embedRingWindow off hbound B *ᵥ ψ j)))
    {a c e : ℝ} (ha : 0 < a) (hc : 0 < c) (he : 0 < e) (hγn : 0 ≤ γn)
    (hXX_lo : (stateTensorChoi α (twoVecCompressionChoi off hbound ψ) (Xeᴴ * Xe) -
      ((a ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)).PosDef)
    (hXX_up : (((c ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
      stateTensorChoi α (twoVecCompressionChoi off hbound ψ) (Xeᴴ * Xe)).PosDef)
    (hZZ_up : (((e ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
      stateTensorChoi α (twoVecCompressionChoi off hbound ψ) (Zᴴ * Z)).PosDef)
    (η : TwoCopyObs d len) (hη : ∀ Y, star φ ⬝ᵥ (G Y *ᵥ φ) = twoCopyEval η Y)
    (ha_lt : a ^ 2 < (twoCopyEval η (Xeᴴ * Xe)).re) (he_lt : (twoCopyEval η (Zᴴ * Z)).re < e ^ 2) :
    γN * a < c * γn + 2 * e := by
  let toE : (ι → ℂ) → EuclideanSpace ℂ ι := WithLp.toLp 2
  have hin : ∀ u v : ι → ℂ, star u ⬝ᵥ v = inner ℂ (toE u) (toE v) := star_dotProduct_eq_inner
  let lift : Matrix ι ι ℂ →ₗ[ℂ] (EuclideanSpace ℂ ι →ₗ[ℂ] EuclideanSpace ℂ ι) :=
    (Matrix.toEuclideanLin (𝕜 := ℂ) (m := ι) (n := ι)).toLinearMap
  have hlift : ∀ (A : Matrix ι ι ℂ) (x : EuclideanSpace ℂ ι), lift A x = toE (A *ᵥ x.ofLp) := fun _ _ => rfl
  let πF := lift ∘ₗ F
  let πG := lift ∘ₗ G
  have hπF : ∀ Y x, πF Y x = toE (F Y *ᵥ x.ofLp) := fun _ _ => rfl
  have hπG : ∀ Y x, πG Y x = toE (G Y *ᵥ x.ofLp) := fun _ _ => rfl
  have hadj : ∀ (A : Matrix ι ι ℂ) (x y : EuclideanSpace ℂ ι),
      inner ℂ x (toE (Aᴴ *ᵥ y.ofLp)) = inner ℂ (toE (A *ᵥ x.ofLp)) y := fun A x y => by
    have h := star_dotProduct_conjTranspose_mulVec A x.ofLp y.ofLp
    rwa [hin, hin] at h
  let Aop : (⊤ : Submodule ℂ (EuclideanSpace ℂ ι)) →ₗ[ℂ] EuclideanSpace ℂ ι := lift (HP - (E₁₂ : ℂ) • 1) ∘ₗ Submodule.subtype ⊤
  let Bop : (⊤ : Submodule ℂ (EuclideanSpace ℂ ι)) →ₗ[ℂ] EuclideanSpace ℂ ι := lift (HN - (E₁₂ : ℂ) • 1) ∘ₗ Submodule.subtype ⊤
  have hAop : ∀ x, Aop x = toE (HP *ᵥ x.1.ofLp - (E₁₂ : ℂ) • x.1.ofLp) := fun x => by
    change toE ((HP - (E₁₂ : ℂ) • 1) *ᵥ x.1.ofLp) = _
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
  have hBop : ∀ x, Bop x = toE (HN *ᵥ x.1.ofLp - (E₁₂ : ℂ) • x.1.ofLp) := fun x => by
    change toE ((HN - (E₁₂ : ℂ) • 1) *ᵥ x.1.ofLp) = _
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
  -- the reverse direction: the ground energy of the joined system is not much lower
  have hb : -e / a ≤ EN - E₁₂ := by
    refine reverse_shift_lower_bound_of_admissibleEta η (toE φ) πG ?_ ?_ ?_ Xe Z ha he ha_lt he_lt ⊤ Aop ?_ Submodule.mem_top ?_
    · intro A B x
      rw [hπG, hπG, hπG, hGmul, ← Matrix.mulVec_mulVec]
    · intro A x y
      rw [hπG, hπG, hGstar]
      exact hadj (G A) x y
    · intro Y
      rw [hπG, ← hη Y, hin]
    · intro u
      rw [hAop]
      have h := hHP u.1.ofLp
      have h2 : inner ℂ (u : EuclideanSpace ℂ ι) (toE (HP *ᵥ u.1.ofLp - (E₁₂ : ℂ) • u.1.ofLp)) =
          star u.1.ofLp ⬝ᵥ (HP *ᵥ u.1.ofLp) - (E₁₂ : ℂ) * (star u.1.ofLp ⬝ᵥ u.1.ofLp) := by
        rw [← smul_eq_mul, ← dotProduct_smul, ← dotProduct_sub, hin]
      rw [h2, Complex.sub_re, Complex.re_ofReal_mul]
      linarith
    · rw [hAop, hπG, hπG]
      change toE (HP *ᵥ (G Xe *ᵥ φ) - (E₁₂ : ℂ) • (G Xe *ᵥ φ)) - ((EN - E₁₂ : ℝ) : ℂ) • toE (G Xe *ᵥ φ) = toE (G Z *ᵥ φ)
      rw [Matrix.mulVec_mulVec, hG, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, hφ, Matrix.mulVec_smul]
      change toE (((EN : ℂ) • (G Xe *ᵥ φ) + G Z *ᵥ φ - (E₁₂ : ℂ) • (G Xe *ᵥ φ)) - ((EN - E₁₂ : ℝ) : ℂ) • (G Xe *ᵥ φ)) = _
      congr 1
      push_cast
      module
  -- the forward direction, for a combination orthogonal to the ground vector
  obtain ⟨v, hv, horth⟩ := exists_unit_vec_orth_in_C2 (toE φ) (fun j => πF Xe (toE (J j)))
  obtain ⟨hmem, haW, hBW⟩ := forward_norm_BWv_bounds_of_hilbert_intertwining off hbound α ψ (fun i => toE (J i)) πF
    (fun A B x => by rw [hπF, hπF, hπF, hFmul, ← Matrix.mulVec_mulVec])
    (fun A x y => by rw [hπF, hπF, hFstar]; exact hadj (F A) x y)
    (fun A B i j => by rw [hπF, ← hJ, hin])
    Xe Z ha hc he hγn hXX_lo hXX_up hZZ_up ⊤ Bop Submodule.mem_top Submodule.mem_top
    (by
      rw [hBop, hπF, hπF]
      change toE (HN *ᵥ (F Xe *ᵥ J 0) - (E₁₂ : ℂ) • (F Xe *ᵥ J 0)) = toE (F Z *ᵥ J 0)
      rw [Matrix.mulVec_mulVec, hF, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, hJ0, Matrix.mulVec_smul, add_sub_cancel_left])
    (by
      rw [hBop, hπF, hπF]
      change toE (HN *ᵥ (F Xe *ᵥ J 1) - (E₁₂ : ℂ) • (F Xe *ᵥ J 1)) = toE ((γn : ℂ) • (F Xe *ᵥ J 1) + F Z *ᵥ J 1)
      rw [Matrix.mulVec_mulVec, hF, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, hJ1, Matrix.mulVec_smul]
      congr 1
      push_cast
      module)
    hv
  set W : EuclideanSpace ℂ ι := ∑ j : Fin 2, v j • πF Xe (toE (J j)) with hW
  have hlow : (EN - E₁₂ + γN) * ‖W‖ ≤ ‖Bop ⟨W, hmem⟩‖ := by
    have h1 := hgap W.ofLp (by rw [hin]; exact horth)
    have h2 : inner ℂ W (Bop ⟨W, hmem⟩) = star W.ofLp ⬝ᵥ (HN *ᵥ W.ofLp) - (E₁₂ : ℂ) * (star W.ofLp ⬝ᵥ W.ofLp) := by
      rw [hBop, ← smul_eq_mul, ← dotProduct_smul, ← dotProduct_sub, hin]
    have h3 : (star W.ofLp ⬝ᵥ W.ofLp).re = ‖W‖ ^ 2 := by
      rw [hin]; exact inner_self_eq_norm_sq (𝕜 := ℂ) W
    have h4 := (Complex.re_le_norm _).trans (norm_inner_le_norm (𝕜 := ℂ) W (Bop ⟨W, hmem⟩))
    rw [h2, Complex.sub_re, Complex.re_ofReal_mul, h3] at h4
    rw [h3] at h1
    have hWpos : 0 < ‖W‖ := ha.trans haW
    refine le_of_mul_le_mul_left ?_ hWpos
    nlinarith
  have hb' : -e ≤ (EN - E₁₂) * a := (div_le_iff₀ ha).mp hb
  rcases le_or_gt 0 (EN - E₁₂ + γN) with hnn | hneg
  · have := mul_le_mul_of_nonneg_left haW.le hnn
    nlinarith
  · have := mul_neg_of_neg_of_pos hneg ha
    have := mul_nonneg hc.le hγn
    nlinarith

end UniqueGroundState1DSpectralGap
