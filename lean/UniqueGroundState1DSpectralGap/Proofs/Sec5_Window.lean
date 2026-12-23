-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import UniqueGroundState1DSpectralGap.Proofs.Sec4_Flow
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section

namespace UniqueGroundState1DSpectralGap

open scoped BigOperators Matrix ComplexOrder
open Filter Topology

/-! Section 5 proves finite lower certificate transfer to periodic rings and completeness under the stated hypotheses.
Main results: `prop_5_1_certificate_to_periodic_spacing_proof` and
`thm_5_2_certificate_completeness_of_truncated`.
-/

/-! ### Part 0: Small Hermitian / PosSemidef helpers -/

private theorem isHermitian_im_dotProduct_mulVec {ι : Type*} [Fintype ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (ψ : ι → ℂ) :
    (star ψ ⬝ᵥ (A *ᵥ ψ)).im = 0 := by
  have hstar : star (star ψ ⬝ᵥ (A *ᵥ ψ)) = star ψ ⬝ᵥ (A *ᵥ ψ) := by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_sum, star_mul, star_star,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
    have hE := congrFun (congrFun hA.eq i) j
    simp only [Matrix.conjTranspose_apply] at hE
    rw [hE]
    ring
  exact Complex.conj_eq_iff_im.mp (by simpa [Complex.star_def] using hstar)

private theorem posSemidef_smul_ofReal {ι : Type*} [Fintype ι]
    {A : Matrix ι ι ℂ} (hA : A.PosSemidef) {c : ℝ} (hc : 0 ≤ c) :
    ((c : ℂ) • A).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec] at hA ⊢
  refine ⟨?_, fun ψ => ?_⟩
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hA.1.eq]
  · rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    have hψ := hA.2 ψ
    rw [Complex.le_def] at hψ ⊢
    simp only [Complex.zero_re, Complex.zero_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hψ ⊢
    exact ⟨mul_nonneg hc hψ.1, by rw [← hψ.2, mul_zero, zero_add]⟩

private theorem posSemidef_finset_sum {ι α : Type*} [Fintype ι]
    (s : Finset α) (f : α → Matrix ι ι ℂ) (hf : ∀ a ∈ s, (f a).PosSemidef) :
    (∑ a ∈ s, f a).PosSemidef := by
  classical
  induction s using Finset.induction with
  | empty => simpa using Matrix.PosSemidef.zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih (fun b hb => hf b (Finset.mem_insert_of_mem hb)))

private theorem diag_real_nonneg_posSemidef {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : ι → ℝ) (hd : ∀ x, 0 ≤ d x) :
    Matrix.PosSemidef (Matrix.of fun x y : ι => if x = y then (d x : ℂ) else 0) := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun ψ => ?_⟩
  · ext x y
    change star (if y = x then (d y : ℂ) else 0) = if x = y then (d x : ℂ) else 0
    by_cases h : x = y
    · subst h; simp
    · have h' : y ≠ x := Ne.symm h
      simp [h, h']
  · have hsum : star ψ ⬝ᵥ ((Matrix.of fun x y => if x = y then (d x : ℂ) else 0) *ᵥ ψ) =
        ∑ x : ι, ((d x * ‖ψ x‖ ^ 2 : ℝ) : ℂ) := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Matrix.of_apply]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      rw [Finset.sum_eq_single x]
      · simp only [↓reduceIte, Complex.ofReal_mul]
        have h1 : star (ψ x) * ((d x : ℂ) * ψ x) = (d x : ℂ) * (star (ψ x) * ψ x) := by ring
        rw [h1, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow]
      · intro y _ hy; simp [Ne.symm hy]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    rw [hsum, ← Complex.ofReal_sum, Complex.le_def]
    refine ⟨?_, by simp only [Complex.zero_im, Complex.ofReal_im]⟩
    simp only [Complex.zero_re, Complex.ofReal_re]
    exact Finset.sum_nonneg (fun x _ => mul_nonneg (hd x) (sq_nonneg ‖ψ x‖))

private theorem posDef_of_posSemidef_add_pos_smul_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.PosSemidef) {c : ℝ} (hc : 0 < c) :
    ((c : ℂ) • (1 : Matrix ι ι ℂ) + A).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun ψ hψ => ?_⟩
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_one, Complex.star_def, Complex.conj_ofReal, hA.isHermitian.eq]
  · rw [Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_smul, smul_eq_mul]
    have hψA := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hA).2 ψ
    have hdot1 : star ψ ⬝ᵥ ψ = ((∑ x : ι, ‖ψ x‖ ^ 2 : ℝ) : ℂ) := by
      simp only [dotProduct, Pi.star_apply, Complex.ofReal_sum]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow]
    have hnorm_pos : 0 < ∑ x : ι, ‖ψ x‖ ^ 2 := by
      have ⟨x, hx⟩ : ∃ x, ψ x ≠ 0 := Function.ne_iff.mp hψ
      exact Finset.sum_pos' (fun y _ => sq_nonneg _) ⟨x, Finset.mem_univ x, by positivity⟩
    rw [hdot1, ← Complex.ofReal_mul, Complex.lt_def]
    rw [Complex.le_def] at hψA
    simp only [Complex.zero_re, Complex.zero_im, Complex.add_re, Complex.add_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_add] at hψA ⊢
    exact ⟨by nlinarith, hψA.2⟩

/-! ### Part 1: Hermiticity, vacuum annihilation, and `‖V_*‖ ≤ ε` -/

theorem doubledInteraction_isHermitian (spec : SpinChainSpec) :
    (doubledInteraction spec).IsHermitian := by
  ext σ τ
  change star (doubledInteraction spec τ σ) = doubledInteraction spec σ τ
  unfold doubledInteraction
  simp only [star_add]
  congr 1
  · split_ifs with h1 h2 h2
    · have hEntry := congrFun (congrFun spec.hp_herm.eq
        (fun j => (doubledSiteEquiv spec.d (σ j)).1))
        (fun j => (doubledSiteEquiv spec.d (τ j)).1)
      simpa [Matrix.conjTranspose_apply] using hEntry
    · exact absurd h1.symm h2
    · exact absurd h2.symm h1
    · exact star_zero ℂ
  · split_ifs with h1 h2 h2
    · have hEntry := congrFun (congrFun spec.hp_herm.eq
        (fun j => (doubledSiteEquiv spec.d (τ j)).2))
        (fun j => (doubledSiteEquiv spec.d (σ j)).2)
      simp only [Matrix.conjTranspose_apply] at hEntry
      rw [star_star]
      exact hEntry.symm
    · exact absurd h1.symm h2
    · exact absurd h2.symm h1
    · exact star_zero ℂ

theorem computedEdgeMatrix_isHermitian (spec : SpinChainSpec) (circ : PeriodicCircuit spec) :
    (computedEdgeMatrix spec circ).IsHermitian := by
  unfold computedEdgeMatrix
  dsimp only
  set h3b := three_mul_b_pos circ
  set S := (circ.layers.map (·.maxGateLen)).sum
  set U := circuitUnitaryOnRing circ (3 * circ.b) h3b
  have hraw3b : (∑ x : Fin circ.b,
      U * embedOnRing h3b ⟨(S + x.val) % (3 * circ.b), Nat.mod_lt _ h3b⟩
        (doubledInteraction spec) * Uᴴ).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    have ht := embedOnRing_isHermitian h3b
      ⟨(S + x.val) % (3 * circ.b), Nat.mod_lt _ h3b⟩ (doubledInteraction_isHermitian spec)
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, ht.eq, Matrix.mul_assoc]
  let padTo3b (σ : Fin 2 → Fin ((spec.d * spec.d) ^ circ.b)) :
      Fin (3 * circ.b) → Fin (spec.d * spec.d) :=
    fun k => if hk : k.val < 2 * circ.b then
        blockedConfigEquiv (spec.d * spec.d) circ.b 2 σ ⟨k.val, hk⟩
      else ⟨0, Nat.mul_pos (Nat.lt_of_lt_of_le (Nat.succ_pos 1) spec.hd)
        (Nat.lt_of_lt_of_le (Nat.succ_pos 1) spec.hd)⟩
  let rawEdge : LocalObs ((spec.d * spec.d) ^ circ.b) 2 :=
    fun σ τ =>
      (∑ x : Fin circ.b,
        U * embedOnRing h3b ⟨(S + x.val) % (3 * circ.b), Nat.mod_lt _ h3b⟩
          (doubledInteraction spec) * Uᴴ) (padTo3b σ) (padTo3b τ)
  have hrawEdge : rawEdge.IsHermitian := by
    ext σ τ
    change star (rawEdge τ σ) = rawEdge σ τ
    have hEntry := congrFun (congrFun hraw3b.eq (padTo3b σ)) (padTo3b τ)
    simpa [rawEdge, Matrix.conjTranspose_apply] using hEntry
  have he00 : star (rawEdge (fun _ => ⟨0, block_dim_pos spec.hd⟩)
      (fun _ => ⟨0, block_dim_pos spec.hd⟩)) =
      rawEdge (fun _ => ⟨0, block_dim_pos spec.hd⟩) (fun _ => ⟨0, block_dim_pos spec.hd⟩) := by
    have hEntry := congrFun (congrFun hrawEdge.eq (fun _ => ⟨0, block_dim_pos spec.hd⟩))
      (fun _ => ⟨0, block_dim_pos spec.hd⟩)
    simpa [Matrix.conjTranspose_apply] using hEntry
  change (rawEdge - rawEdge (fun _ => ⟨0, block_dim_pos spec.hd⟩)
      (fun _ => ⟨0, block_dim_pos spec.hd⟩) • (1 : LocalObs ((spec.d * spec.d) ^ circ.b) 2)).IsHermitian
  rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_one, hrawEdge.eq, he00]

theorem computedEdgeMatrix_vac_zero (spec : SpinChainSpec) (circ : PeriodicCircuit spec) :
    let hD := block_dim_pos (b := circ.b) spec.hd
    computedEdgeMatrix spec circ (fun _ => ⟨0, hD⟩) (fun _ => ⟨0, hD⟩) = 0 := by
  unfold computedEdgeMatrix
  dsimp only
  change _ - _ * (1 : ℂ) = 0
  ring

theorem vacColOp_isHermitian {D : ℕ} (hD : 0 < D) (u : Fin D → ℂ) :
    (vacColOp hD u).IsHermitian := by
  ext σ τ
  change star (vacColOp hD u τ σ) = vacColOp hD u σ τ
  unfold vacColOp
  simp only [star_add, star_mul, star_star]
  split_ifs <;> simp [add_comm, mul_comm]

theorem leftBlockOp_isHermitian {D : ℕ} {A : LocalObs D 1} (hA : A.IsHermitian) :
    (leftBlockOp A).IsHermitian := by
  ext σ τ
  change star (leftBlockOp A τ σ) = leftBlockOp A σ τ
  unfold leftBlockOp
  split_ifs with h1 h2 h2
  · have hEntry := congrFun (congrFun hA.eq (fun _ => σ 0)) (fun _ => τ 0)
    simpa [Matrix.conjTranspose_apply] using hEntry
  · exact absurd h1.symm h2
  · exact absurd h2.symm h1
  · exact star_zero ℂ

theorem rightBlockOp_isHermitian {D : ℕ} {A : LocalObs D 1} (hA : A.IsHermitian) :
    (rightBlockOp A).IsHermitian := by
  ext σ τ
  change star (rightBlockOp A τ σ) = rightBlockOp A σ τ
  unfold rightBlockOp
  split_ifs with h1 h2 h2
  · have hEntry := congrFun (congrFun hA.eq (fun _ => σ 1)) (fun _ => τ 1)
    simpa [Matrix.conjTranspose_apply] using hEntry
  · exact absurd h1.symm h2
  · exact absurd h2.symm h1
  · exact star_zero ℂ

theorem shiftedEdge_isHermitian {D : ℕ} (hD : 0 < D) {a : LocalObs D 2} (ha : a.IsHermitian) :
    (shiftedEdge hD a).IsHermitian := by
  unfold shiftedEdge
  have hDu := vacColOp_isHermitian hD (creationLeft hD a)
  rw [Matrix.IsHermitian, Matrix.conjTranspose_add, Matrix.conjTranspose_sub,
    ha.eq, (leftBlockOp_isHermitian hDu).eq, (rightBlockOp_isHermitian hDu).eq]

theorem vacPerturb_isHermitian {D : ℕ} (hD : 0 < D) (a : LocalObs D 2) :
    (vacPerturb hD a).IsHermitian := by
  ext σ τ
  change star (vacPerturb hD a τ σ) = vacPerturb hD a σ τ
  unfold vacPerturb
  simp only [star_add, star_mul, star_star]
  split_ifs <;> simp [add_comm, mul_comm]

theorem vacuumFreeEdge_isHermitian {D : ℕ} (hD : 0 < D) {a : LocalObs D 2} (ha : a.IsHermitian) :
    (vacuumFreeEdge hD a).IsHermitian := by
  unfold vacuumFreeEdge
  rw [Matrix.IsHermitian, Matrix.conjTranspose_sub,
    (shiftedEdge_isHermitian hD ha).eq, (vacPerturb_isHermitian hD a).eq]

theorem creationLeft_zero {D : ℕ} (hD : 0 < D) (a : LocalObs D 2) :
    creationLeft hD a ⟨0, hD⟩ = 0 := by
  simp [creationLeft]

theorem residualVacVec_zero {D : ℕ} (hD : 0 < D) {a : LocalObs D 2}
    (h00 : a (fun _ => ⟨0, hD⟩) (fun _ => ⟨0, hD⟩) = 0) :
    residualVacVec hD a (fun _ => ⟨0, hD⟩) = 0 := by
  unfold residualVacVec shiftedEdge
  simp [leftBlockOp, rightBlockOp, vacColOp, creationLeft_zero, h00]

theorem vacuumFreeEdge_col_zero {D : ℕ} (hD : 0 < D) {a : LocalObs D 2}
    (h00 : a (fun _ => ⟨0, hD⟩) (fun _ => ⟨0, hD⟩) = 0) (σ : Fin 2 → Fin D) :
    vacuumFreeEdge hD a σ (fun _ => ⟨0, hD⟩) = 0 := by
  unfold vacuumFreeEdge
  rw [Matrix.sub_apply]
  have hz0 : residualVacVec hD a (fun _ => ⟨0, hD⟩) = 0 := residualVacVec_zero hD h00
  have hv : vacPerturb hD a σ (fun _ => ⟨0, hD⟩) = residualVacVec hD a σ := by
    simp [vacPerturb, hz0]
  rw [hv]
  simp [residualVacVec]

theorem vacuumFreeEdge_row_zero {D : ℕ} (hD : 0 < D) {a : LocalObs D 2}
    (ha : a.IsHermitian) (h00 : a (fun _ => ⟨0, hD⟩) (fun _ => ⟨0, hD⟩) = 0)
    (τ : Fin 2 → Fin D) :
    vacuumFreeEdge hD a (fun _ => ⟨0, hD⟩) τ = 0 := by
  have hj := vacuumFreeEdge_isHermitian hD ha
  have hEntry := congrFun (congrFun hj.eq (fun _ => ⟨0, hD⟩)) τ
  simp only [Matrix.conjTranspose_apply] at hEntry
  rw [← hEntry, vacuumFreeEdge_col_zero hD h00 τ, star_zero]

/-- Operator-norm bound `‖V_*‖ ≤ ε` as `PosSemidef` matrices `ε I ± V_* ≥ 0`,
proved directly from `0 < ε`, `∑ ‖z_σ‖^2 < ε^2`, and `z_{00} = 0` via Cauchy–Schwarz. -/
theorem vacPerturb_posSemidef_bounds {D : ℕ} (hD : 0 < D) {a : LocalObs D 2}
    (h00 : a (fun _ => ⟨0, hD⟩) (fun _ => ⟨0, hD⟩) = 0) {ε : ℝ} (hε : 0 < ε)
    (hz : ∑ σ : Fin 2 → Fin D, ‖residualVacVec hD a σ‖ ^ 2 < ε ^ 2) :
    (((ε : ℂ) • (1 : LocalObs D 2) - vacPerturb hD a).PosSemidef ∧
     ((ε : ℂ) • (1 : LocalObs D 2) + vacPerturb hD a).PosSemidef) := by
  let z0 : Fin 2 → Fin D := fun _ => ⟨0, hD⟩
  let z := residualVacVec hD a
  have hz0 : z z0 = 0 := residualVacVec_zero hD h00
  have hV_herm := vacPerturb_isHermitian hD a
  have hquad : ∀ ψ : (Fin 2 → Fin D) → ℂ,
      |(star ψ ⬝ᵥ (vacPerturb hD a *ᵥ ψ)).re| ≤ ε * ∑ σ : Fin 2 → Fin D, ‖ψ σ‖ ^ 2 := by
    intro ψ
    have hexpr : star ψ ⬝ᵥ (vacPerturb hD a *ᵥ ψ) =
        (∑ σ ∈ Finset.univ.erase z0, star (ψ σ) * z σ) * ψ z0 +
        star (ψ z0) * (∑ τ ∈ Finset.univ.erase z0, star (z τ) * ψ τ) := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, vacPerturb]
      have h1 : ∀ σ, star (ψ σ) * ∑ τ,
          (residualVacVec hD a σ * (if τ = z0 then (1 : ℂ) else 0) +
           (if σ = z0 then (1 : ℂ) else 0) * star (residualVacVec hD a τ)) * ψ τ =
          (star (ψ σ) * z σ) * ψ z0 +
          (if σ = z0 then star (ψ z0) * ∑ τ, star (z τ) * ψ τ else 0) := by
        intro σ
        change star (ψ σ) * ∑ τ,
          (z σ * (if τ = z0 then (1 : ℂ) else 0) +
           (if σ = z0 then (1 : ℂ) else 0) * star (z τ)) * ψ τ = _
        rw [Finset.mul_sum]
        have : ∑ τ, star (ψ σ) *
            ((z σ * (if τ = z0 then (1 : ℂ) else 0) +
              (if σ = z0 then (1 : ℂ) else 0) * star (z τ)) * ψ τ) =
            (∑ τ, (if τ = z0 then star (ψ σ) * z σ * ψ τ else 0)) +
            (∑ τ, (if σ = z0 then star (ψ σ) * star (z τ) * ψ τ else 0)) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl (fun τ _ => ?_)
          split_ifs <;> ring
        rw [this]
        have hsum1 : ∑ τ : Fin 2 → Fin D, (if τ = z0 then star (ψ σ) * z σ * ψ τ else 0) =
            star (ψ σ) * z σ * ψ z0 := by
          rw [Finset.sum_eq_single z0]
          · simp
          · intro τ _ hτ; simp [hτ]
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
        rw [hsum1]
        by_cases hσ : σ = z0
        · subst hσ; simp [Finset.mul_sum, mul_assoc]
        · simp [hσ]
      trans ∑ σ : Fin 2 → Fin D,
          ((star (ψ σ) * z σ) * ψ z0 +
            if σ = z0 then star (ψ z0) * ∑ τ, star (z τ) * ψ τ else 0)
      · exact Finset.sum_congr rfl (fun σ _ => h1 σ)
      rw [Finset.sum_add_distrib, ← Finset.sum_mul]
      have hsum2 : ∑ σ : Fin 2 → Fin D,
          (if σ = z0 then star (ψ z0) * ∑ τ, star (z τ) * ψ τ else 0) =
          star (ψ z0) * ∑ τ, star (z τ) * ψ τ := by
        rw [Finset.sum_eq_single z0]
        · simp
        · intro σ _ hσ; simp [hσ]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      rw [hsum2]
      have hdrop1 : ∑ σ : Fin 2 → Fin D, star (ψ σ) * z σ =
          ∑ σ ∈ Finset.univ.erase z0, star (ψ σ) * z σ := by
        rw [← Finset.add_sum_erase Finset.univ (fun σ => star (ψ σ) * z σ) (Finset.mem_univ z0),
          hz0, mul_zero, zero_add]
      have hdrop2 : ∑ τ : Fin 2 → Fin D, star (z τ) * ψ τ =
          ∑ τ ∈ Finset.univ.erase z0, star (z τ) * ψ τ := by
        rw [← Finset.add_sum_erase Finset.univ (fun τ => star (z τ) * ψ τ) (Finset.mem_univ z0),
          hz0, star_zero, zero_mul, zero_add]
      rw [hdrop1, hdrop2]
    set S : ℂ := ∑ σ ∈ Finset.univ.erase z0, star (ψ σ) * z σ
    have hconj : star (ψ z0) * (∑ τ ∈ Finset.univ.erase z0, star (z τ) * ψ τ) =
        star (S * ψ z0) := by
      simp only [S, star_mul, star_sum, star_star, mul_comm]
    have hre : (star ψ ⬝ᵥ (vacPerturb hD a *ᵥ ψ)).re = 2 * (S * ψ z0).re := by
      rw [hexpr, hconj, Complex.add_re, Complex.star_def, Complex.conj_re]
      ring
    have habs : |(star ψ ⬝ᵥ (vacPerturb hD a *ᵥ ψ)).re| ≤ 2 * ‖S‖ * ‖ψ z0‖ := by
      rw [hre, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      have h1 : |(S * ψ z0).re| ≤ ‖S * ψ z0‖ := Complex.abs_re_le_norm _
      rw [norm_mul] at h1
      linarith
    have hS_norm : ‖S‖ ≤ ∑ σ ∈ Finset.univ.erase z0, ‖ψ σ‖ * ‖z σ‖ := by
      calc ‖S‖ ≤ ∑ σ ∈ Finset.univ.erase z0, ‖star (ψ σ) * z σ‖ := norm_sum_le _ _
        _ = ∑ σ ∈ Finset.univ.erase z0, ‖ψ σ‖ * ‖z σ‖ := by
          refine Finset.sum_congr rfl (fun σ _ => by rw [norm_mul, norm_star])
    have hCS : (∑ σ ∈ Finset.univ.erase z0, ‖ψ σ‖ * ‖z σ‖) ^ 2 ≤
        (∑ σ ∈ Finset.univ.erase z0, ‖ψ σ‖ ^ 2) * (∑ σ ∈ Finset.univ.erase z0, ‖z σ‖ ^ 2) :=
      Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    have hz_sub : ∑ σ ∈ Finset.univ.erase z0, ‖z σ‖ ^ 2 ≤ ε ^ 2 := by
      have hle := Finset.sum_le_univ_sum_of_nonneg (f := fun σ => ‖z σ‖ ^ 2)
        (fun _ => sq_nonneg _) (s := Finset.univ.erase z0)
      exact le_trans hle (le_of_lt hz)
    have hψ_nonneg : 0 ≤ ∑ σ ∈ Finset.univ.erase z0, ‖ψ σ‖ ^ 2 :=
      Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    have hS_sq : ‖S‖ ^ 2 ≤ (∑ σ ∈ Finset.univ.erase z0, ‖ψ σ‖ ^ 2) * ε ^ 2 := by
      have h1 : ‖S‖ ^ 2 ≤ (∑ σ ∈ Finset.univ.erase z0, ‖ψ σ‖ * ‖z σ‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hS_norm 2
      exact le_trans h1 (le_trans hCS (mul_le_mul_of_nonneg_left hz_sub hψ_nonneg))
    have hS_le : ‖S‖ ≤ ε * Real.sqrt (∑ σ ∈ Finset.univ.erase z0, ‖ψ σ‖ ^ 2) := by
      have hsq : ‖S‖ ^ 2 ≤ (ε * Real.sqrt (∑ σ ∈ Finset.univ.erase z0, ‖ψ σ‖ ^ 2)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hψ_nonneg]; linarith
      exact le_of_sq_le_sq hsq (mul_nonneg (le_of_lt hε) (Real.sqrt_nonneg _))
    have hamgm : 2 * Real.sqrt (∑ σ ∈ Finset.univ.erase z0, ‖ψ σ‖ ^ 2) * ‖ψ z0‖ ≤
        (∑ σ ∈ Finset.univ.erase z0, ‖ψ σ‖ ^ 2) + ‖ψ z0‖ ^ 2 := by
      have hsq := sq_nonneg (Real.sqrt (∑ σ ∈ Finset.univ.erase z0, ‖ψ σ‖ ^ 2) - ‖ψ z0‖)
      have hr : Real.sqrt (∑ σ ∈ Finset.univ.erase z0, ‖ψ σ‖ ^ 2) ^ 2 =
          ∑ σ ∈ Finset.univ.erase z0, ‖ψ σ‖ ^ 2 := Real.sq_sqrt hψ_nonneg
      nlinarith
    have hsum_split : (∑ σ ∈ Finset.univ.erase z0, ‖ψ σ‖ ^ 2) + ‖ψ z0‖ ^ 2 =
        ∑ σ : Fin 2 → Fin D, ‖ψ σ‖ ^ 2 := by
      rw [add_comm]
      exact Finset.add_sum_erase Finset.univ (fun σ => ‖ψ σ‖ ^ 2) (Finset.mem_univ z0)
    calc |(star ψ ⬝ᵥ (vacPerturb hD a *ᵥ ψ)).re|
        ≤ 2 * ‖S‖ * ‖ψ z0‖ := habs
      _ ≤ 2 * (ε * Real.sqrt (∑ σ ∈ Finset.univ.erase z0, ‖ψ σ‖ ^ 2)) * ‖ψ z0‖ := by gcongr
      _ = ε * (2 * Real.sqrt (∑ σ ∈ Finset.univ.erase z0, ‖ψ σ‖ ^ 2) * ‖ψ z0‖) := by ring
      _ ≤ ε * ((∑ σ ∈ Finset.univ.erase z0, ‖ψ σ‖ ^ 2) + ‖ψ z0‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hamgm (le_of_lt hε)
      _ = ε * ∑ σ : Fin 2 → Fin D, ‖ψ σ‖ ^ 2 := by rw [hsum_split]
  have hnorm_dot : ∀ ψ : (Fin 2 → Fin D) → ℂ,
      star ψ ⬝ᵥ (((ε : ℂ) • (1 : LocalObs D 2)) *ᵥ ψ) =
        ((ε * ∑ σ : Fin 2 → Fin D, ‖ψ σ‖ ^ 2 : ℝ) : ℂ) := by
    intro ψ
    rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul,
      Complex.ofReal_mul, Complex.ofReal_sum]
    congr 1
    simp only [dotProduct, Pi.star_apply]
    refine Finset.sum_congr rfl (fun σ _ => ?_)
    rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow]
  constructor
  · rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun ψ => ?_⟩
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
        Matrix.conjTranspose_one, Complex.star_def, Complex.conj_ofReal, hV_herm.eq]
    · rw [Matrix.sub_mulVec, dotProduct_sub, hnorm_dot]
      have hV_im : (star ψ ⬝ᵥ (vacPerturb hD a *ᵥ ψ)).im = 0 :=
        isHermitian_im_dotProduct_mulVec hV_herm ψ
      rw [Complex.le_def]
      refine ⟨?_, ?_⟩
      · simp only [Complex.zero_re, Complex.sub_re, Complex.ofReal_re]
        linarith [(abs_le.mp (hquad ψ)).2]
      · simp only [Complex.zero_im, Complex.sub_im, Complex.ofReal_im, hV_im, sub_self]
  · rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun ψ => ?_⟩
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
        Matrix.conjTranspose_one, Complex.star_def, Complex.conj_ofReal, hV_herm.eq]
    · rw [Matrix.add_mulVec, dotProduct_add, hnorm_dot]
      have hV_im : (star ψ ⬝ᵥ (vacPerturb hD a *ᵥ ψ)).im = 0 :=
        isHermitian_im_dotProduct_mulVec hV_herm ψ
      rw [Complex.le_def]
      refine ⟨?_, ?_⟩
      · simp only [Complex.zero_re, Complex.add_re, Complex.ofReal_re]
        linarith [(abs_le.mp (hquad ψ)).1]
      · simp only [Complex.zero_im, Complex.add_im, Complex.ofReal_im, hV_im, add_zero]

/-! ### Part 2: Ring embedding algebra, telescoping, and window summation -/

theorem ringSite_zero {n : ℕ} (hn : 0 < n) (x : Fin n) : ringSite n hn x 0 = x := by
  ext
  simp [ringSite, Nat.mod_eq_of_lt x.isLt]

theorem ringSite_add {n : ℕ} (hn : 0 < n) (x : Fin n) (a b : ℕ) :
    ringSite n hn (ringSite n hn x a) b = ringSite n hn x (a + b) := by
  ext
  simp only [ringSite, Nat.mod_add_mod, Nat.add_assoc]

theorem ringSite_one_bijective {n : ℕ} (hn : 0 < n) :
    Function.Bijective (fun x : Fin n => ringSite n hn x 1) := by
  refine Finite.injective_iff_bijective.mp (fun x y hxy => ?_)
  have hval : (x.val + 1) % n = (y.val + 1) % n := congrArg Fin.val hxy
  ext
  by_cases hx : x.val + 1 < n <;> by_cases hy : y.val + 1 < n
  · rw [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at hval; omega
  · have hy_eq : y.val + 1 = n := by omega
    rw [Nat.mod_eq_of_lt hx, hy_eq, Nat.mod_self] at hval; omega
  · have hx_eq : x.val + 1 = n := by omega
    rw [hx_eq, Nat.mod_self, Nat.mod_eq_of_lt hy] at hval; omega
  · omega

theorem ringSite_shift_bijective {n : ℕ} (hn : 0 < n) (k : ℕ) :
    Function.Bijective (fun x : Fin n => ringSite n hn x k) := by
  induction k with
  | zero => simp [ringSite_zero]
  | succ k ih =>
    have hcomp : (fun x : Fin n => ringSite n hn x (k + 1)) =
        (fun y => ringSite n hn y 1) ∘ (fun x => ringSite n hn x k) := by
      funext x
      exact (ringSite_add hn x k 1).symm
    rw [hcomp]
    exact (ringSite_one_bijective hn).comp ih

theorem ringSite_inj_lt {n : ℕ} (hn : 0 < n) (x : Fin n) {a b : ℕ}
    (ha : a < n) (hb : b < n) (h : ringSite n hn x a = ringSite n hn x b) : a = b := by
  have hval : (x.val + a) % n = (x.val + b) % n := congrArg Fin.val h
  have h1 : (x.val + a) % n = if x.val + a < n then x.val + a else x.val + a - n := by
    split_ifs with hlt
    · exact Nat.mod_eq_of_lt hlt
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  have h2 : (x.val + b) % n = if x.val + b < n then x.val + b else x.val + b - n := by
    split_ifs with hlt
    · exact Nat.mod_eq_of_lt hlt
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [h1, h2] at hval
  split_ifs at hval <;> omega

theorem embedEdgeGeneral_eq_embedOnRing {D L : ℕ} (hL : 3 ≤ L) (x : Fin L) (A : LocalObs D 2) :
    embedEdgeGeneral (Nat.lt_of_lt_of_le (Nat.succ_pos 2) hL) (fun _ => D) x
      (Matrix.reindex (pairEdgeEquiv D) (pairEdgeEquiv D) A) =
    embedOnRing (Nat.lt_of_lt_of_le (Nat.succ_pos 2) hL) x A := by
  have hL0 : 0 < L := Nat.lt_of_lt_of_le (Nat.succ_pos 2) hL
  ext σ τ
  dsimp only [embedEdgeGeneral, embedOnRing]
  have hcond :
      (∀ y : Fin L, y ≠ x → y ≠ ringSite L hL0 x 1 → σ y = τ y) ↔
      (∀ k : Fin L, (∀ j : Fin 2, ringSite L hL0 x j.val ≠ k) → σ k = τ k) := by
    constructor
    · intro h k hk
      apply h k
      · intro hkx; exact hk 0 (by simp [ringSite_zero, hkx])
      · intro hkx1; exact hk 1 hkx1.symm
    · intro h y hy0 hy1
      apply h y
      intro j
      fin_cases j
      · simpa [ringSite_zero] using hy0.symm
      · exact hy1.symm
  split_ifs with h1 h2 h2
  · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, pairEdgeEquiv, Equiv.coe_fn_symm_mk]
    have hσ : (fun i : Fin 2 => if i = 0 then σ x else σ (ringSite L hL0 x 1)) =
        (fun j : Fin 2 => σ (ringSite L hL0 x j.val)) := by
      funext j; fin_cases j <;> simp [ringSite_zero]
    have hτ : (fun i : Fin 2 => if i = 0 then τ x else τ (ringSite L hL0 x 1)) =
        (fun j : Fin 2 => τ (ringSite L hL0 x j.val)) := by
      funext j; fin_cases j <;> simp [ringSite_zero]
    rw [hσ, hτ]
  · exact absurd (hcond.mp h1) h2
  · exact absurd (hcond.mpr h2) h1
  · rfl

theorem embedOnRing_add {d r n : ℕ} (hn : 0 < n) (x : Fin n) (A B : LocalObs d r) :
    embedOnRing hn x (A + B) = embedOnRing hn x A + embedOnRing hn x B := by
  ext σ τ
  simp only [Matrix.add_apply, embedOnRing]
  split_ifs <;> simp

theorem embedOnRing_sub {d r n : ℕ} (hn : 0 < n) (x : Fin n) (A B : LocalObs d r) :
    embedOnRing hn x (A - B) = embedOnRing hn x A - embedOnRing hn x B := by
  ext σ τ
  simp only [Matrix.sub_apply, embedOnRing]
  split_ifs <;> simp

theorem embedOnRing_smul {d r n : ℕ} (hn : 0 < n) (x : Fin n) (c : ℂ) (A : LocalObs d r) :
    embedOnRing hn x (c • A) = c • embedOnRing hn x A := by
  ext σ τ
  simp only [Matrix.smul_apply, smul_eq_mul, embedOnRing]
  split_ifs <;> simp

theorem embedOnRing_leftBlockOp {D L : ℕ} (hL : 3 ≤ L) (x : Fin L) (A : LocalObs D 1) :
    embedOnRing (Nat.lt_of_lt_of_le (Nat.succ_pos 2) hL) x (leftBlockOp A) =
    embedOnRing (Nat.lt_of_lt_of_le (Nat.succ_pos 2) hL) x A := by
  have hL0 : 0 < L := Nat.lt_of_lt_of_le (Nat.succ_pos 2) hL
  ext σ τ
  dsimp only [embedOnRing, leftBlockOp]
  split_ifs with h2 hσ1 h1 h1 h1
  · have ha : (fun _ : Fin 1 => σ (ringSite L hL0 x 0)) =
        (fun j : Fin 1 => σ (ringSite L hL0 x j.val)) := by
      funext j; fin_cases j; rfl
    have hb : (fun _ : Fin 1 => τ (ringSite L hL0 x 0)) =
        (fun j : Fin 1 => τ (ringSite L hL0 x j.val)) := by
      funext j; fin_cases j; rfl
    rw [ha, hb]
  · exfalso; apply h1; intro k hk
    by_cases hk1 : k = ringSite L hL0 x 1
    · rwa [hk1]
    · exact h2 k (fun j => by fin_cases j; exact hk 0; exact Ne.symm hk1)
  · exfalso
    have hneq : ringSite L hL0 x 1 ≠ x := by
      intro heq
      have h01 := ringSite_inj_lt hL0 x (by omega : 1 < L) (by omega : 0 < L)
        (by simpa [ringSite_zero] using heq)
      omega
    exact hσ1 (h1 (ringSite L hL0 x 1) (fun j => by fin_cases j; simpa [ringSite_zero] using hneq.symm))
  · rfl
  · exfalso; exact h2 (fun k hk => h1 k (fun j => by fin_cases j; exact hk 0))
  · rfl

theorem embedOnRing_rightBlockOp {D L : ℕ} (hL : 3 ≤ L) (x : Fin L) (A : LocalObs D 1) :
    embedOnRing (Nat.lt_of_lt_of_le (Nat.succ_pos 2) hL) x (rightBlockOp A) =
    embedOnRing (Nat.lt_of_lt_of_le (Nat.succ_pos 2) hL)
      (ringSite L (Nat.lt_of_lt_of_le (Nat.succ_pos 2) hL) x 1) A := by
  have hL0 : 0 < L := Nat.lt_of_lt_of_le (Nat.succ_pos 2) hL
  ext σ τ
  dsimp only [embedOnRing, rightBlockOp]
  split_ifs with h2 hσ0 h1 h1 h1
  · have ha : (fun _ : Fin 1 => σ (ringSite L hL0 x 1)) =
        (fun j : Fin 1 => σ (ringSite L hL0 (ringSite L hL0 x 1) j.val)) := by
      funext j; fin_cases j; simp [ringSite_zero]
    have hb : (fun _ : Fin 1 => τ (ringSite L hL0 x 1)) =
        (fun j : Fin 1 => τ (ringSite L hL0 (ringSite L hL0 x 1) j.val)) := by
      funext j; fin_cases j; simp [ringSite_zero]
    rw [ha, hb]
  · exfalso; apply h1; intro k hk
    by_cases hk0 : k = x
    · subst hk0; simpa [ringSite_zero] using hσ0
    · exact h2 k (fun j => by fin_cases j; simpa [ringSite_zero] using Ne.symm hk0; simpa [ringSite_zero] using hk 0)
  · exfalso
    have hneq : ringSite L hL0 x 1 ≠ x := by
      intro heq
      have h01 := ringSite_inj_lt hL0 x (by omega : 1 < L) (by omega : 0 < L)
        (by simpa [ringSite_zero] using heq)
      omega
    have := h1 x (fun j => by fin_cases j; simpa [ringSite_zero] using hneq)
    exact hσ0 (by simpa [ringSite_zero] using this)
  · rfl
  · exfalso; exact h2 (fun k hk => h1 k (fun j => by fin_cases j; simpa [ringSite_zero] using hk 1))
  · rfl

/-- Exact ring telescoping of `a' = a - D(u) ⊗ 1 + 1 ⊗ D(u)`:
`blockRingSum hL (shiftedEdge hD a) = blockRingSum hL a`. -/
theorem blockRingSum_shiftedEdge {D L : ℕ} (hD : 0 < D) (hL : 3 ≤ L) (a : LocalObs D 2) :
    blockRingSum hL (shiftedEdge hD a) = blockRingSum hL a := by
  have hL0 : 0 < L := Nat.lt_of_lt_of_le (Nat.succ_pos 2) hL
  unfold blockRingSum shiftedEdge
  simp_rw [embedOnRing_add, embedOnRing_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    embedOnRing_leftBlockOp hL, embedOnRing_rightBlockOp hL]
  let f : Fin L → LocalObs D L := fun x => embedOnRing hL0 x (vacColOp hD (creationLeft hD a))
  have hbij : ∑ x : Fin L, f (ringSite L hL0 x 1) = ∑ x : Fin L, f x :=
    Fintype.sum_bijective (fun x : Fin L => ringSite L hL0 x 1)
      (ringSite_one_bijective hL0) (fun x => f (ringSite L hL0 x 1)) f (fun _ => rfl)
  change (∑ x : Fin L, embedOnRing hL0 x a) - (∑ x : Fin L, f x) +
    (∑ x : Fin L, f (ringSite L hL0 x 1)) = _
  rw [hbij]
  abel

theorem embedOnRing_embedSubinterval {D m r L : ℕ} (hL0 : 0 < L) (hmL : m < L)
    (i : Fin L) (offset : ℕ) (hoff : offset + r ≤ m) (A : LocalObs D r) :
    embedOnRing hL0 i (embedSubinterval offset hoff A) =
    embedOnRing hL0 (ringSite L hL0 i offset) A := by
  ext σ τ
  dsimp only [embedOnRing, embedSubinterval]
  split_ifs with hM hInner hR hR hR
  · have ha : (fun j : Fin r => σ (ringSite L hL0 i (offset + j.val))) =
        (fun j : Fin r => σ (ringSite L hL0 (ringSite L hL0 i offset) j.val)) := by
      funext j; rw [ringSite_add]
    have hb : (fun j : Fin r => τ (ringSite L hL0 i (offset + j.val))) =
        (fun j : Fin r => τ (ringSite L hL0 (ringSite L hL0 i offset) j.val)) := by
      funext j; rw [ringSite_add]
    rw [ha, hb]
  · exfalso; apply hR; intro k hk
    by_cases hkm : ∃ j : Fin m, ringSite L hL0 i j.val = k
    · rcases hkm with ⟨j, rfl⟩
      have hj_out : j.val < offset ∨ offset + r ≤ j.val := by
        by_contra hnot
        push Not at hnot
        have hlt : j.val - offset < r := by omega
        have heq := hk ⟨j.val - offset, hlt⟩
        rw [ringSite_add, Nat.add_sub_cancel' hnot.1] at heq
        exact heq rfl
      exact hInner j hj_out
    · push Not at hkm; exact hM k hkm
  · exfalso; apply hInner; intro k hk
    apply hR (ringSite L hL0 i k.val)
    intro j heq
    rw [ringSite_add] at heq
    have hEq := ringSite_inj_lt hL0 i
      (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.add_lt_add_left j.isLt offset) hoff) (le_of_lt hmL))
      (Nat.lt_trans k.isLt hmL) heq
    omega
  · rfl
  · exfalso; apply hM; intro k hk
    apply hR k; intro j
    rw [ringSite_add]
    exact hk ⟨offset + j.val, Nat.lt_of_lt_of_le (Nat.add_lt_add_left j.isLt offset) hoff⟩
  · rfl

/-- Exact ring window summation identity (Proposition 5.1):
`∑_{i : Fin L} W_m(j)_i = (m - 1) • G + ∑_i (l(j)_i + r(j)_i)`. -/
theorem ring_window_sum_identity {D m L : ℕ} (hD : 0 < D) (hm : 2 ≤ m) (hL : m + 1 < L)
    (j : LocalObs D 2) :
    have hL3 : 3 ≤ L := three_le_of_window_ring hm hL
    have hL0 : 0 < L := Nat.lt_of_lt_of_le (Nat.succ_pos 2) hL3
    ∑ i : Fin L, embedOnRing hL0 i (windowOp hD m hm j) =
      ((m - 1 : ℕ) : ℂ) • blockRingSum hL3 j +
      ∑ i : Fin L, (embedOnRing hL0 i (leftVacuumCompress hD j) +
        embedOnRing hL0 i (rightVacuumCompress hD j)) := by
  intro hL3 hL0
  have hmL : m < L := by omega
  unfold windowOp
  have hexpand : ∀ i : Fin L,
      embedOnRing hL0 i
        (embedSubinterval 0 (Nat.le_trans (Nat.le_succ 1) hm) (leftVacuumCompress hD j) +
         (∑ k : Fin (m - 1), embedSubinterval k.val (window_edge_bound k) j) +
         embedSubinterval (m - 1) (window_right_bound hm) (rightVacuumCompress hD j)) =
      embedOnRing hL0 i (leftVacuumCompress hD j) +
      (∑ k : Fin (m - 1), embedOnRing hL0 (ringSite L hL0 i k.val) j) +
      embedOnRing hL0 (ringSite L hL0 i (m - 1)) (rightVacuumCompress hD j) := by
    intro i
    rw [embedOnRing_add, embedOnRing_add,
      embedOnRing_embedSubinterval hL0 hmL i 0 _ (leftVacuumCompress hD j),
      ringSite_zero,
      embedOnRing_embedSubinterval hL0 hmL i (m - 1) _ (rightVacuumCompress hD j)]
    congr 2
    have hsum : ∀ (s : Finset (Fin (m - 1))) (f : Fin (m - 1) → LocalObs D m),
        embedOnRing hL0 i (∑ k ∈ s, f k) = ∑ k ∈ s, embedOnRing hL0 i (f k) := by
      intro s f
      classical
      induction s using Finset.induction with
      | empty => ext σ τ; simp [embedOnRing]
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, embedOnRing_add, ih, Finset.sum_insert ha]
    rw [hsum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    exact embedOnRing_embedSubinterval hL0 hmL i k.val (window_edge_bound k) j
  simp_rw [hexpand, Finset.sum_add_distrib]
  have hmid : ∑ i : Fin L, ∑ k : Fin (m - 1), embedOnRing hL0 (ringSite L hL0 i k.val) j =
      ((m - 1 : ℕ) : ℂ) • blockRingSum hL3 j := by
    rw [Finset.sum_comm]
    have heach : ∀ k : Fin (m - 1),
        ∑ i : Fin L, embedOnRing hL0 (ringSite L hL0 i k.val) j = blockRingSum hL3 j := by
      intro k
      exact Fintype.sum_bijective (fun i : Fin L => ringSite L hL0 i k.val)
        (ringSite_shift_bijective hL0 k.val)
        (fun i => embedOnRing hL0 (ringSite L hL0 i k.val) j)
        (fun i => embedOnRing hL0 i j) (fun _ => rfl)
    simp_rw [heach, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    ext σ τ
    simp [Matrix.smul_apply, nsmul_eq_mul]
  have hright : ∑ i : Fin L, embedOnRing hL0 (ringSite L hL0 i (m - 1)) (rightVacuumCompress hD j) =
      ∑ i : Fin L, embedOnRing hL0 i (rightVacuumCompress hD j) :=
    Fintype.sum_bijective (fun i : Fin L => ringSite L hL0 i (m - 1))
      (ringSite_shift_bijective hL0 (m - 1))
      (fun i => embedOnRing hL0 (ringSite L hL0 i (m - 1)) (rightVacuumCompress hD j))
      (fun i => embedOnRing hL0 i (rightVacuumCompress hD j)) (fun _ => rfl)
  rw [hmid, hright]
  abel

/-- Embedding any positive semidefinite `r`-site operator (`r < L`) on an `L`-site ring
preserves `PosSemidef`. -/
theorem embedOnRing_posSemidef {D r L : ℕ} (hL0 : 0 < L) (hrL : r < L) (i : Fin L)
    {A : LocalObs D r} (hA : A.PosSemidef) :
    (embedOnRing hL0 i A).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨embedOnRing_isHermitian hL0 i hA.isHermitian, fun ψ => ?_⟩
  let inSupp (k : Fin L) : Prop := ∃ j : Fin r, ringSite L hL0 i j.val = k
  classical
  let extPart (σ : Fin L → Fin D) : {k : Fin L // ¬ inSupp k} → Fin D := fun k => σ k.val
  let combine (e : {k : Fin L // ¬ inSupp k} → Fin D) (u : Fin r → Fin D) : Fin L → Fin D :=
    fun k => if hk : inSupp k then u (Classical.choose hk) else e ⟨k, hk⟩
  have hcombine_in : ∀ e u (j : Fin r), combine e u (ringSite L hL0 i j.val) = u j := by
    intro e u j
    have hk : inSupp (ringSite L hL0 i j.val) := ⟨j, rfl⟩
    simp only [combine, hk, ↓reduceDIte]
    have hch := Classical.choose_spec hk
    have hEq := ringSite_inj_lt hL0 i (Nat.lt_trans (Classical.choose hk).isLt hrL)
      (Nat.lt_trans j.isLt hrL) hch
    congr 1
    exact Fin.ext hEq
  have hcombine_out : ∀ e u (k : Fin L) (hk : ¬ inSupp k), combine e u k = e ⟨k, hk⟩ := by
    intro e u k hk
    simp [combine, hk]
  let equivCfg : (Fin L → Fin D) ≃
      (({k : Fin L // ¬ inSupp k} → Fin D) × (Fin r → Fin D)) :=
    { toFun := fun σ => (extPart σ, fun j => σ (ringSite L hL0 i j.val))
      invFun := fun p => combine p.1 p.2
      left_inv := fun σ => by
        funext k
        dsimp only
        by_cases hk : inSupp k
        · rcases hk with ⟨j, rfl⟩
          exact hcombine_in (extPart σ) (fun j => σ (ringSite L hL0 i j.val)) j
        · exact hcombine_out (extPart σ) (fun j => σ (ringSite L hL0 i j.val)) k hk
      right_inv := fun ⟨e, u⟩ => by
        apply Prod.ext
        · funext k; exact hcombine_out e u k.val k.property
        · funext k; exact hcombine_in e u k }
  have hdot : star ψ ⬝ᵥ (embedOnRing hL0 i A *ᵥ ψ) =
      ∑ e : {k : Fin L // ¬ inSupp k} → Fin D,
        star (fun u => ψ (combine e u)) ⬝ᵥ (A *ᵥ (fun u => ψ (combine e u))) := by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
    rw [← equivCfg.symm.sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun e _ => ?_)
    refine Finset.sum_congr rfl (fun u _ => ?_)
    rw [← equivCfg.symm.sum_comp, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single e]
    · refine Finset.sum_congr rfl (fun v _ => ?_)
      have hcond : ∀ k : Fin L, (∀ j : Fin r, ringSite L hL0 i j.val ≠ k) →
          combine e u k = combine e v k := by
        intro k hk
        have hnot : ¬ inSupp k := fun ⟨j, hj⟩ => hk j hj
        rw [hcombine_out e u k hnot, hcombine_out e v k hnot]
      have hinu : (fun j : Fin r => combine e u (ringSite L hL0 i j.val)) = u :=
        funext (hcombine_in e u)
      have hinv : (fun j : Fin r => combine e v (ringSite L hL0 i j.val)) = v :=
        funext (hcombine_in e v)
      have hentry : embedOnRing hL0 i A (combine e u) (combine e v) = A u v := by
        dsimp only [embedOnRing]
        rw [if_pos hcond, hinu, hinv]
      change star (ψ (combine e u)) *
          (embedOnRing hL0 i A (combine e u) (combine e v) * ψ (combine e v)) = _
      rw [hentry]
    · intro e' _ he'
      refine Finset.sum_eq_zero (fun v _ => ?_)
      have hne : ∃ k : {k : Fin L // ¬ inSupp k}, e k ≠ e' k := Function.ne_iff.mp he'.symm
      rcases hne with ⟨⟨k, hk⟩, hneq⟩
      have hnotcond : ¬ (∀ k' : Fin L, (∀ j : Fin r, ringSite L hL0 i j.val ≠ k') →
          combine e u k' = combine e' v k') := by
        intro hall
        have := hall k (fun j hj => hk ⟨j, hj⟩)
        rw [hcombine_out e u k hk, hcombine_out e' v k hk] at this
        exact hneq this
      have hentry : embedOnRing hL0 i A (combine e u) (combine e' v) = 0 := by
        dsimp only [embedOnRing]; rw [if_neg hnotcond]
      change star (ψ (combine e u)) *
          (embedOnRing hL0 i A (combine e u) (combine e' v) * ψ (combine e' v)) = 0
      rw [hentry, zero_mul, mul_zero]
    · intro hmem; exact absurd (Finset.mem_univ e) hmem
  rw [hdot]
  exact Finset.sum_nonneg (fun e _ =>
    (Matrix.posSemidef_iff_dotProduct_mulVec.mp hA).2 (fun u => ψ (combine e u)))

/-! ### Part 2b: Compression bounds and modular `SatisfiesBounds` proof on `LocalObs D₀ L` -/

private def siteDefectOp {D : ℕ} (hD : 0 < D) : LocalObs D 1 :=
  let z0 : Fin D := ⟨0, hD⟩
  fun σ τ => if σ = τ ∧ σ 0 ≠ z0 then 1 else 0

def ringDefectOp {D : ℕ} (hD : 0 < D) (L : ℕ) : LocalObs D L :=
  let z0 : Fin D := ⟨0, hD⟩
  fun σ τ => if σ = τ then ((Finset.univ.filter (fun x : Fin L => σ x ≠ z0)).card : ℂ) else 0

def ringNonVacOp {D : ℕ} (hD : 0 < D) (L : ℕ) : LocalObs D L :=
  let z0 : Fin D := ⟨0, hD⟩
  fun σ τ => if σ = τ ∧ σ ≠ (fun _ => z0) then 1 else 0

private theorem siteDefectOp_isHermitian {D : ℕ} (hD : 0 < D) :
    (siteDefectOp hD).IsHermitian := by
  ext σ τ
  change star (siteDefectOp hD τ σ) = siteDefectOp hD σ τ
  unfold siteDefectOp
  by_cases h : σ = τ
  · subst h; split_ifs <;> simp
  · simp [h, Ne.symm h]

private theorem leftVacuumCompress_isHermitian {D : ℕ} (hD : 0 < D) {t : LocalObs D 2}
    (ht : t.IsHermitian) : (leftVacuumCompress hD t).IsHermitian := by
  ext σ τ
  change star (leftVacuumCompress hD t τ σ) = leftVacuumCompress hD t σ τ
  unfold leftVacuumCompress
  have hEntry := congrFun (congrFun ht.eq (fun i => if i = 0 then ⟨0, hD⟩ else σ 0))
    (fun i => if i = 0 then ⟨0, hD⟩ else τ 0)
  simpa [Matrix.conjTranspose_apply] using hEntry

private theorem rightVacuumCompress_isHermitian {D : ℕ} (hD : 0 < D) {t : LocalObs D 2}
    (ht : t.IsHermitian) : (rightVacuumCompress hD t).IsHermitian := by
  ext σ τ
  change star (rightVacuumCompress hD t τ σ) = rightVacuumCompress hD t σ τ
  unfold rightVacuumCompress
  have hEntry := congrFun (congrFun ht.eq (fun i => if i = 0 then σ 0 else ⟨0, hD⟩))
    (fun i => if i = 0 then τ 0 else ⟨0, hD⟩)
  simpa [Matrix.conjTranspose_apply] using hEntry

private theorem leftVacuumCompress_le_M_siteDefect {D : ℕ} (hD : 0 < D) {j : LocalObs D 2}
    (hj : j.IsHermitian) (hj_col : ∀ σ, j σ (fun _ => ⟨0, hD⟩) = 0)
    (hj_row : ∀ τ, j (fun _ => ⟨0, hD⟩) τ = 0)
    {M : ℝ} (hM_le : (((M : ℝ) : ℂ) • (1 : LocalObs D 2) - j).PosSemidef) :
    (((M : ℝ) : ℂ) • siteDefectOp hD - leftVacuumCompress hD j).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun φ => ?_⟩
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
      Complex.star_def, Complex.conj_ofReal, (siteDefectOp_isHermitian hD).eq,
      (leftVacuumCompress_isHermitian hD hj).eq]
  · let z0 : Fin D := ⟨0, hD⟩
    let ψ : (Fin 2 → Fin D) → ℂ :=
      fun σ => if σ 0 = z0 ∧ σ 1 ≠ z0 then φ (fun _ => σ 1) else 0
    have hψ := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hM_le).2 ψ
    have heq : star φ ⬝ᵥ ((((M : ℝ) : ℂ) • siteDefectOp hD - leftVacuumCompress hD j) *ᵥ φ) =
        star ψ ⬝ᵥ ((((M : ℝ) : ℂ) • (1 : LocalObs D 2) - j) *ᵥ ψ) := by
      simp only [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
      congr 1
      · congr 1
        rw [Matrix.one_mulVec]
        simp only [dotProduct, Matrix.mulVec, Pi.star_apply, siteDefectOp]
        have hLHS : ∑ σ : Fin 1 → Fin D, star (φ σ) *
            ∑ τ : Fin 1 → Fin D, (if σ = τ ∧ σ 0 ≠ z0 then (1 : ℂ) else 0) * φ τ =
            ∑ α : Fin D, if α ≠ z0 then star (φ (fun _ => α)) * φ (fun _ => α) else 0 := by
          let e1 : (Fin 1 → Fin D) ≃ Fin D :=
            { toFun := fun f => f 0, invFun := fun α _ => α,
              left_inv := fun f => by ext i; fin_cases i; rfl,
              right_inv := fun _ => rfl }
          rw [← e1.symm.sum_comp]
          refine Finset.sum_congr rfl (fun α _ => ?_)
          have hinner : ∑ τ : Fin 1 → Fin D,
              (if (fun _ : Fin 1 => α) = τ ∧ α ≠ z0 then (1 : ℂ) else 0) * φ τ =
              if α ≠ z0 then φ (fun _ => α) else 0 := by
            rw [Finset.sum_eq_single (fun _ : Fin 1 => α)]
            · by_cases hα : α ≠ z0 <;> simp [hα]
            · intro τ _ hτ; simp [Ne.symm hτ]
            · intro hmem; exact absurd (Finset.mem_univ _) hmem
          simp only [e1, Equiv.coe_fn_symm_mk]
          rw [hinner]
          by_cases hα : α ≠ z0 <;> simp [hα]
        have hRHS : ∑ σ : Fin 2 → Fin D, star (ψ σ) * ψ σ =
            ∑ α : Fin D, if α ≠ z0 then star (φ (fun _ => α)) * φ (fun _ => α) else 0 := by
          rw [← (pairEdgeEquiv D).symm.sum_comp, Fintype.sum_prod_type]
          rw [Finset.sum_eq_single z0]
          · refine Finset.sum_congr rfl (fun α _ => ?_)
            simp only [pairEdgeEquiv, Equiv.coe_fn_symm_mk, ψ]
            by_cases hα : α ≠ z0 <;> simp [hα]
          · intro β _ hβ
            refine Finset.sum_eq_zero (fun α _ => ?_)
            simp [pairEdgeEquiv, ψ, hβ]
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
        rw [hLHS, hRHS]
      · simp only [dotProduct, Matrix.mulVec, Pi.star_apply, leftVacuumCompress]
        have hLHS : ∑ σ : Fin 1 → Fin D, star (φ σ) *
            ∑ τ : Fin 1 → Fin D, j (fun i => if i = ⟨0, Nat.zero_lt_two⟩ then z0 else σ ⟨0, Nat.zero_lt_one⟩)
              (fun i => if i = ⟨0, Nat.zero_lt_two⟩ then z0 else τ ⟨0, Nat.zero_lt_one⟩) * φ τ =
            ∑ α : Fin D, ∑ β : Fin D,
              if α ≠ z0 ∧ β ≠ z0 then
                star (φ (fun _ => α)) *
                  (j (fun i => if i = 0 then z0 else α) (fun i => if i = 0 then z0 else β) *
                    φ (fun _ => β))
              else 0 := by
          let e1 : (Fin 1 → Fin D) ≃ Fin D :=
            { toFun := fun f => f 0, invFun := fun α _ => α,
              left_inv := fun f => by ext i; fin_cases i; rfl,
              right_inv := fun _ => rfl }
          rw [← e1.symm.sum_comp]
          refine Finset.sum_congr rfl (fun α _ => ?_)
          rw [Finset.mul_sum, ← e1.symm.sum_comp]
          refine Finset.sum_congr rfl (fun β _ => ?_)
          simp only [e1, Equiv.coe_fn_symm_mk]
          have hfin0 : (⟨0, Nat.zero_lt_two⟩ : Fin 2) = 0 := rfl
          simp only [hfin0]
          by_cases hα : α = z0
          · subst hα
            simp only [ne_eq, not_true_eq_false, false_and, ↓reduceIte]
            have hrow : j (fun i : Fin 2 => if i = 0 then z0 else z0)
                (fun i => if i = 0 then z0 else β) = 0 := by
              have : (fun i : Fin 2 => if i = 0 then z0 else z0) = (fun _ => z0) := by
                ext i; split_ifs <;> rfl
              rw [this]; exact hj_row _
            rw [hrow, zero_mul, mul_zero]
          · by_cases hβ : β = z0
            · subst hβ
              simp only [ne_eq, not_true_eq_false, and_false, ↓reduceIte]
              have hcol : j (fun i => if i = 0 then z0 else α)
                  (fun i : Fin 2 => if i = 0 then z0 else z0) = 0 := by
                have : (fun i : Fin 2 => if i = 0 then z0 else z0) = (fun _ => z0) := by
                  ext i; split_ifs <;> rfl
                rw [this]; exact hj_col _
              rw [hcol, zero_mul, mul_zero]
            · simp [hα, hβ]
        have hRHS : ∑ σ : Fin 2 → Fin D, star (ψ σ) * ∑ τ : Fin 2 → Fin D, j σ τ * ψ τ =
            ∑ α : Fin D, ∑ β : Fin D,
              if α ≠ z0 ∧ β ≠ z0 then
                star (φ (fun _ => α)) *
                  (j (fun i => if i = 0 then z0 else α) (fun i => if i = 0 then z0 else β) *
                    φ (fun _ => β))
              else 0 := by
          rw [← (pairEdgeEquiv D).symm.sum_comp, Fintype.sum_prod_type]
          rw [Finset.sum_eq_single z0]
          · refine Finset.sum_congr rfl (fun α _ => ?_)
            rw [Finset.mul_sum, ← (pairEdgeEquiv D).symm.sum_comp, Fintype.sum_prod_type]
            rw [Finset.sum_eq_single z0]
            · refine Finset.sum_congr rfl (fun β _ => ?_)
              simp only [pairEdgeEquiv, Equiv.coe_fn_symm_mk, ψ]
              by_cases hα : α ≠ z0 <;> by_cases hβ : β ≠ z0 <;> simp [hα, hβ]
            · intro γ _ hγ
              refine Finset.sum_eq_zero (fun β _ => ?_)
              simp [pairEdgeEquiv, ψ, hγ]
            · intro hmem; exact absurd (Finset.mem_univ _) hmem
          · intro γ _ hγ
            refine Finset.sum_eq_zero (fun α _ => ?_)
            simp [pairEdgeEquiv, ψ, hγ]
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
        rw [hLHS, hRHS]
    rw [heq]
    exact hψ

private theorem rightVacuumCompress_le_M_siteDefect {D : ℕ} (hD : 0 < D) {j : LocalObs D 2}
    (hj : j.IsHermitian) (hj_col : ∀ σ, j σ (fun _ => ⟨0, hD⟩) = 0)
    (hj_row : ∀ τ, j (fun _ => ⟨0, hD⟩) τ = 0)
    {M : ℝ} (hM_le : (((M : ℝ) : ℂ) • (1 : LocalObs D 2) - j).PosSemidef) :
    (((M : ℝ) : ℂ) • siteDefectOp hD - rightVacuumCompress hD j).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun φ => ?_⟩
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
      Complex.star_def, Complex.conj_ofReal, (siteDefectOp_isHermitian hD).eq,
      (rightVacuumCompress_isHermitian hD hj).eq]
  · let z0 : Fin D := ⟨0, hD⟩
    let ψ : (Fin 2 → Fin D) → ℂ :=
      fun σ => if σ 0 ≠ z0 ∧ σ 1 = z0 then φ (fun _ => σ 0) else 0
    have hψ := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hM_le).2 ψ
    have heq : star φ ⬝ᵥ ((((M : ℝ) : ℂ) • siteDefectOp hD - rightVacuumCompress hD j) *ᵥ φ) =
        star ψ ⬝ᵥ ((((M : ℝ) : ℂ) • (1 : LocalObs D 2) - j) *ᵥ ψ) := by
      simp only [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
      congr 1
      · congr 1
        rw [Matrix.one_mulVec]
        simp only [dotProduct, Matrix.mulVec, Pi.star_apply, siteDefectOp]
        have hLHS : ∑ σ : Fin 1 → Fin D, star (φ σ) *
            ∑ τ : Fin 1 → Fin D, (if σ = τ ∧ σ 0 ≠ z0 then (1 : ℂ) else 0) * φ τ =
            ∑ α : Fin D, if α ≠ z0 then star (φ (fun _ => α)) * φ (fun _ => α) else 0 := by
          let e1 : (Fin 1 → Fin D) ≃ Fin D :=
            { toFun := fun f => f 0, invFun := fun α _ => α,
              left_inv := fun f => by ext i; fin_cases i; rfl,
              right_inv := fun _ => rfl }
          rw [← e1.symm.sum_comp]
          refine Finset.sum_congr rfl (fun α _ => ?_)
          have hinner : ∑ τ : Fin 1 → Fin D,
              (if (fun _ : Fin 1 => α) = τ ∧ α ≠ z0 then (1 : ℂ) else 0) * φ τ =
              if α ≠ z0 then φ (fun _ => α) else 0 := by
            rw [Finset.sum_eq_single (fun _ : Fin 1 => α)]
            · by_cases hα : α ≠ z0 <;> simp [hα]
            · intro τ _ hτ; simp [Ne.symm hτ]
            · intro hmem; exact absurd (Finset.mem_univ _) hmem
          simp only [e1, Equiv.coe_fn_symm_mk]
          rw [hinner]
          by_cases hα : α ≠ z0 <;> simp [hα]
        have hRHS : ∑ σ : Fin 2 → Fin D, star (ψ σ) * ψ σ =
            ∑ α : Fin D, if α ≠ z0 then star (φ (fun _ => α)) * φ (fun _ => α) else 0 := by
          rw [← (pairEdgeEquiv D).symm.sum_comp, Fintype.sum_prod_type]
          refine Finset.sum_congr rfl (fun α _ => ?_)
          rw [Finset.sum_eq_single z0]
          · simp only [pairEdgeEquiv, Equiv.coe_fn_symm_mk, ψ]
            by_cases hα : α ≠ z0 <;> simp [hα]
          · intro β _ hβ; simp [pairEdgeEquiv, ψ, hβ]
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
        rw [hLHS, hRHS]
      · simp only [dotProduct, Matrix.mulVec, Pi.star_apply, rightVacuumCompress]
        have hLHS : ∑ σ : Fin 1 → Fin D, star (φ σ) *
            ∑ τ : Fin 1 → Fin D, j (fun i => if i = ⟨0, Nat.zero_lt_two⟩ then σ ⟨0, Nat.zero_lt_one⟩ else z0)
              (fun i => if i = ⟨0, Nat.zero_lt_two⟩ then τ ⟨0, Nat.zero_lt_one⟩ else z0) * φ τ =
            ∑ α : Fin D, ∑ β : Fin D,
              if α ≠ z0 ∧ β ≠ z0 then
                star (φ (fun _ => α)) *
                  (j (fun i => if i = 0 then α else z0) (fun i => if i = 0 then β else z0) *
                    φ (fun _ => β))
              else 0 := by
          let e1 : (Fin 1 → Fin D) ≃ Fin D :=
            { toFun := fun f => f 0, invFun := fun α _ => α,
              left_inv := fun f => by ext i; fin_cases i; rfl,
              right_inv := fun _ => rfl }
          rw [← e1.symm.sum_comp]
          refine Finset.sum_congr rfl (fun α _ => ?_)
          rw [Finset.mul_sum, ← e1.symm.sum_comp]
          refine Finset.sum_congr rfl (fun β _ => ?_)
          simp only [e1, Equiv.coe_fn_symm_mk]
          have hfin0 : (⟨0, Nat.zero_lt_two⟩ : Fin 2) = 0 := rfl
          simp only [hfin0]
          by_cases hα : α = z0
          · subst hα
            simp only [ne_eq, not_true_eq_false, false_and, ↓reduceIte]
            have hrow : j (fun i : Fin 2 => if i = 0 then z0 else z0)
                (fun i => if i = 0 then β else z0) = 0 := by
              have : (fun i : Fin 2 => if i = 0 then z0 else z0) = (fun _ => z0) := by
                ext i; split_ifs <;> rfl
              rw [this]; exact hj_row _
            rw [hrow, zero_mul, mul_zero]
          · by_cases hβ : β = z0
            · subst hβ
              simp only [ne_eq, not_true_eq_false, and_false, ↓reduceIte]
              have hcol : j (fun i => if i = 0 then α else z0)
                  (fun i : Fin 2 => if i = 0 then z0 else z0) = 0 := by
                have : (fun i : Fin 2 => if i = 0 then z0 else z0) = (fun _ => z0) := by
                  ext i; split_ifs <;> rfl
                rw [this]; exact hj_col _
              rw [hcol, zero_mul, mul_zero]
            · simp [hα, hβ]
        have hRHS : ∑ σ : Fin 2 → Fin D, star (ψ σ) * ∑ τ : Fin 2 → Fin D, j σ τ * ψ τ =
            ∑ α : Fin D, ∑ β : Fin D,
              if α ≠ z0 ∧ β ≠ z0 then
                star (φ (fun _ => α)) *
                  (j (fun i => if i = 0 then α else z0) (fun i => if i = 0 then β else z0) *
                    φ (fun _ => β))
              else 0 := by
          rw [← (pairEdgeEquiv D).symm.sum_comp, Fintype.sum_prod_type]
          refine Finset.sum_congr rfl (fun α _ => ?_)
          rw [Finset.sum_eq_single z0]
          · rw [Finset.mul_sum, ← (pairEdgeEquiv D).symm.sum_comp, Fintype.sum_prod_type]
            refine Finset.sum_congr rfl (fun β _ => ?_)
            rw [Finset.sum_eq_single z0]
            · simp only [pairEdgeEquiv, Equiv.coe_fn_symm_mk, ψ]
              by_cases hα : α ≠ z0 <;> by_cases hβ : β ≠ z0 <;> simp [hα, hβ]
            · intro γ _ hγ; simp [pairEdgeEquiv, ψ, hγ]
            · intro hmem; exact absurd (Finset.mem_univ _) hmem
          · intro γ _ hγ; simp [pairEdgeEquiv, ψ, hγ]
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
        rw [hLHS, hRHS]
    rw [heq]
    exact hψ

private theorem embedSubinterval_isHermitian {D len r : ℕ} (offset : ℕ) (hoff : offset + r ≤ len)
    {A : LocalObs D r} (hA : A.IsHermitian) : (embedSubinterval offset hoff A).IsHermitian := by
  ext σ τ
  change star (embedSubinterval offset hoff A τ σ) = embedSubinterval offset hoff A σ τ
  unfold embedSubinterval
  split_ifs with h1 h2 h2
  · have hE := congrFun (congrFun hA.eq
        (fun j => σ ⟨offset + j.val, Nat.lt_of_lt_of_le (Nat.add_lt_add_left j.isLt offset) hoff⟩))
        (fun j => τ ⟨offset + j.val, Nat.lt_of_lt_of_le (Nat.add_lt_add_left j.isLt offset) hoff⟩)
    simpa [Matrix.conjTranspose_apply] using hE
  · exact absurd (fun k hk => (h1 k hk).symm) h2
  · exact absurd (fun k hk => (h2 k hk).symm) h1
  · exact star_zero ℂ

private theorem windowDiff_posSemidef {D m : ℕ} (hD : 0 < D) (hm : 2 ≤ m) {j : LocalObs D 2}
    (hj_herm : j.IsHermitian) (hj_col : ∀ σ, j σ (fun _ => ⟨0, hD⟩) = 0)
    (g k M : ℝ)
    (hwin : ∀ (ψ : (Fin m → Fin D) → ℂ), ψ ≠ 0 → ψ (fun _ => ⟨0, hD⟩) = 0 →
      0 < (star ψ ⬝ᵥ ((windowOp hD m hm j - (g : ℂ) • windowNonVacProj hD m -
        ((k + 2 * M / (m : ℝ) : ℝ) : ℂ) • windowDefectOp hD m) *ᵥ ψ)).re) :
    (windowOp hD m hm j - (g : ℂ) • windowNonVacProj hD m -
      ((k + 2 * M / (m : ℝ) : ℝ) : ℂ) • windowDefectOp hD m).PosSemidef := by
  let diff := windowOp hD m hm j - (g : ℂ) • windowNonVacProj hD m -
      ((k + 2 * M / (m : ℝ) : ℝ) : ℂ) • windowDefectOp hD m
  have hW_herm : (windowOp hD m hm j).IsHermitian := by
    unfold windowOp
    rw [Matrix.IsHermitian, Matrix.conjTranspose_add, Matrix.conjTranspose_add,
      Matrix.conjTranspose_sum,
      (embedSubinterval_isHermitian 0 _ (leftVacuumCompress_isHermitian hD hj_herm)).eq,
      (embedSubinterval_isHermitian (m - 1) _ (rightVacuumCompress_isHermitian hD hj_herm)).eq]
    congr 2
    exact Finset.sum_congr rfl (fun i _ => (embedSubinterval_isHermitian i.val _ hj_herm).eq)
  have hRm_herm : (windowNonVacProj hD m).IsHermitian := by
    ext σ τ
    change star (windowNonVacProj hD m τ σ) = windowNonVacProj hD m σ τ
    unfold windowNonVacProj
    by_cases h : σ = τ
    · subst h; split_ifs <;> simp
    · simp [h, Ne.symm h]
  have hNm_herm : (windowDefectOp hD m).IsHermitian := by
    ext σ τ
    change star (windowDefectOp hD m τ σ) = windowDefectOp hD m σ τ
    unfold windowDefectOp
    by_cases h : σ = τ
    · subst h; simp
    · simp [h, Ne.symm h]
  have hdiff_herm : diff.IsHermitian := by
    dsimp only [diff]
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_sub,
      Matrix.conjTranspose_smul, Matrix.conjTranspose_smul,
      Complex.star_def, Complex.conj_ofReal, Complex.conj_ofReal,
      hW_herm.eq, hRm_herm.eq, hNm_herm.eq]
  have hdiff_col0 : ∀ σ : Fin m → Fin D, diff σ (fun _ => ⟨0, hD⟩) = 0 := by
    intro σ
    have hW0 : windowOp hD m hm j σ (fun _ => ⟨0, hD⟩) = 0 := by
      unfold windowOp
      simp only [Matrix.add_apply, Matrix.sum_apply]
      have hl0 : embedSubinterval 0 (Nat.le_trans (Nat.le_succ 1) hm)
          (leftVacuumCompress hD j) σ (fun _ => ⟨0, hD⟩) = 0 := by
        dsimp only [embedSubinterval, leftVacuumCompress]
        split_ifs
        · have : (fun i : Fin 2 => if i = ⟨0, Nat.zero_lt_two⟩ then (⟨0, hD⟩ : Fin D) else ⟨0, hD⟩) = (fun _ => ⟨0, hD⟩) := by
            funext i; split_ifs <;> rfl
          rw [this]; exact hj_col _
        · rfl
      have hr0 : embedSubinterval (m - 1) (window_right_bound hm)
          (rightVacuumCompress hD j) σ (fun _ => ⟨0, hD⟩) = 0 := by
        dsimp only [embedSubinterval, rightVacuumCompress]
        split_ifs
        · have : (fun i : Fin 2 => if i = ⟨0, Nat.zero_lt_two⟩ then (⟨0, hD⟩ : Fin D) else ⟨0, hD⟩) = (fun _ => ⟨0, hD⟩) := by
            funext i; split_ifs <;> rfl
          rw [this]; exact hj_col _
        · rfl
      have hm0 : ∀ i : Fin (m - 1),
          embedSubinterval i.val (window_edge_bound i) j σ (fun _ => ⟨0, hD⟩) = 0 := by
        intro i
        dsimp only [embedSubinterval]
        split_ifs
        · exact hj_col _
        · rfl
      rw [hl0, hr0, Finset.sum_eq_zero (fun i _ => hm0 i)]
      ring
    have hR0 : windowNonVacProj hD m σ (fun _ => ⟨0, hD⟩) = 0 := by
      dsimp only [windowNonVacProj]
      split_ifs with h1
      · exact absurd h1.1 h1.2
      · rfl
    have hN0 : windowDefectOp hD m σ (fun _ => ⟨0, hD⟩) = 0 := by
      dsimp only [windowDefectOp]
      split_ifs with h1
      · subst h1; simp
      · rfl
    dsimp only [diff]
    simp [hW0, hR0, hN0]
  have hdiff_row0 : ∀ τ : Fin m → Fin D, diff (fun _ => ⟨0, hD⟩) τ = 0 := by
    intro τ
    have hE := congrFun (congrFun hdiff_herm.eq (fun _ => ⟨0, hD⟩)) τ
    simp only [Matrix.conjTranspose_apply] at hE
    rw [← hE, hdiff_col0 τ, star_zero]
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨hdiff_herm, fun ψ => ?_⟩
  let ψ_perp : (Fin m → Fin D) → ℂ := fun σ => if σ = (fun _ => ⟨0, hD⟩) then 0 else ψ σ
  have hdot_eq : star ψ ⬝ᵥ (diff *ᵥ ψ) = star ψ_perp ⬝ᵥ (diff *ᵥ ψ_perp) := by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply]
    refine Finset.sum_congr rfl (fun σ _ => ?_)
    by_cases hσ : σ = (fun _ => ⟨0, hD⟩)
    · subst hσ
      simp only [ψ_perp, ↓reduceIte, star_zero, zero_mul]
      have : ∑ τ, diff (fun _ => ⟨0, hD⟩) τ * ψ τ = 0 :=
        Finset.sum_eq_zero (fun τ _ => by rw [hdiff_row0 τ, zero_mul])
      rw [this, mul_zero]
    · simp only [ψ_perp, hσ, ↓reduceIte]
      congr 1
      refine Finset.sum_congr rfl (fun τ _ => ?_)
      by_cases hτ : τ = (fun _ => ⟨0, hD⟩)
      · subst hτ; simp [hdiff_col0 σ]
      · simp [hτ]
  rw [hdot_eq]
  have him : (star ψ_perp ⬝ᵥ (diff *ᵥ ψ_perp)).im = 0 :=
    isHermitian_im_dotProduct_mulVec hdiff_herm ψ_perp
  rw [Complex.le_def]
  refine ⟨?_, by simp [him]⟩
  by_cases hzero : ψ_perp = 0
  · simp [hzero]
  · exact le_of_lt (hwin ψ_perp hzero (by simp [ψ_perp]))

private theorem sum_siteDefectOp_eq_ringDefectOp {D L : ℕ} (hD : 0 < D) (hL0 : 0 < L) :
    ∑ i : Fin L, embedOnRing hL0 i (siteDefectOp hD) = ringDefectOp hD L := by
  ext σ τ
  rw [Matrix.sum_apply]
  unfold ringDefectOp
  by_cases hστ : σ = τ
  · subst hστ
    rw [if_pos rfl]
    have hterm : ∀ x : Fin L, embedOnRing hL0 x (siteDefectOp hD) σ σ =
        if σ x ≠ ⟨0, hD⟩ then (1 : ℂ) else 0 := fun x => by
      simp [embedOnRing, siteDefectOp, ringSite_zero]
    simp_rw [hterm, Finset.sum_boole]
  · rw [if_neg hστ]
    refine Finset.sum_eq_zero (fun x _ => ?_)
    dsimp only [embedOnRing, siteDefectOp]
    split_ifs with h1 h2
    · exfalso
      apply hστ
      funext k
      by_cases hkx : k = x
      · subst hkx
        have := congrFun h2.1 0
        simpa [ringSite_zero] using this
      · exact h1 k (fun j => by fin_cases j; simpa [ringSite_zero] using Ne.symm hkx)
    · rfl
    · rfl

private theorem sum_windowDefectOp_eq {D m L : ℕ} (hD : 0 < D) (hL0 : 0 < L) :
    ∑ i : Fin L, embedOnRing hL0 i (windowDefectOp hD m) =
      ((m : ℝ) : ℂ) • ringDefectOp hD L := by
  ext σ τ
  rw [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  unfold ringDefectOp
  by_cases hστ : σ = τ
  · subst hστ
    rw [if_pos rfl]
    have hterm : ∀ i : Fin L, embedOnRing hL0 i (windowDefectOp hD m) σ σ =
        ((Finset.univ.filter (fun k : Fin m => σ (ringSite L hL0 i k.val) ≠ ⟨0, hD⟩)).card : ℂ) :=
      fun i => by simp [embedOnRing, windowDefectOp]
    simp_rw [hterm]
    have hnat : ∑ i : Fin L,
        (Finset.univ.filter (fun k : Fin m => σ (ringSite L hL0 i k.val) ≠ ⟨0, hD⟩)).card =
        m * (Finset.univ.filter (fun x : Fin L => σ x ≠ ⟨0, hD⟩)).card := by
      simp_rw [Finset.card_filter]
      rw [Finset.sum_comm]
      have hinner : ∀ k : Fin m,
          ∑ i : Fin L, (if σ (ringSite L hL0 i k.val) ≠ ⟨0, hD⟩ then 1 else 0) =
            ∑ x : Fin L, (if σ x ≠ ⟨0, hD⟩ then 1 else 0) := fun k =>
        Fintype.sum_bijective (fun i : Fin L => ringSite L hL0 i k.val)
          (ringSite_shift_bijective hL0 k.val)
          (fun i => if σ (ringSite L hL0 i k.val) ≠ ⟨0, hD⟩ then 1 else 0)
          (fun x => if σ x ≠ ⟨0, hD⟩ then 1 else 0) (fun _ => rfl)
      simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    have hcast : ((∑ i : Fin L,
        (Finset.univ.filter (fun k : Fin m => σ (ringSite L hL0 i k.val) ≠ ⟨0, hD⟩)).card : ℕ) : ℂ) =
        ((m * (Finset.univ.filter (fun x : Fin L => σ x ≠ ⟨0, hD⟩)).card : ℕ) : ℂ) := by
      exact_mod_cast hnat
    simpa [Nat.cast_sum, Nat.cast_mul, Complex.ofReal_natCast] using hcast
  · rw [if_neg hστ, mul_zero]
    refine Finset.sum_eq_zero (fun i _ => ?_)
    dsimp only [embedOnRing, windowDefectOp]
    split_ifs with h1 h2
    · exfalso
      apply hστ
      funext k
      by_cases hkm : ∃ j : Fin m, ringSite L hL0 i j.val = k
      · rcases hkm with ⟨j, rfl⟩; exact congrFun h2 j
      · push Not at hkm; exact h1 k hkm
    · rfl
    · rfl

private theorem sum_windowNonVacProj_ge {D m L : ℕ} (hD : 0 < D) (hL0 : 0 < L) (hmL : m < L) :
    (∑ i : Fin L, embedOnRing hL0 i (windowNonVacProj hD m) -
      ((m : ℝ) : ℂ) • ringNonVacOp hD L).PosSemidef := by
  let z0 : Fin D := ⟨0, hD⟩
  have hdiag :
      (∑ i : Fin L, embedOnRing hL0 i (windowNonVacProj hD m) -
        ((m : ℝ) : ℂ) • ringNonVacOp hD L) =
      fun σ τ : Fin L → Fin D =>
        if σ = τ then
          ((((Finset.univ.filter (fun i : Fin L =>
              ∃ k : Fin m, σ (ringSite L hL0 i k.val) ≠ z0)).card : ℝ) -
            if σ ≠ (fun _ => z0) then (m : ℝ) else 0 : ℝ) : ℂ)
        else 0 := by
    ext σ τ
    rw [Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    unfold ringNonVacOp
    by_cases hστ : σ = τ
    · subst hστ
      simp only [↓reduceIte]
      have hterm : ∀ i : Fin L, embedOnRing hL0 i (windowNonVacProj hD m) σ σ =
          if ∃ k : Fin m, σ (ringSite L hL0 i k.val) ≠ z0 then (1 : ℂ) else 0 := by
        intro i
        dsimp only [embedOnRing, windowNonVacProj]
        have hne : ((fun j : Fin m => σ (ringSite L hL0 i j.val)) ≠ fun _ => ⟨0, hD⟩) ↔
            ∃ k : Fin m, σ (ringSite L hL0 i k.val) ≠ z0 := Function.ne_iff
        split_ifs with h1 h2 h3 h3
        · rfl
        · exact absurd (hne.mp h2.2) h3
        · exact absurd (hne.mpr h3) (fun h => h2 ⟨rfl, h⟩)
        · rfl
        · exfalso; exact h1 (fun _ _ => rfl)
        · exfalso; exact h1 (fun _ _ => rfl)
      simp_rw [hterm, Finset.sum_boole]
      by_cases h0 : σ ≠ (fun _ => z0)
      · have h0' : σ ≠ (fun _ => ⟨0, hD⟩) := h0
        simp [h0, h0']
      · have h0' : ¬ σ ≠ (fun _ => ⟨0, hD⟩) := h0
        simp [h0, h0']
    · simp only [hστ, ↓reduceIte]
      have hzero1 : ∑ i : Fin L, embedOnRing hL0 i (windowNonVacProj hD m) σ τ = 0 := by
        refine Finset.sum_eq_zero (fun i _ => ?_)
        dsimp only [embedOnRing, windowNonVacProj]
        split_ifs with h1 h2
        · exfalso
          apply hστ
          funext k
          by_cases hkm : ∃ j : Fin m, ringSite L hL0 i j.val = k
          · rcases hkm with ⟨j, rfl⟩; exact congrFun h2.1 j
          · push Not at hkm; exact h1 k hkm
        · rfl
        · rfl
      simp [hzero1, hστ]
  rw [hdiag]
  apply diag_real_nonneg_posSemidef
  intro σ
  by_cases h0 : σ ≠ (fun _ => z0)
  · rw [if_pos h0]
    have ⟨x, hx⟩ : ∃ x : Fin L, σ x ≠ z0 := Function.ne_iff.mp h0
    let f : Fin m → Fin L := fun k => ⟨(x.val + L - k.val) % L, Nat.mod_lt _ hL0⟩
    have hf_inj : Function.Injective f := by
      intro k₁ k₂ hfk
      have hval : (x.val + L - k₁.val) % L = (x.val + L - k₂.val) % L := congrArg Fin.val hfk
      have hlt1 : k₁.val < L := Nat.lt_trans k₁.isLt hmL
      have hlt2 : k₂.val < L := Nat.lt_trans k₂.isLt hmL
      have h1 : (x.val + L - k₁.val) % L = if k₁.val ≤ x.val then x.val - k₁.val else x.val + L - k₁.val := by
        split_ifs with hle
        · have : x.val + L - k₁.val = (x.val - k₁.val) + L := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        · rw [Nat.mod_eq_of_lt (by omega)]
      have h2 : (x.val + L - k₂.val) % L = if k₂.val ≤ x.val then x.val - k₂.val else x.val + L - k₂.val := by
        split_ifs with hle
        · have : x.val + L - k₂.val = (x.val - k₂.val) + L := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        · rw [Nat.mod_eq_of_lt (by omega)]
      rw [h1, h2] at hval
      ext
      split_ifs at hval <;> omega
    have hf_mem : ∀ k : Fin m,
        f k ∈ Finset.univ.filter (fun i : Fin L => ∃ k' : Fin m, σ (ringSite L hL0 i k'.val) ≠ z0) := by
      intro k
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, k, ?_⟩
      have hsite : ringSite L hL0 (f k) k.val = x := by
        ext
        simp only [ringSite, f, Nat.mod_add_mod]
        have hlt : k.val < L := Nat.lt_trans k.isLt hmL
        have : x.val + L - k.val + k.val = x.val + L := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt x.isLt]
      rwa [hsite]
    have hcard : m ≤ (Finset.univ.filter (fun i : Fin L =>
        ∃ k : Fin m, σ (ringSite L hL0 i k.val) ≠ z0)).card := by
      have hsub : Finset.univ.image f ⊆ Finset.univ.filter (fun i : Fin L =>
          ∃ k : Fin m, σ (ringSite L hL0 i k.val) ≠ z0) := by
        intro i hi
        rcases Finset.mem_image.mp hi with ⟨k, _, rfl⟩
        exact hf_mem k
      calc m = (Finset.univ : Finset (Fin m)).card := by simp
        _ = (Finset.univ.image f).card := (Finset.card_image_of_injective _ hf_inj).symm
        _ ≤ _ := Finset.card_le_card hsub
    have hcardR : (m : ℝ) ≤ ((Finset.univ.filter (fun i : Fin L =>
        ∃ k : Fin m, σ (ringSite L hL0 i k.val) ≠ z0)).card : ℝ) := by exact_mod_cast hcard
    linarith
  · rw [if_neg h0, sub_zero]
    positivity

private theorem matrix_lin_comb_k {α : Type*} (G R N : Matrix α α ℂ) (m : ℕ) (g k : ℝ)
    (hm1 : ((m - 1 : ℕ) : ℝ) ≠ 0) :
    G - (k : ℂ) • N =
      ((((m - 1 : ℕ) : ℝ)⁻¹ : ℝ) : ℂ) •
        (((m - 1 : ℕ) : ℂ) • G -
          (((m : ℝ) * g : ℝ) : ℂ) • R -
          (((m : ℝ) * k : ℝ) : ℂ) • N) +
      (((m : ℝ) / ((m - 1 : ℕ) : ℝ) * g : ℝ) : ℂ) • R +
      ((((m : ℝ) / ((m - 1 : ℕ) : ℝ) - 1) * k : ℝ) : ℂ) • N := by
  ext σ τ
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    Complex.ofReal_inv, Complex.ofReal_natCast, Complex.ofReal_mul, Complex.ofReal_div,
    Complex.ofReal_sub, Complex.ofReal_one]
  have hm1C : (((m - 1 : ℕ) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm1
  simp only [Complex.ofReal_natCast] at hm1C
  field_simp [hm1C]
  ring

private theorem matrix_lin_comb_g {α : Type*} (G R N : Matrix α α ℂ) (m : ℕ) (g k : ℝ)
    (hm1 : ((m - 1 : ℕ) : ℝ) ≠ 0) :
    G - (g : ℂ) • R =
      ((((m - 1 : ℕ) : ℝ)⁻¹ : ℝ) : ℂ) •
        (((m - 1 : ℕ) : ℂ) • G -
          (((m : ℝ) * g : ℝ) : ℂ) • R -
          (((m : ℝ) * k : ℝ) : ℂ) • N) +
      ((((m : ℝ) / ((m - 1 : ℕ) : ℝ) - 1) * g : ℝ) : ℂ) • R +
      (((m : ℝ) / ((m - 1 : ℕ) : ℝ) * k : ℝ) : ℂ) • N := by
  ext σ τ
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    Complex.ofReal_inv, Complex.ofReal_natCast, Complex.ofReal_mul, Complex.ofReal_div,
    Complex.ofReal_sub, Complex.ofReal_one]
  have hm1C : (((m - 1 : ℕ) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm1
  simp only [Complex.ofReal_natCast] at hm1C
  field_simp [hm1C]
  ring

private theorem posSemidef_bounds_of_comb {α : Type*} [Fintype α]
    (G R N : Matrix α α ℂ) (m : ℕ) (hm : 2 ≤ m) {g k : ℝ} (hg : 0 < g) (hk : 0 < k)
    (hcomb : (((m - 1 : ℕ) : ℂ) • G - (((m : ℝ) * g : ℝ) : ℂ) • R -
      (((m : ℝ) * k : ℝ) : ℂ) • N).PosSemidef)
    (hR : R.PosSemidef) (hN : N.PosSemidef) :
    (G - (k : ℂ) • N).PosSemidef ∧ (G - (g : ℂ) • R).PosSemidef := by
  have hm1_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := by
    have : 0 < m - 1 := by omega
    exact_mod_cast this
  have hscale := posSemidef_smul_ofReal hcomb (inv_nonneg.mpr (le_of_lt hm1_pos))
  have hratio_ge : (1 : ℝ) ≤ (m : ℝ) / ((m - 1 : ℕ) : ℝ) := by
    rw [one_le_div hm1_pos]
    exact_mod_cast (Nat.sub_le m 1)
  constructor
  · rw [matrix_lin_comb_k G R N m g k (ne_of_gt hm1_pos)]
    exact (hscale.add (posSemidef_smul_ofReal hR (by positivity))).add
      (posSemidef_smul_ofReal hN (mul_nonneg (by linarith) (le_of_lt hk)))
  · rw [matrix_lin_comb_g G R N m g k (ne_of_gt hm1_pos)]
    exact (hscale.add (posSemidef_smul_ofReal hR (mul_nonneg (by linarith) (le_of_lt hg)))).add
      (posSemidef_smul_ofReal hN (by positivity))

private theorem matrix_window_total_eq {α : Type*} (G R N C Wsum Rsum : Matrix α α ℂ)
    (m : ℕ) (g k M : ℝ) (hm : (m : ℝ) ≠ 0) :
    (((m - 1 : ℕ) : ℂ) • G - (((m : ℝ) * g : ℝ) : ℂ) • R - (((m : ℝ) * k : ℝ) : ℂ) • N) =
    (((m - 1 : ℕ) : ℂ) • G + C - (g : ℂ) • Rsum -
      ((k + 2 * M / (m : ℝ) : ℝ) : ℂ) • (((m : ℝ) : ℂ) • N)) +
    (((2 * M : ℝ) : ℂ) • N - C) +
    (g : ℂ) • (Rsum - ((m : ℝ) : ℂ) • R) := by
  ext σ τ
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_ofNat]
  have hmC : ((m : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm
  field_simp [hmC]
  ring

private theorem ringDefectOp_posSemidef {D L : ℕ} (hD : 0 < D) :
    (ringDefectOp hD L).PosSemidef := by
  have : ringDefectOp hD L =
      Matrix.of (fun σ τ : Fin L → Fin D =>
        if σ = τ then (((Finset.univ.filter (fun x : Fin L => σ x ≠ ⟨0, hD⟩)).card : ℝ) : ℂ)
        else 0) := by
    ext σ τ; unfold ringDefectOp; simp only [Matrix.of_apply]; split_ifs <;> simp
  rw [this]
  exact diag_real_nonneg_posSemidef _ (fun _ => Nat.cast_nonneg _)

private theorem ringNonVacOp_posSemidef {D L : ℕ} (hD : 0 < D) :
    (ringNonVacOp hD L).PosSemidef := by
  let d : (Fin L → Fin D) → ℝ := fun σ => if σ ≠ (fun _ => ⟨0, hD⟩) then 1 else 0
  have hd : ∀ σ, 0 ≤ d σ := fun σ => by dsimp only [d]; split_ifs <;> norm_num
  have hEq : ringNonVacOp hD L = Matrix.of (fun σ τ : Fin L → Fin D => if σ = τ then (d σ : ℂ) else 0) := by
    ext σ τ
    dsimp only [ringNonVacOp, Matrix.of_apply, d]
    by_cases h1 : σ = τ
    · subst h1
      by_cases h2 : σ ≠ (fun _ => ⟨0, hD⟩) <;> simp [h2]
    · simp [h1]
  rw [hEq]
  exact diag_real_nonneg_posSemidef d hd

/-- Core window-to-ring operator inequality on concrete `LocalObs D L`:
from the one-sided upper bound `((M : ℂ) • 1 - j).PosSemidef` (the full two-sided norm bound is
available in the certificate application), `j |00⟩ = 0`, and `W_m(j) > g R_m + (k + 2M/m) N_m` on `ran R_m`,
deduce both `G ≥ k N` and `G ≥ g R` on any ring of `L > m + 1` blocks. -/
theorem blockRing_window_bounds {D m L : ℕ} (hD : 0 < D) (hm : 2 ≤ m) (hL : m + 1 < L)
    {j : LocalObs D 2} (hj_herm : j.IsHermitian)
    (hj_col : ∀ σ, j σ (fun _ => ⟨0, hD⟩) = 0) (hj_row : ∀ τ, j (fun _ => ⟨0, hD⟩) τ = 0)
    {M k g : ℝ} (hk : 0 < k) (hg : 0 < g)
    (hM_le : (((M : ℝ) : ℂ) • (1 : LocalObs D 2) - j).PosSemidef)
    (hwin : ∀ (ψ : (Fin m → Fin D) → ℂ), ψ ≠ 0 → ψ (fun _ => ⟨0, hD⟩) = 0 →
      0 < (star ψ ⬝ᵥ ((windowOp hD m hm j - (g : ℂ) • windowNonVacProj hD m -
        ((k + 2 * M / (m : ℝ) : ℝ) : ℂ) • windowDefectOp hD m) *ᵥ ψ)).re) :
    have hL3 : 3 ≤ L := three_le_of_window_ring hm hL
    (blockRingSum hL3 j - (k : ℂ) • ringDefectOp hD L).PosSemidef ∧
    (blockRingSum hL3 j - (g : ℂ) • ringNonVacOp hD L).PosSemidef := by
  intro hL3
  have hL0 : 0 < L := Nat.lt_of_lt_of_le (Nat.succ_pos 2) hL3
  have hmL : m < L := by omega
  have hdiff_psd := windowDiff_posSemidef hD hm hj_herm hj_col g k M hwin
  have hsum_diff_psd :
      (∑ i : Fin L, embedOnRing hL0 i (windowOp hD m hm j - (g : ℂ) • windowNonVacProj hD m -
        ((k + 2 * M / (m : ℝ) : ℝ) : ℂ) • windowDefectOp hD m)).PosSemidef :=
    posSemidef_finset_sum Finset.univ _ (fun i _ => embedOnRing_posSemidef hL0 hmL i hdiff_psd)
  have hl_psd := leftVacuumCompress_le_M_siteDefect hD hj_herm hj_col hj_row hM_le
  have hr_psd := rightVacuumCompress_le_M_siteDefect hD hj_herm hj_col hj_row hM_le
  have hlr_psd : (((2 * M : ℝ) : ℂ) • siteDefectOp hD -
      (leftVacuumCompress hD j + rightVacuumCompress hD j)).PosSemidef := by
    have heq : (((2 * M : ℝ) : ℂ) • siteDefectOp hD -
        (leftVacuumCompress hD j + rightVacuumCompress hD j)) =
        ((M : ℂ) • siteDefectOp hD - leftVacuumCompress hD j) +
        ((M : ℂ) • siteDefectOp hD - rightVacuumCompress hD j) := by
      ext σ τ
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
        Complex.ofReal_mul, Complex.ofReal_ofNat]
      ring
    rw [heq]
    exact hl_psd.add hr_psd
  have hcomp_ge : (((2 * M : ℝ) : ℂ) • ringDefectOp hD L -
      ∑ i : Fin L, (embedOnRing hL0 i (leftVacuumCompress hD j) +
        embedOnRing hL0 i (rightVacuumCompress hD j))).PosSemidef := by
    have heq_sum : (((2 * M : ℝ) : ℂ) • ringDefectOp hD L -
        ∑ i : Fin L, (embedOnRing hL0 i (leftVacuumCompress hD j) +
          embedOnRing hL0 i (rightVacuumCompress hD j))) =
        ∑ i : Fin L, embedOnRing hL0 i (((2 * M : ℝ) : ℂ) • siteDefectOp hD -
          (leftVacuumCompress hD j + rightVacuumCompress hD j)) := by
      rw [← sum_siteDefectOp_eq_ringDefectOp hD hL0, Finset.smul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [embedOnRing_sub, embedOnRing_smul, embedOnRing_add]
    rw [heq_sum]
    exact posSemidef_finset_sum Finset.univ _
      (fun i _ => embedOnRing_posSemidef hL0 (by omega) i hlr_psd)
  have hsum_Rm_ge := sum_windowNonVacProj_ge hD hL0 hmL
  have hsum_Nm := sum_windowDefectOp_eq (m := m) hD hL0
  have hcombined_psd :
      (((m - 1 : ℕ) : ℂ) • blockRingSum hL3 j -
        (((m : ℝ) * g : ℝ) : ℂ) • ringNonVacOp hD L -
        (((m : ℝ) * k : ℝ) : ℂ) • ringDefectOp hD L).PosSemidef := by
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hsum_diff_eq :
        ∑ i : Fin L, embedOnRing hL0 i (windowOp hD m hm j - (g : ℂ) • windowNonVacProj hD m -
          ((k + 2 * M / (m : ℝ) : ℝ) : ℂ) • windowDefectOp hD m) =
        ((m - 1 : ℕ) : ℂ) • blockRingSum hL3 j +
        ∑ i : Fin L, (embedOnRing hL0 i (leftVacuumCompress hD j) +
          embedOnRing hL0 i (rightVacuumCompress hD j)) -
        (g : ℂ) • ∑ i : Fin L, embedOnRing hL0 i (windowNonVacProj hD m) -
        ((k + 2 * M / (m : ℝ) : ℝ) : ℂ) • (((m : ℝ) : ℂ) • ringDefectOp hD L) := by
      simp_rw [embedOnRing_sub, embedOnRing_smul, Finset.sum_sub_distrib, ← Finset.smul_sum]
      rw [ring_window_sum_identity hD hm hL j, hsum_Nm]
    have htotal_eq :
        (((m - 1 : ℕ) : ℂ) • blockRingSum hL3 j -
          (((m : ℝ) * g : ℝ) : ℂ) • ringNonVacOp hD L -
          (((m : ℝ) * k : ℝ) : ℂ) • ringDefectOp hD L) =
        (∑ i : Fin L, embedOnRing hL0 i (windowOp hD m hm j - (g : ℂ) • windowNonVacProj hD m -
          ((k + 2 * M / (m : ℝ) : ℝ) : ℂ) • windowDefectOp hD m)) +
        (((2 * M : ℝ) : ℂ) • ringDefectOp hD L -
          ∑ i : Fin L, (embedOnRing hL0 i (leftVacuumCompress hD j) +
            embedOnRing hL0 i (rightVacuumCompress hD j))) +
        (g : ℂ) •
          (∑ i : Fin L, embedOnRing hL0 i (windowNonVacProj hD m) -
            ((m : ℝ) : ℂ) • ringNonVacOp hD L) := by
      rw [hsum_diff_eq]
      exact matrix_window_total_eq (blockRingSum hL3 j) (ringNonVacOp hD L) (ringDefectOp hD L)
        (∑ i : Fin L, (embedOnRing hL0 i (leftVacuumCompress hD j) +
          embedOnRing hL0 i (rightVacuumCompress hD j)))
        (∑ i : Fin L, embedOnRing hL0 i (windowOp hD m hm j))
        (∑ i : Fin L, embedOnRing hL0 i (windowNonVacProj hD m)) m g k M hm_ne
    rw [htotal_eq]
    exact (hsum_diff_psd.add hcomp_ge).add (posSemidef_smul_ofReal hsum_Rm_ge (le_of_lt hg))
  exact posSemidef_bounds_of_comb (blockRingSum hL3 j) (ringNonVacOp hD L) (ringDefectOp hD L)
    m hm hg hk hcombined_psd (ringNonVacOp_posSemidef hD) (ringDefectOp_posSemidef hD)

/-! ### Part 3: Proposition 5.1 & Theorem 5.2 -/

/-- Proposition 5.1 transfers a finite certificate to a lower bound on periodic ring gaps.
Theorem 4.1 and the equality of the first spacings are hypotheses here, both are proved in other files.
It gives a positive bound above the certificate threshold for all block counts at least two more than the window size. -/
theorem prop_5_1_certificate_to_periodic_spacing_proof (spec : SpinChainSpec)
    (hThm41 :
      ∀ (P : ProductFrameRing), P.SatisfiesBounds → ∀ (h : ℝ), 0 < h → h < P.g →
        P.ε * flowConstC P.M h < min 1 (P.k * (1 - h / P.g)) →
        ∀ s ∈ Set.Icc (0 : ℝ) 1,
          h < P.g * (1 - s * P.ε * flowConstC P.M h / P.k) ∧
          P.g * (1 - s * P.ε * flowConstC P.M h / P.k) ≤ P.gap s ∧
          0 < P.gap s)
    (hCircuitGap :
      ∀ (circ : PeriodicCircuit spec) (L : ℕ) (hL : 3 ≤ L),
        ∃ (hH : (blockRingSum hL (computedEdgeMatrix spec circ)).IsHermitian),
          blockRingGap (block_dim_ge_two spec.hd circ.hb_pos) hL hH =
            ringUntwistedGap spec (circ.b * L)
              (Nat.mul_pos (Nat.lt_of_lt_of_le Nat.zero_lt_one circ.hb_pos)
                (Nat.lt_of_lt_of_le (Nat.succ_pos 2) hL)))
    (h : ℚ) (hcert : HasFiniteCertificate spec h) :
    ∃ b : ℕ, 1 ≤ b ∧ ∃ δ : ℝ, 0 < δ ∧ (h : ℝ) < δ ∧
      ∃ N₀ : ℕ, ∀ (n : ℕ) (hn : 1 ≤ b * n), N₀ ≤ n →
        δ ≤ ringUntwistedGap spec (b * n) hn := by
  rcases hcert with ⟨cert⟩
  let D₀ := (spec.d * spec.d) ^ cert.circ.b
  let hD₀ : 0 < D₀ := block_dim_pos (b := cert.circ.b) spec.hd
  let hD2 : 2 ≤ D₀ := block_dim_ge_two spec.hd cert.circ.hb_pos
  let a := computedEdgeMatrix spec cert.circ
  let j := vacuumFreeEdge hD₀ a
  let Vstar := vacPerturb hD₀ a
  have ha_herm : a.IsHermitian := computedEdgeMatrix_isHermitian spec cert.circ
  have ha_00 : a (fun _ => ⟨0, hD₀⟩) (fun _ => ⟨0, hD₀⟩) = 0 := computedEdgeMatrix_vac_zero spec cert.circ
  have hj_herm : j.IsHermitian := vacuumFreeEdge_isHermitian hD₀ ha_herm
  have hj_col : ∀ σ, j σ (fun _ => ⟨0, hD₀⟩) = 0 := vacuumFreeEdge_col_zero hD₀ ha_00
  have hj_row : ∀ τ, j (fun _ => ⟨0, hD₀⟩) τ = 0 := vacuumFreeEdge_row_zero hD₀ ha_herm ha_00
  have hV_herm : Vstar.IsHermitian := vacPerturb_isHermitian hD₀ a
  have hV_bound := vacPerturb_posSemidef_bounds hD₀ ha_00 (Rat.cast_pos.mpr cert.hε) cert.hz_norm
  have hhR : (0 : ℝ) < (h : ℝ) := Rat.cast_pos.mpr cert.hh
  have hhgR : (h : ℝ) < (cert.g : ℝ) := Rat.cast_lt.mpr cert.hg
  have hgR : (0 : ℝ) < (cert.g : ℝ) := lt_trans hhR hhgR
  have hkR : (0 : ℝ) < (cert.k : ℝ) := Rat.cast_pos.mpr cert.hk
  let δ : ℝ := (cert.g : ℝ) * (1 - (cert.ε : ℝ) * flowConstC (cert.M : ℝ) (h : ℝ) / (cert.k : ℝ))
  have hδ_gt_h : (h : ℝ) < δ := by
    have h2 : (cert.ε : ℝ) * flowConstC (cert.M : ℝ) (h : ℝ) <
        (cert.k : ℝ) * (1 - (h : ℝ) / (cert.g : ℝ)) :=
      lt_of_lt_of_le cert.h_stab (min_le_right _ _)
    have hdiv : (cert.ε : ℝ) * flowConstC (cert.M : ℝ) (h : ℝ) / (cert.k : ℝ) <
        1 - (h : ℝ) / (cert.g : ℝ) := (div_lt_iff₀ hkR).mpr (by linarith)
    have hmul : (cert.g : ℝ) * ((h : ℝ) / (cert.g : ℝ)) < δ :=
      mul_lt_mul_of_pos_left (by linarith) hgR
    rwa [mul_div_cancel₀ _ (ne_of_gt hgR)] at hmul
  have hδ_pos : 0 < δ := lt_trans hhR hδ_gt_h
  have hper : ∀ (L : ℕ) (hL_pos : 1 ≤ cert.circ.b * L), cert.m + 2 ≤ L →
      δ ≤ ringUntwistedGap spec (cert.circ.b * L) hL_pos := by
    intro L hL_pos hLm2
    have hL : cert.m + 1 < L := by omega
    have hL3 : 3 ≤ L := three_le_of_window_ring cert.hm hL
    have hL0 : 0 < L := Nat.lt_of_lt_of_le (Nat.succ_pos 2) hL3
    have hbounds := blockRing_window_bounds hD₀ cert.hm hL hj_herm hj_col hj_row hkR hgR
      cert.hj_norm.1.posSemidef cert.h_window
    let P := cert.toProductFrameRing L hL hj_herm hV_herm hV_bound
    have hPG : P.G = blockRingSum hL3 j := by
      dsimp only [P, WindowCertificate.toProductFrameRing, ProductFrameRing.G, blockRingSum]
      simp only [Complex.ofReal_zero, zero_smul, zero_add]
      refine Finset.sum_congr rfl (fun x _ => embedEdgeGeneral_eq_embedOnRing hL3 x j)
    have hPV : P.V = blockRingSum hL3 Vstar := by
      dsimp only [P, WindowCertificate.toProductFrameRing, ProductFrameRing.V, blockRingSum]
      simp only [Complex.ofReal_zero, zero_smul, zero_add]
      refine Finset.sum_congr rfl (fun x _ => embedEdgeGeneral_eq_embedOnRing hL3 x Vstar)
    have hPH1 : P.H 1 = blockRingSum hL3 a := by
      have h1 : P.H 1 = P.G + (1 : ℂ) • P.V := by unfold ProductFrameRing.H; simp
      rw [h1, hPG, hPV]
      change blockRingSum hL3 j + (1 : ℂ) • blockRingSum hL3 Vstar = blockRingSum hL3 a
      rw [one_smul]
      unfold blockRingSum
      rw [← Finset.sum_add_distrib]
      have hadd : j + Vstar = shiftedEdge hD₀ a := by dsimp only [j, Vstar, vacuumFreeEdge]; abel
      simp_rw [← embedOnRing_add, hadd]
      exact blockRingSum_shiftedEdge hD₀ hL3 a
    have hPdef : P.defectOp = ringDefectOp hD₀ L := by
      rw [← sum_siteDefectOp_eq_ringDefectOp hD₀ hL0]
      dsimp only [P, WindowCertificate.toProductFrameRing, ProductFrameRing.defectOp]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      ext σ τ
      dsimp only [embedOnRing, siteDefectOp]
      have hcond : (∀ y : Fin L, y ≠ x → σ y = τ y) ↔
          (∀ k : Fin L, (∀ j : Fin 1, ringSite L hL0 x j.val ≠ k) → σ k = τ k) := by
        constructor
        · intro h k hk; exact h k (fun hkx => hk 0 (by simp [ringSite_zero, hkx]))
        · intro h y hyx; exact h y (fun j => by fin_cases j; simpa [ringSite_zero] using hyx.symm)
      by_cases h1 : ∀ y : Fin L, y ≠ x → σ y = τ y
      · have h2 := hcond.mp h1
        rw [if_pos h1, if_pos h2]
        have h1eq : ∀ j : Fin 1, j = 0 := fun j => Subsingleton.elim j 0
        have hfeq : ((fun j : Fin 1 => σ (ringSite L hL0 x j.val)) =
            (fun j : Fin 1 => τ (ringSite L hL0 x j.val))) ↔ σ x = τ x := by
          constructor
          · intro h; have := congrFun h 0; simpa [ringSite_zero] using this
          · intro h; funext j; rw [h1eq j]; simpa [ringSite_zero] using h
        have h0eq : σ (ringSite L hL0 x (0 : Fin 1).val) = σ x := by simp [ringSite_zero]
        change (if σ x = τ x then (1 : ℂ) else 0) -
            (if σ x = ⟨0, hD₀⟩ then 1 else 0) * star (if τ x = ⟨0, hD₀⟩ then 1 else 0) =
          if (fun j : Fin 1 => σ (ringSite L hL0 x j.val)) = (fun j : Fin 1 => τ (ringSite L hL0 x j.val)) ∧
              σ (ringSite L hL0 x (0 : Fin 1).val) ≠ ⟨0, hD₀⟩ then 1 else 0
        have hfun : (fun j : Fin 1 => σ (ringSite L hL0 x j.val)) = (fun _ => σ x) := by
          funext j; rw [h1eq j]; simp [ringSite_zero]
        have hfun' : (fun j : Fin 1 => τ (ringSite L hL0 x j.val)) = (fun _ => τ x) := by
          funext j; rw [h1eq j]; simp [ringSite_zero]
        rw [hfun, hfun', h0eq]
        have hconst : ((fun _ : Fin 1 => σ x) = (fun _ : Fin 1 => τ x)) ↔ σ x = τ x :=
          ⟨fun h => congrFun h 0, fun h => by rw [h]⟩
        by_cases hστ : σ x = τ x
        · by_cases hσ0 : σ x = ⟨0, hD₀⟩
          · have hτ0 : τ x = ⟨0, hD₀⟩ := hστ.symm.trans hσ0
            simp [hστ, hτ0]
          · have hτ0 : τ x ≠ ⟨0, hD₀⟩ := fun h => hσ0 (hστ.trans h)
            simp [hστ, hσ0, hτ0]
        · by_cases hσ0 : σ x = ⟨0, hD₀⟩
          · have hτ0 : τ x ≠ ⟨0, hD₀⟩ := fun h => hστ (hσ0.trans h.symm)
            simp [hσ0, hτ0, hτ0.symm, mt hconst.mp hστ]
          · simp [hστ, hσ0, mt hconst.mp hστ]
      · have h2 : ¬ (∀ k : Fin L, (∀ j : Fin 1, ringSite L hL0 x j.val ≠ k) → σ k = τ k) :=
          fun h => h1 (hcond.mpr h)
        rw [if_neg h1, if_neg h2]
    have hom : ∀ ρ : Fin L → Fin D₀, P.omega ρ = if ρ = (fun _ => ⟨0, hD₀⟩) then 1 else 0 := by
      intro ρ
      dsimp only [P, WindowCertificate.toProductFrameRing, ProductFrameRing.omega]
      by_cases hρ : ρ = (fun _ => ⟨0, hD₀⟩)
      · subst hρ; simp
      · rw [if_neg hρ]
        have ⟨x, hx⟩ : ∃ x, ρ x ≠ ⟨0, hD₀⟩ := Function.ne_iff.mp hρ
        exact Finset.prod_eq_zero (Finset.mem_univ x) (by simp [hx])
    have hPnonvac : (1 - P.vacProj) = ringNonVacOp hD₀ L := by
      refine Matrix.ext (fun (σ τ : Fin L → Fin D₀) => ?_)
      change (1 : LocalObs D₀ L) σ τ - P.omega σ * star (P.omega τ) = ringNonVacOp hD₀ L σ τ
      rw [hom σ, hom τ]
      unfold ringNonVacOp
      by_cases hστ : σ = τ
      · subst hστ
        rw [Matrix.one_apply_eq]
        by_cases h0 : σ = (fun _ => ⟨0, hD₀⟩) <;> simp [h0]
      · rw [Matrix.one_apply_ne hστ]
        by_cases h0 : σ = (fun _ => ⟨0, hD₀⟩) <;> by_cases h1 : τ = (fun _ => ⟨0, hD₀⟩)
        · exact absurd (h0.trans h1.symm) hστ
        · simp [h0, h1, hστ]
        · simp [h0, h1, hστ]
        · simp [h0, h1, hστ]
    have hPB : P.SatisfiesBounds := by
      refine ⟨?_, ?_, ?_⟩
      · rw [hPG]
        funext (σ : Fin L → Fin D₀)
        change ∑ τ : Fin L → Fin D₀, blockRingSum hL3 j σ τ * P.omega τ = 0
        simp_rw [hom]
        rw [Finset.sum_eq_single (fun _ => ⟨0, hD₀⟩)]
        · rw [if_pos rfl, mul_one]
          change (∑ x : Fin L, embedOnRing hL0 x j) σ (fun _ => ⟨0, hD₀⟩) = 0
          rw [Matrix.sum_apply]
          refine Finset.sum_eq_zero (fun x _ => ?_)
          dsimp only [embedOnRing]
          split_ifs
          · exact hj_col _
          · rfl
        · intro τ _ hτ; rw [if_neg hτ, mul_zero]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      · rw [hPG, hPdef]; exact hbounds.1
      · rw [hPG, hPnonvac]; exact hbounds.2
    have h41 := hThm41 P hPB (h : ℝ) hhR hhgR cert.h_stab 1 ⟨zero_le_one, le_rfl⟩
    have hδ_le_Pgap : δ ≤ P.gap 1 := by
      simpa [δ, P, WindowCertificate.toProductFrameRing, one_mul] using h41.2.1
    rcases hCircuitGap cert.circ L hL3 with ⟨hH_block, htransfer⟩
    have hgap_eq : P.gap 1 = blockRingGap hD2 hL3 hH_block := by
      unfold ProductFrameRing.gap ProductFrameRing.secondEnergy ProductFrameRing.groundEnergy blockRingGap
      have heig : (P.H_isHermitian 1).eigenvalues₀ = hH_block.eigenvalues₀ := by
        congr 1
      rw [heig]
      rfl
    rw [← htransfer, ← hgap_eq]
    exact hδ_le_Pgap
  exact ⟨cert.circ.b, cert.circ.hb_pos, δ, hδ_pos, hδ_gt_h, cert.m + 2, hper⟩

/-- **Theorem 5.2 (completeness), from the convergence of the gaps and
a family of rounded circuits:**
Given a unique ground state `ω` (`IsGroundState`, `HasUniqueGroundState`), rational `0 < h < bulkGap spec ω`,
positive-gap convergence (`hThm31_pos`, at the untwisted specialization), and a rounded dyadic circuit family
(`htrunc`), constructs a `WindowCertificate spec h` by selecting scalar
slack parameters `(θ, η, k)` and `(s, M, ε, g, t)` and proving all strict matrix inequalities (10)–(11). -/
theorem thm_5_2_certificate_completeness_of_truncated (spec : SpinChainSpec)
    (htrunc :
      ∀ (ω : InfiniteLineState spec.d),
        IsGroundState spec ω → HasUniqueGroundState spec →
        ∀ (g₁ : ℝ), 0 < g₁ → g₁ < bulkGap spec ω →
        (∃ N₀ : ℕ, ∀ (n : ℕ) (hn : 1 ≤ n), N₀ ≤ n → g₁ ≤ ringUntwistedGap spec n hn) →
        ∃ (κ C₁ c₁ C_b C_M : ℝ) (r₀ : ℕ),
          0 < κ ∧ 0 < C₁ ∧ 0 < c₁ ∧ 1 ≤ C_b ∧ 1 ≤ C_M ∧ 2 ≤ r₀ ∧
          ∀ (j : ℕ) (t : ℝ), 0 < t →
            let s := 2 ^ j * max 2 r₀
            let m := s ^ 2
            let L_est := (C_b * (s : ℝ)) * (4 * (m : ℝ) + 10)
            let δ_s := 2 * C₁ * L_est * Real.exp (-c₁ * (s : ℝ))
            ∃ (circ : PeriodicCircuit spec),
              let hD := block_dim_pos (b := circ.b) spec.hd
              let a := computedEdgeMatrix spec circ
              let j_op := vacuumFreeEdge hD a
              let z := residualVacVec hD a
              ((((C_M * (s : ℝ) + t) : ℝ) : ℂ) • (1 : LocalObs ((spec.d * spec.d) ^ circ.b) 2) - j_op).PosSemidef ∧
              ((((C_M * (s : ℝ) + t) : ℝ) : ℂ) • (1 : LocalObs ((spec.d * spec.d) ^ circ.b) 2) + j_op).PosSemidef ∧
              (∑ σ : Fin 2 → Fin ((spec.d * spec.d) ^ circ.b), ‖z σ‖ ^ 2 ≤ (δ_s + t) ^ 2) ∧
              (∀ (θ : ℝ), 0 < θ → θ < 1 →
                ∀ (ψ : (Fin m → Fin ((spec.d * spec.d) ^ circ.b)) → ℂ),
                  ψ (fun _ => ⟨0, hD⟩) = 0 →
                  (((1 - θ) * g₁ - ((m : ℝ) + 2) * δ_s - t) *
                    (star ψ ⬝ᵥ (windowNonVacProj hD m *ᵥ ψ)).re +
                   (θ * κ - t) *
                    (star ψ ⬝ᵥ (windowDefectOp hD m *ᵥ ψ)).re) ≤
                  (star ψ ⬝ᵥ (windowOp hD m (le_trans (le_trans (le_max_left 2 r₀)
                    (Nat.le_mul_of_pos_left (max 2 r₀) (Nat.pow_pos (by norm_num))))
                    (Nat.le_self_pow (Nat.succ_ne_zero 1) s)) j_op *ᵥ ψ)).re))
    (hThm31_pos :
      ∀ (ω : InfiniteLineState spec.d),
        IsGroundState spec ω → HasUniqueGroundState spec → 0 < bulkGap spec ω →
        ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ (n : ℕ) (hn : 1 ≤ n), N₀ ≤ n →
          ∀ g : OnSiteSymmetry spec, |ringGap spec n hn g - bulkGap spec ω| < ε)
    (ω : InfiniteLineState spec.d) (hω : IsGroundState spec ω)
    (huniq : HasUniqueGroundState spec)
    (h : ℚ) (hh : 0 < h) (hgap : (h : ℝ) < bulkGap spec ω) :
    HasFiniteCertificate spec h := by
  have hhR : (0 : ℝ) < (h : ℝ) := Rat.cast_pos.mpr hh
  have hγ_pos : 0 < bulkGap spec ω := lt_trans hhR hgap
  rcases exists_rat_btwn hgap with ⟨g, hhgR, hggap⟩
  have hhg : h < g := by exact_mod_cast hhgR
  have hgR : (0 : ℝ) < (g : ℝ) := lt_trans hhR hhgR
  rcases exists_rat_btwn hggap with ⟨g₁, hgg₁R, hg₁gap⟩
  have hg₁R : (0 : ℝ) < (g₁ : ℝ) := lt_trans hgR hgg₁R
  have hper : ∃ N₀ : ℕ, ∀ (n : ℕ) (hn : 1 ≤ n), N₀ ≤ n → (g₁ : ℝ) ≤ ringUntwistedGap spec n hn := by
    rcases hThm31_pos ω hω huniq hγ_pos (bulkGap spec ω - (g₁ : ℝ)) (by linarith) with ⟨N₀, hN₀⟩
    refine ⟨N₀, fun n hn hge => ?_⟩
    have hclose := hN₀ n hn hge (OnSiteSymmetry.one spec)
    rw [abs_lt] at hclose
    unfold ringUntwistedGap
    linarith
  rcases htrunc ω hω huniq (g₁ : ℝ) hg₁R hg₁gap hper with
    ⟨κ, C₁, c₁, C_b, C_M, r₀, hκ, hC₁, hc₁, hCb, hCM, hr₀, hcirc⟩
  -- Scalar slack selection for the supplied window inequality: pick `θ = (g₁ - g) / (2 * g₁) ∈ (0, 1)`.
  let θ : ℝ := ((g₁ : ℝ) - (g : ℝ)) / (2 * (g₁ : ℝ))
  let η : ℝ := ((g₁ : ℝ) - (g : ℝ)) / 2
  have hη_pos : 0 < η := by dsimp only [η]; linarith
  have hθ_pos : 0 < θ := by dsimp only [θ]; positivity
  have hθ_lt1 : θ < 1 := by
    dsimp only [θ]
    rw [div_lt_one (by positivity)]
    linarith
  have hbuffer_g : (1 - θ) * (g₁ : ℝ) = (g : ℝ) + η := by
    dsimp only [θ, η]
    field_simp [ne_of_gt hg₁R]
    ring
  -- Choose rational `k` with `0 < k < θ * κ / 3`, so `3 * k < θ * κ`.
  rcases exists_rat_btwn (show (0 : ℝ) < θ * κ / 3 by positivity) with ⟨k, hk_posR, hk_lt⟩
  have hk_pos : 0 < k := by exact_mod_cast hk_posR
  have h3k_lt : 3 * (k : ℝ) < θ * κ := by linarith
  -- Choose `M_of s = (⌈C_M * s⌉₊ + 2 : ℚ)` so `C_M * s + 1 < M_of s ≤ C_M * s + 3`.
  let M_of (s : ℕ) : ℚ := ((Nat.ceil (C_M * (s : ℝ)) + 2 : ℕ) : ℚ)
  let δ_of (s : ℕ) : ℝ :=
    2 * C₁ * (C_b * (s : ℝ) * (4 * ((s ^ 2 : ℕ) : ℝ) + 10)) * Real.exp (-c₁ * (s : ℝ))
  have hM_gt : ∀ s : ℕ, C_M * (s : ℝ) + 1 < (M_of s : ℝ) := by
    intro s
    dsimp only [M_of]
    push_cast
    have hceil : C_M * (s : ℝ) ≤ (Nat.ceil (C_M * (s : ℝ)) : ℝ) := Nat.le_ceil _
    linarith
  have hM_le : ∀ s : ℕ, (M_of s : ℝ) ≤ C_M * (s : ℝ) + 3 := by
    intro s
    dsimp only [M_of]
    push_cast
    have hnonneg : 0 ≤ C_M * (s : ℝ) := by positivity
    have hlt := Nat.ceil_lt_add_one hnonneg
    linarith
  have hM_pos : ∀ s : ℕ, 0 < M_of s := fun s => by
    dsimp only [M_of]; positivity
  -- Asymptotic step 1: `2 * M_of s / s^2 < k` eventually
  have h_2M_ev : ∀ᶠ s : ℕ in atTop, 2 * (M_of s : ℝ) / ((s ^ 2 : ℕ) : ℝ) < (k : ℝ) := by
    have htend : Tendsto (fun s : ℕ => (2 * C_M * (s : ℝ) + 6) / ((s : ℝ) ^ 2)) atTop (nhds 0) := by
      have h1 : Tendsto (fun s : ℕ => 2 * C_M / (s : ℝ)) atTop (nhds 0) := by
        simpa [div_eq_mul_inv] using
          (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul (2 * C_M)
      have h2 : Tendsto (fun s : ℕ => (6 : ℝ) / ((s : ℝ) ^ 2)) atTop (nhds 0) := by
        have hsq : Tendsto (fun s : ℕ => (s : ℝ) ^ 2) atTop atTop :=
          (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop
        simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp hsq).const_mul 6
      have hadd := h1.add h2
      rw [add_zero] at hadd
      refine hadd.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with s hs
      have hs0 : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hs0]
    filter_upwards [eventually_ge_atTop 1, htend.eventually (gt_mem_nhds hk_posR)] with s hs hlt
    have hMle := hM_le s
    have h1 : 2 * (M_of s : ℝ) / ((s ^ 2 : ℕ) : ℝ) ≤ (2 * C_M * (s : ℝ) + 6) / ((s : ℝ) ^ 2) := by
      rw [Nat.cast_pow]
      exact div_le_div_of_nonneg_right (by linarith) (by positivity)
    exact lt_of_le_of_lt h1 hlt
  -- Asymptotic step 2: `s^p * exp(-c₁ * s) → 0`
  have hexp_pow : ∀ p : ℕ, Tendsto (fun s : ℕ => (s : ℝ) ^ p * Real.exp (-c₁ * (s : ℝ))) atTop (nhds 0) := by
    intro p
    have h0 := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero p
    have hcomp : Tendsto (fun s : ℕ => (c₁ * (s : ℝ)) ^ p * Real.exp (-(c₁ * (s : ℝ)))) atTop (nhds 0) :=
      h0.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hc₁)
    have hmul := hcomp.const_mul (c₁ ^ p)⁻¹
    rw [mul_zero] at hmul
    refine hmul.congr (fun s => ?_)
    rw [mul_pow, neg_mul]
    have hcp : c₁ ^ p ≠ 0 := pow_ne_zero p (ne_of_gt hc₁)
    field_simp [hcp]
  -- Asymptotic step 3: `(s^2 + 2) * δ_of s < η / 2` eventually
  have h_eta_ev : ∀ᶠ s : ℕ in atTop, (((s ^ 2 : ℕ) : ℝ) + 2) * δ_of s < η / 2 := by
    have hbound : ∀ s : ℕ, 1 ≤ s →
        (((s ^ 2 : ℕ) : ℝ) + 2) * δ_of s ≤
          (84 * C₁ * C_b) * ((s : ℝ) ^ 5 * Real.exp (-c₁ * (s : ℝ))) := by
      intro s hs
      have hs1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
      have h1 : (((s ^ 2 : ℕ) : ℝ) + 2) ≤ 3 * (s : ℝ) ^ 2 := by rw [Nat.cast_pow]; nlinarith
      have h2 : 4 * ((s ^ 2 : ℕ) : ℝ) + 10 ≤ 14 * (s : ℝ) ^ 2 := by rw [Nat.cast_pow]; nlinarith
      dsimp only [δ_of]
      have hnonneg : 0 ≤ Real.exp (-c₁ * (s : ℝ)) := le_of_lt (Real.exp_pos _)
      have h3 : (((s ^ 2 : ℕ) : ℝ) + 2) * (2 * C₁ * (C_b * (s : ℝ) * (4 * ((s ^ 2 : ℕ) : ℝ) + 10))) ≤
          (84 * C₁ * C_b) * (s : ℝ) ^ 5 := by
        have hmul : (((s ^ 2 : ℕ) : ℝ) + 2) * (4 * ((s ^ 2 : ℕ) : ℝ) + 10) ≤
            (3 * (s : ℝ) ^ 2) * (14 * (s : ℝ) ^ 2) :=
          mul_le_mul h1 h2 (by positivity) (by positivity)
        have hmul2 := mul_le_mul_of_nonneg_left hmul (show 0 ≤ 2 * C₁ * C_b * (s : ℝ) by positivity)
        linarith [show 2 * C₁ * C_b * (s : ℝ) * (3 * (s : ℝ) ^ 2 * (14 * (s : ℝ) ^ 2)) =
            84 * C₁ * C_b * (s : ℝ) ^ 5 by ring,
          show 2 * C₁ * C_b * (s : ℝ) * ((((s ^ 2 : ℕ) : ℝ) + 2) * (4 * ((s ^ 2 : ℕ) : ℝ) + 10)) =
            (((s ^ 2 : ℕ) : ℝ) + 2) * (2 * C₁ * (C_b * (s : ℝ) * (4 * ((s ^ 2 : ℕ) : ℝ) + 10))) by ring]
      calc (((s ^ 2 : ℕ) : ℝ) + 2) * (2 * C₁ * (C_b * (s : ℝ) * (4 * ((s ^ 2 : ℕ) : ℝ) + 10)) * Real.exp (-c₁ * (s : ℝ)))
          = ((((s ^ 2 : ℕ) : ℝ) + 2) * (2 * C₁ * (C_b * (s : ℝ) * (4 * ((s ^ 2 : ℕ) : ℝ) + 10)))) * Real.exp (-c₁ * (s : ℝ)) := by ring
        _ ≤ ((84 * C₁ * C_b) * (s : ℝ) ^ 5) * Real.exp (-c₁ * (s : ℝ)) :=
            mul_le_mul_of_nonneg_right h3 hnonneg
        _ = (84 * C₁ * C_b) * ((s : ℝ) ^ 5 * Real.exp (-c₁ * (s : ℝ))) := by ring
    have htend : Tendsto (fun s : ℕ => (84 * C₁ * C_b) * ((s : ℝ) ^ 5 * Real.exp (-c₁ * (s : ℝ))))
        atTop (nhds 0) := by
      simpa using (hexp_pow 5).const_mul (84 * C₁ * C_b)
    filter_upwards [eventually_ge_atTop 1, htend.eventually (gt_mem_nhds (by positivity : 0 < η / 2))]
      with s hs hlt
    exact lt_of_le_of_lt (hbound s hs) hlt
  -- Asymptotic step 4: `δ_of s * flowConstC (M_of s) h < min 1 (k * (1 - h / g))` eventually
  have htarget_pos : 0 < min (1 : ℝ) ((k : ℝ) * (1 - (h : ℝ) / (g : ℝ))) := by
    have hdiv : (h : ℝ) / (g : ℝ) < 1 := (div_lt_one hgR).mpr hhgR
    exact lt_min zero_lt_one (mul_pos hk_posR (by linarith))
  have h_stab_ev : ∀ᶠ s : ℕ in atTop,
      δ_of s * flowConstC (M_of s : ℝ) (h : ℝ) <
        min (1 : ℝ) ((k : ℝ) * (1 - (h : ℝ) / (g : ℝ))) := by
    let K : ℝ := (10 : ℝ) ^ 19 * (1 + 24 / (h : ℝ)) * (1 + 1152 * (C_M + 4) / (h : ℝ)) ^ 8 *
      (28 * C₁ * C_b)
    have hbound : ∀ s : ℕ, 1 ≤ s →
        δ_of s * flowConstC (M_of s : ℝ) (h : ℝ) ≤
          K * ((s : ℝ) ^ 11 * Real.exp (-c₁ * (s : ℝ))) := by
      intro s hs
      have hs1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
      have hMle := hM_le s
      have hbase : 1 + 1152 * ((M_of s : ℝ) + 1) / (h : ℝ) ≤
          (1 + 1152 * (C_M + 4) / (h : ℝ)) * (s : ℝ) := by
        have h1 : (M_of s : ℝ) + 1 ≤ (C_M + 4) * (s : ℝ) := by nlinarith
        have h2 : 1152 * ((M_of s : ℝ) + 1) / (h : ℝ) ≤
            (1152 * (C_M + 4) / (h : ℝ)) * (s : ℝ) := by
          rw [div_mul_eq_mul_div]
          exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hhR)
        linarith
      have hC_le : flowConstC (M_of s : ℝ) (h : ℝ) ≤
          (10 : ℝ) ^ 19 * (1 + 24 / (h : ℝ)) * (1 + 1152 * (C_M + 4) / (h : ℝ)) ^ 8 * (s : ℝ) ^ 8 := by
        unfold flowConstC
        have hpow : (1 + 1152 * ((M_of s : ℝ) + 1) / (h : ℝ)) ^ 8 ≤
            ((1 + 1152 * (C_M + 4) / (h : ℝ)) * (s : ℝ)) ^ 8 :=
          pow_le_pow_left₀ (by positivity) hbase 8
        rw [mul_pow] at hpow
        calc (10 : ℝ) ^ 19 * (1 + 24 / (h : ℝ)) * (1 + 1152 * ((M_of s : ℝ) + 1) / (h : ℝ)) ^ 8
            ≤ (10 : ℝ) ^ 19 * (1 + 24 / (h : ℝ)) * ((1 + 1152 * (C_M + 4) / (h : ℝ)) ^ 8 * (s : ℝ) ^ 8) :=
              mul_le_mul_of_nonneg_left hpow (by positivity)
          _ = (10 : ℝ) ^ 19 * (1 + 24 / (h : ℝ)) * (1 + 1152 * (C_M + 4) / (h : ℝ)) ^ 8 * (s : ℝ) ^ 8 := by ring
      have hδ_le : δ_of s ≤ (28 * C₁ * C_b) * (s : ℝ) ^ 3 * Real.exp (-c₁ * (s : ℝ)) := by
        dsimp only [δ_of]
        have h2 : 4 * ((s ^ 2 : ℕ) : ℝ) + 10 ≤ 14 * (s : ℝ) ^ 2 := by rw [Nat.cast_pow]; nlinarith
        have h3 : 2 * C₁ * (C_b * (s : ℝ) * (4 * ((s ^ 2 : ℕ) : ℝ) + 10)) ≤
            28 * C₁ * C_b * (s : ℝ) ^ 3 := by
          have := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 2 * C₁ * C_b * (s : ℝ) by positivity)
          linarith [show 2 * C₁ * C_b * (s : ℝ) * (14 * (s : ℝ) ^ 2) = 28 * C₁ * C_b * (s : ℝ) ^ 3 by ring,
            show 2 * C₁ * C_b * (s : ℝ) * (4 * ((s ^ 2 : ℕ) : ℝ) + 10) =
              2 * C₁ * (C_b * (s : ℝ) * (4 * ((s ^ 2 : ℕ) : ℝ) + 10)) by ring]
        exact mul_le_mul_of_nonneg_right h3 (le_of_lt (Real.exp_pos _))
      have hδ_nonneg : 0 ≤ δ_of s := by dsimp only [δ_of]; positivity
      have hC_nonneg : 0 ≤ flowConstC (M_of s : ℝ) (h : ℝ) :=
        le_of_lt (flowConstC_pos (by positivity) hhR)
      calc δ_of s * flowConstC (M_of s : ℝ) (h : ℝ)
          ≤ ((28 * C₁ * C_b) * (s : ℝ) ^ 3 * Real.exp (-c₁ * (s : ℝ))) *
              ((10 : ℝ) ^ 19 * (1 + 24 / (h : ℝ)) * (1 + 1152 * (C_M + 4) / (h : ℝ)) ^ 8 * (s : ℝ) ^ 8) :=
            mul_le_mul hδ_le hC_le hC_nonneg (by positivity)
        _ = K * ((s : ℝ) ^ 11 * Real.exp (-c₁ * (s : ℝ))) := by dsimp only [K]; ring
    have htend : Tendsto (fun s : ℕ => K * ((s : ℝ) ^ 11 * Real.exp (-c₁ * (s : ℝ))))
        atTop (nhds 0) := by
      simpa using (hexp_pow 11).const_mul K
    filter_upwards [eventually_ge_atTop 1, htend.eventually (gt_mem_nhds htarget_pos)] with s hs hlt
    exact lt_of_le_of_lt (hbound s hs) hlt
  -- Pick one large dyadic scale `s = 2^j * max 2 r₀ ≥ 2`, rational `ε`, and positive rounding tolerance `t`.
  have hall := (eventually_ge_atTop 2).and (h_2M_ev.and (h_eta_ev.and h_stab_ev))
  have hdyad_top : Tendsto (fun j : ℕ => 2 ^ j * max 2 r₀) atTop atTop :=
    tendsto_atTop_mono (fun j => by
      have h2j : j < 2 ^ j := Nat.lt_two_pow_self
      have hm2 : 2 ≤ max 2 r₀ := le_max_left 2 r₀
      nlinarith : ∀ j, j ≤ 2 ^ j * max 2 r₀) tendsto_id
  rcases (hdyad_top.eventually hall).exists with ⟨j_idx, hs2, h2M, heta, hstab⟩
  let s : ℕ := 2 ^ j_idx * max 2 r₀
  have hC_pos : 0 < flowConstC (M_of s : ℝ) (h : ℝ) :=
    flowConstC_pos (by positivity) hhR
  have hδ_pos : 0 < δ_of s := by
    dsimp only [δ_of]
    have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
    positivity
  have hδ_lt_ratio : δ_of s < min (1 : ℝ) ((k : ℝ) * (1 - (h : ℝ) / (g : ℝ))) /
      flowConstC (M_of s : ℝ) (h : ℝ) :=
    (lt_div_iff₀ hC_pos).mpr hstab
  rcases exists_rat_btwn hδ_lt_ratio with ⟨ε, hε_gt, hε_lt⟩
  have hε_posR : (0 : ℝ) < (ε : ℝ) := lt_trans hδ_pos hε_gt
  have hε_pos : 0 < ε := by exact_mod_cast hε_posR
  have hε_stab : (ε : ℝ) * flowConstC (M_of s : ℝ) (h : ℝ) <
      min (1 : ℝ) ((k : ℝ) * (1 - (h : ℝ) / (g : ℝ))) :=
    (lt_div_iff₀ hC_pos).mp hε_lt
  let t : ℝ := min (min (((ε : ℝ) - δ_of s) / 2) (1 / 2)) (min (η / 4) ((k : ℝ) / 2))
  have ht_pos : 0 < t := by
    dsimp only [t]
    exact lt_min (lt_min (by linarith) (by norm_num)) (lt_min (by linarith) (by linarith))
  have ht_ε : δ_of s + t < (ε : ℝ) := by
    have : t ≤ ((ε : ℝ) - δ_of s) / 2 := le_trans (min_le_left _ _) (min_le_left _ _)
    linarith
  have ht_1 : t < 1 := by
    have : t ≤ 1 / 2 := le_trans (min_le_left _ _) (min_le_right _ _)
    linarith
  have ht_η : t < η / 2 := by
    have : t ≤ η / 4 := le_trans (min_le_right _ _) (min_le_left _ _)
    linarith
  have ht_k : t < (k : ℝ) := by
    have : t ≤ (k : ℝ) / 2 := le_trans (min_le_right _ _) (min_le_right _ _)
    linarith
  -- Invoke Li–Zou truncated periodic circuit at dyadic scale `s = 2 ^ j_idx * r₀` and `t`
  rcases hcirc j_idx t ht_pos with ⟨circ, hj_up, hj_lo, hz_le, hwin_raw⟩
  have hm_ge2 : 2 ≤ s ^ 2 := le_trans hs2 (Nat.le_self_pow (Nat.succ_ne_zero 1) s)
  have hgapM : 0 < (M_of s : ℝ) - (C_M * (s : ℝ) + t) := by
    have := hM_gt s
    linarith
  refine ⟨{
    hh := hh
    circ := circ
    m := s ^ 2
    hm := hm_ge2
    M := M_of s
    ε := ε
    k := k
    g := g
    hM := hM_pos s
    hε := hε_pos
    hk := hk_pos
    hg := hhg
    hj_norm := by
      dsimp only
      constructor
      · have heq : (((M_of s : ℝ) : ℂ) • (1 : LocalObs ((spec.d * spec.d) ^ circ.b) 2) -
            vacuumFreeEdge (block_dim_pos (b := circ.b) spec.hd) (computedEdgeMatrix spec circ)) =
            (((M_of s : ℝ) - (C_M * (s : ℝ) + t) : ℝ) : ℂ) • (1 : LocalObs ((spec.d * spec.d) ^ circ.b) 2) +
            ((((C_M * (s : ℝ) + t) : ℝ) : ℂ) • (1 : LocalObs ((spec.d * spec.d) ^ circ.b) 2) -
              vacuumFreeEdge (block_dim_pos (b := circ.b) spec.hd) (computedEdgeMatrix spec circ)) := by
          ext σ τ; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
            Complex.ofReal_sub]; ring
        rw [heq]
        exact posDef_of_posSemidef_add_pos_smul_one hj_up hgapM
      · have heq : (((M_of s : ℝ) : ℂ) • (1 : LocalObs ((spec.d * spec.d) ^ circ.b) 2) +
            vacuumFreeEdge (block_dim_pos (b := circ.b) spec.hd) (computedEdgeMatrix spec circ)) =
            (((M_of s : ℝ) - (C_M * (s : ℝ) + t) : ℝ) : ℂ) • (1 : LocalObs ((spec.d * spec.d) ^ circ.b) 2) +
            ((((C_M * (s : ℝ) + t) : ℝ) : ℂ) • (1 : LocalObs ((spec.d * spec.d) ^ circ.b) 2) +
              vacuumFreeEdge (block_dim_pos (b := circ.b) spec.hd) (computedEdgeMatrix spec circ)) := by
          ext σ τ; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
            Complex.ofReal_sub]; ring
        rw [heq]
        exact posDef_of_posSemidef_add_pos_smul_one hj_lo hgapM
    hz_norm := by
      dsimp only
      have hsq : (δ_of s + t) ^ 2 < (ε : ℝ) ^ 2 :=
        pow_lt_pow_left₀ ht_ε (by positivity) (by norm_num)
      exact lt_of_le_of_lt hz_le hsq
    h_stab := hε_stab
    h_window := by
      dsimp only
      intro ψ hψ_ne hψ0
      have hraw := hwin_raw θ hθ_pos hθ_lt1 ψ hψ0
      -- Compute `⟨ψ, R_m ψ⟩ = ∑ ‖ψ σ‖^2 > 0` and `⟨ψ, N_m ψ⟩ ≥ 0`.
      have hRm_val : (star ψ ⬝ᵥ (windowNonVacProj (block_dim_pos (b := circ.b) spec.hd) (s ^ 2) *ᵥ ψ)).re =
          ∑ σ : Fin (s ^ 2) → Fin ((spec.d * spec.d) ^ circ.b), ‖ψ σ‖ ^ 2 := by
        have hdot : star ψ ⬝ᵥ (windowNonVacProj (block_dim_pos (b := circ.b) spec.hd) (s ^ 2) *ᵥ ψ) =
            ((∑ σ : Fin (s ^ 2) → Fin ((spec.d * spec.d) ^ circ.b), ‖ψ σ‖ ^ 2 : ℝ) : ℂ) := by
          simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Complex.ofReal_sum]
          refine Finset.sum_congr rfl (fun σ _ => ?_)
          by_cases hσ : σ = (fun _ => ⟨0, block_dim_pos (b := circ.b) spec.hd⟩)
          · subst hσ; simp [hψ0]
          · rw [Finset.sum_eq_single σ]
            · dsimp only [windowNonVacProj]
              rw [if_pos ⟨rfl, hσ⟩, one_mul, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow]
            · intro τ _ hτ; simp [windowNonVacProj, Ne.symm hτ]
            · intro hmem; exact absurd (Finset.mem_univ _) hmem
        rw [hdot, Complex.ofReal_re]
      have hRm_pos : 0 < (star ψ ⬝ᵥ (windowNonVacProj (block_dim_pos (b := circ.b) spec.hd) (s ^ 2) *ᵥ ψ)).re := by
        rw [hRm_val]
        have ⟨σ, hσ⟩ : ∃ σ, ψ σ ≠ 0 := Function.ne_iff.mp hψ_ne
        exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨σ, Finset.mem_univ σ, by positivity⟩
      have hNm_nonneg : 0 ≤ (star ψ ⬝ᵥ (windowDefectOp (block_dim_pos (b := circ.b) spec.hd) (s ^ 2) *ᵥ ψ)).re := by
        have hdot : star ψ ⬝ᵥ (windowDefectOp (block_dim_pos (b := circ.b) spec.hd) (s ^ 2) *ᵥ ψ) =
            ((∑ σ : Fin (s ^ 2) → Fin ((spec.d * spec.d) ^ circ.b),
              ((Finset.univ.filter (fun i : Fin (s ^ 2) =>
                σ i ≠ ⟨0, block_dim_pos (b := circ.b) spec.hd⟩)).card : ℝ) * ‖ψ σ‖ ^ 2 : ℝ) : ℂ) := by
          simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Complex.ofReal_sum]
          refine Finset.sum_congr rfl (fun σ _ => ?_)
          rw [Finset.sum_eq_single σ]
          · simp only [windowDefectOp, ↓reduceIte, Complex.ofReal_mul, Complex.ofReal_natCast]
            have h1 : star (ψ σ) * (((Finset.univ.filter (fun i : Fin (s ^ 2) =>
                σ i ≠ ⟨0, block_dim_pos (b := circ.b) spec.hd⟩)).card : ℂ) * ψ σ) =
                ((Finset.univ.filter (fun i : Fin (s ^ 2) =>
                σ i ≠ ⟨0, block_dim_pos (b := circ.b) spec.hd⟩)).card : ℂ) * (star (ψ σ) * ψ σ) := by ring
            rw [h1, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow]
          · intro τ _ hτ; simp [windowDefectOp, Ne.symm hτ]
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
        rw [hdot, Complex.ofReal_re]
        exact Finset.sum_nonneg (fun σ _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
      -- Compare coefficients: `(1-θ) g₁ - (m+2) δ_s - t > g` and `θ κ - t > k + 2 M / m`.
      have hcoef1 : (g : ℝ) < (1 - θ) * (g₁ : ℝ) - (((s ^ 2 : ℕ) : ℝ) + 2) * δ_of s - t := by
        linarith [hbuffer_g, heta, ht_η]
      have hcoef2 : (k : ℝ) + 2 * (M_of s : ℝ) / ((s ^ 2 : ℕ) : ℝ) ≤ θ * κ - t := by
        linarith [h3k_lt, h2M, ht_k]
      have hsplit :
          (star ψ ⬝ᵥ ((windowOp (block_dim_pos (b := circ.b) spec.hd) (s ^ 2) hm_ge2
              (vacuumFreeEdge (block_dim_pos (b := circ.b) spec.hd) (computedEdgeMatrix spec circ)) -
            ((g : ℝ) : ℂ) • windowNonVacProj (block_dim_pos (b := circ.b) spec.hd) (s ^ 2) -
            ((((k : ℝ) + 2 * (M_of s : ℝ) / ((s ^ 2 : ℕ) : ℝ)) : ℝ) : ℂ) •
              windowDefectOp (block_dim_pos (b := circ.b) spec.hd) (s ^ 2)) *ᵥ ψ)).re =
          (star ψ ⬝ᵥ (windowOp (block_dim_pos (b := circ.b) spec.hd) (s ^ 2) hm_ge2
              (vacuumFreeEdge (block_dim_pos (b := circ.b) spec.hd) (computedEdgeMatrix spec circ)) *ᵥ ψ)).re -
          (g : ℝ) * (star ψ ⬝ᵥ (windowNonVacProj (block_dim_pos (b := circ.b) spec.hd) (s ^ 2) *ᵥ ψ)).re -
          ((k : ℝ) + 2 * (M_of s : ℝ) / ((s ^ 2 : ℕ) : ℝ)) *
            (star ψ ⬝ᵥ (windowDefectOp (block_dim_pos (b := circ.b) spec.hd) (s ^ 2) *ᵥ ψ)).re := by
        simp only [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
          Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      rw [hsplit]
      have h1 : (g : ℝ) * (star ψ ⬝ᵥ (windowNonVacProj (block_dim_pos (b := circ.b) spec.hd) (s ^ 2) *ᵥ ψ)).re <
          ((1 - θ) * (g₁ : ℝ) - (((s ^ 2 : ℕ) : ℝ) + 2) * δ_of s - t) *
            (star ψ ⬝ᵥ (windowNonVacProj (block_dim_pos (b := circ.b) spec.hd) (s ^ 2) *ᵥ ψ)).re :=
        mul_lt_mul_of_pos_right hcoef1 hRm_pos
      have h2 : ((k : ℝ) + 2 * (M_of s : ℝ) / ((s ^ 2 : ℕ) : ℝ)) *
            (star ψ ⬝ᵥ (windowDefectOp (block_dim_pos (b := circ.b) spec.hd) (s ^ 2) *ᵥ ψ)).re ≤
          (θ * κ - t) *
            (star ψ ⬝ᵥ (windowDefectOp (block_dim_pos (b := circ.b) spec.hd) (s ^ 2) *ᵥ ψ)).re :=
        mul_le_mul_of_nonneg_right hcoef2 hNm_nonneg
      linarith }⟩

end UniqueGroundState1DSpectralGap
