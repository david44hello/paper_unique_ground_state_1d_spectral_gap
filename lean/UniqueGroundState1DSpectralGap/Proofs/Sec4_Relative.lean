-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import UniqueGroundState1DSpectralGap.Proofs.Sec4_Dyson
public import UniqueGroundState1DSpectralGap.Proofs.Sec4_Flow

@[expose] public section

namespace UniqueGroundState1DSpectralGap

open scoped BigOperators Matrix ComplexOrder Matrix.Norms.L2Operator
open Filter Topology MeasureTheory

/-! ## Section 4 (Part 6): Ground-projection constancy, vacuum telescoping & Theorem 4.1

Completes the proof of **Theorem 4.1**
(`thm_4_1_effective_perturbation_stability_proof`):
1. Reduced resolvent `reducedResolvent hH` on `ran (1 - P_t)` and direct first-order
   perturbation proof of `HasDerivAt (fun t => groundProj (P.H_isHermitian t)) (-(R_t V P_t + P_t V R_t)) t`
   whenever `0 < h` and `h < P.gap t`.
2. `flowUnitary_conj_groundProj_eq_vacProj`: under `P.SatisfiesBounds`, `0 < h`, `s ∈ [0, 1]`,
   and the interval gap hypothesis `hstay : ∀ t ∈ [0, s], h < P.gap t`, combines Eq. (8) with
   Fourier commutation `[F_t(V), P_t] = 0` to prove `HasDerivAt (fun t => U_t P_t U_tᴴ) 0 t` and
   hence `U_t P_t U_tᴴ = P.vacProj` on `[0, s]` (the continuation argument subsequently supplies
   the gap control `hstay`).
3. Single-site and subset vacuum partial expectations `vacOutSite` / `vacOutList` / `vacExpectBall`,
   contraction in `opNorm`, vacuum annihilation, local defect projection bound `Q_X ≤ ∑_{y ∈ X} q_y`,
   and the relative bound `± ∑_x A_x^0 ≤ ε B (2 + 6 ∑' r, (2(r+1)+1)/(r+1)^3) N`.
4. Mean-value integration + `gap_ge_of_unitary_lower_bound` constructing
   `SpectralFlowODEHypothesis P h` given `P.SatisfiesBounds` and `0 < h`
   and closing Theorem 4.1.
-/

/-! ### Part 1: Ground-state projection `P_t`, reduced resolvent `R_t`, and `U_t P_t U_tᴴ = P` -/

/-- Raw spectral-diagonal formula `R = ∑_{k ≠ card - 1} (λ_k - e₀)⁻¹ |v_k⟩⟨v_k|` (zero on the
last sorted index, totalizing `0⁻¹ = 0` when degenerate); `reducedResolvent_props` additionally
assumes `0 < h` and strict positive spacing `h < λ_{n-2} - λ_{n-1}` to establish the reduced-inverse
identity `R * (H - e₀ • 1) = 1 - P₀` on `ran (1 - P₀)`. -/
noncomputable def reducedResolvent {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (hcard : 2 ≤ Fintype.card ι) : Matrix ι ι ℂ :=
  let U : Matrix ι ι ℂ := (hH.eigenvectorUnitary : Matrix ι ι ℂ)
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))
  let k0 : Fin (Fintype.card ι) := ⟨Fintype.card ι - 1, by omega⟩
  let e0 : ℝ := hH.eigenvalues₀ k0
  U * Matrix.diagonal (fun i : ι =>
    if e.symm i = k0 then 0 else ((hH.eigenvalues i - e0 : ℝ) : ℂ)⁻¹) * Uᴴ

theorem groundProj_isHermitian {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (hcard : 1 ≤ Fintype.card ι) :
    (groundProj hH hcard).IsHermitian := by
  ext σ τ
  rw [Matrix.conjTranspose_apply]
  simp only [groundProj, star_mul', star_star, mul_comm]

theorem groundProj_mul_self {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (hcard : 1 ≤ Fintype.card ι) :
    groundProj hH hcard * groundProj hH hcard = groundProj hH hcard := by
  ext σ τ
  simp only [Matrix.mul_apply, groundProj]
  let v0 := sortedEigenvector hH ⟨Fintype.card ι - 1, Nat.sub_lt hcard Nat.zero_lt_one⟩
  have hv1 : ∑ ρ : ι, star (v0 ρ) * v0 ρ = 1 := by
    have h := sortedEigenvector_orthonormal hH
      ⟨Fintype.card ι - 1, Nat.sub_lt hcard Nat.zero_lt_one⟩
      ⟨Fintype.card ι - 1, Nat.sub_lt hcard Nat.zero_lt_one⟩
    simpa [dotProduct, v0] using h
  calc ∑ ρ : ι, (v0 σ * star (v0 ρ)) * (v0 ρ * star (v0 τ))
      = v0 σ * (∑ ρ : ι, star (v0 ρ) * v0 ρ) * star (v0 τ) := by
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl (fun ρ _ => by ring)
    _ = v0 σ * star (v0 τ) := by rw [hv1, mul_one]

theorem groundProj_mul_H {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (hcard : 1 ≤ Fintype.card ι) :
    H * groundProj hH hcard =
      ((hH.eigenvalues₀ ⟨Fintype.card ι - 1, Nat.sub_lt hcard Nat.zero_lt_one⟩ : ℝ) : ℂ) •
        groundProj hH hcard := by
  ext σ τ
  let k0 : Fin (Fintype.card ι) := ⟨Fintype.card ι - 1, Nat.sub_lt hcard Nat.zero_lt_one⟩
  let v0 := sortedEigenvector hH k0
  simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, groundProj]
  have hmv : ∑ ρ : ι, H σ ρ * v0 ρ = (hH.eigenvalues₀ k0 : ℂ) * v0 σ := by
    have h := congrFun (mulVec_sortedEigenvector hH k0) σ
    simpa [Matrix.mulVec, dotProduct, v0] using h
  calc ∑ ρ : ι, H σ ρ * (v0 ρ * star (v0 τ))
      = (∑ ρ : ι, H σ ρ * v0 ρ) * star (v0 τ) := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl (fun ρ _ => by ring)
    _ = ((hH.eigenvalues₀ k0 : ℝ) : ℂ) * (v0 σ * star (v0 τ)) := by rw [hmv]; ring

theorem groundProj_trace {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (hcard : 1 ≤ Fintype.card ι) :
    Matrix.trace (groundProj hH hcard) = 1 := by
  simp only [Matrix.trace, Matrix.diag, groundProj]
  let k0 : Fin (Fintype.card ι) := ⟨Fintype.card ι - 1, Nat.sub_lt hcard Nat.zero_lt_one⟩
  have h := sortedEigenvector_orthonormal hH k0 k0
  simpa [dotProduct, mul_comm] using h

theorem opNorm_groundProj_le_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (hcard : 1 ≤ Fintype.card ι) :
    opNorm (groundProj hH hcard) ≤ 1 := by
  refine opNorm_le_of_bilinear_bound _ zero_le_one (fun u v => ?_)
  let k0 : Fin (Fintype.card ι) := ⟨Fintype.card ι - 1, Nat.sub_lt hcard Nat.zero_lt_one⟩
  let v0 := sortedEigenvector hH k0
  have hv1 : vecNormSq v0 = 1 := vecNormSq_sortedEigenvector hH k0
  have hdot : star u ⬝ᵥ (groundProj hH hcard *ᵥ v) = (star u ⬝ᵥ v0) * (star v0 ⬝ᵥ v) := by
    simp only [dotProduct, Matrix.mulVec, groundProj, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun i _ => by
      dsimp only [v0, k0]; simp only [Pi.star_apply]; ring))
  rw [hdot, norm_mul]
  have h1 := norm_star_dotProduct_le u v0
  have h2 := norm_star_dotProduct_le v0 v
  rw [hv1, Real.sqrt_one, mul_one] at h1
  rw [hv1, Real.sqrt_one, one_mul] at h2
  have hmul := mul_le_mul h1 h2 (norm_nonneg _) (Real.sqrt_nonneg _)
  linarith

theorem reducedResolvent_props {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (hcard : 2 ≤ Fintype.card ι)
    {h : ℝ} (hh : 0 < h)
    (hgap : h < hH.eigenvalues₀ ⟨Fintype.card ι - 2, by omega⟩ -
                hH.eigenvalues₀ ⟨Fintype.card ι - 1, by omega⟩) :
    let hcard1 := le_trans (Nat.succ_le_succ (Nat.zero_le 1)) hcard
    let P0 := groundProj hH hcard1
    let R0 := reducedResolvent hH hcard
    let e0 := hH.eigenvalues₀ ⟨Fintype.card ι - 1, by omega⟩
    R0.IsHermitian ∧
    R0 * P0 = 0 ∧
    P0 * R0 = 0 ∧
    R0 * (H - (e0 : ℂ) • 1) = 1 - P0 ∧
    opNorm R0 ≤ 1 / h := by
  let hcard1 := le_trans (Nat.succ_le_succ (Nat.zero_le 1)) hcard
  let U : Matrix ι ι ℂ := (hH.eigenvectorUnitary : Matrix ι ι ℂ)
  have hU1 : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hH.eigenvectorUnitary.property
  have hU2 : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.property
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))
  let k0 : Fin (Fintype.card ι) := ⟨Fintype.card ι - 1, by omega⟩
  let e0 : ℝ := hH.eigenvalues₀ k0
  let i0 : ι := e k0
  let d : ι → ℂ := fun i => if e.symm i = k0 then 0 else ((hH.eigenvalues i - e0 : ℝ) : ℂ)⁻¹
  have hd_real : ∀ i : ι, star (d i) = d i := by
    intro i; dsimp only [d]; split_ifs <;> simp [Complex.star_def]
  have hP0_eq : groundProj hH hcard1 = U * Matrix.single i0 i0 (1 : ℂ) * Uᴴ := by
    ext σ τ
    simp only [Matrix.mul_apply, Matrix.single_apply, Matrix.conjTranspose_apply, groundProj,
      sortedEigenvector, U, Matrix.IsHermitian.eigenvectorUnitary_apply]
    change (hH.eigenvectorBasis i0).ofLp σ * star ((hH.eigenvectorBasis i0).ofLp τ) = _
    rw [Finset.sum_eq_single i0]
    · rw [Finset.sum_eq_single i0]
      · simp
      · intro j _ hj; simp [hj.symm]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · intro k _ hk
      refine mul_eq_zero_of_left (Finset.sum_eq_zero (fun j _ => by simp [hk.symm])) _
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  have hgap_i : ∀ i : ι, e.symm i ≠ k0 → h < hH.eigenvalues i - e0 := by
    intro i hi
    have hle : e.symm i ≤ ⟨Fintype.card ι - 2, by omega⟩ := by
      change (e.symm i).val ≤ Fintype.card ι - 2
      have hne : (e.symm i).val ≠ Fintype.card ι - 1 := fun hv => hi (Fin.ext hv)
      omega
    have heig := hH.eigenvalues₀_antitone hle
    change h < hH.eigenvalues₀ (e.symm i) - e0
    linarith
  have hR_herm : (reducedResolvent hH hcard).IsHermitian := by
    unfold reducedResolvent
    change (U * Matrix.diagonal d * Uᴴ)ᴴ = U * Matrix.diagonal d * Uᴴ
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.mul_assoc]
    congr 1; congr 1
    ext i j
    simp only [Matrix.conjTranspose_apply, Matrix.diagonal_apply]
    split_ifs with h1 h2 h2
    · subst h1; exact hd_real _
    · exact absurd h1.symm h2
    · exact absurd h2.symm h1
    · exact star_zero ℂ
  have hRP0 : reducedResolvent hH hcard * groundProj hH hcard1 = 0 := by
    change (U * Matrix.diagonal d * Uᴴ) * (groundProj hH hcard1) = 0
    rw [hP0_eq]
    calc U * Matrix.diagonal d * Uᴴ * (U * Matrix.single i0 i0 1 * Uᴴ)
        = U * (Matrix.diagonal d * (Uᴴ * U) * Matrix.single i0 i0 1) * Uᴴ := by
            simp only [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal d * Matrix.single i0 i0 1) * Uᴴ := by rw [hU2, Matrix.mul_one]
      _ = U * 0 * Uᴴ := by
            congr 1; congr 1
            ext a b
            simp only [Matrix.diagonal_mul, Matrix.single_apply, Matrix.zero_apply]
            split_ifs with h
            · rcases h with ⟨rfl, rfl⟩
              simp [d, i0]
            · simp
      _ = 0 := by simp
  have hP0R : groundProj hH hcard1 * reducedResolvent hH hcard = 0 := by
    have h := congrArg Matrix.conjTranspose hRP0
    rwa [Matrix.conjTranspose_mul, (groundProj_isHermitian hH hcard1).eq, hR_herm.eq,
      Matrix.conjTranspose_zero] at h
  have hRHe : reducedResolvent hH hcard * (H - (e0 : ℂ) • 1) = 1 - groundProj hH hcard1 := by
    have hspec : H - (e0 : ℂ) • 1 =
        U * Matrix.diagonal (fun i => ((hH.eigenvalues i - e0 : ℝ) : ℂ)) * Uᴴ := by
      have hst : H = U * Matrix.diagonal (fun i => ((hH.eigenvalues i : ℝ) : ℂ)) * Uᴴ := by
        simpa [U, Unitary.conjStarAlgAut_apply, Function.comp_def, Matrix.star_eq_conjTranspose]
          using hH.spectral_theorem
      have h1 : (e0 : ℂ) • (1 : Matrix ι ι ℂ) = U * Matrix.diagonal (fun _ : ι => (e0 : ℂ)) * Uᴴ := by
        have hdiag : Matrix.diagonal (fun _ : ι => (e0 : ℂ)) = (e0 : ℂ) • (1 : Matrix ι ι ℂ) := by
          ext a b; simp [Matrix.diagonal_apply, Matrix.one_apply]
        rw [hdiag, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hU1]
      conv_lhs => rw [hst, h1]
      rw [← Matrix.sub_mul, ← Matrix.mul_sub]
      congr 1; congr 1
      ext a b
      simp only [Matrix.sub_apply, Matrix.diagonal_apply]
      split_ifs <;> simp
    have h1P : 1 - groundProj hH hcard1 =
        U * Matrix.diagonal (fun i : ι => if e.symm i = k0 then (0 : ℂ) else 1) * Uᴴ := by
      rw [hP0_eq]
      have h1U : (1 : Matrix ι ι ℂ) = U * Matrix.diagonal (fun _ : ι => (1 : ℂ)) * Uᴴ := by
        simp [Matrix.diagonal_one, hU1]
      have hsing : Matrix.single i0 i0 (1 : ℂ) = Matrix.diagonal (fun i : ι => if e.symm i = k0 then (1 : ℂ) else 0) := by
        ext a b
        simp only [Matrix.single_apply, Matrix.diagonal_apply]
        by_cases hab : a = b
        · subst hab
          have heq : i0 = a ↔ e.symm a = k0 := by
            dsimp only [i0]
            exact ⟨fun h => by rw [← h, e.symm_apply_apply], fun h => by rw [← h, e.apply_symm_apply]⟩
          by_cases h : e.symm a = k0
          · simp [heq.mpr h, h]
          · simp [mt heq.mp h, h]
        · have hnot : ¬ (i0 = a ∧ i0 = b) := fun ⟨h1, h2⟩ => hab (h1.symm.trans h2)
          simp [hab, hnot]
      rw [h1U, hsing, ← Matrix.sub_mul, ← Matrix.mul_sub]
      congr 1; congr 1
      ext a b
      simp only [Matrix.sub_apply, Matrix.diagonal_apply]
      by_cases hab : a = b
      · subst hab; by_cases hk : e.symm a = k0 <;> simp [hk]
      · simp [hab]
    change (U * Matrix.diagonal d * Uᴴ) * (H - (e0 : ℂ) • 1) = 1 - groundProj hH hcard1
    rw [hspec, h1P]
    calc U * Matrix.diagonal d * Uᴴ * (U * Matrix.diagonal (fun i => ((hH.eigenvalues i - e0 : ℝ) : ℂ)) * Uᴴ)
        = U * (Matrix.diagonal d * (Uᴴ * U) * Matrix.diagonal (fun i => ((hH.eigenvalues i - e0 : ℝ) : ℂ))) * Uᴴ := by
            simp only [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal d * Matrix.diagonal (fun i => ((hH.eigenvalues i - e0 : ℝ) : ℂ))) * Uᴴ := by
            rw [hU2, Matrix.mul_one]
      _ = _ := by
            congr 1; congr 1
            rw [Matrix.diagonal_mul_diagonal]
            ext a b
            simp only [Matrix.diagonal_apply]
            by_cases hab : a = b
            · subst hab
              simp only [↓reduceIte]
              dsimp only [d]
              by_cases hk : e.symm a = k0
              · simp [hk]
              · simp only [hk, ↓reduceIte]
                have hne : ((hH.eigenvalues a - e0 : ℝ) : ℂ) ≠ 0 :=
                  Complex.ofReal_ne_zero.mpr (ne_of_gt (lt_trans hh (hgap_i a hk)))
                exact inv_mul_cancel₀ hne
            · simp [hab]
  have hR_norm : opNorm (reducedResolvent hH hcard) ≤ 1 / h := by
    change opNorm (U * Matrix.diagonal d * Uᴴ) ≤ 1 / h
    rw [opNorm_conj_unitary hU1 hU2, ← l2_norm_eq_opNorm, Matrix.l2_opNorm_diagonal]
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro i
    dsimp only [d]
    by_cases hk : e.symm i = k0
    · simp [hk]; positivity
    · simp only [hk, ↓reduceIte, norm_inv, Complex.norm_real, Real.norm_eq_abs]
      have hpos : h < hH.eigenvalues i - e0 := hgap_i i hk
      rw [abs_of_pos (lt_trans hh hpos), one_div]
      exact inv_anti₀ hh (le_of_lt hpos)
  exact ⟨hR_herm, hRP0, hP0R, hRHe, hR_norm⟩

/-- **First-order perturbation derivative of the simple ground projection `P_t`:**
given `0 < h` and `t₀` where `h < P.gap t₀`, `t ↦ groundProj (P.H_isHermitian t)` has derivative
`-(R₀ * P.V * P₀ + P₀ * P.V * R₀)`. -/
theorem hasDerivAt_groundProj (P : ProductFrameRing) {h : ℝ} (hh : 0 < h)
    {t₀ : ℝ} (hgap : h < P.gap t₀) :
    let hcard1 := le_trans (Nat.succ_le_succ (Nat.zero_le 1)) P.hCard
    let P_fn : ℝ → Matrix ((x : Fin P.L) → Fin (P.D x)) ((x : Fin P.L) → Fin (P.D x)) ℂ :=
      fun t => groundProj (P.H_isHermitian t) hcard1
    let P0 := P_fn t₀
    let R0 := reducedResolvent (P.H_isHermitian t₀) P.hCard
    HasDerivAt P_fn (-(R0 * P.V * P0 + P0 * P.V * R0)) t₀ := by
  let hcard1 := le_trans (Nat.succ_le_succ (Nat.zero_le 1)) P.hCard
  let P_fn : ℝ → Matrix ((x : Fin P.L) → Fin (P.D x)) ((x : Fin P.L) → Fin (P.D x)) ℂ :=
    fun t => groundProj (P.H_isHermitian t) hcard1
  let P0 := P_fn t₀
  let R0 := reducedResolvent (P.H_isHermitian t₀) P.hCard
  let H0 := P.H t₀
  let e0 := P.groundEnergy t₀
  rcases reducedResolvent_props (P.H_isHermitian t₀) P.hCard hh hgap with
    ⟨hR0_herm, hR0P0, hP0R0, hR0H, hR0_norm⟩
  -- Key algebraic identity for every `t : ℝ`:
  -- `(1 - P0) * P_t = (e_t - e0) • (R0 * (1 - P0) * P_t) - (t - t₀) • (R0 * P.V * P_t)`.
  have hoff_eq : ∀ t : ℝ,
      (1 - P0) * P_fn t =
        ((P.groundEnergy t - e0 : ℝ) : ℂ) • (R0 * ((1 - P0) * P_fn t)) -
        ((t - t₀ : ℝ) : ℂ) • (R0 * P.V * P_fn t) := by
    intro t
    have hHt : P.H t = H0 + ((t - t₀ : ℝ) : ℂ) • P.V := by
      dsimp only [H0]; unfold ProductFrameRing.H; push_cast; rw [sub_smul]; abel
    have hmul : (H0 - (e0 : ℂ) • 1) * P_fn t =
        ((P.groundEnergy t - e0 : ℝ) : ℂ) • P_fn t - ((t - t₀ : ℝ) : ℂ) • (P.V * P_fn t) := by
      have h1 := groundProj_mul_H (P.H_isHermitian t) hcard1
      change P.H t * P_fn t = (P.groundEnergy t : ℂ) • P_fn t at h1
      rw [hHt, Matrix.add_mul, Matrix.smul_mul] at h1
      rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul]
      rw [Complex.ofReal_sub, sub_smul]
      have h2 : H0 * P_fn t = (P.groundEnergy t : ℂ) • P_fn t - ((t - t₀ : ℝ) : ℂ) • (P.V * P_fn t) := by
        calc H0 * P_fn t
            = (H0 * P_fn t + ((t - t₀ : ℝ) : ℂ) • (P.V * P_fn t)) - ((t - t₀ : ℝ) : ℂ) • (P.V * P_fn t) := by abel
          _ = (P.groundEnergy t : ℂ) • P_fn t - ((t - t₀ : ℝ) : ℂ) • (P.V * P_fn t) := by rw [h1]
      rw [h2]; abel
    have hleft := congrArg (fun X => R0 * X) hmul
    change R0 * (H0 - (e0 : ℂ) • 1) = 1 - P0 at hR0H
    rw [← Matrix.mul_assoc, hR0H, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul] at hleft
    have hR0_1P : R0 * P_fn t = R0 * ((1 - P0) * P_fn t) := by
      rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, ← Matrix.mul_assoc R0 P0, hR0P0,
        Matrix.zero_mul, sub_zero]
    rw [hR0_1P, ← Matrix.mul_assoc R0 P.V (P_fn t)] at hleft
    exact hleft
  -- From `hoff_eq`, for `|t - t₀| * opNorm P.V ≤ h / 2`, we get `opNorm ((1 - P0) * P_t) ≤ (2 * opNorm P.V / h) * |t - t₀|`.
  let M_V : ℝ := opNorm P.V
  have hMV_nn : 0 ≤ M_V := opNorm_nonneg _
  have hoff_lip : ∀ t : ℝ, |t - t₀| * M_V ≤ h / 2 →
      opNorm ((1 - P0) * P_fn t) ≤ (2 * M_V / h) * |t - t₀| := by
    intro t ht
    have he_diff : |P.groundEnergy t - e0| ≤ M_V * |t - t₀| := P.abs_groundEnergy_sub_le t t₀
    have h1 := congrArg opNorm (hoff_eq t)
    have htri : opNorm ((1 - P0) * P_fn t) ≤
        |P.groundEnergy t - e0| * opNorm R0 * opNorm ((1 - P0) * P_fn t) +
        |t - t₀| * opNorm R0 * M_V * opNorm (P_fn t) := by
      conv_lhs => rw [h1]
      refine le_trans (opNorm_sub_le _ _) (add_le_add ?_ ?_)
      · rw [opNorm_smul, Complex.norm_real, Real.norm_eq_abs]
        calc |P.groundEnergy t - e0| * opNorm (R0 * ((1 - P0) * P_fn t))
            ≤ |P.groundEnergy t - e0| * (opNorm R0 * opNorm ((1 - P0) * P_fn t)) :=
              mul_le_mul_of_nonneg_left (opNorm_mul_le _ _) (abs_nonneg _)
          _ = _ := by ring
      · rw [opNorm_smul, Complex.norm_real, Real.norm_eq_abs]
        calc |t - t₀| * opNorm (R0 * P.V * P_fn t)
            ≤ |t - t₀| * (opNorm (R0 * P.V) * opNorm (P_fn t)) :=
              mul_le_mul_of_nonneg_left (opNorm_mul_le _ _) (abs_nonneg _)
          _ ≤ |t - t₀| * ((opNorm R0 * M_V) * opNorm (P_fn t)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (opNorm_mul_le R0 P.V) (opNorm_nonneg _)) (abs_nonneg _)
          _ = _ := by ring
    have hc1 : |P.groundEnergy t - e0| * opNorm R0 ≤ 1 / 2 := by
      have hmul : |P.groundEnergy t - e0| * opNorm R0 ≤ (M_V * |t - t₀|) * (1 / h) :=
        mul_le_mul he_diff hR0_norm (opNorm_nonneg _) (mul_nonneg hMV_nn (abs_nonneg _))
      have hdiv : (M_V * |t - t₀|) * (1 / h) ≤ 1 / 2 := by
        rw [mul_one_div, div_le_iff₀ hh]; linarith
      linarith
    have hc2 : |t - t₀| * opNorm R0 * M_V * opNorm (P_fn t) ≤ (M_V / h) * |t - t₀| := by
      have hP1 : opNorm (P_fn t) ≤ 1 := opNorm_groundProj_le_one (P.H_isHermitian t) hcard1
      have h1' : |t - t₀| * opNorm R0 * M_V ≤ |t - t₀| * (1 / h) * M_V := by
        have := mul_le_mul_of_nonneg_left hR0_norm (abs_nonneg (t - t₀))
        exact mul_le_mul_of_nonneg_right this hMV_nn
      have h2' : |t - t₀| * opNorm R0 * M_V * opNorm (P_fn t) ≤ |t - t₀| * opNorm R0 * M_V * 1 :=
        mul_le_mul_of_nonneg_left hP1 (mul_nonneg (mul_nonneg (abs_nonneg _) (opNorm_nonneg _)) hMV_nn)
      have heq : |t - t₀| * (1 / h) * M_V = (M_V / h) * |t - t₀| := by ring
      linarith
    have hhalf : (1 / 2 : ℝ) * opNorm ((1 - P0) * P_fn t) ≤ (M_V / h) * |t - t₀| := by
      have hmul := mul_le_mul_of_nonneg_right hc1 (opNorm_nonneg ((1 - P0) * P_fn t))
      linarith
    have hring : 2 * ((M_V / h) * |t - t₀|) = (2 * M_V / h) * |t - t₀| := by ring
    linarith
  -- `P_t - P0 = (1 - P0) * P_t + ((1 - P0) * P_t)ᴴ - (1 - P0) * P_t * (1 - P0) - P0 * (1 - P_t) * P0`
  -- and `P0 * (1 - P_t) * P0` has norm `= ‖(1 - P0) * v_t‖^2 ≤ opNorm ((1 - P0) * P_t)^2`
  have hP0_diag_bound : ∀ t : ℝ,
      opNorm (P0 * (1 - P_fn t) * P0) ≤ opNorm ((1 - P0) * P_fn t) ^ 2 := by
    intro t
    -- Both `P0` and `P_t` are rank-1 projections `|v0⟩⟨v0|` and `|vt⟩⟨vt|`.
    let k0 : Fin (Fintype.card ((x : Fin P.L) → Fin (P.D x))) := ⟨_, card_sites_sub_one_lt P.hCard⟩
    let v0 := sortedEigenvector (P.H_isHermitian t₀) k0
    let vt := sortedEigenvector (P.H_isHermitian t) k0
    have hv0_1 : vecNormSq v0 = 1 := vecNormSq_sortedEigenvector _ _
    have hvt_1 : vecNormSq vt = 1 := vecNormSq_sortedEigenvector _ _
    let c : ℂ := star v0 ⬝ᵥ vt
    -- `P0 * (1 - P_t) * P0 = (1 - |c|^2) • P0`, and `vecNormSq ((1 - P0) *ᵥ vt) = 1 - |c|^2`
    have hdiag_eq : P0 * (1 - P_fn t) * P0 = ((1 - ‖c‖ ^ 2 : ℝ) : ℂ) • P0 := by
      have hP0_Pt_P0 : P0 * P_fn t * P0 = ((‖c‖ ^ 2 : ℝ) : ℂ) • P0 := by
        ext σ τ
        rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul]
        have hsum1 : ∀ ρ, (P0 * P_fn t) σ ρ = v0 σ * c * star (vt ρ) := by
          intro ρ
          rw [Matrix.mul_apply]
          dsimp only [P0, P_fn, groundProj, c, dotProduct, v0, vt, k0]
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl (fun η _ => by simp only [Pi.star_apply]; ring)
        simp_rw [hsum1]
        change ∑ ρ, (v0 σ * c * star (vt ρ)) * (v0 ρ * star (v0 τ)) = ((‖c‖ ^ 2 : ℝ) : ℂ) * (v0 σ * star (v0 τ))
        have hstar_c : ∑ ρ, star (vt ρ) * v0 ρ = star c := by
          dsimp only [c, dotProduct]; simp [star_sum, star_mul', mul_comm]
        calc ∑ ρ, (v0 σ * c * star (vt ρ)) * (v0 ρ * star (v0 τ))
            = v0 σ * (c * ∑ ρ, star (vt ρ) * v0 ρ) * star (v0 τ) := by
                rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
                refine Finset.sum_congr rfl (fun ρ _ => by ring)
          _ = ((‖c‖ ^ 2 : ℝ) : ℂ) * (v0 σ * star (v0 τ)) := by
                rw [hstar_c, Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow]; ring
      rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, groundProj_mul_self, hP0_Pt_P0]
      push_cast; rw [sub_smul, one_smul]
    have hnorm_1c : 1 - ‖c‖ ^ 2 = vecNormSq (((1 - P0) * P_fn t) *ᵥ vt) := by
      have hPvt : P_fn t *ᵥ vt = vt := by
        ext σ; simp only [Matrix.mulVec, dotProduct, P_fn, groundProj]
        have h1 : ∑ τ, star (vt τ) * vt τ = 1 := by
          have := sortedEigenvector_orthonormal (P.H_isHermitian t) k0 k0
          simpa [dotProduct, vt] using this
        calc ∑ τ, (vt σ * star (vt τ)) * vt τ
            = vt σ * ∑ τ, star (vt τ) * vt τ := by rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun _ _ => by ring)
          _ = vt σ := by rw [h1, mul_one]
      have hP0vt : P0 *ᵥ vt = c • v0 := by
        ext σ; simp only [Matrix.mulVec, dotProduct, P0, P_fn, groundProj, Pi.smul_apply, smul_eq_mul]
        dsimp only [c, dotProduct, v0, k0]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl (fun τ _ => by simp only [Pi.star_apply]; ring)
      rw [← Matrix.mulVec_mulVec, hPvt, Matrix.sub_mulVec, Matrix.one_mulVec, hP0vt]
      have hdot : star (vt - c • v0) ⬝ᵥ (vt - c • v0) = ((1 - ‖c‖ ^ 2 : ℝ) : ℂ) := by
        rw [star_sub, star_smul, sub_dotProduct, smul_dotProduct, dotProduct_sub, dotProduct_sub,
          dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
          star_dotProduct_self_eq, star_dotProduct_self_eq, hv0_1, hvt_1]
        simp only [Complex.ofReal_one, mul_one]
        have hvt_v0 : star vt ⬝ᵥ v0 = star c := by
          dsimp only [c, dotProduct]; simp [star_sum, star_mul', mul_comm]
        have hvc : star v0 ⬝ᵥ vt = c := rfl
        rw [hvt_v0, hvc, Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow]
        push_cast; ring
      rw [star_dotProduct_self_eq] at hdot
      exact_mod_cast hdot.symm
    have h1c_nn : 0 ≤ 1 - ‖c‖ ^ 2 := by rw [hnorm_1c]; exact vecNormSq_nonneg _
    rw [hdiag_eq, opNorm_smul, Complex.norm_real, Real.norm_of_nonneg h1c_nn]
    have hvec_le : vecNormSq (((1 - P0) * P_fn t) *ᵥ vt) ≤ opNorm ((1 - P0) * P_fn t) ^ 2 := by
      rw [vecNormSq_eq_norm_sq]
      let evt : EuclideanSpace ℂ _ := WithLp.toLp 2 vt
      have hevt1 : ‖evt‖ = 1 := by
        have hsq : ‖evt‖ ^ 2 = 1 := by rw [← vecNormSq_eq_norm_sq]; exact hvt_1
        nlinarith [norm_nonneg evt]
      have hle := ContinuousLinearMap.le_opNorm
        (Matrix.toEuclideanLin ((1 - P0) * P_fn t)).toContinuousLinearMap evt
      rw [hevt1, mul_one] at hle
      exact pow_le_pow_left₀ (norm_nonneg _) hle 2
    calc (1 - ‖c‖ ^ 2) * opNorm P0
        ≤ (1 - ‖c‖ ^ 2) * 1 := mul_le_mul_of_nonneg_left (opNorm_groundProj_le_one _ _) h1c_nn
      _ = 1 - ‖c‖ ^ 2 := mul_one _
      _ ≤ opNorm ((1 - P0) * P_fn t) ^ 2 := by rwa [← hnorm_1c] at hvec_le
  -- Also `opNorm ((1 - P0) * P_fn t * (1 - P0)) ≤ opNorm ((1 - P0) * P_fn t)^2` (since `P_t = P_t * P_tᴴ`).
  have h1P_diag_bound : ∀ t : ℝ,
      opNorm ((1 - P0) * P_fn t * (1 - P0)) ≤ opNorm ((1 - P0) * P_fn t) ^ 2 := by
    intro t
    have hfactor : (1 - P0) * P_fn t * (1 - P0) =
        ((1 - P0) * P_fn t) * ((1 - P0) * P_fn t)ᴴ := by
      rw [Matrix.conjTranspose_mul, (groundProj_isHermitian (P.H_isHermitian t) hcard1).eq,
        Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
        (groundProj_isHermitian (P.H_isHermitian t₀) hcard1).eq]
      calc (1 - P0) * P_fn t * (1 - P0)
          = (1 - P0) * (P_fn t * P_fn t) * (1 - P0) := by rw [groundProj_mul_self]
        _ = (1 - P0) * P_fn t * (P_fn t * (1 - P0)) := by simp only [Matrix.mul_assoc]
    rw [hfactor]
    calc opNorm (((1 - P0) * P_fn t) * ((1 - P0) * P_fn t)ᴴ)
        ≤ opNorm ((1 - P0) * P_fn t) * opNorm ((1 - P0) * P_fn t)ᴴ := opNorm_mul_le _ _
      _ = opNorm ((1 - P0) * P_fn t) ^ 2 := by rw [opNorm_conjTranspose, sq]
  -- Exact decomposition of `P_fn t - P0`:
  have hdecomp : ∀ t : ℝ,
      P_fn t - P0 =
        (1 - P0) * P_fn t + ((1 - P0) * P_fn t)ᴴ -
        (1 - P0) * P_fn t * (1 - P0) - P0 * (1 - P_fn t) * P0 := by
    intro t
    have hadj : ((1 - P0) * P_fn t)ᴴ = P_fn t * (1 - P0) := by
      rw [Matrix.conjTranspose_mul, (groundProj_isHermitian (P.H_isHermitian t) hcard1).eq,
        Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
        (groundProj_isHermitian (P.H_isHermitian t₀) hcard1).eq]
    rw [hadj]
    have hP02 : P0 * P0 = P0 := groundProj_mul_self _ _
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hP02]
    abel
  -- Therefore `opNorm (P_fn t - P0) = O(|t - t₀|)` and `P_fn t - P0 + (t - t₀) • (R0 V P0 + P0 V R0) = O((t - t₀)^2)`
  have hP_lip : ∀ t : ℝ, |t - t₀| * M_V ≤ h / 2 →
      opNorm (P_fn t - P0) ≤ (8 * M_V / h) * |t - t₀| := by
    intro t ht
    have ho := hoff_lip t ht
    have ho_le1 : opNorm ((1 - P0) * P_fn t) ≤ 1 := by
      have : (2 * M_V / h) * |t - t₀| ≤ 1 := by
        have h1 : 2 * M_V * |t - t₀| ≤ h := by linarith
        calc (2 * M_V / h) * |t - t₀| = (2 * M_V * |t - t₀|) / h := by ring
          _ ≤ h / h := div_le_div_of_nonneg_right h1 (le_of_lt hh)
          _ = 1 := div_self (ne_of_gt hh)
      linarith
    have hsq_le : opNorm ((1 - P0) * P_fn t) ^ 2 ≤ opNorm ((1 - P0) * P_fn t) := by
      nlinarith [opNorm_nonneg ((1 - P0) * P_fn t)]
    rw [hdecomp t]
    have h1 := opNorm_sub_le ((1 - P0) * P_fn t + ((1 - P0) * P_fn t)ᴴ - (1 - P0) * P_fn t * (1 - P0))
      (P0 * (1 - P_fn t) * P0)
    have h2 := opNorm_sub_le ((1 - P0) * P_fn t + ((1 - P0) * P_fn t)ᴴ)
      ((1 - P0) * P_fn t * (1 - P0))
    have h3 := opNorm_add_le ((1 - P0) * P_fn t) ((1 - P0) * P_fn t)ᴴ
    rw [opNorm_conjTranspose] at h3
    have h4 := h1P_diag_bound t
    have h5 := hP0_diag_bound t
    have hring : 4 * ((2 * M_V / h) * |t - t₀|) = (8 * M_V / h) * |t - t₀| := by ring
    linarith
  -- Now prove `HasDerivAt P_fn (-(R0 * P.V * P0 + P0 * P.V * R0)) t₀` directly via `hasDerivAt_iff_tendsto`
  rw [hasDerivAt_iff_tendsto]
  rw [Metric.tendsto_nhds]
  intro ε hε
  let C_quad : ℝ := 2 * (M_V / h) * (2 * M_V / h) + 2 * (1 / h) * M_V * (8 * M_V / h) + 2 * (2 * M_V / h) ^ 2
  have hCq_nn : 0 ≤ C_quad := by positivity
  let δ : ℝ := min (h / (2 * (M_V + 1))) (ε / (C_quad + 1))
  have hδ_pos : 0 < δ := lt_min (div_pos hh (by linarith)) (div_pos hε (by linarith))
  refine Metric.eventually_nhds_iff.mpr ⟨δ, hδ_pos, fun t ht => ?_⟩
  rw [Real.dist_eq] at ht
  rw [dist_zero_right, Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (norm_nonneg _)),
    Real.norm_eq_abs, l2_norm_eq_opNorm]
  by_cases hteq : t = t₀
  · subst hteq; simpa using hε
  · have ht_pos : 0 < |t - t₀| := abs_pos.mpr (sub_ne_zero.mpr hteq)
    have ht_small : |t - t₀| * M_V ≤ h / 2 := by
      have hlt1 : |t - t₀| < h / (2 * (M_V + 1)) := lt_of_lt_of_le ht (min_le_left _ _)
      have hmul : |t - t₀| * M_V ≤ |t - t₀| * (M_V + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
      have hlt2 : |t - t₀| * (M_V + 1) < (h / (2 * (M_V + 1))) * (M_V + 1) :=
        mul_lt_mul_of_pos_right hlt1 (by linarith)
      have hsimp : (h / (2 * (M_V + 1))) * (M_V + 1) = h / 2 := by
        field_simp [show (M_V + 1 : ℝ) ≠ 0 by linarith]
      linarith
    have ho := hoff_lip t ht_small
    have hPl := hP_lip t ht_small
    -- Bound `opNorm ((1 - P0) * P_fn t + (t - t₀) • (R0 * P.V * P0))` by `C_half * |t - t₀|^2`.
    have hoff_quad :
        opNorm ((1 - P0) * P_fn t + ((t - t₀ : ℝ) : ℂ) • (R0 * P.V * P0)) ≤
        ((M_V / h) * (2 * M_V / h) + (1 / h) * M_V * (8 * M_V / h)) * |t - t₀| ^ 2 := by
      have hrew : (1 - P0) * P_fn t + ((t - t₀ : ℝ) : ℂ) • (R0 * P.V * P0) =
          ((P.groundEnergy t - e0 : ℝ) : ℂ) • (R0 * ((1 - P0) * P_fn t)) -
          ((t - t₀ : ℝ) : ℂ) • (R0 * P.V * (P_fn t - P0)) := by
        conv_lhs => rw [hoff_eq t]
        rw [Matrix.mul_sub, smul_sub]; abel
      rw [hrew]
      have h1 : opNorm (((P.groundEnergy t - e0 : ℝ) : ℂ) • (R0 * ((1 - P0) * P_fn t))) ≤
          ((M_V / h) * (2 * M_V / h)) * |t - t₀| ^ 2 := by
        rw [opNorm_smul, Complex.norm_real, Real.norm_eq_abs]
        have he := P.abs_groundEnergy_sub_le t t₀
        calc |P.groundEnergy t - e0| * opNorm (R0 * ((1 - P0) * P_fn t))
            ≤ |P.groundEnergy t - e0| * (opNorm R0 * opNorm ((1 - P0) * P_fn t)) :=
              mul_le_mul_of_nonneg_left (opNorm_mul_le _ _) (abs_nonneg _)
          _ ≤ (M_V * |t - t₀|) * ((1 / h) * ((2 * M_V / h) * |t - t₀|)) :=
              mul_le_mul he (mul_le_mul hR0_norm ho (opNorm_nonneg _) (by positivity))
                (mul_nonneg (opNorm_nonneg _) (opNorm_nonneg _)) (mul_nonneg hMV_nn (abs_nonneg _))
          _ = ((M_V / h) * (2 * M_V / h)) * |t - t₀| ^ 2 := by ring
      have h2 : opNorm (((t - t₀ : ℝ) : ℂ) • (R0 * P.V * (P_fn t - P0))) ≤
          ((1 / h) * M_V * (8 * M_V / h)) * |t - t₀| ^ 2 := by
        rw [opNorm_smul, Complex.norm_real, Real.norm_eq_abs]
        calc |t - t₀| * opNorm (R0 * P.V * (P_fn t - P0))
            ≤ |t - t₀| * (opNorm (R0 * P.V) * opNorm (P_fn t - P0)) :=
              mul_le_mul_of_nonneg_left (opNorm_mul_le _ _) (abs_nonneg _)
          _ ≤ |t - t₀| * ((opNorm R0 * M_V) * opNorm (P_fn t - P0)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (opNorm_mul_le R0 P.V) (opNorm_nonneg _)) (abs_nonneg _)
          _ ≤ |t - t₀| * (((1 / h) * M_V) * ((8 * M_V / h) * |t - t₀|)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul (mul_le_mul_of_nonneg_right hR0_norm hMV_nn) hPl (opNorm_nonneg _) (by positivity))
                (abs_nonneg _)
          _ = ((1 / h) * M_V * (8 * M_V / h)) * |t - t₀| ^ 2 := by ring
      exact le_trans (opNorm_sub_le _ _) (by linarith)
    have hV_herm : P.V.IsHermitian := by
      unfold ProductFrameRing.V
      rw [Matrix.IsHermitian, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
        Matrix.conjTranspose_one, Complex.star_def, Complex.conj_ofReal, Matrix.conjTranspose_sum]
      congr 1
      exact Finset.sum_congr rfl (fun x _ => (embedEdgeGeneral_isHermitian _ P.D x (P.hV_herm x)).eq)
    have hrem_eq :
        P_fn t - P0 - (t - t₀) • (-(R0 * P.V * P0 + P0 * P.V * R0)) =
        ((1 - P0) * P_fn t + ((t - t₀ : ℝ) : ℂ) • (R0 * P.V * P0)) +
        ((1 - P0) * P_fn t + ((t - t₀ : ℝ) : ℂ) • (R0 * P.V * P0))ᴴ -
        (1 - P0) * P_fn t * (1 - P0) - P0 * (1 - P_fn t) * P0 := by
      have hreal : (t - t₀) • (-(R0 * P.V * P0 + P0 * P.V * R0)) =
          -((t - t₀ : ℝ) : ℂ) • (R0 * P.V * P0) - ((t - t₀ : ℝ) : ℂ) • (P0 * P.V * R0) := by
        ext a b; simp [Complex.real_smul]; ring
      have hadj : (((t - t₀ : ℝ) : ℂ) • (R0 * P.V * P0))ᴴ = ((t - t₀ : ℝ) : ℂ) • (P0 * P.V * R0) := by
        rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
          (groundProj_isHermitian (P.H_isHermitian t₀) hcard1).eq, hV_herm.eq, hR0_herm.eq,
          Complex.star_def, Complex.conj_ofReal, Matrix.mul_assoc]
      rw [hreal, Matrix.conjTranspose_add, hadj, hdecomp t]
      simp only [neg_smul]
      abel
    rw [hrem_eq]
    have hrem_le :
        opNorm (((1 - P0) * P_fn t + ((t - t₀ : ℝ) : ℂ) • (R0 * P.V * P0)) +
          ((1 - P0) * P_fn t + ((t - t₀ : ℝ) : ℂ) • (R0 * P.V * P0))ᴴ -
          (1 - P0) * P_fn t * (1 - P0) - P0 * (1 - P_fn t) * P0) ≤
        C_quad * |t - t₀| ^ 2 := by
      let A1 := (1 - P0) * P_fn t + ((t - t₀ : ℝ) : ℂ) • (R0 * P.V * P0)
      have h1 := opNorm_sub_le (A1 + A1ᴴ - (1 - P0) * P_fn t * (1 - P0)) (P0 * (1 - P_fn t) * P0)
      have h2 := opNorm_sub_le (A1 + A1ᴴ) ((1 - P0) * P_fn t * (1 - P0))
      have h3 := opNorm_add_le A1 A1ᴴ
      rw [opNorm_conjTranspose] at h3
      have h4 := le_trans (h1P_diag_bound t) (pow_le_pow_left₀ (opNorm_nonneg _) ho 2)
      have h5 := le_trans (hP0_diag_bound t) (pow_le_pow_left₀ (opNorm_nonneg _) ho 2)
      have hsq : ((2 * M_V / h) * |t - t₀|) ^ 2 = (2 * M_V / h) ^ 2 * |t - t₀| ^ 2 := by ring
      rw [hsq] at h4 h5
      dsimp only [C_quad, A1] at h1 h2 h3 ⊢
      linarith
    have hdiv : |t - t₀|⁻¹ * (C_quad * |t - t₀| ^ 2) = C_quad * |t - t₀| := by
      field_simp [ne_of_gt ht_pos]
    have hlt2 : |t - t₀| < ε / (C_quad + 1) := lt_of_lt_of_le ht (min_le_right _ _)
    calc |t - t₀|⁻¹ * opNorm _
        ≤ |t - t₀|⁻¹ * (C_quad * |t - t₀| ^ 2) := mul_le_mul_of_nonneg_left hrem_le (by positivity)
      _ = C_quad * |t - t₀| := hdiv
      _ ≤ (C_quad + 1) * |t - t₀| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
      _ < (C_quad + 1) * (ε / (C_quad + 1)) := mul_lt_mul_of_pos_left hlt2 (by linarith)
      _ = ε := mul_div_cancel₀ _ (by linarith)

/-- **Ground projection constancy:**
given `P.SatisfiesBounds`, `0 < h`, `s ∈ [0, 1]`, and `∀ t ∈ [0, s], h < P.gap t`, for every
`t ∈ [0, s]`: `flowUnitary P h t * groundProj (P.H_isHermitian t) _ * (flowUnitary P h t)ᴴ = P.vacProj`. -/
theorem flowUnitary_conj_groundProj_eq_vacProj (P : ProductFrameRing) (hB : P.SatisfiesBounds)
    {h : ℝ} (hh : 0 < h) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (hstay : ∀ t ∈ Set.Icc (0 : ℝ) s, h < P.gap t) :
    let hcard1 := le_trans (Nat.succ_le_succ (Nat.zero_le 1)) P.hCard
    ∀ t ∈ Set.Icc (0 : ℝ) s,
      flowUnitary P h t * groundProj (P.H_isHermitian t) hcard1 * (flowUnitary P h t)ᴴ = P.vacProj := by
  dsimp only
  let hcard1 := le_trans (Nat.succ_le_succ (Nat.zero_le 1)) P.hCard
  let P_fn : ℝ → Matrix ((x : Fin P.L) → Fin (P.D x)) ((x : Fin P.L) → Fin (P.D x)) ℂ :=
    fun t => groundProj (P.H_isHermitian t) hcard1
  let Q : ℝ → Matrix ((x : Fin P.L) → Fin (P.D x)) ((x : Fin P.L) → Fin (P.D x)) ℂ :=
    fun t => flowUnitary P h t * P_fn t * (flowUnitary P h t)ᴴ
  rcases flowUnitary_props P hh with ⟨hU0, _, hU_deriv, _⟩
  -- Step 1: `Q'(t) = 0` for every `t ∈ [0, s]`.
  have hQ_deriv0 : ∀ t ∈ Set.Icc (0 : ℝ) s, HasDerivAt Q 0 t := by
    intro t ht
    have ht1 : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1, le_trans ht.2 hs.2⟩
    have hgap_t : h < P.gap t := hstay t ht
    let Pt := P_fn t
    let Rt := reducedResolvent (P.H_isHermitian t) P.hCard
    let Dt := filterDerivOp h (P.H_isHermitian t) P.V
    let Ft := filterOp h (P.H_isHermitian t) P.V
    have hDt_herm : Dt.IsHermitian := by
      have h1 := flowGenerator_isHermitian P hh t
      unfold flowGenerator at h1
      rwa [filterDerivOp_clamp01_eq_self P hh ht1] at h1
    rcases reducedResolvent_props (P.H_isHermitian t) P.hCard hh hgap_t with
      ⟨hRt_herm, hRtPt, hPtRt, hRtH, _⟩
    -- From Eq. (8) + `[Ft, Pt] = 0`, prove `Rt * P.V * Pt = I • ((1 - Pt) * Dt * Pt)`.
    have hRVP : Rt * P.V * Pt = Complex.I • ((1 - Pt) * Dt * Pt) := by
      have heq8 := filterOp_eq_add_comm hh (P.H_isHermitian t) P.V
      have hcommF := filterOp_comm_groundProj hh (P.H_isHermitian t) P.hCard hgap_t P.V
      have hRFP : Rt * Ft * Pt = 0 := by
        rw [Matrix.mul_assoc, hcommF, ← Matrix.mul_assoc, hRtPt, Matrix.zero_mul]
      have hHP : P.H t * Pt = (P.groundEnergy t : ℂ) • Pt := groundProj_mul_H (P.H_isHermitian t) hcard1
      have h1 : Rt * P.V * Pt + Complex.I • (Rt * (Dt * P.H t - P.H t * Dt) * Pt) = 0 := by
        have := congrArg (fun X => Rt * X * Pt) heq8
        rw [hRFP] at this
        simpa [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul] using this.symm
      have h2 : Rt * (Dt * P.H t - P.H t * Dt) * Pt = -((1 - Pt) * Dt * Pt) := by
        have hsub : Dt * P.H t * Pt - P.H t * Dt * Pt =
            -((P.H t - (P.groundEnergy t : ℂ) • 1) * Dt * Pt) := by
          rw [Matrix.mul_assoc Dt (P.H t) Pt, hHP, Matrix.mul_smul,
            Matrix.sub_mul, Matrix.sub_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul]
          abel
        change Rt * (P.H t - (P.groundEnergy t : ℂ) • 1) = 1 - Pt at hRtH
        rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc Rt (Dt * P.H t) Pt,
          Matrix.mul_assoc Rt (P.H t * Dt) Pt, ← Matrix.mul_sub, hsub,
          Matrix.mul_neg, ← Matrix.mul_assoc Rt, ← Matrix.mul_assoc Rt, hRtH]
      rw [h2, smul_neg] at h1
      calc Rt * P.V * Pt
          = (Rt * P.V * Pt + -(Complex.I • ((1 - Pt) * Dt * Pt))) + Complex.I • ((1 - Pt) * Dt * Pt) := by abel
        _ = Complex.I • ((1 - Pt) * Dt * Pt) := by rw [h1, zero_add]
    have hV_herm : P.V.IsHermitian := by
      unfold ProductFrameRing.V
      rw [Matrix.IsHermitian, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
        Matrix.conjTranspose_one, Complex.star_def, Complex.conj_ofReal, Matrix.conjTranspose_sum]
      congr 1
      exact Finset.sum_congr rfl (fun x _ => (embedEdgeGeneral_isHermitian _ P.D x (P.hV_herm x)).eq)
    have hPVR : Pt * P.V * Rt = -Complex.I • (Pt * Dt * (1 - Pt)) := by
      have h := congrArg Matrix.conjTranspose hRVP
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_smul,
        Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_sub,
        Matrix.conjTranspose_one, (groundProj_isHermitian (P.H_isHermitian t) hcard1).eq,
        hV_herm.eq, hRt_herm.eq, hDt_herm.eq, ← Matrix.mul_assoc, ← Matrix.mul_assoc] at h
      simpa using h
    have hcancel : Complex.I • (Dt * Pt - Pt * Dt) + (-(Rt * P.V * Pt + Pt * P.V * Rt)) = 0 := by
      rw [hRVP, hPVR]
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
        neg_smul, smul_sub, smul_add]
      abel
    have hdU := hU_deriv t ht1
    have hdP := hasDerivAt_groundProj P hh hgap_t
    have hdU_star : HasDerivAt (fun u => (flowUnitary P h u)ᴴ)
        (-Complex.I • (Dt * (flowUnitary P h t)ᴴ)) t := by
      have hd := hasDerivAt_conjTranspose hdU
      have hsimp : (Complex.I • (flowUnitary P h t * Dt))ᴴ = -Complex.I • (Dt * (flowUnitary P h t)ᴴ) := by
        rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, hDt_herm.eq]; simp
      rwa [hsimp] at hd
    have hdQ := (hdU.fun_mul hdP).fun_mul hdU_star
    have hQ0 :
        ((Complex.I • (flowUnitary P h t * Dt)) * Pt +
          flowUnitary P h t * (-(Rt * P.V * Pt + Pt * P.V * Rt))) * (flowUnitary P h t)ᴴ +
        flowUnitary P h t * Pt * (-Complex.I • (Dt * (flowUnitary P h t)ᴴ)) = 0 := by
      have hfac :
          ((Complex.I • (flowUnitary P h t * Dt)) * Pt +
            flowUnitary P h t * (-(Rt * P.V * Pt + Pt * P.V * Rt))) * (flowUnitary P h t)ᴴ +
          flowUnitary P h t * Pt * (-Complex.I • (Dt * (flowUnitary P h t)ᴴ)) =
          flowUnitary P h t *
            (Complex.I • (Dt * Pt - Pt * Dt) + (-(Rt * P.V * Pt + Pt * P.V * Rt))) *
            (flowUnitary P h t)ᴴ := by
        simp only [Matrix.smul_mul, Matrix.mul_smul, neg_smul, Matrix.neg_mul, Matrix.mul_neg,
          Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub, smul_sub,
          Matrix.mul_assoc]
        abel
      rw [hfac, hcancel, Matrix.mul_zero, Matrix.zero_mul]
    exact hdQ.congr_deriv hQ0
  -- Step 2: `Q 0 = P.vacProj` (since `P.G *ᵥ P.omega = 0` and `P.gap 0 > h > 0`, the ground eigenspace is `ℂ • Ω`).
  have hQ0 : Q 0 = P.vacProj := by
    dsimp only [Q]
    rw [hU0, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
    let k0 : Fin (Fintype.card ((x : Fin P.L) → Fin (P.D x))) := ⟨_, card_sites_sub_one_lt P.hCard⟩
    let v0 := sortedEigenvector (P.H_isHermitian 0) k0
    have hv0_1 : vecNormSq v0 = 1 := vecNormSq_sortedEigenvector _ _
    -- Since `G *ᵥ v0 = 0` and `G ≥ g (1 - |Ω⟩⟨Ω|)` with `g > 0`, `‖v0 - ⟨Ω, v0⟩ Ω‖^2 = 0`, so `v0 = c • Ω` with `|c| = 1`
    have hGv0 : (star v0 ⬝ᵥ (P.G *ᵥ v0)).re = 0 := by
      have hH0 : P.H 0 = P.G := by simp [ProductFrameRing.H]
      have hmv := mulVec_sortedEigenvector (P.H_isHermitian 0) k0
      have he0 : (P.H_isHermitian 0).eigenvalues₀ k0 = 0 := P.groundEnergy_zero hB
      have hGv0_vec : P.G *ᵥ v0 = 0 := by
        calc P.G *ᵥ v0 = P.H 0 *ᵥ sortedEigenvector (P.H_isHermitian 0) k0 := by rw [← hH0]
          _ = ((P.H_isHermitian 0).eigenvalues₀ k0 : ℂ) • sortedEigenvector (P.H_isHermitian 0) k0 := hmv
          _ = 0 := by rw [he0]; simp
      rw [hGv0_vec]; simp
    let c : ℂ := star P.omega ⬝ᵥ v0
    have hnorm_c : ‖c‖ ^ 2 = 1 := by
      have hpsd := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hB.gap_bound).2 v0
      have hre := (Complex.le_def.mp hpsd).1
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec,
        P.vacProj_mulVec, dotProduct_sub, dotProduct_smul, dotProduct_sub, dotProduct_smul,
        smul_eq_mul, smul_eq_mul, star_dotProduct_self_eq, hv0_1] at hre
      have hprod : (star P.omega ⬝ᵥ v0) * (star v0 ⬝ᵥ P.omega) = ((‖c‖ ^ 2 : ℝ) : ℂ) := by
        have hs : star v0 ⬝ᵥ P.omega = star c := by
          dsimp only [c, dotProduct]; simp [star_sum, star_mul', mul_comm]
        change c * (star v0 ⬝ᵥ P.omega) = _
        rw [hs, Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow]
      rw [hprod] at hre
      simp only [Complex.zero_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, mul_zero, sub_zero, hGv0] at hre
      have hle1 : ‖c‖ ^ 2 ≤ 1 := by
        have hcs := norm_star_dotProduct_le P.omega v0
        rw [P.vecNormSq_omega, hv0_1, Real.sqrt_one, mul_one] at hcs
        nlinarith [norm_nonneg c]
      nlinarith [P.hg]
    have hv0_eq : v0 = c • P.omega := by
      have hdiff0 : vecNormSq (v0 - c • P.omega) = 0 := by
        have hdot : star (v0 - c • P.omega) ⬝ᵥ (v0 - c • P.omega) = 0 := by
          rw [star_sub, star_smul, sub_dotProduct, smul_dotProduct, dotProduct_sub, dotProduct_sub,
            dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
            star_dotProduct_self_eq, star_dotProduct_self_eq, hv0_1, P.vecNormSq_omega]
          have hs : star v0 ⬝ᵥ P.omega = star c := by
            dsimp only [c, dotProduct]; simp [star_sum, star_mul', mul_comm]
          have hvc : star P.omega ⬝ᵥ v0 = c := rfl
          simp only [Complex.ofReal_one, mul_one]
          rw [hs, hvc, Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, hnorm_c]
          push_cast; ring
        rw [star_dotProduct_self_eq] at hdot
        exact_mod_cast hdot
      exact sub_eq_zero.mp ((vecNormSq_eq_zero_iff _).mp hdiff0)
    ext σ τ
    simp only [P_fn, groundProj, ProductFrameRing.vacProj]
    change v0 σ * star (v0 τ) = P.omega σ * star (P.omega τ)
    rw [hv0_eq]
    simp only [Pi.smul_apply, smul_eq_mul, star_mul']
    calc (c * P.omega σ) * (star c * star (P.omega τ))
        = (c * star c) * (P.omega σ * star (P.omega τ)) := by ring
      _ = P.omega σ * star (P.omega τ) := by
          rw [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, hnorm_c]; simp
  -- Step 3: MVT on `[0, t]` shows `Q t = Q 0 = P.vacProj`
  intro t ht
  rw [← hQ0]
  have hQ_cont : ContinuousOn Q (Set.Icc 0 t) :=
    fun u hu => (hQ_deriv0 u ⟨hu.1, le_trans hu.2 ht.2⟩).continuousAt.continuousWithinAt
  have hQ_ftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := Q) (f' := fun _ => (0 : Matrix _ _ ℂ)) (a := 0) (b := t)
    (fun u hu => by
      rw [Set.uIcc_of_le ht.1] at hu
      exact hQ_deriv0 u ⟨hu.1, le_trans hu.2 ht.2⟩)
    (intervalIntegrable_const)
  simp only [intervalIntegral.integral_zero] at hQ_ftc
  exact sub_eq_zero.mp hQ_ftc.symm

/-! ### Part 2: Vacuum partial expectation `vacOutSite` / `vacOutList` and defect relative bound -/

private def splitSiteEquiv (P : ProductFrameRing) (y : Fin P.L) :
    ((x : Fin P.L) → Fin (P.D x)) ≃
      ((x : { x : Fin P.L // x ≠ y }) → Fin (P.D x.1)) × Fin (P.D y) where
  toFun σ := (fun x => σ x.1, σ y)
  invFun p x := if hx : x = y then cast (by rw [hx]) p.2 else p.1 ⟨x, hx⟩
  left_inv σ := by
    funext x; dsimp only; split_ifs with hx
    · subst hx; rfl
    · rfl
  right_inv p := by
    rcases p with ⟨r, a⟩
    refine Prod.ext ?_ ?_
    · funext x; simp [x.2]
    · simp

private def splitSubsetEquiv (P : ProductFrameRing) (X : Finset (Fin P.L)) :
    ((y : Fin P.L) → Fin (P.D y)) ≃
      ((y : { y : Fin P.L // y ∉ X }) → Fin (P.D y.1)) ×
        ((y : { y : Fin P.L // y ∈ X }) → Fin (P.D y.1)) where
  toFun η := (fun y => η y.1, fun y => η y.1)
  invFun p y := if hy : y ∈ X then p.2 ⟨y, hy⟩ else p.1 ⟨y, hy⟩
  left_inv η := by
    funext y; dsimp only; split_ifs <;> rfl
  right_inv p := by
    rcases p with ⟨r, s⟩
    refine Prod.ext ?_ ?_
    · funext y; simp [y.2]
    · funext y; simp [y.2]

/-- Single-site vacuum partial expectation `Φ_{yᶜ}(A)` (takes `⟨ω_y, · ω_y⟩` on site `y`
and tensors with identity on site `y`). -/
def vacOutSite (P : ProductFrameRing) (y : Fin P.L)
    (A : Matrix ((x : Fin P.L) → Fin (P.D x)) ((x : Fin P.L) → Fin (P.D x)) ℂ) :
    Matrix ((x : Fin P.L) → Fin (P.D x)) ((x : Fin P.L) → Fin (P.D x)) ℂ :=
  fun σ τ =>
    if σ y = τ y then
      ∑ a : Fin (P.D y), ∑ b : Fin (P.D y),
        star (P.omegaSite y a) * A (Function.update σ y a) (Function.update τ y b) * P.omegaSite y b
    else 0

/-- Iterated vacuum partial expectation over a list of sites `ys`. -/
def vacOutList (P : ProductFrameRing) (ys : List (Fin P.L))
    (A : Matrix ((x : Fin P.L) → Fin (P.D x)) ((x : Fin P.L) → Fin (P.D x)) ℂ) :
    Matrix ((x : Fin P.L) → Fin (P.D x)) ((x : Fin P.L) → Fin (P.D x)) ℂ :=
  ys.foldl (fun acc y => vacOutSite P y acc) A

/-- Vacuum partial expectation outside the closed ball `B_r(x)`. -/
noncomputable def vacExpectBall (P : ProductFrameRing) (x : Fin P.L) (r : ℕ)
    (A : Matrix ((y : Fin P.L) → Fin (P.D y)) ((y : Fin P.L) → Fin (P.D y)) ℂ) :
    Matrix ((y : Fin P.L) → Fin (P.D y)) ((y : Fin P.L) → Fin (P.D y)) ℂ :=
  vacOutList P (Finset.univ \ ringBall P.L x r).toList A

theorem vacOutSite_sub (P : ProductFrameRing) (y : Fin P.L)
    (A B : Matrix ((x : Fin P.L) → Fin (P.D x)) ((x : Fin P.L) → Fin (P.D x)) ℂ) :
    vacOutSite P y (A - B) = vacOutSite P y A - vacOutSite P y B := by
  ext σ τ
  rw [Matrix.sub_apply]
  unfold vacOutSite
  split_ifs
  · simp only [Matrix.sub_apply, mul_sub, sub_mul, Finset.sum_sub_distrib]
  · simp

theorem vacOutList_sub (P : ProductFrameRing) (ys : List (Fin P.L))
    (A B : Matrix ((x : Fin P.L) → Fin (P.D x)) ((x : Fin P.L) → Fin (P.D x)) ℂ) :
    vacOutList P ys (A - B) = vacOutList P ys A - vacOutList P ys B := by
  induction ys generalizing A B with
  | nil => rfl
  | cons y tl ih => simp only [vacOutList, List.foldl_cons, vacOutSite_sub]; exact ih _ _

theorem vacOutSite_isHermitian (P : ProductFrameRing) (y : Fin P.L)
    {A : Matrix ((x : Fin P.L) → Fin (P.D x)) ((x : Fin P.L) → Fin (P.D x)) ℂ} (hA : A.IsHermitian) :
    (vacOutSite P y A).IsHermitian := by
  ext σ τ
  change star (vacOutSite P y A τ σ) = vacOutSite P y A σ τ
  unfold vacOutSite
  split_ifs with h1 h2 h2
  · rw [star_sum]
    simp_rw [star_sum, star_mul', star_star]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
    have hEntry := congrFun (congrFun hA.eq (Function.update σ y a)) (Function.update τ y b)
    simp only [Matrix.conjTranspose_apply] at hEntry
    rw [hEntry]; ring
  · exact absurd h1.symm h2
  · exact absurd h2.symm h1
  · exact star_zero ℂ

theorem vacOutList_isHermitian (P : ProductFrameRing) (ys : List (Fin P.L))
    {A : Matrix ((x : Fin P.L) → Fin (P.D x)) ((x : Fin P.L) → Fin (P.D x)) ℂ} (hA : A.IsHermitian) :
    (vacOutList P ys A).IsHermitian := by
  induction ys generalizing A with
  | nil => exact hA
  | cons y tl ih => exact ih (vacOutSite_isHermitian P y hA)

/-- `vacOutSite P y` is a contraction in operator norm (`opNorm (vacOutSite P y A) ≤ opNorm A`). -/
theorem opNorm_vacOutSite_le (P : ProductFrameRing) (y : Fin P.L)
    (A : Matrix ((x : Fin P.L) → Fin (P.D x)) ((x : Fin P.L) → Fin (P.D x)) ℂ) :
    opNorm (vacOutSite P y A) ≤ opNorm A := by
  refine opNorm_le_of_bilinear_bound _ (opNorm_nonneg A) (fun u v => ?_)
  -- Write `⟨u, vacOutSite y A v⟩ = ∑ c : Fin (P.D y), ⟨u_c, A v_c⟩` where `u_c σ = u (update σ y c) * ω_y (σ y)`.
  let uc : Fin (P.D y) → (((x : Fin P.L) → Fin (P.D x)) → ℂ) :=
    fun c σ => u (Function.update σ y c) * P.omegaSite y (σ y)
  let vc : Fin (P.D y) → (((x : Fin P.L) → Fin (P.D x)) → ℂ) :=
    fun c σ => v (Function.update σ y c) * P.omegaSite y (σ y)
  have hsum_eq : star u ⬝ᵥ (vacOutSite P y A *ᵥ v) =
      ∑ c : Fin (P.D y), star (uc c) ⬝ᵥ (A *ᵥ vc c) := by
    let splitY := splitSiteEquiv P y
    have hupd : ∀ (r : (x : { x : Fin P.L // x ≠ y }) → Fin (P.D x.1)) (a b : Fin (P.D y)),
        Function.update (splitY.symm (r, a)) y b = splitY.symm (r, b) := by
      intro r a b; funext x
      by_cases hx : x = y
      · subst hx; simp [splitY, splitSiteEquiv]
      · simp [splitY, splitSiteEquiv, hx]
    have hLHS : star u ⬝ᵥ (vacOutSite P y A *ᵥ v) =
        ∑ c : Fin (P.D y), ∑ r1 : (x : { x : Fin P.L // x ≠ y }) → Fin (P.D x.1),
        ∑ r2 : (x : { x : Fin P.L // x ≠ y }) → Fin (P.D x.1),
        ∑ a : Fin (P.D y), ∑ b : Fin (P.D y),
          star (u (splitY.symm (r1, c)) * P.omegaSite y a) *
            (A (splitY.symm (r1, a)) (splitY.symm (r2, b)) *
              (v (splitY.symm (r2, c)) * P.omegaSite y b)) := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
      rw [Fintype.sum_equiv splitY _ (fun p =>
        ∑ τ, star (u (splitY.symm p)) * (vacOutSite P y A (splitY.symm p) τ * v τ)) (fun σ => by simp)]
      rw [Fintype.sum_prod_type_right]
      refine Finset.sum_congr rfl (fun c _ => Finset.sum_congr rfl (fun r1 _ => ?_))
      rw [Fintype.sum_equiv splitY _ (fun q =>
        star (u (splitY.symm (r1, c))) * (vacOutSite P y A (splitY.symm (r1, c)) (splitY.symm q) * v (splitY.symm q)))
        (fun τ => by simp)]
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl (fun r2 _ => ?_)
      rw [Finset.sum_eq_single c]
      · unfold vacOutSite
        have hy1 : splitY.symm (r1, c) y = c := by simp [splitY, splitSiteEquiv]
        have hy2 : splitY.symm (r2, c) y = c := by simp [splitY, splitSiteEquiv]
        rw [hy1, hy2, if_pos rfl]
        simp_rw [hupd, Finset.sum_mul, Finset.mul_sum, star_mul']
        refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => by ring))
      · intro c' _ hcc'
        unfold vacOutSite
        have hy1 : splitY.symm (r1, c) y = c := by simp [splitY, splitSiteEquiv]
        have hy2 : splitY.symm (r2, c') y = c' := by simp [splitY, splitSiteEquiv]
        rw [hy1, hy2, if_neg (Ne.symm hcc')]; simp
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    have hRHS : ∑ c : Fin (P.D y), star (uc c) ⬝ᵥ (A *ᵥ vc c) =
        ∑ c : Fin (P.D y), ∑ r1 : (x : { x : Fin P.L // x ≠ y }) → Fin (P.D x.1),
        ∑ r2 : (x : { x : Fin P.L // x ≠ y }) → Fin (P.D x.1),
        ∑ a : Fin (P.D y), ∑ b : Fin (P.D y),
          star (u (splitY.symm (r1, c)) * P.omegaSite y a) *
            (A (splitY.symm (r1, a)) (splitY.symm (r2, b)) *
              (v (splitY.symm (r2, c)) * P.omegaSite y b)) := by
      refine Finset.sum_congr rfl (fun c _ => ?_)
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
      rw [Fintype.sum_equiv splitY _ (fun p =>
        ∑ τ, star (uc c (splitY.symm p)) * (A (splitY.symm p) τ * vc c τ)) (fun σ => by simp)]
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl (fun r1 _ => ?_)
      conv_lhs =>
        arg 2; ext a
        rw [Fintype.sum_equiv splitY _ (fun q =>
          star (uc c (splitY.symm (r1, a))) * (A (splitY.symm (r1, a)) (splitY.symm q) * vc c (splitY.symm q)))
          (fun τ => by simp), Fintype.sum_prod_type]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun r2 _ => Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_)))
      have hy1 : splitY.symm (r1, a) y = a := by simp [splitY, splitSiteEquiv]
      have hy2 : splitY.symm (r2, b) y = b := by simp [splitY, splitSiteEquiv]
      dsimp only [uc, vc]
      rw [hupd, hupd, hy1, hy2]
    rw [hLHS, hRHS]
  have hnorm_u : ∑ c : Fin (P.D y), vecNormSq (uc c) = vecNormSq u := by
    let splitY := splitSiteEquiv P y
    have hupd : ∀ (r : (x : { x : Fin P.L // x ≠ y }) → Fin (P.D x.1)) (a c : Fin (P.D y)),
        Function.update (splitY.symm (r, a)) y c = splitY.symm (r, c) := by
      intro r a c; funext x
      by_cases hx : x = y
      · subst hx; simp [splitY, splitSiteEquiv]
      · simp [splitY, splitSiteEquiv, hx]
    unfold vecNormSq
    calc ∑ c : Fin (P.D y), ∑ σ, ‖uc c σ‖ ^ 2
        = ∑ c : Fin (P.D y), ∑ r, ∑ a : Fin (P.D y), ‖u (splitY.symm (r, c))‖ ^ 2 * ‖P.omegaSite y a‖ ^ 2 := by
            refine Finset.sum_congr rfl (fun c _ => ?_)
            rw [Fintype.sum_equiv splitY _ (fun p => ‖uc c (splitY.symm p)‖ ^ 2) (fun σ => by simp),
              Fintype.sum_prod_type]
            refine Finset.sum_congr rfl (fun r _ => Finset.sum_congr rfl (fun a _ => ?_))
            have hya : splitY.symm (r, a) y = a := by simp [splitY, splitSiteEquiv]
            dsimp only [uc]; rw [hupd, hya, norm_mul, mul_pow]
      _ = ∑ c : Fin (P.D y), ∑ r, ‖u (splitY.symm (r, c))‖ ^ 2 := by
            refine Finset.sum_congr rfl (fun c _ => Finset.sum_congr rfl (fun r _ => ?_))
            rw [← Finset.mul_sum, P.hOmegaUnit y, mul_one]
      _ = ∑ σ, ‖u σ‖ ^ 2 := by
            rw [Fintype.sum_equiv splitY _ (fun p => ‖u (splitY.symm p)‖ ^ 2) (fun σ => by simp),
              Fintype.sum_prod_type_right]
  have hnorm_v : ∑ c : Fin (P.D y), vecNormSq (vc c) = vecNormSq v := by
    let splitY := splitSiteEquiv P y
    have hupd : ∀ (r : (x : { x : Fin P.L // x ≠ y }) → Fin (P.D x.1)) (a c : Fin (P.D y)),
        Function.update (splitY.symm (r, a)) y c = splitY.symm (r, c) := by
      intro r a c; funext x
      by_cases hx : x = y
      · subst hx; simp [splitY, splitSiteEquiv]
      · simp [splitY, splitSiteEquiv, hx]
    unfold vecNormSq
    calc ∑ c : Fin (P.D y), ∑ σ, ‖vc c σ‖ ^ 2
        = ∑ c : Fin (P.D y), ∑ r, ∑ a : Fin (P.D y), ‖v (splitY.symm (r, c))‖ ^ 2 * ‖P.omegaSite y a‖ ^ 2 := by
            refine Finset.sum_congr rfl (fun c _ => ?_)
            rw [Fintype.sum_equiv splitY _ (fun p => ‖vc c (splitY.symm p)‖ ^ 2) (fun σ => by simp),
              Fintype.sum_prod_type]
            refine Finset.sum_congr rfl (fun r _ => Finset.sum_congr rfl (fun a _ => ?_))
            have hya : splitY.symm (r, a) y = a := by simp [splitY, splitSiteEquiv]
            dsimp only [vc]; rw [hupd, hya, norm_mul, mul_pow]
      _ = ∑ c : Fin (P.D y), ∑ r, ‖v (splitY.symm (r, c))‖ ^ 2 := by
            refine Finset.sum_congr rfl (fun c _ => Finset.sum_congr rfl (fun r _ => ?_))
            rw [← Finset.mul_sum, P.hOmegaUnit y, mul_one]
      _ = ∑ σ, ‖v σ‖ ^ 2 := by
            rw [Fintype.sum_equiv splitY _ (fun p => ‖v (splitY.symm p)‖ ^ 2) (fun σ => by simp),
              Fintype.sum_prod_type_right]
  rw [hsum_eq]
  calc ‖∑ c : Fin (P.D y), star (uc c) ⬝ᵥ (A *ᵥ vc c)‖
      ≤ ∑ c : Fin (P.D y), ‖star (uc c) ⬝ᵥ (A *ᵥ vc c)‖ := norm_sum_le _ _
    _ ≤ ∑ c : Fin (P.D y), opNorm A * (Real.sqrt (vecNormSq (uc c)) * Real.sqrt (vecNormSq (vc c))) := by
        refine Finset.sum_le_sum (fun c _ => ?_)
        have h := norm_star_dotProduct_mulVec_le A (uc c) (vc c)
        linarith
    _ = opNorm A * ∑ c : Fin (P.D y), Real.sqrt (vecNormSq (uc c)) * Real.sqrt (vecNormSq (vc c)) :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ opNorm A * (Real.sqrt (∑ c : Fin (P.D y), vecNormSq (uc c)) *
          Real.sqrt (∑ c : Fin (P.D y), vecNormSq (vc c))) := by
        refine mul_le_mul_of_nonneg_left ?_ (opNorm_nonneg A)
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin (P.D y)))
          (fun c => Real.sqrt (vecNormSq (uc c))) (fun c => Real.sqrt (vecNormSq (vc c)))
        simp_rw [Real.sq_sqrt (vecNormSq_nonneg _)] at hcs
        have hnn : 0 ≤ ∑ c : Fin (P.D y), Real.sqrt (vecNormSq (uc c)) * Real.sqrt (vecNormSq (vc c)) :=
          Finset.sum_nonneg (fun _ _ => mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
        rw [← Real.sqrt_mul (Finset.sum_nonneg (fun _ _ => vecNormSq_nonneg _))]
        exact (Real.le_sqrt hnn (mul_nonneg (Finset.sum_nonneg (fun _ _ => vecNormSq_nonneg _))
          (Finset.sum_nonneg (fun _ _ => vecNormSq_nonneg _)))).mpr hcs
    _ = opNorm A * Real.sqrt (vecNormSq u) * Real.sqrt (vecNormSq v) := by
        rw [hnorm_u, hnorm_v]; ring

theorem opNorm_vacOutList_le (P : ProductFrameRing) (ys : List (Fin P.L))
    (A : Matrix ((x : Fin P.L) → Fin (P.D x)) ((x : Fin P.L) → Fin (P.D x)) ℂ) :
    opNorm (vacOutList P ys A) ≤ opNorm A := by
  induction ys generalizing A with
  | nil => exact le_rfl
  | cons y tl ih => exact le_trans (ih _) (opNorm_vacOutSite_le P y A)

theorem isSupportedOn_vacOutSite (P : ProductFrameRing) {X : Finset (Fin P.L)} (y : Fin P.L)
    {A : Matrix ((x : Fin P.L) → Fin (P.D x)) ((x : Fin P.L) → Fin (P.D x)) ℂ}
    (hA : IsSupportedOn P.D X A) :
    IsSupportedOn P.D (X.erase y) (vacOutSite P y A) := by
  constructor
  · intro σ τ ⟨w, hw, hne⟩
    unfold vacOutSite
    by_cases hwy : w = y
    · subst hwy; simp [hne]
    · have hwX : w ∉ X := fun h => hw (Finset.mem_erase.mpr ⟨hwy, h⟩)
      split_ifs with hsy
      · refine Finset.sum_eq_zero (fun a _ => Finset.sum_eq_zero (fun b _ => ?_))
        have h0 : A (Function.update σ y a) (Function.update τ y b) = 0 :=
          hA.1 _ _ ⟨w, hwX, by simp [Function.update_of_ne hwy, hne]⟩
        simp [h0]
      · rfl
  · intro σ τ σ' τ' hZ ho ho'
    have hsy : σ y = τ y := ho y (Finset.notMem_erase y X)
    have hsy' : σ' y = τ' y := ho' y (Finset.notMem_erase y X)
    unfold vacOutSite
    rw [if_pos hsy, if_pos hsy']
    refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
    congr 1; congr 1
    by_cases hyX : y ∈ X
    · refine hA.2 (Function.update σ y a) (Function.update τ y b)
        (Function.update σ' y a) (Function.update τ' y b) ?_ ?_ ?_
      · intro w hw
        by_cases hwy : w = y
        · subst hwy; simp
        · simp only [Function.update_of_ne hwy]
          exact hZ w (Finset.mem_erase.mpr ⟨hwy, hw⟩)
      · intro w hw
        have hwy : w ≠ y := fun h => hw (h ▸ hyX)
        simp only [Function.update_of_ne hwy]
        exact ho w (fun h => hw (Finset.mem_erase.mp h).2)
      · intro w hw
        have hwy : w ≠ y := fun h => hw (h ▸ hyX)
        simp only [Function.update_of_ne hwy]
        exact ho' w (fun h => hw (Finset.mem_erase.mp h).2)
    · by_cases hab : a = b
      · subst hab
        refine hA.2 (Function.update σ y a) (Function.update τ y a)
          (Function.update σ' y a) (Function.update τ' y a) ?_ ?_ ?_
        · intro w hw
          have hwy : w ≠ y := fun h => hyX (h ▸ hw)
          simp only [Function.update_of_ne hwy]
          exact hZ w (Finset.mem_erase.mpr ⟨hwy, hw⟩)
        · intro w hw
          by_cases hwy : w = y
          · subst hwy; simp
          · simp only [Function.update_of_ne hwy]
            exact ho w (fun h => hw (Finset.mem_erase.mp h).2)
        · intro w hw
          by_cases hwy : w = y
          · subst hwy; simp
          · simp only [Function.update_of_ne hwy]
            exact ho' w (fun h => hw (Finset.mem_erase.mp h).2)
      · rw [hA.1 _ _ ⟨y, hyX, by simp [hab]⟩, hA.1 _ _ ⟨y, hyX, by simp [hab]⟩]

theorem isSupportedOn_vacOutList (P : ProductFrameRing) (ys : List (Fin P.L))
    (A : Matrix ((x : Fin P.L) → Fin (P.D x)) ((x : Fin P.L) → Fin (P.D x)) ℂ) :
    IsSupportedOn P.D (Finset.univ \ ys.toFinset) (vacOutList P ys A) := by
  have hgen : ∀ (l : List (Fin P.L)) (X : Finset (Fin P.L))
      (B : Matrix ((x : Fin P.L) → Fin (P.D x)) ((x : Fin P.L) → Fin (P.D x)) ℂ),
      IsSupportedOn P.D X B → IsSupportedOn P.D (X \ l.toFinset) (vacOutList P l B) := by
    intro l
    induction l with
    | nil => intro X B hB; simpa [vacOutList] using hB
    | cons y tl ih =>
      intro X B hB
      have h1 := isSupportedOn_vacOutSite P y hB
      have h2 := ih (X.erase y) (vacOutSite P y B) h1
      have hset : X.erase y \ tl.toFinset = X \ (y :: tl).toFinset := by
        ext w; simp only [Finset.mem_sdiff, Finset.mem_erase, List.toFinset_cons, Finset.mem_insert,
          List.mem_toFinset, not_or]; tauto
      simpa [vacOutList, hset] using h2
  exact hgen ys Finset.univ A (isSupportedOn_univ P.D A)

/-- `vacOutSite P y` fixes any operator supported outside `y`. -/
theorem vacOutSite_eq_self_of_isSupportedOn (P : ProductFrameRing) {X : Finset (Fin P.L)}
    {y : Fin P.L} (hy : y ∉ X)
    {A : Matrix ((x : Fin P.L) → Fin (P.D x)) ((x : Fin P.L) → Fin (P.D x)) ℂ}
    (hA : IsSupportedOn P.D X A) :
    vacOutSite P y A = A := by
  ext σ τ
  unfold vacOutSite
  by_cases hsy : σ y = τ y
  · rw [if_pos hsy]
    have hdiag : ∀ a b : Fin (P.D y),
        A (Function.update σ y a) (Function.update τ y b) = if a = b then A σ τ else 0 := by
      intro a b
      by_cases hab : a = b
      · subst hab; rw [if_pos rfl]
        by_cases hout : ∀ w, w ∉ X → σ w = τ w
        · exact hA.2 _ _ σ τ
            (fun w hw => by
              have hwy : w ≠ y := fun h => hy (h ▸ hw)
              simp [Function.update_of_ne hwy])
            (fun w hw => by
              by_cases hwy : w = y
              · subst hwy; simp
              · simp [Function.update_of_ne hwy, hout w hw])
            hout
        · push Not at hout
          rcases hout with ⟨w, hw, hne⟩
          have hwy : w ≠ y := fun h => hne (h ▸ hsy)
          rw [hA.1 _ _ ⟨w, hw, by simp [Function.update_of_ne hwy, hne]⟩, hA.1 σ τ ⟨w, hw, hne⟩]
      · rw [if_neg hab]
        exact hA.1 _ _ ⟨y, hy, by simp [hab]⟩
    simp_rw [hdiag]
    have h1 : ∑ a : Fin (P.D y), ∑ b : Fin (P.D y),
        star (P.omegaSite y a) * (if a = b then A σ τ else 0) * P.omegaSite y b =
        (∑ a : Fin (P.D y), star (P.omegaSite y a) * P.omegaSite y a) * A σ τ := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      rw [Finset.sum_eq_single a]
      · simp [mul_comm, mul_assoc, mul_left_comm]
      · intro b _ hba; simp [Ne.symm hba]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    have hunit : ∑ a : Fin (P.D y), star (P.omegaSite y a) * P.omegaSite y a = 1 := by
      have h := P.hOmegaUnit y
      have hC : ((∑ a : Fin (P.D y), ‖P.omegaSite y a‖ ^ 2 : ℝ) : ℂ) = 1 := by exact_mod_cast h
      rw [Complex.ofReal_sum] at hC
      rw [← hC]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow]
    rw [h1, hunit, one_mul]
  · rw [if_neg hsy]
    exact (hA.1 σ τ ⟨y, hy, hsy⟩).symm

theorem vacOutList_eq_self_of_isSupportedOn (P : ProductFrameRing) {X : Finset (Fin P.L)}
    {ys : List (Fin P.L)} (hdisj : ∀ y ∈ ys, y ∉ X)
    {A : Matrix ((x : Fin P.L) → Fin (P.D x)) ((x : Fin P.L) → Fin (P.D x)) ℂ}
    (hA : IsSupportedOn P.D X A) :
    vacOutList P ys A = A := by
  induction ys with
  | nil => rfl
  | cons y tl ih =>
    simp only [vacOutList, List.foldl_cons]
    rw [vacOutSite_eq_self_of_isSupportedOn P (hdisj y (List.mem_cons_self)) hA]
    exact ih (fun w hw => hdisj w (List.mem_cons_of_mem y hw))

/-- `vacOutSite` preserves vacuum annihilation `A *ᵥ P.omega = 0`. -/
theorem vacOutSite_mulVec_omega (P : ProductFrameRing) (y : Fin P.L)
    {A : Matrix ((x : Fin P.L) → Fin (P.D x)) ((x : Fin P.L) → Fin (P.D x)) ℂ}
    (hA : A *ᵥ P.omega = 0) :
    vacOutSite P y A *ᵥ P.omega = 0 := by
  ext σ
  simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
  let splitY := splitSiteEquiv P y
  have hupd : ∀ (r : (x : { x : Fin P.L // x ≠ y }) → Fin (P.D x.1)) (a b : Fin (P.D y)),
      Function.update (splitY.symm (r, a)) y b = splitY.symm (r, b) := by
    intro r a b; funext x
    by_cases hx : x = y
    · subst hx; simp [splitY, splitSiteEquiv]
    · simp [splitY, splitSiteEquiv, hx]
  have homega_split : ∀ (r : (x : { x : Fin P.L // x ≠ y }) → Fin (P.D x.1)) (b : Fin (P.D y)),
      P.omega (splitY.symm (r, b)) =
        P.omegaSite y b * ∏ x : Fin P.L, if hx : x = y then 1 else P.omegaSite x (r ⟨x, hx⟩) := by
    intro r b
    unfold ProductFrameRing.omega
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ y)]
    have hy : splitY.symm (r, b) y = b := by simp [splitY, splitSiteEquiv]
    rw [hy]
    congr 1
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ y)]
    simp only [↓reduceDIte, one_mul]
    refine Finset.prod_congr rfl (fun x hx => ?_)
    have hxy : x ≠ y := (Finset.mem_erase.mp hx).1
    simp [splitY, splitSiteEquiv, hxy]
  rw [Fintype.sum_equiv splitY _ (fun p => vacOutSite P y A σ (splitY.symm p) * P.omega (splitY.symm p))
    (fun τ => by simp)]
  rw [Fintype.sum_prod_type]
  have hinner : ∀ r : (x : { x : Fin P.L // x ≠ y }) → Fin (P.D x.1),
      ∑ c : Fin (P.D y), vacOutSite P y A σ (splitY.symm (r, c)) * P.omega (splitY.symm (r, c)) =
      P.omegaSite y (σ y) *
        ∑ a : Fin (P.D y), star (P.omegaSite y a) *
          ∑ b : Fin (P.D y), A (Function.update σ y a) (splitY.symm (r, b)) * P.omega (splitY.symm (r, b)) := by
    intro r
    rw [Finset.sum_eq_single (σ y)]
    · unfold vacOutSite
      have hy : splitY.symm (r, σ y) y = σ y := by simp [splitY, splitSiteEquiv]
      rw [hy, if_pos rfl]
      simp_rw [hupd, homega_split]
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      rw [Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun b _ => by ring)
    · intro c _ hcs
      unfold vacOutSite
      have hy : splitY.symm (r, c) y = c := by simp [splitY, splitSiteEquiv]
      rw [hy, if_neg (Ne.symm hcs), zero_mul]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  simp_rw [hinner]
  rw [← Finset.mul_sum, Finset.sum_comm]
  refine mul_eq_zero_of_right _ (Finset.sum_eq_zero (fun a _ => ?_))
  rw [← Finset.mul_sum]
  refine mul_eq_zero_of_right _ ?_
  have hsum_full :
      ∑ r : (x : { x : Fin P.L // x ≠ y }) → Fin (P.D x.1),
        ∑ b : Fin (P.D y), A (Function.update σ y a) (splitY.symm (r, b)) * P.omega (splitY.symm (r, b)) =
      (A *ᵥ P.omega) (Function.update σ y a) := by
    have h1 := Fintype.sum_equiv splitY (fun τ => A (Function.update σ y a) τ * P.omega τ)
      (fun p => A (Function.update σ y a) (splitY.symm p) * P.omega (splitY.symm p))
      (fun τ => by simp)
    rw [Fintype.sum_prod_type] at h1
    exact h1.symm
  rw [hsum_full, hA]; rfl

theorem vacOutList_mulVec_omega (P : ProductFrameRing) (ys : List (Fin P.L))
    {A : Matrix ((x : Fin P.L) → Fin (P.D x)) ((x : Fin P.L) → Fin (P.D x)) ℂ}
    (hA : A *ᵥ P.omega = 0) :
    vacOutList P ys A *ᵥ P.omega = 0 := by
  induction ys generalizing A with
  | nil => exact hA
  | cons y tl ih => exact ih (vacOutSite_mulVec_omega P y hA)

/-- Single-site defect projection `q_y = 1 - |ω_y⟩⟨ω_y|`. -/
def siteDefectOp (P : ProductFrameRing) (y : Fin P.L) :
    Matrix ((x : Fin P.L) → Fin (P.D x)) ((x : Fin P.L) → Fin (P.D x)) ℂ :=
  fun σ τ =>
    if ∀ z : Fin P.L, z ≠ y → σ z = τ z then
      (if σ y = τ y then (1 : ℂ) else 0) - P.omegaSite y (σ y) * star (P.omegaSite y (τ y))
    else 0

theorem defectOp_eq_sum_siteDefectOp (P : ProductFrameRing) :
    P.defectOp = ∑ y : Fin P.L, siteDefectOp P y := rfl

/-- Local vacuum projection `P_X = ⨂_{y ∈ X} |ω_y⟩⟨ω_y|` on a subset `X ⊆ Fin P.L`. -/
def subsetVacProj (P : ProductFrameRing) (X : Finset (Fin P.L)) :
    Matrix ((x : Fin P.L) → Fin (P.D x)) ((x : Fin P.L) → Fin (P.D x)) ℂ :=
  fun σ τ =>
    if ∀ y : Fin P.L, y ∉ X → σ y = τ y then
      ∏ y ∈ X, (P.omegaSite y (σ y) * star (P.omegaSite y (τ y)))
    else 0

theorem subsetVacProj_isHermitian (P : ProductFrameRing) (X : Finset (Fin P.L)) :
    (subsetVacProj P X).IsHermitian := by
  ext σ τ
  change star (subsetVacProj P X τ σ) = subsetVacProj P X σ τ
  unfold subsetVacProj
  split_ifs with h1 h2 h2
  · rw [star_prod]
    refine Finset.prod_congr rfl (fun y _ => by rw [star_mul', star_star, mul_comm])
  · exact absurd (fun y hy => (h1 y hy).symm) h2
  · exact absurd (fun y hy => (h2 y hy).symm) h1
  · exact star_zero ℂ

theorem subsetVacProj_mul_self (P : ProductFrameRing) (X : Finset (Fin P.L)) :
    subsetVacProj P X * subsetVacProj P X = subsetVacProj P X := by
  ext σ τ
  rw [Matrix.mul_apply]
  unfold subsetVacProj
  by_cases hout : ∀ y : Fin P.L, y ∉ X → σ y = τ y
  · rw [if_pos hout]
    let splitX := splitSubsetEquiv P X
    let r0 : (y : { y : Fin P.L // y ∉ X }) → Fin (P.D y.1) := fun y => σ y.1
    rw [Fintype.sum_equiv splitX _ (fun p =>
      (if ∀ y, y ∉ X → σ y = splitX.symm p y then ∏ y ∈ X, P.omegaSite y (σ y) * star (P.omegaSite y (splitX.symm p y)) else 0) *
      (if ∀ y, y ∉ X → splitX.symm p y = τ y then ∏ y ∈ X, P.omegaSite y (splitX.symm p y) * star (P.omegaSite y (τ y)) else 0))
      (fun ρ => by simp), Fintype.sum_prod_type]
    rw [Finset.sum_eq_single r0]
    · have hterm : ∀ ρ_X : (y : { y : Fin P.L // y ∈ X }) → Fin (P.D y.1),
          (if ∀ y, y ∉ X → σ y = splitX.symm (r0, ρ_X) y then ∏ y ∈ X, P.omegaSite y (σ y) * star (P.omegaSite y (splitX.symm (r0, ρ_X) y)) else 0) *
          (if ∀ y, y ∉ X → splitX.symm (r0, ρ_X) y = τ y then ∏ y ∈ X, P.omegaSite y (splitX.symm (r0, ρ_X) y) * star (P.omegaSite y (τ y)) else 0) =
          (∏ y ∈ X, P.omegaSite y (σ y) * star (P.omegaSite y (τ y))) *
          (∏ y : { y : Fin P.L // y ∈ X }, star (P.omegaSite y.1 (ρ_X y)) * P.omegaSite y.1 (ρ_X y)) := by
        intro ρ_X
        have h1 : ∀ y, y ∉ X → σ y = splitX.symm (r0, ρ_X) y := fun y hy => by
          simp [splitX, splitSubsetEquiv, hy, r0]
        have h2 : ∀ y, y ∉ X → splitX.symm (r0, ρ_X) y = τ y := fun y hy => by
          simp [splitX, splitSubsetEquiv, hy, r0, hout y hy]
        rw [if_pos h1, if_pos h2, ← Finset.prod_mul_distrib]
        conv_rhs => rw [Finset.prod_subtype X (fun _ => Iff.rfl), ← Finset.prod_mul_distrib]
        rw [Finset.prod_subtype X (fun _ => Iff.rfl)]
        refine Finset.prod_congr rfl (fun y _ => by simp [splitX, splitSubsetEquiv, y.2]; ring)
      simp_rw [hterm, ← Finset.mul_sum]
      have hprod1 : ∑ ρ_X : (y : { y : Fin P.L // y ∈ X }) → Fin (P.D y.1),
          ∏ y : { y : Fin P.L // y ∈ X }, star (P.omegaSite y.1 (ρ_X y)) * P.omegaSite y.1 (ρ_X y) = 1 := by
        rw [← Fintype.prod_sum (fun (y : { y : Fin P.L // y ∈ X }) (a : Fin (P.D y.1)) =>
          star (P.omegaSite y.1 a) * P.omegaSite y.1 a)]
        refine Finset.prod_eq_one (fun y _ => ?_)
        have hC : ((∑ a : Fin (P.D y.1), ‖P.omegaSite y.1 a‖ ^ 2 : ℝ) : ℂ) = 1 := by exact_mod_cast P.hOmegaUnit y.1
        rw [Complex.ofReal_sum] at hC; rw [← hC]
        refine Finset.sum_congr rfl (fun a _ => by rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow])
      rw [hprod1, mul_one]
    · intro r _ hr
      refine Finset.sum_eq_zero (fun ρ_X _ => ?_)
      have hnot : ¬ ∀ y, y ∉ X → σ y = splitX.symm (r, ρ_X) y := by
        intro hall; apply hr; funext y
        simpa [splitX, splitSubsetEquiv, y.2, r0] using (hall y.1 y.2).symm
      rw [if_neg hnot, zero_mul]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · rw [if_neg hout]
    push Not at hout; rcases hout with ⟨y, hy, hne⟩
    refine Finset.sum_eq_zero (fun ρ _ => ?_)
    by_cases h1 : σ y = ρ y
    · have hnot : ¬ ∀ w, w ∉ X → ρ w = τ w := fun hall => hne (h1.trans (hall y hy))
      rw [if_neg hnot, mul_zero]
    · have hnot : ¬ ∀ w, w ∉ X → σ w = ρ w := fun hall => h1 (hall y hy)
      rw [if_neg hnot, zero_mul]

theorem siteDefectOp_eq_one_sub_singleton (P : ProductFrameRing) (y : Fin P.L) :
    siteDefectOp P y = 1 - subsetVacProj P {y} := by
  ext σ τ
  rw [Matrix.sub_apply]
  simp only [siteDefectOp, Matrix.one_apply, subsetVacProj, Finset.mem_singleton, Finset.prod_singleton]
  by_cases hout : ∀ z, z ≠ y → σ z = τ z
  · rw [if_pos hout, if_pos hout]
    by_cases hsy : σ y = τ y
    · have heq : σ = τ := funext (fun z => if hz : z = y then hz ▸ hsy else hout z hz)
      simp [heq, hsy]
    · have hneq : σ ≠ τ := fun h => hsy (congrFun h y)
      simp [hneq, hsy]
  · rw [if_neg hout, if_neg hout]
    have hneq : σ ≠ τ := fun h => hout (fun z _ => congrFun h z)
    simp [hneq]

theorem siteDefectOp_isHermitian (P : ProductFrameRing) (y : Fin P.L) :
    (siteDefectOp P y).IsHermitian := by
  rw [siteDefectOp_eq_one_sub_singleton, Matrix.IsHermitian, Matrix.conjTranspose_sub,
    Matrix.conjTranspose_one, (subsetVacProj_isHermitian P {y}).eq]

theorem siteDefectOp_mul_self (P : ProductFrameRing) (y : Fin P.L) :
    siteDefectOp P y * siteDefectOp P y = siteDefectOp P y := by
  rw [siteDefectOp_eq_one_sub_singleton]
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, subsetVacProj_mul_self]
  abel

theorem siteDefectOp_rayleigh_nonneg (P : ProductFrameRing) (y : Fin P.L)
    (w : ((x : Fin P.L) → Fin (P.D x)) → ℂ) :
    0 ≤ (star w ⬝ᵥ (siteDefectOp P y *ᵥ w)).re := by
  have hdot : star (siteDefectOp P y *ᵥ w) ⬝ᵥ (siteDefectOp P y *ᵥ w) =
      star w ⬝ᵥ (siteDefectOp P y *ᵥ w) := by
    rw [Matrix.star_mulVec, (siteDefectOp_isHermitian P y).eq, ← Matrix.dotProduct_mulVec,
      Matrix.mulVec_mulVec, siteDefectOp_mul_self]
  rw [← hdot, star_dotProduct_self_re]
  exact vecNormSq_nonneg _

/-- **Key local defect bound:**
if `T` is Hermitian, supported on `X`, and `T *ᵥ P.omega = 0`, then for every vector `w`:
`|(star w ⬝ᵥ (T *ᵥ w)).re| ≤ opNorm T * ∑ y ∈ X, (star w ⬝ᵥ (siteDefectOp P y *ᵥ w)).re`. -/
theorem abs_rayleigh_le_opNorm_mul_subset_defect (P : ProductFrameRing) (X : Finset (Fin P.L))
    {T : Matrix ((x : Fin P.L) → Fin (P.D x)) ((x : Fin P.L) → Fin (P.D x)) ℂ}
    (hT_herm : T.IsHermitian) (hT_supp : IsSupportedOn P.D X T) (hT_vac : T *ᵥ P.omega = 0)
    (w : ((x : Fin P.L) → Fin (P.D x)) → ℂ) :
    |(star w ⬝ᵥ (T *ᵥ w)).re| ≤
      opNorm T * ∑ y ∈ X, (star w ⬝ᵥ (siteDefectOp P y *ᵥ w)).re := by
  let PX := subsetVacProj P X
  let QX := 1 - PX
  -- Step 1: `T * PX = 0` and `PX * T = 0`, so `T = QX * T * QX`.
  have hTPX : T * PX = 0 := by
    ext σ τ
    simp only [Matrix.mul_apply, Matrix.zero_apply]
    by_cases hout : ∀ y : Fin P.L, y ∉ X → σ y = τ y
    · let splitX := splitSubsetEquiv P X
      let r0 : (y : { y : Fin P.L // y ∉ X }) → Fin (P.D y.1) := fun y => σ y.1
      let s_σ : (y : { y : Fin P.L // y ∈ X }) → Fin (P.D y.1) := fun y => σ y.1
      have hTv : ∑ ρ_X : (y : { y : Fin P.L // y ∈ X }) → Fin (P.D y.1),
          T σ (splitX.symm (r0, ρ_X)) * ∏ y : { y : Fin P.L // y ∈ X }, P.omegaSite y.1 (ρ_X y) = 0 := by
        have hex_nz : ∀ y : Fin P.L, ∃ a : Fin (P.D y), P.omegaSite y a ≠ 0 := by
          intro y
          by_contra hall; push Not at hall
          have h0 : ∑ a : Fin (P.D y), ‖P.omegaSite y a‖ ^ 2 = 0 :=
            Finset.sum_eq_zero (fun a _ => by simp [hall a])
          linarith [P.hOmegaUnit y]
        choose a_nz ha_nz using hex_nz
        let r_nz : (y : { y : Fin P.L // y ∉ X }) → Fin (P.D y.1) := fun y => a_nz y.1
        let σ' := splitX.symm (r_nz, s_σ)
        have hTv' : (T *ᵥ P.omega) σ' = 0 := congrFun hT_vac σ'
        simp only [Matrix.mulVec, dotProduct] at hTv'
        rw [Fintype.sum_equiv splitX _ (fun p => T σ' (splitX.symm p) * P.omega (splitX.symm p))
          (fun ρ => by simp), Fintype.sum_prod_type] at hTv'
        rw [Finset.sum_eq_single r_nz] at hTv'
        · have hprod_out : (∏ y : { y : Fin P.L // y ∉ X }, P.omegaSite y.1 (r_nz y)) ≠ 0 :=
            Finset.prod_ne_zero_iff.mpr (fun y _ => ha_nz y.1)
          have hfactor :
              ∑ ρ_X : (y : { y : Fin P.L // y ∈ X }) → Fin (P.D y.1),
                T σ' (splitX.symm (r_nz, ρ_X)) * P.omega (splitX.symm (r_nz, ρ_X)) =
              (∏ y : { y : Fin P.L // y ∉ X }, P.omegaSite y.1 (r_nz y)) *
                ∑ ρ_X : (y : { y : Fin P.L // y ∈ X }) → Fin (P.D y.1),
                  T σ (splitX.symm (r0, ρ_X)) * ∏ y : { y : Fin P.L // y ∈ X }, P.omegaSite y.1 (ρ_X y) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl (fun ρ_X _ => ?_)
            have hTeq : T σ' (splitX.symm (r_nz, ρ_X)) = T σ (splitX.symm (r0, ρ_X)) :=
              hT_supp.2 _ _ _ _
                (fun y hy => by simp [σ', splitX, splitSubsetEquiv, hy, s_σ])
                (fun y hy => by simp [σ', splitX, splitSubsetEquiv, hy])
                (fun y hy => by simp [splitX, splitSubsetEquiv, hy, r0])
            have homega_eq : P.omega (splitX.symm (r_nz, ρ_X)) =
                (∏ y : { y : Fin P.L // y ∉ X }, P.omegaSite y.1 (r_nz y)) *
                (∏ y : { y : Fin P.L // y ∈ X }, P.omegaSite y.1 (ρ_X y)) := by
              unfold ProductFrameRing.omega
              rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun y => y ∉ X)]
              congr 1
              · rw [Finset.prod_subtype (Finset.univ.filter (fun y => y ∉ X)) (p := (· ∉ X)) (fun _ => by simp)]
                refine Finset.prod_congr rfl (fun y _ => by simp [splitX, splitSubsetEquiv, y.2])
              · rw [Finset.prod_subtype (Finset.univ.filter (fun y => ¬ y ∉ X)) (p := (· ∈ X)) (fun _ => by simp)]
                refine Finset.prod_congr rfl (fun y _ => by simp [splitX, splitSubsetEquiv, y.2])
            rw [hTeq, homega_eq]; ring
          rw [hfactor] at hTv'
          exact (mul_eq_zero.mp hTv').resolve_left hprod_out
        · intro r _ hr
          refine Finset.sum_eq_zero (fun ρ_X _ => ?_)
          have hne : ∃ y, y ∉ X ∧ σ' y ≠ splitX.symm (r, ρ_X) y := by
            have ⟨y, hy⟩ : ∃ y, r_nz y ≠ r y := by
              by_contra hall; push Not at hall; exact hr (funext (fun y => (hall y).symm))
            exact ⟨y.1, y.2, by simp [σ', splitX, splitSubsetEquiv, y.2, hy]⟩
          rw [hT_supp.1 _ _ hne, zero_mul]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      rw [Fintype.sum_equiv splitX _ (fun p => T σ (splitX.symm p) * PX (splitX.symm p) τ)
        (fun ρ => by simp), Fintype.sum_prod_type]
      rw [Finset.sum_eq_single r0]
      · have hPX_eq : ∀ ρ_X, PX (splitX.symm (r0, ρ_X)) τ =
            (∏ y : { y : Fin P.L // y ∈ X }, P.omegaSite y.1 (ρ_X y)) *
            (∏ y ∈ X, star (P.omegaSite y (τ y))) := by
          intro ρ_X
          dsimp only [PX, subsetVacProj]
          have h1 : ∀ y : Fin P.L, y ∉ X → splitX.symm (r0, ρ_X) y = τ y := fun y hy => by
            simp [splitX, splitSubsetEquiv, hy, r0, hout y hy]
          rw [if_pos h1, Finset.prod_mul_distrib]
          congr 1
          rw [Finset.prod_subtype X (fun _ => Iff.rfl)]
          refine Finset.prod_congr rfl (fun y _ => by simp [splitX, splitSubsetEquiv, y.2])
        simp_rw [hPX_eq]
        calc ∑ ρ_X, T σ (splitX.symm (r0, ρ_X)) *
              ((∏ y : { y : Fin P.L // y ∈ X }, P.omegaSite y.1 (ρ_X y)) *
               ∏ y ∈ X, star (P.omegaSite y (τ y)))
            = (∑ ρ_X, T σ (splitX.symm (r0, ρ_X)) * ∏ y : { y : Fin P.L // y ∈ X }, P.omegaSite y.1 (ρ_X y)) *
              ∏ y ∈ X, star (P.omegaSite y (τ y)) := by
                rw [Finset.sum_mul]; refine Finset.sum_congr rfl (fun _ _ => by ring)
          _ = 0 := by rw [hTv, zero_mul]
      · intro r _ hr
        refine Finset.sum_eq_zero (fun ρ_X _ => ?_)
        have hne : ∃ y, y ∉ X ∧ σ y ≠ splitX.symm (r, ρ_X) y := by
          have ⟨y, hy⟩ : ∃ y, r0 y ≠ r y := by
            by_contra hall; push Not at hall; exact hr (funext (fun y => (hall y).symm))
          exact ⟨y.1, y.2, by simp [splitX, splitSubsetEquiv, y.2, r0, hy]⟩
        rw [hT_supp.1 _ _ hne, zero_mul]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · push Not at hout
      rcases hout with ⟨y, hy, hne⟩
      refine Finset.sum_eq_zero (fun ρ _ => ?_)
      by_cases h1 : σ y = ρ y
      · have h2 : ρ y ≠ τ y := fun h => hne (h1.trans h)
        dsimp only [PX, subsetVacProj]
        have hnot : ¬ ∀ w : Fin P.L, w ∉ X → ρ w = τ w := fun hall => h2 (hall y hy)
        rw [if_neg hnot, mul_zero]
      · rw [hT_supp.1 σ ρ ⟨y, hy, h1⟩, zero_mul]
  have hPX_herm : PX.IsHermitian := subsetVacProj_isHermitian P X
  have hPXT : PX * T = 0 := by
    have h := congrArg Matrix.conjTranspose hTPX
    rwa [Matrix.conjTranspose_mul, hPX_herm.eq, hT_herm.eq, Matrix.conjTranspose_zero] at h
  have hT_eq : T = QX * T * QX := by
    dsimp only [QX]
    rw [Matrix.sub_mul, Matrix.one_mul, hPXT, sub_zero, Matrix.mul_sub, Matrix.mul_one, hTPX, sub_zero]
  -- Step 2: `|(star w ⬝ᵥ (T *ᵥ w)).re| ≤ opNorm T * (star w ⬝ᵥ (QX *ᵥ w)).re`.
  have hQX_herm : QX.IsHermitian := by
    dsimp only [QX]; rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hPX_herm.eq]
  have hPX_idem : PX * PX = PX := subsetVacProj_mul_self P X
  have hQX_idem : QX * QX = QX := by
    dsimp only [QX]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hPX_idem]
    abel
  have hray_T : |(star w ⬝ᵥ (T *ᵥ w)).re| ≤ opNorm T * (star w ⬝ᵥ (QX *ᵥ w)).re := by
    have heq1 : star w ⬝ᵥ (T *ᵥ w) = star (QX *ᵥ w) ⬝ᵥ (T *ᵥ (QX *ᵥ w)) := by
      have hstar : star (QX *ᵥ w) = star w ᵥ* QX := by rw [Matrix.star_mulVec, hQX_herm.eq]
      conv_lhs => rw [hT_eq]
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← hstar]
    have heq2 : vecNormSq (QX *ᵥ w) = (star w ⬝ᵥ (QX *ᵥ w)).re := by
      have hdot : star (QX *ᵥ w) ⬝ᵥ (QX *ᵥ w) = star w ⬝ᵥ (QX *ᵥ w) := by
        rw [Matrix.star_mulVec, hQX_herm.eq, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hQX_idem]
      rw [← star_dotProduct_self_re, hdot]
    rw [heq1, ← heq2]
    exact abs_re_star_dotProduct_mulVec_le T (QX *ᵥ w)
  -- Step 3: Prove `(star w ⬝ᵥ ((1 - subsetVacProj P X) *ᵥ w)).re ≤ ∑ y ∈ X, (star w ⬝ᵥ (siteDefectOp P y *ᵥ w)).re`
  -- by induction on `X`
  have hQX_le_sum : ∀ (S : Finset (Fin P.L)) (v : ((x : Fin P.L) → Fin (P.D x)) → ℂ),
      (star v ⬝ᵥ ((1 - subsetVacProj P S) *ᵥ v)).re ≤
        ∑ y ∈ S, (star v ⬝ᵥ (siteDefectOp P y *ᵥ v)).re := by
    intro S
    induction S using Finset.induction with
    | empty =>
      intro v
      have h1 : subsetVacProj P ∅ = 1 := by
        ext σ τ; unfold subsetVacProj; simp only [Finset.notMem_empty, not_false_eq_true,
          forall_const, Finset.prod_empty, Matrix.one_apply]
        by_cases h : σ = τ
        · subst h; simp
        · have hnot : ¬ ∀ y, σ y = τ y := fun hall => h (funext hall)
          simp [h, hnot]
      simp [h1]
    | insert y S hy ih =>
      intro v
      have hfact : subsetVacProj P (insert y S) = subsetVacProj P S * (1 - siteDefectOp P y) := by
        rw [siteDefectOp_eq_one_sub_singleton, sub_sub_cancel]
        ext σ τ
        rw [Matrix.mul_apply]
        simp only [subsetVacProj, Finset.mem_singleton, Finset.prod_singleton]
        let ρ₀ : (x : Fin P.L) → Fin (P.D x) := Function.update τ y (σ y)
        rw [Finset.sum_eq_single ρ₀]
        · by_cases hout : ∀ z, z ∉ insert y S → σ z = τ z
          · rw [if_pos hout]
            have h1 : ∀ z, z ∉ S → σ z = ρ₀ z := by
              intro z hz
              by_cases hzy : z = y
              · subst hzy; simp [ρ₀]
              · simp [ρ₀, Function.update_of_ne hzy, hout z (by simp [hzy, hz])]
            have h2 : ∀ z, z ≠ y → ρ₀ z = τ z := fun z hz => by simp [ρ₀, Function.update_of_ne hz]
            rw [if_pos h1, if_pos h2, Finset.prod_insert hy]
            have hρy : ρ₀ y = σ y := by simp [ρ₀]
            rw [hρy, mul_comm]
            congr 1
            refine Finset.prod_congr rfl (fun z hz => ?_)
            have hzy : z ≠ y := fun h => hy (h ▸ hz)
            simp [ρ₀, Function.update_of_ne hzy]
          · rw [if_neg hout]
            split_ifs with h1 h2
            · exfalso; apply hout; intro z hz
              simp only [Finset.mem_insert, not_or] at hz
              exact (h1 z hz.2).trans (h2 z hz.1)
            · simp
            · simp
            · simp
        · intro ρ _ hρ
          split_ifs with h1 h2
          · exfalso; apply hρ; funext z
            dsimp only [ρ₀]
            by_cases hzy : z = y
            · subst hzy; rw [Function.update_self]; exact (h1 _ hy).symm
            · rw [Function.update_of_ne hzy]; exact h2 z hzy
          · simp
          · simp
          · simp
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      have hsplit : 1 - subsetVacProj P (insert y S) =
          (1 - subsetVacProj P S) + subsetVacProj P S * siteDefectOp P y := by
        rw [hfact, Matrix.mul_sub, Matrix.mul_one]; abel
      have hqy_herm : (siteDefectOp P y).IsHermitian := siteDefectOp_isHermitian P y
      have hqy_idem : siteDefectOp P y * siteDefectOp P y = siteDefectOp P y := siteDefectOp_mul_self P y
      have hcomm_Sq : subsetVacProj P S * siteDefectOp P y = siteDefectOp P y * subsetVacProj P S := by
        have hS_supp : IsSupportedOn P.D S (subsetVacProj P S) := by
          refine ⟨fun σ τ ⟨w, hw, hne⟩ => by
            unfold subsetVacProj; rw [if_neg (fun hall => hne (hall w hw))],
            fun σ τ σ' τ' hZ ho ho' => by
              unfold subsetVacProj; rw [if_pos ho, if_pos ho']
              refine Finset.prod_congr rfl (fun w hw => by rw [(hZ w hw).1, (hZ w hw).2])⟩
        have hq_supp : IsSupportedOn P.D {y} (siteDefectOp P y) := by
          refine ⟨fun σ τ ⟨w, hw, hne⟩ => by
            simp only [Finset.mem_singleton] at hw
            unfold siteDefectOp; rw [if_neg (fun hall => hne (hall w hw))],
            fun σ τ σ' τ' hZ ho ho' => by
              have h1 : ∀ z, z ≠ y → σ z = τ z := fun z hz => ho z (by simp [hz])
              have h2 : ∀ z, z ≠ y → σ' z = τ' z := fun z hz => ho' z (by simp [hz])
              unfold siteDefectOp; rw [if_pos h1, if_pos h2]
              have hyz := hZ y (by simp)
              rw [hyz.1, hyz.2]⟩
        exact comm_of_disjoint_isSupportedOn (Finset.disjoint_singleton_right.mpr hy) hS_supp hq_supp
      have hPS_le : (star v ⬝ᵥ ((subsetVacProj P S * siteDefectOp P y) *ᵥ v)).re ≤
          (star v ⬝ᵥ (siteDefectOp P y *ᵥ v)).re := by
        let wq := siteDefectOp P y *ᵥ v
        have heq1 : star v ⬝ᵥ ((subsetVacProj P S * siteDefectOp P y) *ᵥ v) =
            star wq ⬝ᵥ (subsetVacProj P S *ᵥ wq) := by
          calc star v ⬝ᵥ ((subsetVacProj P S * siteDefectOp P y) *ᵥ v)
              = star v ⬝ᵥ ((siteDefectOp P y * (subsetVacProj P S * siteDefectOp P y)) *ᵥ v) := by
                  rw [← Matrix.mul_assoc, ← hcomm_Sq, Matrix.mul_assoc, hqy_idem]
            _ = star v ⬝ᵥ (siteDefectOp P y *ᵥ (subsetVacProj P S *ᵥ wq)) := by
                  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
            _ = star wq ⬝ᵥ (subsetVacProj P S *ᵥ wq) := by
                  rw [Matrix.dotProduct_mulVec, ← hqy_herm.eq, ← Matrix.star_mulVec]
        have heq2 : vecNormSq wq = (star v ⬝ᵥ (siteDefectOp P y *ᵥ v)).re := by
          have hdot : star wq ⬝ᵥ wq = star v ⬝ᵥ (siteDefectOp P y *ᵥ v) := by
            dsimp only [wq]
            rw [Matrix.star_mulVec, hqy_herm.eq, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hqy_idem]
          rw [← star_dotProduct_self_re, hdot]
        have hPS_norm1 : opNorm (subsetVacProj P S) ≤ 1 := by
          have hcstar := Matrix.l2_opNorm_conjTranspose_mul_self (subsetVacProj P S)
          rw [(subsetVacProj_isHermitian P S).eq, subsetVacProj_mul_self, l2_norm_eq_opNorm] at hcstar
          nlinarith [opNorm_nonneg (subsetVacProj P S)]
        rw [heq1, ← heq2]
        have habs := abs_re_star_dotProduct_mulVec_le (subsetVacProj P S) wq
        have hle := (abs_le.mp habs).2
        have hmul := mul_le_mul_of_nonneg_right hPS_norm1 (vecNormSq_nonneg wq)
        linarith
      rw [hsplit, Matrix.add_mulVec, dotProduct_add, Complex.add_re, Finset.sum_insert hy]
      linarith [ih v]
  exact le_trans hray_T (mul_le_mul_of_nonneg_left (hQX_le_sum X w) (opNorm_nonneg T))

/-! ### Part 3: Unconditional `SpectralFlowODEHypothesis P h` & **Theorem 4.1** -/

private noncomputable def flowConjH (P : ProductFrameRing) (h u : ℝ) :
    Matrix ((y : Fin P.L) → Fin (P.D y)) ((y : Fin P.L) → Fin (P.D y)) ℂ :=
  flowUnitary P h u * P.H u * (flowUnitary P h u)ᴴ

private noncomputable def flowEdgeOp (P : ProductFrameRing) (h : ℝ) (x : Fin P.L) (u : ℝ) :
    Matrix ((y : Fin P.L) → Fin (P.D y)) ((y : Fin P.L) → Fin (P.D y)) ℂ :=
  flowUnitary P h u *
    filterOp h (P.H_isHermitian u)
      (embedEdgeGeneral (Nat.lt_of_lt_of_le (Nat.succ_pos 2) P.hL) P.D x (P.Vterm x)) *
    (flowUnitary P h u)ᴴ

private noncomputable def flowEdgeOp0 (P : ProductFrameRing) (h : ℝ) (x : Fin P.L) (u : ℝ) :
    Matrix ((y : Fin P.L) → Fin (P.D y)) ((y : Fin P.L) → Fin (P.D y)) ℂ :=
  flowEdgeOp P h x u - (star P.omega ⬝ᵥ (flowEdgeOp P h x u *ᵥ P.omega)) • 1

private theorem flowConjH_deriv (P : ProductFrameRing) {h : ℝ} (hh : 0 < h)
    {u : ℝ} (hu1 : u ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivAt (flowConjH P h)
      (flowUnitary P h u * filterOp h (P.H_isHermitian u) P.V * (flowUnitary P h u)ᴴ) u := by
  rcases flowUnitary_props P hh with ⟨_, _, hU_deriv, _⟩
  have hdU := hU_deriv u hu1
  have hDt_herm : (filterDerivOp h (P.H_isHermitian u) P.V).IsHermitian := by
    have h1 := flowGenerator_isHermitian P hh u
    unfold flowGenerator at h1
    rwa [filterDerivOp_clamp01_eq_self P hh hu1] at h1
  have hdU_star : HasDerivAt (fun r => (flowUnitary P h r)ᴴ)
      (-Complex.I • (filterDerivOp h (P.H_isHermitian u) P.V * (flowUnitary P h u)ᴴ)) u := by
    have hd := hasDerivAt_conjTranspose hdU
    have hsimp : (Complex.I • (flowUnitary P h u * filterDerivOp h (P.H_isHermitian u) P.V))ᴴ =
        -Complex.I • (filterDerivOp h (P.H_isHermitian u) P.V * (flowUnitary P h u)ᴴ) := by
      rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, hDt_herm.eq]; simp
    rwa [hsimp] at hd
  have hdH : HasDerivAt P.H P.V u := by
    unfold ProductFrameRing.H
    have h1 : HasDerivAt (fun r : ℝ => (r : ℂ) • P.V) ((1 : ℂ) • P.V) u :=
      Complex.ofRealCLM.hasDerivAt.smul_const P.V
    simpa using h1.const_add P.G
  have hprod := (hdU.fun_mul hdH).fun_mul hdU_star
  have heq8 := filterOp_eq_add_comm hh (P.H_isHermitian u) P.V
  have hsimp :
      ((Complex.I • (flowUnitary P h u * filterDerivOp h (P.H_isHermitian u) P.V)) * P.H u +
        flowUnitary P h u * P.V) * (flowUnitary P h u)ᴴ +
      flowUnitary P h u * P.H u * (-Complex.I • (filterDerivOp h (P.H_isHermitian u) P.V * (flowUnitary P h u)ᴴ)) =
      flowUnitary P h u * filterOp h (P.H_isHermitian u) P.V * (flowUnitary P h u)ᴴ := by
    rw [heq8]
    simp only [Matrix.smul_mul, Matrix.mul_smul, neg_smul, Matrix.mul_neg,
      Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub, smul_sub,
      Matrix.mul_assoc]
    abel
  exact hprod.congr_deriv hsimp

private theorem flowConjH_groundEnergy (P : ProductFrameRing) (hB : P.SatisfiesBounds)
    {h : ℝ} (hh : 0 < h) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (hstay : ∀ t ∈ Set.Icc (0 : ℝ) s, h < P.gap t)
    {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) s) :
    (P.groundEnergy u : ℂ) = star P.omega ⬝ᵥ (flowConjH P h u *ᵥ P.omega) := by
  let hcard1 := le_trans (Nat.succ_le_succ (Nat.zero_le 1)) P.hCard
  rcases flowUnitary_props P hh with ⟨_, _, _, hU_unit⟩
  have hconjP := flowUnitary_conj_groundProj_eq_vacProj P hB hh hs hstay u hu
  have htrace_eq : Matrix.trace (flowConjH P h u * P.vacProj) = (P.groundEnergy u : ℂ) := by
    rw [← hconjP]
    dsimp only [flowConjH]
    have hsimp :
        flowUnitary P h u * P.H u * (flowUnitary P h u)ᴴ *
        (flowUnitary P h u * groundProj (P.H_isHermitian u) hcard1 * (flowUnitary P h u)ᴴ) =
        flowUnitary P h u * (P.H u * groundProj (P.H_isHermitian u) hcard1) * (flowUnitary P h u)ᴴ := by
      calc _ = flowUnitary P h u * P.H u * ((flowUnitary P h u)ᴴ * flowUnitary P h u) *
            groundProj (P.H_isHermitian u) hcard1 * (flowUnitary P h u)ᴴ := by
              simp only [Matrix.mul_assoc]
        _ = _ := by rw [(hU_unit u).2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    rw [hsimp, groundProj_mul_H, Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul,
      Matrix.trace_mul_cycle, (hU_unit u).2, Matrix.one_mul, groundProj_trace]
    simp [ProductFrameRing.groundEnergy]
  have htrace_vac : Matrix.trace (flowConjH P h u * P.vacProj) = star P.omega ⬝ᵥ (flowConjH P h u *ᵥ P.omega) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, ProductFrameRing.vacProj,
      dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun σ _ => Finset.sum_congr rfl (fun τ _ => by ring))
  rw [← htrace_vac, htrace_eq]

private theorem siteCommNorm_sub_scalar {L : ℕ} (D : Fin L → ℕ) (y : Fin L) (c : ℂ)
    (A : Matrix ((x : Fin L) → Fin (D x)) ((x : Fin L) → Fin (D x)) ℂ) :
    siteCommNorm D y (A - c • (1 : Matrix ((x : Fin L) → Fin (D x)) ((x : Fin L) → Fin (D x)) ℂ)) =
      siteCommNorm D y A := by
  have hcomm : ∀ (B : Matrix ((x : Fin L) → Fin (D x)) ((x : Fin L) → Fin (D x)) ℂ),
      (A - c • (1 : Matrix ((x : Fin L) → Fin (D x)) ((x : Fin L) → Fin (D x)) ℂ)) * B -
      B * (A - c • (1 : Matrix ((x : Fin L) → Fin (D x)) ((x : Fin L) → Fin (D x)) ℂ)) =
      A * B - B * A := fun B => by
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one, sub_sub_sub_cancel_right]
  unfold siteCommNorm
  simp_rw [hcomm]

private theorem flowEdgeOp0_props (P : ProductFrameRing) (hB : P.SatisfiesBounds)
    {h : ℝ} (hh : 0 < h) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (hstay : ∀ t ∈ Set.Icc (0 : ℝ) s, h < P.gap t)
    {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) s) (x : Fin P.L) :
    (flowEdgeOp0 P h x u).IsHermitian ∧
    flowEdgeOp0 P h x u *ᵥ P.omega = 0 ∧
    opNorm (flowEdgeOp0 P h x u) ≤ 2 * opNorm (flowEdgeOp P h x u) := by
  let hL0 : 0 < P.L := Nat.lt_of_lt_of_le (Nat.succ_pos 2) P.hL
  let hcard1 := le_trans (Nat.succ_le_succ (Nat.zero_le 1)) P.hCard
  rcases flowUnitary_props P hh with ⟨_, _, _, hU_unit⟩
  have hconjP := flowUnitary_conj_groundProj_eq_vacProj P hB hh hs hstay u hu
  have hAx_herm : (flowEdgeOp P h x u).IsHermitian := by
    dsimp only [flowEdgeOp]
    have hF_h := filterOp_isHermitian hh (P.H_isHermitian u)
      (embedEdgeGeneral_isHermitian hL0 P.D x (P.hV_herm x))
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, hF_h.eq, Matrix.mul_assoc]
  have hAx_comm_P : flowEdgeOp P h x u * P.vacProj = P.vacProj * flowEdgeOp P h x u := by
    rw [← hconjP]
    let Fx := filterOp h (P.H_isHermitian u) (embedEdgeGeneral hL0 P.D x (P.Vterm x))
    have hcommF : Fx * groundProj (P.H_isHermitian u) hcard1 =
        groundProj (P.H_isHermitian u) hcard1 * Fx :=
      filterOp_comm_groundProj hh (P.H_isHermitian u) P.hCard (hstay u hu)
        (embedEdgeGeneral hL0 P.D x (P.Vterm x))
    change flowUnitary P h u * Fx * (flowUnitary P h u)ᴴ *
      (flowUnitary P h u * groundProj (P.H_isHermitian u) hcard1 * (flowUnitary P h u)ᴴ) =
      flowUnitary P h u * groundProj (P.H_isHermitian u) hcard1 * (flowUnitary P h u)ᴴ *
      (flowUnitary P h u * Fx * (flowUnitary P h u)ᴴ)
    calc flowUnitary P h u * Fx * (flowUnitary P h u)ᴴ *
          (flowUnitary P h u * groundProj (P.H_isHermitian u) hcard1 * (flowUnitary P h u)ᴴ)
        = flowUnitary P h u * (Fx * ((flowUnitary P h u)ᴴ * flowUnitary P h u) *
            groundProj (P.H_isHermitian u) hcard1) * (flowUnitary P h u)ᴴ := by
            simp only [Matrix.mul_assoc]
      _ = flowUnitary P h u * (groundProj (P.H_isHermitian u) hcard1 * Fx) *
            (flowUnitary P h u)ᴴ := by rw [(hU_unit u).2, Matrix.mul_one, hcommF]
      _ = flowUnitary P h u * groundProj (P.H_isHermitian u) hcard1 *
            ((flowUnitary P h u)ᴴ * flowUnitary P h u) * Fx * (flowUnitary P h u)ᴴ := by
            rw [(hU_unit u).2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = _ := by simp only [Matrix.mul_assoc]
  have hAx0_vac : flowEdgeOp0 P h x u *ᵥ P.omega = 0 := by
    unfold flowEdgeOp0
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
    have hP_om : P.vacProj *ᵥ P.omega = P.omega := by
      rw [P.vacProj_mulVec, star_dotProduct_self_eq, P.vecNormSq_omega]; simp
    have h1 : flowEdgeOp P h x u *ᵥ P.omega =
        (star P.omega ⬝ᵥ (flowEdgeOp P h x u *ᵥ P.omega)) • P.omega := by
      calc flowEdgeOp P h x u *ᵥ P.omega
          = flowEdgeOp P h x u *ᵥ (P.vacProj *ᵥ P.omega) := by rw [hP_om]
        _ = (flowEdgeOp P h x u * P.vacProj) *ᵥ P.omega := Matrix.mulVec_mulVec _ _ _
        _ = (P.vacProj * flowEdgeOp P h x u) *ᵥ P.omega := by rw [hAx_comm_P]
        _ = P.vacProj *ᵥ (flowEdgeOp P h x u *ᵥ P.omega) := (Matrix.mulVec_mulVec _ _ _).symm
        _ = (star P.omega ⬝ᵥ (flowEdgeOp P h x u *ᵥ P.omega)) • P.omega := P.vacProj_mulVec _
    conv_lhs => arg 1; rw [h1]
    exact sub_self _
  have hAx0_herm : (flowEdgeOp0 P h x u).IsHermitian := by
    unfold flowEdgeOp0
    have hreal : star (star P.omega ⬝ᵥ (flowEdgeOp P h x u *ᵥ P.omega)) =
        star P.omega ⬝ᵥ (flowEdgeOp P h x u *ᵥ P.omega) := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum, star_sum,
        star_mul', star_star]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
      have hE := congrFun (congrFun hAx_herm.eq i) j
      simp only [Matrix.conjTranspose_apply] at hE
      rw [hE]; ring
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_one, hAx_herm.eq, hreal]
  have hAx0_n : opNorm (flowEdgeOp0 P h x u) ≤ 2 * opNorm (flowEdgeOp P h x u) := by
    unfold flowEdgeOp0
    let I_mat : Matrix ((y : Fin P.L) → Fin (P.D y)) ((y : Fin P.L) → Fin (P.D y)) ℂ := 1
    have h1 : opNorm ((star P.omega ⬝ᵥ (flowEdgeOp P h x u *ᵥ P.omega)) • I_mat) ≤
        opNorm (flowEdgeOp P h x u) := by
      rw [opNorm_smul]
      have hdot := norm_star_dotProduct_mulVec_le (flowEdgeOp P h x u) P.omega P.omega
      rw [P.vecNormSq_omega, Real.sqrt_one, mul_one, mul_one] at hdot
      have h1n : opNorm I_mat ≤ 1 := opNorm_unitary_le_one (by simp [I_mat])
      calc ‖star P.omega ⬝ᵥ (flowEdgeOp P h x u *ᵥ P.omega)‖ * opNorm I_mat
          ≤ opNorm (flowEdgeOp P h x u) * 1 := mul_le_mul hdot h1n (opNorm_nonneg _) (opNorm_nonneg _)
        _ = opNorm (flowEdgeOp P h x u) := mul_one _
    linarith [opNorm_sub_le (flowEdgeOp P h x u) ((star P.omega ⬝ᵥ (flowEdgeOp P h x u *ᵥ P.omega)) • I_mat)]
  exact ⟨hAx0_herm, hAx0_vac, hAx0_n⟩

private theorem flowEdgeOp0_rayleigh_bound (P : ProductFrameRing) (hB : P.SatisfiesBounds)
    {h : ℝ} (hh : 0 < h) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (hstay : ∀ t ∈ Set.Icc (0 : ℝ) s, h < P.gap t)
    (h4000 : 4000 * P.ε * flowConstB P.M h < 1)
    {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) s) (x : Fin P.L)
    (w : ((y : Fin P.L) → Fin (P.D y)) → ℂ) :
    |(star w ⬝ᵥ (flowEdgeOp0 P h x u *ᵥ w)).re| ≤
      2 * P.ε * flowConstB P.M h * (star w ⬝ᵥ (siteDefectOp P x *ᵥ w)).re +
      ∑ r : Fin (P.L / 2),
        (6 * P.ε * flowConstB P.M h / (((r.val + 1 : ℕ) : ℝ) ^ 3)) *
          ∑ y ∈ ringBall P.L x (r.val + 1), (star w ⬝ᵥ (siteDefectOp P y *ᵥ w)).re := by
  have hD : ∀ y, 0 < P.D y := fun y => Nat.lt_of_lt_of_le Nat.zero_lt_one (P.hD_pos y)
  have hu1 : u ∈ Set.Icc (0 : ℝ) 1 := ⟨hu.1, le_trans hu.2 hs.2⟩
  rcases transport_eq9_bounds P hh h4000 hu1 x with ⟨hAx_n, hAx_L3⟩
  change opNorm (flowEdgeOp P h x u) ≤ P.ε * flowConstB P.M h at hAx_n
  change ∑ y : Fin P.L, ((1 + (ringDist P.L x y : ℝ)) ^ 3) * siteCommNorm P.D y (flowEdgeOp P h x u) ≤
    3 * P.ε * flowConstB P.M h at hAx_L3
  rcases flowEdgeOp0_props P hB hh hs hstay hu x with ⟨hAx0_herm, hAx0_vac, hAx0_n⟩
  let Tshell : ℕ → Matrix ((y : Fin P.L) → Fin (P.D y)) ((y : Fin P.L) → Fin (P.D y)) ℂ :=
    fun r => match r with
      | 0 => vacExpectBall P x 0 (flowEdgeOp0 P h x u)
      | r' + 1 => vacExpectBall P x (r' + 1) (flowEdgeOp0 P h x u) - vacExpectBall P x r' (flowEdgeOp0 P h x u)
  have hsum_Tshell : ∑ r : Fin (P.L / 2 + 1), Tshell r.val = flowEdgeOp0 P h x u := by
    have htel : ∀ N : ℕ, ∑ r ∈ Finset.range (N + 1), Tshell r = vacExpectBall P x N (flowEdgeOp0 P h x u) := by
      intro N
      induction N with
      | zero => simp [Tshell]
      | succ k ih => rw [Finset.sum_range_succ, ih]; dsimp only [Tshell]; abel
    rw [Fin.sum_univ_eq_sum_range Tshell (P.L / 2 + 1), htel (P.L / 2)]
    unfold vacExpectBall
    have hempty : (Finset.univ \ ringBall P.L x (P.L / 2)).toList = [] := by
      rw [ringBall_full x le_rfl, Finset.sdiff_self, Finset.toList_empty]
    rw [hempty]; rfl
  have hT0_norm : opNorm (Tshell 0) ≤ 2 * P.ε * flowConstB P.M h :=
    le_trans (opNorm_vacOutList_le P _ _) (by linarith)
  have hTr_norm : ∀ r : ℕ,
      opNorm (Tshell (r + 1)) ≤ 6 * P.ε * flowConstB P.M h / (((r + 1 : ℕ) : ℝ) ^ 3) := by
    intro r
    let E_r := ballExpect P.D x r (flowEdgeOp0 P h x u)
    have hEr_supp : IsSupportedOn P.D (ringBall P.L x r) E_r := ballExpect_isSupportedOn P.D x r _
    have hfix1 : vacExpectBall P x (r + 1) E_r = E_r := by
      refine vacOutList_eq_self_of_isSupportedOn P (fun y hy => ?_) hEr_supp
      rw [Finset.mem_toList, Finset.mem_sdiff] at hy
      intro hmem; apply hy.2
      rw [mem_ringBall] at hmem ⊢; omega
    have hfix0 : vacExpectBall P x r E_r = E_r := by
      refine vacOutList_eq_self_of_isSupportedOn P (fun y hy => ?_) hEr_supp
      rw [Finset.mem_toList, Finset.mem_sdiff] at hy
      exact hy.2
    have hdiff : Tshell (r + 1) =
        vacExpectBall P x (r + 1) (flowEdgeOp0 P h x u - E_r) -
        vacExpectBall P x r (flowEdgeOp0 P h x u - E_r) := by
      dsimp only [Tshell]
      have hs1 : vacExpectBall P x (r + 1) (flowEdgeOp0 P h x u - E_r) =
          vacExpectBall P x (r + 1) (flowEdgeOp0 P h x u) - E_r := by
        calc vacExpectBall P x (r + 1) (flowEdgeOp0 P h x u - E_r)
            = vacExpectBall P x (r + 1) (flowEdgeOp0 P h x u) - vacExpectBall P x (r + 1) E_r :=
                vacOutList_sub P _ _ _
          _ = vacExpectBall P x (r + 1) (flowEdgeOp0 P h x u) - E_r := by rw [hfix1]
      have hs0 : vacExpectBall P x r (flowEdgeOp0 P h x u - E_r) =
          vacExpectBall P x r (flowEdgeOp0 P h x u) - E_r := by
        calc vacExpectBall P x r (flowEdgeOp0 P h x u - E_r)
            = vacExpectBall P x r (flowEdgeOp0 P h x u) - vacExpectBall P x r E_r :=
                vacOutList_sub P _ _ _
          _ = vacExpectBall P x r (flowEdgeOp0 P h x u) - E_r := by rw [hfix0]
      rw [hs1, hs0]; abel
    rw [hdiff]
    have htri : opNorm (vacExpectBall P x (r + 1) (flowEdgeOp0 P h x u - E_r) -
        vacExpectBall P x r (flowEdgeOp0 P h x u - E_r)) ≤
        2 * opNorm (flowEdgeOp0 P h x u - E_r) := by
      unfold vacExpectBall
      have h1 := opNorm_vacOutList_le P (Finset.univ \ ringBall P.L x (r + 1)).toList (flowEdgeOp0 P h x u - E_r)
      have h2 := opNorm_vacOutList_le P (Finset.univ \ ringBall P.L x r).toList (flowEdgeOp0 P h x u - E_r)
      have h3 := opNorm_sub_le (vacOutList P (Finset.univ \ ringBall P.L x (r + 1)).toList (flowEdgeOp0 P h x u - E_r))
        (vacOutList P (Finset.univ \ ringBall P.L x r).toList (flowEdgeOp0 P h x u - E_r))
      linarith
    have htwirl : opNorm (flowEdgeOp0 P h x u - E_r) ≤
        ∑ y ∈ Finset.univ \ ringBall P.L x r, siteCommNorm P.D y (flowEdgeOp P h x u) := by
      have h1 := opNorm_sub_traceOutList_le P.D hD (Finset.univ \ ringBall P.L x r).toList
        (Finset.nodup_toList _) (flowEdgeOp0 P h x u)
      rw [Finset.sum_map_toList] at h1
      have hc : ∀ y, siteCommNorm P.D y (flowEdgeOp0 P h x u) = siteCommNorm P.D y (flowEdgeOp P h x u) :=
        fun y => siteCommNorm_sub_scalar P.D y _ (flowEdgeOp P h x u)
      simp_rw [hc] at h1
      exact h1
    have hsum_L3 : ∑ y ∈ Finset.univ \ ringBall P.L x r, siteCommNorm P.D y (flowEdgeOp P h x u) ≤
        (1 / (((r + 1 : ℕ) : ℝ) ^ 3)) *
          ∑ y : Fin P.L, ((1 + (ringDist P.L x y : ℝ)) ^ 3) * siteCommNorm P.D y (flowEdgeOp P h x u) := by
      rw [Finset.mul_sum]
      refine le_trans (Finset.sum_le_sum (fun y hy => ?_))
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun y _ _ => mul_nonneg (by positivity) (mul_nonneg (by positivity) (siteCommNorm_nonneg P.D y _))))
      simp only [Finset.mem_sdiff, Finset.mem_univ, mem_ringBall, true_and, not_le] at hy
      have hr1 : ((r + 1 : ℕ) : ℝ) ≤ 1 + (ringDist P.L x y : ℝ) := by
        have hcast : ((r + 1 : ℕ) : ℝ) ≤ (ringDist P.L x y : ℝ) := by exact_mod_cast hy
        linarith
      have hpow : (((r + 1 : ℕ) : ℝ) ^ 3) ≤ (1 + (ringDist P.L x y : ℝ)) ^ 3 :=
        pow_le_pow_left₀ (by positivity) hr1 3
      have hdiv : (1 : ℝ) ≤ (1 / (((r + 1 : ℕ) : ℝ) ^ 3)) * (1 + (ringDist P.L x y : ℝ)) ^ 3 := by
        rw [one_div, ← div_eq_inv_mul, one_le_div (by positivity)]; exact hpow
      have hmul := mul_le_mul_of_nonneg_right hdiv (siteCommNorm_nonneg P.D y (flowEdgeOp P h x u))
      linarith
    have hmul := mul_le_mul_of_nonneg_left hAx_L3 (by positivity : (0 : ℝ) ≤ 1 / (((r + 1 : ℕ) : ℝ) ^ 3))
    have hring : 2 * (1 / (((r + 1 : ℕ) : ℝ) ^ 3) * (3 * P.ε * flowConstB P.M h)) =
        6 * P.ε * flowConstB P.M h / (((r + 1 : ℕ) : ℝ) ^ 3) := by ring
    linarith
  have hTshell_term : ∀ r : Fin (P.L / 2 + 1),
      |(star w ⬝ᵥ (Tshell r.val *ᵥ w)).re| ≤
        opNorm (Tshell r.val) *
          ∑ y ∈ ringBall P.L x r.val, (star w ⬝ᵥ (siteDefectOp P y *ᵥ w)).re := by
    intro r
    have hsupp : IsSupportedOn P.D (ringBall P.L x r.val) (Tshell r.val) := by
      cases hrv : r.val with
      | zero =>
        have h1 := isSupportedOn_vacOutList P (Finset.univ \ ringBall P.L x 0).toList (flowEdgeOp0 P h x u)
        have hset : Finset.univ \ (Finset.univ \ ringBall P.L x 0).toList.toFinset = ringBall P.L x 0 := by
          ext y; simp
        simpa [Tshell, vacExpectBall, hset] using h1
      | succ r' =>
        have h1 := isSupportedOn_vacOutList P (Finset.univ \ ringBall P.L x (r' + 1)).toList (flowEdgeOp0 P h x u)
        have h0 := isSupportedOn_vacOutList P (Finset.univ \ ringBall P.L x r').toList (flowEdgeOp0 P h x u)
        have hset1 : Finset.univ \ (Finset.univ \ ringBall P.L x (r' + 1)).toList.toFinset = ringBall P.L x (r' + 1) := by
          ext y; simp
        have hset0 : Finset.univ \ (Finset.univ \ ringBall P.L x r').toList.toFinset = ringBall P.L x r' := by
          ext y; simp
        rw [hset1] at h1; rw [hset0] at h0
        have hsub : ringBall P.L x r' ⊆ ringBall P.L x (r' + 1) := by
          intro y hy; rw [mem_ringBall] at hy ⊢; omega
        exact isSupportedOn_sub h1 (isSupportedOn_mono hsub h0)
    have hherm : (Tshell r.val).IsHermitian := by
      cases r.val with
      | zero => exact vacOutList_isHermitian P _ hAx0_herm
      | succ r' =>
        dsimp only [Tshell, vacExpectBall]
        rw [Matrix.IsHermitian, Matrix.conjTranspose_sub,
          (vacOutList_isHermitian P _ hAx0_herm).eq,
          (vacOutList_isHermitian P _ hAx0_herm).eq]
    have hvac : Tshell r.val *ᵥ P.omega = 0 := by
      cases r.val with
      | zero => exact vacOutList_mulVec_omega P _ hAx0_vac
      | succ r' =>
        dsimp only [Tshell, vacExpectBall]
        rw [Matrix.sub_mulVec, vacOutList_mulVec_omega P _ hAx0_vac,
          vacOutList_mulVec_omega P _ hAx0_vac, sub_self]
    exact abs_rayleigh_le_opNorm_mul_subset_defect P (ringBall P.L x r.val) hherm hsupp hvac w
  calc |(star w ⬝ᵥ (flowEdgeOp0 P h x u *ᵥ w)).re|
      = |∑ r : Fin (P.L / 2 + 1), (star w ⬝ᵥ (Tshell r.val *ᵥ w)).re| := by
          rw [← hsum_Tshell, Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum]
    _ ≤ ∑ r : Fin (P.L / 2 + 1), |(star w ⬝ᵥ (Tshell r.val *ᵥ w)).re| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ r : Fin (P.L / 2 + 1), opNorm (Tshell r.val) *
          ∑ y ∈ ringBall P.L x r.val, (star w ⬝ᵥ (siteDefectOp P y *ᵥ w)).re :=
        Finset.sum_le_sum (fun r _ => hTshell_term r)
    _ = opNorm (Tshell 0) * ∑ y ∈ ringBall P.L x 0, (star w ⬝ᵥ (siteDefectOp P y *ᵥ w)).re +
        ∑ r : Fin (P.L / 2), opNorm (Tshell (r.val + 1)) *
          ∑ y ∈ ringBall P.L x (r.val + 1), (star w ⬝ᵥ (siteDefectOp P y *ᵥ w)).re :=
        Fin.sum_univ_succ _
    _ ≤ 2 * P.ε * flowConstB P.M h * (star w ⬝ᵥ (siteDefectOp P x *ᵥ w)).re +
        ∑ r : Fin (P.L / 2), (6 * P.ε * flowConstB P.M h / (((r.val + 1 : ℕ) : ℝ) ^ 3)) *
          ∑ y ∈ ringBall P.L x (r.val + 1), (star w ⬝ᵥ (siteDefectOp P y *ᵥ w)).re := by
        refine add_le_add ?_ (Finset.sum_le_sum (fun r _ =>
          mul_le_mul_of_nonneg_right (hTr_norm r.val)
            (Finset.sum_nonneg (fun y _ => siteDefectOp_rayleigh_nonneg P y w))))
        rw [ringBall_zero, Finset.sum_singleton]
        exact mul_le_mul_of_nonneg_right hT0_norm (siteDefectOp_rayleigh_nonneg P x w)

private theorem flowEdgeOp0_sum_rayleigh_ge (P : ProductFrameRing) (hB : P.SatisfiesBounds)
    {h : ℝ} (hh : 0 < h) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (hstay : ∀ t ∈ Set.Icc (0 : ℝ) s, h < P.gap t)
    (h4000 : 4000 * P.ε * flowConstB P.M h < 1)
    {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) s)
    (w : ((y : Fin P.L) → Fin (P.D y)) → ℂ) :
    -(P.ε * flowConstB P.M h *
        (2 + 6 * ∑' r : ℕ, (2 * ((r : ℝ) + 1) + 1) / ((r : ℝ) + 1) ^ 3)) *
      (star w ⬝ᵥ (P.defectOp *ᵥ w)).re ≤
      (star w ⬝ᵥ ((∑ x : Fin P.L, flowEdgeOp0 P h x u) *ᵥ w)).re := by
  let hL0 : 0 < P.L := Nat.lt_of_lt_of_le (Nat.succ_pos 2) P.hL
  let R_rate : ℝ := P.ε * flowConstB P.M h *
    (2 + 6 * ∑' r : ℕ, (2 * ((r : ℝ) + 1) + 1) / ((r : ℝ) + 1) ^ 3)
  have hsum_abs : |(star w ⬝ᵥ ((∑ x : Fin P.L, flowEdgeOp0 P h x u) *ᵥ w)).re| ≤
      R_rate * (star w ⬝ᵥ (P.defectOp *ᵥ w)).re := by
    have hN_eq : (star w ⬝ᵥ (P.defectOp *ᵥ w)).re =
        ∑ y : Fin P.L, (star w ⬝ᵥ (siteDefectOp P y *ᵥ w)).re := by
      rw [defectOp_eq_sum_siteDefectOp, Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum]
    rw [hN_eq]
    calc |(star w ⬝ᵥ ((∑ x : Fin P.L, flowEdgeOp0 P h x u) *ᵥ w)).re|
        = |∑ x : Fin P.L, (star w ⬝ᵥ (flowEdgeOp0 P h x u *ᵥ w)).re| := by
            rw [Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum]
      _ ≤ ∑ x : Fin P.L, |(star w ⬝ᵥ (flowEdgeOp0 P h x u *ᵥ w)).re| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ x : Fin P.L,
            (2 * P.ε * flowConstB P.M h * (star w ⬝ᵥ (siteDefectOp P x *ᵥ w)).re +
            ∑ r : Fin (P.L / 2),
              (6 * P.ε * flowConstB P.M h / (((r.val + 1 : ℕ) : ℝ) ^ 3)) *
                ∑ y ∈ ringBall P.L x (r.val + 1), (star w ⬝ᵥ (siteDefectOp P y *ᵥ w)).re) :=
          Finset.sum_le_sum (fun x _ => flowEdgeOp0_rayleigh_bound P hB hh hs hstay h4000 hu x w)
      _ = 2 * P.ε * flowConstB P.M h * ∑ y : Fin P.L, (star w ⬝ᵥ (siteDefectOp P y *ᵥ w)).re +
          ∑ r : Fin (P.L / 2), (6 * P.ε * flowConstB P.M h / (((r.val + 1 : ℕ) : ℝ) ^ 3)) *
            ∑ y : Fin P.L, ((ringBall P.L y (r.val + 1)).card : ℝ) *
              (star w ⬝ᵥ (siteDefectOp P y *ᵥ w)).re := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm]
          congr 1
          refine Finset.sum_congr rfl (fun r _ => ?_)
          rw [← Finset.mul_sum]
          congr 1
          have h1 : ∀ x : Fin P.L,
              ∑ y ∈ ringBall P.L x (r.val + 1), (star w ⬝ᵥ (siteDefectOp P y *ᵥ w)).re =
              ∑ y : Fin P.L, if y ∈ ringBall P.L x (r.val + 1) then (star w ⬝ᵥ (siteDefectOp P y *ᵥ w)).re else 0 :=
            fun x => by rw [← Finset.sum_filter]; congr 1; ext y; simp
          simp_rw [h1]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun y _ => ?_)
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          have hcard : (Finset.univ.filter (fun x : Fin P.L => y ∈ ringBall P.L x (r.val + 1))).card =
              (ringBall P.L y (r.val + 1)).card :=
            congrArg Finset.card (by ext x; simp [mem_ringBall, ringDist_comm])
          rw [hcard]
      _ ≤ 2 * P.ε * flowConstB P.M h * ∑ y : Fin P.L, (star w ⬝ᵥ (siteDefectOp P y *ᵥ w)).re +
          (6 * P.ε * flowConstB P.M h *
            ∑ r ∈ Finset.range (P.L / 2),
              (2 * ((r : ℝ) + 1) + 1) / ((r : ℝ) + 1) ^ 3) *
            ∑ y : Fin P.L, (star w ⬝ᵥ (siteDefectOp P y *ᵥ w)).re := by
          refine add_le_add le_rfl ?_
          have hinner_le : ∀ r : Fin (P.L / 2),
              (6 * P.ε * flowConstB P.M h / (((r.val + 1 : ℕ) : ℝ) ^ 3)) *
                ∑ y : Fin P.L, ((ringBall P.L y (r.val + 1)).card : ℝ) *
                  (star w ⬝ᵥ (siteDefectOp P y *ᵥ w)).re ≤
              (6 * P.ε * flowConstB P.M h *
                ((2 * ((r.val : ℝ) + 1) + 1) / ((r.val : ℝ) + 1) ^ 3)) *
                ∑ y : Fin P.L, (star w ⬝ᵥ (siteDefectOp P y *ᵥ w)).re := by
            intro r
            have hB_pos : 0 ≤ flowConstB P.M h := le_of_lt (flowConstB_pos P.hM hh)
            have hsum_y :
                ∑ y : Fin P.L, ((ringBall P.L y (r.val + 1)).card : ℝ) *
                  (star w ⬝ᵥ (siteDefectOp P y *ᵥ w)).re ≤
                (2 * ((r.val : ℝ) + 1) + 1) * ∑ y : Fin P.L, (star w ⬝ᵥ (siteDefectOp P y *ᵥ w)).re := by
              rw [Finset.mul_sum]
              refine Finset.sum_le_sum (fun y _ =>
                mul_le_mul_of_nonneg_right ?_ (siteDefectOp_rayleigh_nonneg P y w))
              have hc : ((ringBall P.L y (r.val + 1)).card : ℝ) ≤ 2 * ((r.val + 1 : ℕ) : ℝ) + 1 := by
                exact_mod_cast card_ringBall_le hL0 y (r.val + 1)
              push_cast at hc; exact hc
            have hcoef_nn : 0 ≤ 6 * P.ε * flowConstB P.M h / (((r.val + 1 : ℕ) : ℝ) ^ 3) :=
              div_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 6) P.hε) hB_pos) (by positivity)
            have hmul := mul_le_mul_of_nonneg_left hsum_y hcoef_nn
            have hcast : (((r.val + 1 : ℕ) : ℝ) ^ 3) = ((r.val : ℝ) + 1) ^ 3 := by push_cast; ring
            have hring : (6 * P.ε * flowConstB P.M h / ((r.val : ℝ) + 1) ^ 3) *
                ((2 * ((r.val : ℝ) + 1) + 1) * ∑ y : Fin P.L, (star w ⬝ᵥ (siteDefectOp P y *ᵥ w)).re) =
                (6 * P.ε * flowConstB P.M h * ((2 * ((r.val : ℝ) + 1) + 1) / ((r.val : ℝ) + 1) ^ 3)) *
                  ∑ y : Fin P.L, (star w ⬝ᵥ (siteDefectOp P y *ᵥ w)).re := by ring
            rw [hcast] at hmul ⊢
            exact hmul.trans_eq hring
          calc _ ≤ ∑ r : Fin (P.L / 2),
                (6 * P.ε * flowConstB P.M h *
                  ((2 * ((r.val : ℝ) + 1) + 1) / ((r.val : ℝ) + 1) ^ 3)) *
                  ∑ y : Fin P.L, (star w ⬝ᵥ (siteDefectOp P y *ᵥ w)).re :=
                Finset.sum_le_sum (fun r _ => hinner_le r)
            _ = _ := by
                rw [← Finset.sum_mul, ← Finset.mul_sum]
                congr 2
                exact Fin.sum_univ_eq_sum_range (fun r : ℕ => (2 * ((r : ℝ) + 1) + 1) / ((r : ℝ) + 1) ^ 3) (P.L / 2)
      _ ≤ R_rate * ∑ y : Fin P.L, (star w ⬝ᵥ (siteDefectOp P y *ᵥ w)).re := by
          have hB_pos : 0 ≤ flowConstB P.M h := le_of_lt (flowConstB_pos P.hM hh)
          have hpart_le :
              ∑ r ∈ Finset.range (P.L / 2), (2 * ((r : ℝ) + 1) + 1) / ((r : ℝ) + 1) ^ 3 ≤
              ∑' r : ℕ, (2 * ((r : ℝ) + 1) + 1) / ((r : ℝ) + 1) ^ 3 :=
            defect_series_summable.sum_le_tsum (Finset.range (P.L / 2))
              (fun r _ => by positivity)
          have hN_nn : 0 ≤ ∑ y : Fin P.L, (star w ⬝ᵥ (siteDefectOp P y *ᵥ w)).re :=
            Finset.sum_nonneg (fun y _ => siteDefectOp_rayleigh_nonneg P y w)
          have hcoef_le :
              2 * P.ε * flowConstB P.M h +
              6 * P.ε * flowConstB P.M h *
                ∑ r ∈ Finset.range (P.L / 2), (2 * ((r : ℝ) + 1) + 1) / ((r : ℝ) + 1) ^ 3 ≤ R_rate := by
            dsimp only [R_rate]
            have hmul := mul_le_mul_of_nonneg_left hpart_le
              (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 6) P.hε) hB_pos)
            linarith
          have hmul := mul_le_mul_of_nonneg_right hcoef_le hN_nn
          linarith
  have hlow := (abs_le.mp hsum_abs).1
  linarith

/-- Construct `SpectralFlowODEHypothesis P h` given `P.SatisfiesBounds` and `0 < h`. -/
theorem spectralFlowODEHypothesis_unconditional (P : ProductFrameRing) (hB : P.SatisfiesBounds)
    (h : ℝ) (hh : 0 < h) :
    SpectralFlowODEHypothesis P h where
  he_cont := P.gap_continuousOn
  h_init := P.gap_zero_ge hB
  flow_deriv_bound := by
    intro s hs hstay h4000
    let R_rate : ℝ := P.ε * flowConstB P.M h *
      (2 + 6 * ∑' r : ℕ, (2 * ((r : ℝ) + 1) + 1) / ((r : ℝ) + 1) ^ 3)
    let φ : ℝ → ℝ := fun t => P.g - t * ((P.g / P.k) * R_rate)
    refine ⟨φ, (continuous_const.sub (continuous_id.mul continuous_const)).continuousOn,
      by simp [φ], ?_, fun t _ => ?_⟩
    · intro t ht
      by_cases hneg : 1 - t * R_rate / P.k ≤ 0
      · have hφ_eq : φ t = P.g * (1 - t * R_rate / P.k) := by
          dsimp only [φ]; field_simp [ne_of_gt P.hk]
        rw [hφ_eq]
        exact le_trans (mul_nonpos_of_nonneg_of_nonpos (le_of_lt P.hg) hneg) (P.gap_nonneg t)
      · push Not at hneg
        have hφ_eq : φ t = (1 - t * R_rate / P.k) * P.g := by
          dsimp only [φ]; field_simp [ne_of_gt P.hk]
        rw [hφ_eq]
        rcases flowUnitary_props P hh with ⟨hU0, _, _, hU_unit⟩
        refine P.gap_ge_of_unitary_lower_bound hB t (1 - t * R_rate / P.k) (le_of_lt hneg)
          (flowUnitary P h t) (hU_unit t).1 (hU_unit t).2 (fun w => ?_)
        let f_smooth : ℝ → ℝ := fun u =>
          (star w ⬝ᵥ (flowConjH P h u *ᵥ w)).re -
          (star P.omega ⬝ᵥ (flowConjH P h u *ᵥ P.omega)).re * vecNormSq w
        have hf_eq : ∀ u ∈ Set.Icc (0 : ℝ) s,
            (star w ⬝ᵥ ((flowUnitary P h u * (P.H u - (P.groundEnergy u : ℂ) • 1) * (flowUnitary P h u)ᴴ) *ᵥ w)).re =
            f_smooth u := by
          intro u hu
          have hM_eq :
              flowUnitary P h u * (P.H u - (P.groundEnergy u : ℂ) • 1) * (flowUnitary P h u)ᴴ =
              flowConjH P h u - (P.groundEnergy u : ℂ) • 1 := by
            dsimp only [flowConjH]
            rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
              (hU_unit u).1]
          rw [hM_eq, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
            dotProduct_smul, smul_eq_mul, star_dotProduct_self_eq, Complex.sub_re,
            Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_re,
            zero_mul, sub_zero]
          have hre := congrArg Complex.re (flowConjH_groundEnergy P hB hh hs hstay hu)
          simp only [Complex.ofReal_re] at hre
          rw [hre]
        have hf_deriv_all : ∀ u ∈ Set.Icc (0 : ℝ) s,
            HasDerivAt f_smooth
              ((star w ⬝ᵥ ((∑ x : Fin P.L, flowEdgeOp0 P h x u) *ᵥ w)).re) u := by
          intro u hu
          have hu1 : u ∈ Set.Icc (0 : ℝ) 1 := ⟨hu.1, le_trans hu.2 hs.2⟩
          let qform : (((y : Fin P.L) → Fin (P.D y)) → ℂ) →
              Matrix ((y : Fin P.L) → Fin (P.D y)) ((y : Fin P.L) → Fin (P.D y)) ℂ → ℝ :=
            fun v X => (star v ⬝ᵥ (X *ᵥ v)).re
          have hq_deriv : ∀ (v : ((y : Fin P.L) → Fin (P.D y)) → ℂ)
              (F' : Matrix ((y : Fin P.L) → Fin (P.D y)) ((y : Fin P.L) → Fin (P.D y)) ℂ)
              (hF : HasDerivAt (flowConjH P h) F' u),
              HasDerivAt (fun r => qform v (flowConjH P h r)) (qform v F') u := by
            intro v F' hF
            rw [hasDerivAt_iff_tendsto_slope_zero] at hF ⊢
            rw [Metric.tendsto_nhds] at hF ⊢
            intro ε hε
            filter_upwards [hF (ε / (vecNormSq v + 1)) (div_pos hε (by linarith [vecNormSq_nonneg v]))] with δ hδ
            rw [dist_eq_norm, l2_norm_eq_opNorm] at hδ
            rw [Real.dist_eq]
            have hlin : δ⁻¹ • (qform v (flowConjH P h (u + δ)) - qform v (flowConjH P h u)) - qform v F' =
                qform v (δ⁻¹ • (flowConjH P h (u + δ) - flowConjH P h u) - F') := by
              dsimp only [qform]
              have hreal : ∀ (r : ℝ) (X : Matrix _ _ ℂ),
                  (star v ⬝ᵥ ((r • X) *ᵥ v)).re = r * (star v ⬝ᵥ (X *ᵥ v)).re := by
                intro r X
                have hX : r • X = (r : ℂ) • X := by ext a b; simp [Complex.real_smul]
                rw [hX, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Complex.mul_re,
                  Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
              rw [Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re, hreal,
                Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re, smul_eq_mul]
            rw [hlin]
            have habs := abs_re_star_dotProduct_mulVec_le (δ⁻¹ • (flowConjH P h (u + δ) - flowConjH P h u) - F') v
            have hlt : opNorm (δ⁻¹ • (flowConjH P h (u + δ) - flowConjH P h u) - F') * vecNormSq v <
                (ε / (vecNormSq v + 1)) * (vecNormSq v + 1) := by
              calc opNorm _ * vecNormSq v
                  ≤ opNorm _ * (vecNormSq v + 1) := mul_le_mul_of_nonneg_left (by linarith) (opNorm_nonneg _)
                _ < (ε / (vecNormSq v + 1)) * (vecNormSq v + 1) :=
                    mul_lt_mul_of_pos_right hδ (by linarith [vecNormSq_nonneg v])
            rw [div_mul_cancel₀ _ (by linarith [vecNormSq_nonneg v])] at hlt
            exact lt_of_le_of_lt habs hlt
          have hd1 := hq_deriv w _ (flowConjH_deriv P hh hu1)
          have hd2 := (hq_deriv P.omega _ (flowConjH_deriv P hh hu1)).mul_const (vecNormSq w)
          have hsub := hd1.sub hd2
          have hval : qform w (flowUnitary P h u * filterOp h (P.H_isHermitian u) P.V * (flowUnitary P h u)ᴴ) -
              qform P.omega (flowUnitary P h u * filterOp h (P.H_isHermitian u) P.V * (flowUnitary P h u)ᴴ) * vecNormSq w =
              (star w ⬝ᵥ ((∑ x : Fin P.L, flowEdgeOp0 P h x u) *ᵥ w)).re := by
            have hFV : flowUnitary P h u * filterOp h (P.H_isHermitian u) P.V * (flowUnitary P h u)ᴴ =
                (P.cV : ℂ) • 1 + ∑ x : Fin P.L, flowEdgeOp P h x u := by
              unfold ProductFrameRing.V flowEdgeOp
              rw [filterOp_add hh, filterOp_scalar hh, filterOp_sum hh,
                Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
                (hU_unit u).1, Matrix.mul_sum, Matrix.sum_mul]
            have hAx0_sum :
                ∑ x : Fin P.L, flowEdgeOp0 P h x u =
                (∑ x : Fin P.L, flowEdgeOp P h x u) -
                (star P.omega ⬝ᵥ ((∑ x : Fin P.L, flowEdgeOp P h x u) *ᵥ P.omega)) • 1 := by
              unfold flowEdgeOp0
              rw [Finset.sum_sub_distrib, ← Finset.sum_smul, Matrix.sum_mulVec, dotProduct_sum]
            dsimp only [qform]
            rw [hFV, hAx0_sum]
            simp only [Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
              dotProduct_add, dotProduct_sub, dotProduct_smul, smul_eq_mul, star_dotProduct_self_eq,
              P.vecNormSq_omega, Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
              Complex.ofReal_im, mul_zero, sub_zero, mul_one]
            ring
          exact hsub.congr_deriv hval
        have hf0 : (star w ⬝ᵥ (P.G *ᵥ w)).re ≤ f_smooth 0 := by
          rw [← hf_eq 0 ⟨le_rfl, hs.1⟩]
          have hH0 : P.H 0 = P.G := by simp [ProductFrameRing.H]
          rw [hU0, hH0, P.groundEnergy_zero hB]
          simp
        have hfs_cont : ContinuousOn f_smooth (Set.Icc 0 t) :=
          fun u hu => (hf_deriv_all u ⟨hu.1, le_trans hu.2 ht.2⟩).continuousAt.continuousWithinAt
        have hint := lower_bound_of_deriv_ge ht.1 hfs_cont hf0
          (fun u hu => ⟨(star w ⬝ᵥ ((∑ x : Fin P.L, flowEdgeOp0 P h x u) *ᵥ w)).re,
            hf_deriv_all u ⟨le_of_lt hu.1, le_trans (le_of_lt hu.2) ht.2⟩,
            by simpa [neg_mul] using
              flowEdgeOp0_sum_rayleigh_ge P hB hh hs hstay h4000
                ⟨le_of_lt hu.1, le_trans (le_of_lt hu.2) ht.2⟩ w⟩)
        rw [← hf_eq t ht] at hint
        have hN_le_G : P.k * (star w ⬝ᵥ (P.defectOp *ᵥ w)).re ≤ (star w ⬝ᵥ (P.G *ᵥ w)).re := by
          have hpsd := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hB.defect_bound).2 w
          have hre := (Complex.le_def.mp hpsd).1
          rw [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul,
            Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
            Complex.zero_re] at hre
          linarith
        have hR_nn : 0 ≤ R_rate := by
          dsimp only [R_rate]
          have hB_nn := le_of_lt (flowConstB_pos P.hM hh)
          have htsum_nn : 0 ≤ ∑' r : ℕ, (2 * ((r : ℝ) + 1) + 1) / ((r : ℝ) + 1) ^ 3 :=
            tsum_nonneg (fun r => by positivity)
          exact mul_nonneg (mul_nonneg P.hε hB_nn) (by linarith)
        have hdiv_le : (star w ⬝ᵥ (P.defectOp *ᵥ w)).re ≤ (star w ⬝ᵥ (P.G *ᵥ w)).re / P.k := by
          rw [le_div_iff₀ P.hk]; linarith
        have hmul_tR : t * R_rate * (star w ⬝ᵥ (P.defectOp *ᵥ w)).re ≤
            t * R_rate * ((star w ⬝ᵥ (P.G *ᵥ w)).re / P.k) :=
          mul_le_mul_of_nonneg_left hdiv_le (mul_nonneg ht.1 hR_nn)
        have hring : (1 - t * R_rate / P.k) * (star w ⬝ᵥ (P.G *ᵥ w)).re =
            (star w ⬝ᵥ (P.G *ᵥ w)).re - t * R_rate * ((star w ⬝ᵥ (P.G *ᵥ w)).re / P.k) := by
          field_simp [ne_of_gt P.hk]
        linarith
    · refine ⟨-((P.g / P.k) * R_rate), ?_, le_of_eq (by dsimp only [R_rate]; ring)⟩
      have h1 : HasDerivAt φ (0 - 1 * ((P.g / P.k) * R_rate)) t :=
        (hasDerivAt_const t P.g).sub ((hasDerivAt_id t).mul_const ((P.g / P.k) * R_rate))
      simpa using h1

/-- **Theorem 4.1 (Effective dimension-independent perturbation bound in the product frame).** -/
theorem thm_4_1_effective_perturbation_stability_proof (P : ProductFrameRing)
    (hB : P.SatisfiesBounds) (h : ℝ) (hh : 0 < h) (hhg : h < P.g)
    (hsmall : P.ε * flowConstC P.M h < min 1 (P.k * (1 - h / P.g))) :
    ∀ s ∈ Set.Icc (0 : ℝ) 1,
      h < P.g * (1 - s * P.ε * flowConstC P.M h / P.k) ∧
      P.g * (1 - s * P.ε * flowConstC P.M h / P.k) ≤ P.gap s ∧
      0 < P.gap s :=
  thm_4_1_of_flow_ode P hB h hh hhg
    (spectralFlowODEHypothesis_unconditional P hB h hh) hsmall

end UniqueGroundState1DSpectralGap
