-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import UniqueGroundState1DSpectralGap.Proofs.Eq14_Compactness
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint

@[expose] public section

namespace UniqueGroundState1DSpectralGap

open scoped BigOperators Matrix ComplexOrder

/-! ## Section 3 Pure-Mathlib Deductions: Concrete Entropy/Overlap Properties & Ukai Effect Bounds

Proves **100% unconditionally in pure Mathlib** (zero external inputs):
1. **Concrete `InfiniteLineState` marginal properties (used in `UkaiFactorizationInput`):**
   - `intervalOverlap_nonneg_and_le_one`: `0 ≤ intervalOverlap ω N ∧ intervalOverlap ω N ≤ 1`
   - `blockEntropy_nonneg`: `0 ≤ blockEntropy ω j`
   - `blockEntropy_zero`: `blockEntropy ω 0 = 0`
2. **Section 3 Ukai Theorem 3.1 → binary measurement effect bounds (TeX 409–430):**
   Given commuting projections `L, R` (`L * L = L`, `Lᴴ = L`, `R * R = R`, `Rᴴ = R`, `L * R = R * L`),
   a contraction `B` (`(1 - Bᴴ * B).PosSemidef`), a vacuum projection `P` (`tr(ω P) = 1`),
   and a second density matrix `σ` agreeing with `ω` on `L` and `R` individually (`tr(σ L) = tr(ω L)`,
   `tr(σ R) = tr(ω R)`) with `(tr(σ P)).re = p_N`, if `‖B L R - P‖ ≤ ε` (`ε^2 • 1 - (B L R - P)ᴴ (B L R - P) ≥ 0`),
   then for the binary effect `E = Bᴴ * B`:
   - `1 - 2 * ε ≤ (tr(ω (L * R))).re` and `(tr(σ (1 - L * R))).re ≤ 4 * ε`,
   - `1 - ε - Real.sqrt (2 * ε) ≤ Real.sqrt (tr(ω E)).re`,
   - `Real.sqrt (tr(σ E)).re ≤ Real.sqrt p_N + ε + 2 * Real.sqrt ε`! -/

/-! ### Part 1: Unconditional `intervalOverlap` and `blockEntropy` properties for ANY `InfiniteLineState` -/

private theorem stateDensityMatrix_eigenvalues_props {d : ℕ} (ω : InfiniteLineState d) (a : ℤ) (m : ℕ) :
    let hH := stateDensityMatrix_isHermitian ω a m
    (∀ i, 0 ≤ hH.eigenvalues₀ i ∧ hH.eigenvalues₀ i ≤ 1) ∧
    (∑ i : Fin (Fintype.card (Fin m → Fin d)), hH.eigenvalues₀ i = 1) := by
  intro hH
  have hdens := stateDensityMatrix_isDensityMatrix ω a m
  have hnn : ∀ i, 0 ≤ hH.eigenvalues₀ i := by
    intro i
    let e : (Fin m → Fin d) ≃ Fin (Fintype.card (Fin m → Fin d)) :=
      (Fintype.equivOfCardEq (Fintype.card_fin _)).symm
    have heq : hH.eigenvalues₀ i = hH.eigenvalues (e.symm i) := by
      change hH.eigenvalues₀ i = hH.eigenvalues₀ (e (e.symm i))
      simp
    rw [heq]
    exact hdens.1.eigenvalues_nonneg (e.symm i)
  have hsum : ∑ i : Fin (Fintype.card (Fin m → Fin d)), hH.eigenvalues₀ i = 1 := by
    let e : (Fin m → Fin d) ≃ Fin (Fintype.card (Fin m → Fin d)) :=
      (Fintype.equivOfCardEq (Fintype.card_fin _)).symm
    have htr := hH.trace_eq_sum_eigenvalues
    rw [hdens.2] at htr
    have hre := congrArg Complex.re htr
    have hre' : ∑ k : Fin m → Fin d, hH.eigenvalues k = 1 := by
      simp only [Complex.one_re, Complex.re_sum] at hre
      rw [hre]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      exact (Complex.ofReal_re (hH.eigenvalues k)).symm
    have hbij : ∑ i : Fin (Fintype.card (Fin m → Fin d)), hH.eigenvalues₀ i =
        ∑ k : Fin m → Fin d, hH.eigenvalues k := by
      symm
      exact Fintype.sum_bijective e e.bijective _ _ (fun _ => rfl)
    rw [hbij, hre']
  refine ⟨fun i => ⟨hnn i, ?_⟩, hsum⟩
  have hle := Finset.single_le_sum (f := fun j => hH.eigenvalues₀ j) (fun j _ => hnn j) (Finset.mem_univ i)
  linarith

/-- **Unconditional pure-Mathlib overlap range:** `0 ≤ intervalOverlap ω N ≤ 1` for every state `ω`. -/
theorem intervalOverlap_nonneg_and_le_one {d : ℕ} (ω : InfiniteLineState d) (N : ℕ) :
    0 ≤ intervalOverlap ω N ∧ intervalOverlap ω N ≤ 1 := by
  obtain ⟨heig, hsum⟩ := stateDensityMatrix_eigenvalues_props ω 1 N
  unfold intervalOverlap
  constructor
  · exact Finset.sum_nonneg (fun i _ => pow_nonneg (heig i).1 3)
  · calc ∑ i, ((stateDensityMatrix_isHermitian ω 1 N).eigenvalues₀ i) ^ 3
        ≤ ∑ i, (stateDensityMatrix_isHermitian ω 1 N).eigenvalues₀ i := by
          refine Finset.sum_le_sum (fun i _ => ?_)
          have h0 := (heig i).1
          have h1 := (heig i).2
          nlinarith [sq_nonneg ((stateDensityMatrix_isHermitian ω 1 N).eigenvalues₀ i)]
      _ = 1 := hsum

/-- **Unconditional pure-Mathlib block entropy nonnegativity:** `0 ≤ blockEntropy ω j` for every `ω, j`. -/
theorem blockEntropy_nonneg {d : ℕ} (ω : InfiniteLineState d) (j : ℕ) :
    0 ≤ blockEntropy ω j := by
  obtain ⟨heig, _⟩ := stateDensityMatrix_eigenvalues_props ω 1 j
  unfold blockEntropy
  rw [neg_nonneg]
  refine Finset.sum_nonpos (fun i _ => ?_)
  dsimp only
  split_ifs with hpos
  · exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt hpos) (Real.log_nonpos (le_of_lt hpos) (heig i).2)
  · exact le_rfl

/-- **Unconditional pure-Mathlib empty-block entropy:** `blockEntropy ω 0 = 0` for every state `ω`. -/
theorem blockEntropy_zero {d : ℕ} (ω : InfiniteLineState d) :
    blockEntropy ω 0 = 0 := by
  obtain ⟨_, hsum⟩ := stateDensityMatrix_eigenvalues_props ω 1 0
  unfold blockEntropy
  have hcard : Fintype.card (Fin 0 → Fin d) = 1 := by simp
  have h0 : ∀ i : Fin (Fintype.card (Fin 0 → Fin d)),
      (stateDensityMatrix_isHermitian ω 1 0).eigenvalues₀ i = 1 := by
    intro i
    have huniq : Finset.univ = ({i} : Finset (Fin (Fintype.card (Fin 0 → Fin d)))) := by
      ext j; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      apply Fin.ext; have := i.isLt; have := j.isLt; omega
    rw [huniq, Finset.sum_singleton] at hsum
    exact hsum
  simp only [h0, zero_lt_one, ↓reduceIte, Real.log_one, mul_zero, Finset.sum_const_zero, neg_zero]

/-! ### Part 2: State Seminorm `‖X‖_ρ = √(Tr(ρ Xᴴ X))`, Cauchy–Schwarz & Ukai Effect Bounds -/

private theorem trace_posSemidef_mul_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ A : Matrix ι ι ℂ} (hρ : ρ.PosSemidef) (hA : A.PosSemidef) :
    (Matrix.trace (ρ * A)).im = 0 ∧ 0 ≤ (Matrix.trace (ρ * A)).re := by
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
  rw [htr, Complex.im_sum, Complex.re_sum]
  have hterm : ∀ k, (((hH.eigenvalues k : ℝ) : ℂ) *
      (star (fun σ => U σ k) ⬝ᵥ (A *ᵥ (fun σ => U σ k)))).im = 0 ∧
      0 ≤ (((hH.eigenvalues k : ℝ) : ℂ) *
      (star (fun σ => U σ k) ⬝ᵥ (A *ᵥ (fun σ => U σ k)))).re := by
    intro k
    have hq := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hA).2 (fun σ => U σ k)
    rw [Complex.le_def] at hq
    rw [Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, ← hq.2]
    exact ⟨by simp, by simp; exact mul_nonneg (hρ.eigenvalues_nonneg k) hq.1⟩
  exact ⟨Finset.sum_eq_zero (fun k _ => (hterm k).1), Finset.sum_nonneg (fun k _ => (hterm k).2)⟩

/-- State seminorm `‖X‖_ρ = √(Tr(ρ Xᴴ X).re)`. -/
noncomputable def stateSemiNorm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ X : Matrix ι ι ℂ) : ℝ :=
  Real.sqrt (Matrix.trace (ρ * (Xᴴ * X))).re

/-- Cauchy–Schwarz inequality for `Tr(ρ Xᴴ Y)` with any `PosSemidef` matrix `ρ`. -/
theorem state_cauchy_schwarz {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ : Matrix ι ι ℂ} (hρ : ρ.PosSemidef) (X Y : Matrix ι ι ℂ) :
    ‖Matrix.trace (ρ * (Xᴴ * Y))‖ ≤ stateSemiNorm ρ X * stateSemiNorm ρ Y := by
  let a : ℝ := (Matrix.trace (ρ * (Xᴴ * X))).re
  let b : ℝ := (Matrix.trace (ρ * (Yᴴ * Y))).re
  have ha : 0 ≤ a := (trace_posSemidef_mul_nonneg hρ (Matrix.posSemidef_conjTranspose_mul_self X)).2
  have hb : 0 ≤ b := (trace_posSemidef_mul_nonneg hρ (Matrix.posSemidef_conjTranspose_mul_self Y)).2
  let c : ℂ := Matrix.trace (ρ * (Xᴴ * Y))
  have hsym : Matrix.trace (ρ * (Yᴴ * X)) = star c := by
    dsimp only [c]
    have htr : Matrix.trace (ρ * (Xᴴ * Y)) = star (Matrix.trace ((ρ * (Xᴴ * Y))ᴴ)) := by
      simp only [Matrix.trace, Matrix.diag, Matrix.conjTranspose_apply, star_sum, star_star]
    rw [htr, star_star, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, hρ.isHermitian.eq, Matrix.trace_mul_comm]
  by_cases hc : c = 0
  · change ‖c‖ ≤ stateSemiNorm ρ X * stateSemiNorm ρ Y
    rw [hc, norm_zero]
    exact mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  · let v : ℂ := c / (‖c‖ : ℂ)
    have hne : (‖c‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hc)
    have hv_mul : star v * c = (‖c‖ : ℂ) := by
      dsimp only [v]
      rw [star_div₀, Complex.star_def, Complex.conj_ofReal, div_mul_eq_mul_div,
        Complex.conj_mul', ← Complex.ofReal_pow]
      push_cast; field_simp [hne]
    have hv_sq : star v * v = 1 := by
      dsimp only [v]
      rw [star_div₀, Complex.star_def, Complex.conj_ofReal, div_mul_div_comm,
        Complex.conj_mul', ← Complex.ofReal_pow]
      push_cast; field_simp [hne]
    have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * a - 2 * t * ‖c‖ + b := by
      intro t
      let Z : Matrix ι ι ℂ := ((t : ℂ) * v) • X - Y
      have hZ_nn := (trace_posSemidef_mul_nonneg hρ (Matrix.posSemidef_conjTranspose_mul_self Z)).2
      have hZ_exp : Matrix.trace (ρ * (Zᴴ * Z)) =
          ((t ^ 2 : ℝ) : ℂ) * Matrix.trace (ρ * (Xᴴ * X)) -
          ((2 * t * ‖c‖ : ℝ) : ℂ) + Matrix.trace (ρ * (Yᴴ * Y)) := by
        have hmul : Zᴴ * Z =
            ((t ^ 2 : ℝ) : ℂ) • (Xᴴ * X) - ((t : ℂ) * star v) • (Xᴴ * Y) -
            ((t : ℂ) * v) • (Yᴴ * X) + Yᴴ * Y := by
          dsimp only [Z]
          rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.sub_mul, Matrix.mul_sub,
            Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
            smul_smul, star_mul, Complex.star_def, Complex.conj_ofReal]
          have hcoef : (starRingEnd ℂ) v * (t : ℂ) * ((t : ℂ) * v) = ((t ^ 2 : ℝ) : ℂ) := by
            have : (starRingEnd ℂ) v * (t : ℂ) * ((t : ℂ) * v) = (t : ℂ) * (t : ℂ) * (star v * v) := by
              rw [Complex.star_def]; ring
            rw [this, hv_sq, mul_one, Complex.ofReal_pow, sq]
          have h1 : (starRingEnd ℂ) v * (t : ℂ) = (t : ℂ) * (starRingEnd ℂ) v := by ring
          rw [hcoef, h1]
          abel
        rw [hmul, Matrix.mul_add, Matrix.mul_sub, Matrix.mul_sub, Matrix.trace_add, Matrix.trace_sub,
          Matrix.trace_sub, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_smul,
          Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
        change ((t ^ 2 : ℝ) : ℂ) * Matrix.trace (ρ * (Xᴴ * X)) -
            (t : ℂ) * star v * c - (t : ℂ) * v * Matrix.trace (ρ * (Yᴴ * X)) +
            Matrix.trace (ρ * (Yᴴ * Y)) = _
        rw [hsym]
        have h2 : (t : ℂ) * star v * c = (t : ℂ) * (‖c‖ : ℂ) := by rw [mul_assoc, hv_mul]
        have h3 : (t : ℂ) * v * star c = (t : ℂ) * (‖c‖ : ℂ) := by
          have : v * star c = star (star v * c) := by simp [mul_comm]
          rw [mul_assoc, this, hv_mul, Complex.star_def, Complex.conj_ofReal]
        rw [h2, h3]; push_cast; ring
      rw [hZ_exp] at hZ_nn
      simp only [Complex.add_re, Complex.sub_re, Complex.re_ofReal_mul, Complex.ofReal_re] at hZ_nn
      exact hZ_nn
    have hsq_le : ‖c‖ ^ 2 ≤ a * b := by
      rcases eq_or_lt_of_le ha with ha0 | ha_pos
      · exfalso
        have hcn : 0 < ‖c‖ := norm_pos_iff.mpr hc
        have h1 := hquad ((b + 1) / (2 * ‖c‖))
        rw [← ha0, mul_zero, zero_sub] at h1
        have heq : 2 * ((b + 1) / (2 * ‖c‖)) * ‖c‖ = b + 1 := by field_simp [ne_of_gt hcn]
        linarith
      · have h1 := hquad (‖c‖ / a)
        have heq : (‖c‖ / a) ^ 2 * a - 2 * (‖c‖ / a) * ‖c‖ = -(‖c‖ ^ 2 / a) := by
          field_simp [ne_of_gt ha_pos]; ring
        rw [heq] at h1
        have h2 : ‖c‖ ^ 2 / a ≤ b := by linarith
        linarith [(div_le_iff₀ ha_pos).mp h2]
    have hprod : (stateSemiNorm ρ X * stateSemiNorm ρ Y) ^ 2 = a * b := by
      unfold stateSemiNorm
      rw [mul_pow, Real.sq_sqrt ha, Real.sq_sqrt hb]
    exact le_of_sq_le_sq (by linarith) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

/-- Triangle inequality for the state seminorm `‖X + Y‖_ρ ≤ ‖X‖_ρ + ‖Y‖_ρ`. -/
theorem stateSemiNorm_add_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ : Matrix ι ι ℂ} (hρ : ρ.PosSemidef) (X Y : Matrix ι ι ℂ) :
    stateSemiNorm ρ (X + Y) ≤ stateSemiNorm ρ X + stateSemiNorm ρ Y := by
  have ha : 0 ≤ (Matrix.trace (ρ * (Xᴴ * X))).re :=
    (trace_posSemidef_mul_nonneg hρ (Matrix.posSemidef_conjTranspose_mul_self X)).2
  have hb : 0 ≤ (Matrix.trace (ρ * (Yᴴ * Y))).re :=
    (trace_posSemidef_mul_nonneg hρ (Matrix.posSemidef_conjTranspose_mul_self Y)).2
  have hab : 0 ≤ (Matrix.trace (ρ * ((X + Y)ᴴ * (X + Y)))).re :=
    (trace_posSemidef_mul_nonneg hρ (Matrix.posSemidef_conjTranspose_mul_self (X + Y))).2
  have hsym : Matrix.trace (ρ * (Yᴴ * X)) = star (Matrix.trace (ρ * (Xᴴ * Y))) := by
    have htr : Matrix.trace (ρ * (Xᴴ * Y)) = star (Matrix.trace ((ρ * (Xᴴ * Y))ᴴ)) := by
      simp only [Matrix.trace, Matrix.diag, Matrix.conjTranspose_apply, star_sum, star_star]
    rw [htr, star_star, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, hρ.isHermitian.eq, Matrix.trace_mul_comm]
  have hexp : (Matrix.trace (ρ * ((X + Y)ᴴ * (X + Y)))).re =
      (Matrix.trace (ρ * (Xᴴ * X))).re + 2 * (Matrix.trace (ρ * (Xᴴ * Y))).re +
      (Matrix.trace (ρ * (Yᴴ * Y))).re := by
    have hmul : (X + Y)ᴴ * (X + Y) = Xᴴ * X + Xᴴ * Y + Yᴴ * X + Yᴴ * Y := by
      rw [Matrix.conjTranspose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]; abel
    rw [hmul, Matrix.mul_add, Matrix.mul_add, Matrix.mul_add,
      Matrix.trace_add, Matrix.trace_add, Matrix.trace_add, hsym]
    simp only [Complex.add_re, Complex.star_def, Complex.conj_re]; ring
  have hcs := state_cauchy_schwarz hρ X Y
  have hre_le : (Matrix.trace (ρ * (Xᴴ * Y))).re ≤ stateSemiNorm ρ X * stateSemiNorm ρ Y :=
    le_trans (le_trans (le_abs_self _) (Complex.abs_re_le_norm _)) hcs
  have hsq : stateSemiNorm ρ (X + Y) ^ 2 ≤ (stateSemiNorm ρ X + stateSemiNorm ρ Y) ^ 2 := by
    unfold stateSemiNorm at hre_le ⊢
    rw [Real.sq_sqrt hab, add_sq, Real.sq_sqrt ha, Real.sq_sqrt hb, hexp]
    linarith
  exact le_of_sq_le_sq hsq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

/-- Contraction monotonicity for `stateSemiNorm`: if `Bᴴ * B ≤ 1`, then `‖B * X‖_ρ ≤ ‖X‖_ρ`. -/
theorem stateSemiNorm_mul_le_of_contraction {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ B : Matrix ι ι ℂ} (hρ : ρ.PosSemidef) (hB : ((1 : Matrix ι ι ℂ) - Bᴴ * B).PosSemidef)
    (X : Matrix ι ι ℂ) :
    stateSemiNorm ρ (B * X) ≤ stateSemiNorm ρ X := by
  have hdiff : (Xᴴ * X - (B * X)ᴴ * (B * X)).PosSemidef := by
    have heq : Xᴴ * X - (B * X)ᴴ * (B * X) = Xᴴ * (1 - Bᴴ * B) * X := by
      rw [Matrix.conjTranspose_mul]
      noncomm_ring
    rw [heq]
    exact hB.conjTranspose_mul_mul_same X
  have hnn := (trace_posSemidef_mul_nonneg hρ hdiff).2
  rw [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re] at hnn
  exact Real.sqrt_le_sqrt (by linarith)

/-- **Section 3 Ukai Effect Seminorm Bounds (TeX 409–430, 100% pure Mathlib):**
From Ukai Theorem 3.1's operator factorization `‖B L R - P‖ ≤ ε` (`ε^2 • 1 - (B L R - P)ᴴ (B L R - P) ≥ 0`),
with commuting projections `L, R`, contraction `B`, vacuum projection `P` (`tr(ω P) = 1`, `tr(σ P).re = p_N`),
and `σ` agreeing with `ω` on `L` and `R` individually (`tr(σ L) = tr(ω L)`, `tr(σ R) = tr(ω R)`):
derives the exact Section 3 measurement bounds for `E = Bᴴ * B`:
1. `1 - 2 * ε ≤ (tr(ω (L * R))).re` and `(tr(σ (1 - L * R))).re ≤ 4 * ε`;
2. `1 - ε - Real.sqrt (2 * ε) ≤ Real.sqrt (tr(ω E)).re`;
3. `Real.sqrt (tr(σ E)).re ≤ Real.sqrt p_N + ε + 2 * Real.sqrt ε`! -/
theorem ukai_effect_bounds_of_factorization {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ω σ L R B P : Matrix ι ι ℂ} {ε p_N : ℝ}
    (hω_psd : ω.PosSemidef) (hω_tr : Matrix.trace ω = 1)
    (hσ_psd : σ.PosSemidef) (hσ_tr : Matrix.trace σ = 1)
    (hL_idem : L * L = L) (hL_herm : Lᴴ = L)
    (hR_idem : R * R = R) (hR_herm : Rᴴ = R)
    (hLR_comm : L * R = R * L)
    (hB_contr : ((1 : Matrix ι ι ℂ) - Bᴴ * B).PosSemidef)
    (hP_idem : P * P = P) (hP_herm : Pᴴ = P)
    (hωP : Matrix.trace (ω * P) = 1)
    (hσP : (Matrix.trace (σ * P)).re = p_N)
    (hσL : Matrix.trace (σ * L) = Matrix.trace (ω * L))
    (hσR : Matrix.trace (σ * R) = Matrix.trace (ω * R))
    (hε_nn : 0 ≤ ε)
    (hUkai : (((ε ^ 2 : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) - (B * L * R - P)ᴴ * (B * L * R - P)).PosSemidef) :
    let E := Bᴴ * B
    (1 - 2 * ε ≤ (Matrix.trace (ω * (L * R))).re) ∧
    ((Matrix.trace (σ * (1 - L * R))).re ≤ 4 * ε) ∧
    (1 - ε - Real.sqrt (2 * ε) ≤ Real.sqrt (Matrix.trace (ω * E)).re) ∧
    (Real.sqrt (Matrix.trace (σ * E)).re ≤ Real.sqrt p_N + ε + 2 * Real.sqrt ε) := by
  intro E
  -- Helper: `‖B * L * R - P‖_ρ ≤ ε` for any density matrix `ρ`.
  have herr_le : ∀ {ρ : Matrix ι ι ℂ}, ρ.PosSemidef → Matrix.trace ρ = 1 →
      stateSemiNorm ρ (B * L * R - P) ≤ ε := by
    intro ρ hρ hρ_tr
    have hnn := (trace_posSemidef_mul_nonneg hρ hUkai).2
    rw [Matrix.mul_sub, Matrix.trace_sub, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul,
      hρ_tr, smul_eq_mul, mul_one, Complex.sub_re, Complex.ofReal_re] at hnn
    unfold stateSemiNorm
    exact Real.sqrt_le_iff.mpr ⟨hε_nn, by linarith⟩
  -- Helper: `L * R` and `1 - L * R` are orthogonal projections!
  have hLR_idem : (L * R) * (L * R) = L * R := by
    calc (L * R) * (L * R) = L * (R * L) * R := by simp only [Matrix.mul_assoc]
      _ = L * (L * R) * R := by rw [hLR_comm]
      _ = (L * L) * (R * R) := by simp only [Matrix.mul_assoc]
      _ = L * R := by rw [hL_idem, hR_idem]
  have hLR_herm : (L * R)ᴴ = L * R := by
    rw [Matrix.conjTranspose_mul, hR_herm, hL_herm, ← hLR_comm]
  have h1LR_idem : (1 - L * R) * (1 - L * R) = 1 - L * R := by
    calc (1 - L * R) * (1 - L * R) = 1 - L * R - L * R + (L * R) * (L * R) := by noncomm_ring
      _ = 1 - L * R := by rw [hLR_idem]; abel
  have h1LR_herm : (1 - L * R)ᴴ = 1 - L * R := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hLR_herm]
  -- Step 1: `1 - ε ≤ ‖B * L * R‖_ω ≤ ‖L * R‖_ω`, hence `1 - 2ε ≤ tr(ω (L * R)).re`.
  have hP_norm_ω : stateSemiNorm ω P = 1 := by
    unfold stateSemiNorm; rw [hP_herm, hP_idem, hωP, Complex.one_re, Real.sqrt_one]
  have hBLR_lb : 1 - ε ≤ stateSemiNorm ω (B * L * R) := by
    have htri := stateSemiNorm_add_le hω_psd (B * L * R) (P - B * L * R)
    have hsum : B * L * R + (P - B * L * R) = P := by abel
    have hneg : stateSemiNorm ω (P - B * L * R) = stateSemiNorm ω (B * L * R - P) := by
      unfold stateSemiNorm
      have heq : (P - B * L * R)ᴴ * (P - B * L * R) = (B * L * R - P)ᴴ * (B * L * R - P) := by
        rw [show P - B * L * R = -(B * L * R - P) by abel, Matrix.conjTranspose_neg,
          Matrix.neg_mul, Matrix.mul_neg, neg_neg]
      rw [heq]
    rw [hsum, hP_norm_ω, hneg] at htri
    linarith [herr_le hω_psd hω_tr]
  have hLR_lb : 1 - ε ≤ stateSemiNorm ω (L * R) := by
    have hcontr := stateSemiNorm_mul_le_of_contraction hω_psd hB_contr (L * R)
    rw [← Matrix.mul_assoc] at hcontr
    linarith
  have hωLR_ge : 1 - 2 * ε ≤ (Matrix.trace (ω * (L * R))).re := by
    have hLR_sq : (Matrix.trace (ω * ((L * R)ᴴ * (L * R)))).re = (Matrix.trace (ω * (L * R))).re := by
      rw [hLR_herm, hLR_idem]
    have hnn : 0 ≤ (Matrix.trace (ω * (L * R))).re := by
      rw [← hLR_sq]; exact (trace_posSemidef_mul_nonneg hω_psd (Matrix.posSemidef_conjTranspose_mul_self _)).2
    by_cases hε1 : 1 ≤ ε
    · linarith
    · have h1 : (1 - ε) ^ 2 ≤ (stateSemiNorm ω (L * R)) ^ 2 := by
        have hpos : 0 ≤ 1 - ε := by linarith
        exact pow_le_pow_left₀ hpos hLR_lb 2
      unfold stateSemiNorm at h1
      rw [hLR_sq, Real.sq_sqrt hnn] at h1
      nlinarith [sq_nonneg ε]
  have hω1LR_le : (Matrix.trace (ω * (1 - L * R))).re ≤ 2 * ε := by
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.trace_sub, hω_tr, Complex.sub_re, Complex.one_re]
    linarith
  -- Step 2: `tr(σ (1 - L * R)).re ≤ 4 * ε`.
  have hL_ge_LR : (L - L * R).PosSemidef := by
    have heq : L - L * R = (L * (1 - R))ᴴ * (L * (1 - R)) := by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hL_herm, hR_herm]
      have hcomm : (1 - R) * L = L * (1 - R) := by
        calc (1 - R) * L = L - R * L := by noncomm_ring
          _ = L - L * R := by rw [hLR_comm]
          _ = L * (1 - R) := by noncomm_ring
      have h1R : (1 - R) * (1 - R) = 1 - R := by
        calc (1 - R) * (1 - R) = 1 - R - R + R * R := by noncomm_ring
          _ = 1 - R := by rw [hR_idem]; abel
      calc L - L * R = L * (1 - R) := by noncomm_ring
        _ = (1 - R) * L := hcomm.symm
        _ = ((1 - R) * (1 - R)) * (L * L) := by rw [h1R, hL_idem]
        _ = (1 - R) * ((1 - R) * L) * L := by simp only [Matrix.mul_assoc]
        _ = (1 - R) * (L * (1 - R)) * L := by rw [hcomm]
        _ = (1 - R) * L * ((1 - R) * L) := by simp only [Matrix.mul_assoc]
        _ = (1 - R) * L * (L * (1 - R)) := by rw [hcomm]
    rw [heq]; exact Matrix.posSemidef_conjTranspose_mul_self _
  have hR_ge_LR : (R - L * R).PosSemidef := by
    have heq : R - L * R = (R * (1 - L))ᴴ * (R * (1 - L)) := by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hL_herm, hR_herm]
      have hcomm : (1 - L) * R = R * (1 - L) := by
        calc (1 - L) * R = R - L * R := by noncomm_ring
          _ = R - R * L := by rw [hLR_comm]
          _ = R * (1 - L) := by noncomm_ring
      have h1L : (1 - L) * (1 - L) = 1 - L := by
        calc (1 - L) * (1 - L) = 1 - L - L + L * L := by noncomm_ring
          _ = 1 - L := by rw [hL_idem]; abel
      calc R - L * R = (1 - L) * R := by noncomm_ring
        _ = ((1 - L) * (1 - L)) * (R * R) := by rw [h1L, hR_idem]
        _ = (1 - L) * ((1 - L) * R) * R := by simp only [Matrix.mul_assoc]
        _ = (1 - L) * (R * (1 - L)) * R := by rw [hcomm]
        _ = (1 - L) * R * ((1 - L) * R) := by simp only [Matrix.mul_assoc]
        _ = (1 - L) * R * (R * (1 - L)) := by rw [hcomm]
    rw [heq]; exact Matrix.posSemidef_conjTranspose_mul_self _
  have hω1L_le : (Matrix.trace (ω * (1 - L))).re ≤ 2 * ε := by
    have hnn := (trace_posSemidef_mul_nonneg hω_psd hL_ge_LR).2
    rw [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re] at hnn
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.trace_sub, hω_tr, Complex.sub_re, Complex.one_re]
    linarith
  have hω1R_le : (Matrix.trace (ω * (1 - R))).re ≤ 2 * ε := by
    have hnn := (trace_posSemidef_mul_nonneg hω_psd hR_ge_LR).2
    rw [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re] at hnn
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.trace_sub, hω_tr, Complex.sub_re, Complex.one_re]
    linarith
  have hσ1LR_le : (Matrix.trace (σ * (1 - L * R))).re ≤ 4 * ε := by
    have hdiff_psd : ((1 - L) + (1 - R) - (1 - L * R)).PosSemidef := by
      have heq : (1 - L) + (1 - R) - (1 - L * R) = ((1 - L) * (1 - R))ᴴ * ((1 - L) * (1 - R)) := by
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_sub, Matrix.conjTranspose_sub,
          Matrix.conjTranspose_one, hL_herm, hR_herm]
        have hcomm : (1 - R) * (1 - L) = (1 - L) * (1 - R) := by
          calc (1 - R) * (1 - L) = 1 - R - L + R * L := by noncomm_ring
            _ = 1 - R - L + L * R := by rw [hLR_comm]
            _ = (1 - L) * (1 - R) := by noncomm_ring
        have h1L : (1 - L) * (1 - L) = 1 - L := by
          calc (1 - L) * (1 - L) = 1 - L - L + L * L := by noncomm_ring
            _ = 1 - L := by rw [hL_idem]; abel
        have h1R : (1 - R) * (1 - R) = 1 - R := by
          calc (1 - R) * (1 - R) = 1 - R - R + R * R := by noncomm_ring
            _ = 1 - R := by rw [hR_idem]; abel
        calc (1 - L) + (1 - R) - (1 - L * R)
            = (1 - L) * (1 - R) := by noncomm_ring
          _ = ((1 - L) * (1 - L)) * ((1 - R) * (1 - R)) := by rw [h1L, h1R]
          _ = (1 - L) * ((1 - L) * (1 - R)) * (1 - R) := by simp only [Matrix.mul_assoc]
          _ = (1 - L) * ((1 - R) * (1 - L)) * (1 - R) := by rw [hcomm]
          _ = ((1 - L) * (1 - R)) * ((1 - L) * (1 - R)) := by simp only [Matrix.mul_assoc]
          _ = (1 - R) * (1 - L) * ((1 - L) * (1 - R)) := by rw [hcomm]
      rw [heq]; exact Matrix.posSemidef_conjTranspose_mul_self _
    have hnn := (trace_posSemidef_mul_nonneg hσ_psd hdiff_psd).2
    rw [Matrix.mul_sub, Matrix.mul_add, Matrix.trace_sub, Matrix.trace_add,
      Complex.sub_re, Complex.add_re] at hnn
    have hσ1L : Matrix.trace (σ * (1 - L)) = Matrix.trace (ω * (1 - L)) := by
      rw [Matrix.mul_sub, Matrix.mul_one, Matrix.trace_sub, hσ_tr, hσL,
        Matrix.mul_sub, Matrix.mul_one, Matrix.trace_sub, hω_tr]
    have hσ1R : Matrix.trace (σ * (1 - R)) = Matrix.trace (ω * (1 - R)) := by
      rw [Matrix.mul_sub, Matrix.mul_one, Matrix.trace_sub, hσ_tr, hσR,
        Matrix.mul_sub, Matrix.mul_one, Matrix.trace_sub, hω_tr]
    rw [hσ1L, hσ1R] at hnn
    linarith
  -- Step 3: Write `B = B * L * R + B * (1 - L * R)` and bound `‖B‖_ω` and `‖B‖_σ`!
  have hB_split : B = B * L * R + B * (1 - L * R) := by noncomm_ring
  have hωE_lb : 1 - ε - Real.sqrt (2 * ε) ≤ Real.sqrt (Matrix.trace (ω * E)).re := by
    have htri := stateSemiNorm_add_le hω_psd B (-(B * (1 - L * R)))
    have hsum : B + -(B * (1 - L * R)) = B * L * R := by noncomm_ring
    have hneg : stateSemiNorm ω (-(B * (1 - L * R))) = stateSemiNorm ω (B * (1 - L * R)) := by
      unfold stateSemiNorm
      have heq : (-(B * (1 - L * R)))ᴴ * -(B * (1 - L * R)) = (B * (1 - L * R))ᴴ * (B * (1 - L * R)) := by
        rw [Matrix.conjTranspose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
      rw [heq]
    have hcontr := stateSemiNorm_mul_le_of_contraction hω_psd hB_contr (1 - L * R)
    have h1LR_norm : stateSemiNorm ω (1 - L * R) ≤ Real.sqrt (2 * ε) := by
      unfold stateSemiNorm; rw [h1LR_herm, h1LR_idem]; exact Real.sqrt_le_sqrt hω1LR_le
    rw [hsum, hneg] at htri
    change 1 - ε - Real.sqrt (2 * ε) ≤ stateSemiNorm ω B
    linarith
  have hσE_ub : Real.sqrt (Matrix.trace (σ * E)).re ≤ Real.sqrt p_N + ε + 2 * Real.sqrt ε := by
    have htri1 := stateSemiNorm_add_le hσ_psd (B * L * R) (B * (1 - L * R))
    rw [← hB_split] at htri1
    have htri2 := stateSemiNorm_add_le hσ_psd P (B * L * R - P)
    have hsum2 : P + (B * L * R - P) = B * L * R := by abel
    rw [hsum2] at htri2
    have hP_norm_σ : stateSemiNorm σ P = Real.sqrt p_N := by
      unfold stateSemiNorm; rw [hP_herm, hP_idem, hσP]
    have hcontr := stateSemiNorm_mul_le_of_contraction hσ_psd hB_contr (1 - L * R)
    have h1LR_norm : stateSemiNorm σ (1 - L * R) ≤ 2 * Real.sqrt ε := by
      unfold stateSemiNorm; rw [h1LR_herm, h1LR_idem]
      calc Real.sqrt (Matrix.trace (σ * (1 - L * R))).re
          ≤ Real.sqrt (4 * ε) := Real.sqrt_le_sqrt hσ1LR_le
        _ = Real.sqrt 4 * Real.sqrt ε := Real.sqrt_mul (by norm_num) ε
        _ = 2 * Real.sqrt ε := by
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    change stateSemiNorm σ B ≤ Real.sqrt p_N + ε + 2 * Real.sqrt ε
    linarith [herr_le hσ_psd hσ_tr]
  exact ⟨hωLR_ge, hσ1LR_le, hωE_lb, hσE_ub⟩

/-! ### Part 3: Direct Infinite-Dimensional Hilbert-Space & Unital `*-Algebra` Ukai Effect Bounds

Removes ALL finite-dimensional matrix restrictions from Part 2 so that Ukai Theorem 3.1 applies
directly on the represented operators `L, R, B, P : H →L[ℂ] H` on ANY complex Hilbert space `H`
(finite or infinite-dimensional, including the GNS Hilbert space `H_ω` where the exterior
projection `L` lies in the commutant and `E = star B * B` is the actual strip effect), with
any normal / vector states `ω, σ` on `B(H)` and actual operator-norm bounds `‖B‖ ≤ 1` and
`‖B * L * R - P‖ ≤ ε`. -/

/-- State seminorm `‖X‖_φ = √((φ (star X * X)).re)` on any complex unital `*-algebra`. -/
noncomputable def starAlgSemiNorm {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
    (φ : A →ₗ[ℂ] ℂ) (X : A) : ℝ :=
  Real.sqrt (φ (star X * X)).re

/-- Polarization identity: any `ℂ`-linear functional `φ` on a complex `*-algebra` that is real
on elements of the form `star Z * Z` automatically satisfies `φ (star Y * X) = star (φ (star X * Y))`. -/
theorem starAlg_state_symm {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
    {φ : A →ₗ[ℂ] ℂ} (hφ_real : ∀ Z : A, (φ (star Z * Z)).im = 0) (X Y : A) :
    φ (star Y * X) = star (φ (star X * Y)) := by
  have h1 : (φ (star (X + Y) * (X + Y))).im = 0 := hφ_real (X + Y)
  have h1_exp : star (X + Y) * (X + Y) = star X * X + star X * Y + star Y * X + star Y * Y := by
    rw [star_add, add_mul, mul_add, mul_add]; abel
  rw [h1_exp, map_add, map_add, map_add, Complex.add_im, Complex.add_im, Complex.add_im,
    hφ_real X, hφ_real Y, zero_add, add_zero] at h1
  have h2 : (φ (star (X + Complex.I • Y) * (X + Complex.I • Y))).im = 0 :=
    hφ_real (X + Complex.I • Y)
  have h2_exp : star (X + Complex.I • Y) * (X + Complex.I • Y) =
      star X * X + Complex.I • (star X * Y) + (-Complex.I) • (star Y * X) + star Y * Y := by
    rw [star_add, star_smul, Complex.star_def, Complex.conj_I, add_mul, mul_add, mul_add,
      mul_smul_comm, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul]
    have hII : -Complex.I * Complex.I = 1 := by simp [Complex.I_mul_I]
    rw [hII, one_smul]; abel
  rw [h2_exp, map_add, map_add, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
    Complex.add_im, Complex.add_im, Complex.add_im, hφ_real X, hφ_real Y, zero_add, add_zero,
    Complex.mul_im, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im] at h2
  apply Complex.ext
  · simp only [Complex.star_def, Complex.conj_re]; linarith
  · simp only [Complex.star_def, Complex.conj_im]; linarith

/-- Cauchy–Schwarz inequality for any positive `ℂ`-linear functional on a complex `*-algebra`. -/
theorem starAlg_cauchy_schwarz {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
    {φ : A →ₗ[ℂ] ℂ} (hφ_pos : ∀ Z : A, (φ (star Z * Z)).im = 0 ∧ 0 ≤ (φ (star Z * Z)).re)
    (X Y : A) :
    ‖φ (star X * Y)‖ ≤ starAlgSemiNorm φ X * starAlgSemiNorm φ Y := by
  let a : ℝ := (φ (star X * X)).re
  let b : ℝ := (φ (star Y * Y)).re
  have ha : 0 ≤ a := (hφ_pos X).2
  have hb : 0 ≤ b := (hφ_pos Y).2
  let c : ℂ := φ (star X * Y)
  have hsym : φ (star Y * X) = star c := starAlg_state_symm (fun Z => (hφ_pos Z).1) X Y
  by_cases hc : c = 0
  · change ‖c‖ ≤ starAlgSemiNorm φ X * starAlgSemiNorm φ Y
    rw [hc, norm_zero]
    exact mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  · let v : ℂ := c / (‖c‖ : ℂ)
    have hne : (‖c‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hc)
    have hv_mul : star v * c = (‖c‖ : ℂ) := by
      dsimp only [v]
      rw [star_div₀, Complex.star_def, Complex.conj_ofReal, div_mul_eq_mul_div,
        Complex.conj_mul', ← Complex.ofReal_pow]
      push_cast; field_simp [hne]
    have hv_sq : star v * v = 1 := by
      dsimp only [v]
      rw [star_div₀, Complex.star_def, Complex.conj_ofReal, div_mul_div_comm,
        Complex.conj_mul', ← Complex.ofReal_pow]
      push_cast; field_simp [hne]
    have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * a - 2 * t * ‖c‖ + b := by
      intro t
      let Z : A := ((t : ℂ) * v) • X - Y
      have hZ_nn := (hφ_pos Z).2
      have hZ_exp : φ (star Z * Z) =
          ((t ^ 2 : ℝ) : ℂ) * φ (star X * X) - ((2 * t * ‖c‖ : ℝ) : ℂ) + φ (star Y * Y) := by
        have hmul : star Z * Z =
            ((t ^ 2 : ℝ) : ℂ) • (star X * X) - ((t : ℂ) * star v) • (star X * Y) -
            ((t : ℂ) * v) • (star Y * X) + star Y * Y := by
          dsimp only [Z]
          rw [star_sub, star_smul, sub_mul, mul_sub, mul_sub,
            smul_mul_assoc, mul_smul_comm, smul_mul_assoc, mul_smul_comm,
            smul_smul, star_mul, Complex.star_def, Complex.conj_ofReal]
          have hcoef : (starRingEnd ℂ) v * (t : ℂ) * ((t : ℂ) * v) = ((t ^ 2 : ℝ) : ℂ) := by
            have : (starRingEnd ℂ) v * (t : ℂ) * ((t : ℂ) * v) = (t : ℂ) * (t : ℂ) * (star v * v) := by
              rw [Complex.star_def]; ring
            rw [this, hv_sq, mul_one, Complex.ofReal_pow, sq]
          have h1 : (starRingEnd ℂ) v * (t : ℂ) = (t : ℂ) * (starRingEnd ℂ) v := by ring
          rw [hcoef, h1]; abel
        rw [hmul, map_add, map_sub, map_sub, map_smul, map_smul, map_smul,
          smul_eq_mul, smul_eq_mul, smul_eq_mul]
        change ((t ^ 2 : ℝ) : ℂ) * φ (star X * X) - (t : ℂ) * star v * c -
            (t : ℂ) * v * φ (star Y * X) + φ (star Y * Y) = _
        rw [hsym]
        have h2 : (t : ℂ) * star v * c = (t : ℂ) * (‖c‖ : ℂ) := by rw [mul_assoc, hv_mul]
        have h3 : (t : ℂ) * v * star c = (t : ℂ) * (‖c‖ : ℂ) := by
          have : v * star c = star (star v * c) := by simp [mul_comm]
          rw [mul_assoc, this, hv_mul, Complex.star_def, Complex.conj_ofReal]
        rw [h2, h3]; push_cast; ring
      rw [hZ_exp] at hZ_nn
      simp only [Complex.add_re, Complex.sub_re, Complex.re_ofReal_mul, Complex.ofReal_re] at hZ_nn
      exact hZ_nn
    have hsq_le : ‖c‖ ^ 2 ≤ a * b := by
      rcases eq_or_lt_of_le ha with ha0 | ha_pos
      · exfalso
        have hcn : 0 < ‖c‖ := norm_pos_iff.mpr hc
        have h1 := hquad ((b + 1) / (2 * ‖c‖))
        rw [← ha0, mul_zero, zero_sub] at h1
        have heq : 2 * ((b + 1) / (2 * ‖c‖)) * ‖c‖ = b + 1 := by field_simp [ne_of_gt hcn]
        linarith
      · have h1 := hquad (‖c‖ / a)
        have heq : (‖c‖ / a) ^ 2 * a - 2 * (‖c‖ / a) * ‖c‖ = -(‖c‖ ^ 2 / a) := by
          field_simp [ne_of_gt ha_pos]; ring
        rw [heq] at h1
        have h2 : ‖c‖ ^ 2 / a ≤ b := by linarith
        linarith [(div_le_iff₀ ha_pos).mp h2]
    have hprod : (starAlgSemiNorm φ X * starAlgSemiNorm φ Y) ^ 2 = a * b := by
      unfold starAlgSemiNorm
      rw [mul_pow, Real.sq_sqrt ha, Real.sq_sqrt hb]
    exact le_of_sq_le_sq (by linarith) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

/-- Triangle inequality for `starAlgSemiNorm`. -/
theorem starAlgSemiNorm_add_le {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
    {φ : A →ₗ[ℂ] ℂ} (hφ_pos : ∀ Z : A, (φ (star Z * Z)).im = 0 ∧ 0 ≤ (φ (star Z * Z)).re)
    (X Y : A) :
    starAlgSemiNorm φ (X + Y) ≤ starAlgSemiNorm φ X + starAlgSemiNorm φ Y := by
  have ha : 0 ≤ (φ (star X * X)).re := (hφ_pos X).2
  have hb : 0 ≤ (φ (star Y * Y)).re := (hφ_pos Y).2
  have hab : 0 ≤ (φ (star (X + Y) * (X + Y))).re := (hφ_pos (X + Y)).2
  have hsym := starAlg_state_symm (fun Z => (hφ_pos Z).1) X Y
  have hexp : (φ (star (X + Y) * (X + Y))).re =
      (φ (star X * X)).re + 2 * (φ (star X * Y)).re + (φ (star Y * Y)).re := by
    have hmul : star (X + Y) * (X + Y) = star X * X + star X * Y + star Y * X + star Y * Y := by
      rw [star_add, add_mul, mul_add, mul_add]; abel
    rw [hmul, map_add, map_add, map_add, hsym]
    simp only [Complex.add_re, Complex.star_def, Complex.conj_re]; ring
  have hcs := starAlg_cauchy_schwarz hφ_pos X Y
  have hre_le : (φ (star X * Y)).re ≤ starAlgSemiNorm φ X * starAlgSemiNorm φ Y :=
    le_trans (le_trans (le_abs_self _) (Complex.abs_re_le_norm _)) hcs
  have hsq : starAlgSemiNorm φ (X + Y) ^ 2 ≤ (starAlgSemiNorm φ X + starAlgSemiNorm φ Y) ^ 2 := by
    unfold starAlgSemiNorm at hre_le ⊢
    rw [Real.sq_sqrt hab, add_sq, Real.sq_sqrt ha, Real.sq_sqrt hb, hexp]
    linarith
  exact le_of_sq_le_sq hsq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

/-- **General Unital `*-Algebra` Ukai Effect Bounds (TeX 409–430, 100% pure Mathlib):**
Works directly on ANY complex unital `*-algebra` `A` (including `B(H)` for any infinite-dimensional
GNS Hilbert space `H` with `L` in the commutant, any C*-algebra, and finite matrix algebras) and
ANY two positive normalized states `ω, σ : A →ₗ[ℂ] ℂ`, requiring NO finite-dimensional truncation. -/
theorem ukai_effect_bounds_of_factorization_starAlg
    {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
    {ω σ : A →ₗ[ℂ] ℂ} {L R B P : A} {ε p_N : ℝ}
    (hω_pos : ∀ Z : A, (ω (star Z * Z)).im = 0 ∧ 0 ≤ (ω (star Z * Z)).re)
    (hω_one : ω 1 = 1)
    (hσ_pos : ∀ Z : A, (σ (star Z * Z)).im = 0 ∧ 0 ≤ (σ (star Z * Z)).re)
    (hσ_one : σ 1 = 1)
    (hL_idem : L * L = L) (hL_herm : star L = L)
    (hR_idem : R * R = R) (hR_herm : star R = R)
    (hLR_comm : L * R = R * L)
    (hB_contr_ω : ∀ X : A, (ω (star (B * X) * (B * X))).re ≤ (ω (star X * X)).re)
    (hB_contr_σ : ∀ X : A, (σ (star (B * X) * (B * X))).re ≤ (σ (star X * X)).re)
    (hP_idem : P * P = P) (hP_herm : star P = P)
    (hωP : ω P = 1)
    (hσP : (σ P).re = p_N)
    (hσL : σ L = ω L)
    (hσR : σ R = ω R)
    (hε_nn : 0 ≤ ε)
    (hUkai_ω : (ω (star (B * L * R - P) * (B * L * R - P))).re ≤ ε ^ 2)
    (hUkai_σ : (σ (star (B * L * R - P) * (B * L * R - P))).re ≤ ε ^ 2) :
    let E := star B * B
    (1 - 2 * ε ≤ (ω (L * R)).re) ∧
    ((σ (1 - L * R)).re ≤ 4 * ε) ∧
    (1 - ε - Real.sqrt (2 * ε) ≤ Real.sqrt (ω E).re) ∧
    (Real.sqrt (σ E).re ≤ Real.sqrt p_N + ε + 2 * Real.sqrt ε) := by
  intro E
  have herr_ω : starAlgSemiNorm ω (B * L * R - P) ≤ ε :=
    Real.sqrt_le_iff.mpr ⟨hε_nn, hUkai_ω⟩
  have herr_σ : starAlgSemiNorm σ (B * L * R - P) ≤ ε :=
    Real.sqrt_le_iff.mpr ⟨hε_nn, hUkai_σ⟩
  have hLR_idem : (L * R) * (L * R) = L * R := by
    calc (L * R) * (L * R) = L * (R * L) * R := by simp only [mul_assoc]
      _ = L * (L * R) * R := by rw [hLR_comm]
      _ = (L * L) * (R * R) := by simp only [mul_assoc]
      _ = L * R := by rw [hL_idem, hR_idem]
  have hLR_herm : star (L * R) = L * R := by
    rw [star_mul, hR_herm, hL_herm, ← hLR_comm]
  have h1LR_idem : (1 - L * R) * (1 - L * R) = 1 - L * R := by
    calc (1 - L * R) * (1 - L * R) = 1 - L * R - L * R + (L * R) * (L * R) := by noncomm_ring
      _ = 1 - L * R := by rw [hLR_idem]; abel
  have h1LR_herm : star (1 - L * R) = 1 - L * R := by
    rw [star_sub, star_one, hLR_herm]
  -- Step 1: `1 - 2ε ≤ (ω (L * R)).re`
  have hP_norm_ω : starAlgSemiNorm ω P = 1 := by
    unfold starAlgSemiNorm; rw [hP_herm, hP_idem, hωP, Complex.one_re, Real.sqrt_one]
  have hBLR_lb : 1 - ε ≤ starAlgSemiNorm ω (B * L * R) := by
    have htri := starAlgSemiNorm_add_le hω_pos (B * L * R) (P - B * L * R)
    have hsum : B * L * R + (P - B * L * R) = P := by abel
    have hneg : starAlgSemiNorm ω (P - B * L * R) = starAlgSemiNorm ω (B * L * R - P) := by
      unfold starAlgSemiNorm
      have heq : star (P - B * L * R) * (P - B * L * R) =
          star (B * L * R - P) * (B * L * R - P) := by
        rw [show P - B * L * R = -(B * L * R - P) by abel, star_neg, neg_mul, mul_neg, neg_neg]
      rw [heq]
    rw [hsum, hP_norm_ω, hneg] at htri
    linarith
  have hLR_lb : 1 - ε ≤ starAlgSemiNorm ω (L * R) := by
    have hcontr : starAlgSemiNorm ω (B * (L * R)) ≤ starAlgSemiNorm ω (L * R) :=
      Real.sqrt_le_sqrt (hB_contr_ω (L * R))
    rw [← mul_assoc] at hcontr
    linarith
  have hωLR_ge : 1 - 2 * ε ≤ (ω (L * R)).re := by
    have hLR_sq : (ω (star (L * R) * (L * R))).re = (ω (L * R)).re := by
      rw [hLR_herm, hLR_idem]
    have hnn : 0 ≤ (ω (L * R)).re := by rw [← hLR_sq]; exact (hω_pos (L * R)).2
    by_cases hε1 : 1 ≤ ε
    · linarith
    · have h1 : (1 - ε) ^ 2 ≤ (starAlgSemiNorm ω (L * R)) ^ 2 :=
        pow_le_pow_left₀ (by linarith) hLR_lb 2
      unfold starAlgSemiNorm at h1
      rw [hLR_sq, Real.sq_sqrt hnn] at h1
      nlinarith [sq_nonneg ε]
  have hω1LR_le : (ω (1 - L * R)).re ≤ 2 * ε := by
    rw [map_sub, hω_one, Complex.sub_re, Complex.one_re]; linarith
  -- Step 2: `(σ (1 - L * R)).re ≤ 4 * ε`
  have hL_ge_LR : L - L * R = star (L * (1 - R)) * (L * (1 - R)) := by
    rw [star_mul, star_sub, star_one, hL_herm, hR_herm]
    have hcomm : (1 - R) * L = L * (1 - R) := by
      calc (1 - R) * L = L - R * L := by noncomm_ring
        _ = L - L * R := by rw [hLR_comm]
        _ = L * (1 - R) := by noncomm_ring
    have h1R : (1 - R) * (1 - R) = 1 - R := by
      calc (1 - R) * (1 - R) = 1 - R - R + R * R := by noncomm_ring
        _ = 1 - R := by rw [hR_idem]; abel
    calc L - L * R = L * (1 - R) := by noncomm_ring
      _ = (1 - R) * L := hcomm.symm
      _ = ((1 - R) * (1 - R)) * (L * L) := by rw [h1R, hL_idem]
      _ = (1 - R) * ((1 - R) * L) * L := by simp only [mul_assoc]
      _ = (1 - R) * (L * (1 - R)) * L := by rw [hcomm]
      _ = (1 - R) * L * ((1 - R) * L) := by simp only [mul_assoc]
      _ = (1 - R) * L * (L * (1 - R)) := by rw [hcomm]
  have hR_ge_LR : R - L * R = star (R * (1 - L)) * (R * (1 - L)) := by
    rw [star_mul, star_sub, star_one, hL_herm, hR_herm]
    have hcomm : (1 - L) * R = R * (1 - L) := by
      calc (1 - L) * R = R - L * R := by noncomm_ring
        _ = R - R * L := by rw [hLR_comm]
        _ = R * (1 - L) := by noncomm_ring
    have h1L : (1 - L) * (1 - L) = 1 - L := by
      calc (1 - L) * (1 - L) = 1 - L - L + L * L := by noncomm_ring
        _ = 1 - L := by rw [hL_idem]; abel
    calc R - L * R = (1 - L) * R := by noncomm_ring
      _ = ((1 - L) * (1 - L)) * (R * R) := by rw [h1L, hR_idem]
      _ = (1 - L) * ((1 - L) * R) * R := by simp only [mul_assoc]
      _ = (1 - L) * (R * (1 - L)) * R := by rw [hcomm]
      _ = (1 - L) * R * ((1 - L) * R) := by simp only [mul_assoc]
      _ = (1 - L) * R * (R * (1 - L)) := by rw [hcomm]
  have hω1L_le : (ω (1 - L)).re ≤ 2 * ε := by
    have hnn : 0 ≤ (ω (L - L * R)).re := by rw [hL_ge_LR]; exact (hω_pos _).2
    rw [map_sub, Complex.sub_re] at hnn
    rw [map_sub, hω_one, Complex.sub_re, Complex.one_re]; linarith
  have hω1R_le : (ω (1 - R)).re ≤ 2 * ε := by
    have hnn : 0 ≤ (ω (R - L * R)).re := by rw [hR_ge_LR]; exact (hω_pos _).2
    rw [map_sub, Complex.sub_re] at hnn
    rw [map_sub, hω_one, Complex.sub_re, Complex.one_re]; linarith
  have hσ1LR_le : (σ (1 - L * R)).re ≤ 4 * ε := by
    have hdiff_eq : (1 - L) + (1 - R) - (1 - L * R) =
        star ((1 - L) * (1 - R)) * ((1 - L) * (1 - R)) := by
      rw [star_mul, star_sub, star_sub, star_one, hL_herm, hR_herm]
      have hcomm : (1 - R) * (1 - L) = (1 - L) * (1 - R) := by
        calc (1 - R) * (1 - L) = 1 - R - L + R * L := by noncomm_ring
          _ = 1 - R - L + L * R := by rw [hLR_comm]
          _ = (1 - L) * (1 - R) := by noncomm_ring
      have h1L : (1 - L) * (1 - L) = 1 - L := by
        calc (1 - L) * (1 - L) = 1 - L - L + L * L := by noncomm_ring
          _ = 1 - L := by rw [hL_idem]; abel
      have h1R : (1 - R) * (1 - R) = 1 - R := by
        calc (1 - R) * (1 - R) = 1 - R - R + R * R := by noncomm_ring
          _ = 1 - R := by rw [hR_idem]; abel
      calc (1 - L) + (1 - R) - (1 - L * R)
          = (1 - L) * (1 - R) := by noncomm_ring
        _ = ((1 - L) * (1 - L)) * ((1 - R) * (1 - R)) := by rw [h1L, h1R]
        _ = (1 - L) * ((1 - L) * (1 - R)) * (1 - R) := by simp only [mul_assoc]
        _ = (1 - L) * ((1 - R) * (1 - L)) * (1 - R) := by rw [hcomm]
        _ = ((1 - L) * (1 - R)) * ((1 - L) * (1 - R)) := by simp only [mul_assoc]
        _ = (1 - R) * (1 - L) * ((1 - L) * (1 - R)) := by rw [hcomm]
    have hnn : 0 ≤ (σ ((1 - L) + (1 - R) - (1 - L * R))).re := by
      rw [hdiff_eq]; exact (hσ_pos _).2
    rw [map_sub, map_add, Complex.sub_re, Complex.add_re] at hnn
    have hσ1L : σ (1 - L) = ω (1 - L) := by rw [map_sub, hσ_one, hσL, map_sub, hω_one]
    have hσ1R : σ (1 - R) = ω (1 - R) := by rw [map_sub, hσ_one, hσR, map_sub, hω_one]
    rw [hσ1L, hσ1R] at hnn
    linarith
  -- Step 3: Split `B = B * L * R + B * (1 - L * R)`
  have hB_split : B = B * L * R + B * (1 - L * R) := by noncomm_ring
  have hωE_lb : 1 - ε - Real.sqrt (2 * ε) ≤ Real.sqrt (ω E).re := by
    have htri := starAlgSemiNorm_add_le hω_pos B (-(B * (1 - L * R)))
    have hsum : B + -(B * (1 - L * R)) = B * L * R := by noncomm_ring
    have hneg : starAlgSemiNorm ω (-(B * (1 - L * R))) = starAlgSemiNorm ω (B * (1 - L * R)) := by
      unfold starAlgSemiNorm
      rw [star_neg, neg_mul, mul_neg, neg_neg]
    have hcontr : starAlgSemiNorm ω (B * (1 - L * R)) ≤ starAlgSemiNorm ω (1 - L * R) :=
      Real.sqrt_le_sqrt (hB_contr_ω (1 - L * R))
    have h1LR_norm : starAlgSemiNorm ω (1 - L * R) ≤ Real.sqrt (2 * ε) := by
      unfold starAlgSemiNorm; rw [h1LR_herm, h1LR_idem]; exact Real.sqrt_le_sqrt hω1LR_le
    rw [hsum, hneg] at htri
    change 1 - ε - Real.sqrt (2 * ε) ≤ starAlgSemiNorm ω B
    linarith
  have hσE_ub : Real.sqrt (σ E).re ≤ Real.sqrt p_N + ε + 2 * Real.sqrt ε := by
    have htri1 := starAlgSemiNorm_add_le hσ_pos (B * L * R) (B * (1 - L * R))
    rw [← hB_split] at htri1
    have htri2 := starAlgSemiNorm_add_le hσ_pos P (B * L * R - P)
    have hsum2 : P + (B * L * R - P) = B * L * R := by abel
    rw [hsum2] at htri2
    have hP_norm_σ : starAlgSemiNorm σ P = Real.sqrt p_N := by
      unfold starAlgSemiNorm; rw [hP_herm, hP_idem, hσP]
    have hcontr : starAlgSemiNorm σ (B * (1 - L * R)) ≤ starAlgSemiNorm σ (1 - L * R) :=
      Real.sqrt_le_sqrt (hB_contr_σ (1 - L * R))
    have h1LR_norm : starAlgSemiNorm σ (1 - L * R) ≤ 2 * Real.sqrt ε := by
      unfold starAlgSemiNorm; rw [h1LR_herm, h1LR_idem]
      calc Real.sqrt (σ (1 - L * R)).re
          ≤ Real.sqrt (4 * ε) := Real.sqrt_le_sqrt hσ1LR_le
        _ = Real.sqrt 4 * Real.sqrt ε := Real.sqrt_mul (by norm_num) ε
        _ = 2 * Real.sqrt ε := by
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    change starAlgSemiNorm σ B ≤ Real.sqrt p_N + ε + 2 * Real.sqrt ε
    linarith
  exact ⟨hωLR_ge, hσ1LR_le, hωE_lb, hσE_ub⟩

-- `normalStateExpect` is defined in `Defs/ExternalInputs.lean`.

private theorem normalState_summable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {ι : Type*} {w : ι → ℝ} {ψ : ι → H}
    (hw : ∀ i, 0 ≤ w i) (hsum : Summable (fun i => w i * ‖ψ i‖ ^ 2)) (A : H →L[ℂ] H) :
    Summable (fun i => (w i : ℂ) * @inner ℂ H _ (ψ i) (A (ψ i))) := by
  refine Summable.of_norm_bounded (hsum.mul_left ‖A‖) (fun i => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw i)]
  have hcs := norm_inner_le_norm (𝕜 := ℂ) (ψ i) (A (ψ i))
  have hle : ‖A (ψ i)‖ ≤ ‖A‖ * ‖ψ i‖ := A.le_opNorm (ψ i)
  have hmul : ‖@inner ℂ H _ (ψ i) (A (ψ i))‖ ≤ ‖A‖ * ‖ψ i‖ ^ 2 := by
    calc ‖@inner ℂ H _ (ψ i) (A (ψ i))‖
        ≤ ‖ψ i‖ * ‖A (ψ i)‖ := hcs
      _ ≤ ‖ψ i‖ * (‖A‖ * ‖ψ i‖) := mul_le_mul_of_nonneg_left hle (norm_nonneg _)
      _ = ‖A‖ * ‖ψ i‖ ^ 2 := by ring
  calc w i * ‖@inner ℂ H _ (ψ i) (A (ψ i))‖
      ≤ w i * (‖A‖ * ‖ψ i‖ ^ 2) := mul_le_mul_of_nonneg_left hmul (hw i)
    _ = ‖A‖ * (w i * ‖ψ i‖ ^ 2) := by ring

/-- `normalStateExpect` packaged as a `ℂ`-linear functional `(H →L[ℂ] H) →ₗ[ℂ] ℂ`. -/
noncomputable def normalStateLinear {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {ι : Type*} (w : ι → ℝ) (ψ : ι → H)
    (hw : ∀ i, 0 ≤ w i) (hsum : Summable (fun i => w i * ‖ψ i‖ ^ 2)) :
    (H →L[ℂ] H) →ₗ[ℂ] ℂ where
  toFun := normalStateExpect w ψ
  map_add' A B := by
    unfold normalStateExpect
    have hA := normalState_summable hw hsum A
    have hB := normalState_summable hw hsum B
    rw [← hA.tsum_add hB]
    congr 1; ext i
    simp [inner_add_right, mul_add]
  map_smul' c A := by
    unfold normalStateExpect
    simp only [RingHom.id_apply, smul_eq_mul, FunLike.coe_smul, Pi.smul_apply,
      inner_smul_right]
    rw [← tsum_mul_left]
    congr 1; ext i; ring

private theorem normalState_star_mul_self {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    {ι : Type*} {w : ι → ℝ} {ψ : ι → H}
    (hw : ∀ i, 0 ≤ w i) (hsum : Summable (fun i => w i * ‖ψ i‖ ^ 2)) (X : H →L[ℂ] H) :
    Summable (fun i => w i * ‖X (ψ i)‖ ^ 2) ∧
    normalStateExpect w ψ (star X * X) = ((∑' i, w i * ‖X (ψ i)‖ ^ 2 : ℝ) : ℂ) := by
  have hsumX : Summable (fun i => w i * ‖X (ψ i)‖ ^ 2) := by
    refine Summable.of_nonneg_of_le (fun i => mul_nonneg (hw i) (sq_nonneg _))
      (fun i => ?_) (hsum.mul_left (‖X‖ ^ 2))
    have hle : ‖X (ψ i)‖ ≤ ‖X‖ * ‖ψ i‖ := X.le_opNorm (ψ i)
    have hsq : ‖X (ψ i)‖ ^ 2 ≤ (‖X‖ * ‖ψ i‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hle 2
    calc w i * ‖X (ψ i)‖ ^ 2 ≤ w i * (‖X‖ * ‖ψ i‖) ^ 2 := mul_le_mul_of_nonneg_left hsq (hw i)
      _ = ‖X‖ ^ 2 * (w i * ‖ψ i‖ ^ 2) := by ring
  refine ⟨hsumX, ?_⟩
  unfold normalStateExpect
  have hterm : ∀ i, (w i : ℂ) * @inner ℂ H _ (ψ i) ((star X * X) (ψ i)) =
      ((w i * ‖X (ψ i)‖ ^ 2 : ℝ) : ℂ) := by
    intro i
    change (w i : ℂ) * @inner ℂ H _ (ψ i) (ContinuousLinearMap.adjoint X (X (ψ i))) = _
    rw [ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K, Complex.ofReal_mul]
    simp [Complex.coe_algebraMap]
  simp_rw [hterm, Complex.ofReal_tsum]

/-- **Direct Infinite-Dimensional Hilbert-Space Ukai Effect Bounds (TeX 409–430, 100% pure Mathlib):**
Applies directly to bounded operators `L, R, B, P : H →L[ℂ] H` on ANY complex Hilbert space `H`
(finite or infinite-dimensional, e.g., the GNS Hilbert space `H_ω` where `L` lies in the commutant),
with ANY normal states `ω, σ` on `B(H)` (including GNS vector states and density-operator ensembles),
using actual operator-norm hypotheses `‖B‖ ≤ 1` and `‖B * L * R - P‖ ≤ ε`, and evaluating the
actual strip effect `E = star B * B` without any finite-dimensional restriction! -/
theorem ukai_effect_bounds_of_factorization_hilbert
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {ι₁ ι₂ : Type*}
    {w_ω : ι₁ → ℝ} {ψ_ω : ι₁ → H} (hw_ω : ∀ i, 0 ≤ w_ω i)
    (hsum_ω : Summable (fun i => w_ω i * ‖ψ_ω i‖ ^ 2))
    (hnorm_ω : ∑' i, w_ω i * ‖ψ_ω i‖ ^ 2 = 1)
    {w_σ : ι₂ → ℝ} {ψ_σ : ι₂ → H} (hw_σ : ∀ i, 0 ≤ w_σ i)
    (hsum_σ : Summable (fun i => w_σ i * ‖ψ_σ i‖ ^ 2))
    (hnorm_σ : ∑' i, w_σ i * ‖ψ_σ i‖ ^ 2 = 1)
    {L R B P : H →L[ℂ] H} {ε p_N : ℝ}
    (hL_idem : L * L = L) (hL_herm : star L = L)
    (hR_idem : R * R = R) (hR_herm : star R = R)
    (hLR_comm : L * R = R * L)
    (hB_contr : ‖B‖ ≤ 1)
    (hP_idem : P * P = P) (hP_herm : star P = P)
    (hωP : normalStateExpect w_ω ψ_ω P = 1)
    (hσP : (normalStateExpect w_σ ψ_σ P).re = p_N)
    (hσL : normalStateExpect w_σ ψ_σ L = normalStateExpect w_ω ψ_ω L)
    (hσR : normalStateExpect w_σ ψ_σ R = normalStateExpect w_ω ψ_ω R)
    (hε_nn : 0 ≤ ε)
    (hUkai : ‖B * L * R - P‖ ≤ ε) :
    let E := star B * B
    (1 - 2 * ε ≤ (normalStateExpect w_ω ψ_ω (L * R)).re) ∧
    ((normalStateExpect w_σ ψ_σ (1 - L * R)).re ≤ 4 * ε) ∧
    (1 - ε - Real.sqrt (2 * ε) ≤ Real.sqrt (normalStateExpect w_ω ψ_ω E).re) ∧
    (Real.sqrt (normalStateExpect w_σ ψ_σ E).re ≤ Real.sqrt p_N + ε + 2 * Real.sqrt ε) := by
  let ω := normalStateLinear w_ω ψ_ω hw_ω hsum_ω
  let σ := normalStateLinear w_σ ψ_σ hw_σ hsum_σ
  have hω_one : ω 1 = 1 := by
    change normalStateExpect w_ω ψ_ω 1 = 1
    have h1 := (normalState_star_mul_self hw_ω hsum_ω (1 : H →L[ℂ] H)).2
    simpa [star_one, mul_one, hnorm_ω] using h1
  have hσ_one : σ 1 = 1 := by
    change normalStateExpect w_σ ψ_σ 1 = 1
    have h1 := (normalState_star_mul_self hw_σ hsum_σ (1 : H →L[ℂ] H)).2
    simpa [star_one, mul_one, hnorm_σ] using h1
  have hω_pos : ∀ Z : H →L[ℂ] H, (ω (star Z * Z)).im = 0 ∧ 0 ≤ (ω (star Z * Z)).re := by
    intro Z
    obtain ⟨hsumZ, heq⟩ := normalState_star_mul_self hw_ω hsum_ω Z
    change (normalStateExpect w_ω ψ_ω (star Z * Z)).im = 0 ∧
      0 ≤ (normalStateExpect w_ω ψ_ω (star Z * Z)).re
    rw [heq, Complex.ofReal_im, Complex.ofReal_re]
    exact ⟨rfl, tsum_nonneg (fun i => mul_nonneg (hw_ω i) (sq_nonneg _))⟩
  have hσ_pos : ∀ Z : H →L[ℂ] H, (σ (star Z * Z)).im = 0 ∧ 0 ≤ (σ (star Z * Z)).re := by
    intro Z
    obtain ⟨hsumZ, heq⟩ := normalState_star_mul_self hw_σ hsum_σ Z
    change (normalStateExpect w_σ ψ_σ (star Z * Z)).im = 0 ∧
      0 ≤ (normalStateExpect w_σ ψ_σ (star Z * Z)).re
    rw [heq, Complex.ofReal_im, Complex.ofReal_re]
    exact ⟨rfl, tsum_nonneg (fun i => mul_nonneg (hw_σ i) (sq_nonneg _))⟩
  have hcontr_ω : ∀ X : H →L[ℂ] H,
      (ω (star (B * X) * (B * X))).re ≤ (ω (star X * X)).re := by
    intro X
    change (normalStateExpect w_ω ψ_ω (star (B * X) * (B * X))).re ≤
      (normalStateExpect w_ω ψ_ω (star X * X)).re
    obtain ⟨hs1, he1⟩ := normalState_star_mul_self hw_ω hsum_ω (B * X)
    obtain ⟨hs2, he2⟩ := normalState_star_mul_self hw_ω hsum_ω X
    rw [he1, he2, Complex.ofReal_re, Complex.ofReal_re]
    refine hs1.tsum_le_tsum (fun i => ?_) hs2
    have hle : ‖(B * X) (ψ_ω i)‖ ≤ ‖X (ψ_ω i)‖ := by
      calc ‖(B * X) (ψ_ω i)‖ = ‖B (X (ψ_ω i))‖ := rfl
        _ ≤ ‖B‖ * ‖X (ψ_ω i)‖ := B.le_opNorm _
        _ ≤ 1 * ‖X (ψ_ω i)‖ := mul_le_mul_of_nonneg_right hB_contr (norm_nonneg _)
        _ = ‖X (ψ_ω i)‖ := one_mul _
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hle 2) (hw_ω i)
  have hcontr_σ : ∀ X : H →L[ℂ] H,
      (σ (star (B * X) * (B * X))).re ≤ (σ (star X * X)).re := by
    intro X
    change (normalStateExpect w_σ ψ_σ (star (B * X) * (B * X))).re ≤
      (normalStateExpect w_σ ψ_σ (star X * X)).re
    obtain ⟨hs1, he1⟩ := normalState_star_mul_self hw_σ hsum_σ (B * X)
    obtain ⟨hs2, he2⟩ := normalState_star_mul_self hw_σ hsum_σ X
    rw [he1, he2, Complex.ofReal_re, Complex.ofReal_re]
    refine hs1.tsum_le_tsum (fun i => ?_) hs2
    have hle : ‖(B * X) (ψ_σ i)‖ ≤ ‖X (ψ_σ i)‖ := by
      calc ‖(B * X) (ψ_σ i)‖ = ‖B (X (ψ_σ i))‖ := rfl
        _ ≤ ‖B‖ * ‖X (ψ_σ i)‖ := B.le_opNorm _
        _ ≤ 1 * ‖X (ψ_σ i)‖ := mul_le_mul_of_nonneg_right hB_contr (norm_nonneg _)
        _ = ‖X (ψ_σ i)‖ := one_mul _
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hle 2) (hw_σ i)
  have hUkai_ω : (ω (star (B * L * R - P) * (B * L * R - P))).re ≤ ε ^ 2 := by
    change (normalStateExpect w_ω ψ_ω (star (B * L * R - P) * (B * L * R - P))).re ≤ ε ^ 2
    obtain ⟨hsT, heT⟩ := normalState_star_mul_self hw_ω hsum_ω (B * L * R - P)
    rw [heT, Complex.ofReal_re]
    have hle : ∑' i, w_ω i * ‖(B * L * R - P) (ψ_ω i)‖ ^ 2 ≤
        ∑' i, ε ^ 2 * (w_ω i * ‖ψ_ω i‖ ^ 2) := by
      refine hsT.tsum_le_tsum (fun i => ?_) (hsum_ω.mul_left (ε ^ 2))
      have h1 : ‖(B * L * R - P) (ψ_ω i)‖ ≤ ε * ‖ψ_ω i‖ :=
        le_trans ((B * L * R - P).le_opNorm (ψ_ω i)) (mul_le_mul_of_nonneg_right hUkai (norm_nonneg _))
      have h2 : ‖(B * L * R - P) (ψ_ω i)‖ ^ 2 ≤ (ε * ‖ψ_ω i‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
      calc w_ω i * ‖(B * L * R - P) (ψ_ω i)‖ ^ 2 ≤ w_ω i * (ε * ‖ψ_ω i‖) ^ 2 :=
            mul_le_mul_of_nonneg_left h2 (hw_ω i)
        _ = ε ^ 2 * (w_ω i * ‖ψ_ω i‖ ^ 2) := by ring
    rw [tsum_mul_left, hnorm_ω, mul_one] at hle
    exact hle
  have hUkai_σ : (σ (star (B * L * R - P) * (B * L * R - P))).re ≤ ε ^ 2 := by
    change (normalStateExpect w_σ ψ_σ (star (B * L * R - P) * (B * L * R - P))).re ≤ ε ^ 2
    obtain ⟨hsT, heT⟩ := normalState_star_mul_self hw_σ hsum_σ (B * L * R - P)
    rw [heT, Complex.ofReal_re]
    have hle : ∑' i, w_σ i * ‖(B * L * R - P) (ψ_σ i)‖ ^ 2 ≤
        ∑' i, ε ^ 2 * (w_σ i * ‖ψ_σ i‖ ^ 2) := by
      refine hsT.tsum_le_tsum (fun i => ?_) (hsum_σ.mul_left (ε ^ 2))
      have h1 : ‖(B * L * R - P) (ψ_σ i)‖ ≤ ε * ‖ψ_σ i‖ :=
        le_trans ((B * L * R - P).le_opNorm (ψ_σ i)) (mul_le_mul_of_nonneg_right hUkai (norm_nonneg _))
      have h2 : ‖(B * L * R - P) (ψ_σ i)‖ ^ 2 ≤ (ε * ‖ψ_σ i‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
      calc w_σ i * ‖(B * L * R - P) (ψ_σ i)‖ ^ 2 ≤ w_σ i * (ε * ‖ψ_σ i‖) ^ 2 :=
            mul_le_mul_of_nonneg_left h2 (hw_σ i)
        _ = ε ^ 2 * (w_σ i * ‖ψ_σ i‖ ^ 2) := by ring
    rw [tsum_mul_left, hnorm_σ, mul_one] at hle
    exact hle
  exact ukai_effect_bounds_of_factorization_starAlg
    hω_pos hω_one hσ_pos hσ_one
    hL_idem hL_herm hR_idem hR_herm hLR_comm
    hcontr_ω hcontr_σ
    hP_idem hP_herm hωP hσP hσL hσR hε_nn
    hUkai_ω hUkai_σ

end UniqueGroundState1DSpectralGap
