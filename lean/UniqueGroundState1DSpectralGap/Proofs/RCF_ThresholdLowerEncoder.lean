-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import UniqueGroundState1DSpectralGap.Proofs.RCF_UpperEncoders
public import UniqueGroundState1DSpectralGap.Proofs.Sec7_UCPAdmissibility

@[expose] public section

namespace UniqueGroundState1DSpectralGap

open scoped BigOperators Matrix ComplexOrder
open Filter Topology

/-! ## Unconditional Pure-Mathlib Computable Section 7 Threshold-Lower RCF Encoder

Defines the 4th concrete, primitive-recursive (`Primrec`, hence `Computable`) RCF encoder
`encodeThresholdLowerCode` / `canonicalEncodeThresholdLower` implementing the exact Section 7
two-window sewing test (TeX lines 1138–1240):
- Decodes `(k, m) := Nat.unpair t`, checks `2 ≤ d ∧ 1 ≤ r ∧ r < m ∧ k ≤ m ∧ 0 < l ∧ l < q`;
- Uses explicit rational parameters `a = (3q + l) / (4q) ∈ (0, 1)`, `c = (q + 3l) / (4l) > 1`,
  `e = (q - l) / 8 > 0` satisfying `c * l + 2 * e < a * q` unconditionally;
- Encodes `∃ X ∈ TwoCopyObs d (2k + 1), ∀ pHat ∈ boxes (Hermitian)`:
  1. `∀ η, AdmissibleEta pHat η → a^2 < η(Xe^* Xe).re < c^2 ∧ η(Z^* Z).re < e^2`;
  2. `∀ α C_ν, IsDensityMatrix α → SatisfiesEq14 pHat α 0 → AdmissibleNu pHat l C_ν →`
     `(stateTensorChoi α C_ν (Xe^* Xe) - a^2 I).PosDef ∧`
     `(c^2 I - stateTensorChoi α C_ν (Xe^* Xe)).PosDef ∧`
     `(e^2 I - stateTensorChoi α C_ν (Z^* Z)).PosDef`.
Proves **100% unconditionally in pure Mathlib (zero external inputs)**:
- `encodeThresholdLowerCode_valid` & `codeRCFFormula_canonicalEncodeThresholdLower`;
- `canonicalEncodeThresholdLower_holds_iff` (exact Tarski semantics equivalence);
- `primrec_encodeThresholdLowerCode` (genuine Turing computability). -/

/-! ### Part 1: Rational `<` check, explicit `(a, c, e)` parameters, `2×2` Sylvester `PosDef`, and base-`d` lemmas -/

/-- Decidable (`Primrec`) check `l < q` for positive rational codes `codeRat l`, `codeRat q`. -/
def isPosLtRatCodeBool (lCode qCode : ℕ) : Bool :=
  let lp := Nat.unpair lCode
  let qp := Nat.unpair qCode
  decide ((lp.1 / 2) * qp.2 < (qp.1 / 2) * lp.2)

theorem isPosLtRatCodeBool_codeRat {l q : ℚ} (hl : 0 < l) (hq : 0 < q) :
    isPosLtRatCodeBool (codeRat l) (codeRat q) = decide (l < q) := by
  unfold isPosLtRatCodeBool codeRat
  rw [Nat.unpair_pair, Nat.unpair_pair]
  have hln : 0 < l.num := Rat.num_pos.mpr hl
  have hqn : 0 < q.num := Rat.num_pos.mpr hq
  obtain ⟨a, ha⟩ : ∃ a : ℕ, l.num = Int.ofNat (a + 1) := by
    cases h : l.num with
    | ofNat n =>
      cases n with
      | zero => rw [h] at hln; exact absurd hln (lt_irrefl _)
      | succ k => exact ⟨k, rfl⟩
    | negSucc k => rw [h] at hln; exact absurd hln (by omega)
  obtain ⟨b, hb⟩ : ∃ b : ℕ, q.num = Int.ofNat (b + 1) := by
    cases h : q.num with
    | ofNat n =>
      cases n with
      | zero => rw [h] at hqn; exact absurd hqn (lt_irrefl _)
      | succ k => exact ⟨k, rfl⟩
    | negSucc k => rw [h] at hqn; exact absurd hqn (by omega)
  have hencA : Encodable.encode l.num = 2 * (a + 1) := by rw [ha]; rfl
  have hencB : Encodable.encode q.num = 2 * (b + 1) := by rw [hb]; rfl
  rw [hencA, hencB]
  dsimp only
  have hd1 : (2 * (a + 1)) / 2 = a + 1 := by omega
  have hd2 : (2 * (b + 1)) / 2 = b + 1 := by omega
  rw [hd1, hd2]
  have hiff : (a + 1) * q.den < (b + 1) * l.den ↔ l < q := by
    rw [Rat.lt_iff, ha, hb]
    change (a + 1) * q.den < (b + 1) * l.den ↔
      (((a + 1 : ℕ) : ℤ) * (q.den : ℤ)) < (((b + 1 : ℕ) : ℤ) * (l.den : ℤ))
    exact_mod_cast Iff.rfl
  by_cases h : l < q
  · rw [decide_eq_true (hiff.mpr h), decide_eq_true h]
  · rw [decide_eq_false (mt hiff.mp h), decide_eq_false h]

theorem primrec_isPosLtRatCodeBool : Primrec₂ isPosLtRatCodeBool := by
  have hl1 : Primrec (fun p : ℕ × ℕ => (Nat.unpair p.1).1 / 2) :=
    Primrec.nat_div.comp (Primrec.fst.comp (Primrec.unpair.comp Primrec.fst)) (Primrec.const 2)
  have hl2 : Primrec (fun p : ℕ × ℕ => (Nat.unpair p.1).2) :=
    Primrec.snd.comp (Primrec.unpair.comp Primrec.fst)
  have hq1 : Primrec (fun p : ℕ × ℕ => (Nat.unpair p.2).1 / 2) :=
    Primrec.nat_div.comp (Primrec.fst.comp (Primrec.unpair.comp Primrec.snd)) (Primrec.const 2)
  have hq2 : Primrec (fun p : ℕ × ℕ => (Nat.unpair p.2).2) :=
    Primrec.snd.comp (Primrec.unpair.comp Primrec.snd)
  exact (Primrec.nat_lt.comp (Primrec.nat_mul.comp hl1 hq2) (Primrec.nat_mul.comp hq1 hl2)).decide

/-- Explicit rational Section 7 thresholds `(a, c, e)` as functions of `(l, q)` with `0 < l < q`. -/
def tlParamA (l q : ℚ) : ℚ := (3 * q + l) / (4 * q)
def tlParamC (l q : ℚ) : ℚ := (q + 3 * l) / (4 * l)
def tlParamE (l q : ℚ) : ℚ := (q - l) / 8

theorem tlParam_bounds {l q : ℚ} (hl : 0 < l) (hlq : l < q) :
    0 < (tlParamA l q : ℝ) ∧ (tlParamA l q : ℝ) < 1 ∧
    1 < (tlParamC l q : ℝ) ∧ 0 < (tlParamE l q : ℝ) ∧
    (tlParamC l q : ℝ) * (l : ℝ) + 2 * (tlParamE l q : ℝ) < (tlParamA l q : ℝ) * (q : ℝ) := by
  have hlR : (0 : ℝ) < (l : ℝ) := by exact_mod_cast hl
  have hqR : (l : ℝ) < (q : ℝ) := by exact_mod_cast hlq
  have hq0 : (0 : ℝ) < (q : ℝ) := lt_trans hlR hqR
  have hA : (tlParamA l q : ℝ) = (3 * (q : ℝ) + (l : ℝ)) / (4 * (q : ℝ)) := by
    unfold tlParamA; push_cast; ring
  have hC : (tlParamC l q : ℝ) = ((q : ℝ) + 3 * (l : ℝ)) / (4 * (l : ℝ)) := by
    unfold tlParamC; push_cast; ring
  have hE : (tlParamE l q : ℝ) = ((q : ℝ) - (l : ℝ)) / 8 := by
    unfold tlParamE; push_cast; ring
  rw [hA, hC, hE]
  refine ⟨div_pos (by linarith) (by linarith), (div_lt_one (by linarith)).mpr (by linarith),
    (one_lt_div (by linarith)).mpr (by linarith), by linarith, ?_⟩
  have h1 : ((q : ℝ) + 3 * (l : ℝ)) / (4 * (l : ℝ)) * (l : ℝ) = ((q : ℝ) + 3 * (l : ℝ)) / 4 := by
    field_simp [ne_of_gt hlR]
  have h2 : (3 * (q : ℝ) + (l : ℝ)) / (4 * (q : ℝ)) * (q : ℝ) = (3 * (q : ℝ) + (l : ℝ)) / 4 := by
    field_simp [ne_of_gt hq0]
  rw [h1, h2]
  linarith

/-- Quantifier-free Sylvester `PosDef` formula for a `2 × 2` complex matrix `M`:
`IsHermitian 2 M ∧ 0 < (M 0 0).re ∧ |M 0 1|^2 < (M 0 0).re * (M 1 1).re`. -/
def cPosDef2x2 (M : ℕ → ℕ → CxCode) : ℕ :=
  cAnd (cIsHermitian 2 M)
    (cAnd (cLt cZero (M 0 0).1)
      (cLt (cxNormSq (M 0 1)) (cMul (M 0 0).1 (M 1 1).1)))

theorem validFormula_cPosDef2x2 {M : ℕ → ℕ → CxCode} (hM : ∀ a b, ValidCxCode (M a b)) :
    ValidFormulaCode (cPosDef2x2 M) :=
  validFormula_cAnd (validFormula_cIsHermitian hM)
    (validFormula_cAnd (validFormula_cLt validTerm_cZero (hM 0 0).1)
      (validFormula_cLt (validTerm_cxNormSq (hM 0 1))
        (validTerm_cMul (hM 0 0).1 (hM 1 1).1)))

theorem primrec_cPosDef2x2 {α : Type*} [Primcodable α] {fM : α → ℕ → ℕ → CxCode}
    (hM : Primrec (fun p : α × (ℕ × ℕ) => fM p.1 p.2.1 p.2.2)) :
    Primrec (fun x : α => cPosDef2x2 (fM x)) := by
  have h00 : Primrec (fun x : α => fM x 0 0) :=
    hM.comp (Primrec.pair Primrec.id (Primrec.const (0, 0)))
  have h01 : Primrec (fun x : α => fM x 0 1) :=
    hM.comp (Primrec.pair Primrec.id (Primrec.const (0, 1)))
  have h11 : Primrec (fun x : α => fM x 1 1) :=
    hM.comp (Primrec.pair Primrec.id (Primrec.const (1, 1)))
  exact primrec_cAnd.comp (primrec_cIsHermitian (Primrec.const 2) hM)
    (primrec_cAnd.comp
      (primrec_cLt.comp (Primrec.const cZero) (Primrec.fst.comp h00))
      (primrec_cLt.comp (primrec_cxNormSq.comp h01)
        (primrec_cMul.comp (Primrec.fst.comp h00) (Primrec.fst.comp h11))))

theorem holdsCode_cPosDef2x2 (M : ℕ → ℕ → CxCode) (env : ℕ → ℝ) :
    holdsCode env (cPosDef2x2 M) ↔
      (Matrix.of (fun i j : Fin 2 => evalCx env (M i.val j.val))).PosDef := by
  let A : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of (fun i j => evalCx env (M i.val j.val))
  unfold cPosDef2x2
  rw [holdsCode_cAnd, holdsCode_cIsHermitian, holdsCode_cAnd, holdsCode_cLt, holdsCode_cLt,
    evalTerm_cZero, evalTerm_cxNormSq, evalTerm_cMul, Matrix.posDef_iff_dotProduct_mulVec]
  refine and_congr_right fun hH => ?_
  have h00_im : (A 0 0).im = 0 := by
    have h := congrArg Complex.im (congrFun (congrFun hH.eq 0) 0)
    simp only [Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_im] at h; linarith
  have h11_im : (A 1 1).im = 0 := by
    have h := congrArg Complex.im (congrFun (congrFun hH.eq 1) 1)
    simp only [Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_im] at h; linarith
  have h10 : A 1 0 = star (A 0 1) := by
    have h := congrFun (congrFun hH.eq 1) 0
    simpa [A, Matrix.conjTranspose_apply] using h.symm
  have hA00 : A 0 0 = ((A 0 0).re : ℂ) := Complex.ext rfl (by simp [h00_im])
  have hA11 : A 1 1 = ((A 1 1).re : ℂ) := Complex.ext rfl (by simp [h11_im])
  have hquad : ∀ v : Fin 2 → ℂ,
      (star v ⬝ᵥ (A *ᵥ v)).im = 0 ∧
      (star v ⬝ᵥ (A *ᵥ v)).re =
        (A 0 0).re * ‖v 0‖ ^ 2 + 2 * (star (v 0) * A 0 1 * v 1).re + (A 1 1).re * ‖v 1‖ ^ 2 := by
    intro v
    have hexp : star v ⬝ᵥ (A *ᵥ v) =
        ((A 0 0).re : ℂ) * (star (v 0) * v 0) +
        (star (v 0) * A 0 1 * v 1 + star (star (v 0) * A 0 1 * v 1)) +
        ((A 1 1).re : ℂ) * (star (v 1) * v 1) := by
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Pi.star_apply, star_mul, star_star]
      rw [h10]
      conv_lhs =>
        rw [hA00, hA11]
      ring
    have hz0 : star (v 0) * v 0 = ((‖v 0‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow]
    have hz1 : star (v 1) * v 1 = ((‖v 1‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow]
    have hadd_conj : ∀ z : ℂ, z + star z = ((2 * z.re : ℝ) : ℂ) := fun z => by
      apply Complex.ext <;> simp; ring
    rw [hexp, hz0, hz1, hadd_conj]
    constructor
    · simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, mul_zero, add_zero]
    · simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero]
  have h00_re : evalTerm env (M 0 0).1 = (A 0 0).re := rfl
  have h11_re : evalTerm env (M 1 1).1 = (A 1 1).re := rfl
  have h01_eq : evalCx env (M 0 1) = A 0 1 := rfl
  rw [h00_re, h11_re, h01_eq]
  constructor
  · rintro ⟨h00_pos, hdet_pos⟩ v hv
    rw [Complex.lt_def]
    refine ⟨?_, (hquad v).1.symm⟩
    simp only [Complex.zero_re]
    rw [(hquad v).2]
    have hcsq : (A 0 0).re *
        ((A 0 0).re * ‖v 0‖ ^ 2 + 2 * (star (v 0) * A 0 1 * v 1).re + (A 1 1).re * ‖v 1‖ ^ 2) =
        ‖((A 0 0).re : ℂ) * v 0 + A 0 1 * v 1‖ ^ 2 +
          ((A 0 0).re * (A 1 1).re - ‖A 0 1‖ ^ 2) * ‖v 1‖ ^ 2 := by
      have hn : ‖((A 0 0).re : ℂ) * v 0 + A 0 1 * v 1‖ ^ 2 =
          (A 0 0).re ^ 2 * ‖v 0‖ ^ 2 + 2 * (A 0 0).re * (star (v 0) * A 0 1 * v 1).re +
            ‖A 0 1‖ ^ 2 * ‖v 1‖ ^ 2 := by
        have h1 : (((‖((A 0 0).re : ℂ) * v 0 + A 0 1 * v 1‖ ^ 2 : ℝ) : ℂ)) =
            star (((A 0 0).re : ℂ) * v 0 + A 0 1 * v 1) * (((A 0 0).re : ℂ) * v 0 + A 0 1 * v 1) := by
          rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow]
        have hre := congrArg Complex.re h1
        simp only [Complex.ofReal_re] at hre
        rw [hre]
        have hexp2 : star (((A 0 0).re : ℂ) * v 0 + A 0 1 * v 1) * (((A 0 0).re : ℂ) * v 0 + A 0 1 * v 1) =
            (((A 0 0).re ^ 2 * ‖v 0‖ ^ 2 : ℝ) : ℂ) +
            (((A 0 0).re : ℂ) * (star (v 0) * A 0 1 * v 1 + star (star (v 0) * A 0 1 * v 1))) +
            (((‖A 0 1‖ ^ 2 * ‖v 1‖ ^ 2 : ℝ) : ℂ)) := by
          have hz0 : star (v 0) * v 0 = ((‖v 0‖ ^ 2 : ℝ) : ℂ) := by
            rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow]
          have hz1 : star (v 1) * v 1 = ((‖v 1‖ ^ 2 : ℝ) : ℂ) := by
            rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow]
          have ha01 : star (A 0 1) * A 0 1 = ((‖A 0 1‖ ^ 2 : ℝ) : ℂ) := by
            rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow]
          have hrstar : star (((A 0 0).re : ℂ)) = ((A 0 0).re : ℂ) := by
            rw [Complex.star_def, Complex.conj_ofReal]
          simp only [star_add, star_mul, star_star, hrstar, Complex.ofReal_mul]
          rw [← hz0, ← hz1, ← ha01, Complex.ofReal_pow]
          ring
        rw [hexp2]
        have hadd_conj : ∀ z : ℂ, z + star z = ((2 * z.re : ℝ) : ℂ) := fun z => by
          apply Complex.ext <;> simp; ring
        rw [hadd_conj]
        simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, zero_mul, sub_zero]
        ring
      rw [hn]; ring
    have hrhs_pos : 0 < ‖((A 0 0).re : ℂ) * v 0 + A 0 1 * v 1‖ ^ 2 +
        ((A 0 0).re * (A 1 1).re - ‖A 0 1‖ ^ 2) * ‖v 1‖ ^ 2 := by
      by_cases hv1 : v 1 = 0
      · have hv0 : v 0 ≠ 0 := by
          intro h0; apply hv; ext i; fin_cases i <;> simp [h0, hv1]
        rw [hv1, mul_zero, add_zero, norm_zero]
        simp only [zero_pow (by norm_num : 2 ≠ 0), mul_zero, add_zero, norm_mul,
          Complex.norm_real, Real.norm_of_nonneg (le_of_lt h00_pos)]
        have hpos' : 0 < (A 0 0).re * ‖v 0‖ := mul_pos h00_pos (norm_pos_iff.mpr hv0)
        nlinarith
      · have h2 : 0 < ((A 0 0).re * (A 1 1).re - ‖A 0 1‖ ^ 2) * ‖v 1‖ ^ 2 :=
          mul_pos (by linarith) (sq_pos_of_pos (norm_pos_iff.mpr hv1))
        linarith [sq_nonneg ‖((A 0 0).re : ℂ) * v 0 + A 0 1 * v 1‖]
    nlinarith
  · intro hpos
    have hv0_ne : (![(1 : ℂ), 0] : Fin 2 → ℂ) ≠ 0 := fun h => by
      have := congrFun h 0; simp at this
    have h00_pos : 0 < (A 0 0).re := by
      have h1 := (Complex.lt_def.mp (hpos hv0_ne)).1
      rw [(hquad _).2] at h1
      simpa using h1
    refine ⟨h00_pos, ?_⟩
    let w : Fin 2 → ℂ := ![-A 0 1, ((A 0 0).re : ℂ)]
    have hw_ne : w ≠ 0 := fun h => by
      have := congrFun h 1
      change ((A 0 0).re : ℂ) = 0 at this
      have hre0 := congrArg Complex.re this
      simp at hre0; linarith
    have h1 := (Complex.lt_def.mp (hpos hw_ne)).1
    rw [(hquad w).2] at h1
    have hw0 : w 0 = -A 0 1 := rfl
    have hw1 : w 1 = ((A 0 0).re : ℂ) := rfl
    rw [hw0, hw1, norm_neg, Complex.norm_real, Real.norm_of_nonneg (le_of_lt h00_pos)] at h1
    have hcross : (star (-A 0 1) * A 0 1 * ((A 0 0).re : ℂ)).re = -‖A 0 1‖ ^ 2 * (A 0 0).re := by
      rw [star_neg, neg_mul, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow]
      simp only [Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.ofReal_re,
        Complex.ofReal_im, mul_zero, sub_zero]
    rw [hcross] at h1
    simp only [Complex.zero_re] at h1
    nlinarith

/-- Positive scalar scaling preserves `PosDef`. -/
theorem posDef_smul_pos_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℂ} {s : ℝ} (hs : 0 < s) :
    (((s : ℂ) • M).PosDef) ↔ M.PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec, Matrix.posDef_iff_dotProduct_mulVec]
  have hH_iff : ((s : ℂ) • M).IsHermitian ↔ M.IsHermitian := by
    constructor
    · intro h
      have h1 := h.eq
      rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal] at h1
      have hne : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hs)
      ext i j
      have hij := congrFun (congrFun h1 i) j
      simp only [Matrix.smul_apply, smul_eq_mul] at hij
      exact mul_left_cancel₀ hne hij
    · intro h
      rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, h.eq]
  refine and_congr hH_iff (forall_congr' fun v => imp_congr_right fun _ => ?_)
  rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Complex.lt_def, Complex.lt_def]
  simp only [Complex.zero_re, Complex.zero_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
  exact and_congr (mul_pos_iff_of_pos_left hs)
    ⟨fun h => (mul_eq_zero.mp h.symm).resolve_left (ne_of_gt hs) |>.symm,
     fun h => by rw [← h, mul_zero]⟩

/-- Base-`d` digit expansion identity for any `x < d ^ n`. -/
private theorem base_d_digit_sum {d : ℕ} (_hd : 0 < d) :
    ∀ (n x : ℕ), x < d ^ n →
      ∑ i : Fin n, ((x / d ^ i.val) % d) * d ^ i.val = x := by
  intro n
  induction n with
  | zero => intro x hx; simp at hx; simp [hx]
  | succ n ih =>
    intro x hx
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, Nat.div_one, mul_one, Fin.val_succ, pow_succ']
    have hlt : x / d < d ^ n := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hx)
    have hmul : ∑ i : Fin n, (x / (d * d ^ i.val) % d) * (d * d ^ i.val) =
        d * ∑ i : Fin n, ((x / d) / d ^ i.val % d) * d ^ i.val := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Nat.div_div_eq_div_mul]; ring
    rw [hmul, ih (x / d) hlt, add_comm]
    exact Nat.div_add_mod x d

/-- Base-`d` coordinate formula for `replaceMid m (finFunctionFinEquiv.symm a) (finFunctionFinEquiv.symm μ)`. -/
theorem finFunctionFinEquiv_replaceMid {d m : ℕ} (hd : 0 < d)
    (a : Fin (d ^ (m + (2 * m + 1) + m))) (μ : Fin (d ^ (2 * m + 1))) :
    (finFunctionFinEquiv (replaceMid m (finFunctionFinEquiv.symm a) (finFunctionFinEquiv.symm μ)) : ℕ) =
      a.val % d ^ m + μ.val * d ^ m + (a.val / d ^ (m + (2 * m + 1))) * d ^ (m + (2 * m + 1)) := by
  let lenI := m + (2 * m + 1) + m
  let aN : ℕ := a.val
  let μN : ℕ := μ.val
  let rhs := aN % d ^ m + μN * d ^ m + (aN / d ^ (m + (2 * m + 1))) * d ^ (m + (2 * m + 1))
  have h1 : aN % d ^ m < d ^ m := Nat.mod_lt _ (Nat.pow_pos hd)
  have h2 : μN < d ^ (2 * m + 1) := μ.isLt
  have h3 : aN / d ^ (m + (2 * m + 1)) < d ^ m := by
    rw [Nat.div_lt_iff_lt_mul (Nat.pow_pos hd), ← pow_add]
    have heq : m + (m + (2 * m + 1)) = m + (2 * m + 1) + m := by omega
    rw [heq]; exact a.isLt
  have hlow : aN % d ^ m + μN * d ^ m < d ^ (m + (2 * m + 1)) := by
    have hpow1 : d ^ (m + (2 * m + 1)) = d ^ m * d ^ (2 * m + 1) := pow_add d m (2 * m + 1)
    rw [hpow1]
    calc aN % d ^ m + μN * d ^ m
        < d ^ m + μN * d ^ m := Nat.add_lt_add_right h1 _
      _ = (μN + 1) * d ^ m := by ring
      _ ≤ d ^ (2 * m + 1) * d ^ m := Nat.mul_le_mul_right _ h2
      _ = d ^ m * d ^ (2 * m + 1) := mul_comm _ _
  have hrhs_lt : rhs < d ^ lenI := by
    have hpow2 : d ^ lenI = d ^ (m + (2 * m + 1)) * d ^ m := by
      dsimp only [lenI]; rw [pow_add]
    dsimp only [rhs]
    rw [hpow2]
    calc aN % d ^ m + μN * d ^ m + aN / d ^ (m + (2 * m + 1)) * d ^ (m + (2 * m + 1))
        < d ^ (m + (2 * m + 1)) + aN / d ^ (m + (2 * m + 1)) * d ^ (m + (2 * m + 1)) :=
          Nat.add_lt_add_right hlow _
      _ = (aN / d ^ (m + (2 * m + 1)) + 1) * d ^ (m + (2 * m + 1)) := by ring
      _ ≤ d ^ m * d ^ (m + (2 * m + 1)) := Nat.mul_le_mul_right _ h3
      _ = d ^ (m + (2 * m + 1)) * d ^ m := mul_comm _ _
  have hdig : ∀ k : Fin lenI,
      (replaceMid m (finFunctionFinEquiv.symm a) (finFunctionFinEquiv.symm μ) k).val =
      (rhs / d ^ k.val) % d := by
    intro k
    dsimp only [replaceMid, rhs]
    by_cases hk : m ≤ k.val ∧ k.val < m + (2 * m + 1)
    · simp only [hk, ↓reduceDIte]
      change (μN / d ^ (k.val - m)) % d = _
      have hpowA : d ^ (m + (2 * m + 1)) = d ^ k.val * (d * d ^ (m + (2 * m + 1) - k.val - 1)) := by
        rw [← pow_succ', ← pow_add]; congr 1; omega
      have hpowB : d ^ k.val = d ^ m * d ^ (k.val - m) := by rw [← pow_add]; congr 1; omega
      have hsplit : (aN % d ^ m + μN * d ^ m + aN / d ^ (m + (2 * m + 1)) * d ^ (m + (2 * m + 1))) / d ^ k.val =
          (aN % d ^ m + μN * d ^ m) / d ^ k.val +
            aN / d ^ (m + (2 * m + 1)) * (d * d ^ (m + (2 * m + 1) - k.val - 1)) := by
        set qH := aN / d ^ (m + (2 * m + 1))
        have heq : aN % d ^ m + μN * d ^ m + qH * d ^ (m + (2 * m + 1)) =
            (aN % d ^ m + μN * d ^ m) +
              d ^ k.val * (qH * (d * d ^ (m + (2 * m + 1) - k.val - 1))) := by
          rw [hpowA]; ring
        rw [heq, Nat.add_mul_div_left _ _ (Nat.pow_pos hd)]
      rw [hsplit]
      have hmod_kill : ((aN % d ^ m + μN * d ^ m) / d ^ k.val +
          aN / d ^ (m + (2 * m + 1)) * (d * d ^ (m + (2 * m + 1) - k.val - 1))) % d =
          ((aN % d ^ m + μN * d ^ m) / d ^ k.val) % d := by
        have hmul : aN / d ^ (m + (2 * m + 1)) * (d * d ^ (m + (2 * m + 1) - k.val - 1)) =
            d * (aN / d ^ (m + (2 * m + 1)) * d ^ (m + (2 * m + 1) - k.val - 1)) := by ring
        rw [hmul, Nat.add_mul_mod_self_left]
      rw [hmod_kill, hpowB, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_right _ _ (Nat.pow_pos hd),
        Nat.div_eq_of_lt h1, zero_add]
    · simp only [hk, ↓reduceDIte]
      change (aN / d ^ k.val) % d = _
      by_cases hlt_m : k.val < m
      · have hpow1 : d ^ m = d ^ k.val * (d * d ^ (m - k.val - 1)) := by
          rw [← pow_succ', ← pow_add]; congr 1; omega
        have hpow2 : d ^ (m + (2 * m + 1)) = d ^ k.val * (d * d ^ (m + (2 * m + 1) - k.val - 1)) := by
          rw [← pow_succ', ← pow_add]; congr 1; omega
        have hdiv : (aN % d ^ m + μN * d ^ m + aN / d ^ (m + (2 * m + 1)) * d ^ (m + (2 * m + 1))) / d ^ k.val =
            (aN % d ^ m) / d ^ k.val +
              d * (μN * d ^ (m - k.val - 1) + aN / d ^ (m + (2 * m + 1)) * d ^ (m + (2 * m + 1) - k.val - 1)) := by
          set rM := aN % d ^ m
          set qH := aN / d ^ (m + (2 * m + 1))
          have heq : rM + μN * d ^ m + qH * d ^ (m + (2 * m + 1)) =
              rM + d ^ k.val * (d * (μN * d ^ (m - k.val - 1) +
                qH * d ^ (m + (2 * m + 1) - k.val - 1))) := by
            rw [hpow1, hpow2]; ring
          rw [heq, Nat.add_mul_div_left _ _ (Nat.pow_pos hd)]
        rw [hdiv, Nat.add_mul_mod_self_left, hpow1, Nat.mod_mul_right_div_self, Nat.mod_mul_right_mod]
      · have hge : m + (2 * m + 1) ≤ k.val := by omega
        have hpow : d ^ k.val = d ^ (m + (2 * m + 1)) * d ^ (k.val - (m + (2 * m + 1))) := by
          rw [← pow_add]; congr 1; omega
        rw [hpow, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul,
          Nat.add_mul_div_right _ _ (Nat.pow_pos hd), Nat.div_eq_of_lt hlow, zero_add]
  change (finFunctionFinEquiv (replaceMid m (finFunctionFinEquiv.symm a) (finFunctionFinEquiv.symm μ)) : ℕ) = rhs
  rw [finFunctionFinEquiv_apply, ← base_d_digit_sum hd lenI rhs hrhs_lt]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [hdig k]

/-- Base-`d` coordinate formula for a crossing `r`-site slice split at `2 * m` (`start < 2 * m < start + r`). -/
theorem finFunctionFinEquiv_crossSlice {d r lenI start L_len : ℕ} (hd : 0 < d)
    (hL_pos : L_len ≤ r) (hbound : start + r ≤ lenI)
    (a b : Fin (d ^ lenI)) :
    (finFunctionFinEquiv (fun i : Fin r =>
      if i.val < L_len then finFunctionFinEquiv.symm a ⟨start + i.val, by omega⟩
      else finFunctionFinEquiv.symm b ⟨start + i.val, by omega⟩) : ℕ) =
      (a.val / d ^ start) % d ^ L_len +
      ((b.val / d ^ (start + L_len)) % d ^ (r - L_len)) * d ^ L_len := by
  let R_len := r - L_len
  let rhs := (a.val / d ^ start) % d ^ L_len + ((b.val / d ^ (start + L_len)) % d ^ R_len) * d ^ L_len
  have h1 : (a.val / d ^ start) % d ^ L_len < d ^ L_len := Nat.mod_lt _ (Nat.pow_pos hd)
  have h2 : (b.val / d ^ (start + L_len)) % d ^ R_len < d ^ R_len := Nat.mod_lt _ (Nat.pow_pos hd)
  have hrhs_lt : rhs < d ^ r := by
    have hpow : d ^ r = d ^ R_len * d ^ L_len := by
      rw [← pow_add]; congr 1; dsimp only [R_len]; omega
    dsimp only [rhs]; rw [hpow]
    calc (a.val / d ^ start) % d ^ L_len + ((b.val / d ^ (start + L_len)) % d ^ R_len) * d ^ L_len
        < d ^ L_len + ((b.val / d ^ (start + L_len)) % d ^ R_len) * d ^ L_len := Nat.add_lt_add_right h1 _
      _ = ((b.val / d ^ (start + L_len)) % d ^ R_len + 1) * d ^ L_len := by ring
      _ ≤ d ^ R_len * d ^ L_len := Nat.mul_le_mul_right _ h2
  change (finFunctionFinEquiv _ : ℕ) = rhs
  rw [finFunctionFinEquiv_apply, ← base_d_digit_sum hd r rhs hrhs_lt]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  congr 1
  by_cases hi : i.val < L_len
  · rw [if_pos hi]
    change (a.val / d ^ (start + i.val)) % d = (rhs / d ^ i.val) % d
    have hpow : d ^ L_len = d ^ i.val * (d * d ^ (L_len - i.val - 1)) := by
      rw [← pow_succ', ← pow_add]; congr 1; omega
    dsimp only [rhs]
    have hdiv : ((a.val / d ^ start) % d ^ L_len +
        (b.val / d ^ (start + L_len)) % d ^ R_len * d ^ L_len) / d ^ i.val =
        ((a.val / d ^ start) % d ^ L_len) / d ^ i.val +
          d * ((b.val / d ^ (start + L_len)) % d ^ R_len * d ^ (L_len - i.val - 1)) := by
      have heq : (a.val / d ^ start) % d ^ L_len +
          (b.val / d ^ (start + L_len)) % d ^ R_len * d ^ L_len =
          (a.val / d ^ start) % d ^ L_len +
            d ^ i.val * (d * ((b.val / d ^ (start + L_len)) % d ^ R_len * d ^ (L_len - i.val - 1))) := by
        rw [hpow]; ring
      rw [heq, Nat.add_mul_div_left _ _ (Nat.pow_pos hd)]
    rw [hdiv, Nat.add_mul_mod_self_left, hpow, Nat.mod_mul_right_div_self, Nat.mod_mul_right_mod,
      Nat.div_div_eq_div_mul, ← pow_add]
  · rw [if_neg hi]
    change (b.val / d ^ (start + i.val)) % d = (rhs / d ^ i.val) % d
    have hpow : d ^ i.val = d ^ L_len * d ^ (i.val - L_len) := by
      rw [← pow_add]; congr 1; omega
    have hpowR : d ^ R_len = d ^ (i.val - L_len) * (d * d ^ (R_len - (i.val - L_len) - 1)) := by
      rw [← pow_succ', ← pow_add]; congr 1; dsimp only [R_len]; have := i.isLt; omega
    dsimp only [rhs]
    rw [hpow, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_right _ _ (Nat.pow_pos hd),
      Nat.div_eq_of_lt h1, zero_add, hpowR, Nat.mod_mul_right_div_self, Nat.mod_mul_right_mod,
      Nat.div_div_eq_div_mul, ← pow_add]
    have heq : start + L_len + (i.val - L_len) = start + i.val := by omega
    rw [heq]

/-! ### Part 2: Concrete Code-Level Builders for Section 7 (`encodeThresholdLowerCode`) -/

/-- Partial trace over copy 2 (`twoCopyLeftMarginal`) in base-`NI` two-copy coordinates. -/
def cTwoCopyLeftMarg (NI : ℕ) (eta : ℕ → ℕ → CxCode) (a b : ℕ) : CxCode :=
  cxSumList ((List.range NI).map (fun c => eta (a * NI + c) (b * NI + c)))

/-- Partial trace over copy 1 (`twoCopyRightMarginal`) in base-`NI` two-copy coordinates. -/
def cTwoCopyRightMarg (NI : ℕ) (eta : ℕ → ℕ → CxCode) (a b : ℕ) : CxCode :=
  cxSumList ((List.range NI).map (fun c => eta (c * NI + a) (c * NI + b)))

/-- Entry of `embedTwoWindow` for `X` on `2*k + 1` sites embedded into `I × I`. -/
def cEmbedTwoWindow (d k m : ℕ) (X : ℕ → ℕ → CxCode) (idx1 idx2 : ℕ) : CxCode :=
  let NI := d ^ (m + (2 * m + 1) + m)
  let NK := d ^ (2 * k + 1)
  let pad := 2 * m - k
  let dPad := d ^ pad
  let dPadK := d ^ (pad + (2 * k + 1))
  let a1 := idx1 / NI; let b1 := idx1 % NI
  let a2 := idx2 / NI; let b2 := idx2 % NI
  if decide (a1 % dPad = a2 % dPad) && decide (a1 / dPadK = a2 / dPadK) &&
     decide (b1 % dPad = b2 % dPad) && decide (b1 / dPadK = b2 / dPadK) then
    let a1' := (a1 / dPad) % NK; let b1' := (b1 / dPad) % NK
    let a2' := (a2 / dPad) % NK; let b2' := (b2 / dPad) % NK
    X (a1' * NK + b1') (a2' * NK + b2')
  else cxZero

/-- Entry of `meetingHamOnI d r m _ _ P` at `(a, b)`. -/
def cMeetingHamOnI (d r m : ℕ) (P : ℕ → ℕ → CxCode) (a b : ℕ) : CxCode :=
  cxSumList ((List.range (2 * m + r)).map (fun j =>
    cEmbedEntry d (m - (r - 1) + j) r P a b))

/-- Entry of `twoWindowSumHam` at `(idx1, idx2)`. -/
def cTwoWindowSumHam (d r m : ℕ) (P : ℕ → ℕ → CxCode) (idx1 idx2 : ℕ) : CxCode :=
  let NI := d ^ (m + (2 * m + 1) + m)
  let a1 := idx1 / NI; let b1 := idx1 % NI
  let a2 := idx2 / NI; let b2 := idx2 % NI
  cxAdd
    (if decide (b1 = b2) then cMeetingHamOnI d r m P a1 a2 else cxZero)
    (if decide (a1 = a2) then cMeetingHamOnI d r m P b1 b2 else cxZero)

/-- Entry of `embedCrossTerm ... j false true P` at `(idx1, idx2)`. -/
def cEmbedCrossTermFT (d r m j : ℕ) (P : ℕ → ℕ → CxCode) (idx1 idx2 : ℕ) : CxCode :=
  let NI := d ^ (m + (2 * m + 1) + m)
  let start := 2 * m - (r - 1) + j
  let L_len := 2 * m - start
  let R_len := r - L_len
  let dStart := d ^ start
  let dMid := d ^ (2 * m)
  let dEnd := d ^ (start + r)
  let dL := d ^ L_len
  let dR := d ^ R_len
  let a1 := idx1 / NI; let b1 := idx1 % NI
  let a2 := idx2 / NI; let b2 := idx2 % NI
  if decide (a1 % dStart = a2 % dStart) && decide (a1 / dMid = a2 / dMid) &&
     decide (b1 % dMid = b2 % dMid) && decide (b1 / dEnd = b2 / dEnd) then
    let s1 := (a1 / dStart) % dL + ((b1 / dMid) % dR) * dL
    let s2 := (a2 / dStart) % dL + ((b2 / dMid) % dR) * dL
    P s1 s2
  else cxZero

/-- Entry of `embedCrossTerm ... j true false P` at `(idx1, idx2)`. -/
def cEmbedCrossTermTF (d r m j : ℕ) (P : ℕ → ℕ → CxCode) (idx1 idx2 : ℕ) : CxCode :=
  let NI := d ^ (m + (2 * m + 1) + m)
  let start := 2 * m - (r - 1) + j
  let L_len := 2 * m - start
  let R_len := r - L_len
  let dStart := d ^ start
  let dMid := d ^ (2 * m)
  let dEnd := d ^ (start + r)
  let dL := d ^ L_len
  let dR := d ^ R_len
  let a1 := idx1 / NI; let b1 := idx1 % NI
  let a2 := idx2 / NI; let b2 := idx2 % NI
  if decide (b1 % dStart = b2 % dStart) && decide (b1 / dMid = b2 / dMid) &&
     decide (a1 % dMid = a2 % dMid) && decide (a1 / dEnd = a2 / dEnd) then
    let s1 := (b1 / dStart) % dL + ((a1 / dMid) % dR) * dL
    let s2 := (b2 / dStart) % dL + ((a2 / dMid) % dR) * dL
    P s1 s2
  else cxZero

/-- Entry of `twoWindowCrossDiff` at `(idx1, idx2)`. -/
def cTwoWindowCrossDiff (d r m : ℕ) (P : ℕ → ℕ → CxCode) (idx1 idx2 : ℕ) : CxCode :=
  let NI := d ^ (m + (2 * m + 1) + m)
  let a1 := idx1 / NI; let b1 := idx1 % NI
  let a2 := idx2 / NI; let b2 := idx2 % NI
  cxSumList ((List.range (r - 1)).map (fun j =>
    let start := 2 * m - (r - 1) + j
    let ff := if decide (b1 = b2) then cEmbedEntry d start r P a1 a2 else cxZero
    let tt := if decide (a1 = a2) then cEmbedEntry d start r P b1 b2 else cxZero
    cxSub (cxSub (cxAdd (cEmbedCrossTermFT d r m j P idx1 idx2)
                        (cEmbedCrossTermTF d r m j P idx1 idx2)) ff) tt))

/-- Entry of `twoWindowZ d r k m _ _ _ P X` at `(idx1, idx2)`. -/
def cTwoWindowZ (d r k m : ℕ) (P X : ℕ → ℕ → CxCode) (idx1 idx2 : ℕ) : CxCode :=
  let NI := d ^ (m + (2 * m + 1) + m)
  let N2I := NI * NI
  let xe := cEmbedTwoWindow d k m X
  let h12 := cTwoWindowSumHam d r m P
  let crossD := cTwoWindowCrossDiff d r m P
  cxAdd (cxSub (cMatMulEntry N2I h12 xe idx1 idx2) (cMatMulEntry N2I xe h12 idx1 idx2))
        (cMatMulEntry N2I crossD xe idx1 idx2)

/-- Entry `(a, b)` of `stateTensorChoi α C_ν Y` (`a, b < 2`). -/
def cStateTensorChoi (NI : ℕ) (A Cnu Y : ℕ → ℕ → CxCode) (a b : ℕ) : CxCode :=
  cxSumList ((List.range NI).flatMap (fun s1 =>
    (List.range NI).flatMap (fun t1 =>
      (List.range NI).flatMap (fun s2 =>
        (List.range NI).map (fun t2 =>
          cxMul (cxMul (A t1 s1) (Cnu (a * NI + s2) (b * NI + t2)))
                (Y (s1 * NI + s2) (t1 * NI + t2)))))))

/-- Entry `(a, b)` of `extendChannelId C_T A` on `I` (`a, b < NI`). -/
def cExtendChannelId (d m : ℕ) (CT A : ℕ → ℕ → CxCode) (a b : ℕ) : CxCode :=
  let NJ := d ^ (2 * m + 1)
  let dm := d ^ m
  let dmJ := d ^ (m + (2 * m + 1))
  let midA := (a / dm) % NJ
  let midB := (b / dm) % NJ
  cxSumList ((List.range NJ).flatMap (fun mu =>
    (List.range NJ).map (fun nu =>
      let repA := a % dm + mu * dm + (a / dmJ) * dmJ
      let repB := b % dm + nu * dm + (b / dmJ) * dmJ
      cxMul (CT (midA * NJ + mu) (midB * NJ + nu)) (A repA repB))))

/-- Entry `(a, b)` of `applyUCPChoi C A` (`a, b < Nout`, input size `Nin`). -/
def cApplyUCPChoi (Nin : ℕ) (C A : ℕ → ℕ → CxCode) (a b : ℕ) : CxCode :=
  cxSumList ((List.range Nin).flatMap (fun i =>
    (List.range Nin).map (fun j =>
      cxMul (C (a * Nin + i) (b * Nin + j)) (A i j))))

/-- Formula encoding `IsUCPChoi C` for Choi matrix `C` of size `(Nout * Nin) × (Nout * Nin)`. -/
def cIsUCPChoi (Nin Nout dep : ℕ) (C : ℕ → ℕ → ℕ → CxCode) : ℕ :=
  cAnd (cPosSemidef (Nout * Nin) dep C)
    (cAndList ((List.range Nout).flatMap (fun a =>
      (List.range Nout).map (fun b =>
        let pTr := cxSumList ((List.range Nin).map (fun i => C dep (a * Nin + i) (b * Nin + i)))
        let rhs := if decide (a = b) then cOne else cZero
        cAnd (cEq pTr.1 rhs) (cEq pTr.2 cZero)))))

/-- Formula encoding `SatisfiesEq14 d r m _ _ P A 0` (`∀ Y, E.im = 0 ∧ 0 ≤ E.re`). -/
def cSatisfiesEq14Zero (d r m dep : ℕ) (P A : ℕ → ℕ → ℕ → CxCode) : ℕ :=
  let NI := d ^ (m + (2 * m + 1) + m)
  let NJ := d ^ (2 * m + 1)
  let depY := dep + 2 * (NJ * NJ)
  let yAt (a b : ℕ) : CxCode := cxVarAt depY dep (a * NJ + b)
  let yeAt (a b : ℕ) : CxCode := cEmbedEntry d m (2 * m + 1) yAt a b
  let yeHAt (a b : ℕ) : CxCode := cxConj (yeAt b a)
  let hjAt := cMeetingHamOnI d r m (P depY)
  let commAt (a b : ℕ) : CxCode :=
    cxSub (cMatMulEntry NI hjAt yeAt a b) (cMatMulEntry NI yeAt hjAt a b)
  let eVal : CxCode := cDensityEval NI (A depY) (cMatMulEntry NI yeHAt commAt)
  cForallN (2 * (NJ * NJ)) (cAnd (cEq eVal.2 cZero) (cLe cZero eVal.1))

/-- Cleared-denominator `2×2` matrix `s1 • M - s2 • I` where `s1, s2` are real term codes. -/
def cScaledSubDiag (s1 s2 : ℕ) (M : ℕ → ℕ → CxCode) (a b : ℕ) : CxCode :=
  let mScaled : CxCode := (cMul s1 (M a b).1, cMul s1 (M a b).2)
  if decide (a = b) then (cSub mScaled.1 s2, mScaled.2) else mScaled

/-- Cleared-denominator `2×2` matrix `s2 • I - s1 • M` where `s1, s2` are real term codes. -/
def cDiagSubScaled (s2 s1 : ℕ) (M : ℕ → ℕ → CxCode) (a b : ℕ) : CxCode :=
  let mScaled : CxCode := (cMul s1 (M a b).1, cMul s1 (M a b).2)
  if decide (a = b) then (cSub s2 mScaled.1, cNeg mScaled.2) else (cNeg mScaled.1, cNeg mScaled.2)

/-- Core formula builder for `encodeThresholdLowerCode` given valid `(d, r, boxList, lCode, qCode, k, m)`. -/
def encodeThresholdLowerBody (d r : ℕ) (boxList : List ℕ) (lCode qCode k m : ℕ) : ℕ :=
  let Nr := d ^ r
  let lenI := m + (2 * m + 1) + m
  let NI := d ^ lenI
  let NJ := d ^ (2 * m + 1)
  let NK := d ^ (2 * k + 1)
  let N2I := NI * NI
  let N2K := NK * NK
  -- Block 0: `∃ X` (`2 * N2K * N2K` real vars at offset `0`)
  let offX := 0
  let dep1 := 2 * (N2K * N2K)
  -- Block 1: `∀ pHat` (`2 * Nr * Nr` real vars at offset `dep1`)
  let offP := dep1
  let dep2 := dep1 + 2 * (Nr * Nr)
  -- Cleared-denominator positive scalar terms from `(lCode, qCode)`:
  let tL := cConst lCode
  let tQ := cConst qCode
  let t4Q := cMul (cConst (codeNatRat 4)) tQ
  let t3QpL := cAdd (cMul (cConst (codeNatRat 3)) tQ) tL
  let t4L := cMul (cConst (codeNatRat 4)) tL
  let tQp3L := cAdd tQ (cMul (cConst (codeNatRat 3)) tL)
  let tQmL := cSub tQ tL
  let s4Q2 := cMul t4Q t4Q
  let s3QpL2 := cMul t3QpL t3QpL
  let s4L2 := cMul t4L t4L
  let sQp3L2 := cMul tQp3L tQp3L
  let s64 := cConst (codeNatRat 64)
  let sQmL2 := cMul tQmL tQmL
  let xAt (dep a b : ℕ) : CxCode := cxVarAt dep offX (a * N2K + b)
  let pAt (dep a b : ℕ) : CxCode := cxVarAt dep offP (a * Nr + b)
  -- Branch A (`∀ η`, `2 * N2I * N2I` real vars at offset `dep2`):
  let offEta := dep2
  let depEta := dep2 + 2 * (N2I * N2I)
  let etaAt (dep a b : ℕ) : CxCode := cxVarAt dep offEta (a * N2I + b)
  let trEta : CxCode := cxSumList ((List.range N2I).map (fun i => etaAt depEta i i))
  let admEta : ℕ :=
    cAnd (cPosSemidef N2I depEta etaAt)
      (cAnd (cAnd (cEq trEta.1 cOne) (cEq trEta.2 cZero))
        (cAnd (cSatisfiesEq14Zero d r m depEta pAt (fun dep => cTwoCopyLeftMarg NI (etaAt dep)))
              (cSatisfiesEq14Zero d r m depEta pAt (fun dep => cTwoCopyRightMarg NI (etaAt dep)))))
  let xeEta := cEmbedTwoWindow d k m (xAt depEta)
  let xeHEta (a b : ℕ) : CxCode := cxConj (xeEta b a)
  let zEta := cTwoWindowZ d r k m (pAt depEta) (xAt depEta)
  let zHEta (a b : ℕ) : CxCode := cxConj (zEta b a)
  let etaXX := cDensityEval N2I (etaAt depEta) (cMatMulEntry N2I xeHEta xeEta)
  let etaZZ := cDensityEval N2I (etaAt depEta) (cMatMulEntry N2I zHEta zEta)
  let etaConcl : ℕ :=
    cAnd (cLt s3QpL2 (cMul s4Q2 etaXX.1))
      (cAnd (cLt (cMul s4L2 etaXX.1) sQp3L2)
            (cLt (cMul s64 etaZZ.1) sQmL2))
  let etaBranch : ℕ := cForallN (2 * (N2I * N2I)) (cImp admEta etaConcl)
  -- Branch B (`∀ α` then `∀ C_ν`):
  let offA := dep2
  let depA := dep2 + 2 * (NI * NI)
  let offNu := depA
  let depNu := depA + 2 * ((2 * NI) * (2 * NI))
  let aAt (dep a b : ℕ) : CxCode := cxVarAt dep offA (a * NI + b)
  let nuAt (dep a b : ℕ) : CxCode := cxVarAt dep offNu (a * (2 * NI) + b)
  let trA : CxCode := cxSumList ((List.range NI).map (fun i => aAt depNu i i))
  let densA : ℕ := cAnd (cPosSemidef NI depNu aAt) (cAnd (cEq trA.1 cOne) (cEq trA.2 cZero))
  let eq14A : ℕ := cSatisfiesEq14Zero d r m depNu pAt aAt
  -- `AdmissibleNu`: `IsUCPChoi C_ν ∧ ∀ C_T, IsUCPChoi C_T → ∀ i < 2, -l ≤ m * (ν(T(H_J) - H_J)_{ii}).re`
  let offT := depNu
  let depT := depNu + 2 * ((NJ * NJ) * (NJ * NJ))
  let tAt (dep a b : ℕ) : CxCode := cxVarAt dep offT (a * (NJ * NJ) + b)
  let hjT := cMeetingHamOnI d r m (pAt depT)
  let extH (a b : ℕ) : CxCode :=
    cxSub (cExtendChannelId d m (tAt depT) hjT a b) (hjT a b)
  let tM := cConst (codeNatRat m)
  let nuDiff0 := cApplyUCPChoi NI (nuAt depT) extH 0 0
  let nuDiff1 := cApplyUCPChoi NI (nuAt depT) extH 1 1
  let nuLowering : ℕ :=
    cForallN (2 * ((NJ * NJ) * (NJ * NJ)))
      (cImp (cIsUCPChoi NJ NJ depT tAt)
        (cAnd (cLe (cNeg tL) (cMul tM nuDiff0.1))
              (cLe (cNeg tL) (cMul tM nuDiff1.1))))
  let admNu : ℕ := cAnd (cIsUCPChoi NI 2 depNu nuAt) nuLowering
  let xeNu := cEmbedTwoWindow d k m (xAt depNu)
  let xeHNu (a b : ℕ) : CxCode := cxConj (xeNu b a)
  let zNu := cTwoWindowZ d r k m (pAt depNu) (xAt depNu)
  let zHNu (a b : ℕ) : CxCode := cxConj (zNu b a)
  let mXX := cStateTensorChoi NI (aAt depNu) (nuAt depNu) (cMatMulEntry N2I xeHNu xeNu)
  let mZZ := cStateTensorChoi NI (aAt depNu) (nuAt depNu) (cMatMulEntry N2I zHNu zNu)
  let nuConcl : ℕ :=
    cAnd (cPosDef2x2 (cScaledSubDiag s4Q2 s3QpL2 mXX))
      (cAnd (cPosDef2x2 (cDiagSubScaled sQp3L2 s4L2 mXX))
            (cPosDef2x2 (cDiagSubScaled sQmL2 s64 mZZ)))
  let nuBranch : ℕ :=
    cForallN (2 * (NI * NI))
      (cForallN (2 * ((2 * NI) * (2 * NI)))
        (cImp (cAnd densA (cAnd eq14A admNu)) nuConcl))
  cExistsN (2 * (N2K * N2K))
    (cForallN (2 * (Nr * Nr))
      (cImp (cAnd (cInBoxTable Nr dep2 offP boxList) (cIsHermitian Nr (pAt dep2)))
        (cAnd etaBranch nuBranch)))

/-- Concrete `Primrec` Section 7 threshold-lower encoder code. -/
def encodeThresholdLowerCode (inp : (((((ℕ × ℕ) × List ℕ) × ℕ) × ℕ) × ℕ)) : Option (ℕ × ℕ) :=
  let d := inp.1.1.1.1.1
  let r := inp.1.1.1.1.2
  let boxList := inp.1.1.1.2
  let lCode := inp.1.1.2
  let qCode := inp.1.2
  let t := inp.2
  let km := Nat.unpair t
  let k := km.1
  let m := km.2
  if decide (2 ≤ d) && decide (1 ≤ r) && decide (r < m) && decide (k ≤ m) &&
     isPosRatCodeBool lCode && isPosRatCodeBool qCode && isPosLtRatCodeBool lCode qCode then
    some (m, encodeThresholdLowerBody d r boxList lCode qCode k m)
  else none

/-- Concrete Section 7 threshold-lower encoder (decoded from the `ℕ`-code level). -/
def canonicalEncodeThresholdLower (d r : ℕ) (boxes : FiniteBoxTable d r) (l q : ℚ) (t : ℕ) :
    Option (ℕ × RCFFormula) :=
  (encodeThresholdLowerCode (((((d, r), codeBoxTable d r boxes), codeRat l), codeRat q), t)).map
    (fun p => (p.1, decodeRCFFormula p.2))

/-! ### Part 3: Validity (`ValidFormulaCode`) & Exact Tarski Semantics -/

private theorem validCx_cTwoCopyLeftMarg {NI : ℕ} {eta : ℕ → ℕ → CxCode}
    (h : ∀ a b, ValidCxCode (eta a b)) (a b : ℕ) :
    ValidCxCode (cTwoCopyLeftMarg NI eta a b) :=
  validCx_cxSumList (fun z hz => by
    rw [List.mem_map] at hz; rcases hz with ⟨c, _, rfl⟩; exact h _ _)

private theorem validCx_cTwoCopyRightMarg {NI : ℕ} {eta : ℕ → ℕ → CxCode}
    (h : ∀ a b, ValidCxCode (eta a b)) (a b : ℕ) :
    ValidCxCode (cTwoCopyRightMarg NI eta a b) :=
  validCx_cxSumList (fun z hz => by
    rw [List.mem_map] at hz; rcases hz with ⟨c, _, rfl⟩; exact h _ _)

private theorem validCx_cEmbedTwoWindow {d k m : ℕ} {X : ℕ → ℕ → CxCode}
    (hX : ∀ a b, ValidCxCode (X a b)) (a b : ℕ) :
    ValidCxCode (cEmbedTwoWindow d k m X a b) := by
  unfold cEmbedTwoWindow; dsimp only; split_ifs
  · exact hX _ _
  · exact validCx_cxZero

private theorem validCx_cMeetingHamOnI {d r m : ℕ} {P : ℕ → ℕ → CxCode}
    (hP : ∀ a b, ValidCxCode (P a b)) (a b : ℕ) :
    ValidCxCode (cMeetingHamOnI d r m P a b) :=
  validCx_cxSumList (fun z hz => by
    rw [List.mem_map] at hz; rcases hz with ⟨j, _, rfl⟩
    exact validCx_cEmbedEntry hP a b)

private theorem validCx_cTwoWindowSumHam {d r m : ℕ} {P : ℕ → ℕ → CxCode}
    (hP : ∀ a b, ValidCxCode (P a b)) (a b : ℕ) :
    ValidCxCode (cTwoWindowSumHam d r m P a b) := by
  unfold cTwoWindowSumHam; dsimp only
  refine validCx_cxAdd ?_ ?_ <;> (split_ifs; exact validCx_cMeetingHamOnI hP _ _; exact validCx_cxZero)

private theorem validCx_cEmbedCrossTermFT {d r m j : ℕ} {P : ℕ → ℕ → CxCode}
    (hP : ∀ a b, ValidCxCode (P a b)) (a b : ℕ) :
    ValidCxCode (cEmbedCrossTermFT d r m j P a b) := by
  unfold cEmbedCrossTermFT; dsimp only; split_ifs
  · exact hP _ _
  · exact validCx_cxZero

private theorem validCx_cEmbedCrossTermTF {d r m j : ℕ} {P : ℕ → ℕ → CxCode}
    (hP : ∀ a b, ValidCxCode (P a b)) (a b : ℕ) :
    ValidCxCode (cEmbedCrossTermTF d r m j P a b) := by
  unfold cEmbedCrossTermTF; dsimp only; split_ifs
  · exact hP _ _
  · exact validCx_cxZero

private theorem validCx_cTwoWindowCrossDiff {d r m : ℕ} {P : ℕ → ℕ → CxCode}
    (hP : ∀ a b, ValidCxCode (P a b)) (a b : ℕ) :
    ValidCxCode (cTwoWindowCrossDiff d r m P a b) :=
  validCx_cxSumList (fun z hz => by
    rw [List.mem_map] at hz; rcases hz with ⟨j, _, rfl⟩
    refine validCx_cxSub (validCx_cxSub
      (validCx_cxAdd (validCx_cEmbedCrossTermFT hP a b) (validCx_cEmbedCrossTermTF hP a b))
      ?_) ?_ <;> (split_ifs; exact validCx_cEmbedEntry hP _ _; exact validCx_cxZero))

private theorem validCx_cTwoWindowZ {d r k m : ℕ} {P X : ℕ → ℕ → CxCode}
    (hP : ∀ a b, ValidCxCode (P a b)) (hX : ∀ a b, ValidCxCode (X a b)) (a b : ℕ) :
    ValidCxCode (cTwoWindowZ d r k m P X a b) := by
  unfold cTwoWindowZ; dsimp only
  have hxe := validCx_cEmbedTwoWindow (d := d) (k := k) (m := m) hX
  have hh12 := validCx_cTwoWindowSumHam (d := d) (r := r) (m := m) hP
  have hd := validCx_cTwoWindowCrossDiff (d := d) (r := r) (m := m) hP
  exact validCx_cxAdd
    (validCx_cxSub (validCx_cMatMulEntry hh12 hxe a b) (validCx_cMatMulEntry hxe hh12 a b))
    (validCx_cMatMulEntry hd hxe a b)

private theorem validCx_cStateTensorChoi {NI : ℕ} {A Cnu Y : ℕ → ℕ → CxCode}
    (hA : ∀ a b, ValidCxCode (A a b)) (hC : ∀ a b, ValidCxCode (Cnu a b))
    (hY : ∀ a b, ValidCxCode (Y a b)) (a b : ℕ) :
    ValidCxCode (cStateTensorChoi NI A Cnu Y a b) :=
  validCx_cxSumList (fun z hz => by
    rw [List.mem_flatMap] at hz; rcases hz with ⟨s1, _, hz⟩
    rw [List.mem_flatMap] at hz; rcases hz with ⟨t1, _, hz⟩
    rw [List.mem_flatMap] at hz; rcases hz with ⟨s2, _, hz⟩
    rw [List.mem_map] at hz; rcases hz with ⟨t2, _, rfl⟩
    exact validCx_cxMul (validCx_cxMul (hA t1 s1) (hC _ _)) (hY _ _))

private theorem validCx_cExtendChannelId {d m : ℕ} {CT A : ℕ → ℕ → CxCode}
    (hCT : ∀ a b, ValidCxCode (CT a b)) (hA : ∀ a b, ValidCxCode (A a b)) (a b : ℕ) :
    ValidCxCode (cExtendChannelId d m CT A a b) :=
  validCx_cxSumList (fun z hz => by
    rw [List.mem_flatMap] at hz; rcases hz with ⟨mu, _, hz⟩
    rw [List.mem_map] at hz; rcases hz with ⟨nu, _, rfl⟩
    exact validCx_cxMul (hCT _ _) (hA _ _))

private theorem validCx_cApplyUCPChoi {Nin : ℕ} {C A : ℕ → ℕ → CxCode}
    (hC : ∀ a b, ValidCxCode (C a b)) (hA : ∀ a b, ValidCxCode (A a b)) (a b : ℕ) :
    ValidCxCode (cApplyUCPChoi Nin C A a b) :=
  validCx_cxSumList (fun z hz => by
    rw [List.mem_flatMap] at hz; rcases hz with ⟨i, _, hz⟩
    rw [List.mem_map] at hz; rcases hz with ⟨j, _, rfl⟩
    exact validCx_cxMul (hC _ _) (hA _ _))

private theorem validFormula_cIsUCPChoi {Nin Nout dep : ℕ} {C : ℕ → ℕ → ℕ → CxCode}
    (hC : ∀ d a b, ValidCxCode (C d a b)) : ValidFormulaCode (cIsUCPChoi Nin Nout dep C) := by
  refine validFormula_cAnd (validFormula_cPosSemidef hC) (validFormula_cAndList (fun f hf => ?_))
  rw [List.mem_flatMap] at hf; rcases hf with ⟨a, _, hf⟩
  rw [List.mem_map] at hf; rcases hf with ⟨b, _, rfl⟩
  have hp : ValidCxCode (cxSumList ((List.range Nin).map (fun i => C dep (a * Nin + i) (b * Nin + i)))) :=
    validCx_cxSumList (fun z hz => by rw [List.mem_map] at hz; rcases hz with ⟨i, _, rfl⟩; exact hC _ _ _)
  have hr : ValidTermCode (if decide (a = b) then cOne else cZero) := by
    split_ifs; exact validTerm_cOne; exact validTerm_cZero
  exact validFormula_cAnd (validFormula_cEq hp.1 hr) (validFormula_cEq hp.2 validTerm_cZero)

private theorem validFormula_cSatisfiesEq14Zero {d r m dep : ℕ} {P A : ℕ → ℕ → ℕ → CxCode}
    (hP : ∀ d a b, ValidCxCode (P d a b)) (hA : ∀ d a b, ValidCxCode (A d a b)) :
    ValidFormulaCode (cSatisfiesEq14Zero d r m dep P A) := by
  unfold cSatisfiesEq14Zero; dsimp only
  let NJ := d ^ (2 * m + 1)
  let depY := dep + 2 * (NJ * NJ)
  let yAt (a b : ℕ) : CxCode := cxVarAt depY dep (a * NJ + b)
  have hy : ∀ a b, ValidCxCode (yAt a b) := fun _ _ => ⟨validTerm_cVar _, validTerm_cVar _⟩
  have hye : ∀ a b, ValidCxCode (cEmbedEntry d m (2 * m + 1) yAt a b) :=
    validCx_cEmbedEntry (d := d) (off := m) (r := 2 * m + 1) hy
  have hyeH : ∀ a b, ValidCxCode (cxConj (cEmbedEntry d m (2 * m + 1) yAt b a)) :=
    fun a b => validCx_cxConj (hye b a)
  have hhj : ∀ a b, ValidCxCode (cMeetingHamOnI d r m (P depY) a b) :=
    validCx_cMeetingHamOnI (d := d) (r := r) (m := m) (hP depY)
  have hcomm : ∀ a b, ValidCxCode (cxSub
      (cMatMulEntry (d ^ (m + (2 * m + 1) + m)) (cMeetingHamOnI d r m (P depY)) (cEmbedEntry d m (2 * m + 1) yAt) a b)
      (cMatMulEntry (d ^ (m + (2 * m + 1) + m)) (cEmbedEntry d m (2 * m + 1) yAt) (cMeetingHamOnI d r m (P depY)) a b)) :=
    fun a b => validCx_cxSub (validCx_cMatMulEntry hhj hye a b) (validCx_cMatMulEntry hye hhj a b)
  have hev := validCx_cDensityEval (N := d ^ (m + (2 * m + 1) + m)) (hA depY)
    (validCx_cMatMulEntry (N := d ^ (m + (2 * m + 1) + m)) hyeH hcomm)
  exact validFormula_cForallN _ (validFormula_cAnd (validFormula_cEq hev.2 validTerm_cZero)
    (validFormula_cLe validTerm_cZero hev.1))

private theorem validCx_cScaledSubDiag {s1 s2 : ℕ} {M : ℕ → ℕ → CxCode}
    (hs1 : ValidTermCode s1) (hs2 : ValidTermCode s2) (hM : ∀ a b, ValidCxCode (M a b)) (a b : ℕ) :
    ValidCxCode (cScaledSubDiag s1 s2 M a b) := by
  unfold cScaledSubDiag; dsimp only; split_ifs
  · exact ⟨validTerm_cSub (validTerm_cMul hs1 (hM a b).1) hs2, validTerm_cMul hs1 (hM a b).2⟩
  · exact ⟨validTerm_cMul hs1 (hM a b).1, validTerm_cMul hs1 (hM a b).2⟩

private theorem validCx_cDiagSubScaled {s2 s1 : ℕ} {M : ℕ → ℕ → CxCode}
    (hs2 : ValidTermCode s2) (hs1 : ValidTermCode s1) (hM : ∀ a b, ValidCxCode (M a b)) (a b : ℕ) :
    ValidCxCode (cDiagSubScaled s2 s1 M a b) := by
  unfold cDiagSubScaled; dsimp only; split_ifs
  · exact ⟨validTerm_cSub hs2 (validTerm_cMul hs1 (hM a b).1), validTerm_cNeg (validTerm_cMul hs1 (hM a b).2)⟩
  · exact ⟨validTerm_cNeg (validTerm_cMul hs1 (hM a b).1), validTerm_cNeg (validTerm_cMul hs1 (hM a b).2)⟩

theorem encodeThresholdLowerBody_valid (d r : ℕ) (boxes : FiniteBoxTable d r) (l q : ℚ) (k m : ℕ) :
    ValidFormulaCode (encodeThresholdLowerBody d r (codeBoxTable d r boxes) (codeRat l) (codeRat q) k m) := by
  unfold encodeThresholdLowerBody; dsimp only
  have hv : ∀ dep off idx, ValidCxCode (cxVarAt dep off idx) := fun _ _ _ => ⟨validTerm_cVar _, validTerm_cVar _⟩
  have htL : ValidTermCode (cConst (codeRat l)) := validTerm_cConst (validRatCode_codeRat l)
  have htQ : ValidTermCode (cConst (codeRat q)) := validTerm_cConst (validRatCode_codeRat q)
  have ht4 : ValidTermCode (cConst (codeNatRat 4)) := validTerm_cConst (validRatCode_codeNatRat 4)
  have ht3 : ValidTermCode (cConst (codeNatRat 3)) := validTerm_cConst (validRatCode_codeNatRat 3)
  have ht64 : ValidTermCode (cConst (codeNatRat 64)) := validTerm_cConst (validRatCode_codeNatRat 64)
  have htM : ValidTermCode (cConst (codeNatRat m)) := validTerm_cConst (validRatCode_codeNatRat m)
  have ht4Q := validTerm_cMul ht4 htQ
  have ht3QpL := validTerm_cAdd (validTerm_cMul ht3 htQ) htL
  have ht4L := validTerm_cMul ht4 htL
  have htQp3L := validTerm_cAdd htQ (validTerm_cMul ht3 htL)
  have htQmL := validTerm_cSub htQ htL
  have hs4Q2 := validTerm_cMul ht4Q ht4Q
  have hs3QpL2 := validTerm_cMul ht3QpL ht3QpL
  have hs4L2 := validTerm_cMul ht4L ht4L
  have hsQp3L2 := validTerm_cMul htQp3L htQp3L
  have hsQmL2 := validTerm_cMul htQmL htQmL
  let Nr := d ^ r
  let lenI := m + (2 * m + 1) + m
  let NI := d ^ lenI
  let NJ := d ^ (2 * m + 1)
  let NK := d ^ (2 * k + 1)
  let N2I := NI * NI
  let N2K := NK * NK
  let dep1 := 2 * (N2K * N2K)
  let dep2 := dep1 + 2 * (Nr * Nr)
  let depEta := dep2 + 2 * (N2I * N2I)
  let depA := dep2 + 2 * (NI * NI)
  let depNu := depA + 2 * ((2 * NI) * (2 * NI))
  let depT := depNu + 2 * ((NJ * NJ) * (NJ * NJ))
  refine validFormula_cExistsN _ (validFormula_cForallN _ (validFormula_cImp
    (validFormula_cAnd (validFormula_cInBoxTable d r dep2 dep1 boxes) (validFormula_cIsHermitian (fun a b => hv dep2 dep1 (a * Nr + b))))
    (validFormula_cAnd ?_ ?_)))
  · -- Branch A (`etaBranch`)
    refine validFormula_cForallN _ (validFormula_cImp ?_ ?_)
    · refine validFormula_cAnd (validFormula_cPosSemidef (fun dep a b => hv dep dep2 (a * N2I + b)))
        (validFormula_cAnd
          (validFormula_cAnd
            (validFormula_cEq (validCx_cxSumList (fun z hz => by rw [List.mem_map] at hz; rcases hz with ⟨_, _, rfl⟩; exact hv depEta dep2 _)).1 validTerm_cOne)
            (validFormula_cEq (validCx_cxSumList (fun z hz => by rw [List.mem_map] at hz; rcases hz with ⟨_, _, rfl⟩; exact hv depEta dep2 _)).2 validTerm_cZero))
          (validFormula_cAnd
            (validFormula_cSatisfiesEq14Zero (fun dep a b => hv dep dep1 (a * Nr + b)) (fun dep a b => validCx_cTwoCopyLeftMarg (fun i j => hv dep dep2 (i * N2I + j)) a b))
            (validFormula_cSatisfiesEq14Zero (fun dep a b => hv dep dep1 (a * Nr + b)) (fun dep a b => validCx_cTwoCopyRightMarg (fun i j => hv dep dep2 (i * N2I + j)) a b))))
    · have hxe : ∀ a b, ValidCxCode (cEmbedTwoWindow d k m (fun i j => cxVarAt depEta 0 (i * N2K + j)) a b) :=
        validCx_cEmbedTwoWindow (fun a b => hv depEta 0 (a * N2K + b))
      have hxeH : ∀ a b, ValidCxCode (cxConj (cEmbedTwoWindow d k m (fun i j => cxVarAt depEta 0 (i * N2K + j)) b a)) :=
        fun a b => validCx_cxConj (hxe b a)
      have hz : ∀ a b, ValidCxCode (cTwoWindowZ d r k m (fun i j => cxVarAt depEta dep1 (i * Nr + j)) (fun i j => cxVarAt depEta 0 (i * N2K + j)) a b) :=
        validCx_cTwoWindowZ (fun a b => hv depEta dep1 (a * Nr + b)) (fun a b => hv depEta 0 (a * N2K + b))
      have hzH : ∀ a b, ValidCxCode (cxConj (cTwoWindowZ d r k m (fun i j => cxVarAt depEta dep1 (i * Nr + j)) (fun i j => cxVarAt depEta 0 (i * N2K + j)) b a)) :=
        fun a b => validCx_cxConj (hz b a)
      have hXX := validCx_cDensityEval (N := N2I) (fun a b => hv depEta dep2 (a * N2I + b))
        (validCx_cMatMulEntry (N := N2I) hxeH hxe)
      have hZZ := validCx_cDensityEval (N := N2I) (fun a b => hv depEta dep2 (a * N2I + b))
        (validCx_cMatMulEntry (N := N2I) hzH hz)
      exact validFormula_cAnd (validFormula_cLt hs3QpL2 (validTerm_cMul hs4Q2 hXX.1))
        (validFormula_cAnd (validFormula_cLt (validTerm_cMul hs4L2 hXX.1) hsQp3L2)
          (validFormula_cLt (validTerm_cMul ht64 hZZ.1) hsQmL2))
  · -- Branch B (`nuBranch`)
    refine validFormula_cForallN _ (validFormula_cForallN _ (validFormula_cImp ?_ ?_))
    · refine validFormula_cAnd
        (validFormula_cAnd (validFormula_cPosSemidef (fun dep a b => hv dep dep2 (a * NI + b)))
          (validFormula_cAnd
            (validFormula_cEq (validCx_cxSumList (fun z hz => by rw [List.mem_map] at hz; rcases hz with ⟨_, _, rfl⟩; exact hv depNu dep2 _)).1 validTerm_cOne)
            (validFormula_cEq (validCx_cxSumList (fun z hz => by rw [List.mem_map] at hz; rcases hz with ⟨_, _, rfl⟩; exact hv depNu dep2 _)).2 validTerm_cZero)))
        (validFormula_cAnd
          (validFormula_cSatisfiesEq14Zero (fun dep a b => hv dep dep1 (a * Nr + b)) (fun dep a b => hv dep dep2 (a * NI + b)))
          (validFormula_cAnd (validFormula_cIsUCPChoi (fun dep a b => hv dep depA (a * (2 * NI) + b)))
            (validFormula_cForallN _ (validFormula_cImp (validFormula_cIsUCPChoi (fun dep a b => hv dep depNu (a * (NJ * NJ) + b)))
              (validFormula_cAnd
                (validFormula_cLe (validTerm_cNeg htL) (validTerm_cMul htM
                  (validCx_cApplyUCPChoi (fun a b => hv depT depA (a * (2 * NI) + b))
                    (fun a b => validCx_cxSub (validCx_cExtendChannelId (fun i j => hv depT depNu (i * (NJ * NJ) + j)) (validCx_cMeetingHamOnI (fun i j => hv depT dep1 (i * Nr + j))) a b)
                      (validCx_cMeetingHamOnI (fun i j => hv depT dep1 (i * Nr + j)) a b)) 0 0).1))
                (validFormula_cLe (validTerm_cNeg htL) (validTerm_cMul htM
                  (validCx_cApplyUCPChoi (fun a b => hv depT depA (a * (2 * NI) + b))
                    (fun a b => validCx_cxSub (validCx_cExtendChannelId (fun i j => hv depT depNu (i * (NJ * NJ) + j)) (validCx_cMeetingHamOnI (fun i j => hv depT dep1 (i * Nr + j))) a b)
                      (validCx_cMeetingHamOnI (fun i j => hv depT dep1 (i * Nr + j)) a b)) 1 1).1)))))))
    · have hxe : ∀ a b, ValidCxCode (cEmbedTwoWindow d k m (fun i j => cxVarAt depNu 0 (i * N2K + j)) a b) :=
        validCx_cEmbedTwoWindow (fun a b => hv depNu 0 (a * N2K + b))
      have hxeH : ∀ a b, ValidCxCode (cxConj (cEmbedTwoWindow d k m (fun i j => cxVarAt depNu 0 (i * N2K + j)) b a)) :=
        fun a b => validCx_cxConj (hxe b a)
      have hz : ∀ a b, ValidCxCode (cTwoWindowZ d r k m (fun i j => cxVarAt depNu dep1 (i * Nr + j)) (fun i j => cxVarAt depNu 0 (i * N2K + j)) a b) :=
        validCx_cTwoWindowZ (fun a b => hv depNu dep1 (a * Nr + b)) (fun a b => hv depNu 0 (a * N2K + b))
      have hzH : ∀ a b, ValidCxCode (cxConj (cTwoWindowZ d r k m (fun i j => cxVarAt depNu dep1 (i * Nr + j)) (fun i j => cxVarAt depNu 0 (i * N2K + j)) b a)) :=
        fun a b => validCx_cxConj (hz b a)
      have hmXX := validCx_cStateTensorChoi (NI := NI) (fun a b => hv depNu dep2 (a * NI + b))
        (fun a b => hv depNu depA (a * (2 * NI) + b)) (validCx_cMatMulEntry (N := N2I) hxeH hxe)
      have hmZZ := validCx_cStateTensorChoi (NI := NI) (fun a b => hv depNu dep2 (a * NI + b))
        (fun a b => hv depNu depA (a * (2 * NI) + b)) (validCx_cMatMulEntry (N := N2I) hzH hz)
      exact validFormula_cAnd
        (validFormula_cPosDef2x2 (validCx_cScaledSubDiag hs4Q2 hs3QpL2 hmXX))
        (validFormula_cAnd
          (validFormula_cPosDef2x2 (validCx_cDiagSubScaled hsQp3L2 hs4L2 hmXX))
          (validFormula_cPosDef2x2 (validCx_cDiagSubScaled hsQmL2 ht64 hmZZ)))

theorem codeRCFFormula_canonicalEncodeThresholdLower (d r : ℕ) (boxes : FiniteBoxTable d r)
    (l q : ℚ) (t : ℕ) :
    (canonicalEncodeThresholdLower d r boxes l q t).map (fun p => (p.1, codeRCFFormula p.2)) =
      encodeThresholdLowerCode (((((d, r), codeBoxTable d r boxes), codeRat l), codeRat q), t) := by
  unfold canonicalEncodeThresholdLower encodeThresholdLowerCode
  dsimp only
  split_ifs
  · simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, true_and]
    exact encodeThresholdLowerBody_valid d r boxes l q (Nat.unpair t).1 (Nat.unpair t).2
  · rfl

/-! ### Part 4: Genuine Turing computability (`Primrec`, hence `Computable`) of `encodeThresholdLowerCode` -/

theorem primrec_cTwoCopyLeftMarg {α : Type*} [Primcodable α]
    {fNI : α → ℕ} {fEta : α → ℕ → ℕ → CxCode}
    (hNI : Primrec fNI)
    (hEta : Primrec (fun p : α × (ℕ × ℕ) => fEta p.1 p.2.1 p.2.2)) :
    Primrec (fun p : α × (ℕ × ℕ) => cTwoCopyLeftMarg (fNI p.1) (fEta p.1) p.2.1 p.2.2) := by
  have hmap : Primrec (fun p : α × (ℕ × ℕ) =>
      (List.range (fNI p.1)).map (fun c => fEta p.1 (p.2.1 * fNI p.1 + c) (p.2.2 * fNI p.1 + c))) :=
    Primrec.list_map (Primrec.list_range.comp (hNI.comp Primrec.fst))
      (show Primrec₂ (fun (p : α × (ℕ × ℕ)) (c : ℕ) =>
          fEta p.1 (p.2.1 * fNI p.1 + c) (p.2.2 * fNI p.1 + c)) from
        let hx := Primrec.fst.comp Primrec.fst
        let ha := Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
        let hb := Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
        let hni := hNI.comp hx
        hEta.comp (Primrec.pair hx
          (Primrec.pair (Primrec.nat_add.comp (Primrec.nat_mul.comp ha hni) Primrec.snd)
                        (Primrec.nat_add.comp (Primrec.nat_mul.comp hb hni) Primrec.snd))))
  exact primrec_cxSumList.comp hmap

theorem primrec_cTwoCopyRightMarg {α : Type*} [Primcodable α]
    {fNI : α → ℕ} {fEta : α → ℕ → ℕ → CxCode}
    (hNI : Primrec fNI)
    (hEta : Primrec (fun p : α × (ℕ × ℕ) => fEta p.1 p.2.1 p.2.2)) :
    Primrec (fun p : α × (ℕ × ℕ) => cTwoCopyRightMarg (fNI p.1) (fEta p.1) p.2.1 p.2.2) := by
  have hmap : Primrec (fun p : α × (ℕ × ℕ) =>
      (List.range (fNI p.1)).map (fun c => fEta p.1 (c * fNI p.1 + p.2.1) (c * fNI p.1 + p.2.2))) :=
    Primrec.list_map (Primrec.list_range.comp (hNI.comp Primrec.fst))
      (show Primrec₂ (fun (p : α × (ℕ × ℕ)) (c : ℕ) =>
          fEta p.1 (c * fNI p.1 + p.2.1) (c * fNI p.1 + p.2.2)) from
        let hx := Primrec.fst.comp Primrec.fst
        let ha := Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
        let hb := Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
        let hni := hNI.comp hx
        hEta.comp (Primrec.pair hx
          (Primrec.pair (Primrec.nat_add.comp (Primrec.nat_mul.comp Primrec.snd hni) ha)
                        (Primrec.nat_add.comp (Primrec.nat_mul.comp Primrec.snd hni) hb))))
  exact primrec_cxSumList.comp hmap

theorem primrec_cEmbedTwoWindow {α : Type*} [Primcodable α]
    {fd fk fm : α → ℕ} {fX : α → ℕ → ℕ → CxCode}
    (hd : Primrec fd) (hk : Primrec fk) (hm : Primrec fm)
    (hX : Primrec (fun p : α × (ℕ × ℕ) => fX p.1 p.2.1 p.2.2)) :
    Primrec (fun p : α × (ℕ × ℕ) => cEmbedTwoWindow (fd p.1) (fk p.1) (fm p.1) (fX p.1) p.2.1 p.2.2) := by
  let P := α × (ℕ × ℕ)
  have hd1 : Primrec (fun p : P => fd p.1) := hd.comp Primrec.fst
  have hk1 : Primrec (fun p : P => fk p.1) := hk.comp Primrec.fst
  have hm1 : Primrec (fun p : P => fm p.1) := hm.comp Primrec.fst
  have hi1 : Primrec (fun p : P => p.2.1) := Primrec.fst.comp Primrec.snd
  have hi2 : Primrec (fun p : P => p.2.2) := Primrec.snd.comp Primrec.snd
  have hNI : Primrec (fun p : P => fd p.1 ^ (fm p.1 + (2 * fm p.1 + 1) + fm p.1)) :=
    primrec_nat_pow.comp hd1
      (Primrec.nat_add.comp (Primrec.nat_add.comp hm1
        (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) hm1) (Primrec.const 1))) hm1)
  have h2k1 : Primrec (fun p : P => 2 * fk p.1 + 1) :=
    Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) hk1) (Primrec.const 1)
  have hNK : Primrec (fun p : P => fd p.1 ^ (2 * fk p.1 + 1)) := primrec_nat_pow.comp hd1 h2k1
  have hpad : Primrec (fun p : P => 2 * fm p.1 - fk p.1) :=
    Primrec.nat_sub.comp (Primrec.nat_mul.comp (Primrec.const 2) hm1) hk1
  have hdPad : Primrec (fun p : P => fd p.1 ^ (2 * fm p.1 - fk p.1)) := primrec_nat_pow.comp hd1 hpad
  have hdPadK : Primrec (fun p : P => fd p.1 ^ (2 * fm p.1 - fk p.1 + (2 * fk p.1 + 1))) :=
    primrec_nat_pow.comp hd1 (Primrec.nat_add.comp hpad h2k1)
  have ha1 := Primrec.nat_div.comp hi1 hNI
  have hb1 := Primrec.nat_mod.comp hi1 hNI
  have ha2 := Primrec.nat_div.comp hi2 hNI
  have hb2 := Primrec.nat_mod.comp hi2 hNI
  have hc1 := (Primrec.eq.comp (Primrec.nat_mod.comp ha1 hdPad) (Primrec.nat_mod.comp ha2 hdPad)).decide
  have hc2 := (Primrec.eq.comp (Primrec.nat_div.comp ha1 hdPadK) (Primrec.nat_div.comp ha2 hdPadK)).decide
  have hc3 := (Primrec.eq.comp (Primrec.nat_mod.comp hb1 hdPad) (Primrec.nat_mod.comp hb2 hdPad)).decide
  have hc4 := (Primrec.eq.comp (Primrec.nat_div.comp hb1 hdPadK) (Primrec.nat_div.comp hb2 hdPadK)).decide
  have hcond : PrimrecPred (fun p : P =>
      let NI := fd p.1 ^ (fm p.1 + (2 * fm p.1 + 1) + fm p.1)
      let pad := 2 * fm p.1 - fk p.1
      let dPad := fd p.1 ^ pad
      let dPadK := fd p.1 ^ (pad + (2 * fk p.1 + 1))
      (decide (p.2.1 / NI % dPad = p.2.2 / NI % dPad) &&
       decide (p.2.1 / NI / dPadK = p.2.2 / NI / dPadK) &&
       decide (p.2.1 % NI % dPad = p.2.2 % NI % dPad) &&
       decide (p.2.1 % NI / dPadK = p.2.2 % NI / dPadK)) = true) :=
    (Primrec.eq.comp (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp hc1 hc2) hc3) hc4)
      (Primrec.const true)).of_eq (fun _ => Iff.rfl)
  have ha1' := Primrec.nat_mod.comp (Primrec.nat_div.comp ha1 hdPad) hNK
  have hb1' := Primrec.nat_mod.comp (Primrec.nat_div.comp hb1 hdPad) hNK
  have ha2' := Primrec.nat_mod.comp (Primrec.nat_div.comp ha2 hdPad) hNK
  have hb2' := Primrec.nat_mod.comp (Primrec.nat_div.comp hb2 hdPad) hNK
  have hXsub := hX.comp (Primrec.pair Primrec.fst
    (Primrec.pair (Primrec.nat_add.comp (Primrec.nat_mul.comp ha1' hNK) hb1')
                  (Primrec.nat_add.comp (Primrec.nat_mul.comp ha2' hNK) hb2')))
  exact (Primrec.ite hcond hXsub (Primrec.const cxZero)).of_eq (fun _ => rfl)

theorem primrec_cMeetingHamOnI {α : Type*} [Primcodable α]
    {fd fr fm : α → ℕ} {fP : α → ℕ → ℕ → CxCode}
    (hd : Primrec fd) (hr : Primrec fr) (hm : Primrec fm)
    (hP : Primrec (fun p : α × (ℕ × ℕ) => fP p.1 p.2.1 p.2.2)) :
    Primrec (fun p : α × (ℕ × ℕ) => cMeetingHamOnI (fd p.1) (fr p.1) (fm p.1) (fP p.1) p.2.1 p.2.2) := by
  have hM : Primrec (fun q : (α × ℕ) × (ℕ × ℕ) => fP q.1.1 q.2.1 q.2.2) :=
    (hP.comp (Primrec.pair (Primrec.fst.comp Primrec.fst) Primrec.snd)).of_eq (fun _ => rfl)
  have hstep : Primrec (fun q : (α × ℕ) × (ℕ × ℕ) =>
      cEmbedEntry (fd q.1.1) (fm q.1.1 - (fr q.1.1 - 1) + q.1.2) (fr q.1.1) (fP q.1.1) q.2.1 q.2.2) :=
    (primrec_cEmbedEntry (fM := fun (q : α × ℕ) a b => fP q.1 a b)
      (hd.comp Primrec.fst)
      (Primrec.nat_add.comp
        (Primrec.nat_sub.comp (hm.comp Primrec.fst) (Primrec.nat_sub.comp (hr.comp Primrec.fst) (Primrec.const 1)))
        Primrec.snd)
      (hr.comp Primrec.fst) hM).of_eq (fun _ => rfl)
  exact (primrec_cxSumList.comp (Primrec.list_map
    (Primrec.list_range.comp (Primrec.nat_add.comp
      (Primrec.nat_mul.comp (Primrec.const 2) (hm.comp Primrec.fst)) (hr.comp Primrec.fst)))
    (show Primrec₂ (fun (p : α × (ℕ × ℕ)) (j : ℕ) =>
        cEmbedEntry (fd p.1) (fm p.1 - (fr p.1 - 1) + j) (fr p.1) (fP p.1) p.2.1 p.2.2) from
      (hstep.comp (Primrec.pair (Primrec.pair (Primrec.fst.comp Primrec.fst) Primrec.snd)
        (Primrec.snd.comp Primrec.fst))).of_eq (fun _ => rfl)))).of_eq (fun _ => rfl)

theorem primrec_cTwoWindowSumHam {α : Type*} [Primcodable α]
    {fd fr fm : α → ℕ} {fP : α → ℕ → ℕ → CxCode}
    (hd : Primrec fd) (hr : Primrec fr) (hm : Primrec fm)
    (hP : Primrec (fun p : α × (ℕ × ℕ) => fP p.1 p.2.1 p.2.2)) :
    Primrec (fun p : α × (ℕ × ℕ) => cTwoWindowSumHam (fd p.1) (fr p.1) (fm p.1) (fP p.1) p.2.1 p.2.2) := by
  let P := α × (ℕ × ℕ)
  have hd1 : Primrec (fun p : P => fd p.1) := hd.comp Primrec.fst
  have hm1 : Primrec (fun p : P => fm p.1) := hm.comp Primrec.fst
  have hi1 : Primrec (fun p : P => p.2.1) := Primrec.fst.comp Primrec.snd
  have hi2 : Primrec (fun p : P => p.2.2) := Primrec.snd.comp Primrec.snd
  have hNI : Primrec (fun p : P => fd p.1 ^ (fm p.1 + (2 * fm p.1 + 1) + fm p.1)) :=
    primrec_nat_pow.comp hd1
      (Primrec.nat_add.comp (Primrec.nat_add.comp hm1
        (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) hm1) (Primrec.const 1))) hm1)
  have ha1 := Primrec.nat_div.comp hi1 hNI
  have hb1 := Primrec.nat_mod.comp hi1 hNI
  have ha2 := Primrec.nat_div.comp hi2 hNI
  have hb2 := Primrec.nat_mod.comp hi2 hNI
  have hMH := primrec_cMeetingHamOnI hd hr hm hP
  have h1 := Primrec.ite (Primrec.eq.comp (Primrec.eq.comp hb1 hb2).decide (Primrec.const true))
    (hMH.comp (Primrec.pair Primrec.fst (Primrec.pair ha1 ha2))) (Primrec.const cxZero)
  have h2 := Primrec.ite (Primrec.eq.comp (Primrec.eq.comp ha1 ha2).decide (Primrec.const true))
    (hMH.comp (Primrec.pair Primrec.fst (Primrec.pair hb1 hb2))) (Primrec.const cxZero)
  exact (primrec_cxAdd.comp h1 h2).of_eq (fun _ => rfl)

theorem primrec_cEmbedCrossTermFT {α : Type*} [Primcodable α]
    {fd fr fm fj : α → ℕ} {fP : α → ℕ → ℕ → CxCode}
    (hd : Primrec fd) (hr : Primrec fr) (hm : Primrec fm) (hj : Primrec fj)
    (hP : Primrec (fun p : α × (ℕ × ℕ) => fP p.1 p.2.1 p.2.2)) :
    Primrec (fun p : α × (ℕ × ℕ) => cEmbedCrossTermFT (fd p.1) (fr p.1) (fm p.1) (fj p.1) (fP p.1) p.2.1 p.2.2) := by
  let P := α × (ℕ × ℕ)
  have hd1 : Primrec (fun p : P => fd p.1) := hd.comp Primrec.fst
  have hr1 : Primrec (fun p : P => fr p.1) := hr.comp Primrec.fst
  have hm1 : Primrec (fun p : P => fm p.1) := hm.comp Primrec.fst
  have hj1 : Primrec (fun p : P => fj p.1) := hj.comp Primrec.fst
  have hi1 : Primrec (fun p : P => p.2.1) := Primrec.fst.comp Primrec.snd
  have hi2 : Primrec (fun p : P => p.2.2) := Primrec.snd.comp Primrec.snd
  have hNI := primrec_nat_pow.comp hd1
    (Primrec.nat_add.comp (Primrec.nat_add.comp hm1
      (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) hm1) (Primrec.const 1))) hm1)
  have h2m := Primrec.nat_mul.comp (Primrec.const 2) hm1
  have hstart := Primrec.nat_add.comp (Primrec.nat_sub.comp h2m (Primrec.nat_sub.comp hr1 (Primrec.const 1))) hj1
  have hLlen := Primrec.nat_sub.comp h2m hstart
  have hRlen := Primrec.nat_sub.comp hr1 hLlen
  have hdStart := primrec_nat_pow.comp hd1 hstart
  have hdMid := primrec_nat_pow.comp hd1 h2m
  have hdEnd := primrec_nat_pow.comp hd1 (Primrec.nat_add.comp hstart hr1)
  have hdL := primrec_nat_pow.comp hd1 hLlen
  have hdR := primrec_nat_pow.comp hd1 hRlen
  have ha1 := Primrec.nat_div.comp hi1 hNI
  have hb1 := Primrec.nat_mod.comp hi1 hNI
  have ha2 := Primrec.nat_div.comp hi2 hNI
  have hb2 := Primrec.nat_mod.comp hi2 hNI
  have hc1 := (Primrec.eq.comp (Primrec.nat_mod.comp ha1 hdStart) (Primrec.nat_mod.comp ha2 hdStart)).decide
  have hc2 := (Primrec.eq.comp (Primrec.nat_div.comp ha1 hdMid) (Primrec.nat_div.comp ha2 hdMid)).decide
  have hc3 := (Primrec.eq.comp (Primrec.nat_mod.comp hb1 hdMid) (Primrec.nat_mod.comp hb2 hdMid)).decide
  have hc4 := (Primrec.eq.comp (Primrec.nat_div.comp hb1 hdEnd) (Primrec.nat_div.comp hb2 hdEnd)).decide
  have hcond := Primrec.eq.comp (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp hc1 hc2) hc3) hc4)
    (Primrec.const true)
  have hs1 := Primrec.nat_add.comp (Primrec.nat_mod.comp (Primrec.nat_div.comp ha1 hdStart) hdL)
    (Primrec.nat_mul.comp (Primrec.nat_mod.comp (Primrec.nat_div.comp hb1 hdMid) hdR) hdL)
  have hs2 := Primrec.nat_add.comp (Primrec.nat_mod.comp (Primrec.nat_div.comp ha2 hdStart) hdL)
    (Primrec.nat_mul.comp (Primrec.nat_mod.comp (Primrec.nat_div.comp hb2 hdMid) hdR) hdL)
  have hPsub := hP.comp (Primrec.pair Primrec.fst (Primrec.pair hs1 hs2))
  exact (Primrec.ite hcond hPsub (Primrec.const cxZero)).of_eq (fun _ => rfl)

theorem primrec_cEmbedCrossTermTF {α : Type*} [Primcodable α]
    {fd fr fm fj : α → ℕ} {fP : α → ℕ → ℕ → CxCode}
    (hd : Primrec fd) (hr : Primrec fr) (hm : Primrec fm) (hj : Primrec fj)
    (hP : Primrec (fun p : α × (ℕ × ℕ) => fP p.1 p.2.1 p.2.2)) :
    Primrec (fun p : α × (ℕ × ℕ) => cEmbedCrossTermTF (fd p.1) (fr p.1) (fm p.1) (fj p.1) (fP p.1) p.2.1 p.2.2) := by
  let P := α × (ℕ × ℕ)
  have hd1 : Primrec (fun p : P => fd p.1) := hd.comp Primrec.fst
  have hr1 : Primrec (fun p : P => fr p.1) := hr.comp Primrec.fst
  have hm1 : Primrec (fun p : P => fm p.1) := hm.comp Primrec.fst
  have hj1 : Primrec (fun p : P => fj p.1) := hj.comp Primrec.fst
  have hi1 : Primrec (fun p : P => p.2.1) := Primrec.fst.comp Primrec.snd
  have hi2 : Primrec (fun p : P => p.2.2) := Primrec.snd.comp Primrec.snd
  have hNI := primrec_nat_pow.comp hd1
    (Primrec.nat_add.comp (Primrec.nat_add.comp hm1
      (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) hm1) (Primrec.const 1))) hm1)
  have h2m := Primrec.nat_mul.comp (Primrec.const 2) hm1
  have hstart := Primrec.nat_add.comp (Primrec.nat_sub.comp h2m (Primrec.nat_sub.comp hr1 (Primrec.const 1))) hj1
  have hLlen := Primrec.nat_sub.comp h2m hstart
  have hRlen := Primrec.nat_sub.comp hr1 hLlen
  have hdStart := primrec_nat_pow.comp hd1 hstart
  have hdMid := primrec_nat_pow.comp hd1 h2m
  have hdEnd := primrec_nat_pow.comp hd1 (Primrec.nat_add.comp hstart hr1)
  have hdL := primrec_nat_pow.comp hd1 hLlen
  have hdR := primrec_nat_pow.comp hd1 hRlen
  have ha1 := Primrec.nat_div.comp hi1 hNI
  have hb1 := Primrec.nat_mod.comp hi1 hNI
  have ha2 := Primrec.nat_div.comp hi2 hNI
  have hb2 := Primrec.nat_mod.comp hi2 hNI
  have hc1 := (Primrec.eq.comp (Primrec.nat_mod.comp hb1 hdStart) (Primrec.nat_mod.comp hb2 hdStart)).decide
  have hc2 := (Primrec.eq.comp (Primrec.nat_div.comp hb1 hdMid) (Primrec.nat_div.comp hb2 hdMid)).decide
  have hc3 := (Primrec.eq.comp (Primrec.nat_mod.comp ha1 hdMid) (Primrec.nat_mod.comp ha2 hdMid)).decide
  have hc4 := (Primrec.eq.comp (Primrec.nat_div.comp ha1 hdEnd) (Primrec.nat_div.comp ha2 hdEnd)).decide
  have hcond := Primrec.eq.comp (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp hc1 hc2) hc3) hc4)
    (Primrec.const true)
  have hs1 := Primrec.nat_add.comp (Primrec.nat_mod.comp (Primrec.nat_div.comp hb1 hdStart) hdL)
    (Primrec.nat_mul.comp (Primrec.nat_mod.comp (Primrec.nat_div.comp ha1 hdMid) hdR) hdL)
  have hs2 := Primrec.nat_add.comp (Primrec.nat_mod.comp (Primrec.nat_div.comp hb2 hdStart) hdL)
    (Primrec.nat_mul.comp (Primrec.nat_mod.comp (Primrec.nat_div.comp ha2 hdMid) hdR) hdL)
  have hPsub := hP.comp (Primrec.pair Primrec.fst (Primrec.pair hs1 hs2))
  exact (Primrec.ite hcond hPsub (Primrec.const cxZero)).of_eq (fun _ => rfl)

set_option maxHeartbeats 800000 in
theorem primrec_cTwoWindowCrossDiff {α : Type*} [Primcodable α]
    {fd fr fm : α → ℕ} {fP : α → ℕ → ℕ → CxCode}
    (hd : Primrec fd) (hr : Primrec fr) (hm : Primrec fm)
    (hP : Primrec (fun p : α × (ℕ × ℕ) => fP p.1 p.2.1 p.2.2)) :
    Primrec (fun p : α × (ℕ × ℕ) => cTwoWindowCrossDiff (fd p.1) (fr p.1) (fm p.1) (fP p.1) p.2.1 p.2.2) := by
  have hM : Primrec (fun q : (α × ℕ) × (ℕ × ℕ) => fP q.1.1 q.2.1 q.2.2) :=
    (hP.comp (Primrec.pair (Primrec.fst.comp Primrec.fst) Primrec.snd)).of_eq (fun _ => rfl)
  have hFT := primrec_cEmbedCrossTermFT (fP := fun (q : α × ℕ) a b => fP q.1 a b)
    (hd.comp Primrec.fst) (hr.comp Primrec.fst) (hm.comp Primrec.fst) Primrec.snd hM
  have hTF := primrec_cEmbedCrossTermTF (fP := fun (q : α × ℕ) a b => fP q.1 a b)
    (hd.comp Primrec.fst) (hr.comp Primrec.fst) (hm.comp Primrec.fst) Primrec.snd hM
  have hstart : Primrec (fun q : α × ℕ => 2 * fm q.1 - (fr q.1 - 1) + q.2) :=
    Primrec.nat_add.comp (Primrec.nat_sub.comp (Primrec.nat_mul.comp (Primrec.const 2) (hm.comp Primrec.fst))
      (Primrec.nat_sub.comp (hr.comp Primrec.fst) (Primrec.const 1))) Primrec.snd
  have hEmb := primrec_cEmbedEntry (fM := fun (q : α × ℕ) a b => fP q.1 a b)
    (hd.comp Primrec.fst) hstart (hr.comp Primrec.fst) hM
  let Q := (α × (ℕ × ℕ)) × ℕ
  have hqx : Primrec (fun z : Q => z.1.1) := Primrec.fst.comp Primrec.fst
  have hqi1 : Primrec (fun z : Q => z.1.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have hqi2 : Primrec (fun z : Q => z.1.2.2) := Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
  have hqj : Primrec (fun z : Q => z.2) := Primrec.snd
  have hNI := primrec_nat_pow.comp (hd.comp hqx)
    (Primrec.nat_add.comp (Primrec.nat_add.comp (hm.comp hqx)
      (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) (hm.comp hqx)) (Primrec.const 1))) (hm.comp hqx))
  have ha1 := Primrec.nat_div.comp hqi1 hNI
  have hb1 := Primrec.nat_mod.comp hqi1 hNI
  have ha2 := Primrec.nat_div.comp hqi2 hNI
  have hb2 := Primrec.nat_mod.comp hqi2 hNI
  have hpair := Primrec.pair (Primrec.pair hqx hqj) (Primrec.pair hqi1 hqi2)
  have hff := Primrec.ite (Primrec.eq.comp (Primrec.eq.comp hb1 hb2).decide (Primrec.const true))
    (hEmb.comp (Primrec.pair (Primrec.pair hqx hqj) (Primrec.pair ha1 ha2))) (Primrec.const cxZero)
  have htt := Primrec.ite (Primrec.eq.comp (Primrec.eq.comp ha1 ha2).decide (Primrec.const true))
    (hEmb.comp (Primrec.pair (Primrec.pair hqx hqj) (Primrec.pair hb1 hb2))) (Primrec.const cxZero)
  have hterm : Primrec₂ (fun (p : α × (ℕ × ℕ)) (j : ℕ) =>
      let NI := fd p.1 ^ (fm p.1 + (2 * fm p.1 + 1) + fm p.1)
      let start := 2 * fm p.1 - (fr p.1 - 1) + j
      let ff := if decide (p.2.1 % NI = p.2.2 % NI) then cEmbedEntry (fd p.1) start (fr p.1) (fP p.1) (p.2.1 / NI) (p.2.2 / NI) else cxZero
      let tt := if decide (p.2.1 / NI = p.2.2 / NI) then cEmbedEntry (fd p.1) start (fr p.1) (fP p.1) (p.2.1 % NI) (p.2.2 % NI) else cxZero
      cxSub (cxSub (cxAdd (cEmbedCrossTermFT (fd p.1) (fr p.1) (fm p.1) j (fP p.1) p.2.1 p.2.2)
                          (cEmbedCrossTermTF (fd p.1) (fr p.1) (fm p.1) j (fP p.1) p.2.1 p.2.2)) ff) tt) :=
    (primrec_cxSub.comp (primrec_cxSub.comp (primrec_cxAdd.comp (hFT.comp hpair) (hTF.comp hpair)) hff) htt).of_eq (fun _ => rfl)
  exact (primrec_cxSumList.comp (Primrec.list_map
    (Primrec.list_range.comp (Primrec.nat_sub.comp (hr.comp Primrec.fst) (Primrec.const 1))) hterm)).of_eq (fun _ => rfl)

theorem primrec_cTwoWindowZ {α : Type*} [Primcodable α]
    {fd fr fk fm : α → ℕ} {fP fX : α → ℕ → ℕ → CxCode}
    (hd : Primrec fd) (hr : Primrec fr) (hk : Primrec fk) (hm : Primrec fm)
    (hP : Primrec (fun p : α × (ℕ × ℕ) => fP p.1 p.2.1 p.2.2))
    (hX : Primrec (fun p : α × (ℕ × ℕ) => fX p.1 p.2.1 p.2.2)) :
    Primrec (fun p : α × (ℕ × ℕ) => cTwoWindowZ (fd p.1) (fr p.1) (fk p.1) (fm p.1) (fP p.1) (fX p.1) p.2.1 p.2.2) := by
  have hNI : Primrec (fun x : α => fd x ^ (fm x + (2 * fm x + 1) + fm x)) :=
    primrec_nat_pow.comp hd
      (Primrec.nat_add.comp (Primrec.nat_add.comp hm
        (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) hm) (Primrec.const 1))) hm)
  have hN2I : Primrec (fun x : α => (fd x ^ (fm x + (2 * fm x + 1) + fm x)) * (fd x ^ (fm x + (2 * fm x + 1) + fm x))) :=
    Primrec.nat_mul.comp hNI hNI
  have hxe := primrec_cEmbedTwoWindow hd hk hm hX
  have hh12 := primrec_cTwoWindowSumHam hd hr hm hP
  have hD := primrec_cTwoWindowCrossDiff hd hr hm hP
  have h1 := primrec_cMatMulEntry (fA := fun x => cTwoWindowSumHam (fd x) (fr x) (fm x) (fP x))
    (fB := fun x => cEmbedTwoWindow (fd x) (fk x) (fm x) (fX x)) hN2I hh12 hxe
  have h2 := primrec_cMatMulEntry (fA := fun x => cEmbedTwoWindow (fd x) (fk x) (fm x) (fX x))
    (fB := fun x => cTwoWindowSumHam (fd x) (fr x) (fm x) (fP x)) hN2I hxe hh12
  have h3 := primrec_cMatMulEntry (fA := fun x => cTwoWindowCrossDiff (fd x) (fr x) (fm x) (fP x))
    (fB := fun x => cEmbedTwoWindow (fd x) (fk x) (fm x) (fX x)) hN2I hD hxe
  unfold cTwoWindowZ
  exact primrec_cxAdd.comp (primrec_cxSub.comp h1 h2) h3

set_option maxHeartbeats 800000 in
theorem primrec_cStateTensorChoi {α : Type*} [Primcodable α]
    {fNI : α → ℕ} {fA fC fY : α → ℕ → ℕ → CxCode}
    (hNI : Primrec fNI)
    (hA : Primrec (fun p : α × (ℕ × ℕ) => fA p.1 p.2.1 p.2.2))
    (hC : Primrec (fun p : α × (ℕ × ℕ) => fC p.1 p.2.1 p.2.2))
    (hY : Primrec (fun p : α × (ℕ × ℕ) => fY p.1 p.2.1 p.2.2)) :
    Primrec (fun p : α × (ℕ × ℕ) => cStateTensorChoi (fNI p.1) (fA p.1) (fC p.1) (fY p.1) p.2.1 p.2.2) := by
  let Q4 := (((α × (ℕ × ℕ)) × ((ℕ × ℕ) × ℕ)) × ℕ)
  have h4 : Primrec₂ (fun (q : (α × (ℕ × ℕ)) × ((ℕ × ℕ) × ℕ)) (t2 : ℕ) =>
      let x := q.1.1; let a := q.1.2.1; let b := q.1.2.2
      let s1 := q.2.1.1; let t1 := q.2.1.2; let s2 := q.2.2
      cxMul (cxMul (fA x t1 s1) (fC x (a * fNI x + s2) (b * fNI x + t2)))
            (fY x (s1 * fNI x + s2) (t1 * fNI x + t2))) := by
    have hx : Primrec (fun z : Q4 => z.1.1.1) := Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
    have ha : Primrec (fun z : Q4 => z.1.1.2.1) := Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
    have hb : Primrec (fun z : Q4 => z.1.1.2.2) := Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
    have hs1 : Primrec (fun z : Q4 => z.1.2.1.1) := Primrec.fst.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
    have ht1 : Primrec (fun z : Q4 => z.1.2.1.2) := Primrec.snd.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
    have hs2 : Primrec (fun z : Q4 => z.1.2.2) := Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
    have ht2 : Primrec (fun z : Q4 => z.2) := Primrec.snd
    have hni : Primrec (fun z : Q4 => fNI z.1.1.1) := hNI.comp hx
    exact (primrec_cxMul.comp
      (primrec_cxMul.comp
        (hA.comp (Primrec.pair hx (Primrec.pair ht1 hs1)))
        (hC.comp (Primrec.pair hx (Primrec.pair
          (Primrec.nat_add.comp (Primrec.nat_mul.comp ha hni) hs2)
          (Primrec.nat_add.comp (Primrec.nat_mul.comp hb hni) ht2)))))
      (hY.comp (Primrec.pair hx (Primrec.pair
        (Primrec.nat_add.comp (Primrec.nat_mul.comp hs1 hni) hs2)
        (Primrec.nat_add.comp (Primrec.nat_mul.comp ht1 hni) ht2))))).of_eq (fun _ => rfl)
  have h3 : Primrec₂ (fun (q : (α × (ℕ × ℕ)) × (ℕ × ℕ)) (s2 : ℕ) =>
      (List.range (fNI q.1.1)).map (fun t2 =>
        cxMul (cxMul (fA q.1.1 q.2.2 q.2.1) (fC q.1.1 (q.1.2.1 * fNI q.1.1 + s2) (q.1.2.2 * fNI q.1.1 + t2)))
              (fY q.1.1 (q.2.1 * fNI q.1.1 + s2) (q.2.2 * fNI q.1.1 + t2)))) :=
    (Primrec.list_map (Primrec.list_range.comp (hNI.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))))
      (show Primrec₂ (fun (z : ((α × (ℕ × ℕ)) × (ℕ × ℕ)) × ℕ) (t2 : ℕ) =>
          cxMul (cxMul (fA z.1.1.1 z.1.2.2 z.1.2.1) (fC z.1.1.1 (z.1.1.2.1 * fNI z.1.1.1 + z.2) (z.1.1.2.2 * fNI z.1.1.1 + t2)))
                (fY z.1.1.1 (z.1.2.1 * fNI z.1.1.1 + z.2) (z.1.2.2 * fNI z.1.1.1 + t2))) from
        (h4.comp
          (Primrec.pair (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
            (Primrec.pair (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)) (Primrec.snd.comp Primrec.fst)))
          Primrec.snd).of_eq (fun _ => rfl))).of_eq (fun _ => rfl)
  have h2 : Primrec₂ (fun (q : (α × (ℕ × ℕ)) × ℕ) (t1 : ℕ) =>
      (List.range (fNI q.1.1)).flatMap (fun s2 =>
        (List.range (fNI q.1.1)).map (fun t2 =>
          cxMul (cxMul (fA q.1.1 t1 q.2) (fC q.1.1 (q.1.2.1 * fNI q.1.1 + s2) (q.1.2.2 * fNI q.1.1 + t2)))
                (fY q.1.1 (q.2 * fNI q.1.1 + s2) (t1 * fNI q.1.1 + t2))))) :=
    (Primrec.list_flatMap (Primrec.list_range.comp (hNI.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))))
      (show Primrec₂ (fun (z : ((α × (ℕ × ℕ)) × ℕ) × ℕ) (s2 : ℕ) =>
          (List.range (fNI z.1.1.1)).map (fun t2 =>
            cxMul (cxMul (fA z.1.1.1 z.2 z.1.2) (fC z.1.1.1 (z.1.1.2.1 * fNI z.1.1.1 + s2) (z.1.1.2.2 * fNI z.1.1.1 + t2)))
                  (fY z.1.1.1 (z.1.2 * fNI z.1.1.1 + s2) (z.2 * fNI z.1.1.1 + t2)))) from
        (h3.comp
          (Primrec.pair (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
            (Primrec.pair (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)) (Primrec.snd.comp Primrec.fst)))
          Primrec.snd).of_eq (fun _ => rfl))).of_eq (fun _ => rfl)
  have h1 : Primrec₂ (fun (p : α × (ℕ × ℕ)) (s1 : ℕ) =>
      (List.range (fNI p.1)).flatMap (fun t1 =>
        (List.range (fNI p.1)).flatMap (fun s2 =>
          (List.range (fNI p.1)).map (fun t2 =>
            cxMul (cxMul (fA p.1 t1 s1) (fC p.1 (p.2.1 * fNI p.1 + s2) (p.2.2 * fNI p.1 + t2)))
                  (fY p.1 (s1 * fNI p.1 + s2) (t1 * fNI p.1 + t2)))))) :=
    (Primrec.list_flatMap (Primrec.list_range.comp (hNI.comp (Primrec.fst.comp Primrec.fst))) h2).of_eq (fun _ => rfl)
  exact (primrec_cxSumList.comp (Primrec.list_flatMap (Primrec.list_range.comp (hNI.comp Primrec.fst)) h1)).of_eq (fun _ => rfl)

theorem primrec_cExtendChannelId {α : Type*} [Primcodable α]
    {fd fm : α → ℕ} {fCT fA : α → ℕ → ℕ → CxCode}
    (hd : Primrec fd) (hm : Primrec fm)
    (hCT : Primrec (fun p : α × (ℕ × ℕ) => fCT p.1 p.2.1 p.2.2))
    (hA : Primrec (fun p : α × (ℕ × ℕ) => fA p.1 p.2.1 p.2.2)) :
    Primrec (fun p : α × (ℕ × ℕ) => cExtendChannelId (fd p.1) (fm p.1) (fCT p.1) (fA p.1) p.2.1 p.2.2) := by
  let Q := ((α × (ℕ × ℕ)) × ℕ) × ℕ
  have hinner : Primrec₂ (fun (q : (α × (ℕ × ℕ)) × ℕ) (nu : ℕ) =>
      let x := q.1.1; let a := q.1.2.1; let b := q.1.2.2; let mu := q.2
      let NJ := fd x ^ (2 * fm x + 1)
      let dm := fd x ^ fm x
      let dmJ := fd x ^ (fm x + (2 * fm x + 1))
      let midA := (a / dm) % NJ
      let midB := (b / dm) % NJ
      let repA := a % dm + mu * dm + (a / dmJ) * dmJ
      let repB := b % dm + nu * dm + (b / dmJ) * dmJ
      cxMul (fCT x (midA * NJ + mu) (midB * NJ + nu)) (fA x repA repB)) := by
    have hx : Primrec (fun z : Q => z.1.1.1) := Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
    have ha : Primrec (fun z : Q => z.1.1.2.1) := Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
    have hb : Primrec (fun z : Q => z.1.1.2.2) := Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
    have hmu : Primrec (fun z : Q => z.1.2) := Primrec.snd.comp Primrec.fst
    have hnu : Primrec (fun z : Q => z.2) := Primrec.snd
    have hd1 := hd.comp hx
    have hm1 := hm.comp hx
    have h2m1 := Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) hm1) (Primrec.const 1)
    have hNJ := primrec_nat_pow.comp hd1 h2m1
    have hdm := primrec_nat_pow.comp hd1 hm1
    have hdmJ := primrec_nat_pow.comp hd1 (Primrec.nat_add.comp hm1 h2m1)
    have hmidA := Primrec.nat_mod.comp (Primrec.nat_div.comp ha hdm) hNJ
    have hmidB := Primrec.nat_mod.comp (Primrec.nat_div.comp hb hdm) hNJ
    have hrepA := Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.nat_mod.comp ha hdm) (Primrec.nat_mul.comp hmu hdm))
      (Primrec.nat_mul.comp (Primrec.nat_div.comp ha hdmJ) hdmJ)
    have hrepB := Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.nat_mod.comp hb hdm) (Primrec.nat_mul.comp hnu hdm))
      (Primrec.nat_mul.comp (Primrec.nat_div.comp hb hdmJ) hdmJ)
    exact (primrec_cxMul.comp
      (hCT.comp (Primrec.pair hx (Primrec.pair
        (Primrec.nat_add.comp (Primrec.nat_mul.comp hmidA hNJ) hmu)
        (Primrec.nat_add.comp (Primrec.nat_mul.comp hmidB hNJ) hnu))))
      (hA.comp (Primrec.pair hx (Primrec.pair hrepA hrepB)))).of_eq (fun _ => rfl)
  have hNJp : Primrec (fun p : α × (ℕ × ℕ) => fd p.1 ^ (2 * fm p.1 + 1)) :=
    primrec_nat_pow.comp (hd.comp Primrec.fst)
      (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) (hm.comp Primrec.fst)) (Primrec.const 1))
  have hmid : Primrec₂ (fun (p : α × (ℕ × ℕ)) (mu : ℕ) =>
      (List.range (fd p.1 ^ (2 * fm p.1 + 1))).map (fun nu =>
        let NJ := fd p.1 ^ (2 * fm p.1 + 1)
        let dm := fd p.1 ^ fm p.1
        let dmJ := fd p.1 ^ (fm p.1 + (2 * fm p.1 + 1))
        let midA := (p.2.1 / dm) % NJ
        let midB := (p.2.2 / dm) % NJ
        let repA := p.2.1 % dm + mu * dm + (p.2.1 / dmJ) * dmJ
        let repB := p.2.2 % dm + nu * dm + (p.2.2 / dmJ) * dmJ
        cxMul (fCT p.1 (midA * NJ + mu) (midB * NJ + nu)) (fA p.1 repA repB))) :=
    (Primrec.list_map (Primrec.list_range.comp (hNJp.comp Primrec.fst)) hinner).of_eq (fun _ => rfl)
  exact (primrec_cxSumList.comp (Primrec.list_flatMap (Primrec.list_range.comp hNJp) hmid)).of_eq (fun _ => rfl)

theorem primrec_cApplyUCPChoi {α : Type*} [Primcodable α]
    {fNin : α → ℕ} {fC fA : α → ℕ → ℕ → CxCode}
    (hNin : Primrec fNin)
    (hC : Primrec (fun p : α × (ℕ × ℕ) => fC p.1 p.2.1 p.2.2))
    (hA : Primrec (fun p : α × (ℕ × ℕ) => fA p.1 p.2.1 p.2.2)) :
    Primrec (fun p : α × (ℕ × ℕ) => cApplyUCPChoi (fNin p.1) (fC p.1) (fA p.1) p.2.1 p.2.2) := by
  let Q := ((α × (ℕ × ℕ)) × ℕ) × ℕ
  have hinner : Primrec₂ (fun (q : (α × (ℕ × ℕ)) × ℕ) (j : ℕ) =>
      cxMul (fC q.1.1 (q.1.2.1 * fNin q.1.1 + q.2) (q.1.2.2 * fNin q.1.1 + j)) (fA q.1.1 q.2 j)) := by
    have hx : Primrec (fun z : Q => z.1.1.1) := Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
    have ha : Primrec (fun z : Q => z.1.1.2.1) := Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
    have hb : Primrec (fun z : Q => z.1.1.2.2) := Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
    have hi : Primrec (fun z : Q => z.1.2) := Primrec.snd.comp Primrec.fst
    have hj : Primrec (fun z : Q => z.2) := Primrec.snd
    have hnin := hNin.comp hx
    exact (primrec_cxMul.comp
      (hC.comp (Primrec.pair hx (Primrec.pair
        (Primrec.nat_add.comp (Primrec.nat_mul.comp ha hnin) hi)
        (Primrec.nat_add.comp (Primrec.nat_mul.comp hb hnin) hj))))
      (hA.comp (Primrec.pair hx (Primrec.pair hi hj)))).of_eq (fun _ => rfl)
  have hmid : Primrec₂ (fun (p : α × (ℕ × ℕ)) (i : ℕ) =>
      (List.range (fNin p.1)).map (fun j =>
        cxMul (fC p.1 (p.2.1 * fNin p.1 + i) (p.2.2 * fNin p.1 + j)) (fA p.1 i j))) :=
    (Primrec.list_map (Primrec.list_range.comp (hNin.comp (Primrec.fst.comp Primrec.fst))) hinner).of_eq (fun _ => rfl)
  exact (primrec_cxSumList.comp (Primrec.list_flatMap (Primrec.list_range.comp (hNin.comp Primrec.fst)) hmid)).of_eq (fun _ => rfl)

theorem primrec_cIsUCPChoi {α : Type*} [Primcodable α]
    {fNin fNout fdep : α → ℕ} {fC : α → ℕ → ℕ → ℕ → CxCode}
    (hNin : Primrec fNin) (hNout : Primrec fNout) (hdep : Primrec fdep)
    (hC : Primrec (fun p : (α × ℕ) × (ℕ × ℕ) => fC p.1.1 p.1.2 p.2.1 p.2.2)) :
    Primrec (fun x : α => cIsUCPChoi (fNin x) (fNout x) (fdep x) (fC x)) := by
  have hP := primrec_cPosSemidef (Primrec.nat_mul.comp hNout hNin) hdep hC
  have hCdep : Primrec (fun p : α × (ℕ × ℕ) => fC p.1 (fdep p.1) p.2.1 p.2.2) :=
    (hC.comp (Primrec.pair (Primrec.pair Primrec.fst (hdep.comp Primrec.fst)) Primrec.snd)).of_eq (fun _ => rfl)
  have htr : Primrec (fun p : α × (ℕ × ℕ) =>
      cxSumList ((List.range (fNin p.1)).map (fun i =>
        fC p.1 (fdep p.1) (p.2.1 * fNin p.1 + i) (p.2.2 * fNin p.1 + i)))) :=
    primrec_cxSumList.comp (Primrec.list_map (Primrec.list_range.comp (hNin.comp Primrec.fst))
      (show Primrec₂ (fun (p : α × (ℕ × ℕ)) (i : ℕ) =>
          fC p.1 (fdep p.1) (p.2.1 * fNin p.1 + i) (p.2.2 * fNin p.1 + i)) from
        let hx : Primrec (fun z : (α × (ℕ × ℕ)) × ℕ => z.1.1) := Primrec.fst.comp Primrec.fst
        let ha : Primrec (fun z : (α × (ℕ × ℕ)) × ℕ => z.1.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
        let hb : Primrec (fun z : (α × (ℕ × ℕ)) × ℕ => z.1.2.2) := Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
        let hnin := hNin.comp hx
        hCdep.comp (Primrec.pair hx (Primrec.pair
          (Primrec.nat_add.comp (Primrec.nat_mul.comp ha hnin) Primrec.snd)
          (Primrec.nat_add.comp (Primrec.nat_mul.comp hb hnin) Primrec.snd)))))
  have hinner : Primrec₂ (fun (q : α × ℕ) (b : ℕ) =>
      let pTr := cxSumList ((List.range (fNin q.1)).map (fun i =>
        fC q.1 (fdep q.1) (q.2 * fNin q.1 + i) (b * fNin q.1 + i)))
      let rhs := if decide (q.2 = b) then cOne else cZero
      cAnd (cEq pTr.1 rhs) (cEq pTr.2 cZero)) := by
    have hpTr : Primrec (fun z : (α × ℕ) × ℕ =>
        cxSumList ((List.range (fNin z.1.1)).map (fun i =>
          fC z.1.1 (fdep z.1.1) (z.1.2 * fNin z.1.1 + i) (z.2 * fNin z.1.1 + i)))) :=
      htr.comp (Primrec.pair (Primrec.fst.comp Primrec.fst) (Primrec.pair (Primrec.snd.comp Primrec.fst) Primrec.snd))
    have hrhs : Primrec (fun z : (α × ℕ) × ℕ => if decide (z.1.2 = z.2) then cOne else cZero) :=
      Primrec.ite (Primrec.eq.comp (Primrec.eq.comp (Primrec.snd.comp Primrec.fst) Primrec.snd).decide (Primrec.const true))
        (Primrec.const cOne) (Primrec.const cZero)
    exact (primrec_cAnd.comp (primrec_cEq.comp (Primrec.fst.comp hpTr) hrhs)
      (primrec_cEq.comp (Primrec.snd.comp hpTr) (Primrec.const cZero))).of_eq (fun _ => rfl)
  have hmid : Primrec₂ (fun (x : α) (a : ℕ) =>
      (List.range (fNout x)).map (fun b =>
        let pTr := cxSumList ((List.range (fNin x)).map (fun i =>
          fC x (fdep x) (a * fNin x + i) (b * fNin x + i)))
        let rhs := if decide (a = b) then cOne else cZero
        cAnd (cEq pTr.1 rhs) (cEq pTr.2 cZero))) :=
    (Primrec.list_map (Primrec.list_range.comp (hNout.comp Primrec.fst)) hinner).of_eq (fun _ => rfl)
  exact (primrec_cAnd.comp hP (primrec_cAndList.comp (Primrec.list_flatMap (Primrec.list_range.comp hNout) hmid))).of_eq (fun _ => rfl)

set_option maxHeartbeats 800000 in
theorem primrec_cSatisfiesEq14Zero {α : Type*} [Primcodable α]
    {fd fr fm fdep : α → ℕ} {fP fA : α → ℕ → ℕ → ℕ → CxCode}
    (hd : Primrec fd) (hr : Primrec fr) (hm : Primrec fm) (hdep : Primrec fdep)
    (hP : Primrec (fun p : (α × ℕ) × (ℕ × ℕ) => fP p.1.1 p.1.2 p.2.1 p.2.2))
    (hA : Primrec (fun p : (α × ℕ) × (ℕ × ℕ) => fA p.1.1 p.1.2 p.2.1 p.2.2)) :
    Primrec (fun x : α => cSatisfiesEq14Zero (fd x) (fr x) (fm x) (fdep x) (fP x) (fA x)) := by
  have hNI := primrec_nat_pow.comp hd
    (Primrec.nat_add.comp (Primrec.nat_add.comp hm
      (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) hm) (Primrec.const 1))) hm)
  have h2m1 := Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) hm) (Primrec.const 1)
  have hNJ := primrec_nat_pow.comp hd h2m1
  have h2NJ2 := Primrec.nat_mul.comp (Primrec.const 2) (Primrec.nat_mul.comp hNJ hNJ)
  have hdepY := Primrec.nat_add.comp hdep h2NJ2
  let yF : α → ℕ → ℕ → CxCode := fun x a b =>
    cxVarAt (fdep x + 2 * (fd x ^ (2 * fm x + 1) * fd x ^ (2 * fm x + 1))) (fdep x) (a * fd x ^ (2 * fm x + 1) + b)
  have hyAt : Primrec (fun p : α × (ℕ × ℕ) => yF p.1 p.2.1 p.2.2) :=
    (primrec_cxVarAt.comp (Primrec.pair (Primrec.pair (hdepY.comp Primrec.fst) (hdep.comp Primrec.fst))
      (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.fst.comp Primrec.snd) (hNJ.comp Primrec.fst))
        (Primrec.snd.comp Primrec.snd)))).of_eq (fun _ => rfl)
  have hyeAt := primrec_cEmbedEntry (fM := yF) hd hm h2m1 hyAt
  have hyeHAt : Primrec (fun p : α × (ℕ × ℕ) =>
      cxConj (cEmbedEntry (fd p.1) (fm p.1) (2 * fm p.1 + 1) (yF p.1) p.2.2 p.2.1)) :=
    (primrec_cxConj.comp (hyeAt.comp (Primrec.pair Primrec.fst
      (Primrec.pair (Primrec.snd.comp Primrec.snd) (Primrec.fst.comp Primrec.snd))))).of_eq (fun _ => rfl)
  let pDepF : α → ℕ → ℕ → CxCode := fun x a b =>
    fP x (fdep x + 2 * (fd x ^ (2 * fm x + 1) * fd x ^ (2 * fm x + 1))) a b
  let aDepF : α → ℕ → ℕ → CxCode := fun x a b =>
    fA x (fdep x + 2 * (fd x ^ (2 * fm x + 1) * fd x ^ (2 * fm x + 1))) a b
  have hPdep : Primrec (fun p : α × (ℕ × ℕ) => pDepF p.1 p.2.1 p.2.2) :=
    (hP.comp (Primrec.pair (Primrec.pair Primrec.fst (hdepY.comp Primrec.fst)) Primrec.snd)).of_eq (fun _ => rfl)
  have hAdep : Primrec (fun p : α × (ℕ × ℕ) => aDepF p.1 p.2.1 p.2.2) :=
    (hA.comp (Primrec.pair (Primrec.pair Primrec.fst (hdepY.comp Primrec.fst)) Primrec.snd)).of_eq (fun _ => rfl)
  have hhj := primrec_cMeetingHamOnI (fP := pDepF) hd hr hm hPdep
  have hcomm1 := primrec_cMatMulEntry (fA := fun x => cMeetingHamOnI (fd x) (fr x) (fm x) (pDepF x))
    (fB := fun x => cEmbedEntry (fd x) (fm x) (2 * fm x + 1) (yF x)) hNI hhj hyeAt
  have hcomm2 := primrec_cMatMulEntry (fA := fun x => cEmbedEntry (fd x) (fm x) (2 * fm x + 1) (yF x))
    (fB := fun x => cMeetingHamOnI (fd x) (fr x) (fm x) (pDepF x)) hNI hyeAt hhj
  let commF : α → ℕ → ℕ → CxCode := fun x a b =>
    cxSub (cMatMulEntry (fd x ^ (fm x + (2 * fm x + 1) + fm x))
            (cMeetingHamOnI (fd x) (fr x) (fm x) (pDepF x)) (cEmbedEntry (fd x) (fm x) (2 * fm x + 1) (yF x)) a b)
          (cMatMulEntry (fd x ^ (fm x + (2 * fm x + 1) + fm x))
            (cEmbedEntry (fd x) (fm x) (2 * fm x + 1) (yF x)) (cMeetingHamOnI (fd x) (fr x) (fm x) (pDepF x)) a b)
  have hcomm : Primrec (fun p : α × (ℕ × ℕ) => commF p.1 p.2.1 p.2.2) :=
    (primrec_cxSub.comp hcomm1 hcomm2).of_eq (fun _ => rfl)
  let yeHF : α → ℕ → ℕ → CxCode := fun x a b =>
    cxConj (cEmbedEntry (fd x) (fm x) (2 * fm x + 1) (yF x) b a)
  have hprod := primrec_cMatMulEntry (fA := yeHF) (fB := commF) hNI hyeHAt hcomm
  have heVal := primrec_cDensityEval (fα := aDepF)
    (fA := fun x => cMatMulEntry (fd x ^ (fm x + (2 * fm x + 1) + fm x)) (yeHF x) (commF x)) hNI hAdep hprod
  unfold cSatisfiesEq14Zero
  exact primrec_cForallN.comp h2NJ2
    (primrec_cAnd.comp (primrec_cEq.comp (Primrec.snd.comp heVal) (Primrec.const cZero))
      (primrec_cLe.comp (Primrec.const cZero) (Primrec.fst.comp heVal)))

theorem primrec_cScaledSubDiag {α : Type*} [Primcodable α]
    {fs1 fs2 : α → ℕ} {fM : α → ℕ → ℕ → CxCode}
    (hs1 : Primrec fs1) (hs2 : Primrec fs2)
    (hM : Primrec (fun p : α × (ℕ × ℕ) => fM p.1 p.2.1 p.2.2)) :
    Primrec (fun p : α × (ℕ × ℕ) => cScaledSubDiag (fs1 p.1) (fs2 p.1) (fM p.1) p.2.1 p.2.2) := by
  have hmS : Primrec (fun p : α × (ℕ × ℕ) => (cMul (fs1 p.1) (fM p.1 p.2.1 p.2.2).1, cMul (fs1 p.1) (fM p.1 p.2.1 p.2.2).2)) :=
    Primrec.pair (primrec_cMul.comp (hs1.comp Primrec.fst) (Primrec.fst.comp hM))
                 (primrec_cMul.comp (hs1.comp Primrec.fst) (Primrec.snd.comp hM))
  have hcond : PrimrecPred (fun p : α × (ℕ × ℕ) => decide (p.2.1 = p.2.2) = true) :=
    Primrec.eq.comp (Primrec.eq.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).decide (Primrec.const true)
  exact (Primrec.ite hcond
    (Primrec.pair (primrec_cSub.comp (Primrec.fst.comp hmS) (hs2.comp Primrec.fst)) (Primrec.snd.comp hmS))
    hmS).of_eq (fun _ => rfl)

theorem primrec_cDiagSubScaled {α : Type*} [Primcodable α]
    {fs2 fs1 : α → ℕ} {fM : α → ℕ → ℕ → CxCode}
    (hs2 : Primrec fs2) (hs1 : Primrec fs1)
    (hM : Primrec (fun p : α × (ℕ × ℕ) => fM p.1 p.2.1 p.2.2)) :
    Primrec (fun p : α × (ℕ × ℕ) => cDiagSubScaled (fs2 p.1) (fs1 p.1) (fM p.1) p.2.1 p.2.2) := by
  have hmS : Primrec (fun p : α × (ℕ × ℕ) => (cMul (fs1 p.1) (fM p.1 p.2.1 p.2.2).1, cMul (fs1 p.1) (fM p.1 p.2.1 p.2.2).2)) :=
    Primrec.pair (primrec_cMul.comp (hs1.comp Primrec.fst) (Primrec.fst.comp hM))
                 (primrec_cMul.comp (hs1.comp Primrec.fst) (Primrec.snd.comp hM))
  have hcond : PrimrecPred (fun p : α × (ℕ × ℕ) => decide (p.2.1 = p.2.2) = true) :=
    Primrec.eq.comp (Primrec.eq.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).decide (Primrec.const true)
  exact (Primrec.ite hcond
    (Primrec.pair (primrec_cSub.comp (hs2.comp Primrec.fst) (Primrec.fst.comp hmS)) (primrec_cNeg.comp (Primrec.snd.comp hmS)))
    (Primrec.pair (primrec_cNeg.comp (Primrec.fst.comp hmS)) (primrec_cNeg.comp (Primrec.snd.comp hmS)))).of_eq (fun _ => rfl)

-- Packed single-`ℕ` metadata accessors for `encodeThresholdLowerBody` so `Primcodable` stays shallow:
private def tlD (w : ℕ) : ℕ := (Nat.unpair (Nat.unpair (Nat.unpair w).1).1).1
private def tlR (w : ℕ) : ℕ := (Nat.unpair (Nat.unpair (Nat.unpair w).1).1).2
private def tlL (w : ℕ) : ℕ := (Nat.unpair (Nat.unpair (Nat.unpair w).1).2).1
private def tlQ (w : ℕ) : ℕ := (Nat.unpair (Nat.unpair (Nat.unpair w).1).2).2
private def tlK (w : ℕ) : ℕ := (Nat.unpair (Nat.unpair w).2).1
private def tlM (w : ℕ) : ℕ := (Nat.unpair (Nat.unpair w).2).2
private def tlNr (w : ℕ) : ℕ := tlD w ^ tlR w
private def tlNI (w : ℕ) : ℕ := tlD w ^ (tlM w + (2 * tlM w + 1) + tlM w)
private def tlNJ (w : ℕ) : ℕ := tlD w ^ (2 * tlM w + 1)
private def tlNK (w : ℕ) : ℕ := tlD w ^ (2 * tlK w + 1)
private def tlN2I (w : ℕ) : ℕ := tlNI w * tlNI w
private def tlN2K (w : ℕ) : ℕ := tlNK w * tlNK w
private def tlDep1 (w : ℕ) : ℕ := 2 * (tlN2K w * tlN2K w)
private def tlDep2 (w : ℕ) : ℕ := tlDep1 w + 2 * (tlNr w * tlNr w)
private def tlDepEta (w : ℕ) : ℕ := tlDep2 w + 2 * (tlN2I w * tlN2I w)
private def tlDepA (w : ℕ) : ℕ := tlDep2 w + 2 * (tlNI w * tlNI w)
private def tlDepNu (w : ℕ) : ℕ := tlDepA w + 2 * ((2 * tlNI w) * (2 * tlNI w))
private def tlDepT (w : ℕ) : ℕ := tlDepNu w + 2 * ((tlNJ w * tlNJ w) * (tlNJ w * tlNJ w))

private theorem primrec_tlD : Primrec tlD :=
  Primrec.fst.comp (Primrec.unpair.comp (Primrec.fst.comp (Primrec.unpair.comp (Primrec.fst.comp Primrec.unpair))))
private theorem primrec_tlR : Primrec tlR :=
  Primrec.snd.comp (Primrec.unpair.comp (Primrec.fst.comp (Primrec.unpair.comp (Primrec.fst.comp Primrec.unpair))))
private theorem primrec_tlL : Primrec tlL :=
  Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp (Primrec.unpair.comp (Primrec.fst.comp Primrec.unpair))))
private theorem primrec_tlQ : Primrec tlQ :=
  Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp (Primrec.unpair.comp (Primrec.fst.comp Primrec.unpair))))
private theorem primrec_tlK : Primrec tlK :=
  Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair))
private theorem primrec_tlM : Primrec tlM :=
  Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair))
private theorem primrec_tlNr : Primrec tlNr := primrec_nat_pow.comp primrec_tlD primrec_tlR
private theorem primrec_tlNI : Primrec tlNI :=
  primrec_nat_pow.comp primrec_tlD
    (Primrec.nat_add.comp (Primrec.nat_add.comp primrec_tlM
      (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) primrec_tlM) (Primrec.const 1))) primrec_tlM)
private theorem primrec_tlNJ : Primrec tlNJ :=
  primrec_nat_pow.comp primrec_tlD (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) primrec_tlM) (Primrec.const 1))
private theorem primrec_tlNK : Primrec tlNK :=
  primrec_nat_pow.comp primrec_tlD (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) primrec_tlK) (Primrec.const 1))
private theorem primrec_tlN2I : Primrec tlN2I := Primrec.nat_mul.comp primrec_tlNI primrec_tlNI
private theorem primrec_tlN2K : Primrec tlN2K := Primrec.nat_mul.comp primrec_tlNK primrec_tlNK
private theorem primrec_tlDep1 : Primrec tlDep1 :=
  Primrec.nat_mul.comp (Primrec.const 2) (Primrec.nat_mul.comp primrec_tlN2K primrec_tlN2K)
private theorem primrec_tlDep2 : Primrec tlDep2 :=
  Primrec.nat_add.comp primrec_tlDep1 (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.nat_mul.comp primrec_tlNr primrec_tlNr))
private theorem primrec_tlDepEta : Primrec tlDepEta :=
  Primrec.nat_add.comp primrec_tlDep2 (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.nat_mul.comp primrec_tlN2I primrec_tlN2I))
private theorem primrec_tlDepA : Primrec tlDepA :=
  Primrec.nat_add.comp primrec_tlDep2 (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.nat_mul.comp primrec_tlNI primrec_tlNI))
private theorem primrec_tlDepNu : Primrec tlDepNu :=
  Primrec.nat_add.comp primrec_tlDepA
    (Primrec.nat_mul.comp (Primrec.const 2)
      (Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.const 2) primrec_tlNI)
                            (Primrec.nat_mul.comp (Primrec.const 2) primrec_tlNI)))
private theorem primrec_tlDepT : Primrec tlDepT :=
  Primrec.nat_add.comp primrec_tlDepNu
    (Primrec.nat_mul.comp (Primrec.const 2)
      (Primrec.nat_mul.comp (Primrec.nat_mul.comp primrec_tlNJ primrec_tlNJ)
                            (Primrec.nat_mul.comp primrec_tlNJ primrec_tlNJ)))

private def tlEtaBranch (w : ℕ) : ℕ :=
  let tL := cConst (tlL w); let tQ := cConst (tlQ w)
  let t4Q := cMul (cConst (codeNatRat 4)) tQ
  let t3QpL := cAdd (cMul (cConst (codeNatRat 3)) tQ) tL
  let t4L := cMul (cConst (codeNatRat 4)) tL
  let tQp3L := cAdd tQ (cMul (cConst (codeNatRat 3)) tL)
  let tQmL := cSub tQ tL
  let s4Q2 := cMul t4Q t4Q; let s3QpL2 := cMul t3QpL t3QpL
  let s4L2 := cMul t4L t4L; let sQp3L2 := cMul tQp3L tQp3L
  let s64 := cConst (codeNatRat 64); let sQmL2 := cMul tQmL tQmL
  let xAt (dep a b : ℕ) : CxCode := cxVarAt dep 0 (a * tlN2K w + b)
  let pAt (dep a b : ℕ) : CxCode := cxVarAt dep (tlDep1 w) (a * tlNr w + b)
  let etaAt (dep a b : ℕ) : CxCode := cxVarAt dep (tlDep2 w) (a * tlN2I w + b)
  let trEta : CxCode := cxSumList ((List.range (tlN2I w)).map (fun i => etaAt (tlDepEta w) i i))
  let admEta : ℕ :=
    cAnd (cPosSemidef (tlN2I w) (tlDepEta w) etaAt)
      (cAnd (cAnd (cEq trEta.1 cOne) (cEq trEta.2 cZero))
        (cAnd (cSatisfiesEq14Zero (tlD w) (tlR w) (tlM w) (tlDepEta w) pAt (fun dep => cTwoCopyLeftMarg (tlNI w) (etaAt dep)))
              (cSatisfiesEq14Zero (tlD w) (tlR w) (tlM w) (tlDepEta w) pAt (fun dep => cTwoCopyRightMarg (tlNI w) (etaAt dep)))))
  let xeEta := cEmbedTwoWindow (tlD w) (tlK w) (tlM w) (xAt (tlDepEta w))
  let xeHEta (a b : ℕ) : CxCode := cxConj (xeEta b a)
  let zEta := cTwoWindowZ (tlD w) (tlR w) (tlK w) (tlM w) (pAt (tlDepEta w)) (xAt (tlDepEta w))
  let zHEta (a b : ℕ) : CxCode := cxConj (zEta b a)
  let etaXX := cDensityEval (tlN2I w) (etaAt (tlDepEta w)) (cMatMulEntry (tlN2I w) xeHEta xeEta)
  let etaZZ := cDensityEval (tlN2I w) (etaAt (tlDepEta w)) (cMatMulEntry (tlN2I w) zHEta zEta)
  cForallN (2 * (tlN2I w * tlN2I w))
    (cImp admEta
      (cAnd (cLt s3QpL2 (cMul s4Q2 etaXX.1))
        (cAnd (cLt (cMul s4L2 etaXX.1) sQp3L2)
              (cLt (cMul s64 etaZZ.1) sQmL2))))

private theorem primrec_tlEtaBranch : Primrec tlEtaBranch := by
  have htL := primrec_cConst.comp primrec_tlL
  have htQ := primrec_cConst.comp primrec_tlQ
  have ht4Q := primrec_cMul.comp (Primrec.const (cConst (codeNatRat 4))) htQ
  have ht3QpL := primrec_cAdd.comp (primrec_cMul.comp (Primrec.const (cConst (codeNatRat 3))) htQ) htL
  have ht4L := primrec_cMul.comp (Primrec.const (cConst (codeNatRat 4))) htL
  have htQp3L := primrec_cAdd.comp htQ (primrec_cMul.comp (Primrec.const (cConst (codeNatRat 3))) htL)
  have htQmL := primrec_cSub.comp htQ htL
  have hs4Q2 := primrec_cMul.comp ht4Q ht4Q
  have hs3QpL2 := primrec_cMul.comp ht3QpL ht3QpL
  have hs4L2 := primrec_cMul.comp ht4L ht4L
  have hsQp3L2 := primrec_cMul.comp htQp3L htQp3L
  have hsQmL2 := primrec_cMul.comp htQmL htQmL
  let pF : ℕ → ℕ → ℕ → ℕ → CxCode := fun w dep a b => cxVarAt dep (tlDep1 w) (a * tlNr w + b)
  let etaF : ℕ → ℕ → ℕ → ℕ → CxCode := fun w dep a b => cxVarAt dep (tlDep2 w) (a * tlN2I w + b)
  have hpAt : Primrec (fun p : (ℕ × ℕ) × (ℕ × ℕ) => pF p.1.1 p.1.2 p.2.1 p.2.2) :=
    (primrec_cxVarAt.comp (Primrec.pair (Primrec.pair (Primrec.snd.comp Primrec.fst) (primrec_tlDep1.comp (Primrec.fst.comp Primrec.fst)))
      (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.fst.comp Primrec.snd) (primrec_tlNr.comp (Primrec.fst.comp Primrec.fst)))
        (Primrec.snd.comp Primrec.snd)))).of_eq (fun _ => rfl)
  have hetaAt : Primrec (fun p : (ℕ × ℕ) × (ℕ × ℕ) => etaF p.1.1 p.1.2 p.2.1 p.2.2) :=
    (primrec_cxVarAt.comp (Primrec.pair (Primrec.pair (Primrec.snd.comp Primrec.fst) (primrec_tlDep2.comp (Primrec.fst.comp Primrec.fst)))
      (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.fst.comp Primrec.snd) (primrec_tlN2I.comp (Primrec.fst.comp Primrec.fst)))
        (Primrec.snd.comp Primrec.snd)))).of_eq (fun _ => rfl)
  have hLmarg : Primrec (fun p : (ℕ × ℕ) × (ℕ × ℕ) => cTwoCopyLeftMarg (tlNI p.1.1) (etaF p.1.1 p.1.2) p.2.1 p.2.2) :=
    (primrec_cTwoCopyLeftMarg (fEta := fun (q : ℕ × ℕ) => etaF q.1 q.2)
      (primrec_tlNI.comp Primrec.fst) hetaAt).of_eq (fun _ => rfl)
  have hRmarg : Primrec (fun p : (ℕ × ℕ) × (ℕ × ℕ) => cTwoCopyRightMarg (tlNI p.1.1) (etaF p.1.1 p.1.2) p.2.1 p.2.2) :=
    (primrec_cTwoCopyRightMarg (fEta := fun (q : ℕ × ℕ) => etaF q.1 q.2)
      (primrec_tlNI.comp Primrec.fst) hetaAt).of_eq (fun _ => rfl)
  have hpos := primrec_cPosSemidef (fM := etaF) primrec_tlN2I primrec_tlDepEta hetaAt
  have htr : Primrec (fun w : ℕ =>
      cxSumList ((List.range (tlN2I w)).map (fun i => etaF w (tlDepEta w) i i))) :=
    primrec_cxSumList.comp (Primrec.list_map (Primrec.list_range.comp primrec_tlN2I)
      (show Primrec₂ (fun (w : ℕ) (i : ℕ) => etaF w (tlDepEta w) i i) from
        (primrec_cxVarAt.comp (Primrec.pair (Primrec.pair (primrec_tlDepEta.comp Primrec.fst) (primrec_tlDep2.comp Primrec.fst))
          (Primrec.nat_add.comp (Primrec.nat_mul.comp Primrec.snd (primrec_tlN2I.comp Primrec.fst)) Primrec.snd))).of_eq (fun _ => rfl)))
  have htrF := primrec_cAnd.comp (primrec_cEq.comp (Primrec.fst.comp htr) (Primrec.const cOne))
    (primrec_cEq.comp (Primrec.snd.comp htr) (Primrec.const cZero))
  have heqL := primrec_cSatisfiesEq14Zero (fP := pF)
    (fA := fun w dep => cTwoCopyLeftMarg (tlNI w) (etaF w dep))
    primrec_tlD primrec_tlR primrec_tlM primrec_tlDepEta hpAt hLmarg
  have heqR := primrec_cSatisfiesEq14Zero (fP := pF)
    (fA := fun w dep => cTwoCopyRightMarg (tlNI w) (etaF w dep))
    primrec_tlD primrec_tlR primrec_tlM primrec_tlDepEta hpAt hRmarg
  have hadm := primrec_cAnd.comp hpos (primrec_cAnd.comp htrF (primrec_cAnd.comp heqL heqR))
  let xEF : ℕ → ℕ → ℕ → CxCode := fun w a b => cxVarAt (tlDepEta w) 0 (a * tlN2K w + b)
  let pEF : ℕ → ℕ → ℕ → CxCode := fun w => pF w (tlDepEta w)
  let etaEF : ℕ → ℕ → ℕ → CxCode := fun w => etaF w (tlDepEta w)
  have hxE : Primrec (fun p : ℕ × (ℕ × ℕ) => xEF p.1 p.2.1 p.2.2) :=
    (primrec_cxVarAt.comp (Primrec.pair (Primrec.pair (primrec_tlDepEta.comp Primrec.fst) (Primrec.const 0))
      (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.fst.comp Primrec.snd) (primrec_tlN2K.comp Primrec.fst))
        (Primrec.snd.comp Primrec.snd)))).of_eq (fun _ => rfl)
  have hpE : Primrec (fun p : ℕ × (ℕ × ℕ) => pEF p.1 p.2.1 p.2.2) :=
    (hpAt.comp (Primrec.pair (Primrec.pair Primrec.fst (primrec_tlDepEta.comp Primrec.fst)) Primrec.snd)).of_eq (fun _ => rfl)
  have hetaE : Primrec (fun p : ℕ × (ℕ × ℕ) => etaEF p.1 p.2.1 p.2.2) :=
    (hetaAt.comp (Primrec.pair (Primrec.pair Primrec.fst (primrec_tlDepEta.comp Primrec.fst)) Primrec.snd)).of_eq (fun _ => rfl)
  let xeF : ℕ → ℕ → ℕ → CxCode := fun w => cEmbedTwoWindow (tlD w) (tlK w) (tlM w) (xEF w)
  let xeHF : ℕ → ℕ → ℕ → CxCode := fun w a b => cxConj (xeF w b a)
  let zF : ℕ → ℕ → ℕ → CxCode := fun w => cTwoWindowZ (tlD w) (tlR w) (tlK w) (tlM w) (pEF w) (xEF w)
  let zHF : ℕ → ℕ → ℕ → CxCode := fun w a b => cxConj (zF w b a)
  have hxe : Primrec (fun p : ℕ × (ℕ × ℕ) => xeF p.1 p.2.1 p.2.2) :=
    primrec_cEmbedTwoWindow (fX := xEF) primrec_tlD primrec_tlK primrec_tlM hxE
  have hxeH : Primrec (fun p : ℕ × (ℕ × ℕ) => xeHF p.1 p.2.1 p.2.2) :=
    (primrec_cxConj.comp (hxe.comp (Primrec.pair Primrec.fst (Primrec.pair (Primrec.snd.comp Primrec.snd) (Primrec.fst.comp Primrec.snd))))).of_eq (fun _ => rfl)
  have hz : Primrec (fun p : ℕ × (ℕ × ℕ) => zF p.1 p.2.1 p.2.2) :=
    primrec_cTwoWindowZ (fP := pEF) (fX := xEF) primrec_tlD primrec_tlR primrec_tlK primrec_tlM hpE hxE
  have hzH : Primrec (fun p : ℕ × (ℕ × ℕ) => zHF p.1 p.2.1 p.2.2) :=
    (primrec_cxConj.comp (hz.comp (Primrec.pair Primrec.fst (Primrec.pair (Primrec.snd.comp Primrec.snd) (Primrec.fst.comp Primrec.snd))))).of_eq (fun _ => rfl)
  have hxeHxe := primrec_cMatMulEntry (fA := xeHF) (fB := xeF) primrec_tlN2I hxeH hxe
  have hzHz := primrec_cMatMulEntry (fA := zHF) (fB := zF) primrec_tlN2I hzH hz
  have hXX := primrec_cDensityEval (fα := etaEF)
    (fA := fun w => cMatMulEntry (tlN2I w) (xeHF w) (xeF w)) primrec_tlN2I hetaE hxeHxe
  have hZZ := primrec_cDensityEval (fα := etaEF)
    (fA := fun w => cMatMulEntry (tlN2I w) (zHF w) (zF w)) primrec_tlN2I hetaE hzHz
  have hconcl := primrec_cAnd.comp
    (primrec_cLt.comp hs3QpL2 (primrec_cMul.comp hs4Q2 (Primrec.fst.comp hXX)))
    (primrec_cAnd.comp
      (primrec_cLt.comp (primrec_cMul.comp hs4L2 (Primrec.fst.comp hXX)) hsQp3L2)
      (primrec_cLt.comp (primrec_cMul.comp (Primrec.const (cConst (codeNatRat 64))) (Primrec.fst.comp hZZ)) hsQmL2))
  unfold tlEtaBranch
  exact primrec_cForallN.comp (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.nat_mul.comp primrec_tlN2I primrec_tlN2I))
    (primrec_cImp.comp hadm hconcl)

private def tlNuAdm (w : ℕ) : ℕ :=
  let tL := cConst (tlL w)
  let pAt (dep a b : ℕ) : CxCode := cxVarAt dep (tlDep1 w) (a * tlNr w + b)
  let aAt (dep a b : ℕ) : CxCode := cxVarAt dep (tlDep2 w) (a * tlNI w + b)
  let nuAt (dep a b : ℕ) : CxCode := cxVarAt dep (tlDepA w) (a * (2 * tlNI w) + b)
  let trA : CxCode := cxSumList ((List.range (tlNI w)).map (fun i => aAt (tlDepNu w) i i))
  let densA : ℕ := cAnd (cPosSemidef (tlNI w) (tlDepNu w) aAt) (cAnd (cEq trA.1 cOne) (cEq trA.2 cZero))
  let eq14A : ℕ := cSatisfiesEq14Zero (tlD w) (tlR w) (tlM w) (tlDepNu w) pAt aAt
  let tAt (dep a b : ℕ) : CxCode := cxVarAt dep (tlDepNu w) (a * (tlNJ w * tlNJ w) + b)
  let hjT := cMeetingHamOnI (tlD w) (tlR w) (tlM w) (pAt (tlDepT w))
  let extH (a b : ℕ) : CxCode := cxSub (cExtendChannelId (tlD w) (tlM w) (tAt (tlDepT w)) hjT a b) (hjT a b)
  let tM := cConst (codeNatRat (tlM w))
  let nuDiff0 := cApplyUCPChoi (tlNI w) (nuAt (tlDepT w)) extH 0 0
  let nuDiff1 := cApplyUCPChoi (tlNI w) (nuAt (tlDepT w)) extH 1 1
  let nuLowering : ℕ :=
    cForallN (2 * ((tlNJ w * tlNJ w) * (tlNJ w * tlNJ w)))
      (cImp (cIsUCPChoi (tlNJ w) (tlNJ w) (tlDepT w) tAt)
        (cAnd (cLe (cNeg tL) (cMul tM nuDiff0.1))
              (cLe (cNeg tL) (cMul tM nuDiff1.1))))
  let admNu : ℕ := cAnd (cIsUCPChoi (tlNI w) 2 (tlDepNu w) nuAt) nuLowering
  cAnd densA (cAnd eq14A admNu)

private def tlNuMXX (w a b : ℕ) : CxCode :=
  let xAt (a b : ℕ) : CxCode := cxVarAt (tlDepNu w) 0 (a * tlN2K w + b)
  let aAt (a b : ℕ) : CxCode := cxVarAt (tlDepNu w) (tlDep2 w) (a * tlNI w + b)
  let nuAt (a b : ℕ) : CxCode := cxVarAt (tlDepNu w) (tlDepA w) (a * (2 * tlNI w) + b)
  let xeNu := cEmbedTwoWindow (tlD w) (tlK w) (tlM w) xAt
  let xeHNu (i j : ℕ) : CxCode := cxConj (xeNu j i)
  cStateTensorChoi (tlNI w) aAt nuAt (cMatMulEntry (tlN2I w) xeHNu xeNu) a b

private def tlNuMZZ (w a b : ℕ) : CxCode :=
  let xAt (a b : ℕ) : CxCode := cxVarAt (tlDepNu w) 0 (a * tlN2K w + b)
  let pAt (a b : ℕ) : CxCode := cxVarAt (tlDepNu w) (tlDep1 w) (a * tlNr w + b)
  let aAt (a b : ℕ) : CxCode := cxVarAt (tlDepNu w) (tlDep2 w) (a * tlNI w + b)
  let nuAt (a b : ℕ) : CxCode := cxVarAt (tlDepNu w) (tlDepA w) (a * (2 * tlNI w) + b)
  let zNu := cTwoWindowZ (tlD w) (tlR w) (tlK w) (tlM w) pAt xAt
  let zHNu (i j : ℕ) : CxCode := cxConj (zNu j i)
  cStateTensorChoi (tlNI w) aAt nuAt (cMatMulEntry (tlN2I w) zHNu zNu) a b

private def tlNuConcl (w : ℕ) : ℕ :=
  let tL := cConst (tlL w); let tQ := cConst (tlQ w)
  let t4Q := cMul (cConst (codeNatRat 4)) tQ
  let t3QpL := cAdd (cMul (cConst (codeNatRat 3)) tQ) tL
  let t4L := cMul (cConst (codeNatRat 4)) tL
  let tQp3L := cAdd tQ (cMul (cConst (codeNatRat 3)) tL)
  let tQmL := cSub tQ tL
  let s4Q2 := cMul t4Q t4Q; let s3QpL2 := cMul t3QpL t3QpL
  let s4L2 := cMul t4L t4L; let sQp3L2 := cMul tQp3L tQp3L
  let s64 := cConst (codeNatRat 64); let sQmL2 := cMul tQmL tQmL
  cAnd (cPosDef2x2 (cScaledSubDiag s4Q2 s3QpL2 (tlNuMXX w)))
    (cAnd (cPosDef2x2 (cDiagSubScaled sQp3L2 s4L2 (tlNuMXX w)))
          (cPosDef2x2 (cDiagSubScaled sQmL2 s64 (tlNuMZZ w))))

private def tlNuBranch (w : ℕ) : ℕ :=
  cForallN (2 * (tlNI w * tlNI w))
    (cForallN (2 * ((2 * tlNI w) * (2 * tlNI w)))
      (cImp (tlNuAdm w) (tlNuConcl w)))

private theorem primrec_tlNuAdm : Primrec tlNuAdm := by
  have htL := primrec_cConst.comp primrec_tlL
  have htM := primrec_cConst.comp (primrec_codeNatRat.comp primrec_tlM)
  let pF : ℕ → ℕ → ℕ → ℕ → CxCode := fun w dep a b => cxVarAt dep (tlDep1 w) (a * tlNr w + b)
  let aF : ℕ → ℕ → ℕ → ℕ → CxCode := fun w dep a b => cxVarAt dep (tlDep2 w) (a * tlNI w + b)
  let nuF : ℕ → ℕ → ℕ → ℕ → CxCode := fun w dep a b => cxVarAt dep (tlDepA w) (a * (2 * tlNI w) + b)
  let tF : ℕ → ℕ → ℕ → ℕ → CxCode := fun w dep a b => cxVarAt dep (tlDepNu w) (a * (tlNJ w * tlNJ w) + b)
  have hpAt : Primrec (fun p : (ℕ × ℕ) × (ℕ × ℕ) => pF p.1.1 p.1.2 p.2.1 p.2.2) :=
    (primrec_cxVarAt.comp (Primrec.pair (Primrec.pair (Primrec.snd.comp Primrec.fst) (primrec_tlDep1.comp (Primrec.fst.comp Primrec.fst)))
      (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.fst.comp Primrec.snd) (primrec_tlNr.comp (Primrec.fst.comp Primrec.fst)))
        (Primrec.snd.comp Primrec.snd)))).of_eq (fun _ => rfl)
  have haAt : Primrec (fun p : (ℕ × ℕ) × (ℕ × ℕ) => aF p.1.1 p.1.2 p.2.1 p.2.2) :=
    (primrec_cxVarAt.comp (Primrec.pair (Primrec.pair (Primrec.snd.comp Primrec.fst) (primrec_tlDep2.comp (Primrec.fst.comp Primrec.fst)))
      (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.fst.comp Primrec.snd) (primrec_tlNI.comp (Primrec.fst.comp Primrec.fst)))
        (Primrec.snd.comp Primrec.snd)))).of_eq (fun _ => rfl)
  have hnuAt : Primrec (fun p : (ℕ × ℕ) × (ℕ × ℕ) => nuF p.1.1 p.1.2 p.2.1 p.2.2) :=
    (primrec_cxVarAt.comp (Primrec.pair (Primrec.pair (Primrec.snd.comp Primrec.fst) (primrec_tlDepA.comp (Primrec.fst.comp Primrec.fst)))
      (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.fst.comp Primrec.snd)
        (Primrec.nat_mul.comp (Primrec.const 2) (primrec_tlNI.comp (Primrec.fst.comp Primrec.fst))))
        (Primrec.snd.comp Primrec.snd)))).of_eq (fun _ => rfl)
  have htAt : Primrec (fun p : (ℕ × ℕ) × (ℕ × ℕ) => tF p.1.1 p.1.2 p.2.1 p.2.2) :=
    (primrec_cxVarAt.comp (Primrec.pair (Primrec.pair (Primrec.snd.comp Primrec.fst) (primrec_tlDepNu.comp (Primrec.fst.comp Primrec.fst)))
      (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.fst.comp Primrec.snd)
        (Primrec.nat_mul.comp (primrec_tlNJ.comp (Primrec.fst.comp Primrec.fst)) (primrec_tlNJ.comp (Primrec.fst.comp Primrec.fst))))
        (Primrec.snd.comp Primrec.snd)))).of_eq (fun _ => rfl)
  have htrA : Primrec (fun w : ℕ => cxSumList ((List.range (tlNI w)).map (fun i => aF w (tlDepNu w) i i))) :=
    primrec_cxSumList.comp (Primrec.list_map (Primrec.list_range.comp primrec_tlNI)
      (show Primrec₂ (fun (w : ℕ) (i : ℕ) => aF w (tlDepNu w) i i) from
        (primrec_cxVarAt.comp (Primrec.pair (Primrec.pair (primrec_tlDepNu.comp Primrec.fst) (primrec_tlDep2.comp Primrec.fst))
          (Primrec.nat_add.comp (Primrec.nat_mul.comp Primrec.snd (primrec_tlNI.comp Primrec.fst)) Primrec.snd))).of_eq (fun _ => rfl)))
  have hdensA := primrec_cAnd.comp (primrec_cPosSemidef (fM := aF) primrec_tlNI primrec_tlDepNu haAt)
    (primrec_cAnd.comp (primrec_cEq.comp (Primrec.fst.comp htrA) (Primrec.const cOne))
      (primrec_cEq.comp (Primrec.snd.comp htrA) (Primrec.const cZero)))
  have heq14A := primrec_cSatisfiesEq14Zero (fP := pF) (fA := aF) primrec_tlD primrec_tlR primrec_tlM primrec_tlDepNu hpAt haAt
  have hucpNu := primrec_cIsUCPChoi (fC := nuF) primrec_tlNI (Primrec.const 2) primrec_tlDepNu hnuAt
  have hucpT := primrec_cIsUCPChoi (fC := tF) primrec_tlNJ primrec_tlNJ primrec_tlDepT htAt
  let pTF : ℕ → ℕ → ℕ → CxCode := fun w => pF w (tlDepT w)
  let tTF : ℕ → ℕ → ℕ → CxCode := fun w => tF w (tlDepT w)
  let nuTF : ℕ → ℕ → ℕ → CxCode := fun w => nuF w (tlDepT w)
  have hpT : Primrec (fun p : ℕ × (ℕ × ℕ) => pTF p.1 p.2.1 p.2.2) :=
    (hpAt.comp (Primrec.pair (Primrec.pair Primrec.fst (primrec_tlDepT.comp Primrec.fst)) Primrec.snd)).of_eq (fun _ => rfl)
  have htT : Primrec (fun p : ℕ × (ℕ × ℕ) => tTF p.1 p.2.1 p.2.2) :=
    (htAt.comp (Primrec.pair (Primrec.pair Primrec.fst (primrec_tlDepT.comp Primrec.fst)) Primrec.snd)).of_eq (fun _ => rfl)
  have hnuT : Primrec (fun p : ℕ × (ℕ × ℕ) => nuTF p.1 p.2.1 p.2.2) :=
    (hnuAt.comp (Primrec.pair (Primrec.pair Primrec.fst (primrec_tlDepT.comp Primrec.fst)) Primrec.snd)).of_eq (fun _ => rfl)
  have hhjT := primrec_cMeetingHamOnI (fP := pTF) primrec_tlD primrec_tlR primrec_tlM hpT
  have hext1 := primrec_cExtendChannelId (fCT := tTF)
    (fA := fun w => cMeetingHamOnI (tlD w) (tlR w) (tlM w) (pTF w)) primrec_tlD primrec_tlM htT hhjT
  let extHF : ℕ → ℕ → ℕ → CxCode := fun w a b =>
    cxSub (cExtendChannelId (tlD w) (tlM w) (tTF w) (cMeetingHamOnI (tlD w) (tlR w) (tlM w) (pTF w)) a b)
          (cMeetingHamOnI (tlD w) (tlR w) (tlM w) (pTF w) a b)
  have hextH : Primrec (fun p : ℕ × (ℕ × ℕ) => extHF p.1 p.2.1 p.2.2) :=
    (primrec_cxSub.comp hext1 hhjT).of_eq (fun _ => rfl)
  have happly := primrec_cApplyUCPChoi (fC := nuTF) (fA := extHF) primrec_tlNI hnuT hextH
  have hd0 := happly.comp (Primrec.pair Primrec.id (Primrec.const (0, 0)))
  have hd1 := happly.comp (Primrec.pair Primrec.id (Primrec.const (1, 1)))
  have hNJ2 := Primrec.nat_mul.comp primrec_tlNJ primrec_tlNJ
  have hlow := primrec_cForallN.comp (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.nat_mul.comp hNJ2 hNJ2))
    (primrec_cImp.comp hucpT
      (primrec_cAnd.comp
        (primrec_cLe.comp (primrec_cNeg.comp htL) (primrec_cMul.comp htM (Primrec.fst.comp hd0)))
        (primrec_cLe.comp (primrec_cNeg.comp htL) (primrec_cMul.comp htM (Primrec.fst.comp hd1)))))
  unfold tlNuAdm
  exact primrec_cAnd.comp hdensA (primrec_cAnd.comp heq14A (primrec_cAnd.comp hucpNu hlow))

private theorem primrec_tlNuMXX : Primrec (fun p : ℕ × (ℕ × ℕ) => tlNuMXX p.1 p.2.1 p.2.2) := by
  let xNF : ℕ → ℕ → ℕ → CxCode := fun w a b => cxVarAt (tlDepNu w) 0 (a * tlN2K w + b)
  let aNF : ℕ → ℕ → ℕ → CxCode := fun w a b => cxVarAt (tlDepNu w) (tlDep2 w) (a * tlNI w + b)
  let nuNF : ℕ → ℕ → ℕ → CxCode := fun w a b => cxVarAt (tlDepNu w) (tlDepA w) (a * (2 * tlNI w) + b)
  have hxN : Primrec (fun p : ℕ × (ℕ × ℕ) => xNF p.1 p.2.1 p.2.2) :=
    (primrec_cxVarAt.comp (Primrec.pair (Primrec.pair (primrec_tlDepNu.comp Primrec.fst) (Primrec.const 0))
      (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.fst.comp Primrec.snd) (primrec_tlN2K.comp Primrec.fst))
        (Primrec.snd.comp Primrec.snd)))).of_eq (fun _ => rfl)
  have haN : Primrec (fun p : ℕ × (ℕ × ℕ) => aNF p.1 p.2.1 p.2.2) :=
    (primrec_cxVarAt.comp (Primrec.pair (Primrec.pair (primrec_tlDepNu.comp Primrec.fst) (primrec_tlDep2.comp Primrec.fst))
      (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.fst.comp Primrec.snd) (primrec_tlNI.comp Primrec.fst))
        (Primrec.snd.comp Primrec.snd)))).of_eq (fun _ => rfl)
  have hnuN : Primrec (fun p : ℕ × (ℕ × ℕ) => nuNF p.1 p.2.1 p.2.2) :=
    (primrec_cxVarAt.comp (Primrec.pair (Primrec.pair (primrec_tlDepNu.comp Primrec.fst) (primrec_tlDepA.comp Primrec.fst))
      (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.fst.comp Primrec.snd)
        (Primrec.nat_mul.comp (Primrec.const 2) (primrec_tlNI.comp Primrec.fst)))
        (Primrec.snd.comp Primrec.snd)))).of_eq (fun _ => rfl)
  let xeNF : ℕ → ℕ → ℕ → CxCode := fun w => cEmbedTwoWindow (tlD w) (tlK w) (tlM w) (xNF w)
  let xeHNF : ℕ → ℕ → ℕ → CxCode := fun w a b => cxConj (xeNF w b a)
  have hxe : Primrec (fun p : ℕ × (ℕ × ℕ) => xeNF p.1 p.2.1 p.2.2) :=
    primrec_cEmbedTwoWindow (fX := xNF) primrec_tlD primrec_tlK primrec_tlM hxN
  have hxeH : Primrec (fun p : ℕ × (ℕ × ℕ) => xeHNF p.1 p.2.1 p.2.2) :=
    (primrec_cxConj.comp (hxe.comp (Primrec.pair Primrec.fst (Primrec.pair (Primrec.snd.comp Primrec.snd) (Primrec.fst.comp Primrec.snd))))).of_eq (fun _ => rfl)
  have hxeHxe := primrec_cMatMulEntry (fA := xeHNF) (fB := xeNF) primrec_tlN2I hxeH hxe
  unfold tlNuMXX
  exact primrec_cStateTensorChoi (fA := aNF) (fC := nuNF)
    (fY := fun w => cMatMulEntry (tlN2I w) (xeHNF w) (xeNF w)) primrec_tlNI haN hnuN hxeHxe

private theorem primrec_tlNuMZZ : Primrec (fun p : ℕ × (ℕ × ℕ) => tlNuMZZ p.1 p.2.1 p.2.2) := by
  let xNF : ℕ → ℕ → ℕ → CxCode := fun w a b => cxVarAt (tlDepNu w) 0 (a * tlN2K w + b)
  let pNF : ℕ → ℕ → ℕ → CxCode := fun w a b => cxVarAt (tlDepNu w) (tlDep1 w) (a * tlNr w + b)
  let aNF : ℕ → ℕ → ℕ → CxCode := fun w a b => cxVarAt (tlDepNu w) (tlDep2 w) (a * tlNI w + b)
  let nuNF : ℕ → ℕ → ℕ → CxCode := fun w a b => cxVarAt (tlDepNu w) (tlDepA w) (a * (2 * tlNI w) + b)
  have hxN : Primrec (fun p : ℕ × (ℕ × ℕ) => xNF p.1 p.2.1 p.2.2) :=
    (primrec_cxVarAt.comp (Primrec.pair (Primrec.pair (primrec_tlDepNu.comp Primrec.fst) (Primrec.const 0))
      (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.fst.comp Primrec.snd) (primrec_tlN2K.comp Primrec.fst))
        (Primrec.snd.comp Primrec.snd)))).of_eq (fun _ => rfl)
  have hpN : Primrec (fun p : ℕ × (ℕ × ℕ) => pNF p.1 p.2.1 p.2.2) :=
    (primrec_cxVarAt.comp (Primrec.pair (Primrec.pair (primrec_tlDepNu.comp Primrec.fst) (primrec_tlDep1.comp Primrec.fst))
      (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.fst.comp Primrec.snd) (primrec_tlNr.comp Primrec.fst))
        (Primrec.snd.comp Primrec.snd)))).of_eq (fun _ => rfl)
  have haN : Primrec (fun p : ℕ × (ℕ × ℕ) => aNF p.1 p.2.1 p.2.2) :=
    (primrec_cxVarAt.comp (Primrec.pair (Primrec.pair (primrec_tlDepNu.comp Primrec.fst) (primrec_tlDep2.comp Primrec.fst))
      (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.fst.comp Primrec.snd) (primrec_tlNI.comp Primrec.fst))
        (Primrec.snd.comp Primrec.snd)))).of_eq (fun _ => rfl)
  have hnuN : Primrec (fun p : ℕ × (ℕ × ℕ) => nuNF p.1 p.2.1 p.2.2) :=
    (primrec_cxVarAt.comp (Primrec.pair (Primrec.pair (primrec_tlDepNu.comp Primrec.fst) (primrec_tlDepA.comp Primrec.fst))
      (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.fst.comp Primrec.snd)
        (Primrec.nat_mul.comp (Primrec.const 2) (primrec_tlNI.comp Primrec.fst)))
        (Primrec.snd.comp Primrec.snd)))).of_eq (fun _ => rfl)
  let zNF : ℕ → ℕ → ℕ → CxCode := fun w => cTwoWindowZ (tlD w) (tlR w) (tlK w) (tlM w) (pNF w) (xNF w)
  let zHNF : ℕ → ℕ → ℕ → CxCode := fun w a b => cxConj (zNF w b a)
  have hz : Primrec (fun p : ℕ × (ℕ × ℕ) => zNF p.1 p.2.1 p.2.2) :=
    primrec_cTwoWindowZ (fP := pNF) (fX := xNF) primrec_tlD primrec_tlR primrec_tlK primrec_tlM hpN hxN
  have hzH : Primrec (fun p : ℕ × (ℕ × ℕ) => zHNF p.1 p.2.1 p.2.2) :=
    (primrec_cxConj.comp (hz.comp (Primrec.pair Primrec.fst (Primrec.pair (Primrec.snd.comp Primrec.snd) (Primrec.fst.comp Primrec.snd))))).of_eq (fun _ => rfl)
  have hzHz := primrec_cMatMulEntry (fA := zHNF) (fB := zNF) primrec_tlN2I hzH hz
  unfold tlNuMZZ
  exact primrec_cStateTensorChoi (fA := aNF) (fC := nuNF)
    (fY := fun w => cMatMulEntry (tlN2I w) (zHNF w) (zNF w)) primrec_tlNI haN hnuN hzHz

private theorem primrec_tlNuConcl : Primrec tlNuConcl := by
  let f4Q2 : ℕ → ℕ := fun w =>
    cMul (cMul (cConst (codeNatRat 4)) (cConst (tlQ w))) (cMul (cConst (codeNatRat 4)) (cConst (tlQ w)))
  let f3QpL2 : ℕ → ℕ := fun w =>
    cMul (cAdd (cMul (cConst (codeNatRat 3)) (cConst (tlQ w))) (cConst (tlL w)))
         (cAdd (cMul (cConst (codeNatRat 3)) (cConst (tlQ w))) (cConst (tlL w)))
  let f4L2 : ℕ → ℕ := fun w =>
    cMul (cMul (cConst (codeNatRat 4)) (cConst (tlL w))) (cMul (cConst (codeNatRat 4)) (cConst (tlL w)))
  let fQp3L2 : ℕ → ℕ := fun w =>
    cMul (cAdd (cConst (tlQ w)) (cMul (cConst (codeNatRat 3)) (cConst (tlL w))))
         (cAdd (cConst (tlQ w)) (cMul (cConst (codeNatRat 3)) (cConst (tlL w))))
  let fQmL2 : ℕ → ℕ := fun w =>
    cMul (cSub (cConst (tlQ w)) (cConst (tlL w))) (cSub (cConst (tlQ w)) (cConst (tlL w)))
  have htL := primrec_cConst.comp primrec_tlL
  have htQ := primrec_cConst.comp primrec_tlQ
  have ht4Q := primrec_cMul.comp (Primrec.const (cConst (codeNatRat 4))) htQ
  have ht3QpL := primrec_cAdd.comp (primrec_cMul.comp (Primrec.const (cConst (codeNatRat 3))) htQ) htL
  have ht4L := primrec_cMul.comp (Primrec.const (cConst (codeNatRat 4))) htL
  have htQp3L := primrec_cAdd.comp htQ (primrec_cMul.comp (Primrec.const (cConst (codeNatRat 3))) htL)
  have htQmL := primrec_cSub.comp htQ htL
  have hs4Q2 : Primrec f4Q2 := (primrec_cMul.comp ht4Q ht4Q).of_eq (fun _ => rfl)
  have hs3QpL2 : Primrec f3QpL2 := (primrec_cMul.comp ht3QpL ht3QpL).of_eq (fun _ => rfl)
  have hs4L2 : Primrec f4L2 := (primrec_cMul.comp ht4L ht4L).of_eq (fun _ => rfl)
  have hsQp3L2 : Primrec fQp3L2 := (primrec_cMul.comp htQp3L htQp3L).of_eq (fun _ => rfl)
  have hsQmL2 : Primrec fQmL2 := (primrec_cMul.comp htQmL htQmL).of_eq (fun _ => rfl)
  have hc1 := primrec_cPosDef2x2 (fM := fun w => cScaledSubDiag (f4Q2 w) (f3QpL2 w) (tlNuMXX w))
    (primrec_cScaledSubDiag (fs1 := f4Q2) (fs2 := f3QpL2) (fM := tlNuMXX) hs4Q2 hs3QpL2 primrec_tlNuMXX)
  have hc2 := primrec_cPosDef2x2 (fM := fun w => cDiagSubScaled (fQp3L2 w) (f4L2 w) (tlNuMXX w))
    (primrec_cDiagSubScaled (fs2 := fQp3L2) (fs1 := f4L2) (fM := tlNuMXX) hsQp3L2 hs4L2 primrec_tlNuMXX)
  have hc3 := primrec_cPosDef2x2 (fM := fun w => cDiagSubScaled (fQmL2 w) (cConst (codeNatRat 64)) (tlNuMZZ w))
    (primrec_cDiagSubScaled (fs2 := fQmL2) (fs1 := fun _ => cConst (codeNatRat 64)) (fM := tlNuMZZ)
      hsQmL2 (Primrec.const (cConst (codeNatRat 64))) primrec_tlNuMZZ)
  unfold tlNuConcl
  exact primrec_cAnd.comp hc1 (primrec_cAnd.comp hc2 hc3)

private theorem primrec_tlNuBranch : Primrec tlNuBranch := by
  have h2NI := Primrec.nat_mul.comp (Primrec.const 2) primrec_tlNI
  unfold tlNuBranch
  exact primrec_cForallN.comp (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.nat_mul.comp primrec_tlNI primrec_tlNI))
    (primrec_cForallN.comp (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.nat_mul.comp h2NI h2NI))
      (primrec_cImp.comp primrec_tlNuAdm primrec_tlNuConcl))

private def encodeTLPacked (p : ℕ × List ℕ) : Option (ℕ × ℕ) :=
  let w := p.1
  if decide (2 ≤ tlD w) && decide (1 ≤ tlR w) && decide (tlR w < tlM w) && decide (tlK w ≤ tlM w) &&
     isPosRatCodeBool (tlL w) && isPosRatCodeBool (tlQ w) && isPosLtRatCodeBool (tlL w) (tlQ w) then
    let pHerm := cIsHermitian (tlNr w) (fun a b => cxVarAt (tlDep2 w) (tlDep1 w) (a * tlNr w + b))
    let body := cExistsN (tlDep1 w)
      (cForallN (2 * (tlNr w * tlNr w))
        (cImp (cAnd (cInBoxTable (tlNr w) (tlDep2 w) (tlDep1 w) p.2) pHerm)
          (cAnd (tlEtaBranch w) (tlNuBranch w))))
    some (tlM w, body)
  else none

private theorem primrec_encodeTLPacked : Primrec encodeTLPacked := by
  have hw : Primrec (fun p : ℕ × List ℕ => p.1) := Primrec.fst
  have hguard : PrimrecPred (fun p : ℕ × List ℕ =>
      (decide (2 ≤ tlD p.1) && decide (1 ≤ tlR p.1) && decide (tlR p.1 < tlM p.1) && decide (tlK p.1 ≤ tlM p.1) &&
       isPosRatCodeBool (tlL p.1) && isPosRatCodeBool (tlQ p.1) && isPosLtRatCodeBool (tlL p.1) (tlQ p.1)) = true) :=
    Primrec.eq.comp
      (Primrec.and.comp
        (Primrec.and.comp
          (Primrec.and.comp
            (Primrec.and.comp
              (Primrec.and.comp
                (Primrec.and.comp
                  (Primrec.nat_le.comp (Primrec.const 2) (primrec_tlD.comp hw)).decide
                  (Primrec.nat_le.comp (Primrec.const 1) (primrec_tlR.comp hw)).decide)
                (Primrec.nat_lt.comp (primrec_tlR.comp hw) (primrec_tlM.comp hw)).decide)
              (Primrec.nat_le.comp (primrec_tlK.comp hw) (primrec_tlM.comp hw)).decide)
            (primrec_isPosRatCodeBool.comp (primrec_tlL.comp hw)))
          (primrec_isPosRatCodeBool.comp (primrec_tlQ.comp hw)))
        (primrec_isPosLtRatCodeBool.comp (primrec_tlL.comp hw) (primrec_tlQ.comp hw)))
      (Primrec.const true)
  have hpM : Primrec (fun p : (ℕ × List ℕ) × (ℕ × ℕ) => cxVarAt (tlDep2 p.1.1) (tlDep1 p.1.1) (p.2.1 * tlNr p.1.1 + p.2.2)) :=
    (primrec_cxVarAt.comp (Primrec.pair (Primrec.pair (primrec_tlDep2.comp (Primrec.fst.comp Primrec.fst))
      (primrec_tlDep1.comp (Primrec.fst.comp Primrec.fst)))
      (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.fst.comp Primrec.snd) (primrec_tlNr.comp (Primrec.fst.comp Primrec.fst)))
        (Primrec.snd.comp Primrec.snd)))).of_eq (fun _ => rfl)
  have hpHerm := primrec_cIsHermitian
    (fM := fun (p : ℕ × List ℕ) a b => cxVarAt (tlDep2 p.1) (tlDep1 p.1) (a * tlNr p.1 + b))
    (primrec_tlNr.comp hw) hpM
  have hbox := primrec_cInBoxTable (primrec_tlNr.comp hw) (primrec_tlDep2.comp hw) (primrec_tlDep1.comp hw) Primrec.snd
  have h2Nr2 := Primrec.nat_mul.comp (Primrec.const 2) (Primrec.nat_mul.comp (primrec_tlNr.comp hw) (primrec_tlNr.comp hw))
  have hbody := primrec_cExistsN.comp (primrec_tlDep1.comp hw)
    (primrec_cForallN.comp h2Nr2
      (primrec_cImp.comp (primrec_cAnd.comp hbox hpHerm)
        (primrec_cAnd.comp (primrec_tlEtaBranch.comp hw) (primrec_tlNuBranch.comp hw))))
  exact (Primrec.ite hguard (Primrec.option_some.comp (Primrec.pair (primrec_tlM.comp hw) hbody))
    (Primrec.const none)).of_eq (fun _ => rfl)

private def packTLInp (x : (((((ℕ × ℕ) × List ℕ) × ℕ) × ℕ) × ℕ)) : ℕ × List ℕ :=
  (Nat.pair (Nat.pair (Nat.pair x.1.1.1.1.1 x.1.1.1.1.2) (Nat.pair x.1.1.2 x.1.2)) x.2, x.1.1.1.2)

private theorem primrec_packTLInp : Primrec packTLInp := by
  let Inp := (((((ℕ × ℕ) × List ℕ) × ℕ) × ℕ) × ℕ)
  have h1 : Primrec (fun x : Inp => x.1.1) := Primrec.fst.comp Primrec.fst
  have h11 : Primrec (fun x : Inp => x.1.1.1) := Primrec.fst.comp h1
  have h111 : Primrec (fun x : Inp => x.1.1.1.1) := Primrec.fst.comp h11
  have hd : Primrec (fun x : Inp => x.1.1.1.1.1) := Primrec.fst.comp h111
  have hr : Primrec (fun x : Inp => x.1.1.1.1.2) := Primrec.snd.comp h111
  have hbox : Primrec (fun x : Inp => x.1.1.1.2) := Primrec.snd.comp h11
  have hl : Primrec (fun x : Inp => x.1.1.2) := Primrec.snd.comp h1
  have hq : Primrec (fun x : Inp => x.1.2) := Primrec.snd.comp Primrec.fst
  have ht : Primrec (fun x : Inp => x.2) := Primrec.snd
  exact (Primrec.pair
    (Primrec₂.natPair.comp (Primrec₂.natPair.comp (Primrec₂.natPair.comp hd hr) (Primrec₂.natPair.comp hl hq)) ht)
    hbox).of_eq (fun _ => rfl)

private theorem encodeTLPacked_packTLInp (x : (((((ℕ × ℕ) × List ℕ) × ℕ) × ℕ) × ℕ)) :
    encodeTLPacked (packTLInp x) = encodeThresholdLowerCode x := by
  have hD : tlD (packTLInp x).1 = x.1.1.1.1.1 := by simp [packTLInp, tlD]
  have hR : tlR (packTLInp x).1 = x.1.1.1.1.2 := by simp [packTLInp, tlR]
  have hL : tlL (packTLInp x).1 = x.1.1.2 := by simp [packTLInp, tlL]
  have hQ : tlQ (packTLInp x).1 = x.1.2 := by simp [packTLInp, tlQ]
  have hK : tlK (packTLInp x).1 = (Nat.unpair x.2).1 := by simp [packTLInp, tlK]
  have hM : tlM (packTLInp x).1 = (Nat.unpair x.2).2 := by simp [packTLInp, tlM]
  unfold encodeTLPacked encodeThresholdLowerCode encodeThresholdLowerBody
    tlEtaBranch tlNuBranch tlNuAdm tlNuConcl tlNuMXX tlNuMZZ tlDepT tlDepNu tlDepA tlDepEta tlDep2 tlDep1
    tlN2K tlN2I tlNK tlNJ tlNI tlNr
  simp only [hD, hR, hL, hQ, hK, hM]
  rfl

/-- **Genuine Turing computability (`Primrec`, hence `Computable`) of `encodeThresholdLowerCode`!** -/
theorem primrec_encodeThresholdLowerCode : Primrec encodeThresholdLowerCode :=
  (primrec_encodeTLPacked.comp primrec_packTLInp).of_eq encodeTLPacked_packTLInp

end UniqueGroundState1DSpectralGap
