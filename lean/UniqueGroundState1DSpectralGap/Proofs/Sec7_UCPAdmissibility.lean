-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import UniqueGroundState1DSpectralGap.Defs.CitedInputs
public import UniqueGroundState1DSpectralGap.Proofs.Eq14_Compactness
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
public import Mathlib.Analysis.Complex.Polynomial.Basic

@[expose] public section

namespace UniqueGroundState1DSpectralGap

open scoped BigOperators Matrix ComplexOrder
open Filter Topology

/-! ## Section 7: Finite-dimensional UCP/Choi admissibility, diagonal compactness, purity & 2-column soundness

Pure-Mathlib formalization of the Section 7 operator-algebraic and linear-algebraic machinery,
targeting the shared finite-dimensional Choi/UCP/admissibility definitions in `Defs.CitedInputs`:
1. Finite-dimensional UCP channels via `ChoiMatrix`, `IsUCPChoi`, `applyUCPChoi`, `krausChoi`,
   Choi–Kraus equivalence `exists_kraus_of_isUCPChoi`, entry bound `≤ 1`, compactness, and
   identity extension `extendChannelId`.
2. Finite-ring two-eigenvector admissibility (`AdmissibleNu` and `ring_two_eigenvector_admissible`)
   via the twisted ring translation `twistedShiftUnitary`, joint eigenvectors of `H_{n,g}` and `T_g`,
   and `m` disjoint periodic translates of the window `I = [-2m, 2m]` away from the twist.
3. Diagonal weak-* compactness of admissible UCP Choi maps (`nu_limit_diagonals_groundState`),
   proving both diagonal limit states satisfy `IsGroundState` via spectral unitary and 2-Kraus
   variations, plus purely algebraic purity/polarization (`pure_dominated_state_eq`,
   `pure_ucp_polarization`, `pure_product_factorization`).
4. Finite 2-column linear algebra for Section 7 soundness (`exists_unit_ker_fin2`,
   `rayleigh_bounds_of_posDef_fin2`, `two_column_soundness_contradiction`). -/

private theorem posSemidef_sum {α η : Type*} [Fintype α] [DecidableEq α]
    {s : Finset η} {f : η → Matrix α α ℂ} (hf : ∀ i ∈ s, (f i).PosSemidef) :
    (∑ i ∈ s, f i).PosSemidef := by
  classical
  induction s using Finset.induction with
  | empty => simpa using (Matrix.PosSemidef.zero : (0 : Matrix α α ℂ).PosSemidef)
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

/-! ### Part 1: Finite-dimensional UCP / Choi representation & identity extension -/

theorem isUCPChoi_iff_applyUCPChoi_one {ι κ : Type} [Fintype ι] [DecidableEq ι] [DecidableEq κ]
    (C : ChoiMatrix ι κ) :
    IsUCPChoi C ↔ C.PosSemidef ∧ applyUCPChoi C 1 = 1 := by
  unfold IsUCPChoi applyUCPChoi
  constructor
  · rintro ⟨hpsd, htr⟩
    refine ⟨hpsd, ?_⟩
    ext a b
    rw [Matrix.one_apply, ← htr a b]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [Ne.symm hji]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · rintro ⟨hpsd, h1⟩
    refine ⟨hpsd, fun a b => ?_⟩
    have hab := congrFun (congrFun h1 a) b
    rw [Matrix.one_apply] at hab
    rw [← hab]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [Ne.symm hji]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem

theorem applyUCPChoi_add {ι κ : Type} [Fintype ι]
    (C : ChoiMatrix ι κ) (A B : Matrix ι ι ℂ) :
    applyUCPChoi C (A + B) = applyUCPChoi C A + applyUCPChoi C B := by
  ext a b
  simp only [applyUCPChoi, Matrix.add_apply, mul_add, Finset.sum_add_distrib]

theorem applyUCPChoi_sub {ι κ : Type} [Fintype ι]
    (C : ChoiMatrix ι κ) (A B : Matrix ι ι ℂ) :
    applyUCPChoi C (A - B) = applyUCPChoi C A - applyUCPChoi C B := by
  ext a b
  simp only [applyUCPChoi, Matrix.sub_apply, mul_sub, Finset.sum_sub_distrib]

theorem applyUCPChoi_smul {ι κ : Type} [Fintype ι]
    (C : ChoiMatrix ι κ) (c : ℂ) (A : Matrix ι ι ℂ) :
    applyUCPChoi C (c • A) = c • applyUCPChoi C A := by
  ext a b
  simp only [applyUCPChoi, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by ring))

theorem applyUCPChoi_sum {ι κ : Type} {η : Type*} [Fintype ι]
    (C : ChoiMatrix ι κ) (s : Finset η) (f : η → Matrix ι ι ℂ) :
    applyUCPChoi C (∑ k ∈ s, f k) = ∑ k ∈ s, applyUCPChoi C (f k) := by
  classical
  induction s using Finset.induction with
  | empty =>
    ext a b; simp [applyUCPChoi]
  | insert k s hk ih =>
    rw [Finset.sum_insert hk, Finset.sum_insert hk, applyUCPChoi_add, ih]

theorem applyUCPChoi_one {ι κ : Type} [Fintype ι] [DecidableEq ι] [DecidableEq κ]
    {C : ChoiMatrix ι κ} (hC : IsUCPChoi C) :
    applyUCPChoi C 1 = 1 :=
  ((isUCPChoi_iff_applyUCPChoi_one C).mp hC).2

theorem applyUCPChoi_conjTranspose {ι κ : Type} [Fintype ι]
    {C : ChoiMatrix ι κ} (hC : C.IsHermitian) (A : Matrix ι ι ℂ) :
    (applyUCPChoi C A)ᴴ = applyUCPChoi C Aᴴ := by
  ext a b
  rw [Matrix.conjTranspose_apply]
  unfold applyUCPChoi
  rw [star_sum]
  simp_rw [star_sum, star_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  have hCe := congrFun (congrFun hC.eq (a, i)) (b, j)
  simp only [Matrix.conjTranspose_apply] at hCe
  rw [hCe, Matrix.conjTranspose_apply, mul_comm]

theorem applyUCPChoi_hermitian {ι κ : Type} [Fintype ι]
    {C : ChoiMatrix ι κ} (hC : C.IsHermitian)
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    (applyUCPChoi C A).IsHermitian := by
  rw [Matrix.IsHermitian, applyUCPChoi_conjTranspose hC, hA.eq]

/-- Choi matrix of a finite Kraus family `K : η → Matrix ι κ ℂ` representing
`A ↦ ∑ k, (K k)ᴴ * A * K k`, matching `Defs.CitedInputs`'s `(output, input)` tuple order. -/
def krausChoi {ι κ : Type} {η : Type*} [Fintype η] (K : η → Matrix ι κ ℂ) :
    ChoiMatrix ι κ :=
  fun p q => ∑ k : η, star (K k p.2 p.1) * K k q.2 q.1

theorem applyUCPChoi_krausChoi {ι κ : Type} {η : Type*} [Fintype ι] [Fintype η]
    (K : η → Matrix ι κ ℂ) (A : Matrix ι ι ℂ) :
    applyUCPChoi (krausChoi K) A = ∑ k : η, (K k)ᴴ * A * K k := by
  ext a b
  simp only [applyUCPChoi, krausChoi, Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Finset.sum_mul, Finset.mul_sum]
  conv_lhs =>
    arg 2; ext i
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun i _ => by ring))

theorem krausChoi_posSemidef {ι κ : Type} {η : Type*} [Fintype ι] [Fintype κ] [Fintype η]
    (K : η → Matrix ι κ ℂ) :
    (krausChoi K).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun w => ?_⟩
  · ext p q
    simp only [Matrix.conjTranspose_apply, krausChoi, star_sum, star_mul, star_star]
  · have hexp : star w ⬝ᵥ (krausChoi K *ᵥ w) =
        ∑ k : η, star (∑ p : κ × ι, K k p.2 p.1 * w p) * (∑ q : κ × ι, K k q.2 q.1 * w q) := by
      simp only [dotProduct, Matrix.mulVec, krausChoi, Pi.star_apply, Finset.sum_mul, Finset.mul_sum,
        Complex.star_def]
      conv_lhs =>
        arg 2; ext p
        rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      simp only [map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun p _ => Finset.sum_congr rfl (fun q _ => by ring))
    rw [hexp]
    have hreal : (∑ k : η, star (∑ p : κ × ι, K k p.2 p.1 * w p) * (∑ q : κ × ι, K k q.2 q.1 * w q)) =
        ((∑ k : η, ‖∑ q : κ × ι, K k q.2 q.1 * w q‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [Complex.star_def, Complex.conj_mul']; norm_cast
    rw [hreal, Complex.le_def]
    simp only [Complex.ofReal_re, Complex.ofReal_im]
    exact ⟨Finset.sum_nonneg (fun _ _ => sq_nonneg _), rfl⟩

theorem krausChoi_isUCPChoi {ι κ : Type} {η : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] [Fintype η]
    (K : η → Matrix ι κ ℂ) (hunital : ∑ k : η, (K k)ᴴ * K k = 1) :
    IsUCPChoi (krausChoi K) := by
  rw [isUCPChoi_iff_applyUCPChoi_one]
  refine ⟨krausChoi_posSemidef K, ?_⟩
  rw [applyUCPChoi_krausChoi]
  simpa [Matrix.mul_one] using hunital

/-- Spectral Kraus decomposition of any PSD Choi matrix `C`:
there exists a finite Kraus family `K : (κ × ι) → Matrix ι κ ℂ` with `krausChoi K = C`. -/
theorem exists_kraus_of_posSemidef {ι κ : Type} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ]
    {C : ChoiMatrix ι κ} (hC : C.PosSemidef) :
    ∃ K : (κ × ι) → Matrix ι κ ℂ,
      krausChoi K = C ∧ ∀ A : Matrix ι ι ℂ, applyUCPChoi C A = ∑ r, (K r)ᴴ * A * K r := by
  let hH := hC.isHermitian
  let U : Matrix (κ × ι) (κ × ι) ℂ := (hH.eigenvectorUnitary : Matrix (κ × ι) (κ × ι) ℂ)
  let K : (κ × ι) → Matrix ι κ ℂ := fun r i a =>
    ((Real.sqrt (hH.eigenvalues r) : ℝ) : ℂ) * star (U (a, i) r)
  have hK_eq : krausChoi K = C := by
    have hst : C = U * Matrix.diagonal (fun r => ((hH.eigenvalues r : ℝ) : ℂ)) * Uᴴ := by
      simpa [U, Unitary.conjStarAlgAut_apply, Function.comp_def, Matrix.star_eq_conjTranspose]
        using hH.spectral_theorem
    ext p q
    rcases p with ⟨a, i⟩
    rcases q with ⟨b, j⟩
    rw [hst]
    simp only [krausChoi, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply,
      K, star_mul, star_star, Complex.star_def, Complex.conj_ofReal, starRingEnd_self_apply]
    conv_rhs =>
      arg 2; ext r'
      rw [Finset.sum_mul]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun r _ => ?_)
    have hnn : 0 ≤ hH.eigenvalues r := hC.eigenvalues_nonneg r
    have hsq : ((Real.sqrt (hH.eigenvalues r) : ℝ) : ℂ) * ((Real.sqrt (hH.eigenvalues r) : ℝ) : ℂ) =
        ((hH.eigenvalues r : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hnn]
    rw [Finset.sum_eq_single r]
    · simp only [↓reduceIte]
      calc U (a, i) r * ((Real.sqrt (hH.eigenvalues r) : ℝ) : ℂ) *
              (((Real.sqrt (hH.eigenvalues r) : ℝ) : ℂ) * (starRingEnd ℂ) (U (b, j) r))
          = (((Real.sqrt (hH.eigenvalues r) : ℝ) : ℂ) * ((Real.sqrt (hH.eigenvalues r) : ℝ) : ℂ)) *
              (U (a, i) r * (starRingEnd ℂ) (U (b, j) r)) := by ring
        _ = U (a, i) r * ((hH.eigenvalues r : ℝ) : ℂ) * (starRingEnd ℂ) (U (b, j) r) := by rw [hsq]; ring
    · intro r' _ hr'; simp [hr'.symm]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  refine ⟨K, hK_eq, fun A => ?_⟩
  rw [← hK_eq, applyUCPChoi_krausChoi]

/-- Full Choi–Kraus equivalence for UCP channels: every `IsUCPChoi C` admits a finite Kraus
family `K` with `∑ r, (K r)ᴴ * K r = 1` and `applyUCPChoi C A = ∑ r, (K r)ᴴ * A * K r`. -/
theorem exists_kraus_of_isUCPChoi {ι κ : Type} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ]
    {C : ChoiMatrix ι κ} (hC : IsUCPChoi C) :
    ∃ K : (κ × ι) → Matrix ι κ ℂ,
      krausChoi K = C ∧
      (∑ r, (K r)ᴴ * K r = 1) ∧
      ∀ A : Matrix ι ι ℂ, applyUCPChoi C A = ∑ r, (K r)ᴴ * A * K r := by
  obtain ⟨K, hK_eq, hK_app⟩ := exists_kraus_of_posSemidef hC.1
  refine ⟨K, hK_eq, ?_, hK_app⟩
  have h1 := hK_app 1
  rw [applyUCPChoi_one hC] at h1
  simpa [Matrix.mul_one] using h1.symm

/-- Positivity of `applyUCPChoi C` when `C` is PSD: maps PSD matrices to PSD matrices. -/
theorem applyUCPChoi_posSemidef {ι κ : Type} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ]
    {C : ChoiMatrix ι κ} (hC : C.PosSemidef)
    {A : Matrix ι ι ℂ} (hA : A.PosSemidef) :
    (applyUCPChoi C A).PosSemidef := by
  obtain ⟨K, _, hK_app⟩ := exists_kraus_of_posSemidef hC
  rw [hK_app]
  refine posSemidef_sum (fun r _ => ?_)
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun w => ?_⟩
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, hA.isHermitian.eq, Matrix.mul_assoc]
  · have hdot : star w ⬝ᵥ (((K r)ᴴ * A * K r) *ᵥ w) =
        star (K r *ᵥ w) ⬝ᵥ (A *ᵥ (K r *ᵥ w)) := by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        ← Matrix.star_mulVec]
    rw [hdot]
    exact (Matrix.posSemidef_iff_dotProduct_mulVec.mp hA).2 (K r *ᵥ w)

/-- Every entry of a UCP Choi matrix has complex norm at most `1`. -/
theorem ucpChoi_entry_norm_le_one {ι κ : Type} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ]
    {C : ChoiMatrix ι κ} (hC : IsUCPChoi C) (p q : κ × ι) :
    ‖C p q‖ ≤ 1 := by
  have hdiag_nn : ∀ r : κ × ι, 0 ≤ (C r r).re ∧ (C r r).im = 0 := by
    intro r
    have hpsd := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hC.1).2 (Pi.single r (1 : ℂ))
    have hdot : star (Pi.single r (1 : ℂ)) ⬝ᵥ (C *ᵥ Pi.single r (1 : ℂ)) = C r r := by
      simp [dotProduct, Matrix.mulVec, Pi.single_apply]
    rw [hdot, Complex.le_def] at hpsd
    exact ⟨hpsd.1, hpsd.2.symm⟩
  have hdiag_le1 : ∀ r : κ × ι, (C r r).re ≤ 1 := by
    intro r
    have hsum : ∑ i : ι, C (r.1, i) (r.1, i) = 1 := by
      simpa using hC.2 r.1 r.1
    have hre := congrArg Complex.re hsum
    rw [Complex.re_sum, Complex.one_re] at hre
    have hle := Finset.single_le_sum (fun i _ => (hdiag_nn (r.1, i)).1) (Finset.mem_univ r.2)
    linarith
  -- 2×2 PSD Cauchy–Schwarz: `‖C p q‖^2 ≤ (C p p).re * (C q q).re ≤ 1`.
  have hcs : ‖C p q‖ ^ 2 ≤ (C p p).re * (C q q).re := by
    by_cases hpq : p = q
    · subst hpq
      have hre : ‖C p p‖ = (C p p).re := by
        rw [Complex.norm_def, Complex.normSq_apply, (hdiag_nn p).2, mul_zero, add_zero, ← sq,
          Real.sqrt_sq (hdiag_nn p).1]
      rw [hre, sq]
    · by_cases hzero : C p q = 0
      · rw [hzero, norm_zero, sq, zero_mul]
        exact mul_nonneg (hdiag_nn p).1 (hdiag_nn q).1
      · let θ : ℂ := star (C p q) / ((‖C p q‖ : ℝ) : ℂ)
        have hθ_norm : ‖θ‖ = 1 := by
          dsimp only [θ]
          rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (norm_pos_iff.mpr hzero),
            Complex.star_def, RCLike.norm_conj]
          exact div_self (ne_of_gt (norm_pos_iff.mpr hzero))
        have hθ_mul : C p q * θ = ((‖C p q‖ : ℝ) : ℂ) := by
          dsimp only [θ]
          rw [mul_div_assoc', Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow,
            ← Complex.ofReal_div, sq, mul_div_cancel_right₀ _ (ne_of_gt (norm_pos_iff.mpr hzero))]
        have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * (C p p).re - 2 * t * ‖C p q‖ + (C q q).re := by
          intro t
          let w : (κ × ι) → ℂ := (t : ℂ) • Pi.single p 1 - θ • Pi.single q 1
          have hpsd := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hC.1).2 w
          have hre := (Complex.le_def.mp hpsd).1
          have hCqp : C q p = star (C p q) := by
            have hE := congrFun (congrFun hC.1.isHermitian.eq p) q
            simp only [Matrix.conjTranspose_apply] at hE
            have hE' := congrArg star hE
            simpa using hE'
          have hdot : star w ⬝ᵥ (C *ᵥ w) =
              ((t ^ 2 : ℝ) : ℂ) * C p p - ((2 * t * ‖C p q‖ : ℝ) : ℂ) + C q q := by
            dsimp only [w]
            simp only [Matrix.mulVec_sub, Matrix.mulVec_smul, star_sub, star_smul,
              sub_dotProduct, smul_dotProduct, dotProduct_sub, dotProduct_smul, smul_eq_mul,
              Complex.star_def, Complex.conj_ofReal]
            have hpp : star (Pi.single p (1 : ℂ)) ⬝ᵥ (C *ᵥ Pi.single p 1) = C p p := by
              simp [dotProduct, Matrix.mulVec, Pi.single_apply]
            have hqq : star (Pi.single q (1 : ℂ)) ⬝ᵥ (C *ᵥ Pi.single q 1) = C q q := by
              simp [dotProduct, Matrix.mulVec, Pi.single_apply]
            have hpq' : star (Pi.single p (1 : ℂ)) ⬝ᵥ (C *ᵥ Pi.single q 1) = C p q := by
              simp [dotProduct, Matrix.mulVec, Pi.single_apply]
            have hqp' : star (Pi.single q (1 : ℂ)) ⬝ᵥ (C *ᵥ Pi.single p 1) = C q p := by
              simp [dotProduct, Matrix.mulVec, Pi.single_apply]
            have hstar_θ : (starRingEnd ℂ) θ * C q p = ((‖C p q‖ : ℝ) : ℂ) := by
              have h := congrArg star hθ_mul
              rw [star_mul, Complex.star_def, Complex.conj_ofReal] at h
              rw [hCqp, Complex.star_def]
              simpa [Complex.star_def, mul_comm] using h
            have hθ2 : (starRingEnd ℂ) θ * θ = 1 := by
              rw [Complex.conj_mul', ← Complex.ofReal_pow, hθ_norm]; simp
            rw [hpp, hqq, hpq', hqp']
            calc (t : ℂ) * ((t : ℂ) * C p p - (starRingEnd ℂ) θ * C q p) -
                  θ * ((t : ℂ) * C p q - (starRingEnd ℂ) θ * C q q)
                = ((t : ℂ) ^ 2) * C p p - (t : ℂ) * ((starRingEnd ℂ) θ * C q p) -
                  (t : ℂ) * (C p q * θ) + ((starRingEnd ℂ) θ * θ) * C q q := by ring
              _ = ((t ^ 2 : ℝ) : ℂ) * C p p - ((2 * t * ‖C p q‖ : ℝ) : ℂ) + C q q := by
                  rw [hstar_θ, hθ_mul, hθ2]; push_cast; ring
          rw [hdot] at hre
          simp only [Complex.zero_re, Complex.add_re, Complex.sub_re, Complex.mul_re,
            Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hre
          linarith
        by_cases hp0 : (C p p).re = 0
        · have h2 := hquad ((C q q).re / (2 * ‖C p q‖) + 1)
          rw [hp0, mul_zero, zero_sub] at h2
          have hpos : 0 < 2 * ‖C p q‖ := by linarith [norm_pos_iff.mpr hzero]
          have hcancel : 2 * ((C q q).re / (2 * ‖C p q‖) + 1) * ‖C p q‖ = (C q q).re + 2 * ‖C p q‖ := by
            field_simp [ne_of_gt hpos]
          linarith
        · have hp_pos : 0 < (C p p).re := lt_of_le_of_ne (hdiag_nn p).1 (Ne.symm hp0)
          have hmin := hquad (‖C p q‖ / (C p p).re)
          have hsimp : (‖C p q‖ / (C p p).re) ^ 2 * (C p p).re -
              2 * (‖C p q‖ / (C p p).re) * ‖C p q‖ + (C q q).re =
              ((C p p).re * (C q q).re - ‖C p q‖ ^ 2) / (C p p).re := by
            field_simp [ne_of_gt hp_pos]; ring
          rw [hsimp, div_nonneg_iff] at hmin
          rcases hmin with ⟨hnum, _⟩ | ⟨_, hden⟩
          · linarith
          · linarith
  have hmul_le1 : (C p p).re * (C q q).re ≤ 1 := by
    calc (C p p).re * (C q q).re ≤ 1 * 1 :=
          mul_le_mul (hdiag_le1 p) (hdiag_le1 q) (hdiag_nn q).1 zero_le_one
      _ = 1 := one_mul 1
  nlinarith [norm_nonneg (C p q)]

/-- Compactness of the set of UCP Choi matrices of fixed finite dimensions (on the unwrapped
function space `(κ × ι) → (κ × ι) → ℂ`). -/
theorem isCompact_isUCPChoi_fun (ι κ : Type) [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] :
    IsCompact { C : (κ × ι) → (κ × ι) → ℂ | IsUCPChoi (Matrix.of C) } := by
  have hsub : { C : (κ × ι) → (κ × ι) → ℂ | IsUCPChoi (Matrix.of C) } ⊆
      Metric.closedBall (0 : (κ × ι) → (κ × ι) → ℂ) 1 := by
    intro C hC
    rw [Metric.mem_closedBall, dist_zero_right]
    rw [pi_norm_le_iff_of_nonneg zero_le_one]
    intro p
    rw [pi_norm_le_iff_of_nonneg zero_le_one]
    intro q
    exact ucpChoi_entry_norm_le_one hC p q
  have hclosed : IsClosed { C : (κ × ι) → (κ × ι) → ℂ | IsUCPChoi (Matrix.of C) } := by
    have h1 : IsClosed { C : (κ × ι) → (κ × ι) → ℂ | (Matrix.of C).PosSemidef } := by
      have heq : { C : (κ × ι) → (κ × ι) → ℂ | (Matrix.of C).PosSemidef } =
          (⋂ p : κ × ι, ⋂ q : κ × ι, { C : (κ × ι) → (κ × ι) → ℂ | star (C q p) = C p q }) ∩
          (⋂ w : (κ × ι) → ℂ, { C : (κ × ι) → (κ × ι) → ℂ |
            0 ≤ (star w ⬝ᵥ ((Matrix.of C) *ᵥ w)).re ∧ (star w ⬝ᵥ ((Matrix.of C) *ᵥ w)).im = 0 }) := by
        ext C
        simp only [Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter,
          Matrix.posSemidef_iff_dotProduct_mulVec, Complex.le_def, Complex.zero_re, Complex.zero_im]
        constructor
        · rintro ⟨hH, hpos⟩
          refine ⟨fun p q => ?_, fun w => ⟨(hpos w).1, (hpos w).2.symm⟩⟩
          have hE := congrFun (congrFun hH.eq p) q
          simpa [Matrix.conjTranspose_apply] using hE
        · rintro ⟨hH, hpos⟩
          refine ⟨?_, fun w => ⟨(hpos w).1, (hpos w).2.symm⟩⟩
          ext p q; simpa [Matrix.conjTranspose_apply] using hH p q
      rw [heq]
      refine IsClosed.inter ?_ ?_
      · refine isClosed_iInter (fun p => isClosed_iInter (fun q => ?_))
        exact isClosed_eq
          (continuous_star.comp ((continuous_apply p).comp (continuous_apply q)))
          ((continuous_apply q).comp (continuous_apply p))
      · refine isClosed_iInter (fun w => ?_)
        have hcont : Continuous (fun C : (κ × ι) → (κ × ι) → ℂ => star w ⬝ᵥ ((Matrix.of C) *ᵥ w)) := by
          simp only [dotProduct, Matrix.mulVec, Matrix.of_apply]
          refine continuous_finset_sum _ (fun p _ => continuous_const.mul
            (continuous_finset_sum _ (fun q _ =>
              (show Continuous (fun C : (κ × ι) → (κ × ι) → ℂ => C p q) from
                (continuous_apply q).comp (continuous_apply p)).mul continuous_const)))
        exact (isClosed_le continuous_const (Complex.continuous_re.comp hcont)).inter
          (isClosed_eq (Complex.continuous_im.comp hcont) continuous_const)
    have h2 : IsClosed { C : (κ × ι) → (κ × ι) → ℂ |
        ∀ a b : κ, ∑ i : ι, C (a, i) (b, i) = if a = b then 1 else 0 } := by
      have heq : { C : (κ × ι) → (κ × ι) → ℂ |
          ∀ a b : κ, ∑ i : ι, C (a, i) (b, i) = if a = b then 1 else 0 } =
          ⋂ a : κ, ⋂ b : κ, { C : (κ × ι) → (κ × ι) → ℂ |
            ∑ i : ι, C (a, i) (b, i) = if a = b then 1 else 0 } := by
        ext C; simp
      rw [heq]
      refine isClosed_iInter (fun a => isClosed_iInter (fun b => ?_))
      refine isClosed_eq ?_ continuous_const
      refine continuous_finset_sum _ (fun i _ => (continuous_apply (b, i)).comp (continuous_apply (a, i)))
    exact h1.inter h2
  exact (isCompact_closedBall (0 : (κ × ι) → (κ × ι) → ℂ) 1).of_isClosed_subset hclosed hsub

theorem extendChannelId_add {d m : ℕ}
    (T : ChoiMatrix (Fin (2 * m + 1) → Fin d) (Fin (2 * m + 1) → Fin d))
    (A B : LocalObs d (m + (2 * m + 1) + m)) :
    extendChannelId T (A + B) = extendChannelId T A + extendChannelId T B := by
  ext σ τ
  simp only [extendChannelId, Matrix.add_apply, mul_add, Finset.sum_add_distrib]

theorem extendChannelId_sub {d m : ℕ}
    (T : ChoiMatrix (Fin (2 * m + 1) → Fin d) (Fin (2 * m + 1) → Fin d))
    (A B : LocalObs d (m + (2 * m + 1) + m)) :
    extendChannelId T (A - B) = extendChannelId T A - extendChannelId T B := by
  ext σ τ
  simp only [extendChannelId, Matrix.sub_apply, mul_sub, Finset.sum_sub_distrib]

theorem extendChannelId_smul {d m : ℕ}
    (T : ChoiMatrix (Fin (2 * m + 1) → Fin d) (Fin (2 * m + 1) → Fin d))
    (c : ℂ) (A : LocalObs d (m + (2 * m + 1) + m)) :
    extendChannelId T (c • A) = c • extendChannelId T A := by
  ext σ τ
  simp only [extendChannelId, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => by ring))

theorem extendChannelId_sum {d m : ℕ} {η : Type*}
    (T : ChoiMatrix (Fin (2 * m + 1) → Fin d) (Fin (2 * m + 1) → Fin d))
    (s : Finset η) (f : η → LocalObs d (m + (2 * m + 1) + m)) :
    extendChannelId T (∑ k ∈ s, f k) = ∑ k ∈ s, extendChannelId T (f k) := by
  classical
  induction s using Finset.induction with
  | empty => ext σ τ; simp [extendChannelId]
  | insert k s hk ih => rw [Finset.sum_insert hk, Finset.sum_insert hk, extendChannelId_add, ih]

theorem extendChannelId_krausChoi {d m : ℕ} {η : Type*} [Fintype η]
    (K : η → LocalObs d (2 * m + 1)) (A : LocalObs d (m + (2 * m + 1) + m)) :
    extendChannelId (krausChoi K) A =
      ∑ k : η, (shiftEmbed m (2 * m + 1) m (K k))ᴴ * A * shiftEmbed m (2 * m + 1) m (K k) := by
  ext σ τ
  simp only [extendChannelId, krausChoi, Matrix.sum_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply]
  have hsum_inner : ∀ (f : (Fin (m + (2 * m + 1) + m) → Fin d) → ℂ)
      (σ₀ : Fin (m + (2 * m + 1) + m) → Fin d) (M : LocalObs d (2 * m + 1)),
      ∑ ρ, shiftEmbed m (2 * m + 1) m M ρ σ₀ * f ρ =
        ∑ a : Fin (2 * m + 1) → Fin d, M a (midConfig m σ₀) * f (replaceMid m σ₀ a) := by
    intro f σ₀ M
    let S := Finset.univ.image (fun a : Fin (2 * m + 1) → Fin d => replaceMid m σ₀ a)
    rw [← Finset.sum_subset (Finset.subset_univ S)]
    · rw [Finset.sum_image]
      · refine Finset.sum_congr rfl (fun a _ => ?_)
        have hout : ∀ k : Fin (m + (2 * m + 1) + m),
            (k.val < m ∨ m + (2 * m + 1) ≤ k.val) → replaceMid m σ₀ a k = σ₀ k := by
          intro k hk; dsimp only [replaceMid]
          rw [dif_neg (by omega)]
        have hin : (fun j : Fin (2 * m + 1) => replaceMid m σ₀ a ⟨m + j.val,
            Nat.lt_of_lt_of_le (Nat.add_lt_add_left j.isLt m) (Nat.le_add_right _ _)⟩) = a := by
          funext j; dsimp only [replaceMid]
          have hc : m ≤ m + j.val ∧ m + j.val < m + (2 * m + 1) := ⟨Nat.le_add_right _ _, by omega⟩
          rw [dif_pos hc]; congr 1; apply Fin.ext; exact Nat.add_sub_cancel_left _ _
        simp only [shiftEmbed, if_pos hout, hin]; rfl
      · intro a₁ _ a₂ _ heq
        funext j
        have h := congrFun heq ⟨m + j.val, by have := j.isLt; omega⟩
        have hc : m ≤ m + j.val ∧ m + j.val < m + (2 * m + 1) := ⟨Nat.le_add_right _ _, by omega⟩
        simp only [replaceMid, dif_pos hc] at h
        simpa [Nat.add_sub_cancel_left] using h
    · intro ρ _ hnot
      have hcond : ¬ ∀ k : Fin (m + (2 * m + 1) + m),
          (k.val < m ∨ m + (2 * m + 1) ≤ k.val) → ρ k = σ₀ k := by
        intro hall
        apply hnot
        refine Finset.mem_image.mpr ⟨midConfig m ρ, Finset.mem_univ _, ?_⟩
        funext k; dsimp only [replaceMid, midConfig]
        split_ifs with hk
        · congr 1; apply Fin.ext; exact Nat.add_sub_of_le hk.1
        · exact (hall k (by omega)).symm
      simp [shiftEmbed, hcond]
  have hsum_inner_star : ∀ (f : (Fin (m + (2 * m + 1) + m) → Fin d) → ℂ)
      (σ₀ : Fin (m + (2 * m + 1) + m) → Fin d) (M : LocalObs d (2 * m + 1)),
      ∑ ρ, star (shiftEmbed m (2 * m + 1) m M ρ σ₀) * f ρ =
        ∑ a : Fin (2 * m + 1) → Fin d, star (M a (midConfig m σ₀)) * f (replaceMid m σ₀ a) := by
    intro f σ₀ M
    have h1 := hsum_inner (fun ρ => star (f ρ)) σ₀ M
    have h2 := congrArg star h1
    simp only [star_sum, star_mul, star_star] at h2
    simpa only [mul_comm] using h2
  have hRHS : ∀ k : η,
      ∑ ρ₂, (∑ ρ₁, star (shiftEmbed m (2 * m + 1) m (K k) ρ₁ σ) * A ρ₁ ρ₂) *
          shiftEmbed m (2 * m + 1) m (K k) ρ₂ τ =
      ∑ a : Fin (2 * m + 1) → Fin d, ∑ b : Fin (2 * m + 1) → Fin d,
        star (K k a (midConfig m σ)) * K k b (midConfig m τ) * A (replaceMid m σ a) (replaceMid m τ b) := by
    intro k
    have h1 : ∀ ρ₂, ∑ ρ₁, star (shiftEmbed m (2 * m + 1) m (K k) ρ₁ σ) * A ρ₁ ρ₂ =
        ∑ a, star (K k a (midConfig m σ)) * A (replaceMid m σ a) ρ₂ :=
      fun ρ₂ => hsum_inner_star (fun ρ₁ => A ρ₁ ρ₂) σ (K k)
    simp_rw [h1]
    have h2 : ∑ ρ₂, (∑ a, star (K k a (midConfig m σ)) * A (replaceMid m σ a) ρ₂) *
          shiftEmbed m (2 * m + 1) m (K k) ρ₂ τ =
        ∑ ρ₂, shiftEmbed m (2 * m + 1) m (K k) ρ₂ τ *
          (∑ a, star (K k a (midConfig m σ)) * A (replaceMid m σ a) ρ₂) :=
      Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
    rw [h2, hsum_inner]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => by ring))
  simp_rw [hRHS]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  conv_lhs =>
    arg 2; ext b
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun k _ => Finset.sum_comm)

/-! ### Part 4: Finite 2-column linear algebra for Section 7 soundness (TeX 1213–1226) -/

/-- Any `ℂ`-linear functional `φ : (Fin 2 → ℂ) →ₗ[ℂ] ℂ` vanishes on some unit vector `v`. -/
theorem exists_unit_ker_fin2 (φ : (Fin 2 → ℂ) →ₗ[ℂ] ℂ) :
    ∃ v : Fin 2 → ℂ, (∑ i : Fin 2, ‖v i‖ ^ 2 = 1) ∧ φ v = 0 := by
  let a₀ : ℂ := φ (Pi.single 0 1)
  let a₁ : ℂ := φ (Pi.single 1 1)
  have hφ_eval : ∀ v : Fin 2 → ℂ, φ v = v 0 * a₀ + v 1 * a₁ := by
    intro v
    have hv : v = v 0 • Pi.single 0 (1 : ℂ) + v 1 • Pi.single 1 (1 : ℂ) := by
      ext i; fin_cases i <;> simp [Pi.single_apply]
    conv_lhs => rw [hv]
    simp [map_add, map_smul, a₀, a₁]
  by_cases ha0 : a₀ = 0
  · refine ⟨Pi.single 0 1, ?_, ?_⟩
    · simp [Fin.sum_univ_two, Pi.single_apply]
    · rw [hφ_eval]; simp [Pi.single_apply, ha0]
  · let w : Fin 2 → ℂ := ![a₁, -a₀]
    let r : ℝ := Real.sqrt (‖a₁‖ ^ 2 + ‖a₀‖ ^ 2)
    have hr2_pos : 0 < ‖a₁‖ ^ 2 + ‖a₀‖ ^ 2 :=
      add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos (norm_pos_iff.mpr ha0))
    have hr_pos : 0 < r := Real.sqrt_pos.mpr hr2_pos
    let v : Fin 2 → ℂ := ((r⁻¹ : ℝ) : ℂ) • w
    refine ⟨v, ?_, ?_⟩
    · simp only [Fin.sum_univ_two, v, w, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
        Matrix.cons_val_one, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hr_pos), norm_neg, mul_pow]
      rw [← mul_add, inv_pow, Real.sq_sqrt (le_of_lt hr2_pos)]
      exact inv_mul_cancel₀ (ne_of_gt hr2_pos)
    · rw [hφ_eval]
      simp only [v, w, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one]
      ring

/-- Strict two-sided Rayleigh bounds from `a^2 I_2 < M < c^2 I_2` on any unit vector in `ℂ^2`. -/
theorem rayleigh_bounds_of_posDef_fin2 {a c : ℝ} {M : Matrix (Fin 2) (Fin 2) ℂ}
    (hlo : (M - ((a ^ 2 : ℝ) : ℂ) • 1).PosDef)
    (hhi : (((c ^ 2 : ℝ) : ℂ) • 1 - M).PosDef)
    {v : Fin 2 → ℂ} (hv : ∑ i : Fin 2, ‖v i‖ ^ 2 = 1) :
    a ^ 2 < (star v ⬝ᵥ (M *ᵥ v)).re ∧ (star v ⬝ᵥ (M *ᵥ v)).re < c ^ 2 := by
  have hv_ne : v ≠ 0 := by
    intro h0; rw [h0] at hv; simp at hv
  have hvv : star v ⬝ᵥ v = 1 := by
    have h1 : ((∑ i : Fin 2, ‖v i‖ ^ 2 : ℝ) : ℂ) = 1 := by exact_mod_cast hv
    rw [Complex.ofReal_sum] at h1
    rw [← h1]
    simp only [dotProduct, Pi.star_apply]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow]
  have h1 := (Matrix.posDef_iff_dotProduct_mulVec.mp hlo).2 hv_ne
  have h2 := (Matrix.posDef_iff_dotProduct_mulVec.mp hhi).2 hv_ne
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub, dotProduct_smul,
    smul_eq_mul, hvv, mul_one, Complex.lt_def] at h1
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub, dotProduct_smul,
    smul_eq_mul, hvv, mul_one, Complex.lt_def] at h2
  simp only [Complex.zero_re, Complex.sub_re, Complex.ofReal_re] at h1 h2
  exact ⟨by linarith, by linarith⟩

/-- Arithmetic contradiction closing Section 7 soundness (TeX 1213–1226). -/
theorem two_column_soundness_contradiction {a c e l q b γ γ_ring normBWv : ℝ}
    (ha : 0 < a) (_ha1 : a < 1) (hc1 : 1 < c) (_he : 0 < e)
    (hsep : c * l + 2 * e < a * q)
    (hb : -e / a ≤ b)
    (hlo : (b + γ) * a ≤ normBWv)
    (hhi : normBWv < c * γ_ring + e)
    (hring : γ_ring ≤ l)
    (hq : q < γ) : False := by
  have hba : -e ≤ b * a := by
    have h := mul_le_mul_of_nonneg_right hb (le_of_lt ha)
    rwa [div_mul_cancel₀ _ (ne_of_gt ha)] at h
  have hcl : c * γ_ring ≤ c * l := mul_le_mul_of_nonneg_left hring (by linarith)
  have hqa : a * q < a * γ := mul_lt_mul_of_pos_left hq ha
  linarith

/-! ### Part 3A: Purity, UCP polarization & two-copy product factorization (purely algebraic) -/

theorem pure_dominated_state_eq {d : ℕ} {ω μ : InfiniteLineState d}
    (hpure : IsPureLineState ω) {c : ℝ} (hc : 0 < c)
    (hdom : ∀ (a : ℤ) (m : ℕ) (A : LocalObs d m), A.PosSemidef →
      (μ.eval a m A).re ≤ c * (ω.eval a m A).re) :
    μ = ω :=
  hpure μ c hc hdom

/-- A consistent `2×2`-matrix-valued positive unital linear family on all finite integer intervals. -/
structure MatrixValuedLineMap (d : ℕ) where
  eval : (a : ℤ) → (m : ℕ) → LocalObs d m → Matrix (Fin 2) (Fin 2) ℂ
  map_add : ∀ a m X Y, eval a m (X + Y) = eval a m X + eval a m Y
  map_smul : ∀ a m (c : ℂ) X, eval a m (c • X) = c • eval a m X
  map_one : ∀ a m, eval a m 1 = 1
  map_conjTranspose : ∀ a m (X : LocalObs d m), eval a m Xᴴ = (eval a m X)ᴴ
  map_pos : ∀ a m (A : LocalObs d m), A.PosSemidef → (eval a m A).PosSemidef
  map_shiftEmbed : ∀ (a : ℤ) (leftPad m rightPad : ℕ) (X : LocalObs d m),
    eval (a - ↑leftPad) (leftPad + m + rightPad) (shiftEmbed leftPad m rightPad X) = eval a m X

/-- Scalar vector state `A ↦ vᴴ ν(A) v` extracted from a `MatrixValuedLineMap` and a unit vector
`v : Fin 2 → ℂ`. -/
def MatrixValuedLineMap.vectorState {d : ℕ} (ν : MatrixValuedLineMap d)
    (v : Fin 2 → ℂ) (hv : ∑ i : Fin 2, ‖v i‖ ^ 2 = 1) : InfiniteLineState d where
  eval a m X := star v ⬝ᵥ (ν.eval a m X *ᵥ v)
  map_add a m X Y := by rw [ν.map_add, Matrix.add_mulVec, dotProduct_add]
  map_smul a m c X := by rw [ν.map_smul, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  map_one a m := by
    rw [ν.map_one, Matrix.one_mulVec]
    have h1 : ((∑ i : Fin 2, ‖v i‖ ^ 2 : ℝ) : ℂ) = 1 := by exact_mod_cast hv
    rw [Complex.ofReal_sum] at h1
    rw [← h1]
    simp only [dotProduct, Pi.star_apply]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow]
  map_conjTranspose a m X := by
    rw [ν.map_conjTranspose]
    simp only [dotProduct, Matrix.mulVec, Matrix.conjTranspose_apply, Pi.star_apply,
      Finset.mul_sum, star_sum, star_mul, star_star]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by ring))
  map_pos a m X := by
    have hpsd := (Matrix.posSemidef_iff_dotProduct_mulVec.mp
      (ν.map_pos a m (Xᴴ * X) (Matrix.posSemidef_conjTranspose_mul_self X))).2 v
    rw [Complex.le_def] at hpsd
    exact ⟨hpsd.2.symm, hpsd.1⟩
  map_shiftEmbed a l m r X := by rw [ν.map_shiftEmbed]

/-- The `i`-th diagonal scalar state `A ↦ (ν(A))_{ii}` of a `MatrixValuedLineMap`. -/
def MatrixValuedLineMap.diagState {d : ℕ} (ν : MatrixValuedLineMap d) (i : Fin 2) :
    InfiniteLineState d :=
  ν.vectorState (Pi.single i 1) (by fin_cases i <;> simp [Fin.sum_univ_two, Pi.single_apply])

theorem MatrixValuedLineMap.diagState_eval {d : ℕ} (ν : MatrixValuedLineMap d) (i : Fin 2)
    (a : ℤ) (m : ℕ) (X : LocalObs d m) :
    (ν.diagState i).eval a m X = ν.eval a m X i i := by
  simp [diagState, vectorState, dotProduct, Matrix.mulVec, Pi.single_apply]

/-- For any `2×2` PSD matrix `M` and unit vector `v : Fin 2 → ℂ`,
`(vᴴ M v).re ≤ (M 0 0).re + (M 1 1).re`. -/
private theorem psd_fin2_rayleigh_le_trace {M : Matrix (Fin 2) (Fin 2) ℂ} (hM : M.PosSemidef)
    {v : Fin 2 → ℂ} (hv : ∑ i : Fin 2, ‖v i‖ ^ 2 = 1) :
    (star v ⬝ᵥ (M *ᵥ v)).re ≤ (M 0 0).re + (M 1 1).re := by
  let vperp : Fin 2 → ℂ := ![-star (v 1), star (v 0)]
  have hvperp_psd := (Complex.le_def.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.mp hM).2 vperp)).1
  have hsum : star v ⬝ᵥ (M *ᵥ v) + star vperp ⬝ᵥ (M *ᵥ vperp) = M 0 0 + M 1 1 := by
    have hnorm : star (v 0) * v 0 + star (v 1) * v 1 = 1 := by
      have h1 : ((∑ i : Fin 2, ‖v i‖ ^ 2 : ℝ) : ℂ) = 1 := by exact_mod_cast hv
      rw [Fin.sum_univ_two, Complex.ofReal_add] at h1
      rw [← h1]
      simp only [Complex.star_def, Complex.conj_mul']
      push_cast; ring
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Pi.star_apply, vperp,
      Matrix.cons_val_zero, Matrix.cons_val_one, star_neg, star_star]
    calc star (v 0) * (M 0 0 * v 0 + M 0 1 * v 1) + star (v 1) * (M 1 0 * v 0 + M 1 1 * v 1) +
          (-v 1 * (M 0 0 * -star (v 1) + M 0 1 * star (v 0)) +
            v 0 * (M 1 0 * -star (v 1) + M 1 1 * star (v 0)))
        = (star (v 0) * v 0 + star (v 1) * v 1) * (M 0 0 + M 1 1) := by ring
      _ = M 0 0 + M 1 1 := by rw [hnorm, one_mul]
  have hre := congrArg Complex.re hsum
  simp only [Complex.add_re] at hre
  simp only [Complex.zero_re] at hvperp_psd
  linarith

/-- **Pure UCP Polarization:**
If `ω` is a pure infinite-line state and `ν : MatrixValuedLineMap d` has both diagonal states
equal to `ω`, then every off-diagonal entry vanishes: `ν(A) = ω(A) • 1` for all `a, m, A`! -/
theorem pure_ucp_polarization {d : ℕ} {ω : InfiniteLineState d} (hpure : IsPureLineState ω)
    (ν : MatrixValuedLineMap d)
    (hdiag0 : ν.diagState 0 = ω) (hdiag1 : ν.diagState 1 = ω) :
    ∀ (a : ℤ) (m : ℕ) (A : LocalObs d m),
      ν.eval a m A = ω.eval a m A • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  have hdiag_eval : ∀ (i : Fin 2) (a : ℤ) (m : ℕ) (A : LocalObs d m),
      ν.eval a m A i i = ω.eval a m A := by
    intro i a m A
    match i with
    | ⟨0, _⟩ => change ν.eval a m A 0 0 = ω.eval a m A; rw [← ν.diagState_eval 0, hdiag0]
    | ⟨1, _⟩ => change ν.eval a m A 1 1 = ω.eval a m A; rw [← ν.diagState_eval 1, hdiag1]
  have hvec_eq : ∀ (v : Fin 2 → ℂ) (hv : ∑ i : Fin 2, ‖v i‖ ^ 2 = 1),
      ν.vectorState v hv = ω := by
    intro v hv
    refine hpure (ν.vectorState v hv) 2 (by norm_num) (fun a m A hA => ?_)
    have hle := psd_fin2_rayleigh_le_trace (ν.map_pos a m A hA) hv
    rw [hdiag_eval 0, hdiag_eval 1] at hle
    change (star v ⬝ᵥ (ν.eval a m A *ᵥ v)).re ≤ 2 * (ω.eval a m A).re
    linarith
  let r2 : ℝ := (Real.sqrt 2)⁻¹
  have hr2_sq : r2 ^ 2 = 1 / 2 := by
    dsimp only [r2]; rw [inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  have hr2_nn : 0 ≤ r2 := inv_nonneg.mpr (Real.sqrt_nonneg 2)
  let vp : Fin 2 → ℂ := ![(r2 : ℂ), (r2 : ℂ)]
  have hvp : ∑ i : Fin 2, ‖vp i‖ ^ 2 = 1 := by
    simp only [Fin.sum_univ_two, vp, Matrix.cons_val_zero, Matrix.cons_val_one,
      Complex.norm_real, Real.norm_of_nonneg hr2_nn, hr2_sq]; norm_num
  let vi : Fin 2 → ℂ := ![(r2 : ℂ), Complex.I * (r2 : ℂ)]
  have hvi : ∑ i : Fin 2, ‖vi i‖ ^ 2 = 1 := by
    simp only [Fin.sum_univ_two, vi, Matrix.cons_val_zero, Matrix.cons_val_one,
      norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg hr2_nn, hr2_sq]
    norm_num
  have hvp_eq := hvec_eq vp hvp
  have hvi_eq := hvec_eq vi hvi
  intro a m A
  have hp_eval : (ν.vectorState vp hvp).eval a m A = ω.eval a m A := by rw [hvp_eq]
  have hi_eval : (ν.vectorState vi hvi).eval a m A = ω.eval a m A := by rw [hvi_eq]
  have hr2_c : ((r2 : ℂ) * (r2 : ℂ)) = (1 / 2 : ℂ) := by
    rw [← Complex.ofReal_mul, ← sq, hr2_sq]; push_cast; norm_num
  simp only [MatrixValuedLineMap.vectorState, dotProduct, Matrix.mulVec, Fin.sum_univ_two,
    Pi.star_apply, vp, vi, Matrix.cons_val_zero, Matrix.cons_val_one, Complex.star_def,
    Complex.conj_ofReal, map_mul, Complex.conj_I, hdiag_eval 0, hdiag_eval 1] at hp_eval hi_eval
  have hsum0 : ν.eval a m A 0 1 + ν.eval a m A 1 0 = 0 := by
    have h1 : (r2 : ℂ) * (ω.eval a m A * (r2 : ℂ) + ν.eval a m A 0 1 * (r2 : ℂ)) +
        (r2 : ℂ) * (ν.eval a m A 1 0 * (r2 : ℂ) + ω.eval a m A * (r2 : ℂ)) =
        ω.eval a m A + (1 / 2 : ℂ) * (ν.eval a m A 0 1 + ν.eval a m A 1 0) := by
      calc _ = ((r2 : ℂ) * (r2 : ℂ)) * (2 * ω.eval a m A + (ν.eval a m A 0 1 + ν.eval a m A 1 0)) := by ring
        _ = _ := by rw [hr2_c]; ring
    rw [h1] at hp_eval
    have h2 : (1 / 2 : ℂ) * (ν.eval a m A 0 1 + ν.eval a m A 1 0) = 0 := by
      calc _ = (ω.eval a m A + (1 / 2 : ℂ) * (ν.eval a m A 0 1 + ν.eval a m A 1 0)) - ω.eval a m A := by ring
        _ = 0 := by rw [hp_eval, sub_self]
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
  have hdiff0 : ν.eval a m A 0 1 - ν.eval a m A 1 0 = 0 := by
    have h1 : (r2 : ℂ) * (ω.eval a m A * (r2 : ℂ) + ν.eval a m A 0 1 * (Complex.I * (r2 : ℂ))) +
        -Complex.I * (r2 : ℂ) * (ν.eval a m A 1 0 * (r2 : ℂ) + ω.eval a m A * (Complex.I * (r2 : ℂ))) =
        ω.eval a m A + ((Complex.I / 2) * (ν.eval a m A 0 1 - ν.eval a m A 1 0)) := by
      calc _ = ((r2 : ℂ) * (r2 : ℂ)) *
            ((1 - Complex.I * Complex.I) * ω.eval a m A + Complex.I * (ν.eval a m A 0 1 - ν.eval a m A 1 0)) := by ring
        _ = _ := by rw [hr2_c, Complex.I_mul_I]; ring
    rw [h1] at hi_eval
    have h2 : (Complex.I / 2 : ℂ) * (ν.eval a m A 0 1 - ν.eval a m A 1 0) = 0 := by
      calc _ = (ω.eval a m A + (Complex.I / 2) * (ν.eval a m A 0 1 - ν.eval a m A 1 0)) - ω.eval a m A := by ring
        _ = 0 := by rw [hi_eval, sub_self]
    have hI2 : (Complex.I / 2 : ℂ) ≠ 0 := div_ne_zero Complex.I_ne_zero (by norm_num)
    exact (mul_eq_zero.mp h2).resolve_left hI2
  have h01 : ν.eval a m A 0 1 = 0 := by
    have h : (2 : ℂ) * ν.eval a m A 0 1 = (ν.eval a m A 0 1 + ν.eval a m A 1 0) + (ν.eval a m A 0 1 - ν.eval a m A 1 0) := by ring
    rw [hsum0, hdiff0, add_zero] at h
    exact (mul_eq_zero.mp h).resolve_left (by norm_num)
  have h10 : ν.eval a m A 1 0 = 0 := by
    have h : ν.eval a m A 1 0 = (ν.eval a m A 0 1 + ν.eval a m A 1 0) - ν.eval a m A 0 1 := by ring
    rw [hsum0, h01, sub_zero] at h; exact h
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hdiag_eval 0, hdiag_eval 1, h01, h10]

/-- A two-copy positive bilinear functional on pairs of local observables on two infinite-line copies. -/
structure TwoCopyLineState (d : ℕ) where
  eval : (a₁ : ℤ) → (m₁ : ℕ) → (a₂ : ℤ) → (m₂ : ℕ) → LocalObs d m₁ → LocalObs d m₂ → ℂ
  map_add_left : ∀ a₁ m₁ a₂ m₂ A₁ A₂ B,
    eval a₁ m₁ a₂ m₂ (A₁ + A₂) B = eval a₁ m₁ a₂ m₂ A₁ B + eval a₁ m₁ a₂ m₂ A₂ B
  map_smul_left : ∀ a₁ m₁ a₂ m₂ (c : ℂ) A B,
    eval a₁ m₁ a₂ m₂ (c • A) B = c * eval a₁ m₁ a₂ m₂ A B
  map_add_right : ∀ a₁ m₁ a₂ m₂ A B₁ B₂,
    eval a₁ m₁ a₂ m₂ A (B₁ + B₂) = eval a₁ m₁ a₂ m₂ A B₁ + eval a₁ m₁ a₂ m₂ A B₂
  map_smul_right : ∀ a₁ m₁ a₂ m₂ (c : ℂ) A B,
    eval a₁ m₁ a₂ m₂ A (c • B) = c * eval a₁ m₁ a₂ m₂ A B
  map_conjTranspose : ∀ a₁ m₁ a₂ m₂ A B,
    eval a₁ m₁ a₂ m₂ Aᴴ Bᴴ = star (eval a₁ m₁ a₂ m₂ A B)
  map_pos : ∀ a₁ m₁ a₂ m₂ A B, A.PosSemidef → B.PosSemidef →
    (eval a₁ m₁ a₂ m₂ A B).im = 0 ∧ 0 ≤ (eval a₁ m₁ a₂ m₂ A B).re
  map_shiftEmbed_left : ∀ (a₁ : ℤ) (l₁ m₁ r₁ : ℕ) (a₂ : ℤ) (m₂ : ℕ) A B,
    eval (a₁ - ↑l₁) (l₁ + m₁ + r₁) a₂ m₂ (shiftEmbed l₁ m₁ r₁ A) B = eval a₁ m₁ a₂ m₂ A B
  map_shiftEmbed_right : ∀ (a₁ : ℤ) (m₁ : ℕ) (a₂ : ℤ) (l₂ m₂ r₂ : ℕ) A B,
    eval a₁ m₁ (a₂ - ↑l₂) (l₂ + m₂ + r₂) A (shiftEmbed l₂ m₂ r₂ B) = eval a₁ m₁ a₂ m₂ A B

/-- Any matrix `A : Matrix ι ι ℂ` decomposes as a linear combination of four PSD contractions
`0 ≤ B_k ≤ 1` scaled by a positive constant `M > 0`. -/
private theorem matrix_decomp_four_effects {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) :
    ∃ (M : ℝ) (B₁ B₂ B₃ B₄ : Matrix ι ι ℂ),
      0 < M ∧
      B₁.PosSemidef ∧ (1 - B₁).PosSemidef ∧
      B₂.PosSemidef ∧ (1 - B₂).PosSemidef ∧
      B₃.PosSemidef ∧ (1 - B₃).PosSemidef ∧
      B₄.PosSemidef ∧ (1 - B₄).PosSemidef ∧
      A = (M : ℂ) • (B₁ - B₂) + (Complex.I * (M : ℂ)) • (B₃ - B₄) := by
  let H₁ : Matrix ι ι ℂ := (1 / 2 : ℂ) • (A + Aᴴ)
  let H₂ : Matrix ι ι ℂ := (-(Complex.I / 2)) • (A - Aᴴ)
  have hH₁ : H₁.IsHermitian := by
    dsimp only [H₁]
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_add,
      Matrix.conjTranspose_conjTranspose, add_comm]
    have hsc : star (1 / 2 : ℂ) = 1 / 2 := by simp [Complex.star_def]
    rw [hsc]
  have hH₂ : H₂.IsHermitian := by
    dsimp only [H₂]
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub,
      Matrix.conjTranspose_conjTranspose]
    ext i j; simp [Complex.star_def]; ring
  have hA_eq : A = H₁ + Complex.I • H₂ := by
    dsimp only [H₁, H₂]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    have hI2 : Complex.I * -(Complex.I / 2) = 1 / 2 := by
      calc Complex.I * -(Complex.I / 2) = -(Complex.I * Complex.I) / 2 := by ring
        _ = 1 / 2 := by rw [Complex.I_mul_I]; ring
    calc A i j = (1 / 2 : ℂ) * (A i j + Aᴴ i j) + (1 / 2 : ℂ) * (A i j - Aᴴ i j) := by ring
      _ = (1 / 2 : ℂ) * (A i j + Aᴴ i j) + Complex.I * (-(Complex.I / 2) * (A i j - Aᴴ i j)) := by
          rw [← mul_assoc, hI2]
  -- Pick `M = 1 + ∑ i, |λ₁ i| + ∑ i, |λ₂ i|` so `±H₁ ≤ M I` and `±H₂ ≤ M I`!
  let M : ℝ := 1 + ∑ i : ι, |hH₁.eigenvalues i| + ∑ i : ι, |hH₂.eigenvalues i|
  have hM_pos : 0 < M := by
    dsimp only [M]
    have h1 : 0 ≤ ∑ i : ι, |hH₁.eigenvalues i| := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
    have h2 : 0 ≤ ∑ i : ι, |hH₂.eigenvalues i| := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
    linarith
  have hbound : ∀ (H : Matrix ι ι ℂ) (hH : H.IsHermitian),
      (∀ i, |hH.eigenvalues i| ≤ M) →
      ((M : ℂ) • 1 + H).PosSemidef ∧ ((M : ℂ) • 1 - H).PosSemidef := by
    intro H hH hle
    let U : Matrix ι ι ℂ := (hH.eigenvectorUnitary : Matrix ι ι ℂ)
    have hU1 : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hH.eigenvectorUnitary.property
    have hst : H = U * Matrix.diagonal (fun i => ((hH.eigenvalues i : ℝ) : ℂ)) * Uᴴ := by
      simpa [U, Unitary.conjStarAlgAut_apply, Function.comp_def, Matrix.star_eq_conjTranspose]
        using hH.spectral_theorem
    have hMI : (M : ℂ) • (1 : Matrix ι ι ℂ) = U * Matrix.diagonal (fun _ : ι => (M : ℂ)) * Uᴴ := by
      have hd : Matrix.diagonal (fun _ : ι => (M : ℂ)) = (M : ℂ) • (1 : Matrix ι ι ℂ) := by
        ext a b; simp [Matrix.diagonal_apply, Matrix.one_apply]
      rw [hd, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hU1]
    have hdiag_psd : ∀ (f : ι → ℝ), (∀ i, 0 ≤ f i) →
        (U * Matrix.diagonal (fun i => ((f i : ℝ) : ℂ)) * Uᴴ).PosSemidef := by
      intro f hf
      have hd : (Matrix.diagonal (fun i => ((f i : ℝ) : ℂ))).PosSemidef := by
        rw [Matrix.posSemidef_diagonal_iff]
        intro i; rw [Complex.le_def]; exact ⟨hf i, rfl⟩
      simpa [Matrix.mul_assoc] using hd.mul_mul_conjTranspose_same U
    constructor
    · have heq : (M : ℂ) • 1 + H = U * Matrix.diagonal (fun i => (((M + hH.eigenvalues i : ℝ) : ℂ))) * Uᴴ := by
        conv_lhs => rw [hMI, hst]
        rw [← Matrix.add_mul, ← Matrix.mul_add]
        congr 1; congr 1; ext a b; simp only [Matrix.add_apply, Matrix.diagonal_apply]
        split_ifs <;> simp
      rw [heq]
      exact hdiag_psd _ (fun i => by linarith [(abs_le.mp (hle i)).1])
    · have heq : (M : ℂ) • 1 - H = U * Matrix.diagonal (fun i => (((M - hH.eigenvalues i : ℝ) : ℂ))) * Uᴴ := by
        conv_lhs => rw [hMI, hst]
        rw [← Matrix.sub_mul, ← Matrix.mul_sub]
        congr 1; congr 1; ext a b; simp only [Matrix.sub_apply, Matrix.diagonal_apply]
        split_ifs <;> simp
      rw [heq]
      exact hdiag_psd _ (fun i => by linarith [(abs_le.mp (hle i)).2])
  have h1_le : ∀ i, |hH₁.eigenvalues i| ≤ M := fun i => by
    have h1 := Finset.single_le_sum (fun j _ => abs_nonneg (hH₁.eigenvalues j)) (Finset.mem_univ i)
    have h2 : 0 ≤ ∑ j : ι, |hH₂.eigenvalues j| := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
    dsimp only [M]; linarith
  have h2_le : ∀ i, |hH₂.eigenvalues i| ≤ M := fun i => by
    have h1 : 0 ≤ ∑ j : ι, |hH₁.eigenvalues j| := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
    have h2 := Finset.single_le_sum (fun j _ => abs_nonneg (hH₂.eigenvalues j)) (Finset.mem_univ i)
    dsimp only [M]; linarith
  obtain ⟨h1p, h1m⟩ := hbound H₁ hH₁ h1_le
  obtain ⟨h2p, h2m⟩ := hbound H₂ hH₂ h2_le
  let c : ℝ := (2 * M)⁻¹
  have hc_pos : 0 < c := inv_pos.mpr (by linarith)
  let B₁ : Matrix ι ι ℂ := (c : ℂ) • ((M : ℂ) • 1 + H₁)
  let B₂ : Matrix ι ι ℂ := (c : ℂ) • ((M : ℂ) • 1 - H₁)
  let B₃ : Matrix ι ι ℂ := (c : ℂ) • ((M : ℂ) • 1 + H₂)
  let B₄ : Matrix ι ι ℂ := (c : ℂ) • ((M : ℂ) • 1 - H₂)
  have hsmul_psd : ∀ {X : Matrix ι ι ℂ}, X.PosSemidef → ((c : ℂ) • X).PosSemidef := by
    intro X hX
    have h1 : (c : ℂ) • X = c • X := by ext a b; simp [Complex.real_smul]
    rw [h1]
    exact hX.smul (le_of_lt hc_pos)
  have hsum_one : ∀ (H : Matrix ι ι ℂ), (c : ℂ) • ((M : ℂ) • 1 + H) + (c : ℂ) • ((M : ℂ) • 1 - H) = 1 := by
    intro H; ext a b
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    have h2c : (c : ℂ) * (2 * (M : ℂ)) = 1 := by
      dsimp only [c]; push_cast; field_simp [ne_of_gt hM_pos]
    calc (c : ℂ) * ((M : ℂ) * (1 : Matrix ι ι ℂ) a b + H a b) +
          (c : ℂ) * ((M : ℂ) * (1 : Matrix ι ι ℂ) a b - H a b)
        = ((c : ℂ) * (2 * (M : ℂ))) * (1 : Matrix ι ι ℂ) a b := by ring
      _ = (1 : Matrix ι ι ℂ) a b := by rw [h2c, one_mul]
  have h1B₁ : 1 - B₁ = B₂ := by
    have := hsum_one H₁; dsimp only [B₁, B₂]; exact eq_sub_of_add_eq' this |>.symm
  have h1B₂ : 1 - B₂ = B₁ := by
    have := hsum_one H₁; dsimp only [B₁, B₂]; exact eq_sub_of_add_eq this |>.symm
  have h1B₃ : 1 - B₃ = B₄ := by
    have := hsum_one H₂; dsimp only [B₃, B₄]; exact eq_sub_of_add_eq' this |>.symm
  have h1B₄ : 1 - B₄ = B₃ := by
    have := hsum_one H₂; dsimp only [B₃, B₄]; exact eq_sub_of_add_eq this |>.symm
  refine ⟨M, B₁, B₂, B₃, B₄, hM_pos, hsmul_psd h1p, by rw [h1B₁]; exact hsmul_psd h1m,
    hsmul_psd h1m, by rw [h1B₂]; exact hsmul_psd h1p,
    hsmul_psd h2p, by rw [h1B₃]; exact hsmul_psd h2m,
    hsmul_psd h2m, by rw [h1B₄]; exact hsmul_psd h2p, ?_⟩
  have hdiff : ∀ (H : Matrix ι ι ℂ), (M : ℂ) • ((c : ℂ) • ((M : ℂ) • 1 + H) - (c : ℂ) • ((M : ℂ) • 1 - H)) = H := by
    intro H; ext a b
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    have h2c : (M : ℂ) * (c : ℂ) * 2 = 1 := by
      dsimp only [c]; push_cast; field_simp [ne_of_gt hM_pos]
    calc (M : ℂ) * ((c : ℂ) * ((M : ℂ) * (1 : Matrix ι ι ℂ) a b + H a b) -
          (c : ℂ) * ((M : ℂ) * (1 : Matrix ι ι ℂ) a b - H a b))
        = ((M : ℂ) * (c : ℂ) * 2) * H a b := by ring
      _ = H a b := by rw [h2c, one_mul]
  rw [hA_eq]
  dsimp only [B₁, B₂, B₃, B₄]
  rw [hdiff H₁, mul_smul, hdiff H₂]

/-- **Pure Product Factorization:**
If `ω` is a pure infinite-line state and `η : TwoCopyLineState d` has both marginals equal to `ω`,
then `η(A ⊗ B) = ω(A) * ω(B)` for ALL local observables `A, B`! -/
theorem pure_product_factorization {d : ℕ} {ω : InfiniteLineState d} (hpure : IsPureLineState ω)
    (η : TwoCopyLineState d)
    (hmargL : ∀ a₁ m₁ a₂ m₂ A, η.eval a₁ m₁ a₂ m₂ A 1 = ω.eval a₁ m₁ A)
    (hmargR : ∀ a₁ m₁ a₂ m₂ B, η.eval a₁ m₁ a₂ m₂ 1 B = ω.eval a₂ m₂ B) :
    ∀ (a₁ : ℤ) (m₁ : ℕ) (a₂ : ℤ) (m₂ : ℕ) (A : LocalObs d m₁) (B : LocalObs d m₂),
      η.eval a₁ m₁ a₂ m₂ A B = ω.eval a₁ m₁ A * ω.eval a₂ m₂ B := by
  have heffect : ∀ (a₂ : ℤ) (m₂ : ℕ) (B : LocalObs d m₂),
      B.PosSemidef → (1 - B).PosSemidef →
      ∀ (a₁ : ℤ) (m₁ : ℕ) (A : LocalObs d m₁),
        η.eval a₁ m₁ a₂ m₂ A B = ω.eval a₁ m₁ A * ω.eval a₂ m₂ B := by
    intro a₂ m₂ B hB h1B
    have hωB_pos : (ω.eval a₂ m₂ B).im = 0 ∧ 0 ≤ (ω.eval a₂ m₂ B).re := by
      have h := η.map_pos 0 0 a₂ m₂ 1 B Matrix.PosSemidef.one hB
      rwa [hmargR] at h
    by_cases hzero : (ω.eval a₂ m₂ B).re = 0
    · have hωB0 : ω.eval a₂ m₂ B = 0 := Complex.ext hzero hωB_pos.1
      have hA_eff : ∀ (a₁ : ℤ) (m₁ : ℕ) (E : LocalObs d m₁),
          E.PosSemidef → (1 - E).PosSemidef → η.eval a₁ m₁ a₂ m₂ E B = 0 := by
        intro a₁ m₁ E hE h1E
        have h1 := η.map_pos a₁ m₁ a₂ m₂ E B hE hB
        have h2 := η.map_pos a₁ m₁ a₂ m₂ (1 - E) B h1E hB
        have hsub : η.eval a₁ m₁ a₂ m₂ (1 - E) B = ω.eval a₂ m₂ B - η.eval a₁ m₁ a₂ m₂ E B := by
          have := η.map_add_left a₁ m₁ a₂ m₂ (1 - E) E B
          rw [sub_add_cancel, hmargR] at this
          exact eq_sub_of_add_eq this.symm
        rw [hsub, hωB0, zero_sub, Complex.neg_re] at h2
        refine Complex.ext ?_ ?_
        · simp only [Complex.zero_re]; linarith [h1.2, h2.2]
        · simp only [Complex.zero_im]; exact h1.1
      intro a₁ m₁ A
      obtain ⟨M, B₁, B₂, B₃, B₄, _, h1p, h1m, h2p, h2m, h3p, h3m, h4p, h4m, rfl⟩ :=
        matrix_decomp_four_effects A
      have hsub_left : ∀ X Y : LocalObs d m₁,
          η.eval a₁ m₁ a₂ m₂ (X - Y) B = η.eval a₁ m₁ a₂ m₂ X B - η.eval a₁ m₁ a₂ m₂ Y B := by
        intro X Y
        have := η.map_add_left a₁ m₁ a₂ m₂ (X - Y) Y B
        rw [sub_add_cancel] at this; exact eq_sub_of_add_eq this.symm
      rw [η.map_add_left, η.map_smul_left, η.map_smul_left, hsub_left, hsub_left,
        hA_eff a₁ m₁ B₁ h1p h1m, hA_eff a₁ m₁ B₂ h2p h2m,
        hA_eff a₁ m₁ B₃ h3p h3m, hA_eff a₁ m₁ B₄ h4p h4m, hωB0]
      simp
    · have hpos : 0 < (ω.eval a₂ m₂ B).re := lt_of_le_of_ne hωB_pos.2 (Ne.symm hzero)
      have hωB_eq : ω.eval a₂ m₂ B = ((ω.eval a₂ m₂ B).re : ℂ) :=
        Complex.ext rfl hωB_pos.1
      have hωB_ne : ω.eval a₂ m₂ B ≠ 0 := by
        intro h; rw [h] at hpos; simp at hpos
      let μ : InfiniteLineState d :=
        { eval := fun a₁ m₁ A => η.eval a₁ m₁ a₂ m₂ A B / ω.eval a₂ m₂ B
          map_add := fun a₁ m₁ X Y => by rw [η.map_add_left, add_div]
          map_smul := fun a₁ m₁ c X => by rw [η.map_smul_left, mul_div_assoc]
          map_one := fun a₁ m₁ => by rw [hmargR, div_self hωB_ne]
          map_conjTranspose := fun a₁ m₁ X => by
            have hBh : Bᴴ = B := hB.isHermitian.eq
            have h := η.map_conjTranspose a₁ m₁ a₂ m₂ X B
            rw [hBh] at h
            rw [h, star_div₀, hωB_eq, Complex.star_def, Complex.conj_ofReal]
          map_pos := fun a₁ m₁ X => by
            have h1 := η.map_pos a₁ m₁ a₂ m₂ (Xᴴ * X) B (Matrix.posSemidef_conjTranspose_mul_self X) hB
            rw [hωB_eq, div_eq_mul_inv, ← Complex.ofReal_inv, Complex.mul_im, Complex.mul_re,
              Complex.ofReal_re, Complex.ofReal_im, h1.1]
            exact ⟨by ring, by rw [mul_zero, sub_zero]; exact mul_nonneg h1.2 (inv_nonneg.mpr (le_of_lt hpos))⟩
          map_shiftEmbed := fun a₁ l₁ m₁ r₁ X => by rw [η.map_shiftEmbed_left] }
      have hμ_eq : μ = ω := by
        refine hpure μ ((ω.eval a₂ m₂ B).re⁻¹) (inv_pos.mpr hpos) (fun a₁ m₁ A hA => ?_)
        have h1 := η.map_pos a₁ m₁ a₂ m₂ A (1 - B) hA h1B
        have hsub : η.eval a₁ m₁ a₂ m₂ A (1 - B) = ω.eval a₁ m₁ A - η.eval a₁ m₁ a₂ m₂ A B := by
          have := η.map_add_right a₁ m₁ a₂ m₂ A (1 - B) B
          rw [sub_add_cancel, hmargL] at this
          exact eq_sub_of_add_eq this.symm
        rw [hsub, Complex.sub_re] at h1
        change (η.eval a₁ m₁ a₂ m₂ A B / ω.eval a₂ m₂ B).re ≤ _
        rw [hωB_eq, div_eq_mul_inv, ← Complex.ofReal_inv, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, mul_zero, sub_zero, mul_comm]
        exact mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr (le_of_lt hpos))
      intro a₁ m₁ A
      have h := congrArg (fun (s : InfiniteLineState d) => s.eval a₁ m₁ A) hμ_eq
      change η.eval a₁ m₁ a₂ m₂ A B / ω.eval a₂ m₂ B = ω.eval a₁ m₁ A at h
      exact (div_eq_iff hωB_ne).mp h
  intro a₁ m₁ a₂ m₂ A B
  obtain ⟨M, B₁, B₂, B₃, B₄, _, h1p, h1m, h2p, h2m, h3p, h3m, h4p, h4m, rfl⟩ :=
    matrix_decomp_four_effects B
  have hsub_right : ∀ X Y : LocalObs d m₂,
      η.eval a₁ m₁ a₂ m₂ A (X - Y) = η.eval a₁ m₁ a₂ m₂ A X - η.eval a₁ m₁ a₂ m₂ A Y := by
    intro X Y
    have := η.map_add_right a₁ m₁ a₂ m₂ A (X - Y) Y
    rw [sub_add_cancel] at this; exact eq_sub_of_add_eq this.symm
  have hω_sub : ∀ X Y : LocalObs d m₂,
      ω.eval a₂ m₂ (X - Y) = ω.eval a₂ m₂ X - ω.eval a₂ m₂ Y := by
    intro X Y
    have := ω.map_add a₂ m₂ (X - Y) Y
    rw [sub_add_cancel] at this; exact eq_sub_of_add_eq this.symm
  rw [η.map_add_right, η.map_smul_right, η.map_smul_right, hsub_right, hsub_right,
    ω.map_add, ω.map_smul, ω.map_smul, hω_sub, hω_sub,
    heffect a₂ m₂ B₁ h1p h1m, heffect a₂ m₂ B₂ h2p h2m,
    heffect a₂ m₂ B₃ h3p h3m, heffect a₂ m₂ B₄ h4p h4m]
  ring

/-! ### Part 2: Finite-ring two-eigenvector admissibility (TeX 1164–1170) -/

/-- Pure cyclic shift permutation matrix `S` on an `n`-site ring satisfying
`S * embedOnRing x A * Sᴴ = embedOnRing (x + 1 mod n) A`. -/
def cyclicShiftMatrix {d n : ℕ} (hn : 0 < n) : LocalObs d n :=
  fun σ τ => if ∀ k : Fin n, σ ⟨(k.val + 1) % n, Nat.mod_lt _ hn⟩ = τ k then 1 else 0

/-- Single-site unitary `V_0` applying `U` on site `0` and identity on all other sites. -/
def siteZeroUnitary {d n : ℕ} (hn : 0 < n) (U : Matrix (Fin d) (Fin d) ℂ) : LocalObs d n :=
  fun σ τ => if ∀ k : Fin n, k.val ≠ 0 → σ k = τ k then U (σ ⟨0, hn⟩) (τ ⟨0, hn⟩) else 0

/-- The twisted ring translation unitary `T_g = V_0 * S` on an `n`-site ring, commuting with
`ringHamiltonian spec n hn g`. -/
def twistedShiftUnitary (spec : SpinChainSpec) (n : ℕ) (hn : 0 < n)
    (g : OnSiteSymmetry spec) : LocalObs spec.d n :=
  siteZeroUnitary hn g.U * cyclicShiftMatrix hn

private def shiftIdx {n : ℕ} (hn : 0 < n) (k : Fin n) : Fin n :=
  ⟨(k.val + 1) % n, Nat.mod_lt _ hn⟩

private def shiftIdxEquiv {n : ℕ} (hn : 0 < n) : Fin n ≃ Fin n where
  toFun k := ⟨(k.val + 1) % n, Nat.mod_lt _ hn⟩
  invFun k := ⟨(k.val + n - 1) % n, Nat.mod_lt _ hn⟩
  left_inv k := by
    apply Fin.ext; dsimp only
    by_cases h : k.val + 1 < n
    · rw [Nat.mod_eq_of_lt h]
      have h1 : k.val + 1 + n - 1 = k.val + n := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt k.isLt]
    · have hk : k.val + 1 = n := by omega
      rw [hk, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega : n - 1 < n)]
      omega
  right_inv k := by
    apply Fin.ext; dsimp only
    by_cases h0 : k.val = 0
    · rw [h0, zero_add, Nat.mod_eq_of_lt (by omega : n - 1 < n)]
      have h1 : n - 1 + 1 = n := by omega
      rw [h1, Nat.mod_self]
    · have h1 : k.val + n - 1 = (k.val - 1) + n := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : k.val - 1 < n)]
      have h2 : k.val - 1 + 1 = k.val := by omega
      rw [h2, Nat.mod_eq_of_lt k.isLt]

private theorem cyclicShiftMatrix_unitary {d n : ℕ} (hn : 0 < n) :
    cyclicShiftMatrix (d := d) hn * (cyclicShiftMatrix (d := d) hn)ᴴ = 1 ∧
    (cyclicShiftMatrix (d := d) hn)ᴴ * cyclicShiftMatrix (d := d) hn = 1 := by
  let e := shiftIdxEquiv hn
  constructor
  · ext σ τ
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [cyclicShiftMatrix, Matrix.conjTranspose_apply]
    let ρ₀ : Fin n → Fin d := fun k => σ (e k)
    rw [Finset.sum_eq_single ρ₀]
    · have h1 : ∀ k : Fin n, σ ⟨(k.val + 1) % n, Nat.mod_lt _ hn⟩ = ρ₀ k := fun _ => rfl
      rw [if_pos h1]
      by_cases hστ : σ = τ
      · subst hστ; simp [h1]
      · have hnot : ¬ ∀ k : Fin n, τ ⟨(k.val + 1) % n, Nat.mod_lt _ hn⟩ = ρ₀ k := by
          intro hall; apply hστ; funext j
          have h := hall (e.symm j)
          have he : (⟨((e.symm j).val + 1) % n, Nat.mod_lt _ hn⟩ : Fin n) = j := e.apply_symm_apply j
          dsimp only [ρ₀] at h
          rw [he, e.apply_symm_apply] at h
          exact h.symm
        simp [hστ, hnot]
    · intro ρ _ hρ
      have hnot : ¬ ∀ k : Fin n, σ ⟨(k.val + 1) % n, Nat.mod_lt _ hn⟩ = ρ k :=
        fun hall => hρ (funext (fun k => (hall k).symm))
      simp [hnot]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · ext σ τ
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [cyclicShiftMatrix, Matrix.conjTranspose_apply]
    let ρ₀ : Fin n → Fin d := fun k => σ (e.symm k)
    rw [Finset.sum_eq_single ρ₀]
    · have h1 : ∀ k : Fin n, ρ₀ ⟨(k.val + 1) % n, Nat.mod_lt _ hn⟩ = σ k := by
        intro k; dsimp only [ρ₀]; exact congrArg σ (e.symm_apply_apply k)
      rw [if_pos h1]
      by_cases hστ : σ = τ
      · subst hστ; simp [h1]
      · have hnot : ¬ ∀ k : Fin n, ρ₀ ⟨(k.val + 1) % n, Nat.mod_lt _ hn⟩ = τ k := by
          intro hall; apply hστ; funext k
          exact (h1 k).symm.trans (hall k)
        simp [hστ, hnot]
    · intro ρ _ hρ
      have hnot : ¬ ∀ k : Fin n, ρ ⟨(k.val + 1) % n, Nat.mod_lt _ hn⟩ = σ k := by
        intro hall; apply hρ; funext k
        have h := hall (e.symm k)
        have he : (⟨((e.symm k).val + 1) % n, Nat.mod_lt _ hn⟩ : Fin n) = k := e.apply_symm_apply k
        rw [he] at h; exact h
      simp [hnot]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem

private theorem siteZeroUnitary_unitary {d n : ℕ} (hn : 0 < n) {U : Matrix (Fin d) (Fin d) ℂ}
    (h1 : U * Uᴴ = 1) (h2 : Uᴴ * U = 1) :
    siteZeroUnitary hn U * (siteZeroUnitary hn U)ᴴ = 1 ∧
    (siteZeroUnitary hn U)ᴴ * siteZeroUnitary hn U = 1 := by
  let z0 : Fin n := ⟨0, hn⟩
  have hmul : ∀ (A B : Matrix (Fin d) (Fin d) ℂ),
      siteZeroUnitary hn A * siteZeroUnitary hn B = siteZeroUnitary hn (A * B) := by
    intro A B; ext σ τ
    rw [Matrix.mul_apply]; unfold siteZeroUnitary
    by_cases hout : ∀ k : Fin n, k.val ≠ 0 → σ k = τ k
    · rw [if_pos hout, Matrix.mul_apply]
      let S := Finset.univ.image (fun a : Fin d => Function.update σ z0 a)
      rw [← Finset.sum_subset (Finset.subset_univ S)]
      · rw [Finset.sum_image (fun a _ b _ hab => by simpa using congrFun hab z0)]
        refine Finset.sum_congr rfl (fun a _ => ?_)
        have hc1 : ∀ k : Fin n, k.val ≠ 0 → σ k = Function.update σ z0 a k := fun k hk => by
          rw [Function.update_of_ne (fun h => hk (by rw [h]))]
        have hc2 : ∀ k : Fin n, k.val ≠ 0 → Function.update σ z0 a k = τ k := fun k hk => by
          rw [Function.update_of_ne (fun h => hk (by rw [h])), hout k hk]
        rw [if_pos hc1, if_pos hc2, Function.update_self]
      · intro ρ _ hnot
        split_ifs with hc1 _
        · exfalso; apply hnot
          refine Finset.mem_image.mpr ⟨ρ z0, Finset.mem_univ _, ?_⟩
          funext k; by_cases hk : k = z0
          · subst hk; simp
          · rw [Function.update_of_ne hk]; exact hc1 k (fun h => hk (Fin.ext h))
        · simp
        · simp
        · simp
    · rw [if_neg hout]
      push Not at hout; rcases hout with ⟨k, hk0, hne⟩
      refine Finset.sum_eq_zero (fun ρ _ => ?_)
      split_ifs with hA hB
      · exact absurd ((hA k hk0).trans (hB k hk0)) hne
      · exact mul_zero _
      · exact zero_mul _
      · exact zero_mul _
  have hadj : ∀ (A : Matrix (Fin d) (Fin d) ℂ), (siteZeroUnitary hn A)ᴴ = siteZeroUnitary hn Aᴴ := by
    intro A; ext σ τ
    rw [Matrix.conjTranspose_apply]; unfold siteZeroUnitary
    split_ifs with h1' h2' h2'
    · rfl
    · exact absurd (fun k hk => (h1' k hk).symm) h2'
    · exact absurd (fun k hk => (h2' k hk).symm) h1'
    · exact star_zero ℂ
  have hone : siteZeroUnitary hn (1 : Matrix (Fin d) (Fin d) ℂ) = 1 := by
    ext σ τ; unfold siteZeroUnitary; rw [Matrix.one_apply, Matrix.one_apply]
    by_cases hστ : σ = τ
    · subst hστ; simp
    · split_ifs with hout h0
      · exfalso; apply hστ; funext k
        by_cases hk : k.val = 0
        · have : k = z0 := Fin.ext hk; subst this; exact h0
        · exact hout k hk
      · simp [hστ]
      · simp [hστ]
  constructor
  · rw [hadj, hmul, h1, hone]
  · rw [hadj, hmul, h2, hone]

theorem twistedShiftUnitary_unitary (spec : SpinChainSpec) (n : ℕ) (hn : 0 < n)
    (g : OnSiteSymmetry spec) :
    twistedShiftUnitary spec n hn g * (twistedShiftUnitary spec n hn g)ᴴ = 1 ∧
    (twistedShiftUnitary spec n hn g)ᴴ * twistedShiftUnitary spec n hn g = 1 := by
  unfold twistedShiftUnitary
  have hS := cyclicShiftMatrix_unitary (d := spec.d) hn
  have hV := siteZeroUnitary_unitary hn g.hU_mul_conj g.hU_conj_mul
  rw [Matrix.conjTranspose_mul]
  constructor
  · calc siteZeroUnitary hn g.U * cyclicShiftMatrix hn *
          ((cyclicShiftMatrix hn)ᴴ * (siteZeroUnitary hn g.U)ᴴ)
        = siteZeroUnitary hn g.U * (cyclicShiftMatrix hn * (cyclicShiftMatrix hn)ᴴ) *
            (siteZeroUnitary hn g.U)ᴴ := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hS.1, Matrix.mul_one, hV.1]
  · calc (cyclicShiftMatrix hn)ᴴ * (siteZeroUnitary hn g.U)ᴴ *
          (siteZeroUnitary hn g.U * cyclicShiftMatrix hn)
        = (cyclicShiftMatrix hn)ᴴ * ((siteZeroUnitary hn g.U)ᴴ * siteZeroUnitary hn g.U) *
            cyclicShiftMatrix hn := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hV.2, Matrix.mul_one, hS.2]

private theorem cyclicShiftMatrix_conj {d n : ℕ} (hn : 0 < n) (A : LocalObs d n) :
    cyclicShiftMatrix hn * A * (cyclicShiftMatrix hn)ᴴ =
      Matrix.of (fun σ τ => A (fun k => σ ⟨(k.val + 1) % n, Nat.mod_lt _ hn⟩)
                              (fun k => τ ⟨(k.val + 1) % n, Nat.mod_lt _ hn⟩)) := by
  ext σ τ
  rw [Matrix.mul_apply]
  let ρ₁ : Fin n → Fin d := fun k => σ ⟨(k.val + 1) % n, Nat.mod_lt _ hn⟩
  let ρ₂ : Fin n → Fin d := fun k => τ ⟨(k.val + 1) % n, Nat.mod_lt _ hn⟩
  rw [Finset.sum_eq_single ρ₂]
  · rw [Matrix.mul_apply, Finset.sum_eq_single ρ₁]
    · simp [cyclicShiftMatrix, Matrix.conjTranspose_apply, ρ₁, ρ₂]
    · intro ρ _ hρ
      have hnot : ¬ ∀ k : Fin n, σ ⟨(k.val + 1) % n, Nat.mod_lt _ hn⟩ = ρ k :=
        fun hall => hρ (funext (fun k => (hall k).symm))
      simp [cyclicShiftMatrix, hnot]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · intro ρ _ hρ
    have hnot : ¬ ∀ k : Fin n, τ ⟨(k.val + 1) % n, Nat.mod_lt _ hn⟩ = ρ k :=
      fun hall => hρ (funext (fun k => (hall k).symm))
    simp [cyclicShiftMatrix, Matrix.conjTranspose_apply, hnot]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

private theorem cyclicShiftMatrix_conj_embedOnRing {d r n : ℕ} (hn : 0 < n)
    (x : Fin n) (A : LocalObs d r) :
    cyclicShiftMatrix hn * embedOnRing hn x A * (cyclicShiftMatrix hn)ᴴ =
      embedOnRing hn (shiftIdxEquiv hn x) A := by
  rw [cyclicShiftMatrix_conj]
  let e := shiftIdxEquiv hn
  ext σ τ
  unfold embedOnRing
  have hsite : ∀ j : Fin r,
      (⟨((ringSite n hn x j.val).val + 1) % n, Nat.mod_lt _ hn⟩ : Fin n) =
      ringSite n hn (e x) j.val := by
    intro j; apply Fin.ext
    dsimp only [ringSite, e, shiftIdxEquiv, Equiv.coe_fn_mk]
    rw [Nat.mod_add_mod, Nat.mod_add_mod]
    congr 1; omega
  have hiff :
      (∀ k : Fin n, (∀ j : Fin r, ringSite n hn x j.val ≠ k) →
        σ ⟨(k.val + 1) % n, Nat.mod_lt _ hn⟩ = τ ⟨(k.val + 1) % n, Nat.mod_lt _ hn⟩) ↔
      (∀ k : Fin n, (∀ j : Fin r, ringSite n hn (e x) j.val ≠ k) → σ k = τ k) := by
    constructor
    · intro h k hk
      have h' := h (e.symm k) (fun j hj => by
        apply hk j
        rw [← hsite j]
        have h1 : e (ringSite n hn x j.val) = e (e.symm k) := congrArg e hj
        rw [e.apply_symm_apply] at h1
        exact h1)
      have he : (⟨((e.symm k).val + 1) % n, Nat.mod_lt _ hn⟩ : Fin n) = k := e.apply_symm_apply k
      rwa [he] at h'
    · intro h k hk
      apply h (e k)
      intro j hj
      apply hk j
      rw [← hsite j] at hj
      exact e.injective hj
  simp only [Matrix.of_apply]
  by_cases hc : ∀ k : Fin n, (∀ j : Fin r, ringSite n hn (e x) j.val ≠ k) → σ k = τ k
  · rw [if_pos (hiff.mpr hc), if_pos hc]
    congr 1 <;> (funext j; exact congrArg _ (hsite j))
  · rw [if_neg (mt hiff.mp hc), if_neg hc]

private theorem siteZeroUnitary_conj_embedOnRing_of_not_zero {d r n : ℕ} (hn : 0 < n)
    {U : Matrix (Fin d) (Fin d) ℂ} (hU1 : U * Uᴴ = 1) (hU2 : Uᴴ * U = 1)
    (x : Fin n) (hno0 : ∀ j : Fin r, (ringSite n hn x j.val).val ≠ 0) (A : LocalObs d r) :
    siteZeroUnitary hn U * embedOnRing hn x A * (siteZeroUnitary hn U)ᴴ = embedOnRing hn x A := by
  let z0 : Fin n := ⟨0, hn⟩
  have hcomm : siteZeroUnitary hn U * embedOnRing hn x A = embedOnRing hn x A * siteZeroUnitary hn U := by
    ext σ τ
    rw [Matrix.mul_apply, Matrix.mul_apply]
    let S_L := Finset.univ.image (fun a : Fin d => Function.update σ z0 a)
    let S_R := Finset.univ.image (fun a : Fin d => Function.update τ z0 a)
    have hL : ∑ ρ, siteZeroUnitary hn U σ ρ * embedOnRing hn x A ρ τ =
        ∑ a : Fin d, U (σ z0) a * embedOnRing hn x A (Function.update σ z0 a) τ := by
      rw [← Finset.sum_subset (Finset.subset_univ S_L)]
      · rw [Finset.sum_image (fun a _ b _ hab => by simpa using congrFun hab z0)]
        refine Finset.sum_congr rfl (fun a _ => ?_)
        have hc : ∀ k : Fin n, k.val ≠ 0 → σ k = Function.update σ z0 a k := fun k hk => by
          rw [Function.update_of_ne (fun h => hk (by rw [h]))]
        simp only [siteZeroUnitary, if_pos hc, z0, Function.update_self]
      · intro ρ _ hnot
        unfold siteZeroUnitary
        split_ifs with hc
        · exfalso; apply hnot
          refine Finset.mem_image.mpr ⟨ρ z0, Finset.mem_univ _, ?_⟩
          funext k; by_cases hk : k = z0
          · subst hk; simp
          · rw [Function.update_of_ne hk]; exact hc k (fun h => hk (Fin.ext h))
        · simp
    have hR : ∑ ρ, embedOnRing hn x A σ ρ * siteZeroUnitary hn U ρ τ =
        ∑ a : Fin d, embedOnRing hn x A σ (Function.update τ z0 a) * U a (τ z0) := by
      rw [← Finset.sum_subset (Finset.subset_univ S_R)]
      · rw [Finset.sum_image (fun a _ b _ hab => by simpa using congrFun hab z0)]
        refine Finset.sum_congr rfl (fun a _ => ?_)
        have hc : ∀ k : Fin n, k.val ≠ 0 → Function.update τ z0 a k = τ k := fun k hk => by
          rw [Function.update_of_ne (fun h => hk (by rw [h]))]
        simp only [siteZeroUnitary, if_pos hc, z0, Function.update_self]
      · intro ρ _ hnot
        unfold siteZeroUnitary
        split_ifs with hc
        · exfalso; apply hnot
          refine Finset.mem_image.mpr ⟨ρ z0, Finset.mem_univ _, ?_⟩
          funext k; by_cases hk : k = z0
          · subst hk; simp
          · rw [Function.update_of_ne hk]; exact (hc k (fun h => hk (Fin.ext h))).symm
        · simp
    rw [hL, hR]
    by_cases hout : ∀ k : Fin n, k.val ≠ 0 → (∀ j : Fin r, ringSite n hn x j.val ≠ k) → σ k = τ k
    · rw [Finset.sum_eq_single (τ z0), Finset.sum_eq_single (σ z0)]
      · unfold embedOnRing
        have hc1 : ∀ k : Fin n, (∀ j : Fin r, ringSite n hn x j.val ≠ k) → Function.update σ z0 (τ z0) k = τ k := by
          intro k hk; by_cases hk0 : k = z0
          · subst hk0; simp
          · rw [Function.update_of_ne hk0]; exact hout k (fun h => hk0 (Fin.ext h)) hk
        have hc2 : ∀ k : Fin n, (∀ j : Fin r, ringSite n hn x j.val ≠ k) → σ k = Function.update τ z0 (σ z0) k := by
          intro k hk; by_cases hk0 : k = z0
          · subst hk0; simp
          · rw [Function.update_of_ne hk0]; exact hout k (fun h => hk0 (Fin.ext h)) hk
        rw [if_pos hc1, if_pos hc2]
        have harg1 : (fun j : Fin r => Function.update σ z0 (τ z0) (ringSite n hn x j.val)) =
            (fun j : Fin r => σ (ringSite n hn x j.val)) := by
          funext j; rw [Function.update_of_ne (fun h => hno0 j (by rw [h]))]
        have harg2 : (fun j : Fin r => Function.update τ z0 (σ z0) (ringSite n hn x j.val)) =
            (fun j : Fin r => τ (ringSite n hn x j.val)) := by
          funext j; rw [Function.update_of_ne (fun h => hno0 j (by rw [h]))]
        rw [harg1, harg2, mul_comm]
      · intro a _ ha
        unfold embedOnRing
        have hnot : ¬ ∀ k : Fin n, (∀ j : Fin r, ringSite n hn x j.val ≠ k) → σ k = Function.update τ z0 a k := by
          intro hall; apply ha
          have h := hall z0 (fun j hj => hno0 j (by rw [hj]))
          simpa using h.symm
        rw [if_neg hnot, zero_mul]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
      · intro a _ ha
        unfold embedOnRing
        have hnot : ¬ ∀ k : Fin n, (∀ j : Fin r, ringSite n hn x j.val ≠ k) → Function.update σ z0 a k = τ k := by
          intro hall; apply ha
          have h := hall z0 (fun j hj => hno0 j (by rw [hj]))
          simpa using h
        rw [if_neg hnot, mul_zero]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · push Not at hout; rcases hout with ⟨k, hk0, hkj, hne⟩
      have hkz : k ≠ z0 := fun h => hk0 (by rw [h])
      rw [Finset.sum_eq_zero, Finset.sum_eq_zero]
      · intro a _; unfold embedOnRing
        have hnot : ¬ ∀ w : Fin n, (∀ j : Fin r, ringSite n hn x j.val ≠ w) → σ w = Function.update τ z0 a w := by
          intro hall; apply hne; simpa [Function.update_of_ne hkz] using hall k hkj
        rw [if_neg hnot, zero_mul]
      · intro a _; unfold embedOnRing
        have hnot : ¬ ∀ w : Fin n, (∀ j : Fin r, ringSite n hn x j.val ≠ w) → Function.update σ z0 a w = τ w := by
          intro hall; apply hne; simpa [Function.update_of_ne hkz] using hall k hkj
        rw [if_neg hnot, mul_zero]
  rw [hcomm, Matrix.mul_assoc, (siteZeroUnitary_unitary hn hU1 hU2).1, Matrix.mul_one]

private theorem siteZeroUnitary_conj_embedOnRing_of_hit {d r n : ℕ} (hn : 0 < n) (hrn : r ≤ n)
    (U : Matrix (Fin d) (Fin d) ℂ) (x : Fin n) (j₀ : Fin r)
    (h0 : ringSite n hn x j₀.val = ⟨0, hn⟩) (A : LocalObs d r) :
    siteZeroUnitary hn U * embedOnRing hn x A * (siteZeroUnitary hn U)ᴴ =
      embedOnRing hn x (let Uj : LocalObs d r :=
        fun a b => if ∀ j : Fin r, j ≠ j₀ → a j = b j then U (a j₀) (b j₀) else 0
        Uj * A * Ujᴴ) := by
  let z0 : Fin n := ⟨0, hn⟩
  let Uj : LocalObs d r := fun a b => if ∀ j : Fin r, j ≠ j₀ → a j = b j then U (a j₀) (b j₀) else 0
  have hinj : ∀ j₁ j₂ : Fin r, ringSite n hn x j₁.val = ringSite n hn x j₂.val → j₁ = j₂ := by
    intro j₁ j₂ heq
    have hval := congrArg Fin.val heq
    dsimp only [ringSite] at hval
    apply Fin.ext
    have h1 : j₁.val < n := lt_of_lt_of_le j₁.isLt hrn
    have h2 : j₂.val < n := lt_of_lt_of_le j₂.isLt hrn
    have hmod : j₁.val % n = j₂.val % n := by
      have := Nat.ModEq.add_left_cancel' x.val hval
      exact this
    rwa [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hmod
  ext σ τ
  rw [Matrix.mul_apply]
  simp_rw [Matrix.mul_apply]
  let S_σ := Finset.univ.image (fun a : Fin d => Function.update σ z0 a)
  let S_τ := Finset.univ.image (fun b : Fin d => Function.update τ z0 b)
  have hLHS : ∑ ρ₂, (∑ ρ₁, siteZeroUnitary hn U σ ρ₁ * embedOnRing hn x A ρ₁ ρ₂) * (siteZeroUnitary hn U)ᴴ ρ₂ τ =
      ∑ b : Fin d, (∑ a : Fin d, U (σ z0) a *
        embedOnRing hn x A (Function.update σ z0 a) (Function.update τ z0 b)) * star (U (τ z0) b) := by
    rw [← Finset.sum_subset (Finset.subset_univ S_τ)]
    · rw [Finset.sum_image (fun b₁ _ b₂ _ hab => by simpa using congrFun hab z0)]
      refine Finset.sum_congr rfl (fun b _ => ?_)
      have hcτ : ∀ k : Fin n, k.val ≠ 0 → τ k = Function.update τ z0 b k := fun k hk => by
        rw [Function.update_of_ne (fun h => hk (by rw [h]))]
      have hadj : (siteZeroUnitary hn U)ᴴ (Function.update τ z0 b) τ = star (U (τ z0) b) := by
        simp only [Matrix.conjTranspose_apply, siteZeroUnitary, if_pos hcτ, z0, Function.update_self]
      rw [hadj]; congr 1
      rw [← Finset.sum_subset (Finset.subset_univ S_σ)]
      · rw [Finset.sum_image (fun a₁ _ a₂ _ hab => by simpa using congrFun hab z0)]
        refine Finset.sum_congr rfl (fun a _ => ?_)
        have hcσ : ∀ k : Fin n, k.val ≠ 0 → σ k = Function.update σ z0 a k := fun k hk => by
          rw [Function.update_of_ne (fun h => hk (by rw [h]))]
        simp only [siteZeroUnitary, if_pos hcσ, z0, Function.update_self]
      · intro ρ₁ _ hnot
        unfold siteZeroUnitary
        split_ifs with hc
        · exfalso; apply hnot
          refine Finset.mem_image.mpr ⟨ρ₁ z0, Finset.mem_univ _, ?_⟩
          funext k; by_cases hk : k = z0
          · subst hk; simp
          · rw [Function.update_of_ne hk]; exact hc k (fun h => hk (Fin.ext h))
        · simp
    · intro ρ₂ _ hnot
      rw [Matrix.conjTranspose_apply]; unfold siteZeroUnitary
      split_ifs with hc
      · exfalso; apply hnot
        refine Finset.mem_image.mpr ⟨ρ₂ z0, Finset.mem_univ _, ?_⟩
        funext k; by_cases hk : k = z0
        · subst hk; simp
        · rw [Function.update_of_ne hk]; exact hc k (fun h => hk (Fin.ext h))
      · simp
  rw [hLHS]
  unfold embedOnRing
  by_cases hout : ∀ k : Fin n, (∀ j : Fin r, ringSite n hn x j.val ≠ k) → σ k = τ k
  · rw [if_pos hout]
    have hupd_out : ∀ a b : Fin d,
        ∀ k : Fin n, (∀ j : Fin r, ringSite n hn x j.val ≠ k) →
          Function.update σ z0 a k = Function.update τ z0 b k := by
      intro a b k hk
      have hkz : k ≠ z0 := fun h => hk j₀ (h0.trans h.symm)
      rw [Function.update_of_ne hkz, Function.update_of_ne hkz, hout k hk]
    have hL_upd :
        ∑ b : Fin d, (∑ a : Fin d, U (σ z0) a *
          (if ∀ k : Fin n, (∀ j : Fin r, ringSite n hn x j.val ≠ k) →
              Function.update σ z0 a k = Function.update τ z0 b k then
            A (fun j => Function.update σ z0 a (ringSite n hn x j.val))
              (fun j => Function.update τ z0 b (ringSite n hn x j.val))
          else 0)) * star (U (τ z0) b) =
        ∑ b : Fin d, (∑ a : Fin d, U (σ z0) a *
          A (fun j => Function.update σ z0 a (ringSite n hn x j.val))
            (fun j => Function.update τ z0 b (ringSite n hn x j.val))) * star (U (τ z0) b) :=
      Finset.sum_congr rfl (fun b _ => congrArg (· * _)
        (Finset.sum_congr rfl (fun a _ => by rw [if_pos (hupd_out a b)])))
    rw [hL_upd]
    let σ_r : Fin r → Fin d := fun j => σ (ringSite n hn x j.val)
    let τ_r : Fin r → Fin d := fun j => τ (ringSite n hn x j.val)
    have harg_σ : ∀ a : Fin d, (fun j : Fin r => Function.update σ z0 a (ringSite n hn x j.val)) =
        Function.update σ_r j₀ a := by
      intro a; funext j; by_cases hj : j = j₀
      · subst hj; rw [h0, Function.update_self, Function.update_self]
      · have hne : ringSite n hn x j.val ≠ z0 := fun h => hj (hinj j j₀ (h.trans h0.symm))
        rw [Function.update_of_ne hne, Function.update_of_ne hj]
    have harg_τ : ∀ b : Fin d, (fun j : Fin r => Function.update τ z0 b (ringSite n hn x j.val)) =
        Function.update τ_r j₀ b := by
      intro b; funext j; by_cases hj : j = j₀
      · subst hj; rw [h0, Function.update_self, Function.update_self]
      · have hne : ringSite n hn x j.val ≠ z0 := fun h => hj (hinj j j₀ (h.trans h0.symm))
        rw [Function.update_of_ne hne, Function.update_of_ne hj]
    simp_rw [harg_σ, harg_τ]
    symm
    change (Uj * A * Ujᴴ) σ_r τ_r = _
    rw [Matrix.mul_apply]
    let R_σ := Finset.univ.image (fun a : Fin d => Function.update σ_r j₀ a)
    let R_τ := Finset.univ.image (fun b : Fin d => Function.update τ_r j₀ b)
    rw [← Finset.sum_subset (Finset.subset_univ R_τ)]
    · rw [Finset.sum_image (fun b₁ _ b₂ _ hab => by simpa using congrFun hab j₀)]
      refine Finset.sum_congr rfl (fun b _ => ?_)
      have hτ0 : τ_r j₀ = τ z0 := congrArg τ h0
      have hcτ : ∀ j : Fin r, j ≠ j₀ → τ_r j = Function.update τ_r j₀ b j := fun j hj => by
        rw [Function.update_of_ne hj]
      have hadj : Ujᴴ (Function.update τ_r j₀ b) τ_r = star (U (τ z0) b) := by
        rw [Matrix.conjTranspose_apply]; dsimp only [Uj]
        rw [if_pos hcτ, Function.update_self, hτ0]
      rw [hadj]; congr 1
      rw [Matrix.mul_apply, ← Finset.sum_subset (Finset.subset_univ R_σ)]
      · rw [Finset.sum_image (fun a₁ _ a₂ _ hab => by simpa using congrFun hab j₀)]
        refine Finset.sum_congr rfl (fun a _ => ?_)
        have hσ0 : σ_r j₀ = σ z0 := congrArg σ h0
        have hcσ : ∀ j : Fin r, j ≠ j₀ → σ_r j = Function.update σ_r j₀ a j := fun j hj => by
          rw [Function.update_of_ne hj]
        dsimp only [Uj]; rw [if_pos hcσ, Function.update_self, hσ0]
      · intro c _ hnot
        dsimp only [Uj]
        split_ifs with hc
        · exfalso; apply hnot
          refine Finset.mem_image.mpr ⟨c j₀, Finset.mem_univ _, ?_⟩
          funext j; by_cases hj : j = j₀
          · subst hj; simp
          · rw [Function.update_of_ne hj]; exact hc j hj
        · simp
    · intro c _ hnot
      rw [Matrix.conjTranspose_apply]; dsimp only [Uj]
      split_ifs with hc
      · exfalso; apply hnot
        refine Finset.mem_image.mpr ⟨c j₀, Finset.mem_univ _, ?_⟩
        funext j; by_cases hj : j = j₀
        · subst hj; simp
        · rw [Function.update_of_ne hj]; exact hc j hj
      · simp
  · rw [if_neg hout]
    push Not at hout; rcases hout with ⟨k, hkj, hne⟩
    have hkz : k ≠ z0 := fun h => hkj j₀ (h0.trans h.symm)
    refine Finset.sum_eq_zero (fun b _ => mul_eq_zero_of_left (Finset.sum_eq_zero (fun a _ => ?_)) _)
    have hnot : ¬ ∀ w : Fin n, (∀ j : Fin r, ringSite n hn x j.val ≠ w) →
        Function.update σ z0 a w = Function.update τ z0 b w := by
      intro hall; apply hne
      simpa [Function.update_of_ne hkz] using hall k hkj
    rw [if_neg hnot, mul_zero]

/-- `twistedShiftUnitary` commutes with `ringHamiltonian spec n hn g` (for `spec.r ≤ n`). -/
theorem twistedShiftUnitary_conj_ringHamiltonian (spec : SpinChainSpec) (n : ℕ) (hn : 0 < n)
    (hrn : spec.r ≤ n) (g : OnSiteSymmetry spec) :
    twistedShiftUnitary spec n hn g * ringHamiltonian spec n hn g * (twistedShiftUnitary spec n hn g)ᴴ =
      ringHamiltonian spec n hn g := by
  let e := shiftIdxEquiv hn
  have hterm : ∀ x : Fin n,
      twistedShiftUnitary spec n hn g * embedOnRing hn x (twistTerm spec n x g) *
        (twistedShiftUnitary spec n hn g)ᴴ =
      embedOnRing hn (e x) (twistTerm spec n (e x) g) := by
    intro x
    unfold twistedShiftUnitary
    rw [Matrix.conjTranspose_mul]
    have hassoc :
        siteZeroUnitary hn g.U * cyclicShiftMatrix hn * embedOnRing hn x (twistTerm spec n x g) *
          ((cyclicShiftMatrix hn)ᴴ * (siteZeroUnitary hn g.U)ᴴ) =
        siteZeroUnitary hn g.U *
          (cyclicShiftMatrix hn * embedOnRing hn x (twistTerm spec n x g) * (cyclicShiftMatrix hn)ᴴ) *
          (siteZeroUnitary hn g.U)ᴴ := by
      simp only [Matrix.mul_assoc]
    rw [hassoc, cyclicShiftMatrix_conj_embedOnRing]
    by_cases hhit : ∃ j₀ : Fin spec.r, ringSite n hn (e x) j₀.val = ⟨0, hn⟩
    · rcases hhit with ⟨j₀, hj₀⟩
      rw [siteZeroUnitary_conj_embedOnRing_of_hit hn hrn g.U (e x) j₀ hj₀]
      congr 1
      let Uj : LocalObs spec.d spec.r :=
        fun a b => if ∀ j : Fin spec.r, j ≠ j₀ → a j = b j then g.U (a j₀) (b j₀) else 0
      -- Show `Uj * twistUnitary x * ...` equals `twistTerm (e x)`!
      by_cases hxlast : x.val + 1 = n
      · -- Case `x = n - 1`, so `e x = 0`, `j₀ = 0`, and `Uj * twistUnitary (n - 1) = tensorPowerMatrix g.U`!
        have hex0 : (e x).val = 0 := by
          dsimp only [e, shiftIdxEquiv, Equiv.coe_fn_mk]; rw [hxlast, Nat.mod_self]
        have hj0_val : j₀.val = 0 := by
          have h := congrArg Fin.val hj₀
          dsimp only [ringSite] at h
          rw [hex0, zero_add, Nat.mod_eq_of_lt (lt_of_lt_of_le j₀.isLt hrn)] at h
          exact h
        have hUj_mul : Uj * twistUnitary spec.r n x g.U = tensorPowerMatrix spec.r g.U := by
          ext a b; rw [Matrix.mul_apply]
          let S := Finset.univ.image (fun c : Fin spec.d => Function.update a j₀ c)
          rw [← Finset.sum_subset (Finset.subset_univ S)]
          · rw [Finset.sum_image (fun c₁ _ c₂ _ h => by simpa using congrFun h j₀)]
            rw [Finset.sum_eq_single (b j₀)]
            · have hc : ∀ j : Fin spec.r, j ≠ j₀ → a j = Function.update a j₀ (b j₀) j := fun j hj => by
                rw [Function.update_of_ne hj]
              simp only [Uj, if_pos hc, Function.update_self, twistUnitary, tensorPowerMatrix]
              rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀)]
              have hnot_ge : ¬ n ≤ x.val + j₀.val := by omega
              rw [if_neg hnot_ge, Function.update_self, if_pos rfl, one_mul]
              rw [← Finset.mul_prod_erase Finset.univ (fun j => g.U (a j) (b j)) (Finset.mem_univ j₀)]
              congr 1
              refine Finset.prod_congr rfl (fun j hj => ?_)
              have hjne : j ≠ j₀ := (Finset.mem_erase.mp hj).1
              have hjpos : 0 < j.val := by
                by_contra h0'; apply hjne; apply Fin.ext; omega
              have hge : n ≤ x.val + j.val := by omega
              rw [if_pos hge, Function.update_of_ne hjne]
            · intro c _ hc
              have hnot_ge : ¬ n ≤ x.val + j₀.val := by omega
              have hprod0 : twistUnitary spec.r n x g.U (Function.update a j₀ c) b = 0 := by
                unfold twistUnitary
                refine Finset.prod_eq_zero (Finset.mem_univ j₀) ?_
                rw [if_neg hnot_ge, Function.update_self, if_neg hc]
              rw [hprod0, mul_zero]
            · intro hmem; exact absurd (Finset.mem_univ _) hmem
          · intro c _ hnot
            dsimp only [Uj]; split_ifs with hc
            · exfalso; apply hnot
              refine Finset.mem_image.mpr ⟨c j₀, Finset.mem_univ _, ?_⟩
              funext j; by_cases hj : j = j₀
              · subst hj; simp
              · rw [Function.update_of_ne hj]; exact hc j hj
            · simp
        have htw0 : twistUnitary spec.r n (e x) g.U = 1 := by
          ext a b; unfold twistUnitary; rw [Matrix.one_apply]
          have hlt : ∀ j : Fin spec.r, ¬ n ≤ (e x).val + j.val := fun j => by
            have := lt_of_lt_of_le j.isLt hrn; omega
          have hprod_eq : (∏ j : Fin spec.r,
              if n ≤ (e x).val + j.val then g.U (a j) (b j) else if a j = b j then 1 else 0) =
              ∏ j : Fin spec.r, if a j = b j then 1 else 0 :=
            Finset.prod_congr rfl (fun j _ => if_neg (hlt j))
          rw [hprod_eq]
          by_cases hab : a = b
          · subst hab; rw [if_pos rfl]
            exact Finset.prod_eq_one (fun j _ => if_pos rfl)
          · rw [if_neg hab]
            obtain ⟨j, hj⟩ := Function.ne_iff.mp hab
            exact Finset.prod_eq_zero (Finset.mem_univ j) (if_neg hj)
        unfold twistTerm
        rw [htw0, Matrix.one_mul, Matrix.conjTranspose_one, Matrix.mul_one]
        calc Uj * (twistUnitary spec.r n x g.U * spec.p * (twistUnitary spec.r n x g.U)ᴴ) * Ujᴴ
            = (Uj * twistUnitary spec.r n x g.U) * spec.p * (Uj * twistUnitary spec.r n x g.U)ᴴ := by
                rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
          _ = tensorPowerMatrix spec.r g.U * spec.p * (tensorPowerMatrix spec.r g.U)ᴴ := by rw [hUj_mul]
          _ = spec.p := g.hU_preserves
      · -- Case `x.val + 1 < n`, so `(e x).val = x.val + 1` and `j₀` is the unique index with `x.val + 1 + j₀.val = n`!
        have hex : (e x).val = x.val + 1 := by
          have := x.isLt
          dsimp only [e, shiftIdxEquiv, Equiv.coe_fn_mk]; exact Nat.mod_eq_of_lt (by omega)
        have hj0_sum : (e x).val + j₀.val = n := by
          have h := congrArg Fin.val hj₀
          dsimp only [ringSite] at h
          have hxlt := x.isLt
          have hlt : (e x).val + j₀.val < 2 * n := by have := lt_of_lt_of_le j₀.isLt hrn; omega
          have hpos : 0 < (e x).val + j₀.val := by omega
          have hdvd : n ∣ ((e x).val + j₀.val) := Nat.dvd_of_mod_eq_zero h
          rcases hdvd with ⟨q, hq⟩
          have hq1 : q = 1 := by nlinarith
          rw [hq, hq1, mul_one]
        have hUj_mul : Uj * twistUnitary spec.r n x g.U = twistUnitary spec.r n (e x) g.U := by
          ext a b; rw [Matrix.mul_apply]
          let S := Finset.univ.image (fun c : Fin spec.d => Function.update a j₀ c)
          rw [← Finset.sum_subset (Finset.subset_univ S)]
          · rw [Finset.sum_image (fun c₁ _ c₂ _ h => by simpa using congrFun h j₀)]
            rw [Finset.sum_eq_single (b j₀)]
            · have hc : ∀ j : Fin spec.r, j ≠ j₀ → a j = Function.update a j₀ (b j₀) j := fun j hj => by
                rw [Function.update_of_ne hj]
              simp only [Uj, if_pos hc, Function.update_self, twistUnitary]
              rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀)]
              have hnot_ge : ¬ n ≤ x.val + j₀.val := by omega
              rw [if_neg hnot_ge, Function.update_self, if_pos rfl, one_mul]
              rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀)]
              have hge0 : n ≤ (e x).val + j₀.val := by omega
              rw [if_pos hge0]
              congr 1
              refine Finset.prod_congr rfl (fun j hj => ?_)
              have hjne : j ≠ j₀ := (Finset.mem_erase.mp hj).1
              have hval_ne : j.val ≠ j₀.val := fun h => hjne (Fin.ext h)
              have hiff_ge : n ≤ x.val + j.val ↔ n ≤ (e x).val + j.val := by omega
              rw [Function.update_of_ne hjne]
              by_cases hge : n ≤ x.val + j.val
              · rw [if_pos hge, if_pos (hiff_ge.mp hge)]
              · rw [if_neg hge, if_neg (mt hiff_ge.mpr hge)]
            · intro c _ hc
              have hnot_ge : ¬ n ≤ x.val + j₀.val := by omega
              have hprod0 : twistUnitary spec.r n x g.U (Function.update a j₀ c) b = 0 := by
                unfold twistUnitary
                refine Finset.prod_eq_zero (Finset.mem_univ j₀) ?_
                rw [if_neg hnot_ge, Function.update_self, if_neg hc]
              rw [hprod0, mul_zero]
            · intro hmem; exact absurd (Finset.mem_univ _) hmem
          · intro c _ hnot
            dsimp only [Uj]; split_ifs with hc
            · exfalso; apply hnot
              refine Finset.mem_image.mpr ⟨c j₀, Finset.mem_univ _, ?_⟩
              funext j; by_cases hj : j = j₀
              · subst hj; simp
              · rw [Function.update_of_ne hj]; exact hc j hj
            · simp
        unfold twistTerm
        calc Uj * (twistUnitary spec.r n x g.U * spec.p * (twistUnitary spec.r n x g.U)ᴴ) * Ujᴴ
            = (Uj * twistUnitary spec.r n x g.U) * spec.p * (Uj * twistUnitary spec.r n x g.U)ᴴ := by
                rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
          _ = twistUnitary spec.r n (e x) g.U * spec.p * (twistUnitary spec.r n (e x) g.U)ᴴ := by rw [hUj_mul]
    · -- Case `0 ∉ {e x + j | j < r}`: neither `x` nor `e x` hits the cut at `0`!
      push Not at hhit
      have hno0 : ∀ j : Fin spec.r, (ringSite n hn (e x) j.val).val ≠ 0 :=
        fun j h => hhit j (Fin.ext h)
      rw [siteZeroUnitary_conj_embedOnRing_of_not_zero hn g.hU_mul_conj g.hU_conj_mul (e x) hno0]
      congr 1
      have hxlt : x.val + 1 < n := by
        by_contra hge
        have := x.isLt
        have hxlast : x.val + 1 = n := by omega
        apply hno0 ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one spec.hr⟩
        dsimp only [ringSite, e, shiftIdxEquiv, Equiv.coe_fn_mk]; rw [hxlast, Nat.mod_self, zero_add, Nat.zero_mod]
      have hex : (e x).val = x.val + 1 := by
        dsimp only [e, shiftIdxEquiv, Equiv.coe_fn_mk]; exact Nat.mod_eq_of_lt hxlt
      have htw_eq : twistUnitary spec.r n x g.U = twistUnitary spec.r n (e x) g.U := by
        ext a b; unfold twistUnitary
        refine Finset.prod_congr rfl (fun j _ => ?_)
        have hneq_n : (e x).val + j.val ≠ n := by
          intro hsum
          apply hno0 j
          dsimp only [ringSite]; rw [hsum, Nat.mod_self]
        have hiff : n ≤ x.val + j.val ↔ n ≤ (e x).val + j.val := by omega
        by_cases hge : n ≤ x.val + j.val
        · rw [if_pos hge, if_pos (hiff.mp hge)]
        · rw [if_neg hge, if_neg (mt hiff.mpr hge)]
      unfold twistTerm; rw [htw_eq]
  unfold ringHamiltonian
  rw [Matrix.mul_sum, Matrix.sum_mul]
  simp_rw [hterm]
  exact Fintype.sum_equiv e (fun x => embedOnRing hn (e x) (twistTerm spec n (e x) g))
    (fun y => embedOnRing hn y (twistTerm spec n y g)) (fun _ => rfl)

private theorem twistedShiftUnitary_conj_embedRingWindow (spec : SpinChainSpec)
    {len n : ℕ} (hn : 0 < n) (g : OnSiteSymmetry spec)
    (off : ℕ) (hbound : off + 1 + len ≤ n) (A : LocalObs spec.d len) :
    twistedShiftUnitary spec n hn g * embedRingWindow off (by omega) A *
      (twistedShiftUnitary spec n hn g)ᴴ =
      embedRingWindow (off + 1) hbound A := by
  have hS_win :
      cyclicShiftMatrix hn * embedRingWindow off (by omega) A * (cyclicShiftMatrix hn)ᴴ =
        embedRingWindow (off + 1) hbound A := by
    rw [cyclicShiftMatrix_conj]
    let e := shiftIdxEquiv hn
    ext σ τ
    unfold embedRingWindow
    have hiff :
        (∀ k : Fin n, (k.val < off ∨ off + len ≤ k.val) →
          σ ⟨(k.val + 1) % n, Nat.mod_lt _ hn⟩ = τ ⟨(k.val + 1) % n, Nat.mod_lt _ hn⟩) ↔
        (∀ k : Fin n, (k.val < off + 1 ∨ off + 1 + len ≤ k.val) → σ k = τ k) := by
      constructor
      · intro h k hk
        have hsymm_val : (e.symm k).val = (k.val + n - 1) % n := rfl
        have h' := h (e.symm k) (by
          rw [hsymm_val]
          have := k.isLt
          by_cases hk0 : k.val = 0
          · rw [hk0, zero_add, Nat.mod_eq_of_lt (by omega : n - 1 < n)]; right; omega
          · have h1 : k.val + n - 1 = (k.val - 1) + n := by omega
            rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : k.val - 1 < n)]; omega)
        have he : (⟨((e.symm k).val + 1) % n, Nat.mod_lt _ hn⟩ : Fin n) = k := e.apply_symm_apply k
        rwa [he] at h'
      · intro h k hk
        apply h (e k)
        have hval : (e k).val = (k.val + 1) % n := rfl
        rw [hval]
        have := k.isLt
        by_cases hkl : k.val + 1 < n
        · rw [Nat.mod_eq_of_lt hkl]; omega
        · have hkn : k.val + 1 = n := by omega
          rw [hkn, Nat.mod_self]; left; omega
    simp only [Matrix.of_apply]
    by_cases hc : ∀ k : Fin n, (k.val < off + 1 ∨ off + 1 + len ≤ k.val) → σ k = τ k
    · rw [if_pos (hiff.mpr hc), if_pos hc]
      congr 1 <;> (funext j; congr 1; apply Fin.ext; dsimp only; have := j.isLt; rw [Nat.mod_eq_of_lt (by omega)]; omega)
    · rw [if_neg (mt hiff.mp hc), if_neg hc]
  have hV_win :
      siteZeroUnitary hn g.U * embedRingWindow (off + 1) hbound A * (siteZeroUnitary hn g.U)ᴴ =
        embedRingWindow (off + 1) hbound A := by
    cases len with
    | zero =>
      have hsc : embedRingWindow (off + 1) hbound A = A Fin.elim0 Fin.elim0 • (1 : LocalObs spec.d n) := by
        ext σ τ; unfold embedRingWindow; rw [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
        have hiff : (∀ k : Fin n, (k.val < off + 1 ∨ off + 1 + 0 ≤ k.val) → σ k = τ k) ↔ σ = τ := by
          constructor
          · intro h; funext k; exact h k (by omega)
          · intro h k _; rw [h]
        by_cases hστ : σ = τ
        · subst hστ; rw [if_pos (hiff.mpr rfl), if_pos rfl, mul_one]
          congr 1 <;> (funext j; exact Fin.elim0 j)
        · rw [if_neg (mt hiff.mp hστ), if_neg hστ, mul_zero]
      rw [hsc, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
        (siteZeroUnitary_unitary hn g.hU_mul_conj g.hU_conj_mul).1]
    | succ len' =>
      have hoff1 : off + 1 < n := by omega
      have heq : embedRingWindow (off + 1) hbound A = embedOnRing hn ⟨off + 1, hoff1⟩ A := by
        ext σ τ; unfold embedRingWindow embedOnRing
        have hsite : ∀ j : Fin (len' + 1), ringSite n hn ⟨off + 1, hoff1⟩ j.val = ⟨off + 1 + j.val, by have := j.isLt; omega⟩ := by
          intro j; apply Fin.ext; dsimp only [ringSite]; exact Nat.mod_eq_of_lt (by have := j.isLt; omega)
        have hiff : (∀ k : Fin n, (k.val < off + 1 ∨ off + 1 + (len' + 1) ≤ k.val) → σ k = τ k) ↔
            (∀ k : Fin n, (∀ j : Fin (len' + 1), ringSite n hn ⟨off + 1, hoff1⟩ j.val ≠ k) → σ k = τ k) := by
          constructor
          · intro h k hk; apply h k
            by_contra hnot; push Not at hnot
            exact hk ⟨k.val - (off + 1), by omega⟩ (by rw [hsite]; apply Fin.ext; dsimp only; omega)
          · intro h k hk; apply h k; intro j hj
            rw [hsite] at hj; have := congrArg Fin.val hj; dsimp only at this; have := j.isLt; omega
        by_cases hc : ∀ k : Fin n, (k.val < off + 1 ∨ off + 1 + (len' + 1) ≤ k.val) → σ k = τ k
        · rw [if_pos hc, if_pos (hiff.mp hc)]
          congr 1 <;> (funext j; rw [hsite])
        · rw [if_neg hc, if_neg (mt hiff.mpr hc)]
      rw [heq]
      refine siteZeroUnitary_conj_embedOnRing_of_not_zero hn g.hU_mul_conj g.hU_conj_mul ⟨off + 1, hoff1⟩ (fun j => ?_) A
      dsimp only [ringSite]; have := j.isLt; rw [Nat.mod_eq_of_lt (by omega)]; omega
  unfold twistedShiftUnitary
  rw [Matrix.conjTranspose_mul]
  calc siteZeroUnitary hn g.U * cyclicShiftMatrix hn * embedRingWindow off (by omega) A *
        ((cyclicShiftMatrix hn)ᴴ * (siteZeroUnitary hn g.U)ᴴ)
      = siteZeroUnitary hn g.U *
          (cyclicShiftMatrix hn * embedRingWindow off (by omega) A * (cyclicShiftMatrix hn)ᴴ) *
          (siteZeroUnitary hn g.U)ᴴ := by simp only [Matrix.mul_assoc]
    _ = embedRingWindow (off + 1) hbound A := by rw [hS_win, hV_win]

theorem twistedShiftUnitary_pow_conj_embedRingWindow (spec : SpinChainSpec)
    {len n : ℕ} (hn : 0 < n) (g : OnSiteSymmetry spec)
    (off k : ℕ) (hbound : off + k + len ≤ n) (A : LocalObs spec.d len) :
    (twistedShiftUnitary spec n hn g ^ k) * embedRingWindow off (by omega) A *
      (twistedShiftUnitary spec n hn g ^ k)ᴴ =
      embedRingWindow (off + k) hbound A := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Matrix.conjTranspose_mul]
    calc twistedShiftUnitary spec n hn g * twistedShiftUnitary spec n hn g ^ k *
          embedRingWindow off (by omega) A *
          ((twistedShiftUnitary spec n hn g ^ k)ᴴ * (twistedShiftUnitary spec n hn g)ᴴ)
        = twistedShiftUnitary spec n hn g *
            (twistedShiftUnitary spec n hn g ^ k * embedRingWindow off (by omega) A *
              (twistedShiftUnitary spec n hn g ^ k)ᴴ) *
            (twistedShiftUnitary spec n hn g)ᴴ := by simp only [Matrix.mul_assoc]
      _ = twistedShiftUnitary spec n hn g * embedRingWindow (off + k) (by omega) A *
            (twistedShiftUnitary spec n hn g)ᴴ := by rw [ih (by omega)]
      _ = embedRingWindow (off + (k + 1)) hbound A := by
            have h1 := twistedShiftUnitary_conj_embedRingWindow spec hn g (off + k) (by omega) A
            rw [h1]
            ext σ τ; simp [embedRingWindow, Nat.add_assoc]

/-- Given any Hermitian `H` (`2 ≤ Fintype.card ι`) and a unitary `T` commuting with `H`,
there exist two orthonormal joint eigenvectors `ψ : Fin 2 → (ι → ℂ)` of `H` and `T` with
`H`-eigenvalues `e₀ = eigenvalues₀ (card - 1)`, `e₁ = eigenvalues₀ (card - 2)` and unimodular
`T`-eigenvalues `lam : Fin 2 → ℂ`. -/
theorem exists_two_joint_eigenvectors {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H T : Matrix ι ι ℂ} (hH : H.IsHermitian) (hcard : 2 ≤ Fintype.card ι)
    (hT1 : T * Tᴴ = 1) (hT2 : Tᴴ * T = 1) (hcomm : T * H = H * T) :
    let e0 : ℝ := hH.eigenvalues₀ ⟨Fintype.card ι - 1, by omega⟩
    let e1 : ℝ := hH.eigenvalues₀ ⟨Fintype.card ι - 2, by omega⟩
    ∃ (ψ : Fin 2 → (ι → ℂ)) (lam : Fin 2 → ℂ),
      (∀ i j : Fin 2, star (ψ i) ⬝ᵥ ψ j = if i = j then 1 else 0) ∧
      (H *ᵥ ψ 0 = (e0 : ℂ) • ψ 0) ∧
      (H *ᵥ ψ 1 = (e1 : ℂ) • ψ 1) ∧
      (∀ i : Fin 2, T *ᵥ ψ i = lam i • ψ i) ∧
      (∀ i : Fin 2, ‖lam i‖ = 1) := by
  let e0 : ℝ := hH.eigenvalues₀ ⟨Fintype.card ι - 1, by omega⟩
  let e1 : ℝ := hH.eigenvalues₀ ⟨Fintype.card ι - 2, by omega⟩
  -- Helper: on any nontrivial `T`-invariant subspace `W` of `ι → ℂ`, `T` has a unit eigenvector in `W`!
  have hex_unit_eig : ∀ (W : Submodule ℂ (ι → ℂ)),
      (∃ w ∈ W, w ≠ 0) →
      (∀ w ∈ W, T *ᵥ w ∈ W) →
      ∃ (u : ι → ℂ) (c : ℂ), u ∈ W ∧ star u ⬝ᵥ u = 1 ∧ T *ᵥ u = c • u ∧ ‖c‖ = 1 := by
    intro W ⟨w₀, hw₀W, hw₀_ne⟩ hWinv
    let fT : Module.End ℂ W :=
      { toFun := fun v => ⟨T *ᵥ v.1, hWinv v.1 v.2⟩
        map_add' := fun x y => Subtype.ext (Matrix.mulVec_add T x.1 y.1)
        map_smul' := fun c x => Subtype.ext (Matrix.mulVec_smul T c x.1) }
    have : Nontrivial W := ⟨⟨⟨w₀, hw₀W⟩, ⟨0, W.zero_mem⟩, fun h => hw₀_ne (congrArg Subtype.val h)⟩⟩
    obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue fT
    obtain ⟨v, hv_mem, hv_ne⟩ := hc.exists_hasEigenvector
    have hv_eq : T *ᵥ v.1 = c • v.1 := by
      have h1 : fT v = c • v := Module.End.mem_eigenspace_iff.mp hv_mem
      exact congrArg Subtype.val h1
    have hv1_ne : v.1 ≠ 0 := fun h => hv_ne (Subtype.ext h)
    have hnorm_pos : 0 < ∑ x : ι, ‖v.1 x‖ ^ 2 := by
      obtain ⟨x, hx⟩ := Function.ne_iff.mp hv1_ne
      exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨x, Finset.mem_univ _, sq_pos_of_pos (norm_pos_iff.mpr hx)⟩
    let r : ℝ := Real.sqrt (∑ x : ι, ‖v.1 x‖ ^ 2)
    have hr_pos : 0 < r := Real.sqrt_pos.mpr hnorm_pos
    let u : ι → ℂ := ((r⁻¹ : ℝ) : ℂ) • v.1
    have huW : u ∈ W := W.smul_mem _ v.2
    have hu1 : star u ⬝ᵥ u = 1 := by
      have hsq : ∑ x : ι, ‖u x‖ ^ 2 = 1 := by
        simp only [u, Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hr_pos), mul_pow, ← Finset.mul_sum, inv_pow]
        dsimp only [r]
        rw [Real.sq_sqrt (le_of_lt hnorm_pos)]
        exact inv_mul_cancel₀ (ne_of_gt hnorm_pos)
      have hC : ((∑ x : ι, ‖u x‖ ^ 2 : ℝ) : ℂ) = 1 := by exact_mod_cast hsq
      rw [Complex.ofReal_sum] at hC; rw [← hC]
      simp only [dotProduct, Pi.star_apply]
      refine Finset.sum_congr rfl (fun x _ => by rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow])
    have huT : T *ᵥ u = c • u := by
      dsimp only [u]; rw [Matrix.mulVec_smul, hv_eq, smul_comm]
    have hc1 : ‖c‖ = 1 := by
      have hnorm_eq : star (T *ᵥ u) ⬝ᵥ (T *ᵥ u) = 1 := by
        rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hT2,
          Matrix.one_mulVec, hu1]
      rw [huT, star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
        hu1, mul_one, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow] at hnorm_eq
      have hsq : ‖c‖ ^ 2 = 1 := by exact_mod_cast hnorm_eq
      nlinarith [norm_nonneg c]
    exact ⟨u, c, huW, hu1, huT, hc1⟩
  -- Build two orthonormal `H`-eigenvectors `b0, b1` with eigenvalues `e0, e1` from `hH.eigenvectorBasis`.
  let equiv := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))
  let k0 : Fin (Fintype.card ι) := ⟨Fintype.card ι - 1, by omega⟩
  let k1 : Fin (Fintype.card ι) := ⟨Fintype.card ι - 2, by omega⟩
  let b0 : ι → ℂ := (hH.eigenvectorBasis (equiv k0)).ofLp
  let b1 : ι → ℂ := (hH.eigenvectorBasis (equiv k1)).ofLp
  have hb_eig : ∀ k : Fin (Fintype.card ι),
      H *ᵥ (hH.eigenvectorBasis (equiv k)).ofLp = ((hH.eigenvalues₀ k : ℝ) : ℂ) • (hH.eigenvectorBasis (equiv k)).ofLp := by
    intro k
    have h := hH.mulVec_eigenvectorBasis (equiv k)
    have heq : hH.eigenvalues (equiv k) = hH.eigenvalues₀ k := by
      simp [Matrix.IsHermitian.eigenvalues, equiv]
    rw [heq] at h
    ext x
    have hx := congrFun h x
    simpa [Pi.smul_apply, Complex.real_smul] using hx
  have hb0_eig : H *ᵥ b0 = (e0 : ℂ) • b0 := hb_eig k0
  have hb1_eig : H *ᵥ b1 = (e1 : ℂ) • b1 := hb_eig k1
  have hb_ortho : ∀ k k' : Fin (Fintype.card ι),
      star (hH.eigenvectorBasis (equiv k)).ofLp ⬝ᵥ (hH.eigenvectorBasis (equiv k')).ofLp =
        if k = k' then 1 else 0 := by
    intro k k'
    have h := orthonormal_iff_ite.mp hH.eigenvectorBasis.orthonormal (equiv k) (equiv k')
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at h
    have heq : equiv k = equiv k' ↔ k = k' := equiv.apply_eq_iff_eq
    simpa [heq, dotProduct, mul_comm] using h
  have hb0_ne : b0 ≠ 0 := by
    intro h0
    have h1 := hb_ortho k0 k0
    rw [if_pos rfl] at h1
    change star b0 ⬝ᵥ b0 = 1 at h1
    rw [h0, star_zero, zero_dotProduct] at h1
    exact zero_ne_one h1
  have hb1_ne : b1 ≠ 0 := by
    intro h0
    have h1 := hb_ortho k1 k1
    rw [if_pos rfl] at h1
    change star b1 ⬝ᵥ b1 = 1 at h1
    rw [h0, star_zero, zero_dotProduct] at h1
    exact zero_ne_one h1
  have hk_ne : k0 ≠ k1 := by intro h; have := congrArg Fin.val h; dsimp only [k0, k1] at this; omega
  have hb01_ortho : star b0 ⬝ᵥ b1 = 0 := by
    have h1 := hb_ortho k0 k1
    rw [if_neg hk_ne] at h1
    exact h1
  -- Define eigenspace `W_e = ker(H - e I)`.
  let eigSpace (e : ℝ) : Submodule ℂ (ι → ℂ) :=
    { carrier := { v | H *ᵥ v = (e : ℂ) • v }
      add_mem' := fun {x y} hx hy => by
        change H *ᵥ (x + y) = (e : ℂ) • (x + y)
        rw [Matrix.mulVec_add, hx, hy, smul_add]
      zero_mem' := by change H *ᵥ 0 = (e : ℂ) • 0; rw [Matrix.mulVec_zero, smul_zero]
      smul_mem' := fun c x hx => by
        change H *ᵥ (c • x) = (e : ℂ) • (c • x)
        rw [Matrix.mulVec_smul, hx, smul_comm] }
  have heig_inv : ∀ e : ℝ, ∀ w ∈ eigSpace e, T *ᵥ w ∈ eigSpace e := by
    intro e w hw
    change H *ᵥ (T *ᵥ w) = (e : ℂ) • (T *ᵥ w)
    rw [Matrix.mulVec_mulVec, ← hcomm, ← Matrix.mulVec_mulVec, hw, Matrix.mulVec_smul]
  -- Pick `ψ0 ∈ eigSpace e0` as a unit `T`-eigenvector.
  obtain ⟨ψ0, lam0, hψ0_mem, hψ0_1, hψ0_T, hlam0_1⟩ :=
    hex_unit_eig (eigSpace e0) ⟨b0, hb0_eig, hb0_ne⟩ (heig_inv e0)
  by_cases he01 : e0 = e1
  · -- Degenerate case `e0 = e1`: pick `ψ1 ∈ eigSpace e0 ∩ {w | ⟨ψ0, w⟩ = 0}`!
    let W1 : Submodule ℂ (ι → ℂ) :=
      { carrier := { w | w ∈ eigSpace e0 ∧ star ψ0 ⬝ᵥ w = 0 }
        add_mem' := fun {x y} hx hy => ⟨(eigSpace e0).add_mem hx.1 hy.1, by rw [dotProduct_add, hx.2, hy.2, add_zero]⟩
        zero_mem' := ⟨(eigSpace e0).zero_mem, by simp⟩
        smul_mem' := fun c x hx => ⟨(eigSpace e0).smul_mem c hx.1, by rw [dotProduct_smul, hx.2, smul_zero]⟩ }
    have hW1_inv : ∀ w ∈ W1, T *ᵥ w ∈ W1 := by
      intro w hw
      refine ⟨heig_inv e0 w hw.1, ?_⟩
      have hTstar : Tᴴ *ᵥ ψ0 = star lam0 • ψ0 := by
        have h1 := congrArg (fun v => Tᴴ *ᵥ v) hψ0_T
        rw [Matrix.mulVec_mulVec, hT2, Matrix.one_mulVec, Matrix.mulVec_smul] at h1
        have h2 := congrArg (fun v => star lam0 • v) h1.symm
        have hl2 : star lam0 * lam0 = 1 := by
          rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, hlam0_1]; simp
        rw [smul_smul, hl2, one_smul] at h2
        exact h2
      calc star ψ0 ⬝ᵥ (T *ᵥ w)
          = (star ψ0 ᵥ* T) ⬝ᵥ w := Matrix.dotProduct_mulVec _ _ _
        _ = star (Tᴴ *ᵥ ψ0) ⬝ᵥ w := by
            congr 1; rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose]
        _ = lam0 * (star ψ0 ⬝ᵥ w) := by rw [hTstar, star_smul, star_star, smul_dotProduct, smul_eq_mul]
        _ = 0 := by rw [hw.2, mul_zero]
    -- Show `W1` is nontrivial: `b0` and `b1` are orthogonal unit vectors in `eigSpace e0`, so at least one
    -- of `b0 - ⟨ψ0, b0⟩ ψ0` or `b1 - ⟨ψ0, b1⟩ ψ0` is nonzero!
    have hW1_nontriv : ∃ w ∈ W1, w ≠ 0 := by
      let w0 := b0 - (star ψ0 ⬝ᵥ b0) • ψ0
      let w1 := b1 - (star ψ0 ⬝ᵥ b1) • ψ0
      have hw0W : w0 ∈ W1 := by
        refine ⟨(eigSpace e0).sub_mem hb0_eig ((eigSpace e0).smul_mem _ hψ0_mem), ?_⟩
        rw [dotProduct_sub, dotProduct_smul, smul_eq_mul, hψ0_1, mul_one, sub_self]
      have hw1W : w1 ∈ W1 := by
        refine ⟨(eigSpace e0).sub_mem (by rwa [he01]) ((eigSpace e0).smul_mem _ hψ0_mem), ?_⟩
        rw [dotProduct_sub, dotProduct_smul, smul_eq_mul, hψ0_1, mul_one, sub_self]
      by_cases h0z : w0 = 0
      · refine ⟨w1, hw1W, ?_⟩
        intro h1z
        have hb0_eq : b0 = (star ψ0 ⬝ᵥ b0) • ψ0 := sub_eq_zero.mp h0z
        have hb1_eq : b1 = (star ψ0 ⬝ᵥ b1) • ψ0 := sub_eq_zero.mp h1z
        have hc0 : star ψ0 ⬝ᵥ b0 ≠ 0 := fun hc => hb0_ne (by rw [hb0_eq, hc, zero_smul])
        have hc1 : star ψ0 ⬝ᵥ b1 ≠ 0 := fun hc => hb1_ne (by rw [hb1_eq, hc, zero_smul])
        have hdot : star b0 ⬝ᵥ b1 = star (star ψ0 ⬝ᵥ b0) * (star ψ0 ⬝ᵥ b1) := by
          conv_lhs => rw [hb0_eq, hb1_eq]
          rw [star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, hψ0_1, mul_one]
        rw [hb01_ortho] at hdot
        rcases mul_eq_zero.mp hdot.symm with h | h
        · exact hc0 (star_eq_zero.mp h)
        · exact hc1 h
      · exact ⟨w0, hw0W, h0z⟩
    obtain ⟨ψ1, lam1, hψ1_mem, hψ1_1, hψ1_T, hlam1_1⟩ := hex_unit_eig W1 hW1_nontriv hW1_inv
    refine ⟨![ψ0, ψ1], ![lam0, lam1], ?_, hψ0_mem, by change H *ᵥ ψ1 = (e1 : ℂ) • ψ1; rw [← he01]; exact hψ1_mem.1, ?_, ?_⟩
    · intro i j
      match i, j with
      | ⟨0, _⟩, ⟨0, _⟩ => simpa using hψ0_1
      | ⟨0, _⟩, ⟨1, _⟩ => simpa using hψ1_mem.2
      | ⟨1, _⟩, ⟨0, _⟩ =>
        have h := congrArg star hψ1_mem.2
        have hsym : star (star ψ0 ⬝ᵥ ψ1) = star ψ1 ⬝ᵥ ψ0 := by
          simp [dotProduct, star_sum, star_mul, mul_comm]
        rw [hsym, star_zero] at h; simpa using h
      | ⟨1, _⟩, ⟨1, _⟩ => simpa using hψ1_1
    · intro i; match i with | ⟨0, _⟩ => exact hψ0_T | ⟨1, _⟩ => exact hψ1_T
    · intro i; match i with | ⟨0, _⟩ => exact hlam0_1 | ⟨1, _⟩ => exact hlam1_1
  · -- Non-degenerate case `e0 ≠ e1`: `ψ1 ∈ eigSpace e1` is automatically orthogonal to `ψ0 ∈ eigSpace e0`!
    obtain ⟨ψ1, lam1, hψ1_mem, hψ1_1, hψ1_T, hlam1_1⟩ :=
      hex_unit_eig (eigSpace e1) ⟨b1, hb1_eig, hb1_ne⟩ (heig_inv e1)
    have hortho : star ψ0 ⬝ᵥ ψ1 = 0 := by
      have h1 : star ψ0 ⬝ᵥ (H *ᵥ ψ1) = (e1 : ℂ) * (star ψ0 ⬝ᵥ ψ1) := by
        rw [hψ1_mem, dotProduct_smul, smul_eq_mul]
      have h2 : star ψ0 ⬝ᵥ (H *ᵥ ψ1) = (e0 : ℂ) * (star ψ0 ⬝ᵥ ψ1) := by
        calc star ψ0 ⬝ᵥ (H *ᵥ ψ1)
            = (star ψ0 ᵥ* H) ⬝ᵥ ψ1 := Matrix.dotProduct_mulVec _ _ _
          _ = star (H *ᵥ ψ0) ⬝ᵥ ψ1 := by rw [Matrix.star_mulVec, hH.eq]
          _ = (e0 : ℂ) * (star ψ0 ⬝ᵥ ψ1) := by
                rw [hψ0_mem, star_smul, smul_dotProduct, smul_eq_mul, Complex.star_def, Complex.conj_ofReal]
      have hdiff : ((e1 - e0 : ℝ) : ℂ) * (star ψ0 ⬝ᵥ ψ1) = 0 := by
        push_cast; rw [sub_mul, ← h1, ← h2, sub_self]
      have hne : ((e1 - e0 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr (Ne.symm he01))
      exact (mul_eq_zero.mp hdiff).resolve_left hne
    refine ⟨![ψ0, ψ1], ![lam0, lam1], ?_, hψ0_mem, hψ1_mem, ?_, ?_⟩
    · intro i j
      match i, j with
      | ⟨0, _⟩, ⟨0, _⟩ => simpa using hψ0_1
      | ⟨0, _⟩, ⟨1, _⟩ => simpa using hortho
      | ⟨1, _⟩, ⟨0, _⟩ =>
        have h := congrArg star hortho
        have hsym : star (star ψ0 ⬝ᵥ ψ1) = star ψ1 ⬝ᵥ ψ0 := by
          simp [dotProduct, star_sum, star_mul, mul_comm]
        rw [hsym, star_zero] at h; simpa using h
      | ⟨1, _⟩, ⟨1, _⟩ => simpa using hψ1_1
    · intro i; match i with | ⟨0, _⟩ => exact hψ0_T | ⟨1, _⟩ => exact hψ1_T
    · intro i; match i with | ⟨0, _⟩ => exact hlam0_1 | ⟨1, _⟩ => exact hlam1_1

/-- Two-eigenvector compression Choi matrix on window `[off, off + len)` of an `n`-site ring:
`(applyUCPChoi C A) i j = ⟨ψ i, embedRingWindow off hbound A ψ j⟩`. -/
def twoVecCompressionChoi {d len n : ℕ} (off : ℕ) (hbound : off + len ≤ n)
    (ψ : Fin 2 → (Fin n → Fin d) → ℂ) :
    ChoiMatrix (Fin len → Fin d) (Fin 2) :=
  let lift (env : { k : Fin n // k.val < off ∨ off + len ≤ k.val } → Fin d)
      (c : Fin len → Fin d) : Fin n → Fin d := fun k =>
    if hk : off ≤ k.val ∧ k.val < off + len then c ⟨k.val - off, by omega⟩
    else env ⟨k, by omega⟩
  krausChoi (fun env a i => ψ i (lift env a))

theorem applyUCPChoi_twoVecCompressionChoi {d len n : ℕ} (off : ℕ) (hbound : off + len ≤ n)
    (ψ : Fin 2 → (Fin n → Fin d) → ℂ) (A : LocalObs d len) (i j : Fin 2) :
    applyUCPChoi (twoVecCompressionChoi off hbound ψ) A i j =
      star (ψ i) ⬝ᵥ (embedRingWindow off hbound A *ᵥ ψ j) := by
  let lift (env : { k : Fin n // k.val < off ∨ off + len ≤ k.val } → Fin d)
      (c : Fin len → Fin d) : Fin n → Fin d := fun k =>
    if hk : off ≤ k.val ∧ k.val < off + len then c ⟨k.val - off, by omega⟩
    else env ⟨k, by omega⟩
  let e : (Fin len → Fin d) × ({ k : Fin n // k.val < off ∨ off + len ≤ k.val } → Fin d) ≃
      (Fin n → Fin d) :=
    { toFun := fun p => lift p.2 p.1
      invFun := fun ρ => (fun k => ρ ⟨off + k.val, by omega⟩, fun k => ρ k.1)
      left_inv := fun ⟨c, env⟩ => by
        refine Prod.ext ?_ ?_
        · funext k
          have hc : off ≤ off + k.val ∧ off + k.val < off + len := ⟨Nat.le_add_right _ _, by omega⟩
          simp [lift, hc]
        · funext k
          have hnot : ¬ (off ≤ k.1.val ∧ k.1.val < off + len) := by have := k.2; omega
          simp [lift, hnot]
      right_inv := fun ρ => by
        funext k; dsimp only [lift]
        split_ifs with hk
        · congr 1; apply Fin.ext; exact Nat.add_sub_of_le hk.1
        · rfl }
  unfold twoVecCompressionChoi
  dsimp only
  have happ := congrFun (congrFun (applyUCPChoi_krausChoi (fun env a i => ψ i (lift env a)) A) i) j
  rw [happ]
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, dotProduct,
    Matrix.mulVec, Pi.star_apply, Finset.mul_sum, Finset.sum_mul]
  symm
  rw [Fintype.sum_equiv e.symm _ (fun p =>
    ∑ τ, star (ψ i (e p)) * (embedRingWindow off hbound A (e p) τ * ψ j τ)) (fun _ => by simp)]
  rw [Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl (fun env _ => ?_)
  conv_lhs =>
    arg 2; ext a
    rw [Fintype.sum_equiv e.symm _ (fun q =>
      star (ψ i (e (a, env))) * (embedRingWindow off hbound A (e (a, env)) (e q) * ψ j (e q)))
      (fun _ => by simp), Fintype.sum_prod_type_right]
  rw [Finset.sum_comm]
  rw [Finset.sum_eq_single env]
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    conv_rhs => simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    have hout : ∀ k : Fin n, (k.val < off ∨ off + len ≤ k.val) → lift env a k = lift env b k := by
      intro k hk; dsimp only [lift]; rw [dif_neg (by omega), dif_neg (by omega)]
    have hin_a : (fun k : Fin len => lift env a ⟨off + k.val, by omega⟩) = a := by
      funext k; dsimp only [lift]
      have hc : off ≤ off + k.val ∧ off + k.val < off + len := ⟨Nat.le_add_right _ _, by omega⟩
      rw [dif_pos hc]; congr 1; apply Fin.ext; exact Nat.add_sub_cancel_left _ _
    have hin_b : (fun k : Fin len => lift env b ⟨off + k.val, by omega⟩) = b := by
      funext k; dsimp only [lift]
      have hc : off ≤ off + k.val ∧ off + k.val < off + len := ⟨Nat.le_add_right _ _, by omega⟩
      rw [dif_pos hc]; congr 1; apply Fin.ext; exact Nat.add_sub_cancel_left _ _
    have hct : (fun a i => ψ i (lift env a))ᴴ i a = star (ψ i (lift env a)) := rfl
    simp only [e, Equiv.coe_fn_mk, embedRingWindow, if_pos hout, hin_a, hin_b, hct]
    ring
  · intro env' _ hne
    refine Finset.sum_eq_zero (fun a _ => Finset.sum_eq_zero (fun b _ => ?_))
    have ⟨k, hk⟩ : ∃ k, env k ≠ env' k := by
      by_contra hall; push Not at hall; exact hne (funext (fun k => (hall k).symm))
    have hnot : ¬ ∀ w : Fin n, (w.val < off ∨ off + len ≤ w.val) → lift env a w = lift env' b w := by
      intro hall; apply hk
      have h := hall k.1 k.2
      dsimp only [lift] at h
      rwa [dif_neg (by have := k.2; omega), dif_neg (by have := k.2; omega)] at h
    simp [e, embedRingWindow, hnot]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

theorem twoVecCompressionChoi_isUCPChoi {d len n : ℕ} (off : ℕ) (hbound : off + len ≤ n)
    {ψ : Fin 2 → (Fin n → Fin d) → ℂ}
    (hortho : ∀ i j : Fin 2, star (ψ i) ⬝ᵥ ψ j = if i = j then 1 else 0) :
    IsUCPChoi (twoVecCompressionChoi off hbound ψ) := by
  rw [isUCPChoi_iff_applyUCPChoi_one]
  refine ⟨krausChoi_posSemidef _, ?_⟩
  ext i j
  rw [applyUCPChoi_twoVecCompressionChoi, ← embedSubinterval_eq_embedRingWindow, embedSubinterval_one,
    Matrix.one_mulVec, hortho i j, Matrix.one_apply]

/-- Apply a finite Kraus channel `K` supported on `[off, off + sub)` of an `n`-site ring. -/
private def applyChannelOnWindow {d sub n : ℕ} {κ : Type*} [Fintype κ]
    (off : ℕ) (hbound : off + sub ≤ n) (K : κ → LocalObs d sub) (A : LocalObs d n) :
    LocalObs d n :=
  ∑ k : κ, (embedRingWindow off hbound (K k))ᴴ * A * embedRingWindow off hbound (K k)

private theorem applyChannelOnWindow_posSemidef {d sub n : ℕ} {κ : Type*} [Fintype κ]
    (off : ℕ) (hbound : off + sub ≤ n) (K : κ → LocalObs d sub)
    {A : LocalObs d n} (hA : A.PosSemidef) :
    (applyChannelOnWindow off hbound K A).PosSemidef := by
  unfold applyChannelOnWindow
  refine posSemidef_sum (fun k _ => ?_)
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun w => ?_⟩
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, hA.isHermitian.eq, Matrix.mul_assoc]
  · have hdot : star w ⬝ᵥ (((embedRingWindow off hbound (K k))ᴴ * A * embedRingWindow off hbound (K k)) *ᵥ w) =
        star (embedRingWindow off hbound (K k) *ᵥ w) ⬝ᵥ (A *ᵥ (embedRingWindow off hbound (K k) *ᵥ w)) := by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.star_mulVec]
    rw [hdot]
    exact (Matrix.posSemidef_iff_dotProduct_mulVec.mp hA).2 _

private theorem applyChannelOnWindow_one {d sub n : ℕ} {κ : Type*} [Fintype κ]
    (off : ℕ) (hbound : off + sub ≤ n) {K : κ → LocalObs d sub}
    (hunital : ∑ k : κ, (K k)ᴴ * K k = 1) :
    applyChannelOnWindow off hbound K 1 = 1 := by
  unfold applyChannelOnWindow
  simp only [Matrix.mul_one, embedRingWindow_conjTranspose, ← embedRingWindow_mul,
    ← embedRingWindow_sum, hunital]
  rw [← embedSubinterval_eq_embedRingWindow, embedSubinterval_one]

private theorem applyChannelOnWindow_eq_self_of_comm {d sub n : ℕ} {κ : Type*} [Fintype κ]
    (off : ℕ) (hbound : off + sub ≤ n) {K : κ → LocalObs d sub}
    (hunital : ∑ k : κ, (K k)ᴴ * K k = 1) {A : LocalObs d n}
    (hcomm : ∀ k : κ, A * embedRingWindow off hbound (K k) = embedRingWindow off hbound (K k) * A) :
    applyChannelOnWindow off hbound K A = A := by
  unfold applyChannelOnWindow
  have h1 : ∀ k : κ,
      (embedRingWindow off hbound (K k))ᴴ * A * embedRingWindow off hbound (K k) =
      ((embedRingWindow off hbound (K k))ᴴ * embedRingWindow off hbound (K k)) * A := by
    intro k; rw [Matrix.mul_assoc, hcomm k, ← Matrix.mul_assoc]
  simp_rw [h1, ← Finset.sum_mul, embedRingWindow_conjTranspose, ← embedRingWindow_mul,
    ← embedRingWindow_sum, hunital]
  rw [← embedSubinterval_eq_embedRingWindow, embedSubinterval_one, Matrix.one_mul]

private theorem embedOnRing_comm_embedRingWindow_of_disjoint {d r sub n : ℕ} (hn : 0 < n)
    (x : Fin n) (off : ℕ) (hbound : off + sub ≤ n)
    (hdisj : ∀ (j : Fin r) (i : Fin sub), (ringSite n hn x j.val).val ≠ off + i.val)
    (A : LocalObs d r) (B : LocalObs d sub) :
    embedOnRing hn x A * embedRingWindow off hbound B =
      embedRingWindow off hbound B * embedOnRing hn x A := by
  -- Use `Finset` support disjointness via direct `Matrix.mul_apply` on inner/outer coordinates!
  let subSet : Finset (Fin n) := Finset.univ.filter (fun k : Fin n => off ≤ k.val ∧ k.val < off + sub)
  let liftB (σ : Fin n → Fin d) (b : Fin sub → Fin d) : Fin n → Fin d :=
    fun k => if hk : off ≤ k.val ∧ k.val < off + sub then b ⟨k.val - off, by omega⟩ else σ k
  have hdisj' : ∀ (j : Fin r), ¬ (off ≤ (ringSite n hn x j.val).val ∧ (ringSite n hn x j.val).val < off + sub) := by
    intro j ⟨h1, h2⟩
    exact hdisj j ⟨(ringSite n hn x j.val).val - off, by omega⟩ (by dsimp only; omega)
  ext σ τ
  rw [Matrix.mul_apply, Matrix.mul_apply]
  let S_L := Finset.univ.image (fun b : Fin sub → Fin d => liftB τ b)
  let S_R := Finset.univ.image (fun b : Fin sub → Fin d => liftB σ b)
  have hsumL : ∑ ρ, embedOnRing hn x A σ ρ * embedRingWindow off hbound B ρ τ =
      ∑ b : Fin sub → Fin d,
        embedOnRing hn x A σ (liftB τ b) * B b (fun i => τ ⟨off + i.val, by omega⟩) := by
    rw [← Finset.sum_subset (Finset.subset_univ S_L)]
    · rw [Finset.sum_image]
      · refine Finset.sum_congr rfl (fun b _ => ?_)
        have hout : ∀ k : Fin n, (k.val < off ∨ off + sub ≤ k.val) → liftB τ b k = τ k := fun k hk => by
          dsimp only [liftB]; rw [dif_neg (by omega)]
        have hin : (fun i : Fin sub => liftB τ b ⟨off + i.val, by omega⟩) = b := by
          funext i; dsimp only [liftB]
          have hc : off ≤ off + i.val ∧ off + i.val < off + sub := ⟨Nat.le_add_right _ _, by omega⟩
          rw [dif_pos hc]; congr 1; apply Fin.ext; exact Nat.add_sub_cancel_left _ _
        simp only [embedRingWindow, if_pos hout, hin]
      · intro b₁ _ b₂ _ heq; funext i
        have h := congrFun heq ⟨off + i.val, by omega⟩
        have hc : off ≤ off + i.val ∧ off + i.val < off + sub := ⟨Nat.le_add_right _ _, by omega⟩
        simp only [liftB, dif_pos hc] at h
        simpa [Nat.add_sub_cancel_left] using h
    · intro ρ _ hnot
      unfold embedRingWindow
      split_ifs with hc
      · exfalso; apply hnot
        refine Finset.mem_image.mpr ⟨fun i => ρ ⟨off + i.val, by omega⟩, Finset.mem_univ _, ?_⟩
        funext k; dsimp only [liftB]; split_ifs with hk
        · congr 1; apply Fin.ext; exact Nat.add_sub_of_le hk.1
        · exact (hc k (by omega)).symm
      · simp
  have hsumR : ∑ ρ, embedRingWindow off hbound B σ ρ * embedOnRing hn x A ρ τ =
      ∑ b : Fin sub → Fin d,
        B (fun i => σ ⟨off + i.val, by omega⟩) b * embedOnRing hn x A (liftB σ b) τ := by
    rw [← Finset.sum_subset (Finset.subset_univ S_R)]
    · rw [Finset.sum_image]
      · refine Finset.sum_congr rfl (fun b _ => ?_)
        have hout : ∀ k : Fin n, (k.val < off ∨ off + sub ≤ k.val) → σ k = liftB σ b k := fun k hk => by
          dsimp only [liftB]; rw [dif_neg (by omega)]
        have hin : (fun i : Fin sub => liftB σ b ⟨off + i.val, by omega⟩) = b := by
          funext i; dsimp only [liftB]
          have hc : off ≤ off + i.val ∧ off + i.val < off + sub := ⟨Nat.le_add_right _ _, by omega⟩
          rw [dif_pos hc]; congr 1; apply Fin.ext; exact Nat.add_sub_cancel_left _ _
        simp only [embedRingWindow, if_pos hout, hin]
      · intro b₁ _ b₂ _ heq; funext i
        have h := congrFun heq ⟨off + i.val, by omega⟩
        have hc : off ≤ off + i.val ∧ off + i.val < off + sub := ⟨Nat.le_add_right _ _, by omega⟩
        simp only [liftB, dif_pos hc] at h
        simpa [Nat.add_sub_cancel_left] using h
    · intro ρ _ hnot
      unfold embedRingWindow
      split_ifs with hc
      · exfalso; apply hnot
        refine Finset.mem_image.mpr ⟨fun i => ρ ⟨off + i.val, by omega⟩, Finset.mem_univ _, ?_⟩
        funext k; dsimp only [liftB]; split_ifs with hk
        · congr 1; apply Fin.ext; exact Nat.add_sub_of_le hk.1
        · exact hc k (by omega)
      · simp
  rw [hsumL, hsumR]
  by_cases hout : ∀ k : Fin n, (k.val < off ∨ off + sub ≤ k.val) →
      (∀ j : Fin r, ringSite n hn x j.val ≠ k) → σ k = τ k
  · rw [Finset.sum_eq_single (fun i : Fin sub => σ ⟨off + i.val, by omega⟩),
        Finset.sum_eq_single (fun i : Fin sub => τ ⟨off + i.val, by omega⟩)]
    · unfold embedOnRing
      have hc1 : ∀ k : Fin n, (∀ j : Fin r, ringSite n hn x j.val ≠ k) →
          σ k = liftB τ (fun i => σ ⟨off + i.val, by omega⟩) k := by
        intro k hk; dsimp only [liftB]; split_ifs with hkb
        · congr 1; apply Fin.ext; exact (Nat.add_sub_of_le hkb.1).symm
        · exact hout k (by omega) hk
      have hc2 : ∀ k : Fin n, (∀ j : Fin r, ringSite n hn x j.val ≠ k) →
          liftB σ (fun i => τ ⟨off + i.val, by omega⟩) k = τ k := by
        intro k hk; dsimp only [liftB]; split_ifs with hkb
        · congr 1; apply Fin.ext; exact Nat.add_sub_of_le hkb.1
        · exact hout k (by omega) hk
      rw [if_pos hc1, if_pos hc2]
      have ha1 : (fun j : Fin r => liftB τ (fun i => σ ⟨off + i.val, by omega⟩) (ringSite n hn x j.val)) =
          (fun j : Fin r => τ (ringSite n hn x j.val)) := by
        funext j; dsimp only [liftB]; rw [dif_neg (hdisj' j)]
      have ha2 : (fun j : Fin r => liftB σ (fun i => τ ⟨off + i.val, by omega⟩) (ringSite n hn x j.val)) =
          (fun j : Fin r => σ (ringSite n hn x j.val)) := by
        funext j; dsimp only [liftB]; rw [dif_neg (hdisj' j)]
      rw [ha1, ha2, mul_comm]
    · intro b _ hb
      unfold embedOnRing
      have hnot : ¬ ∀ k : Fin n, (∀ j : Fin r, ringSite n hn x j.val ≠ k) → liftB σ b k = τ k := by
        intro hall; apply hb; funext i
        have h := hall ⟨off + i.val, by omega⟩ (fun j hj => hdisj j i (congrArg Fin.val hj))
        have hc : off ≤ off + i.val ∧ off + i.val < off + sub := ⟨Nat.le_add_right _ _, by omega⟩
        simp only [liftB, dif_pos hc] at h
        simpa [Nat.add_sub_cancel_left] using h
      rw [if_neg hnot, mul_zero]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · intro b _ hb
      unfold embedOnRing
      have hnot : ¬ ∀ k : Fin n, (∀ j : Fin r, ringSite n hn x j.val ≠ k) → σ k = liftB τ b k := by
        intro hall; apply hb; funext i
        have h := hall ⟨off + i.val, by omega⟩ (fun j hj => hdisj j i (congrArg Fin.val hj))
        have hc : off ≤ off + i.val ∧ off + i.val < off + sub := ⟨Nat.le_add_right _ _, by omega⟩
        simp only [liftB, dif_pos hc] at h
        simpa [Nat.add_sub_cancel_left] using h.symm
      rw [if_neg hnot, zero_mul]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · push Not at hout; rcases hout with ⟨k, hk_out, hkj, hne⟩
    rw [Finset.sum_eq_zero, Finset.sum_eq_zero]
    · intro b _; unfold embedOnRing
      have hnot : ¬ ∀ w : Fin n, (∀ j : Fin r, ringSite n hn x j.val ≠ w) → liftB σ b w = τ w := by
        intro hall; apply hne
        have h := hall k hkj; dsimp only [liftB] at h; rwa [dif_neg (by omega)] at h
      rw [if_neg hnot, mul_zero]
    · intro b _; unfold embedOnRing
      have hnot : ¬ ∀ w : Fin n, (∀ j : Fin r, ringSite n hn x j.val ≠ w) → σ w = liftB τ b w := by
        intro hall; apply hne
        have h := hall k hkj; dsimp only [liftB] at h; rwa [dif_neg (by omega)] at h
      rw [if_neg hnot, zero_mul]

private def applyMultiWindow {d m n : ℕ} {κ : Type*} [Fintype κ]
    (hn : m * (m + (2 * m + 1) + m) ≤ n) (K : κ → LocalObs d (2 * m + 1)) :
    (j : ℕ) → j ≤ m → LocalObs d n → LocalObs d n
  | 0, _, A => A
  | j + 1, hj, A =>
      applyChannelOnWindow (j * (m + (2 * m + 1) + m) + m) (by nlinarith) K
        (applyMultiWindow hn K j (Nat.le_of_succ_le hj) A)

private theorem applyMultiWindow_posSemidef {d m n : ℕ} {κ : Type*} [Fintype κ]
    (hn : m * (m + (2 * m + 1) + m) ≤ n) (K : κ → LocalObs d (2 * m + 1))
    (j : ℕ) (hj : j ≤ m) {A : LocalObs d n} (hA : A.PosSemidef) :
    (applyMultiWindow hn K j hj A).PosSemidef := by
  induction j with
  | zero => exact hA
  | succ j ih => exact applyChannelOnWindow_posSemidef _ _ K (ih (Nat.le_of_succ_le hj))

private theorem applyMultiWindow_one {d m n : ℕ} {κ : Type*} [Fintype κ]
    (hn : m * (m + (2 * m + 1) + m) ≤ n) {K : κ → LocalObs d (2 * m + 1)}
    (hunital : ∑ k : κ, (K k)ᴴ * K k = 1) (j : ℕ) (hj : j ≤ m) :
    applyMultiWindow hn K j hj 1 = 1 := by
  induction j with
  | zero => rfl
  | succ j ih =>
    dsimp only [applyMultiWindow]
    rw [ih (Nat.le_of_succ_le hj), applyChannelOnWindow_one _ _ hunital]

private theorem applyMultiWindow_add {d m n : ℕ} {κ : Type*} [Fintype κ]
    (hn : m * (m + (2 * m + 1) + m) ≤ n) (K : κ → LocalObs d (2 * m + 1))
    (j : ℕ) (hj : j ≤ m) (A B : LocalObs d n) :
    applyMultiWindow hn K j hj (A + B) =
      applyMultiWindow hn K j hj A + applyMultiWindow hn K j hj B := by
  induction j with
  | zero => rfl
  | succ j ih =>
    dsimp only [applyMultiWindow]
    rw [ih (Nat.le_of_succ_le hj)]
    unfold applyChannelOnWindow
    simp only [Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]

private theorem applyMultiWindow_sub {d m n : ℕ} {κ : Type*} [Fintype κ]
    (hn : m * (m + (2 * m + 1) + m) ≤ n) (K : κ → LocalObs d (2 * m + 1))
    (j : ℕ) (hj : j ≤ m) (A B : LocalObs d n) :
    applyMultiWindow hn K j hj (A - B) =
      applyMultiWindow hn K j hj A - applyMultiWindow hn K j hj B := by
  induction j with
  | zero => rfl
  | succ j ih =>
    dsimp only [applyMultiWindow]
    rw [ih (Nat.le_of_succ_le hj)]
    unfold applyChannelOnWindow
    simp only [Matrix.mul_sub, Matrix.sub_mul, Finset.sum_sub_distrib]

private theorem applyMultiWindow_smul {d m n : ℕ} {κ : Type*} [Fintype κ]
    (hn : m * (m + (2 * m + 1) + m) ≤ n) (K : κ → LocalObs d (2 * m + 1))
    (j : ℕ) (hj : j ≤ m) (c : ℂ) (A : LocalObs d n) :
    applyMultiWindow hn K j hj (c • A) = c • applyMultiWindow hn K j hj A := by
  induction j with
  | zero => rfl
  | succ j ih =>
    dsimp only [applyMultiWindow]
    rw [ih (Nat.le_of_succ_le hj)]
    unfold applyChannelOnWindow
    simp only [Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum]

private theorem applyMultiWindow_sum {d m n : ℕ} {κ ι : Type*} [Fintype κ]
    (hn : m * (m + (2 * m + 1) + m) ≤ n) (K : κ → LocalObs d (2 * m + 1))
    (j : ℕ) (hj : j ≤ m) (s : Finset ι) (f : ι → LocalObs d n) :
    applyMultiWindow hn K j hj (∑ x ∈ s, f x) = ∑ x ∈ s, applyMultiWindow hn K j hj (f x) := by
  classical
  induction s using Finset.induction with
  | empty =>
    have h0 : applyMultiWindow hn K j hj 0 = 0 := by
      have := applyMultiWindow_smul hn K j hj 0 0; simpa using this
    simpa using h0
  | insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx, applyMultiWindow_add, ih]

private theorem applyChannelOnWindow_embedRingWindow_inner {d m n : ℕ} {κ : Type*} [Fintype κ]
    (offI : ℕ) (hI : offI + (m + (2 * m + 1) + m) ≤ n)
    (K : κ → LocalObs d (2 * m + 1)) (A : LocalObs d (m + (2 * m + 1) + m)) :
    applyChannelOnWindow (offI + m) (by omega) K (embedRingWindow offI hI A) =
      embedRingWindow offI hI (extendChannelId (krausChoi K) A) := by
  rw [extendChannelId_krausChoi]
  unfold applyChannelOnWindow
  rw [embedRingWindow_sum]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  have hshift : embedRingWindow (offI + m) (by omega) (K k) =
      embedRingWindow offI hI (shiftEmbed m (2 * m + 1) m (K k)) := by
    rw [← embedSubinterval_eq_embedRingWindow, ← embedSubinterval_eq_embedRingWindow,
      shiftEmbed_eq_embedSubinterval, embedSubinterval_comp]
  rw [hshift, embedRingWindow_conjTranspose, ← embedRingWindow_mul, ← embedRingWindow_mul]

/-- **General Two-Eigenvector Admissibility for ANY Pair of Orthonormal Joint Eigenvectors of
`H_{n,g}` and `T_g` with Shifted Eigenvalues `≤ l`:** -/
theorem ring_joint_eigenvectors_admissible (spec : SpinChainSpec)
    (m : ℕ) (hrm : spec.r ≤ m) (n : ℕ) (hn1 : 1 ≤ n) (hn : 16 * (m + 1) ^ 2 ≤ n)
    (g : OnSiteSymmetry spec) (l : ℝ)
    (ψ : Fin 2 → (Fin n → Fin spec.d) → ℂ) (lam : Fin 2 → ℂ)
    (e1 : ℝ) (he1_le : e1 - ringGroundEnergy spec n hn1 g ≤ l) (hl_nn : 0 ≤ l)
    (hortho : ∀ i j, star (ψ i) ⬝ᵥ ψ j = if i = j then 1 else 0)
    (hψ0_H : ringHamiltonian spec n (Nat.lt_of_lt_of_le Nat.zero_lt_one hn1) g *ᵥ ψ 0 =
      (ringGroundEnergy spec n hn1 g : ℂ) • ψ 0)
    (hψ1_H : ringHamiltonian spec n (Nat.lt_of_lt_of_le Nat.zero_lt_one hn1) g *ᵥ ψ 1 =
      (e1 : ℂ) • ψ 1)
    (hψ_T : ∀ i, twistedShiftUnitary spec n (Nat.lt_of_lt_of_le Nat.zero_lt_one hn1) g *ᵥ ψ i =
      lam i • ψ i)
    (hlam_1 : ∀ i, ‖lam i‖ = 1) :
    AdmissibleNu spec.d spec.r m spec.hr hrm spec.p l
      (twoVecCompressionChoi 0 (by nlinarith : 0 + (m + (2 * m + 1) + m) ≤ n) ψ) := by
  have hn0 : 0 < n := Nat.lt_of_lt_of_le Nat.zero_lt_one hn1
  have hrn : spec.r ≤ n := by nlinarith [spec.hr]
  let lenI : ℕ := m + (2 * m + 1) + m
  have hmlen : m * lenI ≤ n := by dsimp only [lenI]; nlinarith
  have hm_pos : 0 < m := Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le Nat.zero_lt_one spec.hr) hrm
  have hH := ringHamiltonian_isHermitian spec n hn0 g
  have hcard := two_le_card_ringConfig spec n hn1
  have hT_unit := twistedShiftUnitary_unitary spec n hn0 g
  have hlenI_le : 0 + lenI ≤ n := by dsimp only [lenI]; nlinarith
  let ν := twoVecCompressionChoi 0 hlenI_le ψ
  refine ⟨twoVecCompressionChoi_isUCPChoi 0 hlenI_le hortho, fun i T hT => ?_⟩
  obtain ⟨K, hK_eq, hK_unital, _⟩ := exists_kraus_of_isUCPChoi hT
  -- Step 1: Global energy shift `⟨ψ i, (Φ(H_{n,g}) - H_{n,g}) ψ i⟩ ≥ -l` where `Φ = applyMultiWindow`.
  let e0 : ℝ := ringGroundEnergy spec n hn1 g
  have hH_ge_e0 : (ringHamiltonian spec n hn0 g - (e0 : ℂ) • 1).PosSemidef := by
    let U : LocalObs spec.d n := (hH.eigenvectorUnitary : LocalObs spec.d n)
    have hU1 : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hH.eigenvectorUnitary.property
    have hst : ringHamiltonian spec n hn0 g =
        U * Matrix.diagonal (fun k => ((hH.eigenvalues k : ℝ) : ℂ)) * Uᴴ := by
      simpa [U, Unitary.conjStarAlgAut_apply, Function.comp_def, Matrix.star_eq_conjTranspose]
        using hH.spectral_theorem
    have heI : (e0 : ℂ) • (1 : LocalObs spec.d n) = U * Matrix.diagonal (fun _ => (e0 : ℂ)) * Uᴴ := by
      have hd : Matrix.diagonal (fun _ : Fin n → Fin spec.d => (e0 : ℂ)) = (e0 : ℂ) • 1 := by
        ext a b; simp [Matrix.diagonal_apply, Matrix.one_apply]
      rw [hd, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hU1]
    have hdiff_eq : ringHamiltonian spec n hn0 g - (e0 : ℂ) • 1 =
        U * Matrix.diagonal (fun k => (((hH.eigenvalues k - e0 : ℝ) : ℂ))) * Uᴴ := by
      conv_lhs => rw [hst, heI]
      rw [← Matrix.sub_mul, ← Matrix.mul_sub]
      congr 1; congr 1; ext a b; simp only [Matrix.sub_apply, Matrix.diagonal_apply]
      split_ifs <;> simp
    rw [hdiff_eq]
    have hd_psd : (Matrix.diagonal (fun k => (((hH.eigenvalues k - e0 : ℝ) : ℂ)))).PosSemidef := by
      rw [Matrix.posSemidef_diagonal_iff]
      intro k; rw [Complex.le_def]; refine ⟨?_, rfl⟩
      let equiv := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n → Fin spec.d)))
      have hle : equiv.symm k ≤ ⟨Fintype.card (Fin n → Fin spec.d) - 1, by omega⟩ := by
        change (equiv.symm k).val ≤ Fintype.card (Fin n → Fin spec.d) - 1; omega
      have hge := hH.eigenvalues₀_antitone hle
      change 0 ≤ hH.eigenvalues₀ (equiv.symm k) - e0
      dsimp only [e0, ringGroundEnergy]; linarith
    simpa [Matrix.mul_assoc] using hd_psd.mul_mul_conjTranspose_same U
  have hΦ_ge_e0 :
      (applyMultiWindow hmlen K m le_rfl (ringHamiltonian spec n hn0 g) - (e0 : ℂ) • 1).PosSemidef := by
    have h1 := applyMultiWindow_posSemidef hmlen K m le_rfl hH_ge_e0
    rwa [applyMultiWindow_sub, applyMultiWindow_smul, applyMultiWindow_one hmlen hK_unital] at h1
  have hglobal_ge : -l ≤ (star (ψ i) ⬝ᵥ
      ((applyMultiWindow hmlen K m le_rfl (ringHamiltonian spec n hn0 g) - ringHamiltonian spec n hn0 g) *ᵥ ψ i)).re := by
    have hpsd := (Complex.le_def.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.mp hΦ_ge_e0).2 (ψ i))).1
    have hψi_1 : star (ψ i) ⬝ᵥ ψ i = 1 := by simpa using hortho i i
    have hψi_H : (star (ψ i) ⬝ᵥ (ringHamiltonian spec n hn0 g *ᵥ ψ i)).re ≤ e0 + l := by
      match i with
      | ⟨0, _⟩ =>
        change (star (ψ 0) ⬝ᵥ (ringHamiltonian spec n hn0 g *ᵥ ψ 0)).re ≤ e0 + l
        have hψ0_1 : star (ψ 0) ⬝ᵥ ψ 0 = 1 := by simpa using hortho 0 0
        rw [hψ0_H, dotProduct_smul, smul_eq_mul, hψ0_1, mul_one, Complex.ofReal_re]
        dsimp only [e0]; linarith
      | ⟨1, _⟩ =>
        change (star (ψ 1) ⬝ᵥ (ringHamiltonian spec n hn0 g *ᵥ ψ 1)).re ≤ e0 + l
        have hψ1_1 : star (ψ 1) ⬝ᵥ ψ 1 = 1 := by simpa using hortho 1 1
        rw [hψ1_H, dotProduct_smul, smul_eq_mul, hψ1_1, mul_one, Complex.ofReal_re]
        dsimp only [e0] at he1_le ⊢; linarith
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub, dotProduct_smul,
      smul_eq_mul, hψi_1, mul_one, Complex.sub_re, Complex.ofReal_re, Complex.zero_re] at hpsd
    rw [Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re]
    linarith
  -- Step 2: Decompose `Φ(H_{n,g}) - H_{n,g} = ∑ t : Fin m, embedRingWindow (t * lenI) _ (Δ_I)`!
  let HJ := meetingHamOnI spec.d spec.r m spec.hr hrm spec.p
  let ΔI := extendChannelId T HJ - HJ
  have hlenI_def : lenI = m + (2 * m + 1) + m := rfl
  have hsr : 1 ≤ spec.r := spec.hr
  have ht_bound : ∀ t : Fin m, t.val * lenI + lenI ≤ n := by
    intro t
    have h1 : (t.val + 1) * lenI ≤ n := le_trans (Nat.mul_le_mul_right lenI t.isLt) hmlen
    have h2 : (t.val + 1) * lenI = t.val * lenI + lenI := by ring
    omega
  have hdecomp :
      applyMultiWindow hmlen K m le_rfl (ringHamiltonian spec n hn0 g) - ringHamiltonian spec n hn0 g =
      ∑ t : Fin m, embedRingWindow (t.val * lenI) (ht_bound t) ΔI := by
    -- Show each single `embedOnRing x (twistTerm x)` is fixed by `Φ` if `x` hits no `J_t`,
    -- and moved ONLY by `Φ_t` if `x` hits `J_t`!
    let hitsJ (t : Fin m) (x : Fin n) : Prop :=
      t.val * lenI + m - (spec.r - 1) ≤ x.val ∧ x.val < t.val * lenI + m - (spec.r - 1) + (2 * m + spec.r)
    have hdisj_term : ∀ (t : Fin m) (x : Fin n), ¬ hitsJ t x →
        ∀ (j : Fin spec.r) (s : Fin (2 * m + 1)),
          (ringSite n hn0 x j.val).val ≠ t.val * lenI + m + s.val := by
      intro t x hnot j s heq
      dsimp only [ringSite] at heq
      have htb := ht_bound t
      have hs := s.isLt
      have hj := j.isLt
      have hx := x.isLt
      have hts_lt : t.val * lenI + m + s.val < n := by omega
      by_cases hwrap : x.val + j.val < n
      · rw [Nat.mod_eq_of_lt hwrap] at heq
        apply hnot; dsimp only [hitsJ]; omega
      · have hmod : (x.val + j.val) % n = x.val + j.val - n := by
          have hlt_sub : x.val + j.val - n < n := by omega
          calc (x.val + j.val) % n
              = ((x.val + j.val - n) + n) % n := by congr 1; omega
            _ = (x.val + j.val - n) % n := Nat.add_mod_right _ _
            _ = x.val + j.val - n := Nat.mod_eq_of_lt hlt_sub
        rw [hmod] at heq
        omega
    have hPhi_outside : ∀ (x : Fin n), (∀ t : Fin m, ¬ hitsJ t x) →
        applyMultiWindow hmlen K m le_rfl (embedOnRing hn0 x (twistTerm spec n x g)) =
          embedOnRing hn0 x (twistTerm spec n x g) := by
      intro x hall
      have hgen : ∀ (j : ℕ) (hj : j ≤ m),
          applyMultiWindow hmlen K j hj (embedOnRing hn0 x (twistTerm spec n x g)) =
            embedOnRing hn0 x (twistTerm spec n x g) := by
        intro j hj
        induction j with
        | zero => rfl
        | succ j ih =>
          dsimp only [applyMultiWindow]
          rw [ih (Nat.le_of_succ_le hj)]
          refine applyChannelOnWindow_eq_self_of_comm _ _ hK_unital (fun k => ?_)
          exact embedOnRing_comm_embedRingWindow_of_disjoint hn0 x _ _
            (hdisj_term ⟨j, hj⟩ x (hall ⟨j, hj⟩)) _ _
      exact hgen m le_rfl
    have hPhi_inside : ∀ (t : Fin m) (x : Fin n), hitsJ t x →
        applyMultiWindow hmlen K m le_rfl (embedOnRing hn0 x (twistTerm spec n x g)) =
          applyChannelOnWindow (t.val * lenI + m) (by have := ht_bound t; omega) K
            (embedOnRing hn0 x (twistTerm spec n x g)) := by
      intro t x hhit
      have hdisj_other : ∀ (t' : Fin m), t' ≠ t → ¬ hitsJ t' x := by
        intro t' hne hhit'
        dsimp only [hitsJ] at hhit hhit'
        have hval : t'.val ≠ t.val := fun h => hne (Fin.ext h)
        rcases Nat.lt_or_gt_of_ne hval with hlt | hgt
        · have h1 : (t'.val + 1) * lenI ≤ t.val * lenI := Nat.mul_le_mul_right lenI hlt
          have h2 : (t'.val + 1) * lenI = t'.val * lenI + lenI := by ring
          omega
        · have h1 : (t.val + 1) * lenI ≤ t'.val * lenI := Nat.mul_le_mul_right lenI hgt
          have h2 : (t.val + 1) * lenI = t.val * lenI + lenI := by ring
          omega
      have hstep : ∀ (j : ℕ) (hj : j ≤ m),
          applyMultiWindow hmlen K j hj (embedOnRing hn0 x (twistTerm spec n x g)) =
            if t.val < j then
              applyChannelOnWindow (t.val * lenI + m) (by have := ht_bound t; omega) K
                (embedOnRing hn0 x (twistTerm spec n x g))
            else embedOnRing hn0 x (twistTerm spec n x g) := by
        intro j hj
        induction j with
        | zero => simp [applyMultiWindow]
        | succ j ih =>
          dsimp only [applyMultiWindow]
          rw [ih (Nat.le_of_succ_le hj)]
          have hj_mul : (j + 1) * lenI ≤ n := le_trans (Nat.mul_le_mul_right lenI hj) hmlen
          have hj_eq : (j + 1) * lenI = j * lenI + lenI := by ring
          have hj_len : j * lenI + (m + (2 * m + 1) + m) ≤ n := by omega
          by_cases hjt : j = t.val
          · subst hjt
            rw [if_neg (lt_irrefl _), if_pos (Nat.lt_succ_self _)]
          · have hneq : (⟨j, hj⟩ : Fin m) ≠ t := fun h => hjt (congrArg Fin.val h)
            by_cases hlt : t.val < j
            · rw [if_pos hlt, if_pos (Nat.lt_succ_of_lt hlt)]
              refine applyChannelOnWindow_eq_self_of_comm _ _ hK_unital (fun k => ?_)
              unfold applyChannelOnWindow
              rw [Finset.sum_mul, Finset.mul_sum]
              refine Finset.sum_congr rfl (fun k' _ => ?_)
              have hcomm1 : embedOnRing hn0 x (twistTerm spec n x g) *
                  embedRingWindow (j * lenI + m) (by omega) (K k) =
                  embedRingWindow (j * lenI + m) (by omega) (K k) *
                  embedOnRing hn0 x (twistTerm spec n x g) :=
                embedOnRing_comm_embedRingWindow_of_disjoint hn0 x _ _
                  (hdisj_term ⟨j, hj⟩ x (hdisj_other ⟨j, hj⟩ hneq)) _ _
              have htb' : t.val * lenI + m + (2 * m + 1) ≤ n := by
                have htb : t.val * lenI + (m + (2 * m + 1) + m) ≤ n := ht_bound t
                omega
              have hjb' : j * lenI + m + (2 * m + 1) ≤ n := by omega
              have hcommK : ∀ (M : LocalObs spec.d (2 * m + 1)),
                  embedRingWindow (t.val * lenI + m) htb' M *
                  embedRingWindow (j * lenI + m) hjb' (K k) =
                  embedRingWindow (j * lenI + m) hjb' (K k) *
                  embedRingWindow (t.val * lenI + m) htb' M := by
                intro M
                rw [← embedSubinterval_eq_embedRingWindow, ← embedSubinterval_eq_embedRingWindow]
                refine embedSubinterval_comm_of_disjoint _ _ _ _ (Or.inl ?_) M (K k)
                have h1 : (t.val + 1) * lenI ≤ j * lenI := Nat.mul_le_mul_right lenI hlt
                have h2 : (t.val + 1) * lenI = t.val * lenI + lenI := by ring
                omega
              calc (embedRingWindow (t.val * lenI + m) (by omega) (K k'))ᴴ *
                    embedOnRing hn0 x (twistTerm spec n x g) *
                    embedRingWindow (t.val * lenI + m) (by omega) (K k') *
                    embedRingWindow (j * lenI + m) (by omega) (K k)
                  = (embedRingWindow (t.val * lenI + m) (by omega) (K k'))ᴴ *
                      embedOnRing hn0 x (twistTerm spec n x g) *
                      (embedRingWindow (t.val * lenI + m) (by omega) (K k') *
                        embedRingWindow (j * lenI + m) (by omega) (K k)) := by
                      simp only [Matrix.mul_assoc]
                _ = (embedRingWindow (t.val * lenI + m) (by omega) (K k'))ᴴ *
                      (embedOnRing hn0 x (twistTerm spec n x g) *
                        embedRingWindow (j * lenI + m) (by omega) (K k)) *
                      embedRingWindow (t.val * lenI + m) (by omega) (K k') := by
                      rw [hcommK (K k')]; simp only [Matrix.mul_assoc]
                _ = ((embedRingWindow (t.val * lenI + m) (by omega) (K k'))ᴴ *
                      embedRingWindow (j * lenI + m) (by omega) (K k)) *
                      embedOnRing hn0 x (twistTerm spec n x g) *
                      embedRingWindow (t.val * lenI + m) (by omega) (K k') := by
                      rw [hcomm1]; simp only [Matrix.mul_assoc]
                _ = embedRingWindow (j * lenI + m) (by omega) (K k) *
                      ((embedRingWindow (t.val * lenI + m) (by omega) (K k'))ᴴ *
                        embedOnRing hn0 x (twistTerm spec n x g) *
                        embedRingWindow (t.val * lenI + m) (by omega) (K k')) := by
                      rw [embedRingWindow_conjTranspose, hcommK (K k')ᴴ, ← embedRingWindow_conjTranspose]
                      simp only [Matrix.mul_assoc]
            · have hgt : ¬ t.val < j + 1 := by omega
              rw [if_neg hlt, if_neg hgt]
              refine applyChannelOnWindow_eq_self_of_comm _ _ hK_unital (fun k => ?_)
              exact embedOnRing_comm_embedRingWindow_of_disjoint hn0 x _ _
                (hdisj_term ⟨j, hj⟩ x (hdisj_other ⟨j, hj⟩ hneq)) _ _
      simpa [t.isLt] using hstep m le_rfl
    -- Now rewrite `ringHamiltonian` sum!
    unfold ringHamiltonian
    rw [applyMultiWindow_sum, ← Finset.sum_sub_distrib]
    have hsplit_t : ∀ t : Fin m,
        embedRingWindow (t.val * lenI) (ht_bound t) ΔI =
        ∑ x ∈ Finset.univ.filter (hitsJ t),
          (applyMultiWindow hmlen K m le_rfl (embedOnRing hn0 x (twistTerm spec n x g)) -
            embedOnRing hn0 x (twistTerm spec n x g)) := by
      intro t
      have htI : t.val * lenI + lenI ≤ n := ht_bound t
      have hHJ_eq : embedRingWindow (t.val * lenI) htI HJ =
          ∑ x ∈ Finset.univ.filter (hitsJ t), embedOnRing hn0 x (twistTerm spec n x g) := by
        dsimp only [HJ, meetingHamOnI]
        rw [embedRingWindow_sum]
        refine Finset.sum_bij (fun (j : Fin (2 * m + spec.r)) _ =>
          (⟨t.val * lenI + m - (spec.r - 1) + j.val, by have := j.isLt; omega⟩ : Fin n)) ?_ ?_ ?_ ?_
        · intro j _
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, hitsJ]
          exact ⟨Nat.le_add_right _ _, Nat.add_lt_add_left j.isLt _⟩
        · intro j₁ _ j₂ _ heq
          have hv := congrArg Fin.val heq; dsimp only at hv; apply Fin.ext; omega
        · intro x hx
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, hitsJ] at hx
          refine ⟨⟨x.val - (t.val * lenI + m - (spec.r - 1)), by omega⟩, Finset.mem_univ _, ?_⟩
          apply Fin.ext; dsimp only; omega
        · intro j _
          have hj := j.isLt
          have hx_off : t.val * lenI + (m - (spec.r - 1) + j.val) = t.val * lenI + m - (spec.r - 1) + j.val := by omega
          have htw : twistTerm spec n ⟨t.val * lenI + m - (spec.r - 1) + j.val, by omega⟩ g = spec.p := by
            have htu : twistUnitary spec.r n ⟨t.val * lenI + m - (spec.r - 1) + j.val, by omega⟩ g.U = 1 := by
              ext a b; unfold twistUnitary; rw [Matrix.one_apply]
              have hlt : ∀ s : Fin spec.r, ¬ n ≤ (t.val * lenI + m - (spec.r - 1) + j.val) + s.val := by
                intro s; have := s.isLt; omega
              have hprod_eq : (∏ s : Fin spec.r,
                  if n ≤ (t.val * lenI + m - (spec.r - 1) + j.val) + s.val then g.U (a s) (b s)
                  else if a s = b s then 1 else 0) =
                  ∏ s : Fin spec.r, if a s = b s then 1 else 0 :=
                Finset.prod_congr rfl (fun s _ => if_neg (hlt s))
              rw [hprod_eq]
              by_cases hab : a = b
              · subst hab; rw [if_pos rfl]
                exact Finset.prod_eq_one (fun s _ => if_pos rfl)
              · rw [if_neg hab]; obtain ⟨s, hs⟩ := Function.ne_iff.mp hab
                exact Finset.prod_eq_zero (Finset.mem_univ s) (if_neg hs)
            unfold twistTerm; rw [htu, Matrix.one_mul, Matrix.conjTranspose_one, Matrix.mul_one]
          rw [htw, ← embedSubinterval_eq_embedRingWindow, embedSubinterval_comp]
          ext σ τ; unfold embedSubinterval embedOnRing
          have hsite : ∀ s : Fin spec.r,
              ringSite n hn0 ⟨t.val * lenI + m - (spec.r - 1) + j.val, by omega⟩ s.val =
              ⟨t.val * lenI + (m - (spec.r - 1) + j.val) + s.val, by have := s.isLt; omega⟩ := by
            intro s; apply Fin.ext; dsimp only [ringSite]
            have := s.isLt
            rw [Nat.mod_eq_of_lt (by omega)]
            omega
          have hiff : (∀ k : Fin n, (k.val < t.val * lenI + (m - (spec.r - 1) + j.val) ∨
              t.val * lenI + (m - (spec.r - 1) + j.val) + spec.r ≤ k.val) → σ k = τ k) ↔
              (∀ k : Fin n, (∀ s : Fin spec.r, ringSite n hn0 ⟨t.val * lenI + m - (spec.r - 1) + j.val, by omega⟩ s.val ≠ k) → σ k = τ k) := by
            constructor
            · intro h k hk; apply h k; by_contra hnot; push Not at hnot
              exact hk ⟨k.val - (t.val * lenI + (m - (spec.r - 1) + j.val)), by omega⟩
                (by rw [hsite]; apply Fin.ext; dsimp only; omega)
            · intro h k hk; apply h k; intro s hs
              rw [hsite] at hs; have := congrArg Fin.val hs; dsimp only at this; have := s.isLt; omega
          by_cases hc : ∀ k : Fin n, (k.val < t.val * lenI + (m - (spec.r - 1) + j.val) ∨
              t.val * lenI + (m - (spec.r - 1) + j.val) + spec.r ≤ k.val) → σ k = τ k
          · rw [if_pos hc, if_pos (hiff.mp hc)]
            congr 1 <;> (funext s; rw [hsite])
          · rw [if_neg hc, if_neg (mt hiff.mpr hc)]
      dsimp only [ΔI]
      rw [embedRingWindow_sub, ← hK_eq, ← applyChannelOnWindow_embedRingWindow_inner (t.val * lenI) htI K HJ,
        hHJ_eq]
      unfold applyChannelOnWindow
      simp only [Matrix.mul_sum, Matrix.sum_mul]
      rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun x hx => ?_)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      rw [hPhi_inside t x hx]
      rfl
    simp_rw [hsplit_t]
    rw [← Finset.sum_biUnion]
    · symm
      refine Finset.sum_subset (Finset.subset_univ _) (fun x _ hnot => ?_)
      have hall : ∀ t : Fin m, ¬ hitsJ t x := fun t ht =>
        hnot (Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ t, Finset.mem_filter.mpr ⟨Finset.mem_univ x, ht⟩⟩)
      rw [hPhi_outside x hall, sub_self]
    · intro t₁ _ t₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hitsJ] at hx1 hx2
      have hval : t₁.val ≠ t₂.val := fun h => hne (Fin.ext h)
      rcases Nat.lt_or_gt_of_ne hval with hlt | hgt
      · have h1 : (t₁.val + 1) * lenI ≤ t₂.val * lenI := Nat.mul_le_mul_right lenI hlt
        have h2 : (t₁.val + 1) * lenI = t₁.val * lenI + lenI := by ring
        omega
      · have h1 : (t₂.val + 1) * lenI ≤ t₁.val * lenI := Nat.mul_le_mul_right lenI hgt
        have h2 : (t₂.val + 1) * lenI = t₂.val * lenI + lenI := by ring
        omega
  -- Step 3: By `T_g`-invariance of `ψ i`, every `t : Fin m` contributes identically `(applyUCPChoi ν ΔI) i i`!
  have hshift_eq : ∀ t : Fin m,
      star (ψ i) ⬝ᵥ (embedRingWindow (t.val * lenI) (ht_bound t) ΔI *ᵥ ψ i) =
      applyUCPChoi ν ΔI i i := by
    intro t
    have htI : 0 + t.val * lenI + lenI ≤ n := by have := ht_bound t; omega
    have hconj := twistedShiftUnitary_pow_conj_embedRingWindow spec hn0 g 0 (t.val * lenI) htI ΔI
    have hTpow : ∀ k : ℕ, (twistedShiftUnitary spec n hn0 g ^ k)ᴴ *ᵥ ψ i = (star (lam i) ^ k) • ψ i := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        have h1 : (twistedShiftUnitary spec n hn0 g)ᴴ *ᵥ ψ i = star (lam i) • ψ i := by
          have ha := congrArg (fun v => (twistedShiftUnitary spec n hn0 g)ᴴ *ᵥ v) (hψ_T i)
          rw [Matrix.mulVec_mulVec, hT_unit.2, Matrix.one_mulVec, Matrix.mulVec_smul] at ha
          have hb := congrArg (fun v => star (lam i) • v) ha.symm
          have hl2 : star (lam i) * lam i = 1 := by
            rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, hlam_1 i]; simp
          rw [smul_smul, hl2, one_smul] at hb; exact hb
        rw [pow_succ', Matrix.conjTranspose_mul, ← Matrix.mulVec_mulVec, h1, Matrix.mulVec_smul,
          ih, smul_smul, pow_succ']
    have hnorm_pow : star (star (lam i) ^ (t.val * lenI)) * (star (lam i) ^ (t.val * lenI)) = 1 := by
      rw [star_pow, star_star, ← mul_pow, Complex.star_def, Complex.mul_conj',
        ← Complex.ofReal_pow, hlam_1 i]; simp
    have hzero : 0 + t.val * lenI = t.val * lenI := zero_add _
    have hemb_eq : embedRingWindow (t.val * lenI) (ht_bound t) ΔI =
        embedRingWindow (0 + t.val * lenI) htI ΔI := by
      ext σ τ; simp [embedRingWindow, hzero]
    calc star (ψ i) ⬝ᵥ (embedRingWindow (t.val * lenI) (ht_bound t) ΔI *ᵥ ψ i)
        = star (ψ i) ⬝ᵥ (((twistedShiftUnitary spec n hn0 g ^ (t.val * lenI)) *
            embedRingWindow 0 hlenI_le ΔI *
            (twistedShiftUnitary spec n hn0 g ^ (t.val * lenI))ᴴ) *ᵥ ψ i) := by
            rw [hemb_eq, hconj]
      _ = star ((twistedShiftUnitary spec n hn0 g ^ (t.val * lenI))ᴴ *ᵥ ψ i) ⬝ᵥ
            (embedRingWindow 0 hlenI_le ΔI *ᵥ ((twistedShiftUnitary spec n hn0 g ^ (t.val * lenI))ᴴ *ᵥ ψ i)) := by
            rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
            congr 1; rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose]
      _ = (star (star (lam i) ^ (t.val * lenI)) * (star (lam i) ^ (t.val * lenI))) *
            (star (ψ i) ⬝ᵥ (embedRingWindow 0 hlenI_le ΔI *ᵥ ψ i)) := by
            rw [hTpow, Matrix.mulVec_smul, star_smul, smul_dotProduct, dotProduct_smul,
              smul_eq_mul, smul_eq_mul]; ring
      _ = applyUCPChoi ν ΔI i i := by
            rw [hnorm_pow, one_mul, applyUCPChoi_twoVecCompressionChoi]
  rw [hdecomp, Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum] at hglobal_ge
  simp_rw [hshift_eq] at hglobal_ge
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hglobal_ge
  have hm_rpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  rw [← neg_div, div_le_iff₀ hm_rpos]
  linarith

/-- **Finite-ring two-eigenvector admissibility with explicit eigenvector & compression witness
(TeX 1164–1170):** -/
theorem ring_two_eigenvector_admissible_witness (spec : SpinChainSpec)
    (m : ℕ) (hrm : spec.r ≤ m) (n : ℕ) (hn1 : 1 ≤ n) (hn : 16 * (m + 1) ^ 2 ≤ n)
    (g : OnSiteSymmetry spec) (l : ℝ) (hgap : ringGap spec n hn1 g ≤ l) :
    ∃ (ψ : Fin 2 → (Fin n → Fin spec.d) → ℂ) (lam : Fin 2 → ℂ),
      (∀ i j, star (ψ i) ⬝ᵥ ψ j = if i = j then 1 else 0) ∧
      ringHamiltonian spec n (Nat.lt_of_lt_of_le Nat.zero_lt_one hn1) g *ᵥ ψ 0 =
        (ringGroundEnergy spec n hn1 g : ℂ) • ψ 0 ∧
      ringHamiltonian spec n (Nat.lt_of_lt_of_le Nat.zero_lt_one hn1) g *ᵥ ψ 1 =
        (ringSecondEnergy spec n hn1 g : ℂ) • ψ 1 ∧
      (∀ i, twistedShiftUnitary spec n (Nat.lt_of_lt_of_le Nat.zero_lt_one hn1) g *ᵥ ψ i =
        lam i • ψ i) ∧
      (∀ i, ‖lam i‖ = 1) ∧
      AdmissibleNu spec.d spec.r m spec.hr hrm spec.p l
        (twoVecCompressionChoi 0 (by nlinarith : 0 + (m + (2 * m + 1) + m) ≤ n) ψ) := by
  have hn0 : 0 < n := Nat.lt_of_lt_of_le Nat.zero_lt_one hn1
  have hrn : spec.r ≤ n := by nlinarith [spec.hr]
  have hH := ringHamiltonian_isHermitian spec n hn0 g
  have hcard := two_le_card_ringConfig spec n hn1
  have hT_unit := twistedShiftUnitary_unitary spec n hn0 g
  have hT_comm : twistedShiftUnitary spec n hn0 g * ringHamiltonian spec n hn0 g =
      ringHamiltonian spec n hn0 g * twistedShiftUnitary spec n hn0 g := by
    have hconj := twistedShiftUnitary_conj_ringHamiltonian spec n hn0 hrn g
    calc twistedShiftUnitary spec n hn0 g * ringHamiltonian spec n hn0 g
        = twistedShiftUnitary spec n hn0 g * ringHamiltonian spec n hn0 g *
            ((twistedShiftUnitary spec n hn0 g)ᴴ * twistedShiftUnitary spec n hn0 g) := by
            rw [hT_unit.2, Matrix.mul_one]
      _ = (twistedShiftUnitary spec n hn0 g * ringHamiltonian spec n hn0 g *
            (twistedShiftUnitary spec n hn0 g)ᴴ) * twistedShiftUnitary spec n hn0 g := by
            simp only [Matrix.mul_assoc]
      _ = ringHamiltonian spec n hn0 g * twistedShiftUnitary spec n hn0 g := by rw [hconj]
  obtain ⟨ψ, lam, hortho, hψ0_H, hψ1_H, hψ_T, hlam_1⟩ :=
    exists_two_joint_eigenvectors hH hcard hT_unit.1 hT_unit.2 hT_comm
  exact ⟨ψ, lam, hortho, hψ0_H, hψ1_H, hψ_T, hlam_1,
    ring_joint_eigenvectors_admissible spec m hrm n hn1 hn g l ψ lam (ringSecondEnergy spec n hn1 g)
      hgap (le_trans (ringGap_nonneg spec n hn1 g) hgap) hortho hψ0_H hψ1_H hψ_T hlam_1⟩

/-- **General Bounded-Energy Shifted-Spectrum Admissible Witness (TeX 628–644):**
For ANY `lam_ev ∈ ringShiftedSpectrum spec n hn1 g` with `0 < lam_ev ≤ l`, constructs two
orthonormal joint eigenvectors `ψ : Fin 2 → ...` of `H_{n,g}` (`E_0` and `E_0 + lam_ev`) and `T_g`
whose `2×2` compression Choi map satisfies `AdmissibleNu ... l`! -/
theorem ring_shifted_eigenvalue_admissible_witness (spec : SpinChainSpec)
    (m : ℕ) (hrm : spec.r ≤ m) (n : ℕ) (hn1 : 1 ≤ n) (hn : 16 * (m + 1) ^ 2 ≤ n)
    (g : OnSiteSymmetry spec) (l lam_ev : ℝ)
    (hlam_mem : lam_ev ∈ ringShiftedSpectrum spec n hn1 g)
    (hlam_pos : 0 < lam_ev) (hlam_le : lam_ev ≤ l) :
    ∃ (ψ : Fin 2 → (Fin n → Fin spec.d) → ℂ) (lamT : Fin 2 → ℂ),
      (∀ i j, star (ψ i) ⬝ᵥ ψ j = if i = j then 1 else 0) ∧
      ringHamiltonian spec n (Nat.lt_of_lt_of_le Nat.zero_lt_one hn1) g *ᵥ ψ 0 =
        (ringGroundEnergy spec n hn1 g : ℂ) • ψ 0 ∧
      ringHamiltonian spec n (Nat.lt_of_lt_of_le Nat.zero_lt_one hn1) g *ᵥ ψ 1 =
        ((ringGroundEnergy spec n hn1 g + lam_ev : ℝ) : ℂ) • ψ 1 ∧
      (∀ i, twistedShiftUnitary spec n (Nat.lt_of_lt_of_le Nat.zero_lt_one hn1) g *ᵥ ψ i =
        lamT i • ψ i) ∧
      (∀ i, ‖lamT i‖ = 1) ∧
      AdmissibleNu spec.d spec.r m spec.hr hrm spec.p l
        (twoVecCompressionChoi 0 (by nlinarith : 0 + (m + (2 * m + 1) + m) ≤ n) ψ) := by
  have hn0 : 0 < n := Nat.lt_of_lt_of_le Nat.zero_lt_one hn1
  have hrn : spec.r ≤ n := by nlinarith [spec.hr]
  let H := ringHamiltonian spec n hn0 g
  let T := twistedShiftUnitary spec n hn0 g
  have hH := ringHamiltonian_isHermitian spec n hn0 g
  have hcard := two_le_card_ringConfig spec n hn1
  have hT_unit := twistedShiftUnitary_unitary spec n hn0 g
  have hT_comm : T * H = H * T := by
    have hconj := twistedShiftUnitary_conj_ringHamiltonian spec n hn0 hrn g
    calc T * H = T * H * (Tᴴ * T) := by rw [hT_unit.2, Matrix.mul_one]
      _ = (T * H * Tᴴ) * T := by simp only [Matrix.mul_assoc]
      _ = H * T := by rw [hconj]
  have hex_unit_eig : ∀ (W : Submodule ℂ ((Fin n → Fin spec.d) → ℂ)),
      (∃ w ∈ W, w ≠ 0) →
      (∀ w ∈ W, T *ᵥ w ∈ W) →
      ∃ (u : (Fin n → Fin spec.d) → ℂ) (c : ℂ),
        u ∈ W ∧ star u ⬝ᵥ u = 1 ∧ T *ᵥ u = c • u ∧ ‖c‖ = 1 := by
    intro W ⟨w₀, hw₀W, hw₀_ne⟩ hWinv
    let fT : Module.End ℂ W :=
      { toFun := fun v => ⟨T *ᵥ v.1, hWinv v.1 v.2⟩
        map_add' := fun x y => Subtype.ext (Matrix.mulVec_add T x.1 y.1)
        map_smul' := fun c x => Subtype.ext (Matrix.mulVec_smul T c x.1) }
    have : Nontrivial W := ⟨⟨⟨w₀, hw₀W⟩, ⟨0, W.zero_mem⟩, fun h => hw₀_ne (congrArg Subtype.val h)⟩⟩
    obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue fT
    obtain ⟨v, hv_mem, hv_ne⟩ := hc.exists_hasEigenvector
    have hv_eq : T *ᵥ v.1 = c • v.1 := congrArg Subtype.val (Module.End.mem_eigenspace_iff.mp hv_mem)
    have hv1_ne : v.1 ≠ 0 := fun h => hv_ne (Subtype.ext h)
    have hnorm_pos : 0 < ∑ x : Fin n → Fin spec.d, ‖v.1 x‖ ^ 2 := by
      obtain ⟨x, hx⟩ := Function.ne_iff.mp hv1_ne
      exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨x, Finset.mem_univ _, sq_pos_of_pos (norm_pos_iff.mpr hx)⟩
    let r : ℝ := Real.sqrt (∑ x : Fin n → Fin spec.d, ‖v.1 x‖ ^ 2)
    have hr_pos : 0 < r := Real.sqrt_pos.mpr hnorm_pos
    let u : (Fin n → Fin spec.d) → ℂ := ((r⁻¹ : ℝ) : ℂ) • v.1
    have hu1 : star u ⬝ᵥ u = 1 := by
      have hsq : ∑ x : Fin n → Fin spec.d, ‖u x‖ ^ 2 = 1 := by
        simp only [u, Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hr_pos), mul_pow, ← Finset.mul_sum, inv_pow]
        dsimp only [r]
        rw [Real.sq_sqrt (le_of_lt hnorm_pos)]
        exact inv_mul_cancel₀ (ne_of_gt hnorm_pos)
      have hC : ((∑ x : Fin n → Fin spec.d, ‖u x‖ ^ 2 : ℝ) : ℂ) = 1 := by exact_mod_cast hsq
      rw [Complex.ofReal_sum] at hC; rw [← hC]
      simp only [dotProduct, Pi.star_apply]
      refine Finset.sum_congr rfl (fun x _ => by rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow])
    have huT : T *ᵥ u = c • u := by dsimp only [u]; rw [Matrix.mulVec_smul, hv_eq, smul_comm]
    have hc1 : ‖c‖ = 1 := by
      have hnorm_eq : star (T *ᵥ u) ⬝ᵥ (T *ᵥ u) = 1 := by
        rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hT_unit.2,
          Matrix.one_mulVec, hu1]
      rw [huT, star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
        hu1, mul_one, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow] at hnorm_eq
      have hsq : ‖c‖ ^ 2 = 1 := by exact_mod_cast hnorm_eq
      nlinarith [norm_nonneg c]
    exact ⟨u, c, W.smul_mem _ v.2, hu1, huT, hc1⟩
  let e0 : ℝ := ringGroundEnergy spec n hn1 g
  let e1 : ℝ := e0 + lam_ev
  let equiv := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n → Fin spec.d)))
  have heig_sub : ∀ (μ : ℝ) (k : Fin (Fintype.card (Fin n → Fin spec.d))),
      hH.eigenvalues₀ k = μ →
      ∃ (u : (Fin n → Fin spec.d) → ℂ) (c : ℂ),
        H *ᵥ u = (μ : ℂ) • u ∧ star u ⬝ᵥ u = 1 ∧ T *ᵥ u = c • u ∧ ‖c‖ = 1 := by
    intro μ k hk
    let W : Submodule ℂ ((Fin n → Fin spec.d) → ℂ) :=
      { carrier := { v | H *ᵥ v = (μ : ℂ) • v }
        add_mem' := fun hx hy => by
          change H *ᵥ (_ + _) = _
          rw [Matrix.mulVec_add, hx, hy, smul_add]
        zero_mem' := by change H *ᵥ 0 = _; simp
        smul_mem' := fun a _ hx => by
          change H *ᵥ (a • _) = _
          rw [Matrix.mulVec_smul, hx, smul_comm] }
    let b := (hH.eigenvectorBasis (equiv k)).ofLp
    have hb_eig : H *ᵥ b = (μ : ℂ) • b := by
      have h1 := hH.mulVec_eigenvectorBasis (equiv k)
      have hev : hH.eigenvalues (equiv k) = hH.eigenvalues₀ k := by
        simp [Matrix.IsHermitian.eigenvalues, equiv]
      rw [hev, hk] at h1
      ext x
      have hx := congrFun h1 x
      simpa [b, Pi.smul_apply, Complex.real_smul] using hx
    have hb_ne : b ≠ 0 := by
      have hnrm : ‖hH.eigenvectorBasis (equiv k)‖ = 1 := hH.eigenvectorBasis.orthonormal.1 (equiv k)
      intro h0
      have : hH.eigenvectorBasis (equiv k) = 0 := by
        ext x; exact congrFun h0 x
      rw [this, norm_zero] at hnrm; norm_num at hnrm
    have hWinv : ∀ w ∈ W, T *ᵥ w ∈ W := by
      intro w hw
      change H *ᵥ (T *ᵥ w) = (μ : ℂ) • (T *ᵥ w)
      rw [Matrix.mulVec_mulVec, ← hT_comm, ← Matrix.mulVec_mulVec, hw, Matrix.mulVec_smul]
    obtain ⟨u, c, huW, hu1, huT, hc1⟩ := hex_unit_eig W ⟨b, hb_eig, hb_ne⟩ hWinv
    exact ⟨u, c, huW, hu1, huT, hc1⟩
  have hcard := two_le_card_ringConfig spec n hn1
  obtain ⟨u0, c0, hu0H, hu01, hu0T, hc01⟩ :=
    heig_sub e0 ⟨Fintype.card (Fin n → Fin spec.d) - 1, by omega⟩ rfl
  obtain ⟨k1, hk1⟩ := hlam_mem
  have hk1' : hH.eigenvalues₀ k1 = e1 := by
    dsimp only [e1, e0]
    linarith [hk1]
  obtain ⟨u1, c1, hu1H, hu11, hu1T, hc11⟩ := heig_sub e1 k1 hk1'
  have horth01 : star u0 ⬝ᵥ u1 = 0 := by
    have h1 : star u0 ⬝ᵥ (H *ᵥ u1) = (e1 : ℂ) * (star u0 ⬝ᵥ u1) := by
      rw [hu1H, dotProduct_smul, smul_eq_mul]
    have h2 : star u0 ⬝ᵥ (H *ᵥ u1) = (e0 : ℂ) * (star u0 ⬝ᵥ u1) := by
      rw [Matrix.dotProduct_mulVec]
      have hstar : star (H *ᵥ u0) = star u0 ᵥ* H := by
        rw [Matrix.star_mulVec, hH.eq]
      rw [← hstar, hu0H, star_smul, smul_dotProduct, smul_eq_mul,
        Complex.star_def, Complex.conj_ofReal]
    have hdiff : ((e1 - e0 : ℝ) : ℂ) * (star u0 ⬝ᵥ u1) = 0 := by
      push_cast; linear_combination h1.symm.trans h2
    have hne : ((e1 - e0 : ℝ) : ℂ) ≠ 0 := by
      apply Complex.ofReal_ne_zero.mpr
      dsimp only [e1]; linarith
    exact (mul_eq_zero.mp hdiff).resolve_left hne
  have horth10 : star u1 ⬝ᵥ u0 = 0 := by
    have h : star (star u0 ⬝ᵥ u1) = star u1 ⬝ᵥ u0 := by
      simp [dotProduct, star_sum, star_mul, mul_comm]
    rw [← h, horth01, star_zero]
  let ψ : Fin 2 → (Fin n → Fin spec.d) → ℂ := ![u0, u1]
  let lamT : Fin 2 → ℂ := ![c0, c1]
  have hortho : ∀ i j : Fin 2, star (ψ i) ⬝ᵥ ψ j = if i = j then 1 else 0 := by
    intro i j; fin_cases i <;> fin_cases j <;> simp [ψ, hu01, hu11, horth01, horth10]
  have hψT : ∀ i : Fin 2, T *ᵥ ψ i = lamT i • ψ i := by
    intro i; fin_cases i <;> simp [ψ, lamT, hu0T, hu1T]
  have hlam1 : ∀ i : Fin 2, ‖lamT i‖ = 1 := by
    intro i; fin_cases i <;> simp [lamT, hc01, hc11]
  refine ⟨ψ, lamT, hortho, hu0H, hu1H, hψT, hlam1, ?_⟩
  exact ring_joint_eigenvectors_admissible spec m hrm n hn1 hn g l ψ lamT e1
    (by dsimp only [e1, e0]; linarith) (le_trans (le_of_lt hlam_pos) hlam_le)
    hortho hu0H hu1H hψT hlam1

/-- **Finite-ring two-eigenvector admissibility (existential wrapper).** -/
theorem ring_two_eigenvector_admissible (spec : SpinChainSpec)
    (m : ℕ) (hrm : spec.r ≤ m) (n : ℕ) (hn1 : 1 ≤ n) (hn : 16 * (m + 1) ^ 2 ≤ n)
    (g : OnSiteSymmetry spec) (l : ℝ) (hgap : ringGap spec n hn1 g ≤ l) :
    ∃ ν : ChoiMatrix (Fin (m + (2 * m + 1) + m) → Fin spec.d) (Fin 2),
      AdmissibleNu spec.d spec.r m spec.hr hrm spec.p l ν := by
  obtain ⟨ψ, _, _, _, _, _, _, hadm⟩ :=
    ring_two_eigenvector_admissible_witness spec m hrm n hn1 hn g l hgap
  exact ⟨twoVecCompressionChoi 0 (by nlinarith) ψ, hadm⟩

/-! ### Part 3B: Diagonal weak-* compactness & ground-state proof for admissible `ν_m` (TeX 1170–1179) -/

/-- Restrict a `2×2`-valued UCP Choi matrix from `len` sites to the subinterval `[off, off + sub)`. -/
def restrictChoi {d sub len : ℕ} (off : ℕ) (hbound : off + sub ≤ len)
    (C : ChoiMatrix (Fin len → Fin d) (Fin 2)) :
    ChoiMatrix (Fin sub → Fin d) (Fin 2) :=
  let lift (env : { k : Fin len // k.val < off ∨ off + sub ≤ k.val } → Fin d)
      (a : Fin sub → Fin d) : Fin len → Fin d := fun k =>
    if hk : off ≤ k.val ∧ k.val < off + sub then a ⟨k.val - off, by omega⟩
    else env ⟨k, by omega⟩
  fun p q =>
    ∑ env : { k : Fin len // k.val < off ∨ off + sub ≤ k.val } → Fin d,
      C (p.1, lift env p.2) (q.1, lift env q.2)

theorem applyUCPChoi_restrictChoi {d sub len : ℕ} (off : ℕ) (hbound : off + sub ≤ len)
    (C : ChoiMatrix (Fin len → Fin d) (Fin 2))
    (A : LocalObs d sub) :
    applyUCPChoi (restrictChoi off hbound C) A = applyUCPChoi C (embedSubinterval off hbound A) := by
  let lift (env : { k : Fin len // k.val < off ∨ off + sub ≤ k.val } → Fin d)
      (a : Fin sub → Fin d) : Fin len → Fin d := fun k =>
    if hk : off ≤ k.val ∧ k.val < off + sub then a ⟨k.val - off, by omega⟩
    else env ⟨k, by omega⟩
  let e : (Fin sub → Fin d) × ({ k : Fin len // k.val < off ∨ off + sub ≤ k.val } → Fin d) ≃
      (Fin len → Fin d) :=
    { toFun := fun p => lift p.2 p.1
      invFun := fun ρ => (fun k => ρ ⟨off + k.val, by omega⟩, fun k => ρ k.1)
      left_inv := fun ⟨a, env⟩ => by
        refine Prod.ext ?_ ?_
        · funext k
          have hc : off ≤ off + k.val ∧ off + k.val < off + sub := ⟨Nat.le_add_right _ _, by omega⟩
          simp [lift, hc]
        · funext k
          have hnot : ¬ (off ≤ k.1.val ∧ k.1.val < off + sub) := by have := k.2; omega
          simp [lift, hnot]
      right_inv := fun ρ => by
        funext k; dsimp only [lift]; split_ifs with hk
        · congr 1; apply Fin.ext; exact Nat.add_sub_of_le hk.1
        · rfl }
  ext i j
  unfold applyUCPChoi restrictChoi
  symm
  rw [Fintype.sum_equiv e.symm _ (fun p =>
    ∑ ρ₂, C (i, e p) (j, ρ₂) * embedSubinterval off hbound A (e p) ρ₂) (fun _ => by simp)]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  have hinner : ∀ env : { k : Fin len // k.val < off ∨ off + sub ≤ k.val } → Fin d,
      (∑ ρ₂, C (i, e (a, env)) (j, ρ₂) * embedSubinterval off hbound A (e (a, env)) ρ₂) =
      ∑ b : Fin sub → Fin d, C (i, lift env a) (j, lift env b) * A a b := by
    intro env
    rw [Fintype.sum_equiv e.symm _ (fun q =>
      C (i, e (a, env)) (j, e q) * embedSubinterval off hbound A (e (a, env)) (e q))
      (fun _ => by simp), Fintype.sum_prod_type_right]
    rw [Finset.sum_eq_single env]
    · refine Finset.sum_congr rfl (fun b _ => ?_)
      have hout : ∀ k : Fin len, (k.val < off ∨ off + sub ≤ k.val) → lift env a k = lift env b k := by
        intro k hk; dsimp only [lift]; rw [dif_neg (by omega), dif_neg (by omega)]
      have hin_a : (fun k : Fin sub => lift env a ⟨off + k.val, by omega⟩) = a := by
        funext k; dsimp only [lift]
        have hc : off ≤ off + k.val ∧ off + k.val < off + sub := ⟨Nat.le_add_right _ _, by omega⟩
        rw [dif_pos hc]; congr 1; apply Fin.ext; exact Nat.add_sub_cancel_left _ _
      have hin_b : (fun k : Fin sub => lift env b ⟨off + k.val, by omega⟩) = b := by
        funext k; dsimp only [lift]
        have hc : off ≤ off + k.val ∧ off + k.val < off + sub := ⟨Nat.le_add_right _ _, by omega⟩
        rw [dif_pos hc]; congr 1; apply Fin.ext; exact Nat.add_sub_cancel_left _ _
      simp only [e, Equiv.coe_fn_mk, embedSubinterval, if_pos hout, hin_a, hin_b]
    · intro env' _ hne
      refine Finset.sum_eq_zero (fun b _ => ?_)
      have ⟨k, hk⟩ : ∃ k, env k ≠ env' k := by
        by_contra hall; push Not at hall; exact hne (funext (fun k => (hall k).symm))
      have hnot : ¬ ∀ w : Fin len, (w.val < off ∨ off + sub ≤ w.val) → lift env a w = lift env' b w := by
        intro hall; apply hk
        have h := hall k.1 k.2
        dsimp only [lift] at h
        rwa [dif_neg (by have := k.2; omega), dif_neg (by have := k.2; omega)] at h
      simp [e, embedSubinterval, hnot]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  simp_rw [hinner]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  rw [Finset.sum_mul]

theorem restrictChoi_isUCPChoi {d sub len : ℕ} (off : ℕ) (hbound : off + sub ≤ len)
    {C : ChoiMatrix (Fin len → Fin d) (Fin 2)}
    (hC : IsUCPChoi C) :
    IsUCPChoi (restrictChoi off hbound C) := by
  rw [isUCPChoi_iff_applyUCPChoi_one]
  refine ⟨?_, ?_⟩
  · let lift (env : { k : Fin len // k.val < off ∨ off + sub ≤ k.val } → Fin d)
        (a : Fin sub → Fin d) : Fin len → Fin d := fun k =>
      if hk : off ≤ k.val ∧ k.val < off + sub then a ⟨k.val - off, by omega⟩
      else env ⟨k, by omega⟩
    have heq : restrictChoi off hbound C =
        ∑ env : { k : Fin len // k.val < off ∨ off + sub ≤ k.val } → Fin d,
          C.submatrix (fun p => (p.1, lift env p.2)) (fun q => (q.1, lift env q.2)) := by
      ext p q; simp [restrictChoi, Matrix.sum_apply, Matrix.submatrix_apply, lift]
    rw [heq]
    exact posSemidef_sum (fun env _ => hC.1.submatrix _)
  · rw [applyUCPChoi_restrictChoi, embedSubinterval_one, applyUCPChoi_one hC]

/-- A dummy canonical UCP Choi matrix on `len` sites (evaluation at the all-zero basis vector). -/
private def defaultUCPChoi {d : ℕ} (hd : 0 < d) (len : ℕ) :
    ChoiMatrix (Fin len → Fin d) (Fin 2) :=
  let z0 : Fin len → Fin d := fun _ => ⟨0, hd⟩
  krausChoi (fun (s : Fin 2) => (Matrix.of fun (a : Fin len → Fin d) (i : Fin 2) =>
    if a = z0 ∧ i = s then (1 : ℂ) else 0))

private theorem defaultUCPChoi_isUCPChoi {d : ℕ} (hd : 0 < d) (len : ℕ) :
    IsUCPChoi (defaultUCPChoi hd len) := by
  unfold defaultUCPChoi
  dsimp only
  refine krausChoi_isUCPChoi _ ?_
  ext i j
  rw [Matrix.sum_apply, Matrix.one_apply]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply]
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single (fun _ => ⟨0, hd⟩)]
    · by_cases hij : i = j
      · subst hij; simp
      · simp [hij, Ne.symm hij]
    · intro a _ ha; simp [ha]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · intro s _ hs
    refine Finset.sum_eq_zero (fun a _ => ?_)
    simp [Ne.symm hs]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-- Build a `MatrixValuedLineMap d` from a consistent sequence of UCP Choi matrices on `[-K, K]`. -/
def matrixMapOfConsistentChoi {d : ℕ}
    (C : ∀ K : ℕ, ChoiMatrix (Fin (2 * K + 1) → Fin d) (Fin 2))
    (hC_ucp : ∀ K, IsUCPChoi (C K))
    (hC_cons : ∀ (K₁ K₂ : ℕ) (h : K₁ ≤ K₂) (A : LocalObs d (2 * K₁ + 1)),
      applyUCPChoi (C K₂) (embedSubinterval (K₂ - K₁) (by omega) A) = applyUCPChoi (C K₁) A) :
    MatrixValuedLineMap d :=
  let radius (a : ℤ) (m : ℕ) : ℕ := a.natAbs + m
  have heval_mono : ∀ (K₁ K₂ : ℕ) (hK : K₁ ≤ K₂) (a : ℤ) (m : ℕ)
      (hL₁ : (-(K₁ : ℤ)) ≤ a) (hR₁ : a + (m : ℤ) ≤ (K₁ : ℤ) + 1) (X : LocalObs d m),
      applyUCPChoi (C K₂) (embedSubinterval (a + (K₂ : ℤ)).toNat (by omega) X) =
        applyUCPChoi (C K₁) (embedSubinterval (a + (K₁ : ℤ)).toNat (by omega) X) := by
    intro K₁ K₂ hK a m hL₁ hR₁ X
    rw [← hC_cons K₁ K₂ hK, embedSubinterval_comp]
    congr 1
    have hoff : (K₂ - K₁) + (a + (K₁ : ℤ)).toNat = (a + (K₂ : ℤ)).toNat := by omega
    ext σ τ; simp [embedSubinterval, hoff]
  { eval := fun a m X =>
      applyUCPChoi (C (radius a m)) (embedSubinterval (a + (radius a m : ℤ)).toNat (by dsimp only [radius]; omega) X)
    map_add := fun a m X Y => by rw [embedSubinterval_add, applyUCPChoi_add]
    map_smul := fun a m c X => by rw [embedSubinterval_smul, applyUCPChoi_smul]
    map_one := fun a m => by rw [embedSubinterval_one, applyUCPChoi_one (hC_ucp _)]
    map_conjTranspose := fun a m X => by
      rw [← embedSubinterval_conjTranspose, applyUCPChoi_conjTranspose (hC_ucp _).1.isHermitian]
    map_pos := fun a m A hA => by
      refine applyUCPChoi_posSemidef (hC_ucp _).1 ?_
      -- `embedSubinterval` of a PSD matrix is PSD (since `A = Bᴴ * B` via spectral decomp)!
      let hH := hA.isHermitian
      let U : LocalObs d m := (hH.eigenvectorUnitary : LocalObs d m)
      have hst : A = U * Matrix.diagonal (fun k => ((hH.eigenvalues k : ℝ) : ℂ)) * Uᴴ := by
        simpa [U, Unitary.conjStarAlgAut_apply, Function.comp_def, Matrix.star_eq_conjTranspose]
          using hH.spectral_theorem
      let B : LocalObs d m :=
        Matrix.diagonal (fun k => ((Real.sqrt (hH.eigenvalues k) : ℝ) : ℂ)) * Uᴴ
      have hAB : A = Bᴴ * B := by
        dsimp only [B]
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
      rw [hAB, embedSubinterval_mul, ← embedSubinterval_conjTranspose]
      exact Matrix.posSemidef_conjTranspose_mul_self _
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

theorem matrixMapOfConsistentChoi_eval_eq {d : ℕ}
    (C : ∀ K : ℕ, ChoiMatrix (Fin (2 * K + 1) → Fin d) (Fin 2))
    (hC_ucp : ∀ K, IsUCPChoi (C K))
    (hC_cons : ∀ (K₁ K₂ : ℕ) (h : K₁ ≤ K₂) (A : LocalObs d (2 * K₁ + 1)),
      applyUCPChoi (C K₂) (embedSubinterval (K₂ - K₁) (by omega) A) = applyUCPChoi (C K₁) A)
    (K : ℕ) (a : ℤ) (m : ℕ) (hL : (-(K : ℤ)) ≤ a) (hR : a + (m : ℤ) ≤ (K : ℤ) + 1)
    (X : LocalObs d m) :
    (matrixMapOfConsistentChoi C hC_ucp hC_cons).eval a m X =
      applyUCPChoi (C K) (embedSubinterval (a + (K : ℤ)).toNat (by omega) X) := by
  let K_r := a.natAbs + m
  let K_big := max K K_r
  have h1 : applyUCPChoi (C K_big) (embedSubinterval (a + (K_big : ℤ)).toNat (by dsimp only [K_big, K_r]; omega) X) =
      applyUCPChoi (C K) (embedSubinterval (a + (K : ℤ)).toNat (by omega) X) := by
    rw [← hC_cons K K_big (le_max_left _ _), embedSubinterval_comp]
    congr 1
    have hoff : (K_big - K) + (a + (K : ℤ)).toNat = (a + (K_big : ℤ)).toNat := by
      dsimp only [K_big]; omega
    ext σ τ; simp [embedSubinterval, hoff]
  have h2 : applyUCPChoi (C K_big) (embedSubinterval (a + (K_big : ℤ)).toNat (by dsimp only [K_big, K_r]; omega) X) =
      applyUCPChoi (C K_r) (embedSubinterval (a + (K_r : ℤ)).toNat (by dsimp only [K_r]; omega) X) := by
    rw [← hC_cons K_r K_big (le_max_right _ _), embedSubinterval_comp]
    congr 1
    have hoff : (K_big - K_r) + (a + (K_r : ℤ)).toNat = (a + (K_big : ℤ)).toNat := by
      dsimp only [K_big]; omega
    ext σ τ; simp [embedSubinterval, hoff]
  exact h2.symm.trans h1

private theorem lineState_eval_continuous {d : ℕ} (ω : InfiniteLineState d) (a : ℤ) (m : ℕ) :
    Continuous (fun A : LocalObs d m => ω.eval a m A) := by
  have heq : (fun A : LocalObs d m => ω.eval a m A) =
      fun A => ∑ σ, ∑ τ, A σ τ * ω.eval a m (Matrix.single σ τ 1) := by
    funext A
    have hdecomp : A = ∑ σ : Fin m → Fin d, ∑ τ : Fin m → Fin d,
        A σ τ • (Matrix.single σ τ (1 : ℂ) : LocalObs d m) := by
      ext x y; simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.single_apply]
      rw [Finset.sum_eq_single x]
      · rw [Finset.sum_eq_single y]
        · simp
        · intro b _ hb; simp [hb, hb.symm]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      · intro a' _ ha'
        refine Finset.sum_eq_zero (fun b _ => ?_)
        simp [ha', ha'.symm]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    have hsum : ∀ {η : Type} (s : Finset η) (f : η → LocalObs d m),
        ω.eval a m (∑ i ∈ s, f i) = ∑ i ∈ s, ω.eval a m (f i) := by
      intro η s f; classical
      induction s using Finset.induction with
      | empty =>
        have h0 : ω.eval a m 0 = 0 := by have := ω.map_smul a m 0 0; simpa using this
        simpa using h0
      | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, ω.map_add, ih]
    conv_lhs => rw [hdecomp]
    rw [hsum Finset.univ (fun σ => ∑ τ : Fin m → Fin d, A σ τ • (Matrix.single σ τ (1 : ℂ) : LocalObs d m))]
    refine Finset.sum_congr rfl (fun σ _ => ?_)
    rw [hsum Finset.univ (fun τ => A σ τ • (Matrix.single σ τ (1 : ℂ) : LocalObs d m))]
    refine Finset.sum_congr rfl (fun τ _ => ω.map_smul a m _ _)
  rw [heq]
  refine continuous_finset_sum _ (fun σ _ => continuous_finset_sum _ (fun τ _ => ?_))
  have hcoord : Continuous (fun A : LocalObs d m => A σ τ) :=
    (continuous_apply τ).comp (continuous_apply σ)
  exact hcoord.mul continuous_const

private theorem meetingHam_isHermitian (spec : SpinChainSpec) (len : ℕ) :
    (meetingHam spec len).IsHermitian := by
  unfold meetingHam
  cases len with
  | zero => exact Matrix.isHermitian_zero
  | succ m' =>
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [embedSubinterval_conjTranspose, spec.hp_herm.eq]

/-- Step 1 of `groundState_of_local_kraus_ineq`: unitary spectral variation `U_t = U diag(e^{i t μ}) Uᴴ`
proves `ω([H, Y]) = 0` for every Hermitian local observable `Y`. -/
private theorem groundState_comm_zero_of_local_kraus_ineq (spec : SpinChainSpec) (ω : InfiniteLineState spec.d)
    (hvar : ∀ (a : ℤ) (len : ℕ) (K : Fin 2 → LocalObs spec.d len),
      (∑ s : Fin 2, (K s)ᴴ * K s = 1) →
      0 ≤ (ω.eval (a - ↑(spec.r - 1)) ((spec.r - 1) + len + (spec.r - 1))
        ((∑ s : Fin 2,
            (shiftEmbed (spec.r - 1) len (spec.r - 1) (K s))ᴴ *
              meetingHam spec len *
              shiftEmbed (spec.r - 1) len (spec.r - 1) (K s)) -
          meetingHam spec len)).re)
    (a : ℤ) (len : ℕ) (Y : LocalObs spec.d len) (hY : Y.IsHermitian) :
    ω.eval (a - ↑(spec.r - 1)) ((spec.r - 1) + len + (spec.r - 1)) (localCommutator spec len Y) = 0 := by
  let a' : ℤ := a - ↑(spec.r - 1)
  let L' : ℕ := (spec.r - 1) + len + (spec.r - 1)
  let H : LocalObs spec.d L' := meetingHam spec len
  let Ye : LocalObs spec.d L' := shiftEmbed (spec.r - 1) len (spec.r - 1) Y
  let U : LocalObs spec.d len := (hY.eigenvectorUnitary : LocalObs spec.d len)
  have hU1 : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hY.eigenvectorUnitary.property
  have hU2 : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hY.eigenvectorUnitary.property
  have hY_spec : Y = U * Matrix.diagonal (fun k => ((hY.eigenvalues k : ℝ) : ℂ)) * Uᴴ := by
    simpa [U, Unitary.conjStarAlgAut_apply, Function.comp_def, Matrix.star_eq_conjTranspose]
      using hY.spectral_theorem
  let Ut : ℝ → LocalObs spec.d len := fun t =>
    U * Matrix.diagonal (fun k => Complex.exp (Complex.I * ((t * hY.eigenvalues k : ℝ) : ℂ))) * Uᴴ
  have hUt_unit : ∀ t : ℝ, (Ut t)ᴴ * Ut t = 1 := by
    intro t; dsimp only [Ut]
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.diagonal_conjTranspose]
    calc U * (Matrix.diagonal (star fun k => Complex.exp (Complex.I * ↑(t * hY.eigenvalues k))) * Uᴴ) *
          (U * Matrix.diagonal (fun k => Complex.exp (Complex.I * ↑(t * hY.eigenvalues k))) * Uᴴ)
        = U * (Matrix.diagonal (star fun k => Complex.exp (Complex.I * ↑(t * hY.eigenvalues k))) *
            (Uᴴ * U) * Matrix.diagonal (fun k => Complex.exp (Complex.I * ↑(t * hY.eigenvalues k)))) * Uᴴ := by
            simp only [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal (fun _ => (1 : ℂ))) * Uᴴ := by
            rw [hU2, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
            congr 1; congr 1; ext x y; simp only [Matrix.diagonal_apply]
            split_ifs with hxy
            · subst hxy
              simp only [Pi.star_apply, Complex.star_def, ← Complex.exp_conj, map_mul,
                Complex.conj_I, Complex.conj_ofReal, neg_mul, ← Complex.exp_add, neg_add_cancel,
                Complex.exp_zero]
            · rfl
      _ = 1 := by simp [Matrix.diagonal_one, hU1]
  have hUt_lim : Tendsto (fun t : ℝ => ((t⁻¹ : ℝ) : ℂ) • (Ut t - 1)) (𝓝[≠] 0) (nhds (Complex.I • Y)) := by
    have h1U : (1 : LocalObs spec.d len) = U * Matrix.diagonal (fun _ => (1 : ℂ)) * Uᴴ := by
      simp [Matrix.diagonal_one, hU1]
    have hUt_diff : ∀ t : ℝ, ((t⁻¹ : ℝ) : ℂ) • (Ut t - 1) =
        U * Matrix.diagonal (fun k =>
          ((t⁻¹ : ℝ) : ℂ) * (Complex.exp (Complex.I * ((t * hY.eigenvalues k : ℝ) : ℂ)) - 1)) * Uᴴ := by
      intro t; dsimp only [Ut]
      conv_lhs => rw [h1U]
      rw [← Matrix.sub_mul, ← Matrix.mul_sub, ← Matrix.smul_mul, ← Matrix.mul_smul]
      congr 1; congr 1; ext x y; simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.diagonal_apply, smul_eq_mul]
      split_ifs <;> simp
    have hY_eq : Complex.I • Y =
        U * Matrix.diagonal (fun k => Complex.I * ((hY.eigenvalues k : ℝ) : ℂ)) * Uᴴ := by
      conv_lhs => rw [hY_spec]
      rw [← Matrix.smul_mul, ← Matrix.mul_smul]
      congr 1; congr 1; ext x y; simp only [Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul]
      split_ifs <;> simp
    simp_rw [hUt_diff]; rw [hY_eq]
    refine tendsto_pi_nhds.mpr (fun σ => tendsto_pi_nhds.mpr (fun τ => ?_))
    simp only [Matrix.mul_apply, Matrix.diagonal_apply]
    refine tendsto_finset_sum _ (fun k₁ _ => (tendsto_finset_sum _ (fun k₂ _ => ?_)).mul tendsto_const_nhds)
    by_cases h12 : k₂ = k₁
    · subst h12; simp only [↓reduceIte]
      refine tendsto_const_nhds.mul ?_
      have hd : HasDerivAt (fun t : ℝ => Complex.exp (Complex.I * ((t * hY.eigenvalues k₂ : ℝ) : ℂ)))
          (Complex.I * ((hY.eigenvalues k₂ : ℝ) : ℂ)) 0 := by
        have hlin : HasDerivAt (fun t : ℝ => Complex.I * ((t * hY.eigenvalues k₂ : ℝ) : ℂ))
            (Complex.I * ((hY.eigenvalues k₂ : ℝ) : ℂ)) 0 := by
          have h1 : HasDerivAt (fun t : ℝ => ((t * hY.eigenvalues k₂ : ℝ) : ℂ))
              ((1 * hY.eigenvalues k₂ : ℝ) : ℂ) 0 :=
            ((hasDerivAt_id (0 : ℝ)).mul_const (hY.eigenvalues k₂)).ofReal_comp
          simpa using h1.const_mul Complex.I
        simpa using hlin.cexp
      have hslope := hasDerivAt_iff_tendsto_slope_zero.mp hd
      simpa [Complex.real_smul, zero_add] using hslope
    · simp [h12]
  have hUt_cont0 : Tendsto Ut (𝓝[≠] 0) (nhds 1) := by
    have h1 : Tendsto (fun t : ℝ => (t : ℂ) • (((t⁻¹ : ℝ) : ℂ) • (Ut t - 1)) + 1) (𝓝[≠] 0)
        (nhds ((0 : ℂ) • (Complex.I • Y) + 1)) :=
      ((Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).smul hUt_lim).add tendsto_const_nhds
    simp only [zero_smul, zero_add] at h1
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ ht, Complex.ofReal_one, one_smul, sub_add_cancel]
  have hshift_cont : Continuous (fun A : LocalObs spec.d len => shiftEmbed (spec.r - 1) len (spec.r - 1) A) := by
    refine continuous_pi (fun σ => continuous_pi (fun τ => ?_))
    unfold shiftEmbed; split_ifs
    · exact (continuous_apply _).comp (continuous_apply _)
    · exact continuous_const
  have hdiff_lim :
      Tendsto (fun t : ℝ =>
        ((t⁻¹ : ℝ) : ℂ) •
          ((shiftEmbed (spec.r - 1) len (spec.r - 1) (Ut t))ᴴ * H *
            shiftEmbed (spec.r - 1) len (spec.r - 1) (Ut t) - H))
        (𝓝[≠] 0)
        (nhds (Complex.I • (H * Ye - Ye * H))) := by
    have hid : ∀ t : ℝ,
        ((t⁻¹ : ℝ) : ℂ) •
          ((shiftEmbed (spec.r - 1) len (spec.r - 1) (Ut t))ᴴ * H *
            shiftEmbed (spec.r - 1) len (spec.r - 1) (Ut t) - H) =
        (shiftEmbed (spec.r - 1) len (spec.r - 1) (Ut t))ᴴ * H *
          shiftEmbed (spec.r - 1) len (spec.r - 1) (((t⁻¹ : ℝ) : ℂ) • (Ut t - 1)) +
        (shiftEmbed (spec.r - 1) len (spec.r - 1) (((t⁻¹ : ℝ) : ℂ) • (Ut t - 1)))ᴴ * H := by
      intro t
      have h1e : shiftEmbed (spec.r - 1) len (spec.r - 1) (1 : LocalObs spec.d len) = 1 := by
        rw [shiftEmbed_eq_embedSubinterval, embedSubinterval_one]
      have hsmul_e : ∀ (c : ℂ) (A : LocalObs spec.d len),
          shiftEmbed (spec.r - 1) len (spec.r - 1) (c • A) =
          c • shiftEmbed (spec.r - 1) len (spec.r - 1) A := by
        intro c A; rw [shiftEmbed_eq_embedSubinterval, shiftEmbed_eq_embedSubinterval, embedSubinterval_smul]
      rw [hsmul_e, shiftEmbed_sub, h1e, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub,
        Matrix.conjTranspose_one, Complex.star_def, Complex.conj_ofReal,
        Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.mul_one,
        Matrix.sub_mul, Matrix.one_mul, ← smul_add]
      congr 1; abel
    simp_rw [hid]
    have h1 : Tendsto (fun t => (shiftEmbed (spec.r - 1) len (spec.r - 1) (Ut t))ᴴ) (𝓝[≠] 0) (nhds 1) := by
      have h1e : shiftEmbed (spec.r - 1) len (spec.r - 1) (1 : LocalObs spec.d len) = 1 := by
        rw [shiftEmbed_eq_embedSubinterval, embedSubinterval_one]
      have hc : Continuous (fun A : LocalObs spec.d L' => Aᴴ) :=
        continuous_pi (fun σ => continuous_pi (fun τ =>
          continuous_star.comp ((continuous_apply σ).comp (continuous_apply τ))))
      simpa [Function.comp_def, L', h1e] using (hc.comp hshift_cont).continuousAt.tendsto.comp hUt_cont0
    have h2 : Tendsto (fun t => shiftEmbed (spec.r - 1) len (spec.r - 1) (((t⁻¹ : ℝ) : ℂ) • (Ut t - 1)))
        (𝓝[≠] 0) (nhds (Complex.I • Ye)) := by
      have hsmul : shiftEmbed (spec.r - 1) len (spec.r - 1) (Complex.I • Y) = Complex.I • Ye := by
        dsimp only [Ye]; rw [shiftEmbed_eq_embedSubinterval, shiftEmbed_eq_embedSubinterval, embedSubinterval_smul]
      simpa [Function.comp_def, hsmul] using hshift_cont.continuousAt.tendsto.comp hUt_lim
    have h3 : Tendsto (fun t => (shiftEmbed (spec.r - 1) len (spec.r - 1) (((t⁻¹ : ℝ) : ℂ) • (Ut t - 1)))ᴴ)
        (𝓝[≠] 0) (nhds (-Complex.I • Ye)) := by
      have hc : Continuous (fun A : LocalObs spec.d L' => Aᴴ) :=
        continuous_pi (fun σ => continuous_pi (fun τ =>
          continuous_star.comp ((continuous_apply σ).comp (continuous_apply τ))))
      have hYe_h : Yeᴴ = Ye := by rw [shiftEmbed_conjTranspose, hY.eq]
      have hlim : (Complex.I • Ye)ᴴ = -Complex.I • Ye := by
        rw [Matrix.conjTranspose_smul, hYe_h]; simp
      simpa [Function.comp_def, L', hlim] using hc.continuousAt.tendsto.comp h2
    have htot := ((h1.mul (tendsto_const_nhds (x := H))).mul h2).add (h3.mul (tendsto_const_nhds (x := H)))
    have heq_lim : 1 * H * (Complex.I • Ye) + (-Complex.I • Ye) * H = Complex.I • (H * Ye - Ye * H) := by
      rw [Matrix.one_mul, Matrix.mul_smul, Matrix.smul_mul, neg_smul, smul_sub]; abel
    rwa [heq_lim] at htot
  have hnonneg : ∀ t : ℝ, 0 ≤ (ω.eval a' L'
      ((shiftEmbed (spec.r - 1) len (spec.r - 1) (Ut t))ᴴ * H *
        shiftEmbed (spec.r - 1) len (spec.r - 1) (Ut t) - H)).re := by
    intro t
    have hK : ∑ s : Fin 2, (![Ut t, (0 : LocalObs spec.d len)] s)ᴴ * ![Ut t, 0] s = 1 := by
      simp [Fin.sum_univ_two, hUt_unit t]
    have hv := hvar a len ![Ut t, 0] hK
    have h0e : shiftEmbed (spec.r - 1) len (spec.r - 1) (0 : LocalObs spec.d len) = 0 := by
      ext σ τ; simp [shiftEmbed]
    simpa [Fin.sum_univ_two, h0e, a', L', H] using hv
  have hlim_re : Tendsto (fun t : ℝ =>
      t⁻¹ * (ω.eval a' L'
        ((shiftEmbed (spec.r - 1) len (spec.r - 1) (Ut t))ᴴ * H *
          shiftEmbed (spec.r - 1) len (spec.r - 1) (Ut t) - H)).re)
      (𝓝[≠] 0) (nhds (-(ω.eval a' L' (H * Ye - Ye * H)).im)) := by
    have h := (Complex.continuous_re.comp (lineState_eval_continuous ω a' L')).continuousAt.tendsto.comp hdiff_lim
    have hlim_val : (ω.eval a' L' (Complex.I • (H * Ye - Ye * H))).re =
        -(ω.eval a' L' (H * Ye - Ye * H)).im := by
      rw [ω.map_smul, Complex.mul_re, Complex.I_re, Complex.I_im]; ring
    rw [← hlim_val]
    refine h.congr (fun t => ?_)
    dsimp only [Function.comp_def]
    rw [ω.map_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hge0 : 0 ≤ -(ω.eval a' L' (H * Ye - Ye * H)).im := by
    have hpos_lim : Tendsto (fun t : ℝ =>
        t⁻¹ * (ω.eval a' L'
          ((shiftEmbed (spec.r - 1) len (spec.r - 1) (Ut t))ᴴ * H *
            shiftEmbed (spec.r - 1) len (spec.r - 1) (Ut t) - H)).re)
        (𝓝[>] 0) (nhds (-(ω.eval a' L' (H * Ye - Ye * H)).im)) :=
      hlim_re.mono_left (nhdsWithin_mono 0 (fun t (ht : t ∈ Set.Ioi (0 : ℝ)) => ne_of_gt ht))
    refine ge_of_tendsto hpos_lim ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact mul_nonneg (inv_nonneg.mpr (le_of_lt ht)) (hnonneg t)
  have hle0 : -(ω.eval a' L' (H * Ye - Ye * H)).im ≤ 0 := by
    have hneg_lim : Tendsto (fun t : ℝ =>
        t⁻¹ * (ω.eval a' L'
          ((shiftEmbed (spec.r - 1) len (spec.r - 1) (Ut t))ᴴ * H *
            shiftEmbed (spec.r - 1) len (spec.r - 1) (Ut t) - H)).re)
        (𝓝[<] 0) (nhds (-(ω.eval a' L' (H * Ye - Ye * H)).im)) :=
      hlim_re.mono_left (nhdsWithin_mono 0 (fun t (ht : t ∈ Set.Iio (0 : ℝ)) => ne_of_lt ht))
    refine le_of_tendsto hneg_lim ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact mul_nonpos_of_nonpos_of_nonneg (inv_nonpos.mpr (le_of_lt ht)) (hnonneg t)
  have him0 : (ω.eval a' L' (H * Ye - Ye * H)).im = 0 := by linarith
  have hskew : (H * Ye - Ye * H)ᴴ = -(H * Ye - Ye * H) := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      (meetingHam_isHermitian spec len).eq, shiftEmbed_conjTranspose, hY.eq]; abel
  have hre0 : (ω.eval a' L' (H * Ye - Ye * H)).re = 0 := by
    have h1 := ω.map_conjTranspose a' L' (H * Ye - Ye * H)
    rw [hskew] at h1
    have hneg : ω.eval a' L' (-(H * Ye - Ye * H)) = -ω.eval a' L' (H * Ye - Ye * H) := by
      have := ω.map_smul a' L' (-1) (H * Ye - Ye * H); simpa using this
    rw [hneg] at h1
    have hre := congrArg Complex.re h1
    simp only [Complex.neg_re, Complex.star_def, Complex.conj_re] at hre
    linarith
  exact Complex.ext hre0 him0

/-- Pure fixed-interval calculus criterion for `IsGroundState`:
if an `InfiniteLineState spec.d` has nonnegative real energy shift under every 2-Kraus unital
channel on every finite interval `[a, a + len)`, then it satisfies `IsGroundState spec ω`! -/
theorem groundState_of_local_kraus_ineq (spec : SpinChainSpec) (ω : InfiniteLineState spec.d)
    (hvar : ∀ (a : ℤ) (len : ℕ) (K : Fin 2 → LocalObs spec.d len),
      (∑ s : Fin 2, (K s)ᴴ * K s = 1) →
      0 ≤ (ω.eval (a - ↑(spec.r - 1)) ((spec.r - 1) + len + (spec.r - 1))
        ((∑ s : Fin 2,
            (shiftEmbed (spec.r - 1) len (spec.r - 1) (K s))ᴴ *
              meetingHam spec len *
              shiftEmbed (spec.r - 1) len (spec.r - 1) (K s)) -
          meetingHam spec len)).re) :
    IsGroundState spec ω := by
  have hω_sub : ∀ (a : ℤ) (m : ℕ) (A B : LocalObs spec.d m),
      ω.eval a m (A - B) = ω.eval a m A - ω.eval a m B := by
    intro a m A B
    have := ω.map_add a m (A - B) B
    rw [sub_add_cancel] at this; exact eq_sub_of_add_eq this.symm
  -- For any `X : LocalObs spec.d len`, prove `(localEnergy).im = 0` and `0 ≤ (localEnergy).re`!
  intro a len X
  let a' : ℤ := a - ↑(spec.r - 1)
  let L' : ℕ := (spec.r - 1) + len + (spec.r - 1)
  let H : LocalObs spec.d L' := meetingHam spec len
  let Xe : LocalObs spec.d L' := shiftEmbed (spec.r - 1) len (spec.r - 1) X
  let Y : LocalObs spec.d len := Xᴴ * X
  have hY_psd : Y.PosSemidef := Matrix.posSemidef_conjTranspose_mul_self X
  have hY_herm : Y.IsHermitian := hY_psd.isHermitian
  have hYe_eq : shiftEmbed (spec.r - 1) len (spec.r - 1) Y = Xeᴴ * Xe := by
    dsimp only [Y, Xe]; rw [shiftEmbed_mul, shiftEmbed_conjTranspose]
  have hcomm_Y : ω.eval a' L' (H * (Xeᴴ * Xe) - (Xeᴴ * Xe) * H) = 0 := by
    have h := groundState_comm_zero_of_local_kraus_ineq spec ω hvar a len Y hY_herm
    simpa [localCommutator, a', L', H, hYe_eq] using h
  -- Part A: `(localEnergy spec ω a len X).im = 0`.
  have him_zero : (localEnergy spec ω a len X).im = 0 := by
    have hdiff : Xeᴴ * localCommutator spec len X - (Xeᴴ * localCommutator spec len X)ᴴ =
        H * (Xeᴴ * Xe) - (Xeᴴ * Xe) * H := by
      dsimp only [localCommutator, H, Xe]
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        (meetingHam_isHermitian spec len).eq]
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
      abel
    have h1 := congrArg (ω.eval a' L') hdiff
    rw [hω_sub, ω.map_conjTranspose, hcomm_Y] at h1
    have him := congrArg Complex.im h1
    simp only [Complex.sub_im, Complex.star_def, Complex.conj_im, Complex.zero_im] at him
    change (ω.eval a' L' (Xeᴴ * localCommutator spec len X)).im = 0
    linarith
  refine ⟨him_zero, ?_⟩
  -- Part B: 2-Kraus spectral variation `K 0 = t • X`, `K 1 = U diag(√(1 - t^2 λ)) Uᴴ` (`t → 0+`)!
  let U : LocalObs spec.d len := (hY_herm.eigenvectorUnitary : LocalObs spec.d len)
  have hU1 : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hY_herm.eigenvectorUnitary.property
  have hU2 : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hY_herm.eigenvectorUnitary.property
  have hY_spec : Y = U * Matrix.diagonal (fun k => ((hY_herm.eigenvalues k : ℝ) : ℂ)) * Uᴴ := by
    simpa [U, Unitary.conjStarAlgAut_apply, Function.comp_def, Matrix.star_eq_conjTranspose]
      using hY_herm.spectral_theorem
  let M : ℝ := 1 + ∑ k, hY_herm.eigenvalues k
  have hM_pos : 0 < M := by
    dsimp only [M]
    have hsum : 0 ≤ ∑ k, hY_herm.eigenvalues k := Finset.sum_nonneg (fun k _ => hY_psd.eigenvalues_nonneg k)
    linarith
  have hlam_le : ∀ k, hY_herm.eigenvalues k ≤ M := fun k => by
    have h1 := Finset.single_le_sum (fun j _ => hY_psd.eigenvalues_nonneg j) (Finset.mem_univ k)
    dsimp only [M]; linarith
  let Rt : ℝ → LocalObs spec.d len := fun t =>
    U * Matrix.diagonal (fun k => ((Real.sqrt (1 - t ^ 2 * hY_herm.eigenvalues k) : ℝ) : ℂ)) * Uᴴ
  have hRt_herm : ∀ t : ℝ, (Rt t).IsHermitian := by
    intro t; dsimp only [Rt]
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    congr 1; congr 1; ext x y; simp only [Matrix.conjTranspose_apply, Matrix.diagonal_apply]
    split_ifs with h1 h2 h2
    · subst h1; simp
    · exact absurd h1.symm h2
    · exact absurd h2.symm h1
    · exact star_zero ℂ
  have hRt_unital : ∀ t : ℝ, 0 < t → t < M⁻¹ →
      ((t : ℂ) • X)ᴴ * ((t : ℂ) • X) + (Rt t)ᴴ * Rt t = 1 := by
    intro t ht0 htM
    have hcond : ∀ k, 0 ≤ 1 - t ^ 2 * hY_herm.eigenvalues k := by
      intro k
      have h1 : t * M < 1 := by
        have := mul_lt_mul_of_pos_right htM hM_pos
        rwa [inv_mul_cancel₀ (ne_of_gt hM_pos)] at this
      have h2 : t < 1 := by
        have hM1 : 1 ≤ M := by
          dsimp only [M]
          have hs : 0 ≤ ∑ j : Fin len → Fin spec.d, hY_herm.eigenvalues j :=
            Finset.sum_nonneg (fun j _ => hY_psd.eigenvalues_nonneg j)
          linarith
        nlinarith
      have h3 : t ^ 2 * hY_herm.eigenvalues k ≤ t ^ 2 * M :=
        mul_le_mul_of_nonneg_left (hlam_le k) (sq_nonneg t)
      nlinarith
    have hRt2 : (Rt t)ᴴ * Rt t = 1 - ((t ^ 2 : ℝ) : ℂ) • Y := by
      rw [(hRt_herm t).eq]
      dsimp only [Rt]
      calc U * Matrix.diagonal (fun k => ((Real.sqrt (1 - t ^ 2 * hY_herm.eigenvalues k) : ℝ) : ℂ)) * Uᴴ *
            (U * Matrix.diagonal (fun k => ((Real.sqrt (1 - t ^ 2 * hY_herm.eigenvalues k) : ℝ) : ℂ)) * Uᴴ)
          = U * (Matrix.diagonal (fun k => ((Real.sqrt (1 - t ^ 2 * hY_herm.eigenvalues k) : ℝ) : ℂ)) *
              (Uᴴ * U) *
              Matrix.diagonal (fun k => ((Real.sqrt (1 - t ^ 2 * hY_herm.eigenvalues k) : ℝ) : ℂ))) * Uᴴ := by
              simp only [Matrix.mul_assoc]
        _ = U * Matrix.diagonal (fun k => (((1 - t ^ 2 * hY_herm.eigenvalues k : ℝ) : ℂ))) * Uᴴ := by
              rw [hU2, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
              congr 1; congr 1; ext x y; simp only [Matrix.diagonal_apply]
              split_ifs with hxy
              · subst hxy
                rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hcond x)]
              · rfl
        _ = 1 - ((t ^ 2 : ℝ) : ℂ) • Y := by
              have h1U : (1 : LocalObs spec.d len) = U * Matrix.diagonal (fun _ => (1 : ℂ)) * Uᴴ := by
                simp [Matrix.diagonal_one, hU1]
              conv_rhs => rw [h1U, hY_spec]
              rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.sub_mul, ← Matrix.mul_sub]
              congr 1; congr 1; ext x y
              simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul]
              split_ifs <;> simp
    rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← sq, hRt2]
    change ((t ^ 2 : ℝ) : ℂ) • Y + (1 - ((t ^ 2 : ℝ) : ℂ) • Y) = 1
    abel
  have hRt_lim : Tendsto Rt (𝓝[>] 0) (nhds 1) := by
    have h1U : (1 : LocalObs spec.d len) = U * Matrix.diagonal (fun _ => (1 : ℂ)) * Uᴴ := by
      simp [Matrix.diagonal_one, hU1]
    rw [h1U]
    refine tendsto_pi_nhds.mpr (fun σ => tendsto_pi_nhds.mpr (fun τ => ?_))
    simp only [Rt, Matrix.mul_apply, Matrix.diagonal_apply]
    refine tendsto_finset_sum _ (fun k₁ _ => (tendsto_finset_sum _ (fun k₂ _ => ?_)).mul tendsto_const_nhds)
    by_cases h12 : k₂ = k₁
    · subst h12; simp only [↓reduceIte]
      refine tendsto_const_nhds.mul ?_
      have hc : Continuous (fun t : ℝ => ((Real.sqrt (1 - t ^ 2 * hY_herm.eigenvalues k₂) : ℝ) : ℂ)) :=
        Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp (continuous_const.sub ((continuous_pow 2).mul continuous_const)))
      simpa using (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    · simp [h12]
  have hRt_deriv_lim :
      Tendsto (fun t : ℝ => (((t ^ 2)⁻¹ : ℝ) : ℂ) • (Rt t - 1)) (𝓝[>] 0) (nhds ((-(1 / 2 : ℝ) : ℂ) • Y)) := by
    have h1U : (1 : LocalObs spec.d len) = U * Matrix.diagonal (fun _ => (1 : ℂ)) * Uᴴ := by
      simp [Matrix.diagonal_one, hU1]
    have hdiff : ∀ t : ℝ, (((t ^ 2)⁻¹ : ℝ) : ℂ) • (Rt t - 1) =
        U * Matrix.diagonal (fun k =>
          (((t ^ 2)⁻¹ * (Real.sqrt (1 - t ^ 2 * hY_herm.eigenvalues k) - 1) : ℝ) : ℂ)) * Uᴴ := by
      intro t; dsimp only [Rt]
      conv_lhs => rw [h1U]
      rw [← Matrix.sub_mul, ← Matrix.mul_sub, ← Matrix.smul_mul, ← Matrix.mul_smul]
      congr 1; congr 1; ext x y
      simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.diagonal_apply, smul_eq_mul]
      split_ifs <;> simp
    have hlim_eq : ((-(1 / 2 : ℝ) : ℂ)) • Y =
        U * Matrix.diagonal (fun k => (((-(1 / 2) * hY_herm.eigenvalues k : ℝ) : ℂ))) * Uᴴ := by
      conv_lhs => rw [hY_spec]
      rw [← Matrix.smul_mul, ← Matrix.mul_smul]
      congr 1; congr 1; ext x y
      simp only [Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul]
      split_ifs <;> simp
    simp_rw [hdiff]; rw [hlim_eq]
    refine tendsto_pi_nhds.mpr (fun σ => tendsto_pi_nhds.mpr (fun τ => ?_))
    simp only [Matrix.mul_apply, Matrix.diagonal_apply]
    refine tendsto_finset_sum _ (fun k₁ _ => (tendsto_finset_sum _ (fun k₂ _ => ?_)).mul tendsto_const_nhds)
    by_cases h12 : k₂ = k₁
    · subst h12; simp only [↓reduceIte]
      refine tendsto_const_nhds.mul ?_
      refine Complex.continuous_ofReal.continuousAt.tendsto.comp ?_
      have hrat : ∀ᶠ t : ℝ in 𝓝[>] 0,
          (t ^ 2)⁻¹ * (Real.sqrt (1 - t ^ 2 * hY_herm.eigenvalues k₂) - 1) =
          -(hY_herm.eigenvalues k₂) / (Real.sqrt (1 - t ^ 2 * hY_herm.eigenvalues k₂) + 1) := by
        have hmem : Set.Ioo (0 : ℝ) M⁻¹ ∈ 𝓝[>] (0 : ℝ) :=
          Ioo_mem_nhdsGT (inv_pos.mpr hM_pos)
        filter_upwards [hmem] with t ⟨ht0, htM⟩
        have hcond : 0 ≤ 1 - t ^ 2 * hY_herm.eigenvalues k₂ := by
          have h1 : t * M < 1 := by
            have := mul_lt_mul_of_pos_right htM hM_pos
            rwa [inv_mul_cancel₀ (ne_of_gt hM_pos)] at this
          have hM1 : 1 ≤ M := by
            dsimp only [M]
            have hs : 0 ≤ ∑ j : Fin len → Fin spec.d, hY_herm.eigenvalues j :=
              Finset.sum_nonneg (fun j _ => hY_psd.eigenvalues_nonneg j)
            linarith
          have h2 : t < 1 := by nlinarith
          have h3 : t ^ 2 * hY_herm.eigenvalues k₂ ≤ t ^ 2 * M :=
            mul_le_mul_of_nonneg_left (hlam_le k₂) (sq_nonneg t)
          nlinarith
        have hden : Real.sqrt (1 - t ^ 2 * hY_herm.eigenvalues k₂) + 1 ≠ 0 := by
          linarith [Real.sqrt_nonneg (1 - t ^ 2 * hY_herm.eigenvalues k₂)]
        have ht2 : t ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt ht0)
        have hsq : (Real.sqrt (1 - t ^ 2 * hY_herm.eigenvalues k₂) - 1) *
            (Real.sqrt (1 - t ^ 2 * hY_herm.eigenvalues k₂) + 1) =
            -(t ^ 2 * hY_herm.eigenvalues k₂) := by
          have := Real.mul_self_sqrt hcond
          nlinarith
        field_simp [ht2, hden]
        linarith
      refine Tendsto.congr' (hrat.mono (fun _ h => h.symm)) ?_
      have hc : ContinuousAt (fun t : ℝ =>
          -(hY_herm.eigenvalues k₂) / (Real.sqrt (1 - t ^ 2 * hY_herm.eigenvalues k₂) + 1)) 0 := by
        refine continuousAt_const.div ?_ (by norm_num)
        exact ((Real.continuous_sqrt.comp (continuous_const.sub ((continuous_pow 2).mul continuous_const))).add continuous_const).continuousAt
      have h0 : -(hY_herm.eigenvalues k₂) / (Real.sqrt (1 - (0 : ℝ) ^ 2 * hY_herm.eigenvalues k₂) + 1) =
          -(1 / 2) * hY_herm.eigenvalues k₂ := by norm_num; ring
      rw [← h0]
      exact hc.tendsto.mono_left nhdsWithin_le_nhds
    · simp [h12]
  have hshift_cont : Continuous (fun A : LocalObs spec.d len => shiftEmbed (spec.r - 1) len (spec.r - 1) A) := by
    refine continuous_pi (fun σ => continuous_pi (fun τ => ?_))
    unfold shiftEmbed; split_ifs
    · exact (continuous_apply _).comp (continuous_apply _)
    · exact continuous_const
  have htot_lim :
      Tendsto (fun t : ℝ =>
        (((t ^ 2)⁻¹ : ℝ) : ℂ) •
          ((shiftEmbed (spec.r - 1) len (spec.r - 1) ((t : ℂ) • X))ᴴ * H *
            shiftEmbed (spec.r - 1) len (spec.r - 1) ((t : ℂ) • X) +
          (shiftEmbed (spec.r - 1) len (spec.r - 1) (Rt t))ᴴ * H *
            shiftEmbed (spec.r - 1) len (spec.r - 1) (Rt t) - H))
        (𝓝[>] 0)
        (nhds (Xeᴴ * H * Xe - ((1 / 2 : ℝ) : ℂ) • ((Xeᴴ * Xe) * H + H * (Xeᴴ * Xe)))) := by
    have hid : ∀ᶠ t : ℝ in 𝓝[>] 0,
        (((t ^ 2)⁻¹ : ℝ) : ℂ) •
          ((shiftEmbed (spec.r - 1) len (spec.r - 1) ((t : ℂ) • X))ᴴ * H *
            shiftEmbed (spec.r - 1) len (spec.r - 1) ((t : ℂ) • X) +
          (shiftEmbed (spec.r - 1) len (spec.r - 1) (Rt t))ᴴ * H *
            shiftEmbed (spec.r - 1) len (spec.r - 1) (Rt t) - H) =
        Xeᴴ * H * Xe +
        shiftEmbed (spec.r - 1) len (spec.r - 1) ((((t ^ 2)⁻¹ : ℝ) : ℂ) • (Rt t - 1)) * H *
          shiftEmbed (spec.r - 1) len (spec.r - 1) (Rt t) +
        H * shiftEmbed (spec.r - 1) len (spec.r - 1) ((((t ^ 2)⁻¹ : ℝ) : ℂ) • (Rt t - 1)) := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      have h1e : shiftEmbed (spec.r - 1) len (spec.r - 1) (1 : LocalObs spec.d len) = 1 := by
        rw [shiftEmbed_eq_embedSubinterval, embedSubinterval_one]
      have hsmul_e : ∀ (c : ℂ) (A : LocalObs spec.d len),
          shiftEmbed (spec.r - 1) len (spec.r - 1) (c • A) =
          c • shiftEmbed (spec.r - 1) len (spec.r - 1) A := by
        intro c A; rw [shiftEmbed_eq_embedSubinterval, shiftEmbed_eq_embedSubinterval, embedSubinterval_smul]
      have hRte_h : (shiftEmbed (spec.r - 1) len (spec.r - 1) (Rt t))ᴴ =
          shiftEmbed (spec.r - 1) len (spec.r - 1) (Rt t) := by
        rw [shiftEmbed_conjTranspose, (hRt_herm t).eq]
      have hcancel : (((t ^ 2)⁻¹ : ℝ) : ℂ) * ((t : ℂ) * (t : ℂ)) = 1 := by
        rw [← Complex.ofReal_mul, ← sq, ← Complex.ofReal_mul, inv_mul_cancel₀ (pow_ne_zero 2 (ne_of_gt ht))]
        simp
      rw [hsmul_e (t : ℂ) X, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
        Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul, hRte_h,
        hsmul_e (((t ^ 2)⁻¹ : ℝ) : ℂ) (Rt t - 1), shiftEmbed_sub, h1e,
        Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.sub_mul, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one,
        smul_sub, smul_add, smul_smul, hcancel, one_smul]
      dsimp only [Xe]
      simp only [smul_sub]
      abel
    refine Tendsto.congr' (hid.mono (fun _ h => h.symm)) ?_
    have h1 : Tendsto (fun t => shiftEmbed (spec.r - 1) len (spec.r - 1) (Rt t)) (𝓝[>] 0) (nhds 1) := by
      have h1e : shiftEmbed (spec.r - 1) len (spec.r - 1) (1 : LocalObs spec.d len) = 1 := by
        rw [shiftEmbed_eq_embedSubinterval, embedSubinterval_one]
      simpa [Function.comp_def, h1e] using hshift_cont.continuousAt.tendsto.comp hRt_lim
    have h2 : Tendsto (fun t => shiftEmbed (spec.r - 1) len (spec.r - 1) ((((t ^ 2)⁻¹ : ℝ) : ℂ) • (Rt t - 1)))
        (𝓝[>] 0) (nhds ((-(1 / 2 : ℝ) : ℂ) • (Xeᴴ * Xe))) := by
      have hsm : shiftEmbed (spec.r - 1) len (spec.r - 1) (((-(1 / 2 : ℝ) : ℂ)) • Y) =
          (-(1 / 2 : ℝ) : ℂ) • (Xeᴴ * Xe) := by
        rw [shiftEmbed_eq_embedSubinterval, embedSubinterval_smul, ← shiftEmbed_eq_embedSubinterval, hYe_eq]
      have h2' := hshift_cont.continuousAt.tendsto.comp hRt_deriv_lim
      rw [hsm] at h2'
      exact h2'
    have hcomb := ((tendsto_const_nhds (x := Xeᴴ * H * Xe)).add ((h2.mul (tendsto_const_nhds (x := H))).mul h1)).add
      ((tendsto_const_nhds (x := H)).mul h2)
    have hlim_simp : Xeᴴ * H * Xe + ((-(1 / 2 : ℝ) : ℂ) • (Xeᴴ * Xe)) * H * 1 +
        H * ((-(1 / 2 : ℝ) : ℂ) • (Xeᴴ * Xe)) =
        Xeᴴ * H * Xe - ((1 / 2 : ℝ) : ℂ) • ((Xeᴴ * Xe) * H + H * (Xeᴴ * Xe)) := by
      rw [Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul]
      push_cast; simp only [neg_smul, smul_add]; abel
    rwa [hlim_simp] at hcomb
  have hge0 : 0 ≤ (ω.eval a' L' (Xeᴴ * H * Xe - ((1 / 2 : ℝ) : ℂ) • ((Xeᴴ * Xe) * H + H * (Xeᴴ * Xe)))).re := by
    have hlim := (Complex.continuous_re.comp (lineState_eval_continuous ω a' L')).continuousAt.tendsto.comp htot_lim
    refine ge_of_tendsto hlim ?_
    have hmem : Set.Ioo (0 : ℝ) M⁻¹ ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT (inv_pos.mpr hM_pos)
    filter_upwards [hmem] with t ⟨ht0, htM⟩
    have hK : ∑ s : Fin 2, (![(t : ℂ) • X, Rt t] s)ᴴ * ![(t : ℂ) • X, Rt t] s = 1 := by
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      exact hRt_unital t ht0 htM
    have hv := hvar a len ![(t : ℂ) • X, Rt t] hK
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hv
    dsimp only [Function.comp_def]
    rw [ω.map_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    exact mul_nonneg (inv_nonneg.mpr (sq_nonneg t)) hv
  -- Relate `Xeᴴ * H * Xe - (1/2) ((Xeᴴ Xe) H + H (Xeᴴ Xe))` to `localEnergy` using `hcomm_Y`!
  have hrel :
      ω.eval a' L' (Xeᴴ * H * Xe - ((1 / 2 : ℝ) : ℂ) • ((Xeᴴ * Xe) * H + H * (Xeᴴ * Xe))) =
      localEnergy spec ω a len X := by
    have h1 : Xeᴴ * H * Xe - ((1 / 2 : ℝ) : ℂ) • ((Xeᴴ * Xe) * H + H * (Xeᴴ * Xe)) =
        Xeᴴ * localCommutator spec len X - ((1 / 2 : ℝ) : ℂ) • (H * (Xeᴴ * Xe) - (Xeᴴ * Xe) * H) := by
      dsimp only [localCommutator, H, Xe]
      ext σ τ
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.mul_sub, Matrix.mul_assoc]
      push_cast; ring
    rw [h1, hω_sub, ω.map_smul, hcomm_Y, mul_zero, sub_zero]
    rfl
  rwa [hrel] at hge0

/-- Helper building nested subsequences for diagonal extraction of compact UCP Choi matrices. -/
private noncomputable def diagonalBuildUCP {α : ℕ → Type*} [∀ K, MetricSpace (α K)]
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
    let prev := diagonalBuildUCP S hcomp x hmem K
    let h := (hcomp (K + 1)).tendsto_subseq (fun n => hmem (K + 1) (prev.val.1 n))
    let l := Classical.choose h
    let hl := Classical.choose_spec h
    let g := Classical.choose hl.2
    let hg := Classical.choose_spec hl.2
    ⟨(prev.val.1 ∘ g, l), prev.property.1.comp hg.1, hg.2⟩

private theorem diagonal_subseq_compact_ucp {α : ℕ → Type*} [∀ K, MetricSpace (α K)]
    (S : ∀ K, Set (α K)) (hcomp : ∀ K, IsCompact (S K))
    (x : ∀ K, ℕ → α K) (hmem : ∀ K n, x K n ∈ S K) :
    ∃ (φ : ℕ → ℕ) (L : ∀ K, α K),
      StrictMono φ ∧ ∀ K, Tendsto (fun n => x K (φ n)) atTop (nhds (L K)) := by
  let build := diagonalBuildUCP S hcomp x hmem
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

private def localKrausHam (spec : SpinChainSpec) (len : ℕ) (p : LocalObs spec.d spec.r) :
    LocalObs spec.d ((spec.r - 1) + len + (spec.r - 1)) :=
  match len with
  | 0 => 0
  | m' + 1 => ∑ j : Fin (m' + spec.r), embedSubinterval j.val (meetingHam_bound spec.hr j) p

private def localKrausDelta (spec : SpinChainSpec) (a : ℤ) (len K_rad : ℕ)
    (hK_rad : K_rad = a.natAbs + len + spec.r)
    (K_op : Fin 2 → LocalObs spec.d len) (p : LocalObs spec.d spec.r) :
    LocalObs spec.d (2 * K_rad + 1) :=
  let a' : ℤ := a - ↑(spec.r - 1)
  let H_of := localKrausHam spec len p
  embedSubinterval (a' + (K_rad : ℤ)).toNat (by dsimp only [a']; omega)
    ((∑ s : Fin 2,
      (shiftEmbed (spec.r - 1) len (spec.r - 1) (K_op s))ᴴ * H_of *
        shiftEmbed (spec.r - 1) len (spec.r - 1) (K_op s)) - H_of)

private theorem applyUCPChoi_re_tendsto {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {Cseq : ℕ → (κ × ι) → (κ × ι) → ℂ} {Clim : (κ × ι) → (κ × ι) → ℂ}
    {Aseq : ℕ → Matrix ι ι ℂ} {Alim : Matrix ι ι ℂ}
    (hC : Tendsto Cseq atTop (nhds Clim)) (hA : Tendsto Aseq atTop (nhds Alim)) (i : κ) :
    Tendsto (fun k => (applyUCPChoi (Matrix.of (Cseq k)) (Aseq k) i i).re) atTop
      (nhds ((applyUCPChoi (Matrix.of Clim) Alim i i).re)) := by
  refine Complex.continuous_re.continuousAt.tendsto.comp ?_
  unfold applyUCPChoi
  refine tendsto_finset_sum _ (fun a _ => tendsto_finset_sum _ (fun b _ => ?_))
  have h1 : Tendsto (fun k => Cseq k (i, a) (i, b)) atTop (nhds (Clim (i, a) (i, b))) :=
    tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hC (i, a)) (i, b)
  have h2 : Tendsto (fun k => Aseq k a b) atTop (nhds (Alim a b)) :=
    tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hA a) b
  exact h1.mul h2

private theorem localKrausDelta_continuous (spec : SpinChainSpec) (a : ℤ) (len K_rad : ℕ)
    (hK_rad : K_rad = a.natAbs + len + spec.r)
    (K_op : Fin 2 → LocalObs spec.d len) :
    Continuous (localKrausDelta spec a len K_rad hK_rad K_op) := by
  let a' : ℤ := a - ↑(spec.r - 1)
  have hH_cont : Continuous (localKrausHam spec len) := by
    unfold localKrausHam; cases len with
    | zero => exact continuous_const
    | succ m' =>
      refine continuous_finset_sum _ (fun j _ => ?_)
      refine continuous_pi (fun σ => continuous_pi (fun τ => ?_))
      unfold embedSubinterval; split_ifs
      · exact (continuous_apply _).comp (continuous_apply _)
      · exact continuous_const
  have hemb_cont : Continuous (fun A : LocalObs spec.d ((spec.r - 1) + len + (spec.r - 1)) =>
      (embedSubinterval (a' + (K_rad : ℤ)).toNat (by dsimp only [a']; omega) A :
        LocalObs spec.d (2 * K_rad + 1))) := by
    refine continuous_pi (fun σ => continuous_pi (fun τ => ?_))
    unfold embedSubinterval; split_ifs
    · exact (continuous_apply _).comp (continuous_apply _)
    · exact continuous_const
  unfold localKrausDelta
  exact hemb_cont.comp ((continuous_finset_sum _ (fun s _ =>
    (continuous_const.mul hH_cont).mul continuous_const)).sub hH_cont)

private theorem extendChannelId_local_kraus_eq (spec : SpinChainSpec) (a : ℤ) (len m : ℕ)
    (hrm : spec.r ≤ m) (K_rad : ℕ) (hK_rad : K_rad = a.natAbs + len + spec.r) (hk : K_rad ≤ m)
    (K_op : Fin 2 → LocalObs spec.d len) (hK_unital : ∑ s : Fin 2, (K_op s)ᴴ * K_op s = 1)
    (p : LocalObs spec.d spec.r) :
    let off_J : ℕ := (a + (m : ℤ)).toNat
    let hoff_J : off_J + len ≤ 2 * m + 1 := by dsimp only [off_J]; omega
    let K_J : Fin 2 → LocalObs spec.d (2 * m + 1) := fun s => embedSubinterval off_J hoff_J (K_op s)
    extendChannelId (krausChoi K_J) (meetingHamOnI spec.d spec.r m spec.hr hrm p) -
      meetingHamOnI spec.d spec.r m spec.hr hrm p =
    embedSubinterval (2 * m - K_rad) (by omega) (localKrausDelta spec a len K_rad hK_rad K_op p) := by
  intro off_J hoff_J K_J
  let a' : ℤ := a - ↑(spec.r - 1)
  have hsr : 1 ≤ spec.r := spec.hr
  rw [extendChannelId_krausChoi]
  let K_I : Fin 2 → LocalObs spec.d (m + (2 * m + 1) + m) :=
    fun s => embedSubinterval (m + off_J) (by omega) (K_op s)
  have hKI_eq : ∀ s : Fin 2, shiftEmbed m (2 * m + 1) m (K_J s) = K_I s := by
    intro s; dsimp only [K_J, K_I]
    rw [shiftEmbed_eq_embedSubinterval, embedSubinterval_comp]
  simp_rw [hKI_eq]
  have hKI_unital : ∑ s : Fin 2, (K_I s)ᴴ * K_I s = 1 := by
    dsimp only [K_I]
    simp only [embedSubinterval_conjTranspose, ← embedSubinterval_mul,
      ← embedSubinterval_sum, hK_unital, embedSubinterval_one]
  cases len with
  | zero =>
    have hscalar : ∀ s : Fin 2, ∃ c : ℂ, K_I s = c • 1 := by
      intro s
      refine ⟨K_op s Fin.elim0 Fin.elim0, ?_⟩
      ext σ τ; dsimp only [K_I]; rw [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      unfold embedSubinterval
      have hiff : (∀ w : Fin (m + (2 * m + 1) + m), (w.val < m + off_J ∨ m + off_J + 0 ≤ w.val) → σ w = τ w) ↔
          σ = τ := by
        constructor
        · intro h; funext w; exact h w (by omega)
        · intro h w _; rw [h]
      by_cases hστ : σ = τ
      · subst hστ; rw [if_pos (hiff.mpr rfl), if_pos rfl, mul_one]
        congr 1 <;> (funext j; exact Fin.elim0 j)
      · rw [if_neg (mt hiff.mp hστ), if_neg hστ, mul_zero]
    have hcomm_all : ∀ s : Fin 2,
        meetingHamOnI spec.d spec.r m spec.hr hrm p * K_I s =
        K_I s * meetingHamOnI spec.d spec.r m spec.hr hrm p := by
      intro s; rcases hscalar s with ⟨c, hc⟩
      rw [hc, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul]
    have hLHS0 : (∑ s : Fin 2, (K_I s)ᴴ * meetingHamOnI spec.d spec.r m spec.hr hrm p * K_I s) -
        meetingHamOnI spec.d spec.r m spec.hr hrm p = 0 := by
      have h1 : ∀ s : Fin 2, (K_I s)ᴴ * meetingHamOnI spec.d spec.r m spec.hr hrm p * K_I s =
          ((K_I s)ᴴ * K_I s) * meetingHamOnI spec.d spec.r m spec.hr hrm p := by
        intro s; rw [Matrix.mul_assoc, hcomm_all s, ← Matrix.mul_assoc]
      simp_rw [h1, ← Finset.sum_mul, hKI_unital, Matrix.one_mul, sub_self]
    rw [hLHS0]
    unfold localKrausDelta localKrausHam
    simp only [Matrix.mul_zero, Matrix.zero_mul, Finset.sum_const_zero, sub_self]
    ext σ τ; simp [embedSubinterval]
  | succ m' =>
    have hI_sum :
        (∑ s : Fin 2, (K_I s)ᴴ * meetingHamOnI spec.d spec.r m spec.hr hrm p * K_I s) -
          meetingHamOnI spec.d spec.r m spec.hr hrm p =
        ∑ j : Fin (2 * m + spec.r),
          ((∑ s : Fin 2, (K_I s)ᴴ *
              embedSubinterval (m - (spec.r - 1) + j.val) (commOnI_bound spec.hr hrm j) p * K_I s) -
            embedSubinterval (m - (spec.r - 1) + j.val) (commOnI_bound spec.hr hrm j) p) := by
      unfold meetingHamOnI
      simp_rw [Matrix.mul_sum, Matrix.sum_mul]
      rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
    rw [hI_sum]
    let off_a' : ℕ := m + off_J - (spec.r - 1)
    have hoff_a'_eq : (2 * m - K_rad) + (a' + (K_rad : ℤ)).toNat = off_a' := by
      dsimp only [off_a', off_J, a'] at hk ⊢; omega
    let S_hit : Finset (Fin (2 * m + spec.r)) :=
      Finset.univ.filter (fun j => off_J ≤ j.val ∧ j.val < off_J + (m' + spec.r))
    have hsub_zero : ∀ j : Fin (2 * m + spec.r), j ∉ S_hit →
        (∑ s : Fin 2, (K_I s)ᴴ *
            embedSubinterval (m - (spec.r - 1) + j.val) (commOnI_bound spec.hr hrm j) p * K_I s) -
          embedSubinterval (m - (spec.r - 1) + j.val) (commOnI_bound spec.hr hrm j) p = 0 := by
      intro j hj
      simp only [S_hit, Finset.mem_filter, Finset.mem_univ, true_and, not_and_or, not_le, not_lt] at hj
      have hcomm : ∀ s : Fin 2,
          embedSubinterval (m - (spec.r - 1) + j.val) (commOnI_bound spec.hr hrm j) p * K_I s =
          K_I s * embedSubinterval (m - (spec.r - 1) + j.val) (commOnI_bound spec.hr hrm j) p := by
        intro s; dsimp only [K_I]
        refine embedSubinterval_comm_of_disjoint _ _ _ _ ?_ _ _
        rcases hj with hlt | hge
        · left; omega
        · right; omega
      have h1 : ∀ s : Fin 2, (K_I s)ᴴ *
          embedSubinterval (m - (spec.r - 1) + j.val) (commOnI_bound spec.hr hrm j) p * K_I s =
          ((K_I s)ᴴ * K_I s) *
            embedSubinterval (m - (spec.r - 1) + j.val) (commOnI_bound spec.hr hrm j) p := by
        intro s; rw [Matrix.mul_assoc, hcomm s, ← Matrix.mul_assoc]
      simp_rw [h1, ← Finset.sum_mul, hKI_unital, Matrix.one_mul, sub_self]
    rw [← Finset.sum_subset (Finset.subset_univ S_hit) (fun j _ hj => hsub_zero j hj)]
    unfold localKrausDelta
    dsimp only
    have hoff_a'_bound : off_a' + ((spec.r - 1) + (m' + 1) + (spec.r - 1)) ≤ m + (2 * m + 1) + m := by
      dsimp only [off_a', off_J] at hk ⊢; omega
    rw [embedSubinterval_comp, embedSubinterval_congr hoff_a'_eq _ hoff_a'_bound]
    rw [embedSubinterval_sub, embedSubinterval_sum]
    have hH_emb : embedSubinterval off_a' hoff_a'_bound (localKrausHam spec (m' + 1) p) =
        ∑ j ∈ S_hit, embedSubinterval (m - (spec.r - 1) + j.val) (commOnI_bound spec.hr hrm j) p := by
      unfold localKrausHam
      rw [embedSubinterval_sum]
      refine Finset.sum_bij (fun (j : Fin (m' + spec.r)) _ =>
        (⟨off_J + j.val, by have := j.isLt; omega⟩ : Fin (2 * m + spec.r))) ?_ ?_ ?_ ?_
      · intro j _
        simp only [S_hit, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨Nat.le_add_right _ _, Nat.add_lt_add_left j.isLt _⟩
      · intro j₁ _ j₂ _ heq
        have hv := congrArg Fin.val heq; dsimp only at hv; apply Fin.ext; omega
      · intro j hj
        simp only [S_hit, Finset.mem_filter, Finset.mem_univ, true_and] at hj
        refine ⟨⟨j.val - off_J, by omega⟩, Finset.mem_univ _, ?_⟩
        apply Fin.ext; dsimp only; omega
      · intro j _
        rw [embedSubinterval_comp]
        exact embedSubinterval_congr (by dsimp only [off_a']; omega) _ _ p
    have hKs_emb : ∀ s : Fin 2,
        embedSubinterval off_a' hoff_a'_bound
          (shiftEmbed (spec.r - 1) (m' + 1) (spec.r - 1) (K_op s)) = K_I s := by
      intro s; dsimp only [K_I]
      rw [shiftEmbed_eq_embedSubinterval, embedSubinterval_comp]
      exact embedSubinterval_congr (by dsimp only [off_a']; omega) _ _ (K_op s)
    have hRHS_eq :
        (∑ s : Fin 2, embedSubinterval off_a' hoff_a'_bound
          ((shiftEmbed (spec.r - 1) (m' + 1) (spec.r - 1) (K_op s))ᴴ * localKrausHam spec (m' + 1) p *
            shiftEmbed (spec.r - 1) (m' + 1) (spec.r - 1) (K_op s))) -
        embedSubinterval off_a' hoff_a'_bound (localKrausHam spec (m' + 1) p) =
        ∑ j ∈ S_hit,
          ((∑ s : Fin 2, (K_I s)ᴴ *
              embedSubinterval (m - (spec.r - 1) + j.val) (commOnI_bound spec.hr hrm j) p * K_I s) -
            embedSubinterval (m - (spec.r - 1) + j.val) (commOnI_bound spec.hr hrm j) p) := by
      have hterm_s : ∀ s : Fin 2,
          embedSubinterval off_a' hoff_a'_bound
            ((shiftEmbed (spec.r - 1) (m' + 1) (spec.r - 1) (K_op s))ᴴ * localKrausHam spec (m' + 1) p *
              shiftEmbed (spec.r - 1) (m' + 1) (spec.r - 1) (K_op s)) =
          (K_I s)ᴴ * embedSubinterval off_a' hoff_a'_bound (localKrausHam spec (m' + 1) p) * K_I s := by
        intro s
        rw [embedSubinterval_mul, embedSubinterval_mul, ← embedSubinterval_conjTranspose, hKs_emb s]
      simp_rw [hterm_s, hH_emb, Matrix.mul_sum, Matrix.sum_mul]
      rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
    exact hRHS_eq.symm

/-- **Diagonal compactness & ground-state theorem for admissible `ν_m` (TeX 1170–1179):**
Given perturbed interactions `pSeq k → spec.p`, scales `mSeq k → ∞` (`spec.r ≤ mSeq k`),
and admissible `2×2` UCP Choi maps `νSeq k` satisfying `AdmissibleNu spec.d spec.r (mSeq k) spec.hr (hm_ge k) (pSeq k) l (νSeq k)`,
there exist a strictly increasing subsequence `φ` and a limit `MatrixValuedLineMap spec.d` `ν_∞` such that:
1. For every `K : ℕ` and `A : LocalObs spec.d (2*K + 1)`, the restricted `2×2` matrices
   `applyUCPChoi (νSeq (φ k)) (embedSubinterval (2 * mSeq (φ k) - K) _ A)` converge to
   `ν_∞.eval (-K) (2*K + 1) A`;
2. Both diagonal states `ν_∞.diagState 0` and `ν_∞.diagState 1` satisfy `IsGroundState spec`! -/
theorem nu_limit_diagonals_groundState (spec : SpinChainSpec) (l : ℝ)
    (mSeq : ℕ → ℕ) (hm_ge : ∀ k, spec.r ≤ mSeq k) (hm_top : Tendsto mSeq atTop atTop)
    (pSeq : ℕ → LocalObs spec.d spec.r)
    (hp_lim : Tendsto pSeq atTop (nhds spec.p))
    (νSeq : ∀ k, ChoiMatrix (Fin (mSeq k + (2 * mSeq k + 1) + mSeq k) → Fin spec.d) (Fin 2))
    (hν_adm : ∀ k, AdmissibleNu spec.d spec.r (mSeq k) spec.hr (hm_ge k) (pSeq k) l (νSeq k)) :
    ∃ (φ : ℕ → ℕ) (ν_inf : MatrixValuedLineMap spec.d),
      StrictMono φ ∧
      (∀ (K : ℕ) (A : LocalObs spec.d (2 * K + 1)),
        Tendsto (fun k =>
          if h : K ≤ mSeq (φ k) then
            applyUCPChoi (νSeq (φ k)) (embedSubinterval (2 * mSeq (φ k) - K) (by omega) A)
          else 0) atTop (nhds (ν_inf.eval (-(K : ℤ)) (2 * K + 1) A))) ∧
      IsGroundState spec (ν_inf.diagState 0) ∧
      IsGroundState spec (ν_inf.diagState 1) := by
  have hd0 : 0 < spec.d := Nat.lt_of_lt_of_le (Nat.succ_pos 1) spec.hd
  -- Step 1: Restrict `νSeq k` to `[-K, K]` (using `defaultUCPChoi` for the finitely many `k` with `mSeq k < K`).
  let C_seq : ∀ K : ℕ, ℕ → ChoiMatrix (Fin (2 * K + 1) → Fin spec.d) (Fin 2) :=
    fun K k =>
      if h : K ≤ mSeq k then restrictChoi (2 * mSeq k - K) (by omega) (νSeq k)
      else defaultUCPChoi hd0 (2 * K + 1)
  have hC_ucp : ∀ K k, IsUCPChoi (C_seq K k) := by
    intro K k; dsimp only [C_seq]; split_ifs with h
    · exact restrictChoi_isUCPChoi _ _ (hν_adm k).1
    · exact defaultUCPChoi_isUCPChoi hd0 (2 * K + 1)
  let C_seqFun : ∀ K : ℕ, ℕ →
      (Fin 2 × (Fin (2 * K + 1) → Fin spec.d)) → (Fin 2 × (Fin (2 * K + 1) → Fin spec.d)) → ℂ :=
    fun K k p q => C_seq K k p q
  have hC_mem : ∀ K k, C_seqFun K k ∈ { C | IsUCPChoi (Matrix.of C) } := fun K k => hC_ucp K k
  obtain ⟨φ, C_limFun, hφ_strict, hC_limFun⟩ :=
    diagonal_subseq_compact_ucp (fun K => { C | IsUCPChoi (Matrix.of C) })
      (fun K => isCompact_isUCPChoi_fun (Fin (2 * K + 1) → Fin spec.d) (Fin 2)) C_seqFun hC_mem
  let C_lim : ∀ K : ℕ, ChoiMatrix (Fin (2 * K + 1) → Fin spec.d) (Fin 2) :=
    fun K => Matrix.of (C_limFun K)
  have hm_sub : Tendsto (fun k => mSeq (φ k)) atTop atTop := hm_top.comp hφ_strict.tendsto_atTop
  have hC_lim_ucp : ∀ K, IsUCPChoi (C_lim K) := fun K =>
    (isCompact_isUCPChoi_fun _ _).isClosed.mem_of_tendsto (hC_limFun K)
      (Eventually.of_forall (fun k => hC_mem K (φ k)))
  have happly_cont : ∀ (K : ℕ) (A : LocalObs spec.d (2 * K + 1)),
      Continuous (fun C : (Fin 2 × (Fin (2 * K + 1) → Fin spec.d)) →
                          (Fin 2 × (Fin (2 * K + 1) → Fin spec.d)) → ℂ =>
        applyUCPChoi (Matrix.of C) A) := by
    intro K A
    refine continuous_pi (fun i => continuous_pi (fun j => ?_))
    unfold applyUCPChoi
    refine continuous_finset_sum _ (fun a _ => continuous_finset_sum _ (fun b _ =>
      (show Continuous (fun C : (Fin 2 × (Fin (2 * K + 1) → Fin spec.d)) →
                                (Fin 2 × (Fin (2 * K + 1) → Fin spec.d)) → ℂ => C (i, a) (j, b)) from
        (continuous_apply (j, b)).comp (continuous_apply (i, a))).mul continuous_const))
  have hC_cons : ∀ (K₁ K₂ : ℕ) (h : K₁ ≤ K₂) (A : LocalObs spec.d (2 * K₁ + 1)),
      applyUCPChoi (C_lim K₂) (embedSubinterval (K₂ - K₁) (by omega) A) = applyUCPChoi (C_lim K₁) A := by
    intro K₁ K₂ hK A
    have hL1 := (happly_cont K₂ (embedSubinterval (K₂ - K₁) (by omega) A)).continuousAt.tendsto.comp (hC_limFun K₂)
    have hL2 := (happly_cont K₁ A).continuousAt.tendsto.comp (hC_limFun K₁)
    have hev : ∀ᶠ k in atTop,
        applyUCPChoi (Matrix.of (C_seqFun K₂ (φ k))) (embedSubinterval (K₂ - K₁) (by omega) A) =
          applyUCPChoi (Matrix.of (C_seqFun K₁ (φ k))) A := by
      filter_upwards [Filter.tendsto_atTop.mp hm_sub K₂] with k hk
      have hk1 : K₁ ≤ mSeq (φ k) := le_trans hK hk
      change applyUCPChoi (C_seq K₂ (φ k)) (embedSubinterval (K₂ - K₁) (by omega) A) =
        applyUCPChoi (C_seq K₁ (φ k)) A
      simp only [C_seq, dif_pos hk, dif_pos hk1, applyUCPChoi_restrictChoi, embedSubinterval_comp]
      exact congrArg (applyUCPChoi (νSeq (φ k))) (embedSubinterval_congr (by omega) _ _ A)
    exact tendsto_nhds_unique (hL1.congr' hev) hL2
  let ν_inf := matrixMapOfConsistentChoi C_lim hC_lim_ucp hC_cons
  have hν_eval_K : ∀ (K : ℕ) (A : LocalObs spec.d (2 * K + 1)),
      ν_inf.eval (-(K : ℤ)) (2 * K + 1) A = applyUCPChoi (C_lim K) A := by
    intro K A
    rw [matrixMapOfConsistentChoi_eval_eq C_lim hC_lim_ucp hC_cons K (-(K : ℤ)) (2 * K + 1) le_rfl (by omega) A]
    have h0 : (-(K : ℤ) + (K : ℤ)).toNat = 0 := by omega
    congr 1; ext σ τ
    simp only [embedSubinterval, h0]
    have htriv : ∀ k : Fin (2 * K + 1), ¬ (k.val < 0 ∨ 0 + (2 * K + 1) ≤ k.val) := by
      intro k; have := k.isLt; omega
    have hall : ∀ k : Fin (2 * K + 1), (k.val < 0 ∨ 0 + (2 * K + 1) ≤ k.val) → σ k = τ k :=
      fun k hk => absurd hk (htriv k)
    rw [if_pos hall]
    congr 1 <;> (funext j; congr 1; apply Fin.ext; simp)
  have hconv : ∀ (K : ℕ) (A : LocalObs spec.d (2 * K + 1)),
      Tendsto (fun k =>
        if h : K ≤ mSeq (φ k) then
          applyUCPChoi (νSeq (φ k)) (embedSubinterval (2 * mSeq (φ k) - K) (by omega) A)
        else 0) atTop (nhds (ν_inf.eval (-(K : ℤ)) (2 * K + 1) A)) := by
    intro K A
    rw [hν_eval_K K A]
    have hL := (happly_cont K A).continuousAt.tendsto.comp (hC_limFun K)
    refine hL.congr' ?_
    filter_upwards [Filter.tendsto_atTop.mp hm_sub K] with k hk
    change applyUCPChoi (C_seq K (φ k)) A = _
    simp only [C_seq, dif_pos hk, applyUCPChoi_restrictChoi]
  -- Step 2: Prove `IsGroundState spec (ν_inf.diagState i)` for each `i : Fin 2` using `groundState_of_local_kraus_ineq`!
  have hgs : ∀ i : Fin 2, IsGroundState spec (ν_inf.diagState i) := by
    intro i
    refine groundState_of_local_kraus_ineq spec (ν_inf.diagState i) (fun a len K_op hK_unital => ?_)
    let K_rad : ℕ := a.natAbs + len + spec.r
    let a' : ℤ := a - ↑(spec.r - 1)
    let L' : ℕ := (spec.r - 1) + len + (spec.r - 1)
    let Δ_of (p : LocalObs spec.d spec.r) : LocalObs spec.d (2 * K_rad + 1) :=
      localKrausDelta spec a len K_rad rfl K_op p
    have hΔ_spec : (ν_inf.diagState i).eval a' L'
        ((∑ s : Fin 2,
          (shiftEmbed (spec.r - 1) len (spec.r - 1) (K_op s))ᴴ * meetingHam spec len *
            shiftEmbed (spec.r - 1) len (spec.r - 1) (K_op s)) - meetingHam spec len) =
        applyUCPChoi (C_lim K_rad) (Δ_of spec.p) i i := by
      rw [ν_inf.diagState_eval i,
        matrixMapOfConsistentChoi_eval_eq C_lim hC_lim_ucp hC_cons K_rad a' L'
          (by dsimp only [a', K_rad]; omega) (by dsimp only [a', L', K_rad]; omega)]
      have hH_eq : localKrausHam spec len spec.p = meetingHam spec len := by
        cases len <;> rfl
      dsimp only [Δ_of, localKrausDelta]
      rw [hH_eq]
    have hev_ineq : ∀ᶠ k in atTop,
        -(l / (mSeq (φ k) : ℝ)) ≤ (applyUCPChoi (C_seq K_rad (φ k)) (Δ_of (pSeq (φ k))) i i).re := by
      filter_upwards [Filter.tendsto_atTop.mp hm_sub K_rad] with k hk
      let m := mSeq (φ k)
      have hrm : spec.r ≤ m := hm_ge (φ k)
      let off_J : ℕ := (a + (m : ℤ)).toNat
      have hoff_J : off_J + len ≤ 2 * m + 1 := by dsimp only [off_J, K_rad] at hk ⊢; omega
      let K_J : Fin 2 → LocalObs spec.d (2 * m + 1) :=
        fun s => embedSubinterval off_J hoff_J (K_op s)
      have hKJ_unital : ∑ s : Fin 2, (K_J s)ᴴ * K_J s = 1 := by
        dsimp only [K_J]
        simp only [embedSubinterval_conjTranspose, ← embedSubinterval_mul,
          ← embedSubinterval_sum, hK_unital, embedSubinterval_one]
      have hadm := (hν_adm (φ k)).2 i (krausChoi K_J) (krausChoi_isUCPChoi K_J hKJ_unital)
      have hΔ_eq := extendChannelId_local_kraus_eq spec a len m hrm K_rad rfl hk K_op hK_unital (pSeq (φ k))
      rw [hΔ_eq] at hadm
      change -(l / (m : ℝ)) ≤ (applyUCPChoi (C_seq K_rad (φ k)) (Δ_of (pSeq (φ k))) i i).re
      dsimp only [C_seq]
      rw [dif_pos hk, applyUCPChoi_restrictChoi]
      exact hadm
    have hlim_LHS : Tendsto (fun k => -(l / (mSeq (φ k) : ℝ))) atTop (nhds 0) := by
      have hm_r : Tendsto (fun k => (mSeq (φ k) : ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.comp hm_sub
      have hdiv : Tendsto (fun k => l / (mSeq (φ k) : ℝ)) atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop hm_r
      simpa using hdiv.neg
    have hΔ_cont : Continuous Δ_of :=
      localKrausDelta_continuous spec a len K_rad rfl K_op
    have hlim_RHS : Tendsto (fun k => (applyUCPChoi (C_seq K_rad (φ k)) (Δ_of (pSeq (φ k))) i i).re)
        atTop (nhds ((applyUCPChoi (C_lim K_rad) (Δ_of spec.p) i i).re)) := by
      have hp_sub : Tendsto (fun k => pSeq (φ k)) atTop (nhds spec.p) :=
        hp_lim.comp hφ_strict.tendsto_atTop
      have hΔ_lim : Tendsto (fun k => Δ_of (pSeq (φ k))) atTop (nhds (Δ_of spec.p)) :=
        hΔ_cont.continuousAt.tendsto.comp hp_sub
      exact applyUCPChoi_re_tendsto (hC_limFun K_rad) hΔ_lim i
    rw [hΔ_spec]
    exact le_of_tendsto_of_tendsto hlim_LHS hlim_RHS hev_ineq
  exact ⟨φ, ν_inf, hφ_strict, hconv, hgs 0, hgs 1⟩

end UniqueGroundState1DSpectralGap
