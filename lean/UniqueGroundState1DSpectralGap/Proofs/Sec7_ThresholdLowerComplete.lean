-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import UniqueGroundState1DSpectralGap.Defs.ExternalInputs
public import UniqueGroundState1DSpectralGap.Proofs.RCF_ThresholdLowerSemantics

@[expose] public section

namespace UniqueGroundState1DSpectralGap

open scoped BigOperators Matrix ComplexOrder
open Filter Topology

/-! ## Section 7: Two-Copy Compactness, Sewing-Witness Completeness, and Finite Soundness Step

Pure-Mathlib (zero external inputs) bridge connecting `canonicalEncodeThresholdLower`
(`Proofs/RCF_ThresholdLowerSemantics.lean`) to the Section 7 mathematical theorems:
1. Two-copy subinterval embedding (`embedTwoCopySub`), tensor products (`tensorTwoCopy`),
   partial trace (`restrictTwoCopy`), and `stateTensorChoi` restriction & Hermiticity.
2. Scale-independent localization `localTwoWindowZ` proving that `twoWindowZ d r k m ... p X`
   equals `embedTwoCopySub (2 * m - (k + r)) _ (localTwoWindowZ d r k hr p X)` for all `m ≥ k + r`.
3. `twoCopy_diagonal_compactness`: weak-* compactness of `AdmissibleEta` two-copy states
   yielding the exact product state `ω ⊗ ω` under `HasUniqueGroundState spec` + `IsPureLineState ω`.
4. `canonical_threshold_lower_complete_of_sewing_witness`: unconditional completeness of
   `canonicalEncodeThresholdLower` given `IsPureLineState ω` and ANY local two-window sewing
   witness `X` satisfying the strict `(tlParamA, tlParamC, tlParamE)` inequalities in `ω ⊗ ω`.
5. `canonical_threshold_lower_soundness_step`: unconditional finite-dimensional extraction from
   acceptance of `canonicalEncodeThresholdLower`, yielding explicit `(a, c, e)`, joint ring
   eigenvectors `ψ`, `AdmissibleNu`, and all three `2×2` `PosDef` Rayleigh bounds. -/

/-! ### Part 1: Two-copy subinterval embedding, tensor products, partial trace & `stateTensorChoi` -/

private theorem densityEval_single {d len : ℕ} (M : LocalObs d len) (σ τ : Fin len → Fin d) :
    densityEval M (Matrix.single τ σ 1) = M σ τ := by
  unfold densityEval Matrix.trace
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.single_apply]
  rw [Finset.sum_eq_single σ]
  · rw [Finset.sum_eq_single τ]
    · simp
    · intro x _ hx; simp [hx.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro x _ hx; exact Finset.sum_eq_zero (fun _ _ => by simp [hx.symm])
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem groundState_eq_of_unique {spec : SpinChainSpec}
    (huniq : HasUniqueGroundState spec) {ω₁ ω₂ : InfiniteLineState spec.d}
    (h₁ : IsGroundState spec ω₁) (h₂ : IsGroundState spec ω₂) : ω₁ = ω₂ := by
  rcases huniq with ⟨ω₀, _, hall⟩
  exact (hall ω₁ h₁).trans (hall ω₂ h₂).symm

-- `embedTwoCopySub` is defined in `Defs/ExternalInputs.lean`.

theorem embedTwoWindow_eq_embedTwoCopySub {d k m : ℕ} (hkm : k ≤ m)
    (X : TwoCopyObs d (2 * k + 1)) :
    embedTwoWindow hkm X =
      embedTwoCopySub (2 * m - k) (by omega : (2 * m - k) + (2 * k + 1) ≤ m + (2 * m + 1) + m) X := rfl

theorem embedTwoCopySub_congr {d len N : ℕ} {off₁ off₂ : ℕ} (h : off₁ = off₂)
    (h₁ : off₁ + len ≤ N) (h₂ : off₂ + len ≤ N) (Y : TwoCopyObs d len) :
    embedTwoCopySub off₁ h₁ Y = embedTwoCopySub off₂ h₂ Y := by
  subst h; rfl

theorem embedTwoCopySub_add {d len N : ℕ} (off : ℕ) (hoff : off + len ≤ N)
    (A B : TwoCopyObs d len) :
    embedTwoCopySub off hoff (A + B) = embedTwoCopySub off hoff A + embedTwoCopySub off hoff B := by
  ext σ τ; simp only [embedTwoCopySub, Matrix.add_apply]; split_ifs <;> simp

theorem embedTwoCopySub_sub {d len N : ℕ} (off : ℕ) (hoff : off + len ≤ N)
    (A B : TwoCopyObs d len) :
    embedTwoCopySub off hoff (A - B) = embedTwoCopySub off hoff A - embedTwoCopySub off hoff B := by
  ext σ τ; simp only [embedTwoCopySub, Matrix.sub_apply]; split_ifs <;> simp

theorem embedTwoCopySub_smul {d len N : ℕ} (off : ℕ) (hoff : off + len ≤ N)
    (c : ℂ) (A : TwoCopyObs d len) :
    embedTwoCopySub off hoff (c • A) = c • embedTwoCopySub off hoff A := by
  ext σ τ; simp only [embedTwoCopySub, Matrix.smul_apply, smul_eq_mul]; split_ifs <;> simp

theorem embedTwoCopySub_sum {d len N : ℕ} {ι : Type*} (off : ℕ) (hoff : off + len ≤ N)
    (s : Finset ι) (f : ι → TwoCopyObs d len) :
    embedTwoCopySub off hoff (∑ i ∈ s, f i) = ∑ i ∈ s, embedTwoCopySub off hoff (f i) := by
  classical
  induction s using Finset.induction with
  | empty => ext σ τ; simp [embedTwoCopySub]
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, embedTwoCopySub_add, ih]

theorem embedTwoCopySub_conjTranspose {d len N : ℕ} (off : ℕ) (hoff : off + len ≤ N)
    (A : TwoCopyObs d len) :
    (embedTwoCopySub off hoff A)ᴴ = embedTwoCopySub off hoff Aᴴ := by
  ext σ τ
  simp only [Matrix.conjTranspose_apply, embedTwoCopySub]
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (fun s hs => ⟨(h1 s hs).1.symm, (h1 s hs).2.symm⟩) h2
  · exact absurd (fun s hs => ⟨(h2 s hs).1.symm, (h2 s hs).2.symm⟩) h1
  · simp

theorem embedTwoCopySub_mul {d len N : ℕ} (off : ℕ) (hoff : off + len ≤ N)
    (A B : TwoCopyObs d len) :
    embedTwoCopySub off hoff (A * B) = embedTwoCopySub off hoff A * embedTwoCopySub off hoff B := by
  ext σ τ
  rw [Matrix.mul_apply]
  dsimp only [embedTwoCopySub]
  by_cases hστ : ∀ s : Fin N, (s.val < off ∨ off + len ≤ s.val) → σ.1 s = τ.1 s ∧ σ.2 s = τ.2 s
  · rw [if_pos hστ, Matrix.mul_apply]
    let S := Finset.univ.filter (fun ρ : (Fin N → Fin d) × (Fin N → Fin d) =>
      ∀ s : Fin N, (s.val < off ∨ off + len ≤ s.val) → σ.1 s = ρ.1 s ∧ σ.2 s = ρ.2 s)
    have hfilt :
        ∑ ρ : (Fin N → Fin d) × (Fin N → Fin d),
          (if ∀ s : Fin N, (s.val < off ∨ off + len ≤ s.val) → σ.1 s = ρ.1 s ∧ σ.2 s = ρ.2 s then
            A (fun j => σ.1 ⟨off + j.val, by omega⟩, fun j => σ.2 ⟨off + j.val, by omega⟩)
              (fun j => ρ.1 ⟨off + j.val, by omega⟩, fun j => ρ.2 ⟨off + j.val, by omega⟩)
          else 0) *
          (if ∀ s : Fin N, (s.val < off ∨ off + len ≤ s.val) → ρ.1 s = τ.1 s ∧ ρ.2 s = τ.2 s then
            B (fun j => ρ.1 ⟨off + j.val, by omega⟩, fun j => ρ.2 ⟨off + j.val, by omega⟩)
              (fun j => τ.1 ⟨off + j.val, by omega⟩, fun j => τ.2 ⟨off + j.val, by omega⟩)
          else 0) =
        ∑ ρ ∈ S,
          A (fun j => σ.1 ⟨off + j.val, by omega⟩, fun j => σ.2 ⟨off + j.val, by omega⟩)
            (fun j => ρ.1 ⟨off + j.val, by omega⟩, fun j => ρ.2 ⟨off + j.val, by omega⟩) *
          B (fun j => ρ.1 ⟨off + j.val, by omega⟩, fun j => ρ.2 ⟨off + j.val, by omega⟩)
            (fun j => τ.1 ⟨off + j.val, by omega⟩, fun j => τ.2 ⟨off + j.val, by omega⟩) := by
      rw [← Finset.sum_subset (Finset.subset_univ S)]
      · refine Finset.sum_congr rfl (fun ρ hρ => ?_)
        have h1 := (Finset.mem_filter.mp hρ).2
        have h2 : ∀ s : Fin N, (s.val < off ∨ off + len ≤ s.val) → ρ.1 s = τ.1 s ∧ ρ.2 s = τ.2 s :=
          fun s hs => ⟨(h1 s hs).1.symm.trans (hστ s hs).1, (h1 s hs).2.symm.trans (hστ s hs).2⟩
        rw [if_pos h1, if_pos h2]
      · intro ρ _ hρ
        have hnot : ¬ ∀ s : Fin N, (s.val < off ∨ off + len ≤ s.val) → σ.1 s = ρ.1 s ∧ σ.2 s = ρ.2 s :=
          fun h => hρ (Finset.mem_filter.mpr ⟨Finset.mem_univ ρ, h⟩)
        rw [if_neg hnot, zero_mul]
    rw [hfilt]; symm
    refine Finset.sum_bij (fun ρ _ =>
        (fun j : Fin len => ρ.1 ⟨off + j.val, by omega⟩,
         fun j : Fin len => ρ.2 ⟨off + j.val, by omega⟩))
      (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ => rfl)
    · intro ρ₁ hρ₁ ρ₂ hρ₂ heq
      have h1 := (Finset.mem_filter.mp hρ₁).2
      have h2 := (Finset.mem_filter.mp hρ₂).2
      apply Prod.ext <;> funext s
      · by_cases hs : s.val < off ∨ off + len ≤ s.val
        · exact (h1 s hs).1.symm.trans (h2 s hs).1
        · have hj := congrFun (congrArg Prod.fst heq) ⟨s.val - off, by omega⟩
          have hidx : (⟨off + (s.val - off), by have := s.isLt; omega⟩ : Fin N) = s :=
            Fin.ext (Nat.add_sub_of_le (by omega))
          simpa [hidx] using hj
      · by_cases hs : s.val < off ∨ off + len ≤ s.val
        · exact (h1 s hs).2.symm.trans (h2 s hs).2
        · have hj := congrFun (congrArg Prod.snd heq) ⟨s.val - off, by omega⟩
          have hidx : (⟨off + (s.val - off), by have := s.isLt; omega⟩ : Fin N) = s :=
            Fin.ext (Nat.add_sub_of_le (by omega))
          simpa [hidx] using hj
    · intro c _
      let ρ : (Fin N → Fin d) × (Fin N → Fin d) :=
        (fun s => if hs : off ≤ s.val ∧ s.val < off + len then c.1 ⟨s.val - off, by omega⟩ else σ.1 s,
         fun s => if hs : off ≤ s.val ∧ s.val < off + len then c.2 ⟨s.val - off, by omega⟩ else σ.2 s)
      refine ⟨ρ, Finset.mem_filter.mpr ⟨Finset.mem_univ ρ, fun s hs => ?_⟩, ?_⟩
      · have hnot : ¬ (off ≤ s.val ∧ s.val < off + len) := by omega
        simp [ρ, hnot]
      · apply Prod.ext <;> funext j <;>
        · have hc : off ≤ off + j.val ∧ off + j.val < off + len :=
            ⟨Nat.le_add_right _ _, Nat.add_lt_add_left j.isLt off⟩
          simp [ρ, hc]
  · rw [if_neg hστ]; symm
    refine Finset.sum_eq_zero (fun ρ _ => ?_)
    by_cases h1 : ∀ s : Fin N, (s.val < off ∨ off + len ≤ s.val) → σ.1 s = ρ.1 s ∧ σ.2 s = ρ.2 s
    · have h2 : ¬ ∀ s : Fin N, (s.val < off ∨ off + len ≤ s.val) → ρ.1 s = τ.1 s ∧ ρ.2 s = τ.2 s :=
        fun h => hστ (fun s hs => ⟨(h1 s hs).1.trans (h s hs).1, (h1 s hs).2.trans (h s hs).2⟩)
      rw [if_neg h2, mul_zero]
    · rw [if_neg h1, zero_mul]

theorem embedTwoCopySub_comp {d l₁ l₂ l₃ : ℕ}
    (off₁ : ℕ) (h₁ : off₁ + l₁ ≤ l₂) (off₂ : ℕ) (h₂ : off₂ + l₂ ≤ l₃)
    (A : TwoCopyObs d l₁) :
    embedTwoCopySub off₂ h₂ (embedTwoCopySub off₁ h₁ A) =
      embedTwoCopySub (off₂ + off₁) (by omega) A := by
  ext σ τ
  dsimp only [embedTwoCopySub]
  have hiff :
      ((∀ s : Fin l₃, (s.val < off₂ ∨ off₂ + l₂ ≤ s.val) → σ.1 s = τ.1 s ∧ σ.2 s = τ.2 s) ∧
       (∀ s : Fin l₂, (s.val < off₁ ∨ off₁ + l₁ ≤ s.val) →
          σ.1 ⟨off₂ + s.val, by have := s.isLt; omega⟩ = τ.1 ⟨off₂ + s.val, by have := s.isLt; omega⟩ ∧
          σ.2 ⟨off₂ + s.val, by have := s.isLt; omega⟩ = τ.2 ⟨off₂ + s.val, by have := s.isLt; omega⟩)) ↔
      (∀ s : Fin l₃, (s.val < off₂ + off₁ ∨ off₂ + off₁ + l₁ ≤ s.val) → σ.1 s = τ.1 s ∧ σ.2 s = τ.2 s) := by
    constructor
    · rintro ⟨ha, hb⟩ s hs
      by_cases h2 : s.val < off₂ ∨ off₂ + l₂ ≤ s.val
      · exact ha s h2
      · have hres := hb ⟨s.val - off₂, by have := s.isLt; omega⟩ (by dsimp only; have := s.isLt; omega)
        have hidx : (⟨off₂ + (s.val - off₂), by have := s.isLt; omega⟩ : Fin l₃) = s :=
          Fin.ext (Nat.add_sub_of_le (by omega))
        simpa [hidx] using hres
    · intro hall
      refine ⟨fun s hs => hall s (by omega), fun s hs => hall ⟨off₂ + s.val, by have := s.isLt; omega⟩ (by dsimp only; omega)⟩
  by_cases hA : ∀ s : Fin l₃, (s.val < off₂ ∨ off₂ + l₂ ≤ s.val) → σ.1 s = τ.1 s ∧ σ.2 s = τ.2 s
  · by_cases hB : ∀ s : Fin l₂, (s.val < off₁ ∨ off₁ + l₁ ≤ s.val) →
        σ.1 ⟨off₂ + s.val, by have := s.isLt; omega⟩ = τ.1 ⟨off₂ + s.val, by have := s.isLt; omega⟩ ∧
        σ.2 ⟨off₂ + s.val, by have := s.isLt; omega⟩ = τ.2 ⟨off₂ + s.val, by have := s.isLt; omega⟩
    · rw [if_pos hA, if_pos hB, if_pos (hiff.mp ⟨hA, hB⟩)]
      congr 1
      · apply Prod.ext <;> funext j
        · exact congrArg σ.1 (Fin.ext (Nat.add_assoc off₂ off₁ j.val).symm)
        · exact congrArg σ.2 (Fin.ext (Nat.add_assoc off₂ off₁ j.val).symm)
      · apply Prod.ext <;> funext j
        · exact congrArg τ.1 (Fin.ext (Nat.add_assoc off₂ off₁ j.val).symm)
        · exact congrArg τ.2 (Fin.ext (Nat.add_assoc off₂ off₁ j.val).symm)
    · rw [if_pos hA, if_neg hB, if_neg (fun h => hB (hiff.mpr h).2)]
  · rw [if_neg hA, if_neg (fun h => hA (hiff.mpr h).1)]

-- `tensorTwoCopy` is defined in `Defs/ExternalInputs.lean`.

theorem embedTwoCopySub_tensorTwoCopy {d len N : ℕ} (off : ℕ) (hoff : off + len ≤ N)
    (A B : LocalObs d len) :
    embedTwoCopySub off hoff (tensorTwoCopy A B) =
      tensorTwoCopy (embedSubinterval off hoff A) (embedSubinterval off hoff B) := by
  ext σ τ
  simp only [embedTwoCopySub, tensorTwoCopy, embedSubinterval]
  by_cases h1 : ∀ s : Fin N, (s.val < off ∨ off + len ≤ s.val) → σ.1 s = τ.1 s
  · by_cases h2 : ∀ s : Fin N, (s.val < off ∨ off + len ≤ s.val) → σ.2 s = τ.2 s
    · rw [if_pos (fun s hs => ⟨h1 s hs, h2 s hs⟩), if_pos h1, if_pos h2]
    · rw [if_neg (fun h => h2 (fun s hs => (h s hs).2)), if_pos h1, if_neg h2, mul_zero]
  · rw [if_neg (fun h => h1 (fun s hs => (h s hs).1)), if_neg h1, zero_mul]

theorem twoCopyEval_add {d len : ℕ} (η A B : TwoCopyObs d len) :
    twoCopyEval η (A + B) = twoCopyEval η A + twoCopyEval η B := by
  unfold twoCopyEval; rw [Matrix.mul_add, Matrix.trace_add]

theorem twoCopyEval_smul {d len : ℕ} (η : TwoCopyObs d len) (c : ℂ) (A : TwoCopyObs d len) :
    twoCopyEval η (c • A) = c * twoCopyEval η A := by
  unfold twoCopyEval; rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]

theorem twoCopyEval_conjTranspose {d len : ℕ} {η : TwoCopyObs d len} (hη : η.IsHermitian)
    (A : TwoCopyObs d len) :
    twoCopyEval η Aᴴ = star (twoCopyEval η A) := by
  unfold twoCopyEval
  have htr : (Matrix.trace (η * Aᴴ)) = star (Matrix.trace ((η * Aᴴ)ᴴ)) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.conjTranspose_apply, star_sum, star_star]
  rw [htr, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hη.eq, Matrix.trace_mul_comm]

theorem twoCopyEval_pos {d len : ℕ} {η : TwoCopyObs d len} (hη : η.PosSemidef)
    {A : TwoCopyObs d len} (hA : A.PosSemidef) :
    (twoCopyEval η A).im = 0 ∧ 0 ≤ (twoCopyEval η A).re := by
  let hH := hη.isHermitian
  let U := (hH.eigenvectorUnitary : TwoCopyObs d len)
  have hst : η = U * Matrix.diagonal (fun k => ((hH.eigenvalues k : ℝ) : ℂ)) * Uᴴ := by
    simpa [U, Unitary.conjStarAlgAut_apply, Function.comp_def, Matrix.star_eq_conjTranspose]
      using hH.spectral_theorem
  have htr : twoCopyEval η A =
      ∑ k, ((hH.eigenvalues k : ℝ) : ℂ) * (star (fun σ => U σ k) ⬝ᵥ (A *ᵥ (fun σ => U σ k))) := by
    unfold twoCopyEval
    conv_lhs => rw [hst]
    rw [Matrix.mul_assoc, Matrix.trace_mul_cycle]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.diagonal_apply,
      Matrix.conjTranspose_apply, dotProduct, Matrix.mulVec, Pi.star_apply]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [Finset.sum_eq_single k]
    · simp only [↓reduceIte, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun σ _ => ?_)
      refine Finset.sum_congr rfl (fun τ _ => by ring)
    · intro j _ hjk; simp [hjk]
    · intro h; exact absurd (Finset.mem_univ k) h
  rw [htr]
  have hterm : ∀ k, (((hH.eigenvalues k : ℝ) : ℂ) *
      (star (fun σ => U σ k) ⬝ᵥ (A *ᵥ (fun σ => U σ k)))).im = 0 ∧
      0 ≤ (((hH.eigenvalues k : ℝ) : ℂ) *
      (star (fun σ => U σ k) ⬝ᵥ (A *ᵥ (fun σ => U σ k)))).re := by
    intro k
    have hq := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hA).2 (fun σ => U σ k)
    rw [Complex.le_def] at hq
    rw [Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, ← hq.2]
    exact ⟨by simp, by simp; exact mul_nonneg (hη.eigenvalues_nonneg k) hq.1⟩
  rw [Complex.im_sum, Complex.re_sum]
  exact ⟨Finset.sum_eq_zero (fun k _ => (hterm k).1), Finset.sum_nonneg (fun k _ => (hterm k).2)⟩

theorem tensorTwoCopy_posSemidef {d len : ℕ} {A B : LocalObs d len}
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    (tensorTwoCopy A B).PosSemidef := by
  let hHA := hA.isHermitian
  let hHB := hB.isHermitian
  let UA := (hHA.eigenvectorUnitary : LocalObs d len)
  let UB := (hHB.eigenvectorUnitary : LocalObs d len)
  have hstA : A = UA * Matrix.diagonal (fun k => ((hHA.eigenvalues k : ℝ) : ℂ)) * UAᴴ := by
    simpa [UA, Unitary.conjStarAlgAut_apply, Function.comp_def, Matrix.star_eq_conjTranspose]
      using hHA.spectral_theorem
  have hstB : B = UB * Matrix.diagonal (fun k => ((hHB.eigenvalues k : ℝ) : ℂ)) * UBᴴ := by
    simpa [UB, Unitary.conjStarAlgAut_apply, Function.comp_def, Matrix.star_eq_conjTranspose]
      using hHB.spectral_theorem
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun w => ?_⟩
  · rw [Matrix.IsHermitian]
    ext σ τ
    change star (tensorTwoCopy A B τ σ) = tensorTwoCopy A B σ τ
    simp only [tensorTwoCopy, star_mul]
    have eA := congrFun (congrFun hHA.eq σ.1) τ.1
    have eB := congrFun (congrFun hHB.eq σ.2) τ.2
    simp only [Matrix.conjTranspose_apply] at eA eB
    rw [eA, eB, mul_comm]
  · have hA_ent : ∀ σ τ, A σ τ = ∑ i, ((hHA.eigenvalues i : ℝ) : ℂ) * UA σ i * star (UA τ i) := by
      intro σ τ; conv_lhs => rw [hstA]
      simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Finset.sum_eq_single i]
      · simp only [↓reduceIte]; ring
      · intro j _ hji; simp [hji.symm]
      · intro h; exact absurd (Finset.mem_univ i) h
    have hB_ent : ∀ σ τ, B σ τ = ∑ j, ((hHB.eigenvalues j : ℝ) : ℂ) * UB σ j * star (UB τ j) := by
      intro σ τ; conv_lhs => rw [hstB]
      simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [Finset.sum_eq_single j]
      · simp only [↓reduceIte]; ring
      · intro i _ hij; simp [hij.symm]
      · intro h; exact absurd (Finset.mem_univ j) h
    have hquad : star w ⬝ᵥ (tensorTwoCopy A B *ᵥ w) =
        ∑ i, ∑ j, ((hHA.eigenvalues i * hHB.eigenvalues j : ℝ) : ℂ) *
          (star (∑ τ, star (UA τ.1 i) * star (UB τ.2 j) * w τ) *
            (∑ τ, star (UA τ.1 i) * star (UB τ.2 j) * w τ)) := by
      have hLHS : star w ⬝ᵥ (tensorTwoCopy A B *ᵥ w) =
          ∑ σ, ∑ τ, ∑ i, ∑ j,
            star (w σ) * ((((hHA.eigenvalues i : ℝ) : ℂ) * UA σ.1 i * star (UA τ.1 i)) *
              (((hHB.eigenvalues j : ℝ) : ℂ) * UB σ.2 j * star (UB τ.2 j)) * w τ) := by
        simp only [dotProduct, Matrix.mulVec, tensorTwoCopy, Pi.star_apply, hA_ent, hB_ent]
        refine Finset.sum_congr rfl (fun σ _ => ?_)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun τ _ => ?_)
        rw [Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
      rw [hLHS]
      conv_lhs => arg 2; ext σ; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      conv_lhs => arg 2; ext σ; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      simp only [star_sum, star_mul, star_star, Finset.sum_mul, Finset.mul_sum, Complex.ofReal_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun σ _ => Finset.sum_congr rfl (fun τ _ => by ring))
    rw [hquad]
    have hreal : (∑ i, ∑ j, ((hHA.eigenvalues i * hHB.eigenvalues j : ℝ) : ℂ) *
          (star (∑ τ, star (UA τ.1 i) * star (UB τ.2 j) * w τ) *
            (∑ τ, star (UA τ.1 i) * star (UB τ.2 j) * w τ))) =
        ((∑ i, ∑ j, (hHA.eigenvalues i * hHB.eigenvalues j) *
          ‖∑ τ, star (UA τ.1 i) * star (UB τ.2 j) * w τ‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [Complex.star_def, Complex.conj_mul']; norm_cast
    rw [hreal, Complex.le_def]
    simp only [Complex.zero_re, Complex.zero_im, Complex.ofReal_re, Complex.ofReal_im]
    exact ⟨Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ =>
      mul_nonneg (mul_nonneg (hA.eigenvalues_nonneg i) (hB.eigenvalues_nonneg j)) (sq_nonneg _))), trivial⟩

theorem twoCopyEval_tensorTwoCopy_one_right {d len : ℕ} (η : TwoCopyObs d len) (A : LocalObs d len) :
    twoCopyEval η (tensorTwoCopy A 1) = densityEval (twoCopyLeftMarginal η) A := by
  unfold twoCopyEval densityEval Matrix.trace
  simp only [Matrix.diag_apply, Matrix.mul_apply, twoCopyLeftMarginal, tensorTwoCopy, Matrix.one_apply]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun σ₁ _ => ?_)
  conv_lhs =>
    arg 2; ext σ₂
    rw [Fintype.sum_prod_type]
    arg 2; ext τ₁
    rw [Finset.sum_eq_single σ₂ (fun τ₂ _ h => by simp [h]) (fun h => absurd (Finset.mem_univ _) h)]
  simp only [↓reduceIte, mul_one, Finset.sum_mul]
  rw [Finset.sum_comm]

theorem twoCopyEval_tensorTwoCopy_one_left {d len : ℕ} (η : TwoCopyObs d len) (B : LocalObs d len) :
    twoCopyEval η (tensorTwoCopy 1 B) = densityEval (twoCopyRightMarginal η) B := by
  unfold twoCopyEval densityEval Matrix.trace
  simp only [Matrix.diag_apply, Matrix.mul_apply, twoCopyRightMarginal, tensorTwoCopy, Matrix.one_apply]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl (fun σ₂ _ => ?_)
  conv_lhs =>
    arg 2; ext σ₁
    rw [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single σ₁ (fun τ₁ _ h => Finset.sum_eq_zero (fun _ _ => by simp [h]))
      (fun h => absurd (Finset.mem_univ _) h)]
  simp only [↓reduceIte, one_mul, Finset.sum_mul]
  rw [Finset.sum_comm]

theorem twoCopyEval_eq_tensor_of_prod {d len : ℕ} (η : TwoCopyObs d len) (α β : LocalObs d len)
    (hprod : ∀ A B : LocalObs d len, twoCopyEval η (tensorTwoCopy A B) = densityEval α A * densityEval β B) :
    η = tensorTwoCopy α β := by
  ext ⟨σ₁, σ₂⟩ ⟨τ₁, τ₂⟩
  have h := hprod (Matrix.single τ₁ σ₁ 1) (Matrix.single τ₂ σ₂ 1)
  have hL : twoCopyEval η (tensorTwoCopy (Matrix.single τ₁ σ₁ 1) (Matrix.single τ₂ σ₂ 1)) =
      η (σ₁, σ₂) (τ₁, τ₂) := by
    unfold twoCopyEval Matrix.trace
    simp only [Matrix.diag_apply, Matrix.mul_apply, tensorTwoCopy, Matrix.single_apply]
    rw [Finset.sum_eq_single (σ₁, σ₂)]
    · rw [Finset.sum_eq_single (τ₁, τ₂)]
      · simp
      · intro ρ _ hρ
        have : ¬ (ρ.1 = τ₁ ∧ ρ.2 = τ₂) := fun ⟨h1, h2⟩ => hρ (Prod.ext h1 h2)
        by_cases h1 : ρ.1 = τ₁
        · have h2 : τ₂ ≠ ρ.2 := fun h2 => this ⟨h1, h2.symm⟩
          simp [h1, h2]
        · have h1' : τ₁ ≠ ρ.1 := fun h => h1 h.symm
          simp [h1']
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro ρ _ hρ
      refine Finset.sum_eq_zero (fun μ _ => ?_)
      have : ¬ (ρ.1 = σ₁ ∧ ρ.2 = σ₂) := fun ⟨h1, h2⟩ => hρ (Prod.ext h1 h2)
      by_cases h1 : ρ.1 = σ₁
      · have h2 : σ₂ ≠ ρ.2 := fun h2 => this ⟨h1, h2.symm⟩
        simp [h1, h2]
      · have h1' : σ₁ ≠ ρ.1 := fun h => h1 h.symm
        simp [h1']
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hL, densityEval_single, densityEval_single] at h
  exact h

theorem restrictSubinterval_stateDensityMatrix {d len N : ℕ} (ω : InfiniteLineState d)
    (a : ℤ) (off : ℕ) (hoff : off + len ≤ N) :
    restrictSubinterval off hoff (stateDensityMatrix ω a N) =
      stateDensityMatrix ω (a + (off : ℤ)) len := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hoff
  ext σ τ
  rw [← densityEval_single (restrictSubinterval off hoff (stateDensityMatrix ω a (off + len + r))) σ τ,
    ← densityEval_single (stateDensityMatrix ω (a + (off : ℤ)) len) σ τ,
    densityEval_restrictSubinterval, densityEval_stateDensityMatrix,
    densityEval_stateDensityMatrix, ← shiftEmbed_eq_embedSubinterval]
  have hsh := ω.map_shiftEmbed (a + (off : ℤ)) off len r (Matrix.single τ σ 1)
  have ha : (a + (off : ℤ)) - (off : ℤ) = a := by ring
  rwa [ha] at hsh

/-- Partial trace of a two-copy density matrix `η` on `N` sites down to the subinterval
`[off, off + len)` on both copies. -/
def restrictTwoCopy {d len N : ℕ} (off : ℕ) (hoff : off + len ≤ N)
    (η : TwoCopyObs d N) : TwoCopyObs d len :=
  let lift (env : { k : Fin N // k.val < off ∨ off + len ≤ k.val } → Fin d)
      (c : Fin len → Fin d) : Fin N → Fin d := fun k =>
    if hk : off ≤ k.val ∧ k.val < off + len then c ⟨k.val - off, by omega⟩
    else env ⟨k, by omega⟩
  fun σ τ =>
    ∑ env₁ : { k : Fin N // k.val < off ∨ off + len ≤ k.val } → Fin d,
    ∑ env₂ : { k : Fin N // k.val < off ∨ off + len ≤ k.val } → Fin d,
      η (lift env₁ σ.1, lift env₂ σ.2) (lift env₁ τ.1, lift env₂ τ.2)

theorem twoCopyEval_restrictTwoCopy {d len N : ℕ} (off : ℕ) (hoff : off + len ≤ N)
    (η : TwoCopyObs d N) (Y : TwoCopyObs d len) :
    twoCopyEval (restrictTwoCopy off hoff η) Y = twoCopyEval η (embedTwoCopySub off hoff Y) := by
  let Env := { k : Fin N // k.val < off ∨ off + len ≤ k.val } → Fin d
  let lift (env : Env) (c : Fin len → Fin d) : Fin N → Fin d := fun k =>
    if hk : off ≤ k.val ∧ k.val < off + len then c ⟨k.val - off, by omega⟩
    else env ⟨k, by omega⟩
  let e1 : (Fin len → Fin d) × Env ≃ (Fin N → Fin d) :=
    { toFun := fun p => lift p.2 p.1
      invFun := fun ρ => (fun j => ρ ⟨off + j.val, by have := j.isLt; omega⟩, fun k => ρ k.val)
      left_inv := fun ⟨c, env⟩ => by
        apply Prod.ext
        · funext j
          have hc : off ≤ off + j.val ∧ off + j.val < off + len :=
            ⟨Nat.le_add_right _ _, Nat.add_lt_add_left j.isLt off⟩
          simp [lift, hc]
        · funext k
          have hnf : ¬ (off ≤ k.val.val ∧ k.val.val < off + len) := by have := k.property; omega
          simp [lift, hnf]
      right_inv := fun ρ => by
        funext k; dsimp only [lift]; split_ifs with hk
        · congr 1; apply Fin.ext; exact Nat.add_sub_of_le hk.1
        · rfl }
  let e2 : ((Fin len → Fin d) × (Fin len → Fin d)) × (Env × Env) ≃
      ((Fin N → Fin d) × (Fin N → Fin d)) :=
    { toFun := fun p => (e1 (p.1.1, p.2.1), e1 (p.1.2, p.2.2))
      invFun := fun ρ => (((e1.symm ρ.1).1, (e1.symm ρ.2).1), ((e1.symm ρ.1).2, (e1.symm ρ.2).2))
      left_inv := fun ⟨⟨c₁, c₂⟩, ⟨env₁, env₂⟩⟩ => by simp
      right_inv := fun ⟨ρ₁, ρ₂⟩ => by simp }
  unfold twoCopyEval Matrix.trace
  simp only [Matrix.diag_apply, Matrix.mul_apply, restrictTwoCopy, Finset.sum_mul]
  symm
  conv_lhs =>
    rw [← e2.sum_comp]
    arg 2; ext p₁
    rw [← e2.sum_comp]
  rw [Fintype.sum_prod_type]
  conv_lhs =>
    arg 2; ext σ
    arg 2; ext env
    rw [Fintype.sum_prod_type]
  have hinner : ∀ σ (env : Env × Env) τ,
      ∑ env' : Env × Env,
        η (e2 (σ, env)) (e2 (τ, env')) * embedTwoCopySub off hoff Y (e2 (τ, env')) (e2 (σ, env)) =
      η (lift env.1 σ.1, lift env.2 σ.2) (lift env.1 τ.1, lift env.2 τ.2) * Y τ σ := by
    intro σ env τ
    rw [Finset.sum_eq_single env]
    · have hcond : ∀ s : Fin N, (s.val < off ∨ off + len ≤ s.val) →
          (e2 (τ, env)).1 s = (e2 (σ, env)).1 s ∧ (e2 (τ, env)).2 s = (e2 (σ, env)).2 s := by
        intro s hs
        have hnf : ¬ (off ≤ s.val ∧ s.val < off + len) := by omega
        simp [e2, e1, lift, hnf]
      have hY : embedTwoCopySub off hoff Y (e2 (τ, env)) (e2 (σ, env)) = Y τ σ := by
        unfold embedTwoCopySub; rw [if_pos hcond]
        congr 1 <;> (apply Prod.ext <;> funext j <;>
          (have hc : off ≤ off + j.val ∧ off + j.val < off + len :=
            ⟨Nat.le_add_right _ _, Nat.add_lt_add_left j.isLt off⟩; simp [e2, e1, lift, hc]))
      rw [hY]; rfl
    · intro env' _ hne
      have hnot : ¬ ∀ s : Fin N, (s.val < off ∨ off + len ≤ s.val) →
          (e2 (τ, env')).1 s = (e2 (σ, env)).1 s ∧ (e2 (τ, env')).2 s = (e2 (σ, env)).2 s := by
        intro hall; apply hne; apply Prod.ext <;> funext k
        · have hk := (hall k.val k.property).1
          have hnf : ¬ (off ≤ k.val.val ∧ k.val.val < off + len) := by have := k.property; omega
          simpa [e2, e1, lift, hnf] using hk
        · have hk := (hall k.val k.property).2
          have hnf : ¬ (off ≤ k.val.val ∧ k.val.val < off + len) := by have := k.property; omega
          simpa [e2, e1, lift, hnf] using hk
      simp [embedTwoCopySub, hnot]
    · intro h; exact absurd (Finset.mem_univ env) h
  conv_lhs =>
    arg 2; ext σ
    arg 2; ext env
    arg 2; ext τ
    rw [hinner]
  refine Finset.sum_congr rfl (fun σ _ => ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun τ _ => ?_)
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_mul]
  rfl

theorem restrictTwoCopy_isTwoCopyDensityMatrix {d len N : ℕ} (off : ℕ) (hoff : off + len ≤ N)
    {η : TwoCopyObs d N} (hη : IsTwoCopyDensityMatrix η) :
    IsTwoCopyDensityMatrix (restrictTwoCopy off hoff η) := by
  let Env := { k : Fin N // k.val < off ∨ off + len ≤ k.val } → Fin d
  let lift (env : Env) (c : Fin len → Fin d) : Fin N → Fin d := fun k =>
    if hk : off ≤ k.val ∧ k.val < off + len then c ⟨k.val - off, by omega⟩
    else env ⟨k, by omega⟩
  constructor
  · rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun w => ?_⟩
    · ext σ τ
      change star (restrictTwoCopy off hoff η τ σ) = restrictTwoCopy off hoff η σ τ
      simp only [restrictTwoCopy, star_sum]
      refine Finset.sum_congr rfl (fun env₁ _ => Finset.sum_congr rfl (fun env₂ _ => ?_))
      have h := congrFun (congrFun hη.1.isHermitian.eq (lift env₁ σ.1, lift env₂ σ.2))
        (lift env₁ τ.1, lift env₂ τ.2)
      simpa [Matrix.conjTranspose_apply] using h
    · have hexp : star w ⬝ᵥ (restrictTwoCopy off hoff η *ᵥ w) =
          ∑ env₁ : Env, ∑ env₂ : Env,
            let v : (Fin N → Fin d) × (Fin N → Fin d) → ℂ := fun ρ =>
              if (∀ k : { k : Fin N // k.val < off ∨ off + len ≤ k.val }, ρ.1 k.val = env₁ k ∧ ρ.2 k.val = env₂ k) then
                w (fun j => ρ.1 ⟨off + j.val, by have := j.isLt; omega⟩,
                   fun j => ρ.2 ⟨off + j.val, by have := j.isLt; omega⟩)
              else 0
            star v ⬝ᵥ (η *ᵥ v) := by
        simp only [dotProduct, Matrix.mulVec, restrictTwoCopy, Pi.star_apply, Finset.sum_mul, Finset.mul_sum]
        conv_lhs =>
          arg 2; ext σ
          rw [Finset.sum_comm]
          arg 2; ext env₁
          rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun env₁ _ => ?_)
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun env₂ _ => ?_)
        let v : (Fin N → Fin d) × (Fin N → Fin d) → ℂ := fun ρ =>
          if (∀ k : { k : Fin N // k.val < off ∨ off + len ≤ k.val }, ρ.1 k.val = env₁ k ∧ ρ.2 k.val = env₂ k) then
            w (fun j => ρ.1 ⟨off + j.val, by have := j.isLt; omega⟩,
               fun j => ρ.2 ⟨off + j.val, by have := j.isLt; omega⟩)
          else 0
        have hlift_v : ∀ c : (Fin len → Fin d) × (Fin len → Fin d), v (lift env₁ c.1, lift env₂ c.2) = w c := by
          intro c; dsimp only [v]
          have hcond : ∀ k : { k : Fin N // k.val < off ∨ off + len ≤ k.val },
              lift env₁ c.1 k.val = env₁ k ∧ lift env₂ c.2 k.val = env₂ k := by
            intro k; have hnf : ¬ (off ≤ k.val.val ∧ k.val.val < off + len) := by have := k.property; omega
            simp [lift, hnf]
          rw [if_pos hcond]
          congr 1; apply Prod.ext <;> funext j <;>
          · have hc : off ≤ off + j.val ∧ off + j.val < off + len :=
              ⟨Nat.le_add_right _ _, Nat.add_lt_add_left j.isLt off⟩
            simp [lift, hc]
        have hsum_v : ∀ f : (Fin N → Fin d) × (Fin N → Fin d) → ℂ,
            ∑ ρ, v ρ * f ρ = ∑ c : (Fin len → Fin d) × (Fin len → Fin d), w c * f (lift env₁ c.1, lift env₂ c.2) := by
          intro f
          let S := Finset.univ.image (fun c : (Fin len → Fin d) × (Fin len → Fin d) => (lift env₁ c.1, lift env₂ c.2))
          rw [← Finset.sum_subset (Finset.subset_univ S)]
          · rw [Finset.sum_image]
            · exact Finset.sum_congr rfl (fun c _ => by rw [hlift_v c])
            · intro c₁ _ c₂ _ heq
              apply Prod.ext <;> funext j
              · have h := congrFun (congrArg Prod.fst heq) ⟨off + j.val, by have := j.isLt; omega⟩
                have hc : off ≤ off + j.val ∧ off + j.val < off + len :=
                  ⟨Nat.le_add_right _ _, Nat.add_lt_add_left j.isLt off⟩
                simpa [lift, hc] using h
              · have h := congrFun (congrArg Prod.snd heq) ⟨off + j.val, by have := j.isLt; omega⟩
                have hc : off ≤ off + j.val ∧ off + j.val < off + len :=
                  ⟨Nat.le_add_right _ _, Nat.add_lt_add_left j.isLt off⟩
                simpa [lift, hc] using h
          · intro ρ _ hnot
            have hc : ¬ ∀ k : { k : Fin N // k.val < off ∨ off + len ≤ k.val }, ρ.1 k.val = env₁ k ∧ ρ.2 k.val = env₂ k := by
              intro hall; apply hnot
              refine Finset.mem_image.mpr ⟨(fun j => ρ.1 ⟨off + j.val, by have := j.isLt; omega⟩,
                fun j => ρ.2 ⟨off + j.val, by have := j.isLt; omega⟩),
                Finset.mem_univ _, ?_⟩
              apply Prod.ext <;> funext s
              · dsimp only [lift]; split_ifs with hs
                · exact congrArg ρ.1 (Fin.ext (Nat.add_sub_of_le hs.1))
                · exact ((hall ⟨s, by omega⟩).1).symm
              · dsimp only [lift]; split_ifs with hs
                · exact congrArg ρ.2 (Fin.ext (Nat.add_sub_of_le hs.1))
                · exact ((hall ⟨s, by omega⟩).2).symm
            simp only [v, if_neg hc, zero_mul]
        have hsum_sv : ∀ f : (Fin N → Fin d) × (Fin N → Fin d) → ℂ,
            ∑ ρ, star (v ρ) * f ρ =
              ∑ c : (Fin len → Fin d) × (Fin len → Fin d), star (w c) * f (lift env₁ c.1, lift env₂ c.2) := by
          intro f
          have h := congrArg star (hsum_v (fun ρ => star (f ρ)))
          simpa only [star_sum, star_mul, star_star, mul_comm] using h
        symm
        calc ∑ x, ∑ i, star (v x) * (η x i * v i)
            = ∑ ρ, star (v ρ) * ∑ μ, η ρ μ * v μ := Finset.sum_congr rfl (fun _ _ => (Finset.mul_sum _ _ _).symm)
          _ = ∑ σ, star (w σ) * ∑ μ, η (lift env₁ σ.1, lift env₂ σ.2) μ * v μ := hsum_sv _
          _ = ∑ σ, star (w σ) * ∑ τ, w τ * η (lift env₁ σ.1, lift env₂ σ.2) (lift env₁ τ.1, lift env₂ τ.2) := by
              refine Finset.sum_congr rfl (fun σ _ => congrArg (star (w σ) * ·) ?_)
              have hcomm : ∑ μ, η (lift env₁ σ.1, lift env₂ σ.2) μ * v μ =
                  ∑ μ, v μ * η (lift env₁ σ.1, lift env₂ σ.2) μ :=
                Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
              rw [hcomm, hsum_v]
          _ = ∑ σ, ∑ τ, star (w σ) * (η (lift env₁ σ.1, lift env₂ σ.2) (lift env₁ τ.1, lift env₂ τ.2) * w τ) := by
              refine Finset.sum_congr rfl (fun σ _ => ?_)
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl (fun τ _ => by ring)
      rw [hexp, Complex.le_def, Complex.re_sum, Complex.im_sum]
      simp only [Complex.zero_re, Complex.zero_im]
      refine ⟨Finset.sum_nonneg (fun env₁ _ => ?_), (Finset.sum_eq_zero (fun env₁ _ => ?_)).symm⟩
      · rw [Complex.re_sum]
        exact Finset.sum_nonneg (fun env₂ _ =>
          (Complex.le_def.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.mp hη.1).2 _)).1)
      · rw [Complex.im_sum]
        exact Finset.sum_eq_zero (fun env₂ _ =>
          (Complex.le_def.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.mp hη.1).2 _)).2.symm)
  · have h1 : Matrix.trace (restrictTwoCopy off hoff η) = twoCopyEval (restrictTwoCopy off hoff η) 1 := by
      simp [twoCopyEval]
    rw [h1, twoCopyEval_restrictTwoCopy]
    have he1 : embedTwoCopySub off hoff (1 : TwoCopyObs d len) = 1 := by
      ext σ τ; simp only [embedTwoCopySub, Matrix.one_apply]
      by_cases hστ : σ = τ
      · subst hστ; rw [if_pos (fun _ _ => ⟨rfl, rfl⟩), if_pos rfl, if_pos rfl]
      · rw [if_neg hστ]
        split_ifs with h1 h2
        · exfalso; apply hστ; apply Prod.ext <;> funext s
          · by_cases hs : s.val < off ∨ off + len ≤ s.val
            · exact (h1 s hs).1
            · have hj := congrFun (congrArg Prod.fst h2) ⟨s.val - off, by omega⟩
              have hidx : (⟨off + (s.val - off), by have := s.isLt; omega⟩ : Fin N) = s :=
                Fin.ext (Nat.add_sub_of_le (by omega))
              simpa [hidx] using hj
          · by_cases hs : s.val < off ∨ off + len ≤ s.val
            · exact (h1 s hs).2
            · have hj := congrFun (congrArg Prod.snd h2) ⟨s.val - off, by omega⟩
              have hidx : (⟨off + (s.val - off), by have := s.isLt; omega⟩ : Fin N) = s :=
                Fin.ext (Nat.add_sub_of_le (by omega))
              simpa [hidx] using hj
        · rfl
        · rfl
    rw [he1]; unfold twoCopyEval; rw [Matrix.mul_one, hη.2]

theorem twoCopyLeftMarginal_restrictTwoCopy {d len N : ℕ} (off : ℕ) (hoff : off + len ≤ N)
    (η : TwoCopyObs d N) :
    twoCopyLeftMarginal (restrictTwoCopy off hoff η) =
      restrictSubinterval off hoff (twoCopyLeftMarginal η) := by
  ext σ₁ τ₁
  have h1 : densityEval (twoCopyLeftMarginal (restrictTwoCopy off hoff η)) (Matrix.single τ₁ σ₁ 1) =
      densityEval (restrictSubinterval off hoff (twoCopyLeftMarginal η)) (Matrix.single τ₁ σ₁ 1) := by
    rw [← twoCopyEval_tensorTwoCopy_one_right, twoCopyEval_restrictTwoCopy,
      embedTwoCopySub_tensorTwoCopy, embedSubinterval_one, twoCopyEval_tensorTwoCopy_one_right,
      densityEval_restrictSubinterval]
  rwa [densityEval_single, densityEval_single] at h1

theorem twoCopyRightMarginal_restrictTwoCopy {d len N : ℕ} (off : ℕ) (hoff : off + len ≤ N)
    (η : TwoCopyObs d N) :
    twoCopyRightMarginal (restrictTwoCopy off hoff η) =
      restrictSubinterval off hoff (twoCopyRightMarginal η) := by
  ext σ₂ τ₂
  have h1 : densityEval (twoCopyRightMarginal (restrictTwoCopy off hoff η)) (Matrix.single τ₂ σ₂ 1) =
      densityEval (restrictSubinterval off hoff (twoCopyRightMarginal η)) (Matrix.single τ₂ σ₂ 1) := by
    rw [← twoCopyEval_tensorTwoCopy_one_left, twoCopyEval_restrictTwoCopy,
      embedTwoCopySub_tensorTwoCopy, embedSubinterval_one, twoCopyEval_tensorTwoCopy_one_left,
      densityEval_restrictSubinterval]
  rwa [densityEval_single, densityEval_single] at h1

theorem stateTensorChoi_embedTwoCopySub {d len N : ℕ} (off : ℕ) (hoff : off + len ≤ N)
    (α : LocalObs d N) (C_ν : ChoiMatrix (Fin N → Fin d) (Fin 2)) (Y : TwoCopyObs d len) :
    stateTensorChoi α C_ν (embedTwoCopySub off hoff Y) =
      stateTensorChoi (restrictSubinterval off hoff α) (restrictChoi off hoff C_ν) Y := by
  let Env := { k : Fin N // k.val < off ∨ off + len ≤ k.val } → Fin d
  let lift (env : Env) (c : Fin len → Fin d) : Fin N → Fin d := fun k =>
    if hk : off ≤ k.val ∧ k.val < off + len then c ⟨k.val - off, by omega⟩
    else env ⟨k, by omega⟩
  let e : (Fin len → Fin d) × Env ≃ (Fin N → Fin d) :=
    { toFun := fun p => lift p.2 p.1
      invFun := fun ρ => (fun j => ρ ⟨off + j.val, by have := j.isLt; omega⟩, fun k => ρ k.val)
      left_inv := fun ⟨c, env⟩ => by
        apply Prod.ext
        · funext j
          have hc : off ≤ off + j.val ∧ off + j.val < off + len :=
            ⟨Nat.le_add_right _ _, Nat.add_lt_add_left j.isLt off⟩
          simp [lift, hc]
        · funext k
          have hnf : ¬ (off ≤ k.val.val ∧ k.val.val < off + len) := by have := k.property; omega
          simp [lift, hnf]
      right_inv := fun ρ => by
        funext k; dsimp only [lift]; split_ifs with hk
        · congr 1; apply Fin.ext; exact Nat.add_sub_of_le hk.1
        · rfl }
  ext a b
  unfold stateTensorChoi
  conv_lhs =>
    rw [← e.sum_comp]; arg 2; ext p₁
    rw [← e.sum_comp]; arg 2; ext q₁
    rw [← e.sum_comp]; arg 2; ext p₂
    rw [← e.sum_comp]
  simp only [Fintype.sum_prod_type]
  have hinner : ∀ σ₁ env₁ τ₁ σ₂ env₂ τ₂,
      ∑ env₁' : Env, ∑ env₂' : Env,
        α (e (τ₁, env₁')) (e (σ₁, env₁)) * C_ν (a, e (σ₂, env₂)) (b, e (τ₂, env₂')) *
          embedTwoCopySub off hoff Y (e (σ₁, env₁), e (σ₂, env₂)) (e (τ₁, env₁'), e (τ₂, env₂')) =
      α (lift env₁ τ₁) (lift env₁ σ₁) * C_ν (a, lift env₂ σ₂) (b, lift env₂ τ₂) * Y (σ₁, σ₂) (τ₁, τ₂) := by
    intro σ₁ env₁ τ₁ σ₂ env₂ τ₂
    rw [Finset.sum_eq_single env₁]
    · rw [Finset.sum_eq_single env₂]
      · have hcond : ∀ s : Fin N, (s.val < off ∨ off + len ≤ s.val) →
            e (σ₁, env₁) s = e (τ₁, env₁) s ∧ e (σ₂, env₂) s = e (τ₂, env₂) s := by
          intro s hs
          have hnf : ¬ (off ≤ s.val ∧ s.val < off + len) := by omega
          simp [e, lift, hnf]
        have hY : embedTwoCopySub off hoff Y (e (σ₁, env₁), e (σ₂, env₂)) (e (τ₁, env₁), e (τ₂, env₂)) =
            Y (σ₁, σ₂) (τ₁, τ₂) := by
          unfold embedTwoCopySub; rw [if_pos hcond]
          congr 1 <;> (apply Prod.ext <;> funext j <;>
            (have hc : off ≤ off + j.val ∧ off + j.val < off + len :=
              ⟨Nat.le_add_right _ _, Nat.add_lt_add_left j.isLt off⟩; simp [e, lift, hc]))
        rw [hY]; rfl
      · intro env₂' _ hne
        have hnot : ¬ ∀ s : Fin N, (s.val < off ∨ off + len ≤ s.val) →
            e (σ₁, env₁) s = e (τ₁, env₁) s ∧ e (σ₂, env₂) s = e (τ₂, env₂') s := by
          intro hall; apply hne; funext k
          have hk := (hall k.val k.property).2
          have hnf : ¬ (off ≤ k.val.val ∧ k.val.val < off + len) := by have := k.property; omega
          simpa [e, lift, hnf] using hk.symm
        simp [embedTwoCopySub, hnot]
      · intro h; exact absurd (Finset.mem_univ env₂) h
    · intro env₁' _ hne
      refine Finset.sum_eq_zero (fun env₂' _ => ?_)
      have hnot : ¬ ∀ s : Fin N, (s.val < off ∨ off + len ≤ s.val) →
          e (σ₁, env₁) s = e (τ₁, env₁') s ∧ e (σ₂, env₂) s = e (τ₂, env₂') s := by
        intro hall; apply hne; funext k
        have hk := (hall k.val k.property).1
        have hnf : ¬ (off ≤ k.val.val ∧ k.val.val < off + len) := by have := k.property; omega
        simpa [e, lift, hnf] using hk.symm
      simp [embedTwoCopySub, hnot]
    · intro h; exact absurd (Finset.mem_univ env₁) h
  refine Finset.sum_congr rfl (fun σ₁ _ => ?_)
  conv_lhs =>
    arg 2; ext env₁
    arg 2; ext τ₁
    rw [Finset.sum_comm]
    arg 2; ext σ₂
    rw [Finset.sum_comm]
    arg 2; ext env₂
    rw [Finset.sum_comm]
    arg 2; ext τ₂
    rw [Finset.sum_comm]
  conv_lhs =>
    arg 2; ext env₁
    arg 2; ext τ₁
    arg 2; ext σ₂
    arg 2; ext env₂
    arg 2; ext τ₂
    rw [Finset.sum_comm]
    rw [hinner σ₁ env₁ τ₁ σ₂ env₂ τ₂]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun τ₁ _ => ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun σ₂ _ => ?_)
  conv_lhs => arg 2; ext env₁; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun τ₂ _ => ?_)
  change ∑ env₁, ∑ env₂, α (lift env₁ τ₁) (lift env₁ σ₁) * C_ν (a, lift env₂ σ₂) (b, lift env₂ τ₂) * Y (σ₁, σ₂) (τ₁, τ₂) =
    (∑ env₁, α (lift env₁ τ₁) (lift env₁ σ₁)) * (∑ env₂, C_ν (a, lift env₂ σ₂) (b, lift env₂ τ₂)) * Y (σ₁, σ₂) (τ₁, τ₂)
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun env₁ _ => ?_)
  rw [Finset.mul_sum, Finset.sum_mul]

theorem stateTensorChoi_hermitian {d len : ℕ}
    {α : LocalObs d len} (hα : α.IsHermitian)
    {C_ν : ChoiMatrix (Fin len → Fin d) (Fin 2)} (hC : C_ν.IsHermitian)
    {Y : TwoCopyObs d len} (hY : Y.IsHermitian) :
    (stateTensorChoi α C_ν Y).IsHermitian := by
  ext a b
  change star (stateTensorChoi α C_ν Y b a) = stateTensorChoi α C_ν Y a b
  simp only [stateTensorChoi, star_sum, star_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun σ₁ _ => Finset.sum_congr rfl (fun τ₁ _ => ?_))
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun σ₂ _ => Finset.sum_congr rfl (fun τ₂ _ => ?_))
  have h1 := congrFun (congrFun hα.eq τ₁) σ₁
  have h2 := congrFun (congrFun hC.eq (a, σ₂)) (b, τ₂)
  have h3 := congrFun (congrFun hY.eq (σ₁, σ₂)) (τ₁, τ₂)
  simp only [Matrix.conjTranspose_apply] at h1 h2 h3
  rw [h1, h2, h3]; ring

theorem stateTensorChoi_expand_applyUCPChoi {d len : ℕ}
    (α : LocalObs d len) (C_ν : ChoiMatrix (Fin len → Fin d) (Fin 2)) (Y : TwoCopyObs d len) (a b : Fin 2) :
    stateTensorChoi α C_ν Y a b =
      ∑ σ₁, ∑ τ₁, ∑ σ₂, ∑ τ₂,
        α τ₁ σ₁ * Y (σ₁, σ₂) (τ₁, τ₂) * applyUCPChoi C_ν (Matrix.single σ₂ τ₂ 1) a b := by
  unfold stateTensorChoi
  refine Finset.sum_congr rfl (fun σ₁ _ => Finset.sum_congr rfl (fun τ₁ _ =>
    Finset.sum_congr rfl (fun σ₂ _ => Finset.sum_congr rfl (fun τ₂ _ => ?_))))
  have hsingle : applyUCPChoi C_ν (Matrix.single σ₂ τ₂ 1) a b = C_ν (a, σ₂) (b, τ₂) := by
    unfold applyUCPChoi
    rw [Finset.sum_eq_single σ₂]
    · rw [Finset.sum_eq_single τ₂]
      · simp
      · intro x _ hx; simp [Matrix.single_apply, hx.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro x _ hx; exact Finset.sum_eq_zero (fun _ _ => by simp [Matrix.single_apply, hx.symm])
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hsingle]; ring

/-! ### Part 2: Scale-independent localization `localTwoWindowZ` for `m ≥ k + r` -/

-- `localEmbedCrossTerm` is defined in `Defs/ExternalInputs.lean`.

/-- Scale-independent local version of `twoWindowZ` on `[- (k+r), k+r]` (length `2*(k+r) + 1`),
depending ONLY on `(k, p, X)` and NOT on `m`. -/
def localTwoWindowZ (d r k : ℕ) (hr : 1 ≤ r) (p : LocalObs d r) (X : TwoCopyObs d (2 * k + 1)) :
    TwoCopyObs d (2 * (k + r) + 1) :=
  let Xe : TwoCopyObs d (2 * (k + r) + 1) := embedTwoCopySub r (by omega) X
  let H_loc : LocalObs d (2 * (k + r) + 1) :=
    ∑ t : Fin (2 * k + r), embedSubinterval (t.val + 1) (by have := t.isLt; omega) p
  let H12_loc : TwoCopyObs d (2 * (k + r) + 1) :=
    tensorTwoCopy H_loc 1 + tensorTwoCopy 1 H_loc
  let D_loc : TwoCopyObs d (2 * (k + r) + 1) :=
    ∑ j : Fin (r - 1),
      (localEmbedCrossTerm hr j false true p + localEmbedCrossTerm hr j true false p -
       localEmbedCrossTerm hr j false false p - localEmbedCrossTerm hr j true true p)
  (H12_loc * Xe - Xe * H12_loc) + D_loc * Xe

theorem localTwoWindowZ_continuous (d r k : ℕ) (hr : 1 ≤ r) (X : TwoCopyObs d (2 * k + 1)) :
    Continuous (fun p : LocalObs d r => localTwoWindowZ d r k hr p X) := by
  have hEmb : ∀ (off : ℕ) (hoff : off + r ≤ 2 * (k + r) + 1),
      Continuous (fun p : LocalObs d r => embedSubinterval off hoff p) := fun off hoff =>
    continuous_pi (fun σ => continuous_pi (fun τ => by
      unfold embedSubinterval; split_ifs
      · exact (continuous_apply _).comp (continuous_apply _)
      · exact continuous_const))
  have hHloc : Continuous (fun p : LocalObs d r =>
      ∑ t : Fin (2 * k + r), embedSubinterval (t.val + 1) (by have := t.isLt; omega : (t.val + 1) + r ≤ 2 * (k + r) + 1) p) :=
    continuous_finset_sum _ (fun t _ => hEmb _ _)
  have hTenL : Continuous (fun A : LocalObs d (2 * (k + r) + 1) => tensorTwoCopy A 1) :=
    continuous_pi (fun σ => continuous_pi (fun τ =>
      (show Continuous (fun A : LocalObs d (2 * (k + r) + 1) => A σ.1 τ.1) from
        (continuous_apply τ.1).comp (continuous_apply σ.1)).mul continuous_const))
  have hTenR : Continuous (fun B : LocalObs d (2 * (k + r) + 1) => tensorTwoCopy 1 B) :=
    continuous_pi (fun σ => continuous_pi (fun τ =>
      continuous_const.mul (show Continuous (fun B : LocalObs d (2 * (k + r) + 1) => B σ.2 τ.2) from
        (continuous_apply τ.2).comp (continuous_apply σ.2))))
  have hH12 : Continuous (fun p : LocalObs d r =>
      tensorTwoCopy (∑ t : Fin (2 * k + r), embedSubinterval (t.val + 1) (by have := t.isLt; omega : (t.val + 1) + r ≤ 2 * (k + r) + 1) p) 1 +
      tensorTwoCopy 1 (∑ t : Fin (2 * k + r), embedSubinterval (t.val + 1) (by have := t.isLt; omega : (t.val + 1) + r ≤ 2 * (k + r) + 1) p)) :=
    (hTenL.comp hHloc).add (hTenR.comp hHloc)
  have hCross : ∀ (j : Fin (r - 1)) (lc rc : Bool),
      Continuous (fun p : LocalObs d r => localEmbedCrossTerm (k := k) hr j lc rc p) := fun j lc rc =>
    continuous_pi (fun σ => continuous_pi (fun τ => by
      unfold localEmbedCrossTerm; dsimp only; split_ifs
      · exact (continuous_apply _).comp (continuous_apply _)
      · exact continuous_const))
  have hD : Continuous (fun p : LocalObs d r =>
      ∑ j : Fin (r - 1),
        (localEmbedCrossTerm (k := k) hr j false true p + localEmbedCrossTerm (k := k) hr j true false p -
         localEmbedCrossTerm (k := k) hr j false false p - localEmbedCrossTerm (k := k) hr j true true p)) :=
    continuous_finset_sum _ (fun j _ => (((hCross j false true).add (hCross j true false)).sub
      (hCross j false false)).sub (hCross j true true))
  unfold localTwoWindowZ
  exact ((hH12.mul continuous_const).sub (continuous_const.mul hH12)).add (hD.mul continuous_const)

private theorem embedTwoCopySub_localEmbedCrossTerm {d r k m : ℕ} (hr : 1 ≤ r)
    (hkr : k + r ≤ m) (j : Fin (r - 1)) (lc rc : Bool) (p : LocalObs d r) :
    embedTwoCopySub (2 * m - (k + r)) (by omega : (2 * m - (k + r)) + (2 * (k + r) + 1) ≤ m + (2 * m + 1) + m)
      (localEmbedCrossTerm (k := k) hr j lc rc p) =
    embedCrossTerm hr (by omega : r ≤ m) j lc rc p := by
  let off := 2 * m - (k + r)
  let N := m + (2 * m + 1) + m
  let M := 2 * (k + r) + 1
  ext σ τ
  dsimp only [embedTwoCopySub, localEmbedCrossTerm, embedCrossTerm]
  have hcond_iff :
      ((∀ s : Fin N, (s.val < off ∨ off + M ≤ s.val) → σ.1 s = τ.1 s ∧ σ.2 s = τ.2 s) ∧
       (∀ s : Fin M,
          ((s.val < k + r - (r - 1) + j.val ∨ k + r - (r - 1) + j.val + r ≤ s.val) →
            σ.1 ⟨off + s.val, by have := s.isLt; omega⟩ = τ.1 ⟨off + s.val, by have := s.isLt; omega⟩ ∧
            σ.2 ⟨off + s.val, by have := s.isLt; omega⟩ = τ.2 ⟨off + s.val, by have := s.isLt; omega⟩) ∧
          ((k + r - (r - 1) + j.val ≤ s.val ∧ s.val < k + r - (r - 1) + j.val + r) →
            if (if s.val < k + r then lc else rc) then
              σ.1 ⟨off + s.val, by have := s.isLt; omega⟩ = τ.1 ⟨off + s.val, by have := s.isLt; omega⟩
            else
              σ.2 ⟨off + s.val, by have := s.isLt; omega⟩ = τ.2 ⟨off + s.val, by have := s.isLt; omega⟩))) ↔
      (∀ s : Fin N,
          ((s.val < 2 * m - (r - 1) + j.val ∨ 2 * m - (r - 1) + j.val + r ≤ s.val) → σ.1 s = τ.1 s ∧ σ.2 s = τ.2 s) ∧
          ((2 * m - (r - 1) + j.val ≤ s.val ∧ s.val < 2 * m - (r - 1) + j.val + r) →
            if (if s.val < 2 * m then lc else rc) then σ.1 s = τ.1 s else σ.2 s = τ.2 s)) := by
    constructor
    · rintro ⟨h1, h2⟩ s
      constructor
      · intro hs
        by_cases hout : s.val < off ∨ off + M ≤ s.val
        · exact h1 s hout
        · have hs' := (h2 ⟨s.val - off, by omega⟩).1 (by dsimp only [off, M] at *; have := j.isLt; omega)
          have hidx : (⟨off + (s.val - off), by have := s.isLt; omega⟩ : Fin N) = s :=
            Fin.ext (Nat.add_sub_of_le (by omega))
          simpa [hidx] using hs'
      · intro hs
        have hin : off ≤ s.val ∧ s.val < off + M := by dsimp only [off, M]; have := j.isLt; omega
        have hs' := (h2 ⟨s.val - off, by omega⟩).2 (by dsimp only [off, M] at *; have := j.isLt; omega)
        have hidx : (⟨off + (s.val - off), by have := s.isLt; omega⟩ : Fin N) = s :=
          Fin.ext (Nat.add_sub_of_le hin.1)
        have hlt_iff : (s.val - off < k + r) ↔ (s.val < 2 * m) := by dsimp only [off]; omega
        simp only [hidx, hlt_iff] at hs'
        exact hs'
    · intro hall
      refine ⟨fun s hs => (hall s).1 (by dsimp only [off, M] at *; have := j.isLt; omega), fun s => ⟨?_, ?_⟩⟩
      · intro hs
        exact (hall ⟨off + s.val, by have := s.isLt; omega⟩).1 (by dsimp only [off, M] at *; have := j.isLt; omega)
      · intro hs
        have hres := (hall ⟨off + s.val, by have := s.isLt; omega⟩).2 (by dsimp only [off, M] at *; have := j.isLt; omega)
        have hlt_iff : (off + s.val < 2 * m) ↔ (s.val < k + r) := by dsimp only [off]; omega
        simpa only [hlt_iff] using hres
  by_cases hA : ∀ s : Fin N, (s.val < off ∨ off + M ≤ s.val) → σ.1 s = τ.1 s ∧ σ.2 s = τ.2 s
  · by_cases hB : ∀ s : Fin M,
        ((s.val < k + r - (r - 1) + j.val ∨ k + r - (r - 1) + j.val + r ≤ s.val) →
          σ.1 ⟨off + s.val, by have := s.isLt; omega⟩ = τ.1 ⟨off + s.val, by have := s.isLt; omega⟩ ∧
          σ.2 ⟨off + s.val, by have := s.isLt; omega⟩ = τ.2 ⟨off + s.val, by have := s.isLt; omega⟩) ∧
        ((k + r - (r - 1) + j.val ≤ s.val ∧ s.val < k + r - (r - 1) + j.val + r) →
          if (if s.val < k + r then lc else rc) then
            σ.1 ⟨off + s.val, by have := s.isLt; omega⟩ = τ.1 ⟨off + s.val, by have := s.isLt; omega⟩
          else
            σ.2 ⟨off + s.val, by have := s.isLt; omega⟩ = τ.2 ⟨off + s.val, by have := s.isLt; omega⟩)
    · rw [if_pos hA, if_pos hB, if_pos (hcond_iff.mp ⟨hA, hB⟩)]
      congr 1 <;> funext i <;>
      · have hlt : (k + r - (r - 1) + j.val + i.val < k + r) ↔ (2 * m - (r - 1) + j.val + i.val < 2 * m) := by
          have := j.isLt; have := i.isLt; omega
        by_cases hif : k + r - (r - 1) + j.val + i.val < k + r
        · simp only [hif, hlt.mp hif, ↓reduceIte]
          cases lc <;> (simp only [↓reduceIte, Bool.false_eq_true]; apply congrArg; apply Fin.ext; dsimp only [off]; have := j.isLt; have := i.isLt; omega)
        · simp only [hif, mt hlt.mpr hif, ↓reduceIte]
          cases rc <;> (simp only [↓reduceIte, Bool.false_eq_true]; apply congrArg; apply Fin.ext; dsimp only [off]; have := j.isLt; have := i.isLt; omega)
    · rw [if_pos hA, if_neg hB, if_neg (fun h => hB (hcond_iff.mpr h).2)]
  · rw [if_neg hA, if_neg (fun h => hA (hcond_iff.mpr h).1)]

private theorem tensorTwoCopy_left_comm_embedTwoCopySub {d len₁ len₂ N : ℕ}
    (off₁ : ℕ) (h₁ : off₁ + len₁ ≤ N) (off₂ : ℕ) (h₂ : off₂ + len₂ ≤ N)
    (hdisj : off₁ + len₁ ≤ off₂ ∨ off₂ + len₂ ≤ off₁)
    (A : LocalObs d len₁) (Y : TwoCopyObs d len₂) :
    tensorTwoCopy (embedSubinterval off₁ h₁ A) 1 * embedTwoCopySub off₂ h₂ Y =
      embedTwoCopySub off₂ h₂ Y * tensorTwoCopy (embedSubinterval off₁ h₁ A) 1 := by
  ext σ τ
  simp only [Matrix.mul_apply, tensorTwoCopy, embedSubinterval, embedTwoCopySub, Matrix.one_apply]
  have hL : ∀ ρ : (Fin N → Fin d) × (Fin N → Fin d),
      ((if ∀ k : Fin N, (k.val < off₁ ∨ off₁ + len₁ ≤ k.val) → σ.1 k = ρ.1 k then
          A (fun j => σ.1 ⟨off₁ + j.val, by omega⟩) (fun j => ρ.1 ⟨off₁ + j.val, by omega⟩)
        else 0) * if σ.2 = ρ.2 then 1 else 0) *
       (if ∀ s : Fin N, (s.val < off₂ ∨ off₂ + len₂ ≤ s.val) → ρ.1 s = τ.1 s ∧ ρ.2 s = τ.2 s then
          Y (fun j => ρ.1 ⟨off₂ + j.val, by omega⟩, fun j => ρ.2 ⟨off₂ + j.val, by omega⟩)
            (fun j => τ.1 ⟨off₂ + j.val, by omega⟩, fun j => τ.2 ⟨off₂ + j.val, by omega⟩)
        else 0) =
      if (ρ.2 = σ.2 ∧
          (∀ k : Fin N, (k.val < off₁ ∨ off₁ + len₁ ≤ k.val) → ρ.1 k = σ.1 k) ∧
          (∀ s : Fin N, (s.val < off₂ ∨ off₂ + len₂ ≤ s.val) → ρ.1 s = τ.1 s ∧ σ.2 s = τ.2 s)) then
        A (fun j => σ.1 ⟨off₁ + j.val, by omega⟩) (fun j => τ.1 ⟨off₁ + j.val, by omega⟩) *
        Y (fun j => σ.1 ⟨off₂ + j.val, by omega⟩, fun j => σ.2 ⟨off₂ + j.val, by omega⟩)
          (fun j => τ.1 ⟨off₂ + j.val, by omega⟩, fun j => τ.2 ⟨off₂ + j.val, by omega⟩)
      else 0 := by
    intro ρ
    by_cases hcond : ρ.2 = σ.2 ∧
        (∀ k : Fin N, (k.val < off₁ ∨ off₁ + len₁ ≤ k.val) → ρ.1 k = σ.1 k) ∧
        (∀ s : Fin N, (s.val < off₂ ∨ off₂ + len₂ ≤ s.val) → ρ.1 s = τ.1 s ∧ σ.2 s = τ.2 s)
    · rcases hcond with ⟨hρ2, h1', h2'⟩
      conv_rhs => rw [if_pos ⟨hρ2, h1', h2'⟩]
      rw [if_pos (fun k hk => (h1' k hk).symm), if_pos hρ2.symm, mul_one,
        if_pos (fun s hs => ⟨(h2' s hs).1, (congrFun hρ2 s).trans (h2' s hs).2⟩)]
      congr 1
      · congr 1; funext j
        exact (h2' ⟨off₁ + j.val, by omega⟩ (by dsimp only; have := j.isLt; rcases hdisj with hd | hd <;> omega)).1
      · congr 1; apply Prod.ext
        · funext j; exact h1' ⟨off₂ + j.val, by omega⟩ (by dsimp only; have := j.isLt; rcases hdisj with hd | hd <;> omega)
        · funext j; rw [hρ2]
    · conv_rhs => rw [if_neg hcond]
      by_cases hA : ∀ k : Fin N, (k.val < off₁ ∨ off₁ + len₁ ≤ k.val) → σ.1 k = ρ.1 k
      · by_cases hB : σ.2 = ρ.2
        · have hC : ¬ ∀ s : Fin N, (s.val < off₂ ∨ off₂ + len₂ ≤ s.val) → ρ.1 s = τ.1 s ∧ ρ.2 s = τ.2 s := by
            intro hc; apply hcond
            exact ⟨hB.symm, fun k hk => (hA k hk).symm, fun s hs => ⟨(hc s hs).1, (congrFun hB s).trans (hc s hs).2⟩⟩
          rw [if_neg hC, mul_zero]
        · rw [if_neg hB, mul_zero, zero_mul]
      · rw [if_neg hA, zero_mul, zero_mul]
  have hR : ∀ ρ : (Fin N → Fin d) × (Fin N → Fin d),
      (if ∀ s : Fin N, (s.val < off₂ ∨ off₂ + len₂ ≤ s.val) → σ.1 s = ρ.1 s ∧ σ.2 s = ρ.2 s then
          Y (fun j => σ.1 ⟨off₂ + j.val, by omega⟩, fun j => σ.2 ⟨off₂ + j.val, by omega⟩)
            (fun j => ρ.1 ⟨off₂ + j.val, by omega⟩, fun j => ρ.2 ⟨off₂ + j.val, by omega⟩)
        else 0) *
      ((if ∀ k : Fin N, (k.val < off₁ ∨ off₁ + len₁ ≤ k.val) → ρ.1 k = τ.1 k then
          A (fun j => ρ.1 ⟨off₁ + j.val, by omega⟩) (fun j => τ.1 ⟨off₁ + j.val, by omega⟩)
        else 0) * if ρ.2 = τ.2 then 1 else 0) =
      if (ρ.2 = τ.2 ∧
          (∀ s : Fin N, (s.val < off₂ ∨ off₂ + len₂ ≤ s.val) → σ.1 s = ρ.1 s ∧ σ.2 s = τ.2 s) ∧
          (∀ k : Fin N, (k.val < off₁ ∨ off₁ + len₁ ≤ k.val) → ρ.1 k = τ.1 k)) then
        A (fun j => σ.1 ⟨off₁ + j.val, by omega⟩) (fun j => τ.1 ⟨off₁ + j.val, by omega⟩) *
        Y (fun j => σ.1 ⟨off₂ + j.val, by omega⟩, fun j => σ.2 ⟨off₂ + j.val, by omega⟩)
          (fun j => τ.1 ⟨off₂ + j.val, by omega⟩, fun j => τ.2 ⟨off₂ + j.val, by omega⟩)
      else 0 := by
    intro ρ
    by_cases hcond : ρ.2 = τ.2 ∧
        (∀ s : Fin N, (s.val < off₂ ∨ off₂ + len₂ ≤ s.val) → σ.1 s = ρ.1 s ∧ σ.2 s = τ.2 s) ∧
        (∀ k : Fin N, (k.val < off₁ ∨ off₁ + len₁ ≤ k.val) → ρ.1 k = τ.1 k)
    · rcases hcond with ⟨hρ2, h2', h1'⟩
      conv_rhs => rw [if_pos ⟨hρ2, h2', h1'⟩]
      rw [if_pos (fun s hs => ⟨(h2' s hs).1, (h2' s hs).2.trans (congrFun hρ2.symm s)⟩),
        if_pos h1', if_pos hρ2, mul_one, mul_comm]
      congr 1
      · congr 1; funext j; exact (h2' ⟨off₁ + j.val, by omega⟩ (by dsimp only; have := j.isLt; rcases hdisj with hd | hd <;> omega)).1.symm
      · congr 1; apply Prod.ext
        · funext j; exact h1' ⟨off₂ + j.val, by omega⟩ (by dsimp only; have := j.isLt; rcases hdisj with hd | hd <;> omega)
        · funext j; rw [hρ2]
    · conv_rhs => rw [if_neg hcond]
      by_cases hA : ∀ s : Fin N, (s.val < off₂ ∨ off₂ + len₂ ≤ s.val) → σ.1 s = ρ.1 s ∧ σ.2 s = ρ.2 s
      · by_cases hB : ∀ k : Fin N, (k.val < off₁ ∨ off₁ + len₁ ≤ k.val) → ρ.1 k = τ.1 k
        · have hC : ρ.2 ≠ τ.2 := by
            intro hρ2; apply hcond
            exact ⟨hρ2, fun s hs => ⟨(hA s hs).1, (hA s hs).2.trans (congrFun hρ2 s)⟩, hB⟩
          rw [if_neg hC, mul_zero, mul_zero]
        · rw [if_neg hB, zero_mul, mul_zero]
      · rw [if_neg hA, zero_mul]
  simp_rw [hL, hR]
  by_cases hbase :
      (∀ s : Fin N, (s.val < off₂ ∨ off₂ + len₂ ≤ s.val) → σ.2 s = τ.2 s) ∧
      (∀ k : Fin N, (k.val < off₁ ∨ off₁ + len₁ ≤ k.val) → (k.val < off₂ ∨ off₂ + len₂ ≤ k.val) → σ.1 k = τ.1 k)
  · let ρL : (Fin N → Fin d) × (Fin N → Fin d) :=
      (fun k => if off₁ ≤ k.val ∧ k.val < off₁ + len₁ then τ.1 k else σ.1 k, σ.2)
    let ρR : (Fin N → Fin d) × (Fin N → Fin d) :=
      (fun k => if off₁ ≤ k.val ∧ k.val < off₁ + len₁ then σ.1 k else τ.1 k, τ.2)
    rw [Finset.sum_eq_single ρL, Finset.sum_eq_single ρR]
    · have h1 : ρL.2 = σ.2 ∧ (∀ k : Fin N, (k.val < off₁ ∨ off₁ + len₁ ≤ k.val) → ρL.1 k = σ.1 k) ∧
          (∀ s : Fin N, (s.val < off₂ ∨ off₂ + len₂ ≤ s.val) → ρL.1 s = τ.1 s ∧ σ.2 s = τ.2 s) := by
        refine ⟨rfl, fun k hk => by dsimp only [ρL]; rw [if_neg (by omega)], fun s hs => ⟨?_, hbase.1 s hs⟩⟩
        dsimp only [ρL]; split_ifs with h
        · rfl
        · exact hbase.2 s (by omega) hs
      have h2 : ρR.2 = τ.2 ∧ (∀ s : Fin N, (s.val < off₂ ∨ off₂ + len₂ ≤ s.val) → σ.1 s = ρR.1 s ∧ σ.2 s = τ.2 s) ∧
          (∀ k : Fin N, (k.val < off₁ ∨ off₁ + len₁ ≤ k.val) → ρR.1 k = τ.1 k) := by
        refine ⟨rfl, fun s hs => ⟨?_, hbase.1 s hs⟩, fun k hk => by dsimp only [ρR]; rw [if_neg (by omega)]⟩
        dsimp only [ρR]; split_ifs with h
        · rfl
        · exact hbase.2 s (by omega) hs
      rw [if_pos h1, if_pos h2]
    · intro ρ _ hne
      rw [if_neg]; rintro ⟨hρ2, h2', h1'⟩; apply hne
      apply Prod.ext
      · funext k; dsimp only [ρR]; split_ifs with h
        · exact (h2' k (by omega)).1.symm
        · exact h1' k (by omega)
      · exact hρ2
    · intro h; exact absurd (Finset.mem_univ ρR) h
    · intro ρ _ hne
      rw [if_neg]; rintro ⟨hρ2, h1', h2'⟩; apply hne
      apply Prod.ext
      · funext k; dsimp only [ρL]; split_ifs with h
        · exact (h2' k (by omega)).1
        · exact h1' k (by omega)
      · exact hρ2
    · intro h; exact absurd (Finset.mem_univ ρL) h
  · rw [Finset.sum_eq_zero, Finset.sum_eq_zero]
    · intro ρ _; rw [if_neg]; rintro ⟨_, h2', h1'⟩; apply hbase
      exact ⟨fun s hs => (h2' s hs).2, fun k hk1 hk2 => (h2' k hk2).1.trans (h1' k hk1)⟩
    · intro ρ _; rw [if_neg]; rintro ⟨_, h1', h2'⟩; apply hbase
      exact ⟨fun s hs => (h2' s hs).2, fun k hk1 hk2 => (h1' k hk1).symm.trans (h2' k hk2).1⟩

private theorem tensorTwoCopy_right_comm_embedTwoCopySub {d len₁ len₂ N : ℕ}
    (off₁ : ℕ) (h₁ : off₁ + len₁ ≤ N) (off₂ : ℕ) (h₂ : off₂ + len₂ ≤ N)
    (hdisj : off₁ + len₁ ≤ off₂ ∨ off₂ + len₂ ≤ off₁)
    (B : LocalObs d len₁) (Y : TwoCopyObs d len₂) :
    tensorTwoCopy 1 (embedSubinterval off₁ h₁ B) * embedTwoCopySub off₂ h₂ Y =
      embedTwoCopySub off₂ h₂ Y * tensorTwoCopy 1 (embedSubinterval off₁ h₁ B) := by
  let swap : ((Fin N → Fin d) × (Fin N → Fin d)) ≃ ((Fin N → Fin d) × (Fin N → Fin d)) := Equiv.prodComm _ _
  let swapL : ((Fin len₂ → Fin d) × (Fin len₂ → Fin d)) ≃ ((Fin len₂ → Fin d) × (Fin len₂ → Fin d)) := Equiv.prodComm _ _
  let Ys : TwoCopyObs d len₂ := Matrix.reindex swapL swapL Y
  have h1 := tensorTwoCopy_left_comm_embedTwoCopySub off₁ h₁ off₂ h₂ hdisj B Ys
  have hre : ∀ A C : TwoCopyObs d N, Matrix.reindex swap swap (A * C) =
      Matrix.reindex swap swap A * Matrix.reindex swap swap C :=
    fun A C => by simp only [Matrix.reindex_apply]; exact (Matrix.submatrix_mul_equiv A C swap.symm swap.symm swap.symm).symm
  have h2 := congrArg (Matrix.reindex swap swap) h1
  rw [hre, hre] at h2
  have hT : Matrix.reindex swap swap (tensorTwoCopy (embedSubinterval off₁ h₁ B) 1) =
      tensorTwoCopy 1 (embedSubinterval off₁ h₁ B) := by
    ext ⟨σ₁, σ₂⟩ ⟨τ₁, τ₂⟩
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, swap, Equiv.prodComm_symm,
      Equiv.prodComm_apply, Prod.swap_prod_mk, tensorTwoCopy, Matrix.one_apply, mul_comm]
    rfl
  have hE : Matrix.reindex swap swap (embedTwoCopySub off₂ h₂ Ys) = embedTwoCopySub off₂ h₂ Y := by
    ext ⟨σ₁, σ₂⟩ ⟨τ₁, τ₂⟩
    dsimp only [Matrix.reindex_apply, Matrix.submatrix_apply, swap, swapL, Equiv.prodComm_symm,
      Equiv.prodComm_apply, Prod.swap_prod_mk, embedTwoCopySub, Ys]
    have hiff : (∀ s : Fin N, (s.val < off₂ ∨ off₂ + len₂ ≤ s.val) → σ₂ s = τ₂ s ∧ σ₁ s = τ₁ s) ↔
        (∀ s : Fin N, (s.val < off₂ ∨ off₂ + len₂ ≤ s.val) → σ₁ s = τ₁ s ∧ σ₂ s = τ₂ s) :=
      forall_congr' (fun _ => imp_congr_right (fun _ => and_comm))
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd (hiff.mp h1) h2
    · exact absurd (hiff.mpr h2) h1
    · rfl
  rwa [hT, hE] at h2

/-- **Localization theorem for `twoWindowZ`:** for every `m ≥ k + r`, `twoWindowZ d r k m ... p X`
is the exact subinterval lift of `localTwoWindowZ d r k hr p X` from `[- (k+r), k+r]` into `[-2m, 2m]`! -/
theorem twoWindowZ_eq_embedTwoCopySub_local {d r k m : ℕ} (hr : 1 ≤ r) (hkr : k + r ≤ m)
    (p : LocalObs d r) (X : TwoCopyObs d (2 * k + 1)) :
    twoWindowZ d r k m hr (by omega : r ≤ m) (by omega : k ≤ m) p X =
      embedTwoCopySub (2 * m - (k + r))
        (by omega : (2 * m - (k + r)) + (2 * (k + r) + 1) ≤ m + (2 * m + 1) + m)
        (localTwoWindowZ d r k hr p X) := by
  let off := 2 * m - (k + r)
  have hoff : off + (2 * (k + r) + 1) ≤ m + (2 * m + 1) + m := by dsimp only [off]; omega
  let Xe_loc : TwoCopyObs d (2 * (k + r) + 1) := embedTwoCopySub r (by omega) X
  have hXe : embedTwoWindow (by omega : k ≤ m) X = embedTwoCopySub off hoff Xe_loc := by
    rw [embedTwoWindow_eq_embedTwoCopySub, embedTwoCopySub_comp]
    exact embedTwoCopySub_congr (by dsimp only [off]; omega) _ _ X
  have hD : twoWindowCrossDiff d r m hr (by omega : r ≤ m) p =
      embedTwoCopySub off hoff (∑ j : Fin (r - 1),
        (localEmbedCrossTerm (k := k) hr j false true p + localEmbedCrossTerm (k := k) hr j true false p -
         localEmbedCrossTerm (k := k) hr j false false p - localEmbedCrossTerm (k := k) hr j true true p)) := by
    unfold twoWindowCrossDiff
    rw [embedTwoCopySub_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [embedTwoCopySub_sub, embedTwoCopySub_sub, embedTwoCopySub_add,
      embedTwoCopySub_localEmbedCrossTerm hr hkr j false true p,
      embedTwoCopySub_localEmbedCrossTerm hr hkr j true false p,
      embedTwoCopySub_localEmbedCrossTerm hr hkr j false false p,
      embedTwoCopySub_localEmbedCrossTerm hr hkr j true true p]
  have hH12_eq : twoWindowSumHam d r m hr (by omega : r ≤ m) p =
      tensorTwoCopy (meetingHamOnI d r m hr (by omega) p) 1 +
      tensorTwoCopy 1 (meetingHamOnI d r m hr (by omega) p) := by
    ext σ τ; simp [twoWindowSumHam, tensorTwoCopy, Matrix.one_apply]
  have hcomm_eq :
      (twoWindowSumHam d r m hr (by omega) p * embedTwoWindow (by omega : k ≤ m) X -
       embedTwoWindow (by omega : k ≤ m) X * twoWindowSumHam d r m hr (by omega) p) =
      embedTwoCopySub off hoff
        ((tensorTwoCopy (∑ t : Fin (2 * k + r), embedSubinterval (t.val + 1) (by have := t.isLt; omega) p) 1 +
          tensorTwoCopy 1 (∑ t : Fin (2 * k + r), embedSubinterval (t.val + 1) (by have := t.isLt; omega) p)) * Xe_loc -
         Xe_loc *
         (tensorTwoCopy (∑ t : Fin (2 * k + r), embedSubinterval (t.val + 1) (by have := t.isLt; omega) p) 1 +
          tensorTwoCopy 1 (∑ t : Fin (2 * k + r), embedSubinterval (t.val + 1) (by have := t.isLt; omega) p))) := by
    rw [embedTwoCopySub_sub, embedTwoCopySub_mul, embedTwoCopySub_mul, ← hXe,
      embedTwoCopySub_add, embedTwoCopySub_tensorTwoCopy, embedTwoCopySub_tensorTwoCopy]
    simp only [embedSubinterval_one, embedSubinterval_sum]
    rw [hH12_eq]
    have hsplit : ∀ (H_big H_small : LocalObs d (m + (2 * m + 1) + m)),
        (tensorTwoCopy H_big 1 * embedTwoWindow (by omega : k ≤ m) X -
          embedTwoWindow (by omega : k ≤ m) X * tensorTwoCopy H_big 1 =
         tensorTwoCopy H_small 1 * embedTwoWindow (by omega : k ≤ m) X -
          embedTwoWindow (by omega : k ≤ m) X * tensorTwoCopy H_small 1) →
        (tensorTwoCopy 1 H_big * embedTwoWindow (by omega : k ≤ m) X -
          embedTwoWindow (by omega : k ≤ m) X * tensorTwoCopy 1 H_big =
         tensorTwoCopy 1 H_small * embedTwoWindow (by omega : k ≤ m) X -
          embedTwoWindow (by omega : k ≤ m) X * tensorTwoCopy 1 H_small) →
        ((tensorTwoCopy H_big 1 + tensorTwoCopy 1 H_big) * embedTwoWindow (by omega : k ≤ m) X -
          embedTwoWindow (by omega : k ≤ m) X * (tensorTwoCopy H_big 1 + tensorTwoCopy 1 H_big) =
         (tensorTwoCopy H_small 1 + tensorTwoCopy 1 H_small) * embedTwoWindow (by omega : k ≤ m) X -
          embedTwoWindow (by omega : k ≤ m) X * (tensorTwoCopy H_small 1 + tensorTwoCopy 1 H_small)) := by
      intro H_big H_small h1 h2
      calc (tensorTwoCopy H_big 1 + tensorTwoCopy 1 H_big) * embedTwoWindow (by omega : k ≤ m) X -
            embedTwoWindow (by omega : k ≤ m) X * (tensorTwoCopy H_big 1 + tensorTwoCopy 1 H_big)
          = (tensorTwoCopy H_big 1 * embedTwoWindow (by omega : k ≤ m) X -
              embedTwoWindow (by omega : k ≤ m) X * tensorTwoCopy H_big 1) +
            (tensorTwoCopy 1 H_big * embedTwoWindow (by omega : k ≤ m) X -
              embedTwoWindow (by omega : k ≤ m) X * tensorTwoCopy 1 H_big) := by
              rw [Matrix.add_mul, Matrix.mul_add]; abel
        _ = (tensorTwoCopy H_small 1 * embedTwoWindow (by omega : k ≤ m) X -
              embedTwoWindow (by omega : k ≤ m) X * tensorTwoCopy H_small 1) +
            (tensorTwoCopy 1 H_small * embedTwoWindow (by omega : k ≤ m) X -
              embedTwoWindow (by omega : k ≤ m) X * tensorTwoCopy 1 H_small) := by rw [h1, h2]
        _ = _ := by rw [Matrix.add_mul, Matrix.mul_add]; abel
    let S_hit : Finset (Fin (2 * m + r)) :=
      Finset.univ.filter (fun j => m - k ≤ j.val ∧ j.val < m - k + (2 * k + r))
    have hH_small_eq :
        ∑ t : Fin (2 * k + r), embedSubinterval off hoff
          (embedSubinterval (t.val + 1) (by have := t.isLt; omega) p) =
        ∑ j ∈ S_hit, embedSubinterval (m - (r - 1) + j.val) (commOnI_bound hr (by omega) j) p := by
      refine Finset.sum_bij (fun (t : Fin (2 * k + r)) _ =>
        (⟨m - k + t.val, by have := t.isLt; omega⟩ : Fin (2 * m + r))) ?_ ?_ ?_ ?_
      · intro t _; simp only [S_hit, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨Nat.le_add_right _ _, Nat.add_lt_add_left t.isLt _⟩
      · intro t₁ _ t₂ _ heq
        have hv := congrArg Fin.val heq; dsimp only at hv; apply Fin.ext; omega
      · intro j hj
        simp only [S_hit, Finset.mem_filter, Finset.mem_univ, true_and] at hj
        refine ⟨⟨j.val - (m - k), by omega⟩, Finset.mem_univ _, ?_⟩
        apply Fin.ext; dsimp only; omega
      · intro t _
        rw [embedSubinterval_comp]
        exact embedSubinterval_congr (by dsimp only [off]; omega) _ _ p
    have htenL_sum : ∀ (S : Finset (Fin (2 * m + r))) (f : Fin (2 * m + r) → LocalObs d (m + (2 * m + 1) + m)),
        tensorTwoCopy (∑ j ∈ S, f j) 1 = ∑ j ∈ S, tensorTwoCopy (f j) 1 := by
      intro S f; ext σ τ; simp only [tensorTwoCopy, Matrix.sum_apply, Finset.sum_mul]
    have htenR_sum : ∀ (S : Finset (Fin (2 * m + r))) (f : Fin (2 * m + r) → LocalObs d (m + (2 * m + 1) + m)),
        tensorTwoCopy 1 (∑ j ∈ S, f j) = ∑ j ∈ S, tensorTwoCopy 1 (f j) := by
      intro S f; ext σ τ; simp only [tensorTwoCopy, Matrix.sum_apply, Finset.mul_sum]
    rw [hH_small_eq]
    apply hsplit
    · unfold meetingHamOnI
      rw [htenL_sum, htenL_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum,
        ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      symm
      refine Finset.sum_subset (Finset.subset_univ S_hit) (fun j _ hj => ?_)
      simp only [S_hit, Finset.mem_filter, Finset.mem_univ, true_and, not_and_or, not_le, not_lt] at hj
      have hdisj : (m - (r - 1) + j.val) + r ≤ 2 * m - k ∨ (2 * m - k) + (2 * k + 1) ≤ m - (r - 1) + j.val := by
        rcases hj with h | h
        · left; omega
        · right; omega
      rw [embedTwoWindow_eq_embedTwoCopySub, tensorTwoCopy_left_comm_embedTwoCopySub _ _ _ _ hdisj, sub_self]
    · unfold meetingHamOnI
      rw [htenR_sum, htenR_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum,
        ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      symm
      refine Finset.sum_subset (Finset.subset_univ S_hit) (fun j _ hj => ?_)
      simp only [S_hit, Finset.mem_filter, Finset.mem_univ, true_and, not_and_or, not_le, not_lt] at hj
      have hdisj : (m - (r - 1) + j.val) + r ≤ 2 * m - k ∨ (2 * m - k) + (2 * k + 1) ≤ m - (r - 1) + j.val := by
        rcases hj with h | h
        · left; omega
        · right; omega
      rw [embedTwoWindow_eq_embedTwoCopySub, tensorTwoCopy_right_comm_embedTwoCopySub _ _ _ _ hdisj, sub_self]
  unfold twoWindowZ localTwoWindowZ
  rw [embedTwoCopySub_add, ← hcomm_eq, embedTwoCopySub_mul, ← hD, ← hXe]

/-! ### Part 3: Two-copy weak-* diagonal compactness & product-state limit -/

private theorem twoCopyDensity_entry_norm_le_one {d len : ℕ} {η : TwoCopyObs d len}
    (hη : IsTwoCopyDensityMatrix η) (σ τ : (Fin len → Fin d) × (Fin len → Fin d)) :
    ‖η σ τ‖ ≤ 1 := by
  have hdiag_nn : ∀ r, 0 ≤ (η r r).re ∧ (η r r).im = 0 := by
    intro r
    have hpsd := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hη.1).2 (Pi.single r (1 : ℂ))
    have hdot : star (Pi.single r (1 : ℂ)) ⬝ᵥ (η *ᵥ Pi.single r 1) = η r r := by
      simp [dotProduct, Matrix.mulVec, Pi.single_apply]
    rw [hdot, Complex.le_def] at hpsd
    exact ⟨hpsd.1, hpsd.2.symm⟩
  have hdiag_le1 : ∀ r, (η r r).re ≤ 1 := by
    intro r
    have htr := congrArg Complex.re hη.2
    unfold Matrix.trace Matrix.diag at htr
    rw [Complex.re_sum, Complex.one_re] at htr
    have hle := Finset.single_le_sum (fun x _ => (hdiag_nn x).1) (Finset.mem_univ r)
    linarith
  have hcs : ‖η σ τ‖ ^ 2 ≤ (η σ σ).re * (η τ τ).re := by
    by_cases hστ : σ = τ
    · subst hστ
      have hre : ‖η σ σ‖ = (η σ σ).re := by
        rw [Complex.norm_def, Complex.normSq_apply, (hdiag_nn σ).2, mul_zero, add_zero, ← sq,
          Real.sqrt_sq (hdiag_nn σ).1]
      rw [hre, sq]
    · by_cases hzero : η σ τ = 0
      · rw [hzero, norm_zero, sq, zero_mul]
        exact mul_nonneg (hdiag_nn σ).1 (hdiag_nn τ).1
      · let θ : ℂ := star (η σ τ) / ((‖η σ τ‖ : ℝ) : ℂ)
        have hθ_norm : ‖θ‖ = 1 := by
          dsimp only [θ]
          rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (norm_pos_iff.mpr hzero),
            Complex.star_def, RCLike.norm_conj]
          exact div_self (ne_of_gt (norm_pos_iff.mpr hzero))
        have hθ_mul : η σ τ * θ = ((‖η σ τ‖ : ℝ) : ℂ) := by
          dsimp only [θ]
          rw [mul_div_assoc', Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow,
            ← Complex.ofReal_div, sq, mul_div_cancel_right₀ _ (ne_of_gt (norm_pos_iff.mpr hzero))]
        have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * (η σ σ).re - 2 * t * ‖η σ τ‖ + (η τ τ).re := by
          intro t
          let w := (t : ℂ) • Pi.single σ (1 : ℂ) - θ • Pi.single τ (1 : ℂ)
          have hre := (Complex.le_def.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.mp hη.1).2 w)).1
          have hητσ : η τ σ = star (η σ τ) := by
            have hE := congrFun (congrFun hη.1.isHermitian.eq σ) τ
            simp only [Matrix.conjTranspose_apply] at hE
            simpa using congrArg star hE
          have hdot : star w ⬝ᵥ (η *ᵥ w) =
              ((t ^ 2 : ℝ) : ℂ) * η σ σ - ((2 * t * ‖η σ τ‖ : ℝ) : ℂ) + η τ τ := by
            dsimp only [w]
            simp only [Matrix.mulVec_sub, Matrix.mulVec_smul, star_sub, star_smul,
              sub_dotProduct, smul_dotProduct, dotProduct_sub, dotProduct_smul, smul_eq_mul,
              Complex.star_def, Complex.conj_ofReal]
            have hpp : star (Pi.single σ (1 : ℂ)) ⬝ᵥ (η *ᵥ Pi.single σ 1) = η σ σ := by
              simp [dotProduct, Matrix.mulVec, Pi.single_apply]
            have hqq : star (Pi.single τ (1 : ℂ)) ⬝ᵥ (η *ᵥ Pi.single τ 1) = η τ τ := by
              simp [dotProduct, Matrix.mulVec, Pi.single_apply]
            have hpq' : star (Pi.single σ (1 : ℂ)) ⬝ᵥ (η *ᵥ Pi.single τ 1) = η σ τ := by
              simp [dotProduct, Matrix.mulVec, Pi.single_apply]
            have hqp' : star (Pi.single τ (1 : ℂ)) ⬝ᵥ (η *ᵥ Pi.single σ 1) = η τ σ := by
              simp [dotProduct, Matrix.mulVec, Pi.single_apply]
            have hstar_θ : (starRingEnd ℂ) θ * η τ σ = ((‖η σ τ‖ : ℝ) : ℂ) := by
              have h := congrArg star hθ_mul
              rw [star_mul, Complex.star_def, Complex.conj_ofReal] at h
              rw [hητσ, Complex.star_def]
              simpa [Complex.star_def, mul_comm] using h
            have hθ2 : (starRingEnd ℂ) θ * θ = 1 := by
              rw [Complex.conj_mul', ← Complex.ofReal_pow, hθ_norm]; simp
            rw [hpp, hqq, hpq', hqp']
            calc (t : ℂ) * ((t : ℂ) * η σ σ - (starRingEnd ℂ) θ * η τ σ) -
                  θ * ((t : ℂ) * η σ τ - (starRingEnd ℂ) θ * η τ τ)
                = ((t : ℂ) ^ 2) * η σ σ - (t : ℂ) * ((starRingEnd ℂ) θ * η τ σ) -
                  (t : ℂ) * (η σ τ * θ) + ((starRingEnd ℂ) θ * θ) * η τ τ := by ring
              _ = ((t ^ 2 : ℝ) : ℂ) * η σ σ - ((2 * t * ‖η σ τ‖ : ℝ) : ℂ) + η τ τ := by
                  rw [hstar_θ, hθ_mul, hθ2]; push_cast; ring
          rw [hdot] at hre
          simp only [Complex.zero_re, Complex.add_re, Complex.sub_re, Complex.mul_re,
            Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hre
          linarith
        by_cases hp0 : (η σ σ).re = 0
        · have h2 := hquad ((η τ τ).re / (2 * ‖η σ τ‖) + 1)
          rw [hp0, mul_zero, zero_sub] at h2
          have hpos : 0 < 2 * ‖η σ τ‖ := by linarith [norm_pos_iff.mpr hzero]
          have hcancel : 2 * ((η τ τ).re / (2 * ‖η σ τ‖) + 1) * ‖η σ τ‖ = (η τ τ).re + 2 * ‖η σ τ‖ := by
            field_simp [ne_of_gt hpos]
          linarith
        · have hp_pos : 0 < (η σ σ).re := lt_of_le_of_ne (hdiag_nn σ).1 (Ne.symm hp0)
          have hmin := hquad (‖η σ τ‖ / (η σ σ).re)
          have hsimp : (‖η σ τ‖ / (η σ σ).re) ^ 2 * (η σ σ).re -
              2 * (‖η σ τ‖ / (η σ σ).re) * ‖η σ τ‖ + (η τ τ).re =
              ((η σ σ).re * (η τ τ).re - ‖η σ τ‖ ^ 2) / (η σ σ).re := by
            field_simp [ne_of_gt hp_pos]; ring
          rw [hsimp, div_nonneg_iff] at hmin
          rcases hmin with ⟨hnum, _⟩ | ⟨_, hden⟩ <;> linarith
  have hmul : (η σ σ).re * (η τ τ).re ≤ 1 := by
    calc (η σ σ).re * (η τ τ).re ≤ 1 * 1 :=
          mul_le_mul (hdiag_le1 σ) (hdiag_le1 τ) (hdiag_nn τ).1 zero_le_one
      _ = 1 := one_mul 1
  nlinarith [norm_nonneg (η σ τ)]

private theorem isCompact_twoCopyDensity_fun (d len : ℕ) :
    IsCompact { η : ((Fin len → Fin d) × (Fin len → Fin d)) →
                    ((Fin len → Fin d) × (Fin len → Fin d)) → ℂ |
                IsTwoCopyDensityMatrix (Matrix.of η) } := by
  have hsub : { η : ((Fin len → Fin d) × (Fin len → Fin d)) →
                    ((Fin len → Fin d) × (Fin len → Fin d)) → ℂ |
                IsTwoCopyDensityMatrix (Matrix.of η) } ⊆
      Metric.closedBall 0 1 := by
    intro η hη
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro σ
    rw [pi_norm_le_iff_of_nonneg zero_le_one]
    intro τ
    exact twoCopyDensity_entry_norm_le_one hη σ τ
  have hclosed : IsClosed { η : ((Fin len → Fin d) × (Fin len → Fin d)) →
                    ((Fin len → Fin d) × (Fin len → Fin d)) → ℂ |
                IsTwoCopyDensityMatrix (Matrix.of η) } := by
    have h1 : IsClosed { η : ((Fin len → Fin d) × (Fin len → Fin d)) →
                    ((Fin len → Fin d) × (Fin len → Fin d)) → ℂ |
                (Matrix.of η).PosSemidef } := by
      have heq : { η : ((Fin len → Fin d) × (Fin len → Fin d)) →
                    ((Fin len → Fin d) × (Fin len → Fin d)) → ℂ |
                (Matrix.of η).PosSemidef } =
          (⋂ p, ⋂ q, { η | star (η q p) = η p q }) ∩
          (⋂ w : ((Fin len → Fin d) × (Fin len → Fin d)) → ℂ,
            { η | 0 ≤ (star w ⬝ᵥ ((Matrix.of η) *ᵥ w)).re ∧ (star w ⬝ᵥ ((Matrix.of η) *ᵥ w)).im = 0 }) := by
        ext η
        simp only [Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter,
          Matrix.posSemidef_iff_dotProduct_mulVec, Complex.le_def, Complex.zero_re, Complex.zero_im]
        constructor
        · rintro ⟨hH, hpos⟩
          refine ⟨fun p q => ?_, fun w => ⟨(hpos w).1, (hpos w).2.symm⟩⟩
          simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hH.eq p) q
        · rintro ⟨hH, hpos⟩
          refine ⟨?_, fun w => ⟨(hpos w).1, (hpos w).2.symm⟩⟩
          ext p q; simpa [Matrix.conjTranspose_apply] using hH p q
      rw [heq]
      refine IsClosed.inter
        (isClosed_iInter (fun p => isClosed_iInter (fun q =>
          isClosed_eq (continuous_star.comp ((continuous_apply p).comp (continuous_apply q)))
            ((continuous_apply q).comp (continuous_apply p)))))
        (isClosed_iInter (fun w => ?_))
      have hcont : Continuous (fun η : ((Fin len → Fin d) × (Fin len → Fin d)) →
            ((Fin len → Fin d) × (Fin len → Fin d)) → ℂ => star w ⬝ᵥ ((Matrix.of η) *ᵥ w)) := by
        simp only [dotProduct, Matrix.mulVec, Matrix.of_apply]
        exact continuous_finset_sum _ (fun p _ => continuous_const.mul
          (continuous_finset_sum _ (fun q _ =>
            (show Continuous (fun η : ((Fin len → Fin d) × (Fin len → Fin d)) →
                  ((Fin len → Fin d) × (Fin len → Fin d)) → ℂ => η p q) from
              (continuous_apply q).comp (continuous_apply p)).mul continuous_const)))
      exact (isClosed_le continuous_const (Complex.continuous_re.comp hcont)).inter
        (isClosed_eq (Complex.continuous_im.comp hcont) continuous_const)
    have h2 : IsClosed { η : ((Fin len → Fin d) × (Fin len → Fin d)) →
                    ((Fin len → Fin d) × (Fin len → Fin d)) → ℂ |
                Matrix.trace (Matrix.of η) = 1 } :=
      isClosed_eq (continuous_finset_sum _ (fun p _ => (continuous_apply p).comp (continuous_apply p)))
        continuous_const
    exact h1.inter h2
  exact (isCompact_closedBall _ 1).of_isClosed_subset hclosed hsub

private noncomputable def diagonalBuildTwoCopy {α : ℕ → Type*} [∀ K, MetricSpace (α K)]
    (S : ∀ K, Set (α K)) (hcomp : ∀ K, IsCompact (S K))
    (x : ∀ K, ℕ → α K) (hmem : ∀ K n, x K n ∈ S K) :
    (K : ℕ) → { p : (ℕ → ℕ) × α K // StrictMono p.1 ∧ Tendsto (fun n => x K (p.1 n)) atTop (nhds p.2) }
  | 0 =>
    let h := (hcomp 0).tendsto_subseq (fun n => hmem 0 n)
    ⟨(Classical.choose (Classical.choose_spec h).2, Classical.choose h),
      (Classical.choose_spec (Classical.choose_spec h).2).1,
      (Classical.choose_spec (Classical.choose_spec h).2).2⟩
  | K + 1 =>
    let prev := diagonalBuildTwoCopy S hcomp x hmem K
    let h := (hcomp (K + 1)).tendsto_subseq (fun n => hmem (K + 1) (prev.val.1 n))
    ⟨(prev.val.1 ∘ Classical.choose (Classical.choose_spec h).2, Classical.choose h),
      prev.property.1.comp (Classical.choose_spec (Classical.choose_spec h).2).1,
      (Classical.choose_spec (Classical.choose_spec h).2).2⟩

private theorem diagonal_subseq_compact_twoCopy {α : ℕ → Type*} [∀ K, MetricSpace (α K)]
    (S : ∀ K, Set (α K)) (hcomp : ∀ K, IsCompact (S K))
    (x : ∀ K, ℕ → α K) (hmem : ∀ K n, x K n ∈ S K) :
    ∃ (φ : ℕ → ℕ) (L : ∀ K, α K),
      StrictMono φ ∧ ∀ K, Tendsto (fun n => x K (φ n)) atTop (nhds (L K)) := by
  let build := diagonalBuildTwoCopy S hcomp x hmem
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
  obtain ⟨g, hg, heq⟩ := hfactor K (n - K)
  have hkn : K + (n - K) = n := Nat.add_sub_of_le (le_trans (le_max_left _ _) hn)
  have hφn : φ n = (build K).val.1 (g n) := by
    dsimp only [φ]
    have h1 := congrArg (fun k => (build k).val.1 n) hkn.symm
    rw [h1, heq]; rfl
  rw [hφn]
  exact hN₀ (g n) (le_trans (le_trans (le_max_right _ _) hn) (hg.id_le n))

/-- **Two-Copy Diagonal Compactness & Exact Product Factorization (Pure Mathlib, 0 external inputs):**
Given `pSeq k → spec.p`, `mSeq k → ∞`, and `ηSeq k` satisfying `AdmissibleEta ... (pSeq k) (ηSeq k)`:
if `ω` is the unique ground state of `spec` AND `IsPureLineState ω`, then there exists a strictly
increasing subsequence `φ : ℕ → ℕ` such that for EVERY `K : ℕ`, the centered restriction
`restrictTwoCopy (2 * mSeq (φ k) - K) _ (ηSeq (φ k))` converges to the EXACT product density matrix
`tensorTwoCopy (stateDensityMatrix ω (-K) (2*K + 1)) (stateDensityMatrix ω (-K) (2*K + 1))`! -/
theorem twoCopy_diagonal_compactness (spec : SpinChainSpec)
    (ω : InfiniteLineState spec.d) (hω : IsGroundState spec ω)
    (huniq : HasUniqueGroundState spec) (hpure : IsPureLineState ω)
    (mSeq : ℕ → ℕ) (hm_ge : ∀ k, spec.r ≤ mSeq k) (hm_top : Tendsto mSeq atTop atTop)
    (pSeq : ℕ → LocalObs spec.d spec.r) (hp_lim : Tendsto pSeq atTop (nhds spec.p))
    (ηSeq : ∀ k, TwoCopyObs spec.d (mSeq k + (2 * mSeq k + 1) + mSeq k))
    (hη_adm : ∀ k, AdmissibleEta spec.d spec.r (mSeq k) spec.hr (hm_ge k) (pSeq k) (ηSeq k)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ K : ℕ,
        Tendsto (fun k =>
          if h : K ≤ mSeq (φ k) then
            restrictTwoCopy (2 * mSeq (φ k) - K) (by omega) (ηSeq (φ k))
          else 0) atTop
          (nhds (tensorTwoCopy (stateDensityMatrix ω (-(K : ℤ)) (2 * K + 1))
                               (stateDensityMatrix ω (-(K : ℤ)) (2 * K + 1)))) := by
  have hd0 : 0 < spec.d := Nat.lt_of_lt_of_le (Nat.succ_pos 1) spec.hd
  let dummy (K : ℕ) : TwoCopyObs spec.d (2 * K + 1) :=
    let z : (Fin (2 * K + 1) → Fin spec.d) × (Fin (2 * K + 1) → Fin spec.d) :=
      (fun _ => ⟨0, hd0⟩, fun _ => ⟨0, hd0⟩)
    fun σ τ => if σ = z ∧ τ = z then 1 else 0
  have hdummy_dens : ∀ K, IsTwoCopyDensityMatrix (dummy K) := by
    intro K
    let z : (Fin (2 * K + 1) → Fin spec.d) × (Fin (2 * K + 1) → Fin spec.d) :=
      (fun _ => ⟨0, hd0⟩, fun _ => ⟨0, hd0⟩)
    constructor
    · rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨?_, fun v => ?_⟩
      · ext σ τ; change star (dummy K τ σ) = dummy K σ τ; dsimp only [dummy]
        split_ifs with h1 h2 h2
        · simp
        · exact absurd ⟨h1.2, h1.1⟩ h2
        · exact absurd ⟨h2.2, h2.1⟩ h1
        · simp
      · have hq : star v ⬝ᵥ (dummy K *ᵥ v) = ((‖v z‖ ^ 2 : ℝ) : ℂ) := by
          simp only [dotProduct, Matrix.mulVec, dummy, Pi.star_apply]
          rw [Finset.sum_eq_single z]
          · rw [Finset.sum_eq_single z]
            · simp [z, Complex.conj_mul', Complex.ofReal_pow]
            · intro τ _ hτ; simp [z, hτ]
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro σ _ hσ
            have h0 : ∑ τ, (if σ = z ∧ τ = z then (1 : ℂ) else 0) * v τ = 0 :=
              Finset.sum_eq_zero (fun _ _ => by simp [hσ])
            rw [h0, mul_zero]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hq, Complex.le_def]; simp only [Complex.zero_re, Complex.zero_im, Complex.ofReal_re, Complex.ofReal_im]
        exact ⟨sq_nonneg _, trivial⟩
    · unfold Matrix.trace Matrix.diag dummy
      rw [Finset.sum_eq_single z]
      · simp [z]
      · intro σ _ hσ; simp [z, hσ]
      · intro h; exact absurd (Finset.mem_univ _) h
  let R_seq : ∀ K : ℕ, ℕ → TwoCopyObs spec.d (2 * K + 1) := fun K k =>
    if h : K ≤ mSeq k then restrictTwoCopy (2 * mSeq k - K) (by omega) (ηSeq k) else dummy K
  have hR_dens : ∀ K k, IsTwoCopyDensityMatrix (R_seq K k) := fun K k => by
    dsimp only [R_seq]; split_ifs with h
    · exact restrictTwoCopy_isTwoCopyDensityMatrix _ _ (hη_adm k).1
    · exact hdummy_dens K
  let R_fun : ∀ K : ℕ, ℕ →
      ((Fin (2 * K + 1) → Fin spec.d) × (Fin (2 * K + 1) → Fin spec.d)) →
      ((Fin (2 * K + 1) → Fin spec.d) × (Fin (2 * K + 1) → Fin spec.d)) → ℂ :=
    fun K k σ τ => R_seq K k σ τ
  obtain ⟨φ, ρ_fun, hφ_strict, hρ_lim⟩ :=
    diagonal_subseq_compact_twoCopy
      (fun K => { η | IsTwoCopyDensityMatrix (Matrix.of η) })
      (fun K => isCompact_twoCopyDensity_fun spec.d (2 * K + 1)) R_fun (fun K k => hR_dens K k)
  let ρ : ∀ K : ℕ, TwoCopyObs spec.d (2 * K + 1) := fun K => Matrix.of (ρ_fun K)
  have hm_sub : Tendsto (fun k => mSeq (φ k)) atTop atTop := hm_top.comp hφ_strict.tendsto_atTop
  have hρ_dens : ∀ K, IsTwoCopyDensityMatrix (ρ K) := fun K =>
    (isCompact_twoCopyDensity_fun spec.d (2 * K + 1)).isClosed.mem_of_tendsto (hρ_lim K)
      (Eventually.of_forall (fun k => hR_dens K (φ k)))
  have heval_cont : ∀ (K : ℕ) (Y : TwoCopyObs spec.d (2 * K + 1)),
      Continuous (fun η : ((Fin (2 * K + 1) → Fin spec.d) × (Fin (2 * K + 1) → Fin spec.d)) →
                          ((Fin (2 * K + 1) → Fin spec.d) × (Fin (2 * K + 1) → Fin spec.d)) → ℂ =>
        twoCopyEval (Matrix.of η) Y) := fun K Y => by
    unfold twoCopyEval Matrix.trace
    simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.of_apply]
    exact continuous_finset_sum _ (fun σ _ => continuous_finset_sum _ (fun τ _ =>
      (show Continuous (fun η : ((Fin (2 * K + 1) → Fin spec.d) × (Fin (2 * K + 1) → Fin spec.d)) →
            ((Fin (2 * K + 1) → Fin spec.d) × (Fin (2 * K + 1) → Fin spec.d)) → ℂ => η σ τ) from
        (continuous_apply τ).comp (continuous_apply σ)).mul continuous_const))
  have hρ_cons : ∀ (K₁ K₂ : ℕ) (h : K₁ ≤ K₂) (Y : TwoCopyObs spec.d (2 * K₁ + 1)),
      twoCopyEval (ρ K₂) (embedTwoCopySub (K₂ - K₁) (by omega) Y) = twoCopyEval (ρ K₁) Y := by
    intro K₁ K₂ hK Y
    have hL1 := (heval_cont K₂ (embedTwoCopySub (K₂ - K₁) (by omega) Y)).continuousAt.tendsto.comp (hρ_lim K₂)
    have hL2 := (heval_cont K₁ Y).continuousAt.tendsto.comp (hρ_lim K₁)
    have hev : ∀ᶠ k in atTop,
        twoCopyEval (Matrix.of (R_fun K₂ (φ k))) (embedTwoCopySub (K₂ - K₁) (by omega) Y) =
          twoCopyEval (Matrix.of (R_fun K₁ (φ k))) Y := by
      filter_upwards [Filter.tendsto_atTop.mp hm_sub K₂] with k hk
      have hk1 : K₁ ≤ mSeq (φ k) := le_trans hK hk
      change twoCopyEval (R_seq K₂ (φ k)) (embedTwoCopySub (K₂ - K₁) (by omega) Y) =
        twoCopyEval (R_seq K₁ (φ k)) Y
      simp only [R_seq, dif_pos hk, dif_pos hk1, twoCopyEval_restrictTwoCopy, embedTwoCopySub_comp]
      exact congrArg (twoCopyEval (ηSeq (φ k))) (embedTwoCopySub_congr (by omega) _ _ Y)
    exact tendsto_nhds_unique (hL1.congr' hev) hL2
  have hmargL_eq : ∀ K : ℕ,
      twoCopyLeftMarginal (ρ K) = stateDensityMatrix ω (-(K : ℤ)) (2 * K + 1) := by
    obtain ⟨ωL, ψL, hψL_strict, hωL_gs, _, hψL_conv⟩ :=
      diagonal_compactness_eq14_with_subseq spec 0 le_rfl
        (fun k => mSeq (φ k)) (fun k => hm_ge (φ k)) hm_sub
        (fun k => pSeq (φ k)) (hp_lim.comp hφ_strict.tendsto_atTop)
        (fun k => twoCopyLeftMarginal (ηSeq (φ k)))
        (fun k => by
          have h := (hη_adm (φ k)).1
          constructor
          · rw [Matrix.posSemidef_iff_dotProduct_mulVec]
            refine ⟨?_, fun w => ?_⟩
            · ext σ τ; simp only [Matrix.conjTranspose_apply, twoCopyLeftMarginal, star_sum]
              exact Finset.sum_congr rfl (fun ρ₂ _ => by
                simpa [Matrix.conjTranspose_apply] using congrFun (congrFun h.1.isHermitian.eq (σ, ρ₂)) (τ, ρ₂))
            · have hq : star w ⬝ᵥ (twoCopyLeftMarginal (ηSeq (φ k)) *ᵥ w) =
                  ∑ ρ₂, let v : _ → ℂ := fun p => if p.2 = ρ₂ then w p.1 else 0
                    star v ⬝ᵥ (ηSeq (φ k) *ᵥ v) := by
                simp only [dotProduct, Matrix.mulVec, twoCopyLeftMarginal, Pi.star_apply,
                  Finset.sum_mul, Finset.mul_sum]
                conv_lhs => arg 2; ext σ₁; rw [Finset.sum_comm]
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl (fun ρ₂ _ => ?_)
                symm
                rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single ρ₂]
                · refine Finset.sum_congr rfl (fun σ₁ _ => ?_)
                  rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single ρ₂]
                  · simp only [↓reduceIte, Finset.mul_sum]
                  · intro x _ hx; exact Finset.sum_eq_zero (fun _ _ => by simp [hx])
                  · intro hm; exact absurd (Finset.mem_univ _) hm
                · intro x _ hx; exact Finset.sum_eq_zero (fun _ _ => by simp [hx])
                · intro hm; exact absurd (Finset.mem_univ _) hm
              rw [hq, Complex.le_def, Complex.re_sum, Complex.im_sum]
              simp only [Complex.zero_re, Complex.zero_im]
              exact ⟨Finset.sum_nonneg (fun _ _ => (Complex.le_def.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.mp h.1).2 _)).1),
                (Finset.sum_eq_zero (fun _ _ => (Complex.le_def.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.mp h.1).2 _)).2.symm)).symm⟩
          · have htr := h.2
            unfold Matrix.trace Matrix.diag at htr ⊢
            unfold twoCopyLeftMarginal
            rw [Fintype.sum_prod_type] at htr; exact htr)
        (fun k => (hη_adm (φ k)).2.1)
    have hωL_eq : ωL = ω := groundState_eq_of_unique huniq hωL_gs hω
    intro K
    let m₀ := max spec.r K
    obtain ⟨k₀, hm_shift, _, hβ_lim⟩ := hψL_conv m₀ (le_max_left _ _)
    rw [hωL_eq] at hβ_lim
    have hmarg_cont : Continuous (fun η : ((Fin (2 * K + 1) → Fin spec.d) × (Fin (2 * K + 1) → Fin spec.d)) →
          ((Fin (2 * K + 1) → Fin spec.d) × (Fin (2 * K + 1) → Fin spec.d)) → ℂ =>
        twoCopyLeftMarginal (Matrix.of η)) :=
      continuous_pi (fun σ₁ => continuous_pi (fun τ₁ =>
        continuous_finset_sum _ (fun σ₂ _ => (continuous_apply (τ₁, σ₂)).comp (continuous_apply (σ₁, σ₂)))))
    have hres_cont : Continuous (fun β : LocalObs spec.d (m₀ + (2 * m₀ + 1) + m₀) =>
        restrictSubinterval (2 * m₀ - K) (by dsimp only [m₀]; omega : (2 * m₀ - K) + (2 * K + 1) ≤ m₀ + (2 * m₀ + 1) + m₀) β) :=
      continuous_pi (fun σ => continuous_pi (fun τ =>
        continuous_finset_sum _ (fun env _ => (continuous_apply _).comp (continuous_apply _))))
    have h1 : Tendsto (fun k => twoCopyLeftMarginal (Matrix.of (R_fun K (φ (ψL (k + k₀)))))) atTop
        (nhds (twoCopyLeftMarginal (ρ K))) :=
      (hmarg_cont.continuousAt.tendsto.comp (hρ_lim K)).comp
        (hψL_strict.tendsto_atTop.comp (tendsto_add_atTop_nat k₀))
    have h2 : Tendsto (fun k => restrictSubinterval (len := 2 * K + 1) (2 * m₀ - K) (by dsimp only [m₀]; omega)
        (restrictSubinterval (len := m₀ + (2 * m₀ + 1) + m₀) (2 * mSeq (φ (ψL (k + k₀))) - 2 * m₀)
          (by have hm₀ := hm_shift k; omega)
          (twoCopyLeftMarginal (ηSeq (φ (ψL (k + k₀))))))) atTop
        (nhds (restrictSubinterval (len := 2 * K + 1) (2 * m₀ - K) (by dsimp only [m₀]; omega)
          (stateDensityMatrix ω (-(2 * (m₀ : ℤ))) (m₀ + (2 * m₀ + 1) + m₀)))) :=
      hres_cont.continuousAt.tendsto.comp hβ_lim
    have heq_seq : ∀ k, twoCopyLeftMarginal (Matrix.of (R_fun K (φ (ψL (k + k₀))))) =
        restrictSubinterval (len := 2 * K + 1) (2 * m₀ - K) (by dsimp only [m₀]; omega)
          (restrictSubinterval (len := m₀ + (2 * m₀ + 1) + m₀) (2 * mSeq (φ (ψL (k + k₀))) - 2 * m₀)
            (by have hm₀ := hm_shift k; omega)
            (twoCopyLeftMarginal (ηSeq (φ (ψL (k + k₀)))))) := by
      intro k
      have hk : K ≤ mSeq (φ (ψL (k + k₀))) := le_trans (le_max_right spec.r K) (hm_shift k)
      change twoCopyLeftMarginal (R_seq K (φ (ψL (k + k₀)))) = _
      simp only [R_seq, dif_pos hk, twoCopyLeftMarginal_restrictTwoCopy]
      ext σ τ
      rw [← densityEval_single (restrictSubinterval _ _ _) σ τ,
        ← densityEval_single (restrictSubinterval _ _ (restrictSubinterval _ _ _)) σ τ,
        densityEval_restrictSubinterval, densityEval_restrictSubinterval,
        densityEval_restrictSubinterval, embedSubinterval_comp]
      congr 1; exact embedSubinterval_congr (by have := hm_shift k; dsimp only [m₀] at *; omega) _ _ _
    have hlim_eq := tendsto_nhds_unique (h1.congr heq_seq) h2
    rw [hlim_eq, restrictSubinterval_stateDensityMatrix]
    have ha : -(2 * (m₀ : ℤ)) + ((2 * m₀ - K : ℕ) : ℤ) = -(K : ℤ) := by
      have hKm : K ≤ 2 * m₀ := by dsimp only [m₀]; omega
      omega
    rw [ha]
  have hmargR_eq : ∀ K : ℕ,
      twoCopyRightMarginal (ρ K) = stateDensityMatrix ω (-(K : ℤ)) (2 * K + 1) := by
    obtain ⟨ωR, ψR, hψR_strict, hωR_gs, _, hψR_conv⟩ :=
      diagonal_compactness_eq14_with_subseq spec 0 le_rfl
        (fun k => mSeq (φ k)) (fun k => hm_ge (φ k)) hm_sub
        (fun k => pSeq (φ k)) (hp_lim.comp hφ_strict.tendsto_atTop)
        (fun k => twoCopyRightMarginal (ηSeq (φ k)))
        (fun k => by
          have h := (hη_adm (φ k)).1
          constructor
          · rw [Matrix.posSemidef_iff_dotProduct_mulVec]
            refine ⟨?_, fun w => ?_⟩
            · ext σ τ; simp only [Matrix.conjTranspose_apply, twoCopyRightMarginal, star_sum]
              exact Finset.sum_congr rfl (fun ρ₁ _ => by
                simpa [Matrix.conjTranspose_apply] using congrFun (congrFun h.1.isHermitian.eq (ρ₁, σ)) (ρ₁, τ))
            · have hq : star w ⬝ᵥ (twoCopyRightMarginal (ηSeq (φ k)) *ᵥ w) =
                  ∑ ρ₁, let v : _ → ℂ := fun p => if p.1 = ρ₁ then w p.2 else 0
                    star v ⬝ᵥ (ηSeq (φ k) *ᵥ v) := by
                simp only [dotProduct, Matrix.mulVec, twoCopyRightMarginal, Pi.star_apply,
                  Finset.sum_mul, Finset.mul_sum]
                conv_lhs => arg 2; ext σ₂; rw [Finset.sum_comm]
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl (fun ρ₁ _ => ?_)
                symm
                rw [Fintype.sum_prod_type, Finset.sum_eq_single ρ₁]
                · refine Finset.sum_congr rfl (fun σ₂ _ => ?_)
                  rw [Fintype.sum_prod_type, Finset.sum_eq_single ρ₁]
                  · simp only [↓reduceIte, Finset.mul_sum]
                  · intro x _ hx; exact Finset.sum_eq_zero (fun _ _ => by simp [hx])
                  · intro hm; exact absurd (Finset.mem_univ _) hm
                · intro x _ hx; exact Finset.sum_eq_zero (fun _ _ => by simp [hx])
                · intro hm; exact absurd (Finset.mem_univ _) hm
              rw [hq, Complex.le_def, Complex.re_sum, Complex.im_sum]
              simp only [Complex.zero_re, Complex.zero_im]
              exact ⟨Finset.sum_nonneg (fun _ _ => (Complex.le_def.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.mp h.1).2 _)).1),
                (Finset.sum_eq_zero (fun _ _ => (Complex.le_def.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.mp h.1).2 _)).2.symm)).symm⟩
          · have htr := h.2
            unfold Matrix.trace Matrix.diag at htr ⊢
            unfold twoCopyRightMarginal
            rw [Fintype.sum_prod_type] at htr; rw [Finset.sum_comm]; exact htr)
        (fun k => (hη_adm (φ k)).2.2)
    have hωR_eq : ωR = ω := groundState_eq_of_unique huniq hωR_gs hω
    intro K
    let m₀ := max spec.r K
    obtain ⟨k₀, hm_shift, _, hβ_lim⟩ := hψR_conv m₀ (le_max_left _ _)
    rw [hωR_eq] at hβ_lim
    have hmarg_cont : Continuous (fun η : ((Fin (2 * K + 1) → Fin spec.d) × (Fin (2 * K + 1) → Fin spec.d)) →
          ((Fin (2 * K + 1) → Fin spec.d) × (Fin (2 * K + 1) → Fin spec.d)) → ℂ =>
        twoCopyRightMarginal (Matrix.of η)) :=
      continuous_pi (fun σ₂ => continuous_pi (fun τ₂ =>
        continuous_finset_sum _ (fun σ₁ _ => (continuous_apply (σ₁, τ₂)).comp (continuous_apply (σ₁, σ₂)))))
    have hres_cont : Continuous (fun β : LocalObs spec.d (m₀ + (2 * m₀ + 1) + m₀) =>
        restrictSubinterval (2 * m₀ - K) (by dsimp only [m₀]; omega : (2 * m₀ - K) + (2 * K + 1) ≤ m₀ + (2 * m₀ + 1) + m₀) β) :=
      continuous_pi (fun σ => continuous_pi (fun τ =>
        continuous_finset_sum _ (fun env _ => (continuous_apply _).comp (continuous_apply _))))
    have h1 : Tendsto (fun k => twoCopyRightMarginal (Matrix.of (R_fun K (φ (ψR (k + k₀)))))) atTop
        (nhds (twoCopyRightMarginal (ρ K))) :=
      (hmarg_cont.continuousAt.tendsto.comp (hρ_lim K)).comp
        (hψR_strict.tendsto_atTop.comp (tendsto_add_atTop_nat k₀))
    have h2 : Tendsto (fun k => restrictSubinterval (len := 2 * K + 1) (2 * m₀ - K) (by dsimp only [m₀]; omega)
        (restrictSubinterval (len := m₀ + (2 * m₀ + 1) + m₀) (2 * mSeq (φ (ψR (k + k₀))) - 2 * m₀)
          (by have hm₀ := hm_shift k; omega)
          (twoCopyRightMarginal (ηSeq (φ (ψR (k + k₀))))))) atTop
        (nhds (restrictSubinterval (len := 2 * K + 1) (2 * m₀ - K) (by dsimp only [m₀]; omega)
          (stateDensityMatrix ω (-(2 * (m₀ : ℤ))) (m₀ + (2 * m₀ + 1) + m₀)))) :=
      hres_cont.continuousAt.tendsto.comp hβ_lim
    have heq_seq : ∀ k, twoCopyRightMarginal (Matrix.of (R_fun K (φ (ψR (k + k₀))))) =
        restrictSubinterval (len := 2 * K + 1) (2 * m₀ - K) (by dsimp only [m₀]; omega)
          (restrictSubinterval (len := m₀ + (2 * m₀ + 1) + m₀) (2 * mSeq (φ (ψR (k + k₀))) - 2 * m₀)
            (by have hm₀ := hm_shift k; omega)
            (twoCopyRightMarginal (ηSeq (φ (ψR (k + k₀)))))) := by
      intro k
      have hk : K ≤ mSeq (φ (ψR (k + k₀))) := le_trans (le_max_right spec.r K) (hm_shift k)
      change twoCopyRightMarginal (R_seq K (φ (ψR (k + k₀)))) = _
      simp only [R_seq, dif_pos hk, twoCopyRightMarginal_restrictTwoCopy]
      ext σ τ
      rw [← densityEval_single (restrictSubinterval _ _ _) σ τ,
        ← densityEval_single (restrictSubinterval _ _ (restrictSubinterval _ _ _)) σ τ,
        densityEval_restrictSubinterval, densityEval_restrictSubinterval,
        densityEval_restrictSubinterval, embedSubinterval_comp]
      congr 1; exact embedSubinterval_congr (by have := hm_shift k; dsimp only [m₀] at *; omega) _ _ _
    have hlim_eq := tendsto_nhds_unique (h1.congr heq_seq) h2
    rw [hlim_eq, restrictSubinterval_stateDensityMatrix]
    have ha : -(2 * (m₀ : ℤ)) + ((2 * m₀ - K : ℕ) : ℤ) = -(K : ℤ) := by
      have hKm : K ≤ 2 * m₀ := by dsimp only [m₀]; omega
      omega
    rw [ha]
  -- Build `η_inf : TwoCopyLineState spec.d` from `ρ` and factorize via `pure_product_factorization`!
  let rad (a₁ : ℤ) (m₁ : ℕ) (a₂ : ℤ) (m₂ : ℕ) : ℕ := max (a₁.natAbs + m₁) (a₂.natAbs + m₂)
  have hmono : ∀ (K₁ K₂ : ℕ) (_ : K₁ ≤ K₂) (a₁ : ℤ) (m₁ : ℕ) (a₂ : ℤ) (m₂ : ℕ)
      (_ : -(K₁ : ℤ) ≤ a₁) (_ : a₁ + (m₁ : ℤ) ≤ (K₁ : ℤ) + 1)
      (_ : -(K₁ : ℤ) ≤ a₂) (_ : a₂ + (m₂ : ℤ) ≤ (K₁ : ℤ) + 1)
      (A : LocalObs spec.d m₁) (B : LocalObs spec.d m₂),
      twoCopyEval (ρ K₂) (tensorTwoCopy (embedSubinterval (a₁ + (K₂ : ℤ)).toNat (by omega) A)
                                        (embedSubinterval (a₂ + (K₂ : ℤ)).toNat (by omega) B)) =
      twoCopyEval (ρ K₁) (tensorTwoCopy (embedSubinterval (a₁ + (K₁ : ℤ)).toNat (by omega) A)
                                        (embedSubinterval (a₂ + (K₁ : ℤ)).toNat (by omega) B)) := by
    intro K₁ K₂ hK a₁ m₁ a₂ m₂ hL₁ hR₁ hL₂ hR₂ A B
    rw [← hρ_cons K₁ K₂ hK, embedTwoCopySub_tensorTwoCopy, embedSubinterval_comp, embedSubinterval_comp]
    congr 1; congr 1
    · exact embedSubinterval_congr (by omega) _ _ A
    · exact embedSubinterval_congr (by omega) _ _ B
  let η_inf : TwoCopyLineState spec.d :=
    { eval := fun a₁ m₁ a₂ m₂ A B =>
        let K := rad a₁ m₁ a₂ m₂
        twoCopyEval (ρ K) (tensorTwoCopy (embedSubinterval (a₁ + (K : ℤ)).toNat (by dsimp only [K, rad]; omega) A)
                                         (embedSubinterval (a₂ + (K : ℤ)).toNat (by dsimp only [K, rad]; omega) B))
      map_add_left := fun a₁ m₁ a₂ m₂ A₁ A₂ B => by
        dsimp only; rw [embedSubinterval_add]
        have hadd : ∀ (X₁ X₂ Y : LocalObs spec.d (2 * rad a₁ m₁ a₂ m₂ + 1)),
            tensorTwoCopy (X₁ + X₂) Y = tensorTwoCopy X₁ Y + tensorTwoCopy X₂ Y := fun X₁ X₂ Y => by
          ext σ τ; simp [tensorTwoCopy, add_mul]
        rw [hadd, twoCopyEval_add]
      map_smul_left := fun a₁ m₁ a₂ m₂ c A B => by
        dsimp only; rw [embedSubinterval_smul]
        have hsm : ∀ (X Y : LocalObs spec.d (2 * rad a₁ m₁ a₂ m₂ + 1)),
            tensorTwoCopy (c • X) Y = c • tensorTwoCopy X Y := fun X Y => by
          ext σ τ; simp [tensorTwoCopy, mul_assoc]
        rw [hsm, twoCopyEval_smul]
      map_add_right := fun a₁ m₁ a₂ m₂ A B₁ B₂ => by
        dsimp only; rw [embedSubinterval_add]
        have hadd : ∀ (X Y₁ Y₂ : LocalObs spec.d (2 * rad a₁ m₁ a₂ m₂ + 1)),
            tensorTwoCopy X (Y₁ + Y₂) = tensorTwoCopy X Y₁ + tensorTwoCopy X Y₂ := fun X Y₁ Y₂ => by
          ext σ τ; simp [tensorTwoCopy, mul_add]
        rw [hadd, twoCopyEval_add]
      map_smul_right := fun a₁ m₁ a₂ m₂ c A B => by
        dsimp only; rw [embedSubinterval_smul]
        have hsm : ∀ (X Y : LocalObs spec.d (2 * rad a₁ m₁ a₂ m₂ + 1)),
            tensorTwoCopy X (c • Y) = c • tensorTwoCopy X Y := fun X Y => by
          ext σ τ; simp [tensorTwoCopy]; ring
        rw [hsm, twoCopyEval_smul]
      map_conjTranspose := fun a₁ m₁ a₂ m₂ A B => by
        dsimp only; rw [← embedSubinterval_conjTranspose, ← embedSubinterval_conjTranspose]
        have hct : ∀ (X Y : LocalObs spec.d (2 * rad a₁ m₁ a₂ m₂ + 1)),
            tensorTwoCopy Xᴴ Yᴴ = (tensorTwoCopy X Y)ᴴ := fun X Y => by
          ext σ τ
          simp only [tensorTwoCopy, Matrix.conjTranspose_apply, star_mul]
          ring
        rw [hct, twoCopyEval_conjTranspose (hρ_dens _).1.isHermitian]
      map_pos := fun a₁ m₁ a₂ m₂ A B hA hB => by
        have hEmbPos : ∀ {len N : ℕ} (off : ℕ) (hoff : off + len ≤ N) {M : LocalObs spec.d len},
            M.PosSemidef → (embedSubinterval off hoff M).PosSemidef := by
          intro len N off hoff M hM
          rw [Matrix.posSemidef_iff_dotProduct_mulVec]
          refine ⟨by rw [Matrix.IsHermitian, embedSubinterval_conjTranspose, hM.isHermitian.eq], fun w => ?_⟩
          let Env := { k : Fin N // k.val < off ∨ off + len ≤ k.val } → Fin spec.d
          let lift (env : Env) (c : Fin len → Fin spec.d) : Fin N → Fin spec.d := fun k =>
            if hk : off ≤ k.val ∧ k.val < off + len then c ⟨k.val - off, by omega⟩
            else env ⟨k, by omega⟩
          let e : (Fin len → Fin spec.d) × Env ≃ (Fin N → Fin spec.d) :=
            { toFun := fun p => lift p.2 p.1
              invFun := fun ρ => (fun j => ρ ⟨off + j.val, by have := j.isLt; omega⟩, fun k => ρ k.val)
              left_inv := fun ⟨c, env⟩ => by
                apply Prod.ext
                · funext j; have hc : off ≤ off + j.val ∧ off + j.val < off + len := ⟨Nat.le_add_right _ _, by omega⟩
                  simp [lift, hc]
                · funext k; have hnf : ¬ (off ≤ k.val.val ∧ k.val.val < off + len) := by have := k.property; omega
                  simp [lift, hnf]
              right_inv := fun ρ => by
                funext k; dsimp only [lift]; split_ifs with hk
                · congr 1; apply Fin.ext; exact Nat.add_sub_of_le hk.1
                · rfl }
          have hq : star w ⬝ᵥ (embedSubinterval off hoff M *ᵥ w) =
              ∑ env : Env, star (fun c => w (lift env c)) ⬝ᵥ (M *ᵥ (fun c => w (lift env c))) := by
            simp only [dotProduct, Matrix.mulVec, Pi.star_apply]
            conv_lhs => rw [← e.sum_comp]; arg 2; ext p; arg 2; rw [← e.sum_comp]
            rw [Fintype.sum_prod_type, Finset.sum_comm]
            refine Finset.sum_congr rfl (fun env _ => ?_)
            refine Finset.sum_congr rfl (fun c₁ _ => ?_)
            congr 1; rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single env]
            · refine Finset.sum_congr rfl (fun c₂ _ => ?_)
              have hcond : ∀ k : Fin N, (k.val < off ∨ off + len ≤ k.val) → e (c₁, env) k = e (c₂, env) k :=
                fun k hk => by
                  have hnf : ¬ (off ≤ k.val ∧ k.val < off + len) := by omega
                  change lift env c₁ k = lift env c₂ k
                  dsimp only [lift]
                  rw [dif_neg hnf, dif_neg hnf]
              have hE : embedSubinterval off hoff M (e (c₁, env)) (e (c₂, env)) = M c₁ c₂ := by
                unfold embedSubinterval; rw [if_pos hcond]
                have harg : ∀ c : Fin len → Fin spec.d,
                    (fun j : Fin len => e (c, env) ⟨off + j.val, Nat.lt_of_lt_of_le (Nat.add_lt_add_left j.isLt off) hoff⟩) = c := by
                  intro c; funext j
                  have hc : off ≤ off + j.val ∧ off + j.val < off + len := ⟨Nat.le_add_right _ _, by have := j.isLt; omega⟩
                  simp [e, lift, hc]
                rw [harg c₁, harg c₂]
              rw [hE]; rfl
            · intro env' _ hne
              refine Finset.sum_eq_zero (fun c₂ _ => ?_)
              have hnot : ¬ ∀ k : Fin N, (k.val < off ∨ off + len ≤ k.val) → e (c₁, env) k = e (c₂, env') k := by
                intro hall; apply hne; funext k
                have hk := hall k.val k.property
                have hnf : ¬ (off ≤ k.val.val ∧ k.val.val < off + len) := by have := k.property; omega
                simpa [e, lift, hnf] using hk.symm
              simp [embedSubinterval, hnot]
            · intro hm; exact absurd (Finset.mem_univ env) hm
          rw [hq, Complex.le_def, Complex.re_sum, Complex.im_sum]
          simp only [Complex.zero_re, Complex.zero_im]
          exact ⟨Finset.sum_nonneg (fun _ _ => (Complex.le_def.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.mp hM).2 _)).1),
            (Finset.sum_eq_zero (fun _ _ => (Complex.le_def.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.mp hM).2 _)).2.symm)).symm⟩
        exact twoCopyEval_pos (hρ_dens _).1 (tensorTwoCopy_posSemidef (hEmbPos _ _ hA) (hEmbPos _ _ hB))
      map_shiftEmbed_left := fun a₁ l₁ m₁ r₁ a₂ m₂ A B => by
        let K₁ := rad (a₁ - ↑l₁) (l₁ + m₁ + r₁) a₂ m₂
        let K₂ := rad a₁ m₁ a₂ m₂
        let K := max K₁ K₂
        have h1 := hmono K₁ K (le_max_left _ _) (a₁ - ↑l₁) (l₁ + m₁ + r₁) a₂ m₂
          (by dsimp only [K₁, rad]; omega) (by dsimp only [K₁, rad]; omega)
          (by dsimp only [K₁, rad]; omega) (by dsimp only [K₁, rad]; omega)
          (shiftEmbed l₁ m₁ r₁ A) B
        have h2 := hmono K₂ K (le_max_right _ _) a₁ m₁ a₂ m₂
          (by dsimp only [K₂, rad]; omega) (by dsimp only [K₂, rad]; omega)
          (by dsimp only [K₂, rad]; omega) (by dsimp only [K₂, rad]; omega) A B
        dsimp only
        rw [← h1, ← h2, shiftEmbed_eq_embedSubinterval, embedSubinterval_comp]
        congr 1; congr 1
        exact embedSubinterval_congr (by dsimp only [K, K₁, K₂, rad]; omega) _ _ A
      map_shiftEmbed_right := fun a₁ m₁ a₂ l₂ m₂ r₂ A B => by
        let K₁ := rad a₁ m₁ (a₂ - ↑l₂) (l₂ + m₂ + r₂)
        let K₂ := rad a₁ m₁ a₂ m₂
        let K := max K₁ K₂
        have h1 := hmono K₁ K (le_max_left _ _) a₁ m₁ (a₂ - ↑l₂) (l₂ + m₂ + r₂)
          (by dsimp only [K₁, rad]; omega) (by dsimp only [K₁, rad]; omega)
          (by dsimp only [K₁, rad]; omega) (by dsimp only [K₁, rad]; omega)
          A (shiftEmbed l₂ m₂ r₂ B)
        have h2 := hmono K₂ K (le_max_right _ _) a₁ m₁ a₂ m₂
          (by dsimp only [K₂, rad]; omega) (by dsimp only [K₂, rad]; omega)
          (by dsimp only [K₂, rad]; omega) (by dsimp only [K₂, rad]; omega) A B
        dsimp only
        rw [← h1, ← h2, shiftEmbed_eq_embedSubinterval, embedSubinterval_comp]
        congr 1; congr 1
        exact embedSubinterval_congr (by dsimp only [K, K₁, K₂, rad]; omega) _ _ B }
  have hmargL_inf : ∀ a₁ m₁ a₂ m₂ A, η_inf.eval a₁ m₁ a₂ m₂ A 1 = ω.eval a₁ m₁ A := by
    intro a₁ m₁ a₂ m₂ A
    let K := rad a₁ m₁ a₂ m₂
    change twoCopyEval (ρ K) (tensorTwoCopy (embedSubinterval (a₁ + (K : ℤ)).toNat (by dsimp only [K, rad]; omega) A)
                                            (embedSubinterval (a₂ + (K : ℤ)).toNat (by dsimp only [K, rad]; omega) 1)) = _
    rw [embedSubinterval_one, twoCopyEval_tensorTwoCopy_one_right, hmargL_eq K,
      ← densityEval_restrictSubinterval, restrictSubinterval_stateDensityMatrix, densityEval_stateDensityMatrix]
    have ha : -(K : ℤ) + ((a₁ + (K : ℤ)).toNat : ℤ) = a₁ := by dsimp only [K, rad]; omega
    rw [ha]
  have hmargR_inf : ∀ a₁ m₁ a₂ m₂ B, η_inf.eval a₁ m₁ a₂ m₂ 1 B = ω.eval a₂ m₂ B := by
    intro a₁ m₁ a₂ m₂ B
    let K := rad a₁ m₁ a₂ m₂
    change twoCopyEval (ρ K) (tensorTwoCopy (embedSubinterval (a₁ + (K : ℤ)).toNat (by dsimp only [K, rad]; omega) 1)
                                            (embedSubinterval (a₂ + (K : ℤ)).toNat (by dsimp only [K, rad]; omega) B)) = _
    rw [embedSubinterval_one, twoCopyEval_tensorTwoCopy_one_left, hmargR_eq K,
      ← densityEval_restrictSubinterval, restrictSubinterval_stateDensityMatrix, densityEval_stateDensityMatrix]
    have ha : -(K : ℤ) + ((a₂ + (K : ℤ)).toNat : ℤ) = a₂ := by dsimp only [K, rad]; omega
    rw [ha]
  have hfact := pure_product_factorization hpure η_inf hmargL_inf hmargR_inf
  have hρ_eq_prod : ∀ K : ℕ,
      ρ K = tensorTwoCopy (stateDensityMatrix ω (-(K : ℤ)) (2 * K + 1))
                          (stateDensityMatrix ω (-(K : ℤ)) (2 * K + 1)) := by
    intro K
    refine twoCopyEval_eq_tensor_of_prod (ρ K) _ _ (fun A B => ?_)
    have hK_le : K ≤ rad (-(K : ℤ)) (2 * K + 1) (-(K : ℤ)) (2 * K + 1) := by dsimp only [rad]; omega
    have h1 := hmono K (rad (-(K : ℤ)) (2 * K + 1) (-(K : ℤ)) (2 * K + 1)) hK_le
      (-(K : ℤ)) (2 * K + 1) (-(K : ℤ)) (2 * K + 1) le_rfl (by omega) le_rfl (by omega) A B
    have hemb0 : ∀ M : LocalObs spec.d (2 * K + 1),
        embedSubinterval (-(K : ℤ) + (K : ℤ)).toNat (by omega) M = M := fun M => by
      ext σ τ; simp only [embedSubinterval]
      have h0 : (-(K : ℤ) + (K : ℤ)).toNat = 0 := by omega
      have htriv : ∀ s : Fin (2 * K + 1), (s.val < (-(K : ℤ) + (K : ℤ)).toNat ∨
          (-(K : ℤ) + (K : ℤ)).toNat + (2 * K + 1) ≤ s.val) → σ s = τ s := fun s hs => by
        rw [h0] at hs; have := s.isLt; omega
      rw [if_pos htriv]; congr 1 <;> (funext j; congr 1; apply Fin.ext; simp [h0])
    rw [hemb0 A, hemb0 B] at h1
    rw [← h1]
    change η_inf.eval (-(K : ℤ)) (2 * K + 1) (-(K : ℤ)) (2 * K + 1) A B = _
    rw [hfact, densityEval_stateDensityMatrix, densityEval_stateDensityMatrix]
  refine ⟨φ, hφ_strict, fun K => ?_⟩
  rw [← hρ_eq_prod K]
  refine (hρ_lim K).congr' ?_
  filter_upwards [Filter.tendsto_atTop.mp hm_sub K] with k hk
  change R_seq K (φ k) = _
  simp only [R_seq, dif_pos hk]

/-! ### Part 4: Unconditional Completeness from a Local Sewing Witness & Finite Soundness Extraction -/

private theorem posDef_fin2_of_sylvester {A : Matrix (Fin 2) (Fin 2) ℂ}
    (hH : A.IsHermitian) (h00 : 0 < (A 0 0).re)
    (hdet : ‖A 0 1‖ ^ 2 < (A 0 0).re * (A 1 1).re) : A.PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨hH, fun v hv => ?_⟩
  have h00_im : (A 0 0).im = 0 := by
    have h := congrArg Complex.im (congrFun (congrFun hH.eq 0) 0)
    simp only [Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_im] at h; linarith
  have h11_im : (A 1 1).im = 0 := by
    have h := congrArg Complex.im (congrFun (congrFun hH.eq 1) 1)
    simp only [Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_im] at h; linarith
  have h10 : A 1 0 = star (A 0 1) := by
    have h := congrFun (congrFun hH.eq 1) 0
    simpa [Matrix.conjTranspose_apply] using h.symm
  have hA00 : A 0 0 = ((A 0 0).re : ℂ) := Complex.ext rfl (by simp [h00_im])
  have hA11 : A 1 1 = ((A 1 1).re : ℂ) := Complex.ext rfl (by simp [h11_im])
  have hexp : star v ⬝ᵥ (A *ᵥ v) =
      ((A 0 0).re : ℂ) * ((‖v 0‖ ^ 2 : ℝ) : ℂ) +
      ((2 * (star (v 0) * A 0 1 * v 1).re : ℝ) : ℂ) +
      ((A 1 1).re : ℂ) * ((‖v 1‖ ^ 2 : ℝ) : ℂ) := by
    have hadd_conj : ∀ z : ℂ, z + star z = ((2 * z.re : ℝ) : ℂ) := fun z => by
      apply Complex.ext <;> simp; ring
    have hz0 : star (v 0) * v 0 = ((‖v 0‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow]
    have hz1 : star (v 1) * v 1 = ((‖v 1‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow]
    rw [← hz0, ← hz1, ← hadd_conj]
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Pi.star_apply, star_mul, star_star]
    rw [h10]; conv_lhs => rw [hA00, hA11]
    ring
  rw [hexp, Complex.lt_def]
  simp only [Complex.zero_re, Complex.zero_im, Complex.add_re, Complex.add_im,
    Complex.re_ofReal_mul, Complex.im_ofReal_mul, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, mul_zero, sub_zero, add_zero]
  refine ⟨?_, trivial⟩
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
      have hmul : star (((A 0 0).re : ℂ) * v 0 + A 0 1 * v 1) *
          (((A 0 0).re : ℂ) * v 0 + A 0 1 * v 1) =
          (((A 0 0).re ^ 2 * ‖v 0‖ ^ 2 : ℝ) : ℂ) +
          ((A 0 0).re : ℂ) * (star (v 0) * A 0 1 * v 1 + star (star (v 0) * A 0 1 * v 1)) +
          ((‖A 0 1‖ ^ 2 * ‖v 1‖ ^ 2 : ℝ) : ℂ) := by
        have hv0 : (starRingEnd ℂ) (v 0) * v 0 = ((‖v 0‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.conj_mul', ← Complex.ofReal_pow]
        have hv1 : (starRingEnd ℂ) (v 1) * v 1 = ((‖v 1‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.conj_mul', ← Complex.ofReal_pow]
        have h01 : (starRingEnd ℂ) (A 0 1) * A 0 1 = ((‖A 0 1‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.conj_mul', ← Complex.ofReal_pow]
        simp only [Complex.ofReal_mul, Complex.ofReal_pow, ← hv0, ← hv1, ← h01,
          star_add, star_mul, Complex.star_def, Complex.conj_ofReal, starRingEnd_self_apply]
        ring
      rw [hmul]
      have hadd_conj : ∀ z : ℂ, z + star z = ((2 * z.re : ℝ) : ℂ) := fun z => by
        apply Complex.ext <;> simp; ring
      rw [hadd_conj]
      simp only [Complex.add_re, Complex.re_ofReal_mul, Complex.ofReal_re]
      ring
    linarith
  have hpos_prod : 0 < (A 0 0).re *
      ((A 0 0).re * ‖v 0‖ ^ 2 + 2 * (star (v 0) * A 0 1 * v 1).re + (A 1 1).re * ‖v 1‖ ^ 2) := by
    rw [hcsq]
    by_cases hv1 : v 1 = 0
    · have hv0 : v 0 ≠ 0 := by
        intro h0; apply hv; ext i; fin_cases i <;> assumption
      have hterm1 : 0 < ‖((A 0 0).re : ℂ) * v 0 + A 0 1 * v 1‖ ^ 2 := by
        rw [hv1, mul_zero, add_zero, norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt h00)]
        exact sq_pos_of_pos (mul_pos h00 (norm_pos_iff.mpr hv0))
      have hterm2 : 0 ≤ ((A 0 0).re * (A 1 1).re - ‖A 0 1‖ ^ 2) * ‖v 1‖ ^ 2 := by
        rw [hv1]; simp
      linarith
    · have hterm2 : 0 < ((A 0 0).re * (A 1 1).re - ‖A 0 1‖ ^ 2) * ‖v 1‖ ^ 2 :=
        mul_pos (by linarith) (sq_pos_of_pos (norm_pos_iff.mpr hv1))
      linarith [sq_nonneg ‖((A 0 0).re : ℂ) * v 0 + A 0 1 * v 1‖]
  have hpos_q := pos_of_mul_pos_right hpos_prod (le_of_lt h00)
  linarith

private theorem eventually_posDef_fin2_of_tendsto_scalar {M : ℕ → Matrix (Fin 2) (Fin 2) ℂ}
    (hH : ∀ n, (M n).IsHermitian) {r : ℝ} (hr : 0 < r)
    (hlim : Tendsto M atTop (nhds ((r : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)))) :
    ∀ᶠ n in atTop, (M n).PosDef := by
  have h00 : Tendsto (fun n => (M n 0 0).re) atTop (nhds r) := by
    have h := (Complex.continuous_re.continuousAt.tendsto.comp
      (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hlim 0) 0))
    simpa [Function.comp_def] using h
  have h11 : Tendsto (fun n => (M n 1 1).re) atTop (nhds r) := by
    have h := (Complex.continuous_re.continuousAt.tendsto.comp
      (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hlim 1) 1))
    simpa [Function.comp_def] using h
  have h01 : Tendsto (fun n => ‖M n 0 1‖ ^ 2) atTop (nhds 0) := by
    have h := ((continuous_pow 2).comp continuous_norm).continuousAt.tendsto.comp
      (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hlim 0) 1)
    simpa [Function.comp_def] using h
  have hdet : Tendsto (fun n => (M n 0 0).re * (M n 1 1).re - ‖M n 0 1‖ ^ 2) atTop (nhds (r * r - 0)) :=
    (h00.mul h11).sub h01
  have hev00 : ∀ᶠ n in atTop, 0 < (M n 0 0).re :=
    h00.eventually (Ioi_mem_nhds hr)
  have hevdet : ∀ᶠ n in atTop, 0 < (M n 0 0).re * (M n 1 1).re - ‖M n 0 1‖ ^ 2 :=
    hdet.eventually (Ioi_mem_nhds (by nlinarith))
  filter_upwards [hev00, hevdet] with n hn00 hndet
  exact posDef_fin2_of_sylvester (hH n) hn00 (by linarith)

private theorem box_subseq_tendsto_spec_p (spec : SpinChainSpec) (name : EntryName spec.d spec.r)
    (hname : NamesInteraction spec name)
    (sSeq : ℕ → ℕ) (hs_top : Tendsto sSeq atTop atTop)
    (pSeq : ℕ → LocalObs spec.d spec.r)
    (hp : ∀ n, ∀ σ τ, (name.box (sSeq n) σ τ).Mem (pSeq n σ τ)) :
    Tendsto pSeq atTop (nhds spec.p) := by
  refine tendsto_pi_nhds.mpr (fun σ => tendsto_pi_nhds.mpr (fun τ => ?_))
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hpow : Tendsto (fun m : ℕ => (2 : ℝ) * ((1 / 2 : ℝ) ^ m)) atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)).const_mul (2 : ℝ)
  obtain ⟨M, hM⟩ := (Metric.tendsto_atTop.mp hpow) ε hε
  obtain ⟨N, hN⟩ := (Filter.tendsto_atTop_atTop.mp hs_top) M
  refine ⟨N, fun n hn => ?_⟩
  have h1 := hp n σ τ
  have h2 := hname (sSeq n) σ τ
  have hwre : ((name.box (sSeq n) σ τ).hiRe : ℝ) - ((name.box (sSeq n) σ τ).loRe : ℝ) ≤ (1 / 2 : ℝ) ^ (sSeq n) := by
    have hqR : (((name.box (sSeq n) σ τ).hiRe - (name.box (sSeq n) σ τ).loRe : ℚ) : ℝ) ≤
        (((1 / 2 : ℚ) ^ (sSeq n) : ℚ) : ℝ) := by exact_mod_cast name.width_re (sSeq n) σ τ
    simpa using hqR
  have hwim : ((name.box (sSeq n) σ τ).hiIm : ℝ) - ((name.box (sSeq n) σ τ).loIm : ℝ) ≤ (1 / 2 : ℝ) ^ (sSeq n) := by
    have hqR : (((name.box (sSeq n) σ τ).hiIm - (name.box (sSeq n) σ τ).loIm : ℚ) : ℝ) ≤
        (((1 / 2 : ℚ) ^ (sSeq n) : ℚ) : ℝ) := by exact_mod_cast name.width_im (sSeq n) σ τ
    simpa using hqR
  have hdre : |(pSeq n σ τ - spec.p σ τ).re| ≤ (1 / 2 : ℝ) ^ (sSeq n) := by
    rw [Complex.sub_re, abs_le]; constructor <;> linarith [h1.1, h1.2.1, h2.1, h2.2.1]
  have hdim : |(pSeq n σ τ - spec.p σ τ).im| ≤ (1 / 2 : ℝ) ^ (sSeq n) := by
    rw [Complex.sub_im, abs_le]; constructor <;> linarith [h1.2.2.1, h1.2.2.2, h2.2.2.1, h2.2.2.2]
  have hnorm_le := Complex.norm_le_abs_re_add_abs_im (pSeq n σ τ - spec.p σ τ)
  have hlt : (2 : ℝ) * ((1 / 2 : ℝ) ^ (sSeq n)) < ε := by
    have h0 := hM (sSeq n) (hN n hn)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h0
    exact h0
  rw [dist_eq_norm]; linarith

private noncomputable def strictMonoRec {P : ℕ → Prop} (hfreq : ∀ N, ∃ n ≥ N, P n) :
    ℕ → { n : ℕ // P n }
  | 0 =>
    let h := hfreq 0
    ⟨Classical.choose h, (Classical.choose_spec h).2⟩
  | k + 1 =>
    let prev := (strictMonoRec hfreq k).val
    let h := hfreq (prev + 1)
    ⟨Classical.choose h, (Classical.choose_spec h).2⟩

private theorem strictMono_subseq_of_frequently {P : ℕ → Prop} (hfreq : ∀ N, ∃ n ≥ N, P n) :
    ∃ idx : ℕ → ℕ, StrictMono idx ∧ ∀ k, P (idx k) := by
  refine ⟨fun k => (strictMonoRec hfreq k).val, strictMono_nat_of_lt_succ (fun k => ?_),
    fun k => (strictMonoRec hfreq k).property⟩
  change (strictMonoRec hfreq k).val < (strictMonoRec hfreq (k + 1)).val
  have hspec := Classical.choose_spec (hfreq ((strictMonoRec hfreq k).val + 1))
  exact Nat.lt_of_succ_le hspec.1

/-- **Unconditional Pure-Mathlib Completeness of `canonicalEncodeThresholdLower` from a Local
Two-Window Sewing Witness (TeX lines 1138–1240):**
If `ω` is the unique ground state of `spec` and `IsPureLineState ω`, `0 < l < q`, and there exists
a local two-window witness `X : TwoCopyObs spec.d (2*k + 1)` satisfying the strict
`(tlParamA l q, tlParamC l q, tlParamE l q)` inequalities in the product state `ω ⊗ ω`,
then `canonicalEncodeThresholdLower` ACCEPTS at some finite stage `s = Nat.pair k m`! -/
theorem canonical_threshold_lower_complete_of_sewing_witness (rcf : RCFDecider)
    (spec : SpinChainSpec) (name : EntryName spec.d spec.r) (hname : NamesInteraction spec name)
    (ω : InfiniteLineState spec.d) (hω : IsGroundState spec ω)
    (huniq : HasUniqueGroundState spec) (hpure : IsPureLineState ω)
    (l q : ℚ) (hl : 0 < l) (hlq : l < q)
    (k : ℕ) (X : TwoCopyObs spec.d (2 * k + 1))
    (hX_witness :
      let K_z := k + spec.r
      let ρ_prod := tensorTwoCopy (stateDensityMatrix ω (-(K_z : ℤ)) (2 * K_z + 1))
                                  (stateDensityMatrix ω (-(K_z : ℤ)) (2 * K_z + 1))
      let X_loc := embedTwoCopySub spec.r (by omega : spec.r + (2 * k + 1) ≤ 2 * K_z + 1) X
      let Z_loc := localTwoWindowZ spec.d spec.r k spec.hr spec.p X
      (tlParamA l q : ℝ) ^ 2 < (twoCopyEval ρ_prod (X_locᴴ * X_loc)).re ∧
      (twoCopyEval ρ_prod (X_locᴴ * X_loc)).re < (tlParamC l q : ℝ) ^ 2 ∧
      (twoCopyEval ρ_prod (Z_locᴴ * Z_loc)).re < (tlParamE l q : ℝ) ^ 2) :
    ∃ s m₂ φ,
      canonicalEncodeThresholdLower spec.d spec.r (name.box s) l q s = some (m₂, φ) ∧
      rcf.decide φ = true := by
  let K_z : ℕ := k + spec.r
  let ρ_prod : TwoCopyObs spec.d (2 * K_z + 1) :=
    tensorTwoCopy (stateDensityMatrix ω (-(K_z : ℤ)) (2 * K_z + 1))
                  (stateDensityMatrix ω (-(K_z : ℤ)) (2 * K_z + 1))
  let X_loc : TwoCopyObs spec.d (2 * K_z + 1) :=
    embedTwoCopySub spec.r (by dsimp only [K_z]; omega) X
  let Z_loc (p : LocalObs spec.d spec.r) : TwoCopyObs spec.d (2 * K_z + 1) :=
    localTwoWindowZ spec.d spec.r k spec.hr p X
  let a : ℝ := (tlParamA l q : ℝ)
  let c : ℝ := (tlParamC l q : ℝ)
  let e : ℝ := (tlParamE l q : ℝ)
  obtain ⟨ha_lt, hc_lt, he_lt⟩ := hX_witness
  have hρ_prod_dens : IsTwoCopyDensityMatrix ρ_prod := by
    have hω_d := stateDensityMatrix_isDensityMatrix ω (-(K_z : ℤ)) (2 * K_z + 1)
    refine ⟨tensorTwoCopy_posSemidef hω_d.1 hω_d.1, ?_⟩
    unfold Matrix.trace Matrix.diag ρ_prod tensorTwoCopy
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    have htr : ∑ σ, stateDensityMatrix ω (-(K_z : ℤ)) (2 * K_z + 1) σ σ = 1 := hω_d.2
    rw [htr, mul_one]
  have hXX_im : (twoCopyEval ρ_prod (X_locᴴ * X_loc)).im = 0 :=
    (twoCopyEval_pos hρ_prod_dens.1 (Matrix.posSemidef_conjTranspose_mul_self X_loc)).1
  have hZZ_im : (twoCopyEval ρ_prod ((Z_loc spec.p)ᴴ * Z_loc spec.p)).im = 0 :=
    (twoCopyEval_pos hρ_prod_dens.1 (Matrix.posSemidef_conjTranspose_mul_self (Z_loc spec.p))).1
  by_contra hno
  push Not at hno
  let mSeq : ℕ → ℕ := fun j => K_z + 1 + j
  let sSeq : ℕ → ℕ := fun j => Nat.pair k (mSeq j)
  have hm_ge_Kz : ∀ j, K_z ≤ mSeq j := fun j => by dsimp only [mSeq]; omega
  have hm_gt_r : ∀ j, spec.r < mSeq j := fun j => by dsimp only [mSeq, K_z]; omega
  have hm_ge_k : ∀ j, k ≤ mSeq j := fun j => by dsimp only [mSeq, K_z]; omega
  have hs_ge_m : ∀ j, mSeq j ≤ sSeq j := fun j => by
    dsimp only [sSeq]; unfold Nat.pair; split_ifs <;> nlinarith
  -- At every `j`, `canonicalEncodeThresholdLower` fails at `sSeq j`, so OUR `X` fails for some `pHat ∈ name.box (sSeq j)`:
  have hfail : ∀ j : ℕ,
      ∃ pHat : LocalObs spec.d spec.r,
        (∀ σ τ, (name.box (sSeq j) σ τ).Mem (pHat σ τ)) ∧
        pHat.IsHermitian ∧
        ((∃ η : TwoCopyObs spec.d (mSeq j + (2 * mSeq j + 1) + mSeq j),
            AdmissibleEta spec.d spec.r (mSeq j) spec.hr (le_of_lt (hm_gt_r j)) pHat η ∧
            ¬ (a ^ 2 < (twoCopyEval η ((embedTwoWindow (hm_ge_k j) X)ᴴ * embedTwoWindow (hm_ge_k j) X)).re ∧
               (twoCopyEval η ((embedTwoWindow (hm_ge_k j) X)ᴴ * embedTwoWindow (hm_ge_k j) X)).re < c ^ 2 ∧
               (twoCopyEval η ((twoWindowZ spec.d spec.r k (mSeq j) spec.hr (le_of_lt (hm_gt_r j)) (hm_ge_k j) pHat X)ᴴ *
                 twoWindowZ spec.d spec.r k (mSeq j) spec.hr (le_of_lt (hm_gt_r j)) (hm_ge_k j) pHat X)).re < e ^ 2)) ∨
         (∃ (α : LocalObs spec.d (mSeq j + (2 * mSeq j + 1) + mSeq j))
            (C_ν : ChoiMatrix (Fin (mSeq j + (2 * mSeq j + 1) + mSeq j) → Fin spec.d) (Fin 2)),
            IsDensityMatrix α ∧
            SatisfiesEq14 spec.d spec.r (mSeq j) spec.hr (le_of_lt (hm_gt_r j)) pHat α 0 ∧
            AdmissibleNu spec.d spec.r (mSeq j) spec.hr (le_of_lt (hm_gt_r j)) pHat (l : ℝ) C_ν ∧
            ¬ ((stateTensorChoi α C_ν ((embedTwoWindow (hm_ge_k j) X)ᴴ * embedTwoWindow (hm_ge_k j) X) -
                  ((a ^ 2 : ℝ) : ℂ) • 1).PosDef ∧
               (((c ^ 2 : ℝ) : ℂ) • 1 -
                  stateTensorChoi α C_ν ((embedTwoWindow (hm_ge_k j) X)ᴴ * embedTwoWindow (hm_ge_k j) X)).PosDef ∧
               (((e ^ 2 : ℝ) : ℂ) • 1 -
                  stateTensorChoi α C_ν ((twoWindowZ spec.d spec.r k (mSeq j) spec.hr (le_of_lt (hm_gt_r j)) (hm_ge_k j) pHat X)ᴴ *
                    twoWindowZ spec.d spec.r k (mSeq j) spec.hr (le_of_lt (hm_gt_r j)) (hm_ge_k j) pHat X)).PosDef))) := by
    intro j
    have hnot_ex : ¬ (∃ m₂ φ, canonicalEncodeThresholdLower spec.d spec.r (name.box (sSeq j)) l q (sSeq j) = some (m₂, φ) ∧
        φ.Holds (fun _ => 0)) := by
      rintro ⟨m₂, φ, heq, hholds⟩
      exact absurd ((rcf.sound_complete φ).mpr hholds) (hno (sSeq j) m₂ φ heq)
    rw [canonicalEncodeThresholdLower_holds_iff] at hnot_ex
    dsimp only [sSeq] at hnot_ex
    have hpair_eq : Nat.unpair (Nat.pair k (mSeq j)) = (k, mSeq j) := Nat.unpair_pair k (mSeq j)
    generalize Nat.unpair (Nat.pair k (mSeq j)) = uv at hnot_ex hpair_eq
    subst hpair_eq
    dsimp only at hnot_ex
    have hnot_X : ¬ (∀ pHat : LocalObs spec.d spec.r,
        (∀ σ τ, (name.box (Nat.pair k (mSeq j)) σ τ).Mem (pHat σ τ)) →
        pHat.IsHermitian →
        (∀ η : TwoCopyObs spec.d (mSeq j + (2 * mSeq j + 1) + mSeq j),
          AdmissibleEta spec.d spec.r (mSeq j) spec.hr (le_of_lt (hm_gt_r j)) pHat η →
          a ^ 2 < (twoCopyEval η ((embedTwoWindow (hm_ge_k j) X)ᴴ * embedTwoWindow (hm_ge_k j) X)).re ∧
          (twoCopyEval η ((embedTwoWindow (hm_ge_k j) X)ᴴ * embedTwoWindow (hm_ge_k j) X)).re < c ^ 2 ∧
          (twoCopyEval η ((twoWindowZ spec.d spec.r k (mSeq j) spec.hr (le_of_lt (hm_gt_r j)) (hm_ge_k j) pHat X)ᴴ *
            twoWindowZ spec.d spec.r k (mSeq j) spec.hr (le_of_lt (hm_gt_r j)) (hm_ge_k j) pHat X)).re < e ^ 2) ∧
        (∀ (α : LocalObs spec.d (mSeq j + (2 * mSeq j + 1) + mSeq j))
           (C_ν : ChoiMatrix (Fin (mSeq j + (2 * mSeq j + 1) + mSeq j) → Fin spec.d) (Fin 2)),
          IsDensityMatrix α →
          SatisfiesEq14 spec.d spec.r (mSeq j) spec.hr (le_of_lt (hm_gt_r j)) pHat α 0 →
          AdmissibleNu spec.d spec.r (mSeq j) spec.hr (le_of_lt (hm_gt_r j)) pHat (l : ℝ) C_ν →
          (stateTensorChoi α C_ν ((embedTwoWindow (hm_ge_k j) X)ᴴ * embedTwoWindow (hm_ge_k j) X) -
            ((a ^ 2 : ℝ) : ℂ) • 1).PosDef ∧
          (((c ^ 2 : ℝ) : ℂ) • 1 -
            stateTensorChoi α C_ν ((embedTwoWindow (hm_ge_k j) X)ᴴ * embedTwoWindow (hm_ge_k j) X)).PosDef ∧
          (((e ^ 2 : ℝ) : ℂ) • 1 -
            stateTensorChoi α C_ν ((twoWindowZ spec.d spec.r k (mSeq j) spec.hr (le_of_lt (hm_gt_r j)) (hm_ge_k j) pHat X)ᴴ *
              twoWindowZ spec.d spec.r k (mSeq j) spec.hr (le_of_lt (hm_gt_r j)) (hm_ge_k j) pHat X)).PosDef)) := by
      intro hall
      apply hnot_ex
      exact ⟨spec.hd, spec.hr, hm_gt_r j, hm_ge_k j, hl, hlq, X, hall⟩
    push Not at hnot_X
    rcases hnot_X with ⟨pHat, hmem, hpH, hor⟩
    refine ⟨pHat, hmem, hpH, ?_⟩
    by_cases h1 : ∀ η : TwoCopyObs spec.d (mSeq j + (2 * mSeq j + 1) + mSeq j),
        AdmissibleEta spec.d spec.r (mSeq j) spec.hr (le_of_lt (hm_gt_r j)) pHat η →
        a ^ 2 < (twoCopyEval η ((embedTwoWindow (hm_ge_k j) X)ᴴ * embedTwoWindow (hm_ge_k j) X)).re ∧
        (twoCopyEval η ((embedTwoWindow (hm_ge_k j) X)ᴴ * embedTwoWindow (hm_ge_k j) X)).re < c ^ 2 ∧
        (twoCopyEval η ((twoWindowZ spec.d spec.r k (mSeq j) spec.hr (le_of_lt (hm_gt_r j)) (hm_ge_k j) pHat X)ᴴ *
          twoWindowZ spec.d spec.r k (mSeq j) spec.hr (le_of_lt (hm_gt_r j)) (hm_ge_k j) pHat X)).re < e ^ 2
    · right
      rcases hor h1 with ⟨α, C_ν, hα, h14, hν, hfail2⟩
      exact ⟨α, C_ν, hα, h14, hν, fun h => hfail2 h.1 h.2.1 h.2.2⟩
    · left
      push Not at h1
      rcases h1 with ⟨η, hη, hfail1⟩
      exact ⟨η, hη, fun h => by linarith [hfail1 h.1 h.2.1, h.2.2]⟩
  choose pSeq hp_mem hp_herm hbranch using hfail
  -- Either the `η` branch fails frequently or the `(α, C_ν)` branch fails frequently:
  by_cases hfreq_eta : ∀ N : ℕ, ∃ j ≥ N,
      ∃ η : TwoCopyObs spec.d (mSeq j + (2 * mSeq j + 1) + mSeq j),
        AdmissibleEta spec.d spec.r (mSeq j) spec.hr (le_of_lt (hm_gt_r j)) (pSeq j) η ∧
        ¬ (a ^ 2 < (twoCopyEval η ((embedTwoWindow (hm_ge_k j) X)ᴴ * embedTwoWindow (hm_ge_k j) X)).re ∧
           (twoCopyEval η ((embedTwoWindow (hm_ge_k j) X)ᴴ * embedTwoWindow (hm_ge_k j) X)).re < c ^ 2 ∧
           (twoCopyEval η ((twoWindowZ spec.d spec.r k (mSeq j) spec.hr (le_of_lt (hm_gt_r j)) (hm_ge_k j) (pSeq j) X)ᴴ *
             twoWindowZ spec.d spec.r k (mSeq j) spec.hr (le_of_lt (hm_gt_r j)) (hm_ge_k j) (pSeq j) X)).re < e ^ 2)
  · -- Case 1: `η` branch fails along a strictly increasing subsequence `idx`:
    obtain ⟨idx, hidx_strict, hidx_eta⟩ := strictMono_subseq_of_frequently hfreq_eta
    choose ηSeq hη_adm hη_fail using hidx_eta
    have hm_idx_top : Tendsto (fun n => mSeq (idx n)) atTop atTop :=
      (Filter.tendsto_atTop_atTop.mpr (fun b => ⟨b, fun j hj => by omega⟩)).comp
        hidx_strict.tendsto_atTop
    have hs_idx_top : Tendsto (fun n => sSeq (idx n)) atTop atTop :=
      tendsto_atTop_mono (fun n => hs_ge_m (idx n)) hm_idx_top
    have hp_idx_lim : Tendsto (fun n => pSeq (idx n)) atTop (nhds spec.p) :=
      box_subseq_tendsto_spec_p spec name hname (fun n => sSeq (idx n)) hs_idx_top
        (fun n => pSeq (idx n)) (fun n => hp_mem (idx n))
    obtain ⟨φ, hφ_strict, hφ_lim⟩ :=
      twoCopy_diagonal_compactness spec ω hω huniq hpure
        (fun n => mSeq (idx n)) (fun n => le_of_lt (hm_gt_r (idx n))) hm_idx_top
        (fun n => pSeq (idx n)) hp_idx_lim ηSeq hη_adm
    have hR_lim : Tendsto (fun n =>
        restrictTwoCopy (2 * mSeq (idx (φ n)) - K_z) (by have := hm_ge_Kz (idx (φ n)); omega) (ηSeq (φ n)))
        atTop (nhds ρ_prod) := by
      refine (hφ_lim K_z).congr (fun n => ?_)
      rw [dif_pos (hm_ge_Kz (idx (φ n)))]
    have hZ_lim : Tendsto (fun n => Z_loc (pSeq (idx (φ n)))) atTop (nhds (Z_loc spec.p)) :=
      (localTwoWindowZ_continuous spec.d spec.r k spec.hr X).continuousAt.tendsto.comp
        (hp_idx_lim.comp hφ_strict.tendsto_atTop)
    have htwoCopy_cont : Continuous (fun p : TwoCopyObs spec.d (2 * K_z + 1) × TwoCopyObs spec.d (2 * K_z + 1) =>
        (twoCopyEval p.1 p.2).re) := by
      refine Complex.continuous_re.comp ?_
      unfold twoCopyEval Matrix.trace
      simp only [Matrix.diag_apply, Matrix.mul_apply]
      exact continuous_finset_sum _ (fun σ _ => continuous_finset_sum _ (fun τ _ =>
        ((show Continuous (fun M : TwoCopyObs spec.d (2 * K_z + 1) => M σ τ) from
          (continuous_apply τ).comp (continuous_apply σ)).comp continuous_fst).mul
        ((show Continuous (fun M : TwoCopyObs spec.d (2 * K_z + 1) => M τ σ) from
          (continuous_apply σ).comp (continuous_apply τ)).comp continuous_snd)))
    have hXX_lim : Tendsto (fun n =>
        (twoCopyEval (ηSeq (φ n)) ((embedTwoWindow (hm_ge_k (idx (φ n))) X)ᴴ *
          embedTwoWindow (hm_ge_k (idx (φ n))) X)).re)
        atTop (nhds (twoCopyEval ρ_prod (X_locᴴ * X_loc)).re) := by
      have h1 := htwoCopy_cont.continuousAt.tendsto.comp (hR_lim.prodMk_nhds (tendsto_const_nhds (x := X_locᴴ * X_loc)))
      refine h1.congr (fun n => ?_)
      dsimp only [Function.comp_def]
      congr 1
      rw [twoCopyEval_restrictTwoCopy, embedTwoCopySub_mul, ← embedTwoCopySub_conjTranspose,
        embedTwoWindow_eq_embedTwoCopySub]
      have hXe : embedTwoCopySub (len := 2 * K_z + 1)
            (N := mSeq (idx (φ n)) + (2 * mSeq (idx (φ n)) + 1) + mSeq (idx (φ n)))
            (2 * mSeq (idx (φ n)) - K_z)
            (by have := hm_ge_Kz (idx (φ n)); omega) X_loc =
          embedTwoCopySub (len := 2 * k + 1)
            (N := mSeq (idx (φ n)) + (2 * mSeq (idx (φ n)) + 1) + mSeq (idx (φ n)))
            (2 * mSeq (idx (φ n)) - k)
            (by have := hm_ge_k (idx (φ n)); omega) X := by
        dsimp only [X_loc]; rw [embedTwoCopySub_comp]
        have hkm' : k + spec.r ≤ mSeq (idx (φ n)) := hm_ge_Kz (idx (φ n))
        exact embedTwoCopySub_congr (len := 2 * k + 1) (by dsimp only [K_z]; omega)
          (by dsimp only [K_z]; omega) (by omega) X
      rw [hXe]
    have hZZ_lim : Tendsto (fun n =>
        (twoCopyEval (ηSeq (φ n))
          ((twoWindowZ spec.d spec.r k (mSeq (idx (φ n))) spec.hr (le_of_lt (hm_gt_r (idx (φ n))))
              (hm_ge_k (idx (φ n))) (pSeq (idx (φ n))) X)ᴴ *
           twoWindowZ spec.d spec.r k (mSeq (idx (φ n))) spec.hr (le_of_lt (hm_gt_r (idx (φ n))))
              (hm_ge_k (idx (φ n))) (pSeq (idx (φ n))) X)).re)
        atTop (nhds (twoCopyEval ρ_prod ((Z_loc spec.p)ᴴ * Z_loc spec.p)).re) := by
      have hZH_lim : Tendsto (fun n => (Z_loc (pSeq (idx (φ n))))ᴴ * Z_loc (pSeq (idx (φ n))))
          atTop (nhds ((Z_loc spec.p)ᴴ * Z_loc spec.p)) := by
        have hct : Continuous (fun M : TwoCopyObs spec.d (2 * K_z + 1) => Mᴴ) :=
          continuous_pi (fun σ => continuous_pi (fun τ =>
            continuous_star.comp ((continuous_apply σ).comp (continuous_apply τ))))
        exact (hct.continuousAt.tendsto.comp hZ_lim).mul hZ_lim
      have h1 := htwoCopy_cont.continuousAt.tendsto.comp (hR_lim.prodMk_nhds hZH_lim)
      refine h1.congr (fun n => ?_)
      dsimp only [Function.comp_def]
      congr 1
      rw [twoCopyEval_restrictTwoCopy, embedTwoCopySub_mul, ← embedTwoCopySub_conjTranspose]
      dsimp only [Z_loc]
      have hZeq := twoWindowZ_eq_embedTwoCopySub_local spec.hr (hm_ge_Kz (idx (φ n))) (pSeq (idx (φ n))) X
      rw [← hZeq]
    have hev1 : ∀ᶠ n in atTop,
        a ^ 2 < (twoCopyEval (ηSeq (φ n)) ((embedTwoWindow (hm_ge_k (idx (φ n))) X)ᴴ *
          embedTwoWindow (hm_ge_k (idx (φ n))) X)).re :=
      hXX_lim.eventually (Ioi_mem_nhds ha_lt)
    have hev2 : ∀ᶠ n in atTop,
        (twoCopyEval (ηSeq (φ n)) ((embedTwoWindow (hm_ge_k (idx (φ n))) X)ᴴ *
          embedTwoWindow (hm_ge_k (idx (φ n))) X)).re < c ^ 2 :=
      hXX_lim.eventually (Iio_mem_nhds hc_lt)
    have hev3 : ∀ᶠ n in atTop,
        (twoCopyEval (ηSeq (φ n))
          ((twoWindowZ spec.d spec.r k (mSeq (idx (φ n))) spec.hr (le_of_lt (hm_gt_r (idx (φ n))))
              (hm_ge_k (idx (φ n))) (pSeq (idx (φ n))) X)ᴴ *
           twoWindowZ spec.d spec.r k (mSeq (idx (φ n))) spec.hr (le_of_lt (hm_gt_r (idx (φ n))))
              (hm_ge_k (idx (φ n))) (pSeq (idx (φ n))) X)).re < e ^ 2 :=
      hZZ_lim.eventually (Iio_mem_nhds he_lt)
    obtain ⟨n, hn1, hn2, hn3⟩ := (hev1.and (hev2.and hev3)).exists
    exact hη_fail (φ n) ⟨hn1, hn2, hn3⟩
  · -- Case 2: `η` branch fails only finitely often, so `(α, C_ν)` branch fails for all `j ≥ N₀`!
    push Not at hfreq_eta
    rcases hfreq_eta with ⟨N₀, hN₀⟩
    have hnu_all : ∀ n : ℕ,
        ∃ (α : LocalObs spec.d (mSeq (n + N₀) + (2 * mSeq (n + N₀) + 1) + mSeq (n + N₀)))
          (C_ν : ChoiMatrix (Fin (mSeq (n + N₀) + (2 * mSeq (n + N₀) + 1) + mSeq (n + N₀)) → Fin spec.d) (Fin 2)),
          IsDensityMatrix α ∧
          SatisfiesEq14 spec.d spec.r (mSeq (n + N₀)) spec.hr (le_of_lt (hm_gt_r (n + N₀))) (pSeq (n + N₀)) α 0 ∧
          AdmissibleNu spec.d spec.r (mSeq (n + N₀)) spec.hr (le_of_lt (hm_gt_r (n + N₀))) (pSeq (n + N₀)) (l : ℝ) C_ν ∧
          ¬ ((stateTensorChoi α C_ν ((embedTwoWindow (hm_ge_k (n + N₀)) X)ᴴ * embedTwoWindow (hm_ge_k (n + N₀)) X) -
                ((a ^ 2 : ℝ) : ℂ) • 1).PosDef ∧
             (((c ^ 2 : ℝ) : ℂ) • 1 -
                stateTensorChoi α C_ν ((embedTwoWindow (hm_ge_k (n + N₀)) X)ᴴ * embedTwoWindow (hm_ge_k (n + N₀)) X)).PosDef ∧
             (((e ^ 2 : ℝ) : ℂ) • 1 -
                stateTensorChoi α C_ν ((twoWindowZ spec.d spec.r k (mSeq (n + N₀)) spec.hr (le_of_lt (hm_gt_r (n + N₀))) (hm_ge_k (n + N₀)) (pSeq (n + N₀)) X)ᴴ *
                  twoWindowZ spec.d spec.r k (mSeq (n + N₀)) spec.hr (le_of_lt (hm_gt_r (n + N₀))) (hm_ge_k (n + N₀)) (pSeq (n + N₀)) X)).PosDef) := by
      intro n
      rcases hbranch (n + N₀) with h_eta | h_nu
      · rcases h_eta with ⟨η, hη, hbad⟩
        exact absurd (hN₀ (n + N₀) (Nat.le_add_left N₀ n) η hη) hbad
      · exact h_nu
    choose αSeq CSeq hα_dens hα_eq14 hC_adm hnu_fail using hnu_all
    have hm_top1 : Tendsto (fun n => mSeq (n + N₀)) atTop atTop :=
      (Filter.tendsto_atTop_atTop.mpr (fun b => ⟨b, fun j hj => by omega⟩)).comp
        (tendsto_add_atTop_nat N₀)
    have hs_top1 : Tendsto (fun n => sSeq (n + N₀)) atTop atTop :=
      tendsto_atTop_mono (fun n => hs_ge_m (n + N₀)) hm_top1
    have hp_lim1 : Tendsto (fun n => pSeq (n + N₀)) atTop (nhds spec.p) :=
      box_subseq_tendsto_spec_p spec name hname (fun n => sSeq (n + N₀)) hs_top1
        (fun n => pSeq (n + N₀)) (fun n => hp_mem (n + N₀))
    -- Extract subsequence `φ₁` where `α` converges to `ω`:
    obtain ⟨ω₀, φ₁, hφ₁_strict, hω₀_gs, _, hφ₁_conv⟩ :=
      diagonal_compactness_eq14_with_subseq spec 0 le_rfl
        (fun n => mSeq (n + N₀)) (fun n => le_of_lt (hm_gt_r (n + N₀))) hm_top1
        (fun n => pSeq (n + N₀)) hp_lim1 αSeq hα_dens hα_eq14
    have hω₀_eq : ω₀ = ω := groundState_eq_of_unique huniq hω₀_gs hω
    let m₀ := max spec.r K_z
    obtain ⟨k₀, hm_shift, _, hβ_lim⟩ := hφ₁_conv m₀ (le_max_left _ _)
    rw [hω₀_eq] at hβ_lim
    -- Extract further subsequence `φ₂` where `C_ν` converges to `ν_inf` with both diagonals `= ω`, hence `ω • I_2`!
    let idx1 (n : ℕ) : ℕ := φ₁ (n + k₀)
    have hidx1_strict : StrictMono idx1 := hφ₁_strict.comp (strictMono_nat_of_lt_succ (fun n => by omega))
    obtain ⟨φ₂, ν_inf, hφ₂_strict, hν_conv, hν_gs0, hν_gs1⟩ :=
      nu_limit_diagonals_groundState spec (l : ℝ)
        (fun n => mSeq (idx1 n + N₀)) (fun n => le_of_lt (hm_gt_r (idx1 n + N₀)))
        (hm_top1.comp hidx1_strict.tendsto_atTop)
        (fun n => pSeq (idx1 n + N₀)) (hp_lim1.comp hidx1_strict.tendsto_atTop)
        (fun n => CSeq (idx1 n)) (fun n => hC_adm (idx1 n))
    have hν_pol : ∀ (a' : ℤ) (len' : ℕ) (A : LocalObs spec.d len'),
        ν_inf.eval a' len' A = ω.eval a' len' A • (1 : Matrix (Fin 2) (Fin 2) ℂ) :=
      pure_ucp_polarization hpure ν_inf (groundState_eq_of_unique huniq hν_gs0 hω)
        (groundState_eq_of_unique huniq hν_gs1 hω)
    let jIdx (n : ℕ) : ℕ := idx1 (φ₂ n)
    have hα_res_lim : Tendsto (fun n =>
        restrictSubinterval (2 * mSeq (jIdx n + N₀) - K_z) (by have := hm_ge_Kz (jIdx n + N₀); omega)
          (αSeq (jIdx n)))
        atTop (nhds (stateDensityMatrix ω (-(K_z : ℤ)) (2 * K_z + 1))) := by
      have hres_cont : Continuous (fun β : LocalObs spec.d (m₀ + (2 * m₀ + 1) + m₀) =>
          restrictSubinterval (2 * m₀ - K_z) (by dsimp only [m₀]; omega : (2 * m₀ - K_z) + (2 * K_z + 1) ≤ m₀ + (2 * m₀ + 1) + m₀) β) :=
        continuous_pi (fun σ => continuous_pi (fun τ =>
          continuous_finset_sum _ (fun env _ => (continuous_apply _).comp (continuous_apply _))))
      have h1 := (hres_cont.continuousAt.tendsto.comp hβ_lim).comp hφ₂_strict.tendsto_atTop
      have htarget : restrictSubinterval (2 * m₀ - K_z) (by dsimp only [m₀]; omega)
          (stateDensityMatrix ω (-(2 * (m₀ : ℤ))) (m₀ + (2 * m₀ + 1) + m₀)) =
          stateDensityMatrix ω (-(K_z : ℤ)) (2 * K_z + 1) := by
        rw [restrictSubinterval_stateDensityMatrix]
        have ha : -(2 * (m₀ : ℤ)) + ((2 * m₀ - K_z : ℕ) : ℤ) = -(K_z : ℤ) := by dsimp only [m₀]; omega
        rw [ha]
      rw [htarget] at h1
      refine h1.congr (fun n => ?_)
      dsimp only [Function.comp_def, jIdx, idx1]
      ext σ τ
      rw [← densityEval_single (restrictSubinterval _ _ (restrictSubinterval _ _ _)) σ τ,
        ← densityEval_single (restrictSubinterval _ _ _) σ τ,
        densityEval_restrictSubinterval, densityEval_restrictSubinterval,
        densityEval_restrictSubinterval, embedSubinterval_comp]
      congr 1; exact embedSubinterval_congr (by have := hm_shift (φ₂ n); dsimp only [m₀] at *; omega) _ _ _
    have hC_apply_lim : ∀ B : LocalObs spec.d (2 * K_z + 1),
        Tendsto (fun n =>
          applyUCPChoi (restrictChoi (2 * mSeq (jIdx n + N₀) - K_z) (by have := hm_ge_Kz (jIdx n + N₀); omega)
            (CSeq (jIdx n))) B)
          atTop (nhds (ω.eval (-(K_z : ℤ)) (2 * K_z + 1) B • (1 : Matrix (Fin 2) (Fin 2) ℂ))) := by
      intro B
      have h1 := hν_conv K_z B
      rw [hν_pol] at h1
      refine h1.congr (fun n => ?_)
      dsimp only [jIdx]
      rw [dif_pos (hm_ge_Kz (idx1 (φ₂ n) + N₀)), applyUCPChoi_restrictChoi]
    -- Show `stateTensorChoi (restrict α) (restrict C) Y_n → twoCopyEval ρ_prod Y_lim • 1` for ANY `Y_n → Y_lim`!
    have hSTC_lim : ∀ (Yseq : ℕ → TwoCopyObs spec.d (2 * K_z + 1)) (Ylim : TwoCopyObs spec.d (2 * K_z + 1)),
        Tendsto Yseq atTop (nhds Ylim) →
        Tendsto (fun n =>
          stateTensorChoi
            (restrictSubinterval (2 * mSeq (jIdx n + N₀) - K_z) (by have := hm_ge_Kz (jIdx n + N₀); omega) (αSeq (jIdx n)))
            (restrictChoi (2 * mSeq (jIdx n + N₀) - K_z) (by have := hm_ge_Kz (jIdx n + N₀); omega) (CSeq (jIdx n)))
            (Yseq n))
          atTop (nhds (twoCopyEval ρ_prod Ylim • (1 : Matrix (Fin 2) (Fin 2) ℂ))) := by
      intro Yseq Ylim hY
      refine tendsto_pi_nhds.mpr (fun a' => tendsto_pi_nhds.mpr (fun b' => ?_))
      have hterm : Tendsto (fun n =>
          ∑ σ₁, ∑ τ₁, ∑ σ₂, ∑ τ₂,
            restrictSubinterval (2 * mSeq (jIdx n + N₀) - K_z) (by have := hm_ge_Kz (jIdx n + N₀); omega)
              (αSeq (jIdx n)) τ₁ σ₁ *
            Yseq n (σ₁, σ₂) (τ₁, τ₂) *
            applyUCPChoi (restrictChoi (2 * mSeq (jIdx n + N₀) - K_z) (by have := hm_ge_Kz (jIdx n + N₀); omega)
              (CSeq (jIdx n))) (Matrix.single σ₂ τ₂ 1) a' b')
          atTop (nhds (
          ∑ σ₁, ∑ τ₁, ∑ σ₂, ∑ τ₂,
            stateDensityMatrix ω (-(K_z : ℤ)) (2 * K_z + 1) τ₁ σ₁ *
            Ylim (σ₁, σ₂) (τ₁, τ₂) *
            (ω.eval (-(K_z : ℤ)) (2 * K_z + 1) (Matrix.single σ₂ τ₂ 1) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) a' b')) := by
        refine tendsto_finset_sum _ (fun σ₁ _ => tendsto_finset_sum _ (fun τ₁ _ =>
          tendsto_finset_sum _ (fun σ₂ _ => tendsto_finset_sum _ (fun τ₂ _ => ?_))))
        have h1 := tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hα_res_lim τ₁) σ₁
        have h2 := tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hY (σ₁, σ₂)) (τ₁, τ₂)
        have h3 := tendsto_pi_nhds.mp (tendsto_pi_nhds.mp (hC_apply_lim (Matrix.single σ₂ τ₂ 1)) a') b'
        exact (h1.mul h2).mul h3
      have htarget_eq :
          (∑ σ₁, ∑ τ₁, ∑ σ₂, ∑ τ₂,
            stateDensityMatrix ω (-(K_z : ℤ)) (2 * K_z + 1) τ₁ σ₁ *
            Ylim (σ₁, σ₂) (τ₁, τ₂) *
            (ω.eval (-(K_z : ℤ)) (2 * K_z + 1) (Matrix.single σ₂ τ₂ 1) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) a' b') =
          (twoCopyEval ρ_prod Ylim • (1 : Matrix (Fin 2) (Fin 2) ℂ)) a' b' := by
        simp only [Matrix.smul_apply, smul_eq_mul]
        have hω_single : ∀ σ₂ τ₂, ω.eval (-(K_z : ℤ)) (2 * K_z + 1) (Matrix.single σ₂ τ₂ 1) =
            stateDensityMatrix ω (-(K_z : ℤ)) (2 * K_z + 1) τ₂ σ₂ := by
          intro σ₂ τ₂
          rw [← densityEval_stateDensityMatrix, densityEval_single]
        simp_rw [hω_single]
        unfold twoCopyEval Matrix.trace
        simp only [Matrix.diag_apply, Matrix.mul_apply]
        dsimp only [ρ_prod]
        simp only [tensorTwoCopy, Finset.sum_mul]
        rw [Fintype.sum_prod_type]
        conv_rhs => arg 2; ext τ₁; arg 2; ext τ₂; rw [Fintype.sum_prod_type]; simp only [Finset.sum_mul]
        conv_rhs => arg 2; ext τ₁; rw [Finset.sum_comm]
        conv_rhs => rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun σ₁ _ => Finset.sum_congr rfl (fun τ₁ _ => ?_))
        conv_rhs => rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun σ₂ _ => Finset.sum_congr rfl (fun τ₂ _ => by ring))
      rw [htarget_eq] at hterm
      refine hterm.congr (fun n => (stateTensorChoi_expand_applyUCPChoi _ _ _ a' b').symm)
    have hMXX_lim : Tendsto (fun n =>
        stateTensorChoi (αSeq (jIdx n)) (CSeq (jIdx n))
          ((embedTwoWindow (hm_ge_k (jIdx n + N₀)) X)ᴴ * embedTwoWindow (hm_ge_k (jIdx n + N₀)) X))
        atTop (nhds (twoCopyEval ρ_prod (X_locᴴ * X_loc) • (1 : Matrix (Fin 2) (Fin 2) ℂ))) := by
      refine (hSTC_lim (fun _ => X_locᴴ * X_loc) (X_locᴴ * X_loc) tendsto_const_nhds).congr (fun n => ?_)
      rw [← stateTensorChoi_embedTwoCopySub, embedTwoCopySub_mul, ← embedTwoCopySub_conjTranspose,
        embedTwoWindow_eq_embedTwoCopySub]
      have hXe : embedTwoCopySub (len := 2 * K_z + 1)
            (N := mSeq (jIdx n + N₀) + (2 * mSeq (jIdx n + N₀) + 1) + mSeq (jIdx n + N₀))
            (2 * mSeq (jIdx n + N₀) - K_z)
            (by have := hm_ge_Kz (jIdx n + N₀); omega) X_loc =
          embedTwoCopySub (len := 2 * k + 1)
            (N := mSeq (jIdx n + N₀) + (2 * mSeq (jIdx n + N₀) + 1) + mSeq (jIdx n + N₀))
            (2 * mSeq (jIdx n + N₀) - k)
            (by have := hm_ge_k (jIdx n + N₀); omega) X := by
        dsimp only [X_loc]; rw [embedTwoCopySub_comp]
        have hkm' : k + spec.r ≤ mSeq (jIdx n + N₀) := hm_ge_Kz (jIdx n + N₀)
        exact embedTwoCopySub_congr (len := 2 * k + 1) (by dsimp only [K_z]; omega)
          (by dsimp only [K_z]; omega) (by omega) X
      rw [hXe]
    have hZ_lim2 : Tendsto (fun n => (Z_loc (pSeq (jIdx n + N₀)))ᴴ * Z_loc (pSeq (jIdx n + N₀)))
        atTop (nhds ((Z_loc spec.p)ᴴ * Z_loc spec.p)) := by
      have hct : Continuous (fun M : TwoCopyObs spec.d (2 * K_z + 1) => Mᴴ) :=
        continuous_pi (fun σ => continuous_pi (fun τ =>
          continuous_star.comp ((continuous_apply σ).comp (continuous_apply τ))))
      have hz := (localTwoWindowZ_continuous spec.d spec.r k spec.hr X).continuousAt.tendsto.comp
        ((hp_lim1.comp hidx1_strict.tendsto_atTop).comp hφ₂_strict.tendsto_atTop)
      exact (hct.continuousAt.tendsto.comp hz).mul hz
    have hMZZ_lim : Tendsto (fun n =>
        stateTensorChoi (αSeq (jIdx n)) (CSeq (jIdx n))
          ((twoWindowZ spec.d spec.r k (mSeq (jIdx n + N₀)) spec.hr (le_of_lt (hm_gt_r (jIdx n + N₀)))
              (hm_ge_k (jIdx n + N₀)) (pSeq (jIdx n + N₀)) X)ᴴ *
           twoWindowZ spec.d spec.r k (mSeq (jIdx n + N₀)) spec.hr (le_of_lt (hm_gt_r (jIdx n + N₀)))
              (hm_ge_k (jIdx n + N₀)) (pSeq (jIdx n + N₀)) X))
        atTop (nhds (twoCopyEval ρ_prod ((Z_loc spec.p)ᴴ * Z_loc spec.p) • (1 : Matrix (Fin 2) (Fin 2) ℂ))) := by
      refine (hSTC_lim _ _ hZ_lim2).congr (fun n => ?_)
      rw [← stateTensorChoi_embedTwoCopySub, embedTwoCopySub_mul, ← embedTwoCopySub_conjTranspose]
      dsimp only [Z_loc]
      have hZeq := twoWindowZ_eq_embedTwoCopySub_local spec.hr (hm_ge_Kz (jIdx n + N₀)) (pSeq (jIdx n + N₀)) X
      rw [← hZeq]
    have hXX_eqR : twoCopyEval ρ_prod (X_locᴴ * X_loc) = ((twoCopyEval ρ_prod (X_locᴴ * X_loc)).re : ℂ) :=
      Complex.ext rfl (by simp [hXX_im])
    have hZZ_eqR : twoCopyEval ρ_prod ((Z_loc spec.p)ᴴ * Z_loc spec.p) =
        ((twoCopyEval ρ_prod ((Z_loc spec.p)ᴴ * Z_loc spec.p)).re : ℂ) :=
      Complex.ext rfl (by simp [hZZ_im])
    have hH_sub_smul : ∀ (r : ℝ) (M : Matrix (Fin 2) (Fin 2) ℂ), M.IsHermitian →
        (M - (r : ℂ) • 1).IsHermitian ∧ ((r : ℂ) • 1 - M).IsHermitian := by
      intro r M hM
      have h1 : ((r : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)).IsHermitian := by
        rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
          Complex.star_def, Complex.conj_ofReal]
      exact ⟨hM.sub h1, h1.sub hM⟩
    have hev1 : ∀ᶠ n in atTop,
        (stateTensorChoi (αSeq (jIdx n)) (CSeq (jIdx n))
          ((embedTwoWindow (hm_ge_k (jIdx n + N₀)) X)ᴴ * embedTwoWindow (hm_ge_k (jIdx n + N₀)) X) -
          ((a ^ 2 : ℝ) : ℂ) • 1).PosDef := by
      refine eventually_posDef_fin2_of_tendsto_scalar
        (fun n => (hH_sub_smul (a ^ 2) _ (stateTensorChoi_hermitian (hα_dens (jIdx n)).1.isHermitian
          (hC_adm (jIdx n)).1.1.isHermitian (Matrix.posSemidef_conjTranspose_mul_self _).isHermitian)).1)
        (sub_pos.mpr ha_lt) ?_
      have h := hMXX_lim.sub (tendsto_const_nhds (x := ((a ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)))
      have hlim_eq : twoCopyEval ρ_prod (X_locᴴ * X_loc) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - ((a ^ 2 : ℝ) : ℂ) • 1 =
          (((twoCopyEval ρ_prod (X_locᴴ * X_loc)).re - a ^ 2 : ℝ) : ℂ) • 1 := by
        rw [hXX_eqR, ← sub_smul]; push_cast; rfl
      rwa [hlim_eq] at h
    have hev2 : ∀ᶠ n in atTop,
        (((c ^ 2 : ℝ) : ℂ) • 1 -
          stateTensorChoi (αSeq (jIdx n)) (CSeq (jIdx n))
            ((embedTwoWindow (hm_ge_k (jIdx n + N₀)) X)ᴴ * embedTwoWindow (hm_ge_k (jIdx n + N₀)) X)).PosDef := by
      refine eventually_posDef_fin2_of_tendsto_scalar
        (fun n => (hH_sub_smul (c ^ 2) _ (stateTensorChoi_hermitian (hα_dens (jIdx n)).1.isHermitian
          (hC_adm (jIdx n)).1.1.isHermitian (Matrix.posSemidef_conjTranspose_mul_self _).isHermitian)).2)
        (sub_pos.mpr hc_lt) ?_
      have h := (tendsto_const_nhds (x := ((c ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ))).sub hMXX_lim
      have hlim_eq : ((c ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - twoCopyEval ρ_prod (X_locᴴ * X_loc) • 1 =
          (((c ^ 2 - (twoCopyEval ρ_prod (X_locᴴ * X_loc)).re : ℝ) : ℂ)) • 1 := by
        rw [hXX_eqR, ← sub_smul]; push_cast; rfl
      rwa [hlim_eq] at h
    have hev3 : ∀ᶠ n in atTop,
        (((e ^ 2 : ℝ) : ℂ) • 1 -
          stateTensorChoi (αSeq (jIdx n)) (CSeq (jIdx n))
            ((twoWindowZ spec.d spec.r k (mSeq (jIdx n + N₀)) spec.hr (le_of_lt (hm_gt_r (jIdx n + N₀)))
                (hm_ge_k (jIdx n + N₀)) (pSeq (jIdx n + N₀)) X)ᴴ *
             twoWindowZ spec.d spec.r k (mSeq (jIdx n + N₀)) spec.hr (le_of_lt (hm_gt_r (jIdx n + N₀)))
                (hm_ge_k (jIdx n + N₀)) (pSeq (jIdx n + N₀)) X)).PosDef := by
      refine eventually_posDef_fin2_of_tendsto_scalar
        (fun n => (hH_sub_smul (e ^ 2) _ (stateTensorChoi_hermitian (hα_dens (jIdx n)).1.isHermitian
          (hC_adm (jIdx n)).1.1.isHermitian (Matrix.posSemidef_conjTranspose_mul_self _).isHermitian)).2)
        (sub_pos.mpr he_lt) ?_
      have h := (tendsto_const_nhds (x := ((e ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ))).sub hMZZ_lim
      have hlim_eq : ((e ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
          twoCopyEval ρ_prod ((Z_loc spec.p)ᴴ * Z_loc spec.p) • 1 =
          (((e ^ 2 - (twoCopyEval ρ_prod ((Z_loc spec.p)ᴴ * Z_loc spec.p)).re : ℝ) : ℂ)) • 1 := by
        rw [hZZ_eqR, ← sub_smul]; push_cast; rfl
      rwa [hlim_eq] at h
    obtain ⟨n, hn1, hn2, hn3⟩ := (hev1.and (hev2.and hev3)).exists
    exact hnu_fail (jIdx n) ⟨hn1, hn2, hn3⟩

/-- **Unconditional Pure-Mathlib Finite-Dimensional Soundness Extraction for `canonicalEncodeThresholdLower`:**
Given acceptance of `canonicalEncodeThresholdLower` at `(s, m₂)`, a ground state `ω`, and ANY
twisted ring `(n, g)` with `n ≥ 16 * (m₂ + 1)^2` and `ringGap spec n hn g ≤ l`:
produces the explicit thresholds `(a, c, e)` satisfying `tlParam_bounds`, the witness `X` on
`[-k, k]` (`k ≤ m₂`, `r < m₂`), the two orthonormal joint eigenvectors `ψ` of `H_{n,g}` and `T_g`,
and ALL THREE `2×2` `PosDef` Rayleigh bounds for `stateTensorChoi (stateDensityMatrix ω (-2m₂) _) (twoVecCompressionChoi 0 _ ψ)`
as well as the `AdmissibleEta` scalar bounds at `spec.p`! -/
theorem canonical_threshold_lower_soundness_step (rcf : RCFDecider)
    (spec : SpinChainSpec) (name : EntryName spec.d spec.r) (hname : NamesInteraction spec name)
    (ω : InfiniteLineState spec.d) (hω : IsGroundState spec ω)
    (l q : ℚ) (s m₂ : ℕ) (φ : RCFFormula)
    (hcode : canonicalEncodeThresholdLower spec.d spec.r (name.box s) l q s = some (m₂, φ))
    (hacc : rcf.decide φ = true) :
    let a : ℝ := (tlParamA l q : ℝ)
    let c : ℝ := (tlParamC l q : ℝ)
    let e : ℝ := (tlParamE l q : ℝ)
    let k : ℕ := (Nat.unpair s).1
    0 < a ∧ a < 1 ∧ 1 < c ∧ 0 < e ∧ c * (l : ℝ) + 2 * e < a * (q : ℝ) ∧
    ∃ (hrm : spec.r < m₂) (hkm : k ≤ m₂) (X : TwoCopyObs spec.d (2 * k + 1)),
      let Xe := embedTwoWindow hkm X
      let Z := twoWindowZ spec.d spec.r k m₂ spec.hr (le_of_lt hrm) hkm spec.p X
      (∀ η : TwoCopyObs spec.d (m₂ + (2 * m₂ + 1) + m₂),
        AdmissibleEta spec.d spec.r m₂ spec.hr (le_of_lt hrm) spec.p η →
        a ^ 2 < (twoCopyEval η (Xeᴴ * Xe)).re ∧
        (twoCopyEval η (Xeᴴ * Xe)).re < c ^ 2 ∧
        (twoCopyEval η (Zᴴ * Z)).re < e ^ 2) ∧
      (∀ (n : ℕ) (hn1 : 1 ≤ n) (hn : 16 * (m₂ + 1) ^ 2 ≤ n) (g : OnSiteSymmetry spec),
        ringGap spec n hn1 g ≤ (l : ℝ) →
        ∃ (ψ : Fin 2 → (Fin n → Fin spec.d) → ℂ) (lam : Fin 2 → ℂ),
          (∀ i j, star (ψ i) ⬝ᵥ ψ j = if i = j then 1 else 0) ∧
          ringHamiltonian spec n (Nat.lt_of_lt_of_le Nat.zero_lt_one hn1) g *ᵥ ψ 0 =
            (ringGroundEnergy spec n hn1 g : ℂ) • ψ 0 ∧
          ringHamiltonian spec n (Nat.lt_of_lt_of_le Nat.zero_lt_one hn1) g *ᵥ ψ 1 =
            (ringSecondEnergy spec n hn1 g : ℂ) • ψ 1 ∧
          (∀ i, twistedShiftUnitary spec n (Nat.lt_of_lt_of_le Nat.zero_lt_one hn1) g *ᵥ ψ i =
            lam i • ψ i) ∧
          (∀ i, ‖lam i‖ = 1) ∧
          let α := stateDensityMatrix ω (-(2 * (m₂ : ℤ))) (m₂ + (2 * m₂ + 1) + m₂)
          let C_ν := twoVecCompressionChoi 0 (by nlinarith : 0 + (m₂ + (2 * m₂ + 1) + m₂) ≤ n) ψ
          AdmissibleNu spec.d spec.r m₂ spec.hr (le_of_lt hrm) spec.p (l : ℝ) C_ν ∧
          (stateTensorChoi α C_ν (Xeᴴ * Xe) - ((a ^ 2 : ℝ) : ℂ) • 1).PosDef ∧
          (((c ^ 2 : ℝ) : ℂ) • 1 - stateTensorChoi α C_ν (Xeᴴ * Xe)).PosDef ∧
          (((e ^ 2 : ℝ) : ℂ) • 1 - stateTensorChoi α C_ν (Zᴴ * Z)).PosDef) := by
  have hholds := (rcf.sound_complete φ).mp hacc
  have hm₂_eq : m₂ = (Nat.unpair s).2 := by
    unfold canonicalEncodeThresholdLower encodeThresholdLowerCode at hcode
    dsimp only at hcode
    split_ifs at hcode with h
    · simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hcode
      exact hcode.1.symm
    · simp at hcode
  subst hm₂_eq
  obtain ⟨_hd, _hr, hrm, hkm, hl, hlq, X, hX⟩ :=
    (canonicalEncodeThresholdLower_holds_iff spec.d spec.r (name.box s) l q s).mp ⟨_, φ, hcode, hholds⟩
  obtain ⟨ha0, ha1, hc1, he0, hsep⟩ := tlParam_bounds hl hlq
  obtain ⟨heta_spec, hnu_spec⟩ := hX spec.p (hname s) spec.hp_herm
  refine ⟨ha0, ha1, hc1, he0, hsep, hrm, hkm, X, heta_spec, fun n hn1 hn g hgap => ?_⟩
  obtain ⟨ψ, lam, hortho, hψ0, hψ1, hψT, hlam1, hadm⟩ :=
    ring_two_eigenvector_admissible_witness spec (Nat.unpair s).2 (le_of_lt hrm) n hn1 hn g (l : ℝ) hgap
  let α := stateDensityMatrix ω (-(2 * ((Nat.unpair s).2 : ℤ)))
    ((Nat.unpair s).2 + (2 * (Nat.unpair s).2 + 1) + (Nat.unpair s).2)
  have hα_dens : IsDensityMatrix α := stateDensityMatrix_isDensityMatrix ω _ _
  have hα_eq14 : SatisfiesEq14 spec.d spec.r (Nat.unpair s).2 spec.hr (le_of_lt hrm) spec.p α 0 :=
    line_state_satisfies_eq14 spec ω hω 0
      (Real.sInf_nonneg (fun v hv => by
        rcases hv with ⟨a', len', Y, hvar, rfl⟩
        exact div_nonneg (hω a' len' Y).2 (le_of_lt hvar)))
      (Nat.unpair s).2 (le_of_lt hrm)
  obtain ⟨hpd1, hpd2, hpd3⟩ := hnu_spec α _ hα_dens hα_eq14 hadm
  exact ⟨ψ, lam, hortho, hψ0, hψ1, hψT, hlam1, hadm, hpd1, hpd2, hpd3⟩

/-! ### Part 5: Purity from Ground-State Face Property & Corrected Second-Coordinate Forward Bound -/

/-- **Unconditional Pure-Mathlib Purity from Uniqueness + Ground-State Face Property:**
Given `HasUniqueGroundState spec`, `IsGroundState spec ω`, and the standard Nachtergaele–Sims /
Bratteli–Robinson II Thm. 5.3.37 face property of ground states (no gap assumption needed!),
every state `μ` dominated by `c • ω` (`c > 0`) forms a convex decomposition
`ω = t • μ + (1 - t) • ω₂` with `t = 1 / (c + 1)` and complementary state
`ω₂ = ((c + 1) / c) • ω - (1 / c) • μ`, forcing `IsGroundState spec μ` and hence `μ = ω`. -/
theorem pure_of_unique_and_face (spec : SpinChainSpec) (ω : InfiniteLineState spec.d)
    (hω : IsGroundState spec ω) (huniq : HasUniqueGroundState spec)
    (hface : ∀ (ω₁ ω₂ : InfiniteLineState spec.d) (t : ℝ), 0 < t → t < 1 →
      (∀ (a : ℤ) (m : ℕ) (A : LocalObs spec.d m),
        ω.eval a m A = (t : ℂ) * ω₁.eval a m A + ((1 - t : ℝ) : ℂ) * ω₂.eval a m A) →
      IsGroundState spec ω₁ ∧ IsGroundState spec ω₂) :
    IsPureLineState ω := by
  intro μ c hc hdom
  have hc_ne : c ≠ 0 := ne_of_gt hc
  have hc1_pos : 0 < c + 1 := by linarith
  have hc1_ne : c + 1 ≠ 0 := ne_of_gt hc1_pos
  let ω₂ : InfiniteLineState spec.d :=
    { eval := fun a m A =>
        (((c + 1) / c : ℝ) : ℂ) * ω.eval a m A - ((1 / c : ℝ) : ℂ) * μ.eval a m A
      map_add := fun a m X Y => by rw [ω.map_add, μ.map_add]; ring
      map_smul := fun a m α X => by rw [ω.map_smul, μ.map_smul]; ring
      map_one := fun a m => by
        rw [ω.map_one, μ.map_one, mul_one, mul_one, ← Complex.ofReal_sub]
        have h1 : (c + 1) / c - 1 / c = 1 := by field_simp [hc_ne]; ring
        rw [h1, Complex.ofReal_one]
      map_conjTranspose := fun a m X => by
        rw [ω.map_conjTranspose, μ.map_conjTranspose, star_sub, star_mul, star_mul,
          Complex.star_def, Complex.conj_ofReal, Complex.conj_ofReal]; ring
      map_pos := fun a m X => by
        have hωp := ω.map_pos a m X
        have hμp := μ.map_pos a m X
        have hle := hdom a m (Xᴴ * X) (Matrix.posSemidef_conjTranspose_mul_self X)
        constructor
        · simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
            zero_mul, add_zero, hωp.1, hμp.1, mul_zero, sub_self]
        · simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
            zero_mul, sub_zero]
          have hnum : 0 ≤ (c + 1) * (ω.eval a m (Xᴴ * X)).re - (μ.eval a m (Xᴴ * X)).re := by
            linarith [hωp.2]
          have hdiv : 0 ≤ ((c + 1) * (ω.eval a m (Xᴴ * X)).re - (μ.eval a m (Xᴴ * X)).re) / c :=
            div_nonneg hnum (le_of_lt hc)
          have heq : (c + 1) / c * (ω.eval a m (Xᴴ * X)).re - 1 / c * (μ.eval a m (Xᴴ * X)).re =
              ((c + 1) * (ω.eval a m (Xᴴ * X)).re - (μ.eval a m (Xᴴ * X)).re) / c := by ring
          linarith
      map_shiftEmbed := fun a lp m rp X => by
        rw [ω.map_shiftEmbed, μ.map_shiftEmbed] }
  let t : ℝ := 1 / (c + 1)
  have ht0 : 0 < t := by dsimp only [t]; positivity
  have ht1 : t < 1 := by
    dsimp only [t]
    rw [div_lt_one hc1_pos]
    linarith
  have hconv : ∀ (a : ℤ) (m : ℕ) (A : LocalObs spec.d m),
      ω.eval a m A = (t : ℂ) * μ.eval a m A + ((1 - t : ℝ) : ℂ) * ω₂.eval a m A := by
    intro a m A
    dsimp only [ω₂, t]
    have h1t : (1 : ℝ) - 1 / (c + 1) = c / (c + 1) := by field_simp [hc1_ne]; ring
    rw [h1t]
    have hcC : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc_ne
    have hc1C : ((c + 1 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc1_ne
    push_cast
    field_simp [hcC, hc1C]
    ring
  have hμ_gs : IsGroundState spec μ := (hface μ ω₂ t ht0 ht1 hconv).1
  exact groundState_eq_of_unique huniq hμ_gs hω

/-- **Corrected Section 7 Second-Coordinate Forward Norm Bound (TeX 1204–1224):**
Applies the upper Gram bound `(c^2 • 1 - MXX).PosDef` to the **second coordinate unit vector**
`e₁ = Pi.single 1 1` (NOT to `v`!), giving `Real.sqrt (MXX 1 1).re < c`, and applies the
residual bound `(e^2 • 1 - MZZ).PosDef` to the unit kernel vector `v`, giving
`Real.sqrt (star v ⬝ᵥ (MZZ *ᵥ v)).re < e`. Hence for EVERY `d ≥ 0` (including `d = 0`!),
`d * ‖v 1‖ * Real.sqrt (MXX 1 1).re + Real.sqrt (star v ⬝ᵥ (MZZ *ᵥ v)).re < c * d + e`! -/
theorem forward_second_coord_bound {MXX MZZ : Matrix (Fin 2) (Fin 2) ℂ}
    {c e d : ℝ} (hc : 0 < c) (he : 0 < e) (hd : 0 ≤ d)
    (hXX_up : (((c ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - MXX).PosDef)
    (hZZ_up : (((e ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - MZZ).PosDef)
    {v : Fin 2 → ℂ} (hv : star v ⬝ᵥ v = 1) :
    d * ‖v 1‖ * Real.sqrt (MXX 1 1).re + Real.sqrt (star v ⬝ᵥ (MZZ *ᵥ v)).re < c * d + e := by
  have hupper_ray : ∀ {M : Matrix (Fin 2) (Fin 2) ℂ} {r : ℝ} {u : Fin 2 → ℂ},
      star u ⬝ᵥ u = 1 →
      (((r : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - M).PosDef →
      (star u ⬝ᵥ (M *ᵥ u)).re < r := by
    intro M r u hu hpd
    have hu_ne : u ≠ 0 := fun h0 => by rw [h0] at hu; simp at hu
    have hpos := (Matrix.posDef_iff_dotProduct_mulVec.mp hpd).2 hu_ne
    rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_smul, hu, smul_eq_mul, mul_one, Complex.lt_def] at hpos
    simp only [Complex.zero_re, Complex.sub_re, Complex.ofReal_re] at hpos
    linarith
  let e1 : Fin 2 → ℂ := Pi.single 1 1
  have he1_unit : star e1 ⬝ᵥ e1 = 1 := by
    simp [e1, dotProduct, Pi.single_apply]
  have hM11_eq : star e1 ⬝ᵥ (MXX *ᵥ e1) = MXX 1 1 := by
    simp [e1, dotProduct, Matrix.mulVec, Pi.single_apply]
  have hM11_lt : (MXX 1 1).re < c ^ 2 := by
    have h := hupper_ray he1_unit hXX_up
    rwa [hM11_eq] at h
  have hsqrt_M11 : Real.sqrt (MXX 1 1).re < c := by
    rw [Real.sqrt_lt' hc]
    exact hM11_lt
  have hv1_le : ‖v 1‖ ≤ 1 := by
    have hre := congrArg Complex.re hv
    simp only [dotProduct, Fin.sum_univ_two, Pi.star_apply, Complex.add_re, Complex.one_re] at hre
    have h0 : (star (v 0) * v 0).re = ‖v 0‖ ^ 2 := by
      rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
    have h1 : (star (v 1) * v 1).re = ‖v 1‖ ^ 2 := by
      rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
    rw [h0, h1] at hre
    have hsq : ‖v 1‖ ^ 2 ≤ 1 ^ 2 := by nlinarith [sq_nonneg ‖v 0‖]
    exact le_of_sq_le_sq hsq zero_le_one
  have hterm1 : d * ‖v 1‖ * Real.sqrt (MXX 1 1).re ≤ c * d := by
    have h1 : ‖v 1‖ * Real.sqrt (MXX 1 1).re ≤ 1 * c :=
      mul_le_mul hv1_le (le_of_lt hsqrt_M11) (Real.sqrt_nonneg _) zero_le_one
    have h2 : d * (‖v 1‖ * Real.sqrt (MXX 1 1).re) ≤ d * (1 * c) :=
      mul_le_mul_of_nonneg_left h1 hd
    linarith
  have hMZZ_lt : (star v ⬝ᵥ (MZZ *ᵥ v)).re < e ^ 2 :=
    hupper_ray hv hZZ_up
  have hterm2 : Real.sqrt (star v ⬝ᵥ (MZZ *ᵥ v)).re < e := by
    rw [Real.sqrt_lt' he]
    exact hMZZ_lt
  linarith

end UniqueGroundState1DSpectralGap
