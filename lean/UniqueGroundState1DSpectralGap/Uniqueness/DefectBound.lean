-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import UniqueGroundState1DSpectralGap.Uniqueness.VacReplace

@[expose] public section

namespace UniqueGroundState1DSpectralGap

open scoped BigOperators Matrix ComplexOrder

/-! # A state that cannot lower its energy by local replacement has few defects -/

namespace Defectbound

variable {D L : ℕ}

private theorem eval_add (η A B : LocalObs D L) :
    densityEval η (A + B) = densityEval η A + densityEval η B := by
  simp only [densityEval, Matrix.mul_add, Matrix.trace_add]

private theorem eval_sub (η A B : LocalObs D L) :
    densityEval η (A - B) = densityEval η A - densityEval η B := by
  simp only [densityEval, Matrix.mul_sub, Matrix.trace_sub]

theorem eval_re_nonneg {η A : LocalObs D L} (hη : IsDensityMatrix η) (hA : A.PosSemidef) : 0 ≤ (densityEval η A).re := by
  obtain ⟨B, rfl⟩ := Joinoperator.exists_eq_conjTranspose_mul_self hA
  exact (densityEval_pos hη.1 B).2

theorem eval_sub' (η A B : LocalObs D L) :
    densityEval η (A - B) = densityEval η A - densityEval η B := eval_sub η A B

private theorem eval_smul_one {η : LocalObs D L} (hη : IsDensityMatrix η) (a : ℂ) :
    densityEval η (a • (1 : LocalObs D L)) = a := by
  simp only [densityEval, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul,
    hη.2, smul_eq_mul, mul_one]

/-- Single-site defect expectations are nonnegative. -/
theorem siteDefect_eval_nonneg
    (z : Fin D) {η : LocalObs D L} (hη : IsDensityMatrix η) (x : Fin L) :
    0 ≤ (densityEval η (siteDefect z x)).re := by
  classical
  have hdiag :
      siteDefect z x =
        Matrix.diagonal (fun σ : Fin L → Fin D =>
          if σ x ≠ z then (1 : ℂ) else 0) := by
    ext σ τ
    by_cases h : σ = τ
    · subst τ
      simp [siteDefect, Matrix.diagonal_apply]
    · simp [siteDefect, Matrix.diagonal_apply, h]
  have hherm : (siteDefect (L := L) z x)ᴴ = siteDefect z x :=
    (siteDefect_posSemidef z x).isHermitian.eq
  have hproj :
      (siteDefect (L := L) z x)ᴴ * siteDefect z x = siteDefect z x := by
    rw [hherm]
    simp only [hdiag, Matrix.diagonal_mul_diagonal]
    congr 1
    funext σ
    by_cases h : σ x = z <;> simp [h]
  simpa only [hproj] using
    (densityEval_pos hη.1 (siteDefect z x)).2

/-- Enlarging a set can only increase its total defect expectation. -/
theorem siteDefect_eval_sum_mono
    (z : Fin D) {η : LocalObs D L} (hη : IsDensityMatrix η)
    {U V : Finset (Fin L)} (hUV : U ⊆ V) :
    ∑ x ∈ U, (densityEval η (siteDefect z x)).re ≤
      ∑ x ∈ V, (densityEval η (siteDefect z x)).re := by
  exact Finset.sum_le_sum_of_subset_of_nonneg hUV
    (fun x _ _ => siteDefect_eval_nonneg z hη x)

/-- Replacement changes an expectation by at most twice the operator norm. -/
theorem norm_eval_sub_vacReplace_le_two_opNorm
    (z : Fin D) (U : Finset (Fin L)) {η : LocalObs D L}
    (hη : IsDensityMatrix η) (A : LocalObs D L) :
    ‖densityEval η A - densityEval η (vacReplace z U A)‖ ≤ 2 * opNorm A := by
  calc
    ‖densityEval η A - densityEval η (vacReplace z U A)‖ ≤
        ‖densityEval η A‖ + ‖densityEval η (vacReplace z U A)‖ :=
      norm_sub_le _ _
    _ ≤ opNorm A + opNorm A :=
      add_le_add (norm_densityEval_le hη A)
        ((norm_densityEval_le hη (vacReplace z U A)).trans
          (opNorm_vacReplace_le z U A))
    _ = 2 * opNorm A := by ring

/-- Replacing the entire support of an approximation leaves only its vacuum entry. -/
theorem norm_eval_vacReplace_le_of_subset
    (z : Fin D) (U W : Finset (Fin L)) {η A B : LocalObs D L}
    (hη : IsDensityMatrix η) (hB : ActsOn W B) (hWU : W ⊆ U)
    {δ : ℝ} (hδ : opNorm (A - B) ≤ δ)
    (hA0 : A (fun _ => z) (fun _ => z) = 0) :
    ‖densityEval η (vacReplace z U A)‖ ≤ 2 * δ := by
  have hentry : ‖B (fun _ => z) (fun _ => z)‖ ≤ δ := by
    have h := (norm_entry_le_opNorm (A - B) (fun _ => z) (fun _ => z)).trans hδ
    change ‖A (fun _ => z) (fun _ => z) - B (fun _ => z) (fun _ => z)‖ ≤ δ at h
    simpa only [hA0, zero_sub, norm_neg] using h
  have herror :
      ‖densityEval η (vacReplace z U (A - B))‖ ≤ δ :=
    (norm_densityEval_le hη (vacReplace z U (A - B))).trans
      ((opNorm_vacReplace_le z U (A - B)).trans hδ)
  have hsplit :
      vacReplace z U A =
        vacReplace z U (A - B) +
          B (fun _ => z) (fun _ => z) • (1 : LocalObs D L) := by
    rw [vacReplace_sub, vacReplace_of_subset z U W hB hWU]
    exact (sub_add_cancel _ _).symm
  calc
    ‖densityEval η (vacReplace z U A)‖ =
        ‖densityEval η (vacReplace z U (A - B)) +
          B (fun _ => z) (fun _ => z)‖ := by
      rw [hsplit, eval_add, eval_smul_one hη]
    _ ≤ ‖densityEval η (vacReplace z U (A - B))‖ +
        ‖B (fun _ => z) (fun _ => z)‖ := norm_add_le _ _
    _ ≤ δ + δ := add_le_add herror hentry
    _ = 2 * δ := by ring

/-- Replacement away from the support of an approximation affects only its error. -/
theorem norm_eval_sub_vacReplace_le_of_disjoint
    (z : Fin D) (U W : Finset (Fin L)) {η A B : LocalObs D L}
    (hη : IsDensityMatrix η) (hB : ActsOn W B) (hUW : Disjoint U W)
    {δ : ℝ} (hδ : opNorm (A - B) ≤ δ) :
    ‖densityEval η A - densityEval η (vacReplace z U A)‖ ≤ 2 * δ := by
  classical
  have hinter : U ∩ W = ∅ := by
    ext x
    constructor
    · intro hx
      exact False.elim
        ((Finset.disjoint_left.mp hUW)
          (Finset.mem_inter.mp hx).1 (Finset.mem_inter.mp hx).2)
    · simp
  have hfix : vacReplace z U B = B := by
    calc
      vacReplace z U B = vacReplace z (U ∩ W) B :=
        vacReplace_inter z U W hB
      _ = B := by rw [hinter, vacReplace_empty]
  have hsplit :
      densityEval η A - densityEval η (vacReplace z U A) =
        densityEval η (A - B) - densityEval η (vacReplace z U (A - B)) := by
    simp only [vacReplace_sub, eval_sub, hfix]
    ring
  rw [hsplit]
  calc
    ‖densityEval η (A - B) - densityEval η (vacReplace z U (A - B))‖ ≤
        2 * opNorm (A - B) :=
      norm_eval_sub_vacReplace_le_two_opNorm z U hη (A - B)
    _ ≤ 2 * δ := mul_le_mul_of_nonneg_left hδ (by norm_num)

/-- Only defects on the replaced part of the approximate support contribute. -/
theorem norm_eval_sub_vacReplace_le_of_inter_mass
    (z : Fin D) (U W : Finset (Fin L)) {η A B : LocalObs D L}
    (hη : IsDensityMatrix η) (hB : ActsOn W B)
    {C δ ε : ℝ} (hA : opNorm A ≤ C) (hδ : opNorm (A - B) ≤ δ)
    (hmass : ∑ x ∈ (U ∩ W), (densityEval η (siteDefect z x)).re ≤ ε) :
    ‖densityEval η A - densityEval η (vacReplace z U A)‖ ≤
      2 * δ + 4 * Real.sqrt ε * (C + δ) := by
  have hB_eq : B = A - (A - B) := by abel
  have hBnorm : opNorm B ≤ C + δ := by
    calc
      opNorm B = opNorm (A - (A - B)) := congrArg opNorm hB_eq
      _ ≤ opNorm A + opNorm (A - B) := opNorm_sub_le _ _
      _ ≤ C + δ := add_le_add hA hδ
  have herror :
      ‖densityEval η (A - B) - densityEval η (vacReplace z U (A - B))‖ ≤
        2 * δ :=
    (norm_eval_sub_vacReplace_le_two_opNorm z U hη (A - B)).trans
      (mul_le_mul_of_nonneg_left hδ (by norm_num))
  have hroot :
      4 * Real.sqrt (∑ x ∈ (U ∩ W), (densityEval η (siteDefect z x)).re) ≤
        4 * Real.sqrt ε :=
    mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hmass) (by norm_num)
  have hBdiff :
      ‖densityEval η B - densityEval η (vacReplace z U B)‖ ≤
        4 * Real.sqrt ε * (C + δ) := by
    calc
      ‖densityEval η B - densityEval η (vacReplace z U B)‖ =
          ‖densityEval η B - densityEval η (vacReplace z (U ∩ W) B)‖ := by
        rw [vacReplace_inter z U W hB]
      _ ≤ 4 * Real.sqrt
          (∑ x ∈ (U ∩ W), (densityEval η (siteDefect z x)).re) * opNorm B :=
        norm_densityEval_sub_vacReplace_le z (U ∩ W) hη B
      _ ≤ 4 * Real.sqrt ε * (C + δ) :=
        mul_le_mul hroot hBnorm (opNorm_nonneg B)
          (mul_nonneg (by norm_num) (Real.sqrt_nonneg ε))
  have hsplit :
      densityEval η A - densityEval η (vacReplace z U A) =
        (densityEval η (A - B) - densityEval η (vacReplace z U (A - B))) +
          (densityEval η B - densityEval η (vacReplace z U B)) := by
    simp only [vacReplace_sub, eval_sub]
    ring
  rw [hsplit]
  calc
    ‖(densityEval η (A - B) - densityEval η (vacReplace z U (A - B))) +
        (densityEval η B - densityEval η (vacReplace z U B))‖ ≤
        ‖densityEval η (A - B) - densityEval η (vacReplace z U (A - B))‖ +
          ‖densityEval η B - densityEval η (vacReplace z U B)‖ :=
      norm_add_le _ _
    _ ≤ 2 * δ + 4 * Real.sqrt ε * (C + δ) := add_le_add herror hBdiff

/-- A shell containing the replaced support controls the replacement error. -/
theorem norm_eval_sub_vacReplace_le_of_inter_subset
    (z : Fin D) (U W S : Finset (Fin L)) {η A B : LocalObs D L}
    (hη : IsDensityMatrix η) (hB : ActsOn W B)
    {C δ ε : ℝ} (hA : opNorm A ≤ C) (hδ : opNorm (A - B) ≤ δ)
    (hUS : U ∩ W ⊆ S)
    (hmass : ∑ x ∈ S, (densityEval η (siteDefect z x)).re ≤ ε) :
    ‖densityEval η A - densityEval η (vacReplace z U A)‖ ≤
      2 * δ + 4 * Real.sqrt ε * (C + δ) := by
  apply norm_eval_sub_vacReplace_le_of_inter_mass z U W hη hB hA hδ
  exact (siteDefect_eval_sum_mono z hη hUS).trans hmass

/-- A ball that stays away from both endpoints lies in the interval. -/
theorem ringNbhd_singleton_subset_interval
    {L : ℕ} (x : Fin L) (n a b : ℕ)
    (ha : a + n ≤ x.val) (hb : x.val + n < b) (hbL : b ≤ L) :
    ringNbhd {x} n ⊆ siteInterval L a b := by
  intro y hy
  have hd : siteDist x y ≤ n := by
    simpa [ringNbhd] using hy
  have hxL := x.isLt
  have hyL := y.isLt
  have hmem : a ≤ y.val ∧ y.val < b := by
    dsimp [siteDist] at hd
    constructor <;> omega
  simpa [siteInterval] using hmem

/-- A ball to the left misses the interval if neither route reaches it. -/
theorem ringNbhd_singleton_disjoint_interval_left
    {L : ℕ} (x : Fin L) (n a b : ℕ)
    (hleft : x.val + n < a) (hwrap : b + n ≤ L + x.val) :
    Disjoint (ringNbhd {x} n) (siteInterval L a b) := by
  classical
  apply Finset.disjoint_left.mpr
  intro y hy hyM
  have hd : siteDist x y ≤ n := by
    simpa [ringNbhd] using hy
  have hm : a ≤ y.val ∧ y.val < b := by
    simpa [siteInterval] using hyM
  have hxL := x.isLt
  have hyL := y.isLt
  dsimp [siteDist] at hd
  omega

/-- A ball to the right misses the interval if neither route reaches it. -/
theorem ringNbhd_singleton_disjoint_interval_right
    {L : ℕ} (x : Fin L) (n a b : ℕ)
    (hright : b + n ≤ x.val) (hwrap : x.val + n < L + a) :
    Disjoint (ringNbhd {x} n) (siteInterval L a b) := by
  classical
  apply Finset.disjoint_left.mpr
  intro y hy hyM
  have hd : siteDist x y ≤ n := by
    simpa [ringNbhd] using hy
  have hm : a ≤ y.val ∧ y.val < b := by
    simpa [siteInterval] using hyM
  have hxL := x.isLt
  have hyL := y.isLt
  dsimp [siteDist] at hd
  omega

/-- Inner centers have a radius of at least `w` contained in the padded interval. -/
theorem ringNbhd_inner_radius
    {L : ℕ} (x : Fin L) (m₀ m₁ w : ℕ)
    (hw : 1 ≤ w) (hm₀ : 3 * w ≤ m₀) (hm : m₀ < m₁)
    (hm₁ : m₁ + 3 * w ≤ L)
    (hleft : m₀ - w ≤ x.val) (hright : x.val < m₁ + w) :
    w ≤ min (x.val - (m₀ - 2 * w)) (m₁ + 2 * w - 1 - x.val) ∧
      ringNbhd {x}
        (min (x.val - (m₀ - 2 * w)) (m₁ + 2 * w - 1 - x.val)) ⊆
          siteInterval L (m₀ - 2 * w) (m₁ + 2 * w) := by
  constructor
  · omega
  · apply ringNbhd_singleton_subset_interval <;> omega

/-- Left outer centers have a radius of at least `w` missing the middle interval. -/
theorem ringNbhd_outer_left_radius
    {L : ℕ} (x : Fin L) (m₀ m₁ w : ℕ)
    (hw : 1 ≤ w) (hm₀ : 3 * w ≤ m₀) (hm : m₀ < m₁)
    (hm₁ : m₁ + 3 * w ≤ L)
    (hx : x.val < m₀ - w) :
    w ≤ min (m₀ - 1 - x.val) (L - m₁ + x.val) ∧
      Disjoint
        (ringNbhd {x} (min (m₀ - 1 - x.val) (L - m₁ + x.val)))
        (siteInterval L m₀ m₁) := by
  constructor
  · omega
  · apply ringNbhd_singleton_disjoint_interval_left <;> omega

/-- Right outer centers have a radius of at least `w` missing the middle interval. -/
theorem ringNbhd_outer_right_radius
    {L : ℕ} (x : Fin L) (m₀ m₁ w : ℕ)
    (hw : 1 ≤ w) (hm₀ : 3 * w ≤ m₀) (hm : m₀ < m₁)
    (hm₁ : m₁ + 3 * w ≤ L)
    (hx : m₁ + w ≤ x.val) :
    w ≤ min (x.val - m₁) (L - x.val + m₀ - 1) ∧
      Disjoint
        (ringNbhd {x} (min (x.val - m₁) (L - x.val + m₀ - 1)))
        (siteInterval L m₀ m₁) := by
  have hxL := x.isLt
  constructor
  · omega
  · apply ringNbhd_singleton_disjoint_interval_right <;> omega

/-- Centers in the core have a radius of at least `w` contained in the middle interval. -/
theorem ringNbhd_core_radius
    {L : ℕ} (x : Fin L) (m₀ m₁ w : ℕ)
    (hw : 1 ≤ w) (hm₀ : 3 * w ≤ m₀) (hm : m₀ < m₁)
    (hm₁ : m₁ + 3 * w ≤ L)
    (hleft : m₀ + w ≤ x.val) (hright : x.val < m₁ - w) :
    w ≤ min (x.val - m₀) (m₁ - 1 - x.val) ∧
      ringNbhd {x} (min (x.val - m₀) (m₁ - 1 - x.val)) ⊆
        siteInterval L m₀ m₁ := by
  constructor
  · omega
  · apply ringNbhd_singleton_subset_interval <;> omega

/-- Far left centers have a radius of at least `w` missing the padded interval. -/
theorem ringNbhd_far_left_radius
    {L : ℕ} (x : Fin L) (m₀ m₁ w : ℕ)
    (hw : 1 ≤ w) (hm₀ : 3 * w ≤ m₀) (hm : m₀ < m₁)
    (hm₁ : m₁ + 3 * w ≤ L)
    (hx : x.val < m₀ - 3 * w) :
    w ≤ min (m₀ - 2 * w - 1 - x.val) (L - m₁ - 2 * w + x.val) ∧
      Disjoint
        (ringNbhd {x}
          (min (m₀ - 2 * w - 1 - x.val) (L - m₁ - 2 * w + x.val)))
        (siteInterval L (m₀ - 2 * w) (m₁ + 2 * w)) := by
  constructor
  · omega
  · apply ringNbhd_singleton_disjoint_interval_left <;> omega

/-- Far right centers have a radius of at least `w` missing the padded interval. -/
theorem ringNbhd_far_right_radius
    {L : ℕ} (x : Fin L) (m₀ m₁ w : ℕ)
    (hw : 1 ≤ w) (hm₀ : 3 * w ≤ m₀) (hm : m₀ < m₁)
    (hm₁ : m₁ + 3 * w ≤ L)
    (hx : m₁ + 3 * w ≤ x.val) :
    w ≤ min (x.val - m₁ - 2 * w) (L - x.val + m₀ - 2 * w - 1) ∧
      Disjoint
        (ringNbhd {x}
          (min (x.val - m₁ - 2 * w) (L - x.val + m₀ - 2 * w - 1)))
        (siteInterval L (m₀ - 2 * w) (m₁ + 2 * w)) := by
  have hxL := x.isLt
  constructor
  · omega
  · apply ringNbhd_singleton_disjoint_interval_right <;> omega

/-- The part of an inner radius-`w` ball outside the middle interval lies in the shell. -/
theorem ringNbhd_inner_inter_subset_shell
    {L : ℕ} (x : Fin L) (m₀ m₁ w : ℕ)
    (hw : 1 ≤ w) (hm₀ : 3 * w ≤ m₀) (hm : m₀ < m₁)
    (hm₁ : m₁ + 3 * w ≤ L)
    (hleft : m₀ - w ≤ x.val) (hright : x.val < m₁ + w) :
    (siteInterval L m₀ m₁)ᶜ ∩ ringNbhd {x} w ⊆
      siteInterval L (m₀ - 2 * w) (m₁ + 2 * w) \ siteInterval L m₀ m₁ := by
  classical
  have hball :
      ringNbhd {x} w ⊆ siteInterval L (m₀ - 2 * w) (m₁ + 2 * w) := by
    apply ringNbhd_singleton_subset_interval <;> omega
  intro y hy
  rcases Finset.mem_inter.mp hy with ⟨hyM, hyball⟩
  apply Finset.mem_sdiff.mpr
  refine ⟨hball hyball, ?_⟩
  simpa only [Finset.mem_compl] using hyM

/-- The part of an outer radius-`w` ball in the padded interval lies in the shell. -/
theorem ringNbhd_outer_inter_subset_shell
    {L : ℕ} (x : Fin L) (m₀ m₁ w : ℕ)
    (hw : 1 ≤ w) (hm₀ : 3 * w ≤ m₀) (hm : m₀ < m₁)
    (hm₁ : m₁ + 3 * w ≤ L)
    (hx : x.val < m₀ - w ∨ m₁ + w ≤ x.val) :
    siteInterval L (m₀ - 2 * w) (m₁ + 2 * w) ∩ ringNbhd {x} w ⊆
      siteInterval L (m₀ - 2 * w) (m₁ + 2 * w) \ siteInterval L m₀ m₁ := by
  classical
  have hxL := x.isLt
  have hdisj : Disjoint (ringNbhd {x} w) (siteInterval L m₀ m₁) := by
    rcases hx with hx | hx
    · apply ringNbhd_singleton_disjoint_interval_left <;> omega
    · apply ringNbhd_singleton_disjoint_interval_right <;> omega
  intro y hy
  rcases Finset.mem_inter.mp hy with ⟨hyP, hyball⟩
  exact Finset.mem_sdiff.mpr
    ⟨hyP, fun hyM => (Finset.disjoint_left.mp hdisj) hyball hyM⟩

/-- Comparing two replacements assigns different errors to inner and outer terms. -/
theorem replacement_energy_comparison
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (I : Finset ι) (a b d : ι → ℂ) (lower e : ℝ)
    (hlower : lower ≤ ∑ x, (b x).re)
    (henergy : (∑ x, (a x).re) ≤ (∑ x, (d x).re) + e) :
    lower ≤ e + ∑ x,
      if x ∈ I then ‖a x - b x‖ + ‖d x‖
      else ‖a x - d x‖ + ‖b x‖ := by
  have hpoint : ∀ x,
      (b x).re - (a x).re + (d x).re ≤
        if x ∈ I then ‖a x - b x‖ + ‖d x‖
        else ‖a x - d x‖ + ‖b x‖ := by
    intro x
    split_ifs with hx
    · have hsub := Complex.re_le_norm (b x - a x)
      rw [Complex.sub_re, norm_sub_rev] at hsub
      have hd := Complex.re_le_norm (d x)
      linarith
    · have hsub := Complex.re_le_norm (d x - a x)
      rw [Complex.sub_re, norm_sub_rev] at hsub
      have hb := Complex.re_le_norm (b x)
      linarith
  have hsum :
      (∑ x, ((b x).re - (a x).re + (d x).re)) ≤
        ∑ x, if x ∈ I then ‖a x - b x‖ + ‖d x‖
          else ‖a x - d x‖ + ‖b x‖ :=
    Finset.sum_le_sum fun x _ => hpoint x
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib] at hsum
  linarith

/-- A minimum of two exponents can be bounded by the sum of the two powers. -/
theorem pow_min_le_add (q : ℝ) (hq : 0 ≤ q) (a b : ℕ) :
    q ^ min a b ≤ q ^ a + q ^ b := by
  rcases le_total a b with h | h
  · rw [min_eq_left h]
    exact le_add_of_nonneg_right (pow_nonneg hq b)
  · rw [min_eq_right h]
    exact le_add_of_nonneg_left (pow_nonneg hq a)

/-- An injective family of exponents above `w` is bounded by the geometric tail. -/
theorem sum_geometric_le_of_injective
    {ι : Type*} [DecidableEq ι] (F : Finset ι) (n : ι → ℕ)
    {q : ℝ} {w : ℕ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hn : ∀ x ∈ F, w ≤ n x)
    (hinj : Set.InjOn n (↑F : Set ι)) :
    ∑ x ∈ F, q ^ n x ≤ q ^ w / (1 - q) := by
  classical
  let r : ι → ℕ := fun x => n x - w
  have hr : Set.InjOn r (↑F : Set ι) := by
    intro x hx y hy hxy
    apply hinj hx hy
    have hxw := hn x hx
    have hyw := hn y hy
    dsimp only [r] at hxy
    omega
  have himage :
      (∑ i ∈ F.image r, q ^ i) = ∑ x ∈ F, q ^ (n x - w) := by
    apply Finset.sum_image
    intro x hx y hy hxy
    exact hr hx hy hxy
  have hfinite :
      (∑ i ∈ F.image r, q ^ i) ≤ (1 - q)⁻¹ := by
    calc
      (∑ i ∈ F.image r, q ^ i) ≤ ∑' i : ℕ, q ^ i :=
        (summable_geometric_of_lt_one hq0 hq1).sum_le_tsum _
          (fun i _ => pow_nonneg hq0 i)
      _ = (1 - q)⁻¹ := tsum_geometric_of_lt_one hq0 hq1
  calc
    (∑ x ∈ F, q ^ n x) =
        ∑ x ∈ F, q ^ w * q ^ (n x - w) := by
      apply Finset.sum_congr rfl
      intro x hx
      rw [← pow_add]
      apply congrArg (fun j : ℕ => q ^ j)
      have hxw := hn x hx
      omega
    _ = q ^ w * ∑ x ∈ F, q ^ (n x - w) := by
      rw [Finset.mul_sum]
    _ = q ^ w * ∑ i ∈ F.image r, q ^ i := by rw [himage]
    _ ≤ q ^ w * (1 - q)⁻¹ :=
      mul_le_mul_of_nonneg_left hfinite (pow_nonneg hq0 w)
    _ = q ^ w / (1 - q) := by rw [div_eq_mul_inv]

/-- Two injective radius families give at most two geometric tails. -/
theorem sum_geometric_min_le
    {ι : Type*} [DecidableEq ι] (F : Finset ι) (n₁ n₂ : ι → ℕ)
    {q : ℝ} {w : ℕ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hn₁ : ∀ x ∈ F, w ≤ n₁ x) (hn₂ : ∀ x ∈ F, w ≤ n₂ x)
    (hinj₁ : Set.InjOn n₁ (↑F : Set ι))
    (hinj₂ : Set.InjOn n₂ (↑F : Set ι)) :
    ∑ x ∈ F, q ^ min (n₁ x) (n₂ x) ≤ 2 * q ^ w / (1 - q) := by
  have h₁ := sum_geometric_le_of_injective F n₁ hq0 hq1 hn₁ hinj₁
  have h₂ := sum_geometric_le_of_injective F n₂ hq0 hq1 hn₂ hinj₂
  calc
    (∑ x ∈ F, q ^ min (n₁ x) (n₂ x)) ≤
        ∑ x ∈ F, (q ^ n₁ x + q ^ n₂ x) :=
      Finset.sum_le_sum fun x _ => pow_min_le_add q hq0 (n₁ x) (n₂ x)
    _ = (∑ x ∈ F, q ^ n₁ x) + ∑ x ∈ F, q ^ n₂ x := by
      rw [Finset.sum_add_distrib]
    _ ≤ q ^ w / (1 - q) + q ^ w / (1 - q) := add_le_add h₁ h₂
    _ = 2 * q ^ w / (1 - q) := by ring

/-- Integer exponential decay is a geometric power. -/
theorem exp_neg_mul_nat_eq_pow (c : ℝ) (n : ℕ) :
    Real.exp (-c * (n : ℝ)) = Real.exp (-c) ^ n := by
  rw [← Real.exp_nat_mul]
  congr 1
  ring

/-- Geometric tails and the near-boundary errors fit into a common constant. -/
theorem absorb_replacement_errors
    {C q t s w : ℝ}
    (hC : 0 ≤ C) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hw : 1 ≤ w) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    32 * C * t / (1 - q) + 8 * w * (2 * C * t + 8 * C * s) ≤
      (100 * C / (1 - q)) * (w * (s + t)) := by
  have hd : 0 < 1 - q := sub_pos.mpr hq1
  have hd1 : 1 - q ≤ 1 := by linarith
  have hw0 : 0 ≤ w := by linarith
  have hnear0 : 0 ≤ 8 * w * (2 * C * t + 8 * C * s) := by
    positivity
  have hnear :
      (8 * w * (2 * C * t + 8 * C * s)) * (1 - q) ≤
        8 * w * (2 * C * t + 8 * C * s) := by
    calc
      (8 * w * (2 * C * t + 8 * C * s)) * (1 - q) ≤
          (8 * w * (2 * C * t + 8 * C * s)) * 1 :=
        mul_le_mul_of_nonneg_left hd1 hnear0
      _ = 8 * w * (2 * C * t + 8 * C * s) := mul_one _
  have hwt : 0 ≤ C * (w - 1) * t :=
    mul_nonneg (mul_nonneg hC (sub_nonneg.mpr hw)) ht
  have hws : 0 ≤ C * w * s :=
    mul_nonneg (mul_nonneg hC hw0) hs
  have hwt0 : 0 ≤ C * w * t :=
    mul_nonneg (mul_nonneg hC hw0) ht
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ hd).2
  rw [add_mul, div_mul_cancel₀ _ (ne_of_gt hd)]
  nlinarith

end Defectbound

/-- **Few defects.** `∑ k x` is a sum of almost local terms of vacuum expectation `0` that dominates `κ` times the number of defects. `M` are
the sites `m₀, …, m₁ - 1`, the shell `S` around `M` has `2 w` sites on each side, and the seam of the ring is at
distance at least `w` from the shell. If the shell contains few defects and replacing `M ∪ S` by
the vacuum lowers the energy at most by `e`, then `M` contains few defects. The constant `A` depends only on `C` and `c`. -/
theorem defects_le_of_ground (C c : ℝ) (hC : 0 < C) (hc : 0 < c) :
    ∃ A : ℝ, 0 < A ∧ ∀ (D L : ℕ) (z : Fin D) (k : Fin L → LocalObs D L), (∀ x, opNorm (k x) ≤ C) →
      (∀ x (n : ℕ), ∃ B, ActsOn (ringNbhd {x} n) B ∧ opNorm (k x - B) ≤ C * Real.exp (-c * n)) →
      (∀ x, k x (fun _ => z) (fun _ => z) = 0) →
      ∀ κ : ℝ, 0 < κ → (∑ x, k x - (κ : ℂ) • ∑ x : Fin L, siteDefect z x).PosSemidef →
      ∀ η : LocalObs D L, IsDensityMatrix η → ∀ (m₀ m₁ w : ℕ), 1 ≤ w → 3 * w ≤ m₀ → m₀ < m₁ → m₁ + 3 * w ≤ L →
      ∀ ε e : ℝ, 0 ≤ ε →
        ∑ x ∈ siteInterval L (m₀ - 2 * w) (m₁ + 2 * w) \ siteInterval L m₀ m₁, (densityEval η (siteDefect z x)).re ≤ ε →
        (densityEval η (∑ x, k x)).re ≤
          (densityEval η (vacReplace z (siteInterval L (m₀ - 2 * w) (m₁ + 2 * w)) (∑ x, k x))).re + e →
        κ * ∑ x ∈ siteInterval L m₀ m₁, (densityEval η (siteDefect z x)).re ≤
          e + A * (w * (Real.sqrt ε + Real.exp (-c * w))) := by
  refine ⟨100 * C / (1 - Real.exp (-c)), ?_, ?_⟩
  · apply div_pos
    · positivity
    · have hexp : Real.exp (-c) < 1 := by
        calc
          Real.exp (-c) < Real.exp 0 := Real.exp_lt_exp.mpr (by linarith)
          _ = 1 := Real.exp_zero
      linarith
  · intro D L z k hk_norm hk_local hk_vac κ hκ hgap η hη
      m₀ m₁ w hw hm₀ hm hm₁ ε e hε hS hground
    classical
    let M : Finset (Fin L) := siteInterval L m₀ m₁
    let P : Finset (Fin L) :=
      siteInterval L (m₀ - 2 * w) (m₁ + 2 * w)
    let S : Finset (Fin L) := P \ M
    have hmass : ∑ x ∈ S, (densityEval η (siteDefect z x)).re ≤ ε := hS
    have hq0 : 0 ≤ Real.exp (-c) := (Real.exp_pos _).le
    have hq1 : Real.exp (-c) < 1 := by
      calc
        Real.exp (-c) < Real.exp 0 := Real.exp_lt_exp.mpr (by linarith)
        _ = 1 := Real.exp_zero
    have hreplace_subset :
        ∀ (x : Fin L) (n : ℕ) (U : Finset (Fin L)),
          ringNbhd {x} n ⊆ U →
          ‖densityEval η (vacReplace z U (k x))‖ ≤
            2 * C * Real.exp (-c * n) := by
      intro x n U hU
      obtain ⟨B, hB, herror⟩ := hk_local x n
      have h :=
        Defectbound.norm_eval_vacReplace_le_of_subset
          z U (ringNbhd {x} n) hη hB hU herror (hk_vac x)
      simpa only [mul_assoc] using h
    have hreplace_disjoint :
        ∀ (x : Fin L) (n : ℕ) (U : Finset (Fin L)),
          Disjoint U (ringNbhd {x} n) →
          ‖densityEval η (k x) - densityEval η (vacReplace z U (k x))‖ ≤
            2 * C * Real.exp (-c * n) := by
      intro x n U hU
      obtain ⟨B, hB, herror⟩ := hk_local x n
      have h :=
        Defectbound.norm_eval_sub_vacReplace_le_of_disjoint
          z U (ringNbhd {x} n) hη hB hU herror
      simpa only [mul_assoc] using h
    have hreplace_shell :
        ∀ (x : Fin L) (n : ℕ) (U : Finset (Fin L)),
          U ∩ ringNbhd {x} n ⊆ S →
          ‖densityEval η (k x) - densityEval η (vacReplace z U (k x))‖ ≤
            2 * C * Real.exp (-c * n) + 8 * C * Real.sqrt ε := by
      intro x n U hU
      obtain ⟨B, hB, herror⟩ := hk_local x n
      have h :=
        Defectbound.norm_eval_sub_vacReplace_le_of_inter_subset
          z U (ringNbhd {x} n) S hη hB (hk_norm x) herror hU hmass
      have hn0 : (0 : ℝ) ≤ n := by positivity
      have hexp : Real.exp (-c * (n : ℝ)) ≤ 1 := by
        calc
          Real.exp (-c * (n : ℝ)) ≤ Real.exp 0 :=
            Real.exp_le_exp.mpr (by nlinarith)
          _ = 1 := Real.exp_zero
      have hδC : C * Real.exp (-c * (n : ℝ)) ≤ C := by
        simpa only [mul_one] using
          mul_le_mul_of_nonneg_left hexp hC.le
      have hmul :
          4 * Real.sqrt ε * (C + C * Real.exp (-c * (n : ℝ))) ≤
            4 * Real.sqrt ε * (C + C) :=
        mul_le_mul_of_nonneg_left (by linarith)
          (mul_nonneg (by norm_num) (Real.sqrt_nonneg ε))
      calc
        ‖densityEval η (k x) - densityEval η (vacReplace z U (k x))‖ ≤
            2 * (C * Real.exp (-c * (n : ℝ))) +
              4 * Real.sqrt ε * (C + C * Real.exp (-c * (n : ℝ))) := h
        _ ≤ 2 * (C * Real.exp (-c * (n : ℝ))) +
              4 * Real.sqrt ε * (C + C) :=
          by linarith
        _ = 2 * C * Real.exp (-c * n) + 8 * C * Real.sqrt ε := by ring
    let t : ℝ := Real.exp (-c * (w : ℝ))
    let g : (Fin L → Prop) → (Fin L → ℕ) → Fin L → ℝ := fun p n x =>
      open Classical in if p x then 2 * C * Real.exp (-c * (n x : ℝ)) else 0
    let near : Fin L → Prop := fun x => (m₀ - 3 * w ≤ x.val ∧ x.val < m₀ + w) ∨ (m₁ - w ≤ x.val ∧ x.val < m₁ + 3 * w)
    let gn : Fin L → ℝ := fun x => open Classical in if near x then 2 * C * t + 8 * C * Real.sqrt ε else 0
    have hg_pos : ∀ (p : Fin L → Prop) (n : Fin L → ℕ) x, p x → g p n x = 2 * C * Real.exp (-c * (n x : ℝ)) :=
      fun p n x hx => if_pos hx
    have hg0 : ∀ (p : Fin L → Prop) (n : Fin L → ℕ) x, 0 ≤ g p n x := by
      intro p n x
      simp only [g]
      split_ifs
      · positivity
      · exact le_rfl
    have hgn_pos : ∀ x, near x → gn x = 2 * C * t + 8 * C * Real.sqrt ε := fun x hx => if_pos hx
    have hgn0 : ∀ x, 0 ≤ gn x := by
      intro x
      simp only [gn]
      split_ifs
      · positivity
      · exact le_rfl
    have hgsum : ∀ (p : Fin L → Prop) (n₁ n₂ : Fin L → ℕ), (∀ x, p x → w ≤ min (n₁ x) (n₂ x)) →
        (∀ x y, p x → p y → n₁ x = n₁ y → x = y) → (∀ x y, p x → p y → n₂ x = n₂ y → x = y) →
        ∑ x, g p (fun x => min (n₁ x) (n₂ x)) x ≤ 4 * C * t / (1 - Real.exp (-c)) := by
      intro p n₁ n₂ hn hi₁ hi₂
      have hsum : ∑ x, g p (fun x => min (n₁ x) (n₂ x)) x =
          2 * C * ∑ x ∈ Finset.univ.filter p, Real.exp (-c) ^ min (n₁ x) (n₂ x) := by
        rw [Finset.mul_sum, Finset.sum_filter]
        refine Finset.sum_congr rfl fun x _ => ?_
        simp only [g, Defectbound.exp_neg_mul_nat_eq_pow]
      have hgeo := Defectbound.sum_geometric_min_le (Finset.univ.filter p) n₁ n₂ (w := w) hq0 hq1
        (fun x hx => (hn x (Finset.mem_filter.mp hx).2).trans (min_le_left _ _))
        (fun x hx => (hn x (Finset.mem_filter.mp hx).2).trans (min_le_right _ _))
        (fun x hx y hy hxy => hi₁ x y (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2 hxy)
        (fun x hx y hy hxy => hi₂ x y (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2 hxy)
      rw [hsum]
      calc 2 * C * ∑ x ∈ Finset.univ.filter p, Real.exp (-c) ^ min (n₁ x) (n₂ x)
          ≤ 2 * C * (2 * Real.exp (-c) ^ w / (1 - Real.exp (-c))) := mul_le_mul_of_nonneg_left hgeo (by positivity)
        _ = 4 * C * t / (1 - Real.exp (-c)) := by
          simp only [t, Defectbound.exp_neg_mul_nat_eq_pow]
          ring
    have hnear_card : ((Finset.univ.filter near).card : ℝ) ≤ 8 * w := by
      have h1 : (Finset.univ.filter near).card ≤
          (Finset.Ico (m₀ - 3 * w) (m₀ + w) ∪ Finset.Ico (m₁ - w) (m₁ + 3 * w)).card := by
        refine Finset.card_le_card_of_injOn (fun x => x.val) (fun x hx => ?_) fun x _ y _ hxy => Fin.ext hxy
        have hx' := (Finset.mem_filter.mp hx).2
        rcases hx' with hx' | hx'
        · exact Finset.mem_union_left _ (Finset.mem_Ico.mpr hx')
        · exact Finset.mem_union_right _ (Finset.mem_Ico.mpr hx')
      have h2 := h1.trans (Finset.card_union_le _ _)
      rw [Nat.card_Ico, Nat.card_Ico] at h2
      have h3 : (Finset.univ.filter near).card ≤ 8 * w := by omega
      exact_mod_cast h3
    have hgn_sum : ∑ x, gn x ≤ 8 * w * (2 * C * t + 8 * C * Real.sqrt ε) := by
      have : ∑ x, gn x = ((Finset.univ.filter near).card : ℝ) * (2 * C * t + 8 * C * Real.sqrt ε) := by
        rw [← nsmul_eq_mul, ← Finset.sum_const, Finset.sum_filter]
      rw [this]
      exact mul_le_mul_of_nonneg_right hnear_card (by positivity)
    -- the six families of radii
    let p₁ : Fin L → Prop := fun x => m₀ - w ≤ x.val ∧ x.val < m₁ + w
    let p₂ : Fin L → Prop := fun x => m₀ + w ≤ x.val ∧ x.val < m₁ - w
    let p₃ : Fin L → Prop := fun x => x.val < m₀ - w
    let p₄ : Fin L → Prop := fun x => m₁ + w ≤ x.val
    let p₅ : Fin L → Prop := fun x => x.val < m₀ - 3 * w
    let p₆ : Fin L → Prop := fun x => m₁ + 3 * w ≤ x.val
    let n₁ : Fin L → ℕ := fun x => min (x.val - (m₀ - 2 * w)) (m₁ + 2 * w - 1 - x.val)
    let n₂ : Fin L → ℕ := fun x => min (x.val - m₀) (m₁ - 1 - x.val)
    let n₃ : Fin L → ℕ := fun x => min (m₀ - 1 - x.val) (L - m₁ + x.val)
    let n₄ : Fin L → ℕ := fun x => min (x.val - m₁) (L - x.val + m₀ - 1)
    let n₅ : Fin L → ℕ := fun x => min (m₀ - 2 * w - 1 - x.val) (L - m₁ - 2 * w + x.val)
    let n₆ : Fin L → ℕ := fun x => min (x.val - m₁ - 2 * w) (L - x.val + m₀ - 2 * w - 1)
    have hs₁ : ∑ x, g p₁ n₁ x ≤ 4 * C * t / (1 - Real.exp (-c)) := by
      refine hgsum p₁ _ _ (fun x hx => (Defectbound.ringNbhd_inner_radius x m₀ m₁ w hw hm₀ hm hm₁ hx.1 hx.2).1) ?_ ?_ <;>
      · intro x y hx hy hxy
        simp only [p₁] at hx hy hxy
        exact Fin.ext (by omega)
    have hs₂ : ∑ x, g p₂ n₂ x ≤ 4 * C * t / (1 - Real.exp (-c)) := by
      refine hgsum p₂ _ _ (fun x hx => (Defectbound.ringNbhd_core_radius x m₀ m₁ w hw hm₀ hm hm₁ hx.1 hx.2).1) ?_ ?_ <;>
      · intro x y hx hy hxy
        simp only [p₂] at hx hy hxy
        exact Fin.ext (by omega)
    have hs₃ : ∑ x, g p₃ n₃ x ≤ 4 * C * t / (1 - Real.exp (-c)) := by
      refine hgsum p₃ _ _ (fun x hx => (Defectbound.ringNbhd_outer_left_radius x m₀ m₁ w hw hm₀ hm hm₁ hx).1) ?_ ?_ <;>
      · intro x y hx hy hxy
        simp only [p₃] at hx hy hxy
        exact Fin.ext (by omega)
    have hs₄ : ∑ x, g p₄ n₄ x ≤ 4 * C * t / (1 - Real.exp (-c)) := by
      refine hgsum p₄ _ _ (fun x hx => (Defectbound.ringNbhd_outer_right_radius x m₀ m₁ w hw hm₀ hm hm₁ hx).1) ?_ ?_ <;>
      · intro x y hx hy hxy
        have hxL := x.isLt
        have hyL := y.isLt
        simp only [p₄] at hx hy hxy
        exact Fin.ext (by omega)
    have hs₅ : ∑ x, g p₅ n₅ x ≤ 4 * C * t / (1 - Real.exp (-c)) := by
      refine hgsum p₅ _ _ (fun x hx => (Defectbound.ringNbhd_far_left_radius x m₀ m₁ w hw hm₀ hm hm₁ hx).1) ?_ ?_ <;>
      · intro x y hx hy hxy
        simp only [p₅] at hx hy hxy
        exact Fin.ext (by omega)
    have hs₆ : ∑ x, g p₆ n₆ x ≤ 4 * C * t / (1 - Real.exp (-c)) := by
      refine hgsum p₆ _ _ (fun x hx => (Defectbound.ringNbhd_far_right_radius x m₀ m₁ w hw hm₀ hm hm₁ hx).1) ?_ ?_ <;>
      · intro x y hx hy hxy
        have hxL := x.isLt
        have hyL := y.isLt
        simp only [p₆] at hx hy hxy
        exact Fin.ext (by omega)
    -- the comparison
    let a : Fin L → ℂ := fun x => densityEval η (k x)
    let b : Fin L → ℂ := fun x => densityEval η (vacReplace z Mᶜ (k x))
    let d : Fin L → ℂ := fun x => densityEval η (vacReplace z P (k x))
    let I : Finset (Fin L) := Finset.univ.filter p₁
    have heval_sum : ∀ F : Fin L → LocalObs D L, densityEval η (∑ x, F x) = ∑ x, densityEval η (F x) := by
      intro F
      simp only [densityEval, Matrix.mul_sum, Matrix.trace_sum]
    have henergy : (∑ x, (a x).re) ≤ (∑ x, (d x).re) + e := by
      rw [vacReplace_sum, heval_sum, heval_sum, Complex.re_sum, Complex.re_sum] at hground
      exact hground
    have hlower : κ * ∑ x ∈ M, (densityEval η (siteDefect z x)).re ≤ ∑ x, (b x).re := by
      have hpos := vacReplace_posSemidef z Mᶜ hgap
      have hre : 0 ≤ (densityEval η (vacReplace z Mᶜ (∑ x, k x - (κ : ℂ) • ∑ x : Fin L, siteDefect z x))).re :=
        Defectbound.eval_re_nonneg hη hpos
      rw [vacReplace_sub, vacReplace_smul, vacReplace_sum, vacReplace_sum, Defectbound.eval_sub', heval_sum] at hre
      have hsmul : densityEval η ((κ : ℂ) • ∑ x, vacReplace z Mᶜ (siteDefect z x)) =
          (κ : ℂ) * ∑ x ∈ M, densityEval η (siteDefect z x) := by
        simp only [densityEval, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
        congr 1
        rw [Matrix.mul_sum, Matrix.trace_sum, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x => x ∈ M)]
        rw [Finset.sum_congr rfl (g := fun x => (η * siteDefect z x).trace), Finset.sum_eq_zero (s := Finset.univ.filter fun x => x ∉ M), add_zero]
        · exact Finset.sum_congr (by ext x; simp) fun _ _ => rfl
        · intro x hx
          rw [vacReplace_siteDefect, if_pos (Finset.mem_compl.mpr (Finset.mem_filter.mp hx).2), Matrix.mul_zero, Matrix.trace_zero]
        · intro x hx
          rw [vacReplace_siteDefect, if_neg fun h => Finset.mem_compl.mp h (Finset.mem_filter.mp hx).2]
      rw [hsmul, Complex.sub_re, Complex.re_ofReal_mul, Complex.re_sum, Complex.re_sum] at hre
      linarith
    have hcomp := Defectbound.replacement_energy_comparison I a b d _ e hlower henergy
    have hpoint : ∀ x, (if x ∈ I then ‖a x - b x‖ + ‖d x‖ else ‖a x - d x‖ + ‖b x‖) ≤
        g p₁ n₁ x + g p₂ n₂ x + g p₃ n₃ x + g p₄ n₄ x + g p₅ n₅ x + g p₆ n₆ x + gn x := by
      intro x
      have h1 := hg0 p₁ n₁ x
      have h2 := hg0 p₂ n₂ x
      have h3 := hg0 p₃ n₃ x
      have h4 := hg0 p₄ n₄ x
      have h5 := hg0 p₅ n₅ x
      have h6 := hg0 p₆ n₆ x
      have h7 := hgn0 x
      by_cases hx : p₁ x
      · rw [if_pos (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩)]
        have hd : ‖d x‖ ≤ g p₁ n₁ x := by
          rw [hg_pos p₁ n₁ x hx]
          exact hreplace_subset x _ P (Defectbound.ringNbhd_inner_radius x m₀ m₁ w hw hm₀ hm hm₁ hx.1 hx.2).2
        by_cases hx2 : p₂ x
        · have hab : ‖a x - b x‖ ≤ g p₂ n₂ x := by
            rw [hg_pos p₂ n₂ x hx2]
            refine hreplace_disjoint x _ Mᶜ ?_
            exact Finset.disjoint_left.mpr fun y hy hy' => Finset.mem_compl.mp hy
              ((Defectbound.ringNbhd_core_radius x m₀ m₁ w hw hm₀ hm hm₁ hx2.1 hx2.2).2 hy')
          linarith
        · have hnear : near x := by
            simp only [p₁, p₂, near] at hx hx2 ⊢
            omega
          have hab : ‖a x - b x‖ ≤ gn x := by
            rw [hgn_pos x hnear]
            exact hreplace_shell x w Mᶜ (Defectbound.ringNbhd_inner_inter_subset_shell x m₀ m₁ w hw hm₀ hm hm₁ hx.1 hx.2)
          linarith
      · rw [if_neg fun h => hx (Finset.mem_filter.mp h).2]
        have hout : p₃ x ∨ p₄ x := by
          simp only [p₁, p₃, p₄] at hx ⊢
          omega
        have hb : ‖b x‖ ≤ g p₃ n₃ x + g p₄ n₄ x := by
          rcases hout with h | h
          · have := hreplace_subset x (n₃ x) Mᶜ fun y hy => Finset.mem_compl.mpr fun hyM =>
              Finset.disjoint_left.mp (Defectbound.ringNbhd_outer_left_radius x m₀ m₁ w hw hm₀ hm hm₁ h).2 hy hyM
            rw [hg_pos p₃ n₃ x h]
            linarith
          · have := hreplace_subset x (n₄ x) Mᶜ fun y hy => Finset.mem_compl.mpr fun hyM =>
              Finset.disjoint_left.mp (Defectbound.ringNbhd_outer_right_radius x m₀ m₁ w hw hm₀ hm hm₁ h).2 hy hyM
            rw [hg_pos p₄ n₄ x h]
            linarith
        have had : ‖a x - d x‖ ≤ g p₅ n₅ x + g p₆ n₆ x + gn x := by
          by_cases hf : p₅ x
          · have := hreplace_disjoint x (n₅ x) P
              (Defectbound.ringNbhd_far_left_radius x m₀ m₁ w hw hm₀ hm hm₁ hf).2.symm
            rw [hg_pos p₅ n₅ x hf]
            linarith
          · by_cases hf' : p₆ x
            · have := hreplace_disjoint x (n₆ x) P
                (Defectbound.ringNbhd_far_right_radius x m₀ m₁ w hw hm₀ hm hm₁ hf').2.symm
              rw [hg_pos p₆ n₆ x hf']
              linarith
            · have hnear : near x := by
                simp only [p₃, p₄, p₅, p₆, near] at hout hf hf' ⊢
                omega
              have := hreplace_shell x w P (Defectbound.ringNbhd_outer_inter_subset_shell x m₀ m₁ w hw hm₀ hm hm₁ hout)
              rw [hgn_pos x hnear]
              linarith
        linarith
    have htotal := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) => hpoint x
    simp only [Finset.sum_add_distrib] at htotal
    have habsorb := Defectbound.absorb_replacement_errors (C := C) (q := Real.exp (-c)) (t := t) (s := Real.sqrt ε) (w := (w : ℝ))
      hC.le hq0 hq1 (by exact_mod_cast hw) (Real.sqrt_nonneg ε) (Real.exp_pos _).le
    have hslack : 0 ≤ 8 * C * t / (1 - Real.exp (-c)) :=
      div_nonneg (by positivity) (sub_nonneg.mpr hq1.le)
    have h32 : 32 * C * t / (1 - Real.exp (-c)) = 6 * (4 * C * t / (1 - Real.exp (-c))) + 8 * C * t / (1 - Real.exp (-c)) := by ring
    change κ * ∑ x ∈ M, (densityEval η (siteDefect z x)).re ≤ _
    linarith

end UniqueGroundState1DSpectralGap
