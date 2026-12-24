-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import UniqueGroundState1DSpectralGap.Joining.RingBasics
public import UniqueGroundState1DSpectralGap.Threshold.Circuits
public import UniqueGroundState1DSpectralGap.Uniqueness.DefectBound
public import UniqueGroundState1DSpectralGap.Uniqueness.GroundEnergy

@[expose] public section

namespace UniqueGroundState1DSpectralGap

open scoped BigOperators Matrix ComplexOrder

/-! # A chain with a disentangler has at most one ground state -/

/-- An exponential error is small at some positive integer radius. -/
private theorem exists_exp_error (B μ δ : ℝ) (hμ : 0 < μ) (hδ : 0 < δ) :
    ∃ n : ℕ, 1 ≤ n ∧ B * Real.exp (-μ * n) ≤ δ := by
  obtain ⟨n, hn⟩ := exists_nat_gt (max (1 : ℝ) (B / (μ * δ)))
  have hn_one : (1 : ℝ) < (n : ℝ) :=
    lt_of_le_of_lt (le_max_left _ _) hn
  have hn1 : 1 ≤ n := by
    exact_mod_cast (le_of_lt hn_one)
  have hn_bound : B / (μ * δ) < (n : ℝ) :=
    lt_of_le_of_lt (le_max_right _ _) hn
  have hlinear : B < (n : ℝ) * (μ * δ) :=
    (div_lt_iff₀ (mul_pos hμ hδ)).mp hn_bound
  have hscaled :
      δ * (μ * (n : ℝ) + 1) ≤ δ * Real.exp (μ * (n : ℝ)) :=
    mul_le_mul_of_nonneg_left
      (Real.add_one_le_exp (μ * (n : ℝ))) (le_of_lt hδ)
  have hbound : B ≤ δ * Real.exp (μ * (n : ℝ)) := by
    nlinarith
  have hexp :
      Real.exp (μ * (n : ℝ)) * Real.exp (-μ * (n : ℝ)) = 1 := by
    rw [← Real.exp_add]
    have hcancel : μ * (n : ℝ) + -μ * (n : ℝ) = 0 := by ring
    rw [hcancel, Real.exp_zero]
  refine ⟨n, hn1, ?_⟩
  calc
    B * Real.exp (-μ * (n : ℝ)) ≤
        (δ * Real.exp (μ * (n : ℝ))) * Real.exp (-μ * (n : ℝ)) :=
      mul_le_mul_of_nonneg_right hbound
        (le_of_lt (Real.exp_pos _))
    _ = δ := by rw [mul_assoc, hexp, mul_one]

/-- A linear prefactor does not obstruct exponential decay. -/
private theorem exists_weighted_exp_error (A μ δ : ℝ)
    (hA : 0 ≤ A) (hμ : 0 < μ) (hδ : 0 < δ) :
    ∃ w : ℕ, 1 ≤ w ∧ A * w * Real.exp (-μ * w) ≤ δ := by
  let ν : ℝ := μ / 2
  have hν : 0 < ν := by
    dsimp only [ν]
    positivity
  obtain ⟨w, hw, hwsmall⟩ := exists_exp_error (A / ν) ν δ hν hδ
  have hexp :
      Real.exp (ν * (w : ℝ)) * Real.exp (-ν * (w : ℝ)) = 1 := by
    rw [← Real.exp_add]
    have hcancel : ν * (w : ℝ) + -ν * (w : ℝ) = 0 := by ring
    rw [hcancel, Real.exp_zero]
  have hlinear : ν * (w : ℝ) ≤ Real.exp (ν * (w : ℝ)) := by
    linarith [Real.add_one_le_exp (ν * (w : ℝ))]
  have hweight :
      (w : ℝ) * Real.exp (-ν * (w : ℝ)) ≤ 1 / ν := by
    apply (le_div_iff₀ hν).2
    calc
      ((w : ℝ) * Real.exp (-ν * (w : ℝ))) * ν =
          (ν * (w : ℝ)) * Real.exp (-ν * (w : ℝ)) := by ring
      _ ≤ Real.exp (ν * (w : ℝ)) * Real.exp (-ν * (w : ℝ)) :=
        mul_le_mul_of_nonneg_right hlinear
          (le_of_lt (Real.exp_pos _))
      _ = 1 := hexp
  have hsplit :
      Real.exp (-μ * (w : ℝ)) =
        Real.exp (-ν * (w : ℝ)) * Real.exp (-ν * (w : ℝ)) := by
    have harg :
        -μ * (w : ℝ) = -ν * (w : ℝ) + -ν * (w : ℝ) := by
      dsimp only [ν]
      ring
    rw [harg, Real.exp_add]
  refine ⟨w, hw, ?_⟩
  calc
    A * (w : ℝ) * Real.exp (-μ * (w : ℝ)) =
        ((w : ℝ) * Real.exp (-ν * (w : ℝ))) *
          (A * Real.exp (-ν * (w : ℝ))) := by
      rw [hsplit]
      ring
    _ ≤ (1 / ν) * (A * Real.exp (-ν * (w : ℝ))) :=
      mul_le_mul_of_nonneg_right hweight
        (mul_nonneg hA (le_of_lt (Real.exp_pos _)))
    _ = (A / ν) * Real.exp (-ν * (w : ℝ)) := by ring
    _ ≤ δ := hwsmall

/-- A positive shell-defect threshold can meet any prescribed square-root budget. -/
private theorem exists_sqrt_error (B δ : ℝ) (hB : 0 < B) (hδ : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ B * Real.sqrt ε ≤ δ := by
  have hratio : 0 < δ / B := div_pos hδ hB
  refine ⟨(δ / B) ^ 2, pow_pos hratio 2, ?_⟩
  rw [Real.sqrt_sq (le_of_lt hratio)]
  apply le_of_eq
  field_simp [ne_of_gt hB] <;> ring

/-- Enough shells make their average defect bound smaller than a positive threshold. -/
private theorem exists_shell_count (B ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, 1 ≤ N ∧ B ≤ ε * N := by
  obtain ⟨N, hN⟩ := exists_nat_gt (max (1 : ℝ) (B / ε))
  have hN_one : (1 : ℝ) < (N : ℝ) :=
    lt_of_le_of_lt (le_max_left _ _) hN
  have hN1 : 1 ≤ N := by
    exact_mod_cast (le_of_lt hN_one)
  have hlarge : B < (N : ℝ) * ε :=
    (div_lt_iff₀ hε).mp
      (lt_of_le_of_lt (le_max_right _ _) hN)
  refine ⟨N, hN1, ?_⟩
  calc
    B ≤ (N : ℝ) * ε := le_of_lt hlarge
    _ = ε * (N : ℝ) := mul_comm _ _

private theorem centre_interval_mono (L R S : ℕ) (hRS : R ≤ S) :
    siteInterval L (L / 2 - R) (L / 2 + R + 1) ⊆
      siteInterval L (L / 2 - S) (L / 2 + S + 1) := by
  intro x hx
  simp only [siteInterval, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
  omega

/-- Distinct successive shells in a nested sequence of centred intervals are disjoint. -/
private theorem centre_shells_disjoint (L R w i j : ℕ) (hij : i < j) :
    Disjoint
      (siteInterval L (L / 2 - (R + 2 * w * (i + 1)))
          (L / 2 + (R + 2 * w * (i + 1)) + 1) \
        siteInterval L (L / 2 - (R + 2 * w * i))
          (L / 2 + (R + 2 * w * i) + 1))
      (siteInterval L (L / 2 - (R + 2 * w * (j + 1)))
          (L / 2 + (R + 2 * w * (j + 1)) + 1) \
        siteInterval L (L / 2 - (R + 2 * w * j))
          (L / 2 + (R + 2 * w * j) + 1)) := by
  apply Finset.disjoint_left.mpr
  intro x hx hy
  have hrad : R + 2 * w * (i + 1) ≤ R + 2 * w * j :=
    Nat.add_le_add_left
      (Nat.mul_le_mul_left (2 * w) (Nat.succ_le_of_lt hij)) R
  have hxin := (Finset.mem_sdiff.mp hx).1
  have hxj := centre_interval_mono L _ _ hrad hxin
  exact (Finset.mem_sdiff.mp hy).2 hxj

/-- A uniformly bounded sum on disjoint sets has a set with small average mass. -/
private theorem onesite_exists_small_disjoint_set
    {α : Type*} [DecidableEq α]
    (N : ℕ) (hN : 1 ≤ N) (S : ℕ → Finset α) (q : α → ℝ) (B ε : ℝ)
    (hdis : ∀ i ∈ Finset.range N, ∀ j ∈ Finset.range N,
      i ≠ j → Disjoint (S i) (S j))
    (hfin : ∀ F : Finset α, ∑ x ∈ F, q x ≤ B)
    (hB : B ≤ ε * N) :
    ∃ j : ℕ, j < N ∧ ∑ x ∈ S j, q x ≤ ε := by
  have hsum : (∑ j ∈ Finset.range N, ∑ x ∈ S j, q x) ≤ B := by
    rw [← Finset.sum_biUnion hdis]
    exact hfin _
  by_contra hnone
  have hstrict : ∀ j ∈ Finset.range N, ε < ∑ x ∈ S j, q x := by
    intro j hj
    apply lt_of_not_ge
    intro hle
    exact hnone ⟨j, Finset.mem_range.mp hj, hle⟩
  have hrange : (Finset.range N).Nonempty :=
    ⟨0, Finset.mem_range.mpr (by omega)⟩
  have hlt :
      (∑ j ∈ Finset.range N, ε) <
        ∑ j ∈ Finset.range N, ∑ x ∈ S j, q x :=
    Finset.sum_lt_sum_of_nonempty hrange hstrict
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hlt
  nlinarith

/-- A neighbourhood of a central window stays inside a slightly larger central interval. -/
private theorem onesite_ringNbhd_centre_subset (L m n R : ℕ)
    (hR : n + m ≤ R) (hmargin : R < L / 2) :
    ringNbhd (siteInterval L (L / 2) (L / 2 + m)) n ⊆
      siteInterval L (L / 2 - R) (L / 2 + R + 1) := by
  intro y hy
  simp only [ringNbhd, Finset.mem_filter, Finset.mem_univ, true_and] at hy
  obtain ⟨x, hx, hxy⟩ := hy
  simp only [siteInterval, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
  dsimp only [siteDist] at hxy
  have hxL := x.isLt
  have hyL := y.isLt
  omega

/-- An interval contains at most its prescribed number of sites. -/
private theorem onesite_siteInterval_card_le (L o m : ℕ) :
    (siteInterval L o (o + m)).card ≤ m := by
  classical
  have himage :
      (siteInterval L o (o + m)).image (fun x : Fin L => x.val) ⊆
        Finset.Ico o (o + m) := by
    intro k hk
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hk
    simpa only [siteInterval, Finset.mem_filter, Finset.mem_univ,
      true_and, Finset.mem_Ico] using hx
  calc
    (siteInterval L o (o + m)).card =
        ((siteInterval L o (o + m)).image (fun x : Fin L => x.val)).card :=
      (Finset.card_image_of_injective _ Fin.val_injective).symm
    _ ≤ (Finset.Ico o (o + m)).card := Finset.card_le_card himage
    _ = m := by simp

private theorem onesite_densityEval_sub {D L : ℕ} (η A B : LocalObs D L) :
    densityEval η (A - B) = densityEval η A - densityEval η B := by
  change Matrix.trace (η * (A - B)) =
    Matrix.trace (η * A) - Matrix.trace (η * B)
  rw [Matrix.mul_sub, Matrix.trace_sub]

/-- A density matrix assigns nonnegative expectation to each site defect. -/
private theorem onesite_densityEval_siteDefect_nonneg {D L : ℕ}
    (z : Fin D) {η : LocalObs D L} (hη : IsDensityMatrix η) (x : Fin L) :
    0 ≤ (densityEval η (siteDefect z x)).re := by
  classical
  have hdiag : ∀ s : Fin L → Fin D, (0 : ℂ) ≤ η s s := by
    intro s
    exact hη.1.diag_nonneg
  have hsum (s : Fin L → Fin D) :
      (∑ t : Fin L → Fin D,
        η s t * (if t = s ∧ t x ≠ z then 1 else 0)) =
        if s x ≠ z then η s s else 0 := by
    rw [Finset.sum_eq_single s]
    · by_cases hs : s x ≠ z <;> simp [hs]
    · intro t ht hts
      simp [hts]
    · simp
  have hnonneg : (0 : ℂ) ≤ densityEval η (siteDefect z x) := by
    change (0 : ℂ) ≤
      ∑ s : Fin L → Fin D, ∑ t : Fin L → Fin D,
        η s t * (if t = s ∧ t x ≠ z then 1 else 0)
    simp_rw [hsum]
    apply Finset.sum_nonneg
    intro s hs
    by_cases hx : s x ≠ z
    · simpa [hx] using hdiag s
    · simp [hx]
  exact hnonneg.1

/-- Approximate support suffices to compare an expectation with its vacuum value. -/
private theorem onesite_norm_densityEval_sub_vacuum_of_approx {D L : ℕ}
    (z : Fin D) (U W : Finset (Fin L)) {η : LocalObs D L}
    (hη : IsDensityMatrix η) (K B : LocalObs D L)
    (hB : ActsOn W B) (hWU : W ⊆ U) (e t : ℝ)
    (hclose : opNorm (K - B) ≤ e)
    (hdef : ∑ x ∈ U, (densityEval η (siteDefect z x)).re ≤ t) :
    ‖densityEval η K - K (fun _ => z) (fun _ => z)‖ ≤
      4 * Real.sqrt t * opNorm K + 2 * e := by
  let v : Fin L → Fin D := fun _ => z
  have hreplace : vacReplace z U B = B v v • 1 :=
    vacReplace_of_subset z U W hB hWU
  have htail_eq :
      densityEval η (vacReplace z U K) - K v v =
        densityEval η (vacReplace z U (K - B)) - (K - B) v v := by
    rw [vacReplace_sub, onesite_densityEval_sub, hreplace,
      densityEval_smul, densityEval_one hη, mul_one]
    change densityEval η (vacReplace z U K) - K v v =
      (densityEval η (vacReplace z U K) - B v v) - (K v v - B v v)
    ring
  have htail :
      ‖densityEval η (vacReplace z U K) - K v v‖ ≤ 2 * e := by
    calc
      ‖densityEval η (vacReplace z U K) - K v v‖ =
          ‖densityEval η (vacReplace z U (K - B)) - (K - B) v v‖ :=
        congrArg norm htail_eq
      _ ≤ ‖densityEval η (vacReplace z U (K - B))‖ + ‖(K - B) v v‖ :=
        norm_sub_le _ _
      _ ≤ opNorm (vacReplace z U (K - B)) + opNorm (K - B) :=
        add_le_add (norm_densityEval_le hη _)
          (norm_entry_le_opNorm (K - B) v v)
      _ ≤ e + e :=
        add_le_add ((opNorm_vacReplace_le z U (K - B)).trans hclose) hclose
      _ = 2 * e := by ring
  have hgentle :
      ‖densityEval η K - densityEval η (vacReplace z U K)‖ ≤
        4 * Real.sqrt t * opNorm K := by
    calc
      ‖densityEval η K - densityEval η (vacReplace z U K)‖ ≤
          4 * Real.sqrt (∑ x ∈ U, (densityEval η (siteDefect z x)).re) *
            opNorm K :=
        norm_densityEval_sub_vacReplace_le z U hη K
      _ ≤ 4 * Real.sqrt t * opNorm K :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hdef) (by norm_num))
          (opNorm_nonneg K)
  change ‖densityEval η K - K v v‖ ≤ _
  calc
    ‖densityEval η K - K v v‖ =
        ‖(densityEval η K - densityEval η (vacReplace z U K)) +
          (densityEval η (vacReplace z U K) - K v v)‖ := by
      congr 1
      ring
    _ ≤ ‖densityEval η K - densityEval η (vacReplace z U K)‖ +
        ‖densityEval η (vacReplace z U K) - K v v‖ :=
      norm_add_le _ _
    _ ≤ 4 * Real.sqrt t * opNorm K + 2 * e :=
      add_le_add hgentle htail

/-- Simultaneous unitary conjugation preserves a density expectation. -/
private theorem onesite_densityEval_unitary_conj {D L : ℕ}
    (T : LocalObs D L) (hT : Tᴴ * T = 1) (ρ A : LocalObs D L) :
    densityEval (T * ρ * Tᴴ) (T * A * Tᴴ) = densityEval ρ A := by
  change Matrix.trace ((T * ρ * Tᴴ) * (T * A * Tᴴ)) =
    Matrix.trace (ρ * A)
  have hmul :
      (T * ρ * Tᴴ) * (T * A * Tᴴ) = T * (ρ * A) * Tᴴ := by
    calc
      (T * ρ * Tᴴ) * (T * A * Tᴴ) =
          T * ρ * (Tᴴ * T) * A * Tᴴ := by
        simp only [Matrix.mul_assoc]
      _ = T * (ρ * A) * Tᴴ := by
        rw [hT, Matrix.mul_one]
        simp only [Matrix.mul_assoc]
  rw [hmul, Matrix.trace_mul_cycle, hT, Matrix.one_mul]

/-- States are determined by their evaluations on finite windows. -/
private theorem onesite_state_ext {d : ℕ} {σ τ : InfiniteLineState d}
    (h : ∀ (a : ℤ) (m : ℕ) (A : LocalObs d m),
      σ.eval a m A = τ.eval a m A) :
    σ = τ := by
  have heval : σ.eval = τ.eval := by
    funext a m A
    exact h a m A
  cases σ
  cases τ
  dsimp only at heval
  cases heval
  rfl

/-- Every observable on an empty window is a scalar multiple of the identity. -/
private theorem onesite_eval_zero {d : ℕ} (σ : InfiniteLineState d)
    (a : ℤ) (A : LocalObs d 0) :
    σ.eval a 0 A = A (fun x => Fin.elim0 x) (fun x => Fin.elim0 x) := by
  let v : Fin 0 → Fin d := fun x => Fin.elim0 x
  have hA : A = A v v • (1 : LocalObs d 0) := by
    ext s t
    have hs : s = v := Subsingleton.elim _ _
    have ht : t = v := Subsingleton.elim _ _
    subst s
    subst t
    simp
  change σ.eval a 0 A = A v v
  calc
    σ.eval a 0 A = σ.eval a 0 (A v v • (1 : LocalObs d 0)) :=
      congrArg (σ.eval a 0) hA
    _ = A v v := by
      rw [σ.map_smul, σ.map_one, mul_one]

/-- Two complex numbers with arbitrarily accurate common approximations coincide. -/
private theorem onesite_eq_of_common_approx (x y : ℂ)
    (h : ∀ δ : ℝ, 0 < δ → ∃ b : ℂ, ‖x - b‖ ≤ δ ∧ ‖y - b‖ ≤ δ) :
    x = y := by
  by_contra hne
  have hpos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  obtain ⟨b, hxb, hyb⟩ := h (‖x - y‖ / 4) (by positivity)
  have htriangle : ‖x - y‖ ≤ ‖x - b‖ + ‖y - b‖ := by
    calc
      ‖x - y‖ = ‖(x - b) + (b - y)‖ := by
        congr 1
        ring
      _ ≤ ‖x - b‖ + ‖b - y‖ := norm_add_le _ _
      _ = ‖x - b‖ + ‖y - b‖ := by rw [norm_sub_rev b y]
  linarith

namespace Centred

/-- The term of the Hamiltonian that starts at `x`, in the coordinates of `T`. -/
def term (spec : SpinChainSpec) {L : ℕ} (hL : 0 < L) (T : LocalObs (spec.d * spec.d) L) (x : Fin L) : LocalObs (spec.d * spec.d) L :=
  T * embedOnRing hL x (doubledInteraction spec) * Tᴴ

/-- The same term with vacuum expectation `0`. -/
def centred (spec : SpinChainSpec) {L : ℕ} (hL : 0 < L) (T : LocalObs (spec.d * spec.d) L) (x : Fin L) : LocalObs (spec.d * spec.d) L :=
  term spec hL T x - term spec hL T x (fun _ => dblVac spec) (fun _ => dblVac spec) • 1

theorem opNorm_term_le (spec : SpinChainSpec) {L : ℕ} (hL : 0 < L) (hrL : spec.r ≤ L) {T : LocalObs (spec.d * spec.d) L}
    (hT₁ : T * Tᴴ = 1) (hT₂ : Tᴴ * T = 1) (x : Fin L) : opNorm (term spec hL T x) ≤ entrySum (doubledInteraction spec) := by
  unfold term
  rw [opNorm_conj_unitary hT₁ hT₂, Blocking.embedOnRing_eq_siteOp]
  exact EndTerms.opNorm_siteOp_le (Blocking.ringSite_injective hL hrL x)
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (vecNorm_mulVec_le_entrySum _)

theorem opNorm_one_le {ι : Type*} [Fintype ι] [DecidableEq ι] : opNorm (1 : Matrix ι ι ℂ) ≤ 1 :=
  opNorm_le_of_vecNorm zero_le_one fun v => by rw [Matrix.one_mulVec, one_mul]

theorem opNorm_centred_le (spec : SpinChainSpec) {L : ℕ} (hL : 0 < L) (hrL : spec.r ≤ L) {T : LocalObs (spec.d * spec.d) L}
    (hT₁ : T * Tᴴ = 1) (hT₂ : Tᴴ * T = 1) (x : Fin L) : opNorm (centred spec hL T x) ≤ 2 * entrySum (doubledInteraction spec) := by
  have h := opNorm_term_le spec hL hrL hT₁ hT₂ x
  have h1 := opNorm_sub_le (term spec hL T x) (term spec hL T x (fun _ => dblVac spec) (fun _ => dblVac spec) • 1)
  have h2 : opNorm (term spec hL T x (fun _ => dblVac spec) (fun _ => dblVac spec) • (1 : LocalObs (spec.d * spec.d) L)) ≤
      entrySum (doubledInteraction spec) := by
    rw [opNorm_smul]
    calc _ ≤ ‖term spec hL T x (fun _ => dblVac spec) (fun _ => dblVac spec)‖ * 1 := mul_le_mul_of_nonneg_left opNorm_one_le (norm_nonneg _)
      _ ≤ _ := by rw [mul_one]; exact (norm_entry_le_opNorm _ _ _).trans h
  unfold centred
  linarith

theorem actsOn_sub_smul_one {D L : ℕ} {U : Finset (Fin L)} {B : LocalObs D L} (hB : ActsOn U B) (c : ℂ) : ActsOn U (B - c • 1) := by
  have h1 := actsOn_one (D := D) U
  constructor
  · intro σ τ h
    rw [Matrix.sub_apply, Matrix.smul_apply, hB.1 σ τ h, h1.1 σ τ h, smul_zero, sub_zero]
  · intro σ τ σ' τ' h₁ h₂ h₃
    rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.smul_apply, hB.2 σ τ σ' τ' h₁ h₂ h₃, h1.2 σ τ σ' τ' h₁ h₂ h₃]

theorem ringNbhd_arc_subset {L r : ℕ} (hL : 0 < L) (hrL : r ≤ L) (x : Fin L) (n : ℕ) (hn : r ≤ n) :
    ringNbhd (ringArc hL x.val r) (n - r) ⊆ ringNbhd {x} n := by
  intro y hy
  simp only [ringNbhd, ringArc, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_singleton] at hy ⊢
  obtain ⟨x', ⟨i, rfl⟩, hdist⟩ := hy
  refine ⟨x, rfl, ?_⟩
  have hi := i.isLt
  have hx := x.isLt
  have hy := y.isLt
  simp only [siteDist, ringSite, Nat.mod_eq_of_lt hx] at hdist ⊢
  by_cases hwrap : x.val + i.val < L
  · rw [Nat.mod_eq_of_lt hwrap] at hdist
    omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hdist
    omega

/-- The centred terms are exponentially local. -/
theorem centred_local (spec : SpinChainSpec) {L : ℕ} (hL : 0 < L) (hrL : spec.r ≤ L) {T : LocalObs (spec.d * spec.d) L}
    (hT₁ : T * Tᴴ = 1) (hT₂ : Tᴴ * T = 1) {C μ : ℝ} (hC : 0 < C) (hμ : 0 < μ)
    (hlocal : ∀ (X : Finset (Fin L)) (A : LocalObs (spec.d * spec.d) L), X.Nonempty → ActsOn X A → ∀ n : ℕ,
      ∃ B, ActsOn (ringNbhd X n) B ∧ opNorm (T * A * Tᴴ - B) ≤ C * X.card * opNorm A * Real.exp (-μ * n)) (x : Fin L) (n : ℕ) :
    ∃ B, ActsOn (ringNbhd {x} n) B ∧ opNorm (centred spec hL T x - B) ≤
      (2 * entrySum (doubledInteraction spec) * Real.exp (μ * spec.r) +
        C * spec.r * entrySum (doubledInteraction spec) * Real.exp (μ * spec.r) + 1) * Real.exp (-μ * n) := by
  set cp := entrySum (doubledInteraction spec) with hcpdef
  have hcp : 0 ≤ cp := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hen : 0 < Real.exp (-μ * n) := Real.exp_pos _
  by_cases hn : spec.r ≤ n
  · have hne : (ringArc hL x.val spec.r).Nonempty := by
      refine ⟨_, Finset.mem_image.mpr ⟨⟨0, spec.hr⟩, Finset.mem_univ _, rfl⟩⟩
    obtain ⟨B, hB, hclose⟩ := hlocal _ _ hne (Circuits.actsOn_embedOnRing hL x (doubledInteraction spec)) (n - spec.r)
    refine ⟨B - term spec hL T x (fun _ => dblVac spec) (fun _ => dblVac spec) • 1,
      (actsOn_sub_smul_one hB _).mono (ringNbhd_arc_subset hL hrL x n hn), ?_⟩
    have heq : centred spec hL T x - (B - term spec hL T x (fun _ => dblVac spec) (fun _ => dblVac spec) • 1) =
        T * embedOnRing hL x (doubledInteraction spec) * Tᴴ - B := by
      unfold centred term
      abel
    rw [heq]
    have hcard : ((ringArc hL x.val spec.r).card : ℝ) ≤ spec.r := by
      have := Finset.card_image_le (s := (Finset.univ : Finset (Fin spec.r)))
        (f := fun j : Fin spec.r => ringSite L hL ⟨x.val % L, Nat.mod_lt _ hL⟩ j.val)
      rw [Finset.card_univ, Fintype.card_fin] at this
      exact_mod_cast this
    have hnorm : opNorm (embedOnRing hL x (doubledInteraction spec)) ≤ cp := by
      have := opNorm_term_le spec hL hrL hT₁ hT₂ x
      unfold term at this
      rwa [opNorm_conj_unitary hT₁ hT₂] at this
    have hexp : Real.exp (-μ * ((n - spec.r : ℕ) : ℝ)) = Real.exp (μ * spec.r) * Real.exp (-μ * n) := by
      rw [← Real.exp_add, Nat.cast_sub hn]
      congr 1
      ring
    have h1 : C * (ringArc hL x.val spec.r).card * opNorm (embedOnRing hL x (doubledInteraction spec)) ≤ C * spec.r * cp :=
      mul_le_mul (mul_le_mul_of_nonneg_left hcard hC.le) hnorm (opNorm_nonneg _) (by positivity)
    refine hclose.trans ?_
    rw [hexp]
    calc _ ≤ C * spec.r * cp * (Real.exp (μ * spec.r) * Real.exp (-μ * n)) := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = (C * spec.r * cp * Real.exp (μ * spec.r)) * Real.exp (-μ * n) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by have : 0 ≤ 2 * cp * Real.exp (μ * spec.r) := by positivity
                                              linarith) hen.le
  · refine ⟨0, ⟨fun _ _ _ => rfl, fun _ _ _ _ _ _ _ => rfl⟩, ?_⟩
    rw [sub_zero]
    have hexp : 1 ≤ Real.exp (μ * spec.r) * Real.exp (-μ * n) := by
      rw [← Real.exp_add]
      refine Real.one_le_exp ?_
      have : (n : ℝ) ≤ spec.r := by exact_mod_cast (not_le.mp hn).le
      nlinarith
    calc opNorm (centred spec hL T x) ≤ 2 * cp * 1 := by rw [mul_one]; exact opNorm_centred_le spec hL hrL hT₁ hT₂ x
      _ ≤ 2 * cp * (Real.exp (μ * spec.r) * Real.exp (-μ * n)) := mul_le_mul_of_nonneg_left hexp (by positivity)
      _ = (2 * cp * Real.exp (μ * spec.r)) * Real.exp (-μ * n) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by have : 0 ≤ C * spec.r * cp * Real.exp (μ * spec.r) := by positivity
                                              linarith) hen.le

/-- The centred terms add up to the Hamiltonian, less its ground energy. -/
theorem sum_centred (spec : SpinChainSpec) {L : ℕ} (hL : 1 ≤ L) {T : LocalObs (spec.d * spec.d) L} (hT₁ : T * Tᴴ = 1) {E : ℝ}
    (hvac : (T * (doubledRingHamiltonian spec L hL - ((2 * E : ℝ) : ℂ) • 1) * Tᴴ) (fun _ => dblVac spec) (fun _ => dblVac spec) = 0) :
    ∑ x, centred spec hL T x = T * doubledRingHamiltonian spec L hL * Tᴴ - ((2 * E : ℝ) : ℂ) • 1 := by
  have hterm : ∑ x, term spec hL T x = T * doubledRingHamiltonian spec L hL * Tᴴ := by
    unfold term doubledRingHamiltonian
    rw [Finset.mul_sum, Finset.sum_mul]
  have hshift : T * (doubledRingHamiltonian spec L hL - ((2 * E : ℝ) : ℂ) • 1) * Tᴴ =
      T * doubledRingHamiltonian spec L hL * Tᴴ - ((2 * E : ℝ) : ℂ) • 1 := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hT₁]
  rw [hshift, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, sub_eq_zero] at hvac
  unfold centred
  rw [Finset.sum_sub_distrib, hterm, ← Finset.sum_smul]
  congr 2
  rw [← hvac, ← hterm, Matrix.sum_apply]

/-- Replacing sites far from the two ends hardly changes the operators that come from the ends. -/
theorem ends_replace (spec : SpinChainSpec) {L : ℕ} (hL : 0 < L) (hrL : spec.r ≤ L) {T : LocalObs (spec.d * spec.d) L} {C μ : ℝ} (hC : 0 < C)
    (hlocal : ∀ (X : Finset (Fin L)) (A : LocalObs (spec.d * spec.d) L), X.Nonempty → ActsOn X A → ∀ n : ℕ,
      ∃ B, ActsOn (ringNbhd X n) B ∧ opNorm (T * A * Tᴴ - B) ≤ C * X.card * opNorm A * Real.exp (-μ * n)) (ℓ m₀ m₁ : ℕ)
    (h₀ : spec.r + ℓ ≤ m₀) (h₁ : m₁ + spec.r + ℓ ≤ L) (A : LocalObs (spec.d * spec.d) L)
    (hA : ActsOn (siteInterval L 0 spec.r ∪ siteInterval L (L - spec.r) L) A) :
    opNorm (T * A * Tᴴ - vacReplace (dblVac spec) (siteInterval L m₀ m₁) (T * A * Tᴴ)) ≤
      4 * C * spec.r * Real.exp (-μ * ℓ) * opNorm A := by
  have hne : (siteInterval L 0 spec.r ∪ siteInterval L (L - spec.r) L).Nonempty := by
    refine ⟨⟨0, hL⟩, Finset.mem_union_left _ ?_⟩
    simp only [siteInterval, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨le_rfl, spec.hr⟩
  obtain ⟨B, hB, hclose⟩ := hlocal _ A hne hA ℓ
  have hdisj : siteInterval L m₀ m₁ ∩ ringNbhd (siteInterval L 0 spec.r ∪ siteInterval L (L - spec.r) L) ℓ = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro y hy
    simp only [ringNbhd, siteInterval, siteDist, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hy
    obtain ⟨hy1, x, hx, hd⟩ := hy
    have hxL := x.isLt
    have hyL := y.isLt
    omega
  have hfix : vacReplace (dblVac spec) (siteInterval L m₀ m₁) B = B := by
    rw [vacReplace_inter _ _ _ hB, hdisj, vacReplace_empty]
  have hcard : ((siteInterval L 0 spec.r ∪ siteInterval L (L - spec.r) L).card : ℝ) ≤ 2 * spec.r := by
    have hc : ∀ a b, (siteInterval L a b).card ≤ b - a := by
      intro a b
      have : (siteInterval L a b).card ≤ (Finset.Ico a b).card :=
        Finset.card_le_card_of_injOn (fun x => x.val) (fun x hx => Finset.mem_coe.mpr (Finset.mem_Ico.mpr (Finset.mem_filter.mp hx).2))
          fun x _ y _ h => Fin.ext h
      rwa [Nat.card_Ico] at this
    have h1 := (Finset.card_union_le _ _).trans (Nat.add_le_add (hc 0 spec.r) (hc (L - spec.r) L))
    have h2 : (siteInterval L 0 spec.r ∪ siteInterval L (L - spec.r) L).card ≤ 2 * spec.r := by omega
    exact_mod_cast h2
  have heq : T * A * Tᴴ - vacReplace (dblVac spec) (siteInterval L m₀ m₁) (T * A * Tᴴ) =
      (T * A * Tᴴ - B) - vacReplace (dblVac spec) (siteInterval L m₀ m₁) (T * A * Tᴴ - B) := by
    rw [vacReplace_sub, hfix]
    abel
  rw [heq]
  have h3 := opNorm_sub_le (T * A * Tᴴ - B) (vacReplace (dblVac spec) (siteInterval L m₀ m₁) (T * A * Tᴴ - B))
  have h4 := opNorm_vacReplace_le (dblVac spec) (siteInterval L m₀ m₁) (T * A * Tᴴ - B)
  have h5 : C * (siteInterval L 0 spec.r ∪ siteInterval L (L - spec.r) L).card * opNorm A * Real.exp (-μ * ℓ) ≤
      C * (2 * spec.r) * opNorm A * Real.exp (-μ * ℓ) := by
    have := opNorm_nonneg A
    gcongr
  calc _ ≤ 2 * (C * (2 * spec.r) * opNorm A * Real.exp (-μ * ℓ)) := by linarith
    _ = _ := by ring

end Centred

/-- In the coordinates of the disentangler every ground state of the line has few defects near a given site, uniformly in the ring. -/
theorem defects_near_centre (spec : SpinChainSpec) (κ C μ : ℝ) (L₁ : ℕ)
    (T : ∀ L : ℕ, LocalObs (spec.d * spec.d) L) (hκ : 0 < κ) (hC : 0 < C) (hμ : 0 < μ)
    (hT : ∀ (L : ℕ) (hL : 1 ≤ L), L₁ ≤ L →
      T L * (T L)ᴴ = 1 ∧ (T L)ᴴ * T L = 1 ∧
      (∀ ψ : (Fin L → Fin spec.d) → ℂ, star ψ ⬝ᵥ ψ = 1 →
        ringHamiltonian spec L hL (OnSiteSymmetry.one spec) *ᵥ ψ = (ringGroundEnergy spec L hL (OnSiteSymmetry.one spec) : ℂ) • ψ →
        T L *ᵥ doubledVector ψ = Pi.single (fun _ => dblVac spec) 1) ∧
      (T L * (doubledRingHamiltonian spec L hL -
        ((2 * ringGroundEnergy spec L hL (OnSiteSymmetry.one spec) : ℝ) : ℂ) • 1) * (T L)ᴴ -
          (κ : ℂ) • ∑ x : Fin L, siteDefect (dblVac spec) x).PosSemidef ∧
      ∀ (X : Finset (Fin L)) (A : LocalObs (spec.d * spec.d) L), X.Nonempty → ActsOn X A → ∀ n : ℕ,
        (∃ B, ActsOn (ringNbhd X n) B ∧ opNorm (T L * A * (T L)ᴴ - B) ≤ C * X.card * opNorm A * Real.exp (-μ * n)) ∧
        (∃ B, ActsOn (ringNbhd X n) B ∧ opNorm ((T L)ᴴ * A * T L - B) ≤ C * X.card * opNorm A * Real.exp (-μ * n)))
    (R : ℕ) (t : ℝ) (ht : 0 < t) :
    ∃ L₂ : ℕ, ∀ (L : ℕ) (hL : 1 ≤ L), L₂ ≤ L → ∀ (σ : InfiniteLineState spec.d), IsGroundState spec σ → ∀ (a : ℤ)
      (ψ : (Fin L → Fin spec.d) → ℂ), star ψ ⬝ᵥ ψ = 1 →
        ringHamiltonian spec L hL (OnSiteSymmetry.one spec) *ᵥ ψ = (ringGroundEnergy spec L hL (OnSiteSymmetry.one spec) : ℂ) • ψ →
        ∑ x ∈ siteInterval L (L / 2 - R) (L / 2 + R + 1),
          (densityEval (T L * (doubledGroundIsometry ψ * stateDensityMatrix σ a L * (doubledGroundIsometry ψ)ᴴ) * (T L)ᴴ)
            (siteDefect (dblVac spec) x)).re ≤ t := by
  classical
  let cp : ℝ := entrySum (doubledInteraction spec)
  have hcp : 0 ≤ cp := by
    dsimp only [cp, entrySum]
    exact Finset.sum_nonneg (fun i _ =>
      Finset.sum_nonneg (fun j _ => norm_nonneg _))
  let C' : ℝ :=
    2 * cp * Real.exp (μ * spec.r) +
      C * spec.r * cp * Real.exp (μ * spec.r) + 1
  have hC' : 0 < C' := by
    dsimp only [C']
    positivity
  obtain ⟨A, hA, hfew⟩ := defects_le_of_ground C' μ hC' hμ
  obtain ⟨G, hG, henergy⟩ := energy_le_vacReplace spec

  obtain ⟨w, hw, hwsmall⟩ :=
    exists_weighted_exp_error A μ (κ * t / 4)
      (le_of_lt hA) hμ (by positivity)
  have hwpos : (0 : ℝ) < (w : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hw)
  obtain ⟨ε, hε, hεsmall⟩ :=
    exists_sqrt_error (A * (w : ℝ)) (κ * t / 4)
      (mul_pos hA hwpos) (by positivity)

  obtain ⟨M_p, hMp_nn, hMp_up, hMp_lo⟩ :=
    exists_hermitian_opNorm_bound spec.hp_herm
  let B : ℝ :=
    6 * ((spec.r - 1 : ℕ) : ℝ) * M_p / κ
  obtain ⟨N, hN, hNbound⟩ := exists_shell_count B ε hε
  let R' : ℕ := R + 2 * w * N

  obtain ⟨ℓ, hℓ, hℓsmall⟩ :=
    exists_exp_error (4 * C * (spec.r : ℝ) * G) μ
      (κ * t / 2) hμ (by positivity)
  have herrors :
      G * (4 * C * (spec.r : ℝ) * Real.exp (-μ * (ℓ : ℝ))) +
        A * ((w : ℝ) * (Real.sqrt ε + Real.exp (-μ * (w : ℝ)))) ≤ κ * t := by
    calc
      G * (4 * C * (spec.r : ℝ) * Real.exp (-μ * (ℓ : ℝ))) +
          A * ((w : ℝ) * (Real.sqrt ε + Real.exp (-μ * (w : ℝ)))) =
          (4 * C * (spec.r : ℝ) * G * Real.exp (-μ * (ℓ : ℝ))) +
            (A * (w : ℝ) * Real.sqrt ε) +
            (A * (w : ℝ) * Real.exp (-μ * (w : ℝ))) := by ring
      _ ≤ κ * t / 2 + κ * t / 4 + κ * t / 4 :=
        add_le_add (add_le_add hℓsmall hεsmall) hwsmall
      _ = κ * t := by ring

  refine ⟨L₁ + 2 * (R' + ℓ + 3 * w + 3 * spec.r + 10), ?_⟩
  intro L hL hlarge σ hσ a ψ hψnorm hψeig
  have hL₁ : L₁ ≤ L := by omega
  have hLrange : 2 * spec.r < L := by omega
  have hmargin : R' + ℓ + 3 * w + 3 * spec.r + 9 < L / 2 := by
    omega
  obtain ⟨hTT, hTstarT, hground, hgap, hlocal⟩ := hT L hL hL₁
  have hvac := hground ψ hψnorm hψeig
  let η : LocalObs (spec.d * spec.d) L :=
    T L * (doubledGroundIsometry ψ * stateDensityMatrix σ a L *
      (doubledGroundIsometry ψ)ᴴ) * (T L)ᴴ
  change ∑ x ∈ siteInterval L (L / 2 - R) (L / 2 + R + 1),
    (densityEval η (siteDefect (dblVac spec) x)).re ≤ t
  suffices hscaled :
      κ * (∑ x ∈ siteInterval L (L / 2 - R) (L / 2 + R + 1),
        (densityEval η (siteDefect (dblVac spec) x)).re) ≤ κ * t by
    by_contra hnot
    exact (not_lt_of_ge hscaled)
      (mul_lt_mul_of_pos_left (lt_of_not_ge hnot) hκ)
  refine le_trans ?_ herrors

  let q : Fin L → ℝ :=
    fun x => (densityEval η (siteDefect (dblVac spec) x)).re
  let M : ℕ → Finset (Fin L) := fun j =>
    siteInterval L (L / 2 - (R + 2 * w * j))
      (L / 2 + (R + 2 * w * j) + 1)
  let S : ℕ → Finset (Fin L) := fun j => M (j + 1) \ M j
  let err : ℝ :=
    G * (4 * C * (spec.r : ℝ) * Real.exp (-μ * (ℓ : ℝ))) +
      A * ((w : ℝ) * (Real.sqrt ε + Real.exp (-μ * (w : ℝ))))
  change κ * (∑ x ∈ siteInterval L (L / 2 - R) (L / 2 + R + 1), q x) ≤ err

  have hdis : ∀ i ∈ Finset.range N, ∀ j ∈ Finset.range N,
      i ≠ j → Disjoint (S i) (S j) := by
    intro i hi j hj hij
    rcases lt_or_gt_of_ne hij with hij | hji
    · exact centre_shells_disjoint L R w i j hij
    · exact (centre_shells_disjoint L R w j i hji).symm

  suffices hdata :
      (∀ x, 0 ≤ q x) ∧
      (∀ F : Finset (Fin L), ∑ x ∈ F, q x ≤ B) ∧
      (∀ j : ℕ, j < N → (∑ x ∈ S j, q x) ≤ ε →
        κ * (∑ x ∈ M j, q x) ≤ err) by
    obtain ⟨hq, hfin, hinterior⟩ := hdata
    obtain ⟨j, hj, hshell⟩ :=
      onesite_exists_small_disjoint_set N hN S q B ε hdis hfin hNbound
    have hsub :
        siteInterval L (L / 2 - R) (L / 2 + R + 1) ⊆ M j :=
      centre_interval_mono L R (R + 2 * w * j) (by omega)
    have hsum :
        (∑ x ∈ siteInterval L (L / 2 - R) (L / 2 + R + 1), q x) ≤
          ∑ x ∈ M j, q x :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun x _ _ => hq x)
    exact (mul_le_mul_of_nonneg_left hsum (le_of_lt hκ)).trans
      (hinterior j hj hshell)

  have hbound (F : Finset (Fin L)) :
      IsDensityMatrix η ∧ ∑ x ∈ F, q x ≤ B := by
    exact disentangled_defect_sum_le_of_excess_energy
      spec σ hσ a L hLrange M_p hMp_nn hMp_up hMp_lo
      ψ hψnorm hψeig (T L) hTstarT
      (fun x : Fin L => siteDefect (dblVac spec) x)
      (fun x => siteDefect_posSemidef (dblVac spec) x)
      hκ hgap F
  have hη : IsDensityMatrix η := (hbound ∅).1
  refine ⟨?_, (fun F => (hbound F).2), ?_⟩
  · intro x
    exact onesite_densityEval_siteDefect_nonneg (dblVac spec) hη x
  · intro j hj hshell
    have hrange : 2 * w * (j + 1) ≤ 2 * w * N := Nat.mul_le_mul_left _ hj
    have hstep : 2 * w * (j + 1) = 2 * w * j + 2 * w := by ring
    have hR' : R + 2 * w * j + 2 * w ≤ R' := by
      simp only [R']
      omega
    have hrL : spec.r ≤ L := by omega
    have hupper : siteInterval L (L / 2 - (R + 2 * w * j) - 2 * w) (L / 2 + (R + 2 * w * j) + 1 + 2 * w) = M (j + 1) := by
      simp only [M]
      congr 1 <;> omega
    have hvac0 := Circuits.vacuum_energy_zero spec L hL hTstarT hground (fun _ => dblVac spec)
    have hsum := Centred.sum_centred spec hL hTT hvac0
    have hgap' : (∑ x, Centred.centred spec hL (T L) x - (κ : ℂ) • ∑ x : Fin L, siteDefect (dblVac spec) x).PosSemidef := by
      have hshift : T L * (doubledRingHamiltonian spec L hL -
          ((2 * ringGroundEnergy spec L hL (OnSiteSymmetry.one spec) : ℝ) : ℂ) • 1) * (T L)ᴴ =
          T L * doubledRingHamiltonian spec L hL * (T L)ᴴ - ((2 * ringGroundEnergy spec L hL (OnSiteSymmetry.one spec) : ℝ) : ℂ) • 1 := by
        rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hTT]
      rw [hsum, ← hshift]
      exact hgap
    have he := henergy σ hσ a L hL hLrange ψ hψnorm hψeig (T L) hTT hTstarT (M (j + 1)) (4 * C * (spec.r : ℝ) * Real.exp (-μ * (ℓ : ℝ)))
      (by positivity) (by
        intro A' hA'
        rw [← hupper]
        exact Centred.ends_replace spec hL hrL hC (fun X A'' hX hA'' n => (hlocal X A'' hX hA'' n).1) ℓ _ _ (by omega) (by omega) A' hA')
    have hone : densityEval η ((((2 * ringGroundEnergy spec L hL (OnSiteSymmetry.one spec) : ℝ) : ℂ)) • (1 : LocalObs (spec.d * spec.d) L)) =
        ((2 * ringGroundEnergy spec L hL (OnSiteSymmetry.one spec) : ℝ) : ℂ) := by
      simp only [densityEval, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, hη.2, smul_eq_mul, mul_one]
    have hground' : (densityEval η (∑ x, Centred.centred spec hL (T L) x)).re ≤
        (densityEval η (vacReplace (dblVac spec) (siteInterval L (L / 2 - (R + 2 * w * j) - 2 * w) (L / 2 + (R + 2 * w * j) + 1 + 2 * w))
          (∑ x, Centred.centred spec hL (T L) x))).re + G * (4 * C * (spec.r : ℝ) * Real.exp (-μ * (ℓ : ℝ))) := by
      rw [hupper, hsum, vacReplace_sub, vacReplace_smul, vacReplace_one, Defectbound.eval_sub', Defectbound.eval_sub', hone, Complex.sub_re,
        Complex.sub_re]
      have he' := he
      dsimp only at he'
      linarith
    exact hfew _ L (dblVac spec) (Centred.centred spec hL (T L))
      (fun x => (Centred.opNorm_centred_le spec hL hrL hTT hTstarT x).trans (by
        have h1 : 1 ≤ Real.exp (μ * spec.r) := Real.one_le_exp (by positivity)
        have h2 : 2 * cp * 1 ≤ 2 * cp * Real.exp (μ * spec.r) := mul_le_mul_of_nonneg_left h1 (by positivity)
        have h3 : 0 ≤ C * spec.r * cp * Real.exp (μ * spec.r) := by positivity
        simp only [C']
        linarith))
      (fun x n => Centred.centred_local spec hL hrL hTT hTstarT hC hμ (fun X A'' hX hA'' n' => (hlocal X A'' hX hA'' n').1) x n)
      (fun x => by
        unfold Centred.centred
        rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, sub_self])
      κ hκ hgap' η hη (L / 2 - (R + 2 * w * j)) (L / 2 + (R + 2 * w * j) + 1) w hw (by omega) (by omega) (by omega) ε _ hε.le
      (by rw [hupper]; exact hshell) hground'

/-- **At most one ground state.** -/
theorem groundState_eq_of_disentangler (spec : SpinChainSpec) {T : ∀ L : ℕ, LocalObs (spec.d * spec.d) L} (h : IsDisentangler spec T)
    (σ₁ σ₂ : InfiniteLineState spec.d)
    (h₁ : IsGroundState spec σ₁) (h₂ : IsGroundState spec σ₂) : σ₁ = σ₂ := by
  classical
  obtain ⟨κ, C, μ, L₁, hκ, hC, hμ, hT⟩ := h
  apply onesite_state_ext
  intro a m A
  cases m with
  | zero =>
      exact (onesite_eval_zero σ₁ a A).trans (onesite_eval_zero σ₂ a A).symm
  | succ m =>
      apply onesite_eq_of_common_approx
      intro δ hδ
      let cA : ℝ := entrySum A
      have hcA : 0 ≤ cA := by
        dsimp only [cA, entrySum]
        exact Finset.sum_nonneg (fun i _ =>
          Finset.sum_nonneg (fun j _ => norm_nonneg _))
      obtain ⟨n, hn, hnsmall⟩ :=
        exists_exp_error (C * (m + 1 : ℕ) * cA) μ (δ / 4) hμ (by positivity)
      obtain ⟨t, ht, htsmall⟩ :=
        exists_sqrt_error (4 * (cA + δ)) (δ / 2) (by positivity) (by positivity)
      have hbudget : 4 * Real.sqrt t * (cA + δ) ≤ δ / 2 := by
        calc
          4 * Real.sqrt t * (cA + δ) = 4 * (cA + δ) * Real.sqrt t := by ring
          _ ≤ δ / 2 := htsmall

      let R : ℕ := n + (m + 1)
      obtain ⟨L₂, hdefects⟩ :=
        defects_near_centre spec κ C μ L₁ T hκ hC hμ hT R t ht
      let L : ℕ := max L₁ (max L₂ (2 * (R + spec.r + 2)))
      have hLL₁ : L₁ ≤ L := le_max_left _ _
      have hLL₂ : L₂ ≤ L :=
        le_trans (le_max_left _ _) (le_max_right _ _)
      have hL : 1 ≤ L := by
        dsimp only [L]
        omega
      have hmargin : R < L / 2 := by
        dsimp only [L]
        omega
      have hfit : L / 2 + (m + 1) ≤ L := by
        dsimp only [R] at hmargin
        omega
      obtain ⟨ψ, hψnorm, hψeig⟩ :=
        exists_ring_ground_vector spec L hL (OnSiteSymmetry.one spec)
      obtain ⟨hTT, hTstarT, hground, hgap, hlocal⟩ := hT L hL hLL₁

      have hdef₁ :=
        hdefects L hL hLL₂ σ₁ h₁ (a - (L / 2 : ℕ)) ψ hψnorm hψeig
      have hdef₂ :=
        hdefects L hL hLL₂ σ₂ h₂ (a - (L / 2 : ℕ)) ψ hψnorm hψeig

      let X : Finset (Fin L) :=
        siteInterval L (L / 2) (L / 2 + (m + 1))
      let U : Finset (Fin L) :=
        siteInterval L (L / 2 - R) (L / 2 + R + 1)
      have hX : X.Nonempty := by
        have hxlt : L / 2 < L := by omega
        refine ⟨⟨L / 2, hxlt⟩, ?_⟩
        simp only [X, siteInterval, Finset.mem_filter, Finset.mem_univ,
          true_and, Fin.val_mk]
        omega
      have hnbhd : ringNbhd X n ⊆ U :=
        onesite_ringNbhd_centre_subset L (m + 1) n R (by
          dsimp only [R]
          omega) hmargin
      have hXcard : X.card ≤ m + 1 :=
        onesite_siteInterval_card_le L (L / 2) (m + 1)
      have hXcardR : (X.card : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by
        exact_mod_cast hXcard

      obtain ⟨P, hP, hPnorm, hPeval⟩ :=
        exists_doubled_window_observable
          spec a (m + 1) L (L / 2) hfit A ψ hψnorm
      let K : LocalObs (spec.d * spec.d) L := T L * P * (T L)ᴴ
      have hKnorm : opNorm K ≤ cA := by
        dsimp only [K]
        rw [opNorm_conj_unitary hTT hTstarT]
        exact hPnorm
      obtain ⟨B, hB, hclose⟩ := (hlocal X P hX hP n).1
      have hlocalbound :
          C * X.card * opNorm P * Real.exp (-μ * (n : ℝ)) ≤
            C * (m + 1 : ℕ) * cA * Real.exp (-μ * (n : ℝ)) := by
        apply mul_le_mul_of_nonneg_right _ (le_of_lt (Real.exp_pos _))
        exact mul_le_mul
          (mul_le_mul_of_nonneg_left hXcardR (le_of_lt hC))
          hPnorm (opNorm_nonneg P)
          (mul_nonneg (le_of_lt hC) (Nat.cast_nonneg _))
      have hclose' : opNorm (K - B) ≤ δ / 4 :=
        hclose.trans (hlocalbound.trans hnsmall)

      let η : InfiniteLineState spec.d → LocalObs (spec.d * spec.d) L :=
        fun σ => T L *
          (doubledGroundIsometry ψ *
            stateDensityMatrix σ (a - (L / 2 : ℕ)) L *
            (doubledGroundIsometry ψ)ᴴ) * (T L)ᴴ
      have hη (σ : InfiniteLineState spec.d) : IsDensityMatrix (η σ) := by
        exact unitary_conj_isDensityMatrix (T L) hTstarT
          (doubledGroundState_isDensityMatrix ψ hψnorm
            (stateDensityMatrix_isDensityMatrix σ (a - (L / 2 : ℕ)) L))
      have heval (σ : InfiniteLineState spec.d) :
          densityEval (η σ) K = σ.eval a (m + 1) A := by
        exact
          (onesite_densityEval_unitary_conj (T L) hTstarT
            (doubledGroundIsometry ψ *
              stateDensityMatrix σ (a - (L / 2 : ℕ)) L *
              (doubledGroundIsometry ψ)ᴴ) P).trans
            (hPeval σ)
      have hKbudget :
          4 * Real.sqrt t * opNorm K ≤ δ / 2 := by
        calc
          4 * Real.sqrt t * opNorm K ≤
              4 * Real.sqrt t * (cA + δ) :=
            mul_le_mul_of_nonneg_left
              (hKnorm.trans (by linarith)) (by positivity)
          _ ≤ δ / 2 := hbudget
      have happrox (σ : InfiniteLineState spec.d)
          (hdef : ∑ x ∈ U,
            (densityEval (η σ) (siteDefect (dblVac spec) x)).re ≤ t) :
          ‖σ.eval a (m + 1) A -
            K (fun _ => dblVac spec) (fun _ => dblVac spec)‖ ≤ δ := by
        have hbound :=
          onesite_norm_densityEval_sub_vacuum_of_approx
            (dblVac spec) U (ringNbhd X n) (hη σ)
            K B hB hnbhd (δ / 4) t hclose' hdef
        rw [heval σ] at hbound
        linarith
      exact ⟨K (fun _ => dblVac spec) (fun _ => dblVac spec),
        happrox σ₁ hdef₁, happrox σ₂ hdef₂⟩

end UniqueGroundState1DSpectralGap
