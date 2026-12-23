-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import UniqueGroundState1DSpectralGap.Joining.CarriedPair
public import UniqueGroundState1DSpectralGap.Joining.Transfer

@[expose] public section

namespace UniqueGroundState1DSpectralGap

open scoped BigOperators Matrix ComplexOrder Kronecker
open Filter Topology

/-! # Ring spectra and the spectrum of the line -/

theorem star_dotProduct_eq_inner {ι : Type*} [Fintype ι] (u v : ι → ℂ) :
    star u ⬝ᵥ v = inner ℂ (WithLp.toLp 2 u : EuclideanSpace ℂ ι) (WithLp.toLp 2 v) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]

/-- The gap inequality for an arbitrary local operator. -/
theorem bulkGap_mul_localVariance_le (spec : SpinChainSpec) (ω : InfiniteLineState spec.d) (hω : IsGroundState spec ω)
    (a : ℤ) (m : ℕ) (X : LocalObs spec.d m) :
    bulkGap spec ω * localVariance ω a m X ≤ (localEnergy spec ω a m X).re := by
  rcases (localVariance_nonneg ω a m X).eq_or_lt with h | h
  · rw [← h, mul_zero]
    exact (hω a m X).2
  · have hle : bulkGap spec ω ≤ (localEnergy spec ω a m X).re / localVariance ω a m X := by
      refine csInf_le ⟨0, ?_⟩ ⟨a, m, X, h, rfl⟩
      rintro v ⟨a', m', X', hpos, rfl⟩
      exact div_nonneg (hω a' m' X').2 hpos.le
    exact (le_div_iff₀ h).mp hle

theorem embedRingWindow_comb {d len n : ℕ} (o : ℕ) (h : o + len ≤ n) (α : Fin 2 → ℂ) (Z : Fin 2 → LocalObs d len) :
    embedRingWindow o h (α 0 • Z 0 + α 1 • Z 1) =
      α 0 • embedRingWindow o h (Z 0) + α 1 • embedRingWindow o h (Z 1) := by
  simp only [← embedSubinterval_eq_embedRingWindow, embedSubinterval_add, embedSubinterval_smul]

/-- Norm of a unit combination of two almost orthonormal vectors. -/
theorem norm_sq_comb_near_one {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (v : Fin 2 → E) (α : Fin 2 → ℂ)
    (hα : ‖α 0‖ ^ 2 + ‖α 1‖ ^ 2 = 1) (e : ℝ)
    (hv : ∀ i j, ‖inner ℂ (v i) (v j) - (if i = j then 1 else 0)‖ ≤ e) :
    |‖α 0 • v 0 + α 1 • v 1‖ ^ 2 - 1| ≤ 4 * e := by
  have h0 : ‖α 0‖ ≤ 1 := by nlinarith [sq_nonneg ‖α 1‖, norm_nonneg (α 0)]
  have h1 : ‖α 1‖ ≤ 1 := by nlinarith [sq_nonneg ‖α 0‖, norm_nonneg (α 1)]
  have he : 0 ≤ e := (norm_nonneg _).trans (hv 0 0)
  have hαc : (starRingEnd ℂ) (α 0) * α 0 + (starRingEnd ℂ) (α 1) * α 1 = 1 := by
    rw [← Complex.normSq_eq_conj_mul_self, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq,
      Complex.normSq_eq_norm_sq]
    exact_mod_cast hα
  have key : (((‖α 0 • v 0 + α 1 • v 1‖ ^ 2 - 1 : ℝ)) : ℂ) =
      (starRingEnd ℂ) (α 0) * α 0 * (inner ℂ (v 0) (v 0) - 1) + (starRingEnd ℂ) (α 0) * α 1 * inner ℂ (v 0) (v 1) +
        ((starRingEnd ℂ) (α 1) * α 0 * inner ℂ (v 1) (v 0) + (starRingEnd ℂ) (α 1) * α 1 * (inner ℂ (v 1) (v 1) - 1)) := by
    have hself := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (α 0 • v 0 + α 1 • v 1)
    push_cast
    rw [show ((‖α 0 • v 0 + α 1 • v 1‖ : ℂ)) ^ 2 = inner ℂ (α 0 • v 0 + α 1 • v 1) (α 0 • v 0 + α 1 • v 1) from hself.symm]
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right]
    linear_combination hαc
  have hbound : ∀ (a b z : ℂ), ‖a‖ ≤ 1 → ‖b‖ ≤ 1 → ‖z‖ ≤ e → ‖(starRingEnd ℂ) a * b * z‖ ≤ e := by
    intro a b z ha hb hz
    rw [norm_mul, norm_mul, RCLike.norm_conj]
    calc ‖a‖ * ‖b‖ * ‖z‖ ≤ 1 * 1 * e := by gcongr
      _ = e := by ring
  have g00 := hv 0 0
  have g01 := hv 0 1
  have g10 := hv 1 0
  have g11 := hv 1 1
  simp only [↓reduceIte, zero_ne_one, one_ne_zero, sub_zero] at g00 g01 g10 g11
  have := congrArg norm key
  rw [Complex.norm_real, Real.norm_eq_abs] at this
  rw [this]
  refine (norm_add_le _ _).trans ?_
  have a1 := (norm_add_le ((starRingEnd ℂ) (α 0) * α 0 * (inner ℂ (v 0) (v 0) - 1)) ((starRingEnd ℂ) (α 0) * α 1 * inner ℂ (v 0) (v 1)))
  have a2 := (norm_add_le ((starRingEnd ℂ) (α 1) * α 0 * inner ℂ (v 1) (v 0)) ((starRingEnd ℂ) (α 1) * α 1 * (inner ℂ (v 1) (v 1) - 1)))
  linarith [hbound _ _ _ h0 h0 g00, hbound _ _ _ h0 h1 g01, hbound _ _ _ h1 h0 g10, hbound _ _ _ h1 h1 g11]

/-- Energy of a unit combination of a near-ground vector and a near-eigenvector of energy `l`. -/
theorem norm_energy_comb_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (W K : Fin 2 → E) (α : Fin 2 → ℂ)
    (hα : ‖α 0‖ ^ 2 + ‖α 1‖ ^ 2 = 1) (e l : ℝ) (he : 0 ≤ e) (hl : 0 ≤ l)
    (hW : ∀ i j, ‖inner ℂ (W i) (W j) - (if i = j then 1 else 0)‖ ≤ e)
    (h0 : ‖K 0‖ ≤ e) (h1 : ‖K 1 - (l : ℂ) • W 1‖ ≤ e) :
    ‖inner ℂ (α 0 • W 0 + α 1 • W 1) (α 0 • K 0 + α 1 • K 1)‖ ≤ (1 + 4 * e) * (e + e + l * (1 + e)) := by
  have hα0 : ‖α 0‖ ≤ 1 := by nlinarith [sq_nonneg ‖α 1‖, norm_nonneg (α 0)]
  have hα1 : ‖α 1‖ ≤ 1 := by nlinarith [sq_nonneg ‖α 0‖, norm_nonneg (α 1)]
  have hu : ‖α 0 • W 0 + α 1 • W 1‖ ≤ 1 + 4 * e := by
    have := (abs_le.mp (norm_sq_comb_near_one W α hα e hW)).2
    nlinarith [norm_nonneg (α 0 • W 0 + α 1 • W 1)]
  have hW1 : ‖W 1‖ ≤ 1 + e := by
    have h11 := hW 1 1
    simp only [↓reduceIte] at h11
    have hself : inner ℂ (W 1) (W 1) = ((‖W 1‖ ^ 2 : ℝ) : ℂ) := by
      rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
    rw [hself, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at h11
    have := (abs_le.mp h11).2
    nlinarith [norm_nonneg (W 1)]
  have hK1 : ‖K 1‖ ≤ e + l * (1 + e) := by
    have hsum : K 1 = (K 1 - (l : ℂ) • W 1) + (l : ℂ) • W 1 := by abel
    rw [hsum]
    refine (norm_add_le _ _).trans (add_le_add h1 ?_)
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hl]
    gcongr
  refine (norm_inner_le_norm _ _).trans (mul_le_mul hu ?_ (norm_nonneg _) (by positivity))
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul]
  have a0 : ‖α 0‖ * ‖K 0‖ ≤ 1 * e := mul_le_mul hα0 h0 (norm_nonneg _) zero_le_one
  have a1 : ‖α 1‖ * ‖K 1‖ ≤ 1 * (e + l * (1 + e)) := mul_le_mul hα1 hK1 (norm_nonneg _) zero_le_one
  linarith

/-- The first spacing of long twisted rings is not much smaller than the gap of the line. -/
theorem ringGap_lower (spec : SpinChainSpec) (ukai : UkaiBoundedEntropyInput spec)
    (ω : InfiniteLineState spec.d) (hω : IsGroundState spec ω) (huniq : HasUniqueGroundState spec)
    (hgap : 0 < bulkGap spec ω) (ε : ℝ) (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ (n : ℕ) (hn : 1 ≤ n), N₀ ≤ n → ∀ g : OnSiteSymmetry spec,
      bulkGap spec ω ≤ ringGap spec n hn g + ε := by
  set γ := bulkGap spec ω with hγ
  set e : ℝ := min 1 (ε / (15 * γ + 11)) with he_def
  have he : 0 < e := lt_min one_pos (by positivity)
  have he1 : e ≤ 1 := min_le_left _ _
  have he2 : (15 * γ + 11) * e ≤ ε := by
    have : e ≤ ε / (15 * γ + 11) := min_le_right _ _
    rwa [le_div_iff₀ (by positivity), mul_comm] at this
  obtain ⟨n₀, hcar⟩ := exists_carried_pair spec ukai ω hω huniq hgap γ hgap.le e he
  refine ⟨max n₀ (16 * (spec.r + 1) ^ 2), fun n hn hle g => ?_⟩
  rcases lt_or_ge γ (ringGap spec n hn g) with hbig | hsmall
  · linarith
  obtain ⟨ψ, lam, hψ, hψ0, hψ1, hT, hlam, -⟩ := ring_two_eigenvector_admissible_witness spec spec.r le_rfl n hn
    ((le_max_right _ _).trans hle) g (ringGap spec n hn g) le_rfl
  have hl0 := ringGap_nonneg spec n hn g
  set l := ringGap spec n hn g with hl
  have hE1 : ringSecondEnergy spec n hn g = ringGroundEnergy spec n hn g + l := by rw [hl, ringGap]; ring
  rw [hE1] at hψ1
  obtain ⟨len, b, N₁, hb, hcar⟩ := hcar n hn ((le_max_left _ _).trans hle)
  obtain ⟨M, hM⟩ := ring_to_line spec ω hω huniq len (2 * b) 0 e (by positivity) le_rfl he
  obtain ⟨N, hNdef⟩ : ∃ N, N = N₁ + 2 * M + len + 1 := ⟨_, rfl⟩
  have hN : 1 ≤ N := by omega
  have ho : M + len ≤ N := by omega
  obtain ⟨φ, Z, hφ, hHφ, hZb, hgram, hres⟩ :=
    hcar g ψ l lam hl0 hsmall hψ hψ0 hψ1 hT hlam N hN (by omega) M ho
  set H := ringHamiltonian spec N (Nat.lt_of_lt_of_le Nat.zero_lt_one hN) g with hH
  set E := ringGroundEnergy spec N hN g with hE
  set w : Fin 2 → (Fin N → Fin spec.d) → ℂ := fun i => embedRingWindow M ho (Z i) *ᵥ φ with hw
  obtain ⟨α, hα, horth⟩ := exists_unit_coeffs_orthogonal (WithLp.toLp 2 φ : EuclideanSpace ℂ (Fin N → Fin spec.d))
    (WithLp.toLp 2 (w 0)) (WithLp.toLp 2 (w 1))
  have hα0 : ‖α 0‖ ≤ 1 := by nlinarith [sq_nonneg ‖α 1‖, norm_nonneg (α 0)]
  have hα1 : ‖α 1‖ ≤ 1 := by nlinarith [sq_nonneg ‖α 0‖, norm_nonneg (α 1)]
  have hemb : embedRingWindow M ho (α 0 • Z 0 + α 1 • Z 1) *ᵥ φ = α 0 • w 0 + α 1 • w 1 := by
    rw [embedRingWindow_comb, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec]
  have hZα : ∀ σ τ, ‖(α 0 • Z 0 + α 1 • Z 1) σ τ‖ ≤ 2 * b := by
    intro σ τ
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    have h1 := mul_le_mul hα0 (hZb 0 σ τ) (norm_nonneg _) zero_le_one
    have h2 := mul_le_mul hα1 (hZb 1 σ τ) (norm_nonneg _) zero_le_one
    linarith
  have hline := hM N hN M ho le_rfl (by omega) g φ hφ hHφ (α 0 • Z 0 + α 1 • Z 1) hZα
  simp only [hemb] at hline
  obtain ⟨hnorm, hval, hen, -⟩ := hline
  -- the vectors in Euclidean space
  set W : Fin 2 → EuclideanSpace ℂ (Fin N → Fin spec.d) := fun i => WithLp.toLp 2 (w i) with hW
  have hWcomb : (WithLp.toLp 2 (α 0 • w 0 + α 1 • w 1) : EuclideanSpace ℂ (Fin N → Fin spec.d)) = α 0 • W 0 + α 1 • W 1 := rfl
  have hWgram : ∀ i j, ‖inner ℂ (W i) (W j) - (if i = j then 1 else 0)‖ ≤ e := by
    intro i j
    have := hgram i j
    rwa [star_dotProduct_eq_inner] at this
  have hn2 := norm_sq_comb_near_one W α hα e hWgram
  set u : EuclideanSpace ℂ (Fin N → Fin spec.d) := α 0 • W 0 + α 1 • W 1 with hu
  have hr0 := hres 0
  have hr1 := hres 1
  simp only [↓reduceIte, one_ne_zero, add_zero] at hr0 hr1
  have hHu : H *ᵥ (α 0 • w 0 + α 1 • w 1) - (E : ℂ) • (α 0 • w 0 + α 1 • w 1) =
      α 0 • (H *ᵥ w 0 - (E : ℂ) • w 0) + α 1 • (H *ᵥ w 1 - (E : ℂ) • w 1) := by
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
    module
  have hr1' : ‖(WithLp.toLp 2 (H *ᵥ w 1 - (E : ℂ) • w 1) : EuclideanSpace ℂ (Fin N → Fin spec.d)) - (l : ℂ) • W 1‖ ≤ e := by
    refine le_of_eq_of_le ?_ hr1
    unfold vecNorm
    congr 1
    rw [hW, ← WithLp.toLp_smul, ← WithLp.toLp_sub]
    congr 1
    push_cast
    module
  have hen_le : ‖star (α 0 • w 0 + α 1 • w 1) ⬝ᵥ (H *ᵥ (α 0 • w 0 + α 1 • w 1) - (E : ℂ) • (α 0 • w 0 + α 1 • w 1))‖ ≤
      (1 + 4 * e) * (e + e + l * (1 + e)) := by
    rw [star_dotProduct_eq_inner, hHu]
    exact norm_energy_comb_le W (fun i => WithLp.toLp 2 (H *ᵥ w i - (E : ℂ) • w i)) α hα e l he.le hl0 hWgram hr0 hr1'
  -- comparison with the line
  have hgapineq := bulkGap_mul_localVariance_le spec ω hω 0 len (α 0 • Z 0 + α 1 • Z 1)
  have hE_up : (localEnergy spec ω 0 len (α 0 • Z 0 + α 1 • Z 1)).re ≤ (1 + 4 * e) * (e + e + l * (1 + e)) + e := by
    have h1 := (Complex.re_le_norm _).trans hen
    rw [Complex.sub_re] at h1
    have h2 := (Complex.re_le_norm _).trans hen_le
    linarith
  have hval0 : ‖ω.eval 0 len (α 0 • Z 0 + α 1 • Z 1)‖ ≤ e := by
    have : star φ ⬝ᵥ (α 0 • w 0 + α 1 • w 1) = 0 := by rw [star_dotProduct_eq_inner]; exact horth
    rwa [this, sub_zero] at hval
  have hvar : 1 - 6 * e ≤ localVariance ω 0 len (α 0 • Z 0 + α 1 • Z 1) := by
    have h1 := (Complex.abs_re_le_norm _).trans hnorm
    rw [Complex.sub_re, star_dotProduct_eq_inner, hWcomb,
      show (inner ℂ u u : ℂ).re = ‖u‖ ^ 2 from inner_self_eq_norm_sq (𝕜 := ℂ) u] at h1
    have h2 := (abs_le.mp h1).1
    have h3 := (abs_le.mp hn2).1
    unfold localVariance
    have h4 : ‖ω.eval 0 len (α 0 • Z 0 + α 1 • Z 1)‖ ^ 2 ≤ e := by nlinarith [norm_nonneg (ω.eval 0 len (α 0 • Z 0 + α 1 • Z 1))]
    linarith
  have hfin : γ * (1 - 6 * e) ≤ (1 + 4 * e) * (e + e + l * (1 + e)) + e :=
    (mul_le_mul_of_nonneg_left hvar hgap.le).trans (hgapineq.trans hE_up)
  have hee : e * e ≤ e := by nlinarith
  have hle' : l * e ≤ γ * e := by gcongr
  have hlee : l * (e * e) ≤ γ * e := (mul_le_mul_of_nonneg_left hee hl0).trans hle'
  nlinarith

/-- Spectral points of long twisted rings in a bounded range are close to the spectrum of the line. -/
theorem ringSpectrum_near_line (spec : SpinChainSpec) (ukai : UkaiBoundedEntropyInput spec)
    (ω : InfiniteLineState spec.d) (hω : IsGroundState spec ω) (huniq : HasUniqueGroundState spec)
    (hgap : 0 < bulkGap spec ω) (R : ℝ) (hR : 0 < R) (ε : ℝ) (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ (n : ℕ) (hn : 1 ≤ n), N₀ ≤ n → ∀ g : OnSiteSymmetry spec,
      ∀ lam ∈ ringShiftedSpectrum spec n hn g, lam ≤ R → Metric.infDist lam (gnsSpectrum spec ω) < ε := by
  obtain ⟨h0S, -, -⟩ := gnsSpectrum_properties_unconditional spec ω hω
  by_contra hcon
  push Not at hcon
  choose n hn hle g x hx hxR hfar using hcon
  have hx0 : ∀ k, 0 < x k := by
    intro k
    have hnn : 0 ≤ x k := by
      obtain ⟨i, hi⟩ := hx k
      rw [← hi]
      simp only [ringGroundEnergy]
      refine sub_nonneg.mpr ((ringHamiltonian_isHermitian spec (n k) _ (g k)).eigenvalues₀_antitone ?_)
      exact Fin.le_def.mpr (by have := i.isLt; simp only; omega)
    refine lt_of_le_of_ne hnn fun h => ?_
    have := hfar k
    rw [← h, Metric.infDist_zero_of_mem h0S] at this
    linarith
  obtain ⟨y, -, θ, hθ, hlim⟩ := isCompact_Icc.tendsto_subseq (fun k => (⟨(hx0 k).le, hxR k⟩ : x k ∈ Set.Icc 0 R))
  have hyS : y ∈ gnsSpectrum spec ω := by
    intro ε' hε'
    set e : ℝ := min (1 / 16) (ε' / 8) with he_def
    have he : 0 < e := lt_min (by norm_num) (by positivity)
    have he1 : e ≤ 1 / 16 := min_le_left _ _
    have he2 : 8 * e ≤ ε' := by have : e ≤ ε' / 8 := min_le_right _ _; linarith
    obtain ⟨n₀, hcar⟩ := exists_carried_pair spec ukai ω hω huniq hgap R hR.le e he
    obtain ⟨k₀, hk₀⟩ := Metric.tendsto_atTop.mp hlim e he
    set k := θ (max k₀ (max n₀ (16 * (spec.r + 1) ^ 2))) with hk
    have hkge : max k₀ (max n₀ (16 * (spec.r + 1) ^ 2)) ≤ k := hθ.id_le _
    have hdist : |x k - y| < e := hk₀ _ (le_max_left _ _)
    have hn1 : n₀ ≤ n k := (((le_max_left _ _).trans (le_max_right _ _)).trans hkge).trans (hle k)
    have hn2 : 16 * (spec.r + 1) ^ 2 ≤ n k := (((le_max_right _ _).trans (le_max_right _ _)).trans hkge).trans (hle k)
    obtain ⟨ψ, lam, hψ, hψ0, hψ1, hT, hlam, -⟩ := ring_shifted_eigenvalue_admissible_witness spec spec.r le_rfl (n k) (hn k)
      hn2 (g k) (x k) (x k) (hx k) (hx0 k) le_rfl
    obtain ⟨len, b, N₁, hb, hcar⟩ := hcar (n k) (hn k) hn1
    obtain ⟨M, hM⟩ := ring_to_line spec ω hω huniq len b (|y|) (e ^ 2) hb (abs_nonneg _) (by positivity)
    obtain ⟨N, hNdef⟩ : ∃ N, N = N₁ + 2 * M + len + 1 := ⟨_, rfl⟩
    have hN : 1 ≤ N := by omega
    have ho : M + len ≤ N := by omega
    obtain ⟨φ, Z, hφ, hHφ, hZb, hgram, hres⟩ :=
      hcar (g k) ψ (x k) lam (hx0 k).le (hxR k) hψ hψ0 hψ1 hT hlam N hN (by omega) M ho
    obtain ⟨hnorm, -, -, hresid⟩ := hM _ hN M ho le_rfl (by omega) (g k) φ hφ hHφ (Z 1) (hZb 1)
    have hresid := hresid y le_rfl
    set H := ringHamiltonian spec N (Nat.lt_of_lt_of_le Nat.zero_lt_one hN) (g k) with hH
    set E := ringGroundEnergy spec N hN (g k) with hE
    set w := embedRingWindow M ho (Z 1) *ᵥ φ with hw
    set W : EuclideanSpace ℂ (Fin N → Fin spec.d) := WithLp.toLp 2 w with hW
    have hself : star w ⬝ᵥ w = ((‖W‖ ^ 2 : ℝ) : ℂ) := by
      rw [star_dotProduct_eq_inner, inner_self_eq_norm_sq_to_K]; push_cast; rfl
    have h11 := hgram 1 1
    simp only [↓reduceIte] at h11
    rw [← hw, hself, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at h11
    have hWle : ‖W‖ ≤ 1 + e := by
      have := (abs_le.mp h11).2
      nlinarith [norm_nonneg W]
    have hr1 := hres 1
    simp only [one_ne_zero, ↓reduceIte] at hr1
    have hsplit : H *ᵥ w - ((E + y : ℝ) : ℂ) • w =
        (H *ᵥ w - ((E + x k : ℝ) : ℂ) • w) + ((x k - y : ℝ) : ℂ) • w := by
      ext σ
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.ofReal_add, Complex.ofReal_sub]
      ring
    have hry : ‖(WithLp.toLp 2 (H *ᵥ w - ((E + y : ℝ) : ℂ) • w) : EuclideanSpace ℂ (Fin N → Fin spec.d))‖ ≤ 3 * e := by
      rw [hsplit]
      change ‖(WithLp.toLp 2 (H *ᵥ w - ((E + x k : ℝ) : ℂ) • w) : EuclideanSpace ℂ (Fin N → Fin spec.d)) +
        ((x k - y : ℝ) : ℂ) • W‖ ≤ _
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
      have h2 : |x k - y| * ‖W‖ ≤ e * (1 + e) := mul_le_mul hdist.le hWle (norm_nonneg _) he.le
      have h3 : ‖(WithLp.toLp 2 (H *ᵥ w - ((E + x k : ℝ) : ℂ) • w) : EuclideanSpace ℂ (Fin N → Fin spec.d))‖ ≤ e := hr1
      nlinarith
    refine ⟨0, len, Z 1, ?_, ?_⟩
    · have h1 := (Complex.abs_re_le_norm _).trans hnorm
      rw [Complex.sub_re, hself, Complex.ofReal_re] at h1
      nlinarith [(abs_le.mp h1).1, (abs_le.mp h11).1]
    · have h1 := (Complex.abs_re_le_norm _).trans hnorm
      rw [Complex.sub_re, hself, Complex.ofReal_re] at h1
      have h2 := (Complex.abs_re_le_norm _).trans hresid
      rw [Complex.sub_re, star_dotProduct_eq_inner, show (inner ℂ (WithLp.toLp 2 (H *ᵥ w - ((E + y : ℝ) : ℂ) • w) : EuclideanSpace ℂ (Fin N → Fin spec.d))
        (WithLp.toLp 2 (H *ᵥ w - ((E + y : ℝ) : ℂ) • w)) : ℂ).re = _ from inner_self_eq_norm_sq (𝕜 := ℂ) _] at h2
      have h3 := (abs_le.mp h2).2
      have h4 := (abs_le.mp h1).1
      have h5 := (abs_le.mp h11).1
      have h6 : ‖(WithLp.toLp 2 (H *ᵥ w - ((E + y : ℝ) : ℂ) • w) : EuclideanSpace ℂ (Fin N → Fin spec.d))‖ ^ 2 ≤ (3 * e) ^ 2 := by
        gcongr
      have h7 : (1 / 2 : ℝ) ≤ (ω.eval 0 len ((Z 1)ᴴ * Z 1)).re := by nlinarith
      have h8 : (8 * e) ^ 2 ≤ ε' ^ 2 := by gcongr
      nlinarith [sq_nonneg ε']
  obtain ⟨k₀, hk₀⟩ := Metric.tendsto_atTop.mp hlim ε hε
  have h1 := hk₀ k₀ le_rfl
  have h2 := hfar (θ k₀)
  have h3 : Metric.infDist (x (θ k₀)) (gnsSpectrum spec ω) ≤ dist (x (θ k₀)) y := Metric.infDist_le_dist_of_mem hyS
  simp only [Function.comp_apply] at h1
  linarith

end UniqueGroundState1DSpectralGap
