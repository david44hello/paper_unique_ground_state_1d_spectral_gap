-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import UniqueGroundState1DSpectralGap.Threshold.LowerComplete
public import UniqueGroundState1DSpectralGap.Threshold.RingTest

@[expose] public section

namespace UniqueGroundState1DSpectralGap

open scoped BigOperators Matrix ComplexOrder
open Filter Topology

/-! # The lower test is sound

If the test accepts `(l, q)` with the window size `m₂` and `q < γ`, then every twisted ring of at least `16 (m₂ + 1)²` sites has a gap
larger than `l`. The proof joins the ring to longer and longer rings, whose ground vectors look like the state of the line in the window of
the test, and whose joined rings have gaps close to `γ` by Theorem 3.1. No representation of the infinite line is needed. -/

/-- The density matrix of ground vectors of longer and longer rings in a window far from the ends tends to that of the line. -/
theorem ring_marginal_tendsto (spec : SpinChainSpec) (ω : InfiniteLineState spec.d) (hω : IsGroundState spec ω)
    (huniq : HasUniqueGroundState spec) (g : OnSiteSymmetry spec) (len : ℕ) (a : ℤ)
    (φ : ∀ j : ℕ, (Fin (len + 2 * j + 1) → Fin spec.d) → ℂ) (hφ : ∀ j, star (φ j) ⬝ᵥ φ j = 1)
    (hHφ : ∀ j, ringHamiltonian spec (len + 2 * j + 1) (Nat.succ_pos _) g *ᵥ φ j =
      (ringGroundEnergy spec (len + 2 * j + 1) (Nat.succ_pos _) g : ℂ) • φ j) :
    Tendsto (fun j => vectorRingMarginal j (by omega : j + len ≤ len + 2 * j + 1) (φ j)) atTop (𝓝 (stateDensityMatrix ω a len)) := by
  refine tendsto_pi_nhds.mpr fun σ => tendsto_pi_nhds.mpr fun τ => ?_
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨M, hM⟩ := ring_to_line spec ω hω huniq len 1 0 (ε / 2) zero_le_one le_rfl (half_pos hε)
  refine ⟨M, fun j hj => ?_⟩
  have h := (hM (len + 2 * j + 1) (Nat.succ_pos _) j (by omega) hj (by omega) g (φ j) (hφ j) (hHφ j) (Matrix.single τ σ 1)
    (fun x y => by
      rw [Matrix.single_apply]
      split_ifs <;> simp)).2.1
  have h1 : vectorRingMarginal j (by omega : j + len ≤ len + 2 * j + 1) (φ j) σ τ =
      star (φ j) ⬝ᵥ (embedRingWindow j (by omega) (Matrix.single τ σ 1) *ᵥ φ j) := by
    rw [← densityEval_vectorRingMarginal]
    unfold densityEval
    rw [Matrix.trace_mul_single]
    exact (mul_one _).symm
  have h2 : stateDensityMatrix ω a len σ τ = ω.eval 0 len (Matrix.single τ σ 1) := Purity2.eval_translate hω huniq a 0 len _
  rw [dist_comm, dist_eq_norm, h1, h2]
  exact h.trans_lt (half_lt_self hε)

theorem continuous_stateTensorChoi {d len : ℕ} (C_ν : ChoiMatrix (Fin len → Fin d) (Fin 2)) (Y : TwoCopyObs d len) :
    Continuous fun α : LocalObs d len => stateTensorChoi α C_ν Y := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  unfold stateTensorChoi
  refine continuous_finsetSum _ fun σ₁ _ => continuous_finsetSum _ fun τ₁ _ => continuous_finsetSum _ fun σ₂ _ =>
    continuous_finsetSum _ fun τ₂ _ => ?_
  exact ((continuous_id.matrix_elem τ₁ σ₁).mul continuous_const).mul continuous_const

/-- Hermitian matrices close to a positive definite one are positive definite (two rows). -/
theorem eventually_posDef_fin2 {M : ℕ → Matrix (Fin 2) (Fin 2) ℂ} {A : Matrix (Fin 2) (Fin 2) ℂ} (hM : ∀ j, (M j).IsHermitian)
    (hA : A.PosDef) (hlim : Tendsto M atTop (𝓝 A)) : ∀ᶠ j in atTop, (M j).PosDef := by
  have hentry : ∀ i k, Tendsto (fun j => M j i k) atTop (𝓝 (A i k)) := fun i k =>
    tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hlim i) k
  have hre : ∀ i, Tendsto (fun j => (M j i i).re) atTop (𝓝 (A i i).re) := fun i =>
    (Complex.continuous_re.tendsto _).comp (hentry i i)
  have h00 : 0 < (A 0 0).re := (Complex.pos_iff.mp hA.diag_pos).1
  have hdet : ‖A 0 1‖ ^ 2 < (A 0 0).re * (A 1 1).re := by
    have h := (Complex.pos_iff.mp hA.det_pos).1
    have h10 : A 1 0 = star (A 0 1) := by simpa using (congrFun (congrFun hA.1.eq 1) 0).symm
    have him : (A 0 0).im = 0 := (Complex.pos_iff.mp hA.diag_pos).2.symm
    rw [Matrix.det_fin_two, h10, Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.sub_re, Complex.mul_re, him,
      zero_mul, sub_zero, Complex.ofReal_re] at h
    linarith
  filter_upwards [(hre 0).eventually (lt_mem_nhds h00),
    (((hentry 0 1).norm.pow 2).eventually_lt ((hre 0).mul (hre 1)) hdet)] with j h1 h2
  exact posDef_fin2_of_sylvester (hM j) h1 h2

/-- **Soundness of the lower test.** If the line has a unique ground state with gap `γ > q` and the test accepts `(l, q)` with the window
size `m₂`, then every twisted ring of at least `16 (m₂ + 1)²` sites has a gap larger than `l`. -/
theorem threshold_lower_sound (rcf : RCFDecider) (spec : SpinChainSpec) (ukai : UkaiEntropyBound spec)
    (name : EntryName spec.d spec.r) (hname : NamesInteraction spec name)
    (ω : InfiniteLineState spec.d) (hω : IsGroundState spec ω) (huniq : HasUniqueGroundState spec)
    (l q : ℚ) (hl : 0 < l) (hlq : l < q) (hq : (q : ℝ) < bulkGap spec ω) (s m₂ : ℕ)
    (hacc : (buildUniformAlgorithms canonicalRCFEncoders rcf).thresholdLowerTest spec.d spec.r (name.box s) l q s = some m₂)
    (n : ℕ) (hn1 : 1 ≤ n) (hn : 16 * (m₂ + 1) ^ 2 ≤ n) (g : OnSiteSymmetry spec) : (l : ℝ) < ringGap spec n hn1 g := by
  by_contra hle
  have hle := not_lt.mp hle
  have hlR : (0 : ℝ) < (l : ℝ) := by exact_mod_cast hl
  have hlqR : (l : ℝ) < (q : ℝ) := by exact_mod_cast hlq
  have hgap : 0 < bulkGap spec ω := by linarith
  obtain ⟨φc, hcode, hdec⟩ : ∃ φ : RCFFormula,
      canonicalEncodeThresholdLower spec.d spec.r (name.box s) l q s = some (m₂, φ) ∧ rcf.decide φ = true := by
    unfold buildUniformAlgorithms canonicalRCFEncoders at hacc
    dsimp only at hacc
    cases h : canonicalEncodeThresholdLower spec.d spec.r (name.box s) l q s with
    | none => rw [h] at hacc; simp at hacc
    | some p =>
      rcases p with ⟨m', φ⟩
      rw [h] at hacc
      dsimp only at hacc
      by_cases hd : rcf.decide φ = true
      · simp only [hd, ↓reduceIte, Option.some.injEq] at hacc
        subst hacc
        exact ⟨φ, rfl, hd⟩
      · simp [hd] at hacc
  obtain ⟨ha0, ha1, hc1, he0, hsep, hrm, hkm, X, heta, hring⟩ :=
    canonical_threshold_lower_soundness_step rcf spec name hname ω hω l q s m₂ φc hcode hdec
  set a : ℝ := (tlParamA l q : ℝ)
  set c : ℝ := (tlParamC l q : ℝ)
  set e : ℝ := (tlParamE l q : ℝ)
  obtain ⟨ψ, lam, hortho, hψ0, hψ1, -, -, -, hlo, hup, hZ⟩ := hring n hn1 hn g hle
  set len := m₂ + (2 * m₂ + 1) + m₂ with hlen
  have hbound : 0 + len ≤ n := by rw [hlen]; nlinarith
  set C_ν := twoVecCompressionChoi 0 hbound ψ with hC
  -- ground vectors of longer and longer rings
  have hex := fun j : ℕ => exists_ring_ground_vector spec (len + 2 * j + 1) (Nat.succ_pos _) (OnSiteSymmetry.one spec)
  choose φ hφ hHφ using hex
  have hα := ring_marginal_tendsto spec ω hω huniq (OnSiteSymmetry.one spec) len (-(2 * (m₂ : ℤ))) φ hφ hHφ
  have hlim : ∀ Y : TwoCopyObs spec.d len, Tendsto (fun j => stateTensorChoi
      (vectorRingMarginal j (by omega : j + len ≤ len + 2 * j + 1) (φ j)) C_ν Y) atTop
        (𝓝 (stateTensorChoi (stateDensityMatrix ω (-(2 * (m₂ : ℤ))) len) C_ν Y)) := fun Y =>
    ((continuous_stateTensorChoi C_ν Y).tendsto _).comp hα
  have hherm : ∀ (j : ℕ) (Y : TwoCopyObs spec.d len), (stateTensorChoi
      (vectorRingMarginal j (by omega : j + len ≤ len + 2 * j + 1) (φ j)) C_ν (Yᴴ * Y)).IsHermitian := fun j Y =>
    stateTensorChoi_hermitian (vectorRingMarginal_isDensityMatrix j (by omega) (hφ j)).1.1
      (twoVecCompressionChoi_isUCPChoi 0 hbound hortho).1.1 (Matrix.isHermitian_conjTranspose_mul_self Y)
  have hsc : ∀ x : ℝ, ((x : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)).IsHermitian := fun x => by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_one]
    simp
  have ev₁ := eventually_posDef_fin2 (fun j => (hherm j _).sub (hsc (a ^ 2))) hlo ((hlim _).sub_const _)
  have ev₂ := eventually_posDef_fin2 (fun j => (hsc (c ^ 2)).sub (hherm j _)) hup ((hlim _).const_sub _)
  have ev₃ := eventually_posDef_fin2 (fun j => (hsc (e ^ 2)).sub (hherm j _)) hZ ((hlim _).const_sub _)
  -- the gap of the joined rings
  obtain ⟨N₀, hN₀⟩ := ringGap_lower spec (ukai.toInput huniq) ω hω huniq hgap (bulkGap spec ω - q) (by linarith)
  obtain ⟨j, ⟨⟨h₁, h₂⟩, h₃⟩, hj⟩ := (((ev₁.and ev₂).and ev₃).and (eventually_ge_atTop N₀)).exists
  have key := ring_test_bound spec g m₂ _ n (len + 2 * j + 1) j hkm hrm hn1 hn hbound (Nat.succ_pos _) (by omega) (by omega) X
    ha0 (by linarith) he0 (fun η hη => ⟨(heta η hη).1, (heta η hη).2.2⟩) ψ hψ0 hψ1 (φ j) (hHφ j) h₁ h₂ h₃
  have hbig := hN₀ (n + (len + 2 * j + 1)) (by omega) (by omega) g
  have h4 : (q : ℝ) ≤ ringGap spec (n + (len + 2 * j + 1)) (by omega) g := by linarith
  have h5 := mul_le_mul_of_nonneg_right h4 ha0.le
  have h6 := mul_le_mul_of_nonneg_left hle (by linarith : (0 : ℝ) ≤ c)
  linarith

/-- The canonical encoders and any real-closed-field decider satisfy the required specification.
The bound for the entropies of intervals is a hypothesis. -/
theorem canonical_realization (rcf : RCFDecider) (ukai : ∀ spec : SpinChainSpec, UkaiEntropyBound spec) :
    UniformRCFRealization canonicalRCFEncoders rcf :=
  canonical_realization_of_threshold_lower rcf
    (fun spec name hname ω hω huniq l q hl hlq hq s m₂ hacc => by
      obtain ⟨ha0, ha1, hc, he, hsep⟩ := tlParam_bounds hl hlq
      exact ⟨_, _, _, ha0, ha1, hc, he, hsep, fun n hn1 hn g hle =>
        absurd hle (not_le.mpr (threshold_lower_sound rcf spec (ukai spec) name hname ω hω huniq l q hl hlq hq s m₂ hacc n hn1 hn g))⟩)
    (fun spec name hname ω hω huniq l q hl hlq hq =>
      threshold_lower_complete rcf spec (ukai spec) name hname ω hω huniq l q hl hlq hq)

end UniqueGroundState1DSpectralGap
