-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import UniqueGroundState1DSpectralGap.Defs.Windows
public import UniqueGroundState1DSpectralGap.Defs.Copies
public import UniqueGroundState1DSpectralGap.Generator.Theorem31
public import UniqueGroundState1DSpectralGap.Proofs.Sec2_CommonLimit
public import UniqueGroundState1DSpectralGap.Proofs.Sec2_DoubledDefectCompression
public import UniqueGroundState1DSpectralGap.Proofs.Sec3_ReconnectionBridge
public import UniqueGroundState1DSpectralGap.Proofs.Sec3_Sew
public import UniqueGroundState1DSpectralGap.Proofs.Sec3_StripEntropyLimit
public import UniqueGroundState1DSpectralGap.Proofs.Sec4_Spectral
public import UniqueGroundState1DSpectralGap.Proofs.Sec5_DyadicFamily
public import UniqueGroundState1DSpectralGap.Proofs.Sec5_Window
public import UniqueGroundState1DSpectralGap.Proofs.Sec7_ThresholdLowerBridge
public import UniqueGroundState1DSpectralGap.Threshold.RingVariational
public import UniqueGroundState1DSpectralGap.Uniqueness.Defs
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Topology.Algebra.InfiniteSum.Real

@[expose] public section

namespace UniqueGroundState1DSpectralGap

open scoped BigOperators Matrix ComplexOrder

/-! # The circuits of Section 5 from the theorem of Li and Zou -/

namespace Circuits

/-- The number of sites that are not in the vacuum, written in two ways. -/
theorem sum_siteDefect (spec : SpinChainSpec) (L : ℕ) (h : 0 < spec.d * spec.d) :
    ∑ x : Fin L, siteDefect (dblVac spec) x = microDefectOp h L := by
  ext σ τ
  rw [Matrix.sum_apply]
  unfold siteDefect microDefectOp
  by_cases hστ : σ = τ
  · simp only [hστ, true_and, if_true]
    rw [Finset.card_filter]
    push_cast
    rfl
  · simp [hστ]

theorem isometry_mulVec {d L : ℕ} (ψ : (Fin L → Fin d) → ℂ) : doubledGroundIsometry ψ *ᵥ ψ = doubledVector ψ := by
  funext σ
  unfold doubledGroundIsometry doubledVector Matrix.mulVec dotProduct
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  exact mul_comm _ _

/-- The doubled ground vector has the energy `2E`. -/
theorem doubled_eigen (spec : SpinChainSpec) (L : ℕ) (hL : 0 < L) {E : ℝ} (ψ : (Fin L → Fin spec.d) → ℂ)
    (hψ : ringHamiltonian spec L hL (OnSiteSymmetry.one spec) *ᵥ ψ = (E : ℂ) • ψ) :
    (doubledRingHamiltonian spec L hL - ((2 * E : ℝ) : ℂ) • 1) *ᵥ doubledVector ψ = 0 := by
  have h := doubledRingHamiltonian_mul_isometry spec L hL ψ hψ
  dsimp only at h
  rw [← isometry_mulVec, Matrix.sub_mulVec, Matrix.mulVec_mulVec, h, ← Matrix.mulVec_mulVec, Matrix.add_mulVec, hψ, Matrix.smul_mulVec,
    Matrix.one_mulVec, ← add_smul, Matrix.mulVec_smul, Matrix.smul_mulVec, Matrix.one_mulVec, ← sub_smul]
  rw [show (E : ℂ) + E - ((2 * E : ℝ) : ℂ) = 0 by push_cast; ring, zero_smul]

/-- In the coordinates of the disentangler the vacuum has no energy. -/
theorem vacuum_energy_zero (spec : SpinChainSpec) (L : ℕ) (hL : 1 ≤ L) {T : LocalObs (spec.d * spec.d) L} (hT : Tᴴ * T = 1)
    (hvac : ∀ ψ : (Fin L → Fin spec.d) → ℂ, star ψ ⬝ᵥ ψ = 1 →
      ringHamiltonian spec L hL (OnSiteSymmetry.one spec) *ᵥ ψ = (ringGroundEnergy spec L hL (OnSiteSymmetry.one spec) : ℂ) • ψ →
      T *ᵥ doubledVector ψ = Pi.single (fun _ => dblVac spec) 1) (σ : Fin L → Fin (spec.d * spec.d)) :
    (T * (doubledRingHamiltonian spec L hL - ((2 * ringGroundEnergy spec L hL (OnSiteSymmetry.one spec) : ℝ) : ℂ) • 1) * Tᴴ) σ
      (fun _ => dblVac spec) = 0 := by
  obtain ⟨ψ, hunit, heig, -⟩ := exists_ring_ground_vector_gap spec L hL (OnSiteSymmetry.one spec)
  have hback : Tᴴ *ᵥ Pi.single (fun _ => dblVac spec) 1 = doubledVector ψ := by
    rw [← hvac ψ hunit heig, Matrix.mulVec_mulVec, hT, Matrix.one_mulVec]
  have hzero : (T * (doubledRingHamiltonian spec L hL - ((2 * ringGroundEnergy spec L hL (OnSiteSymmetry.one spec) : ℝ) : ℂ) • 1) * Tᴴ) *ᵥ
      Pi.single (fun _ => dblVac spec) 1 = 0 := by
    rw [← Matrix.mulVec_mulVec, hback, ← Matrix.mulVec_mulVec, doubled_eigen spec L hL ψ heig, Matrix.mulVec_zero]
  have := congrFun hzero σ
  rwa [Matrix.mulVec_single_one] at this

theorem embedOnRing_one_ring {D r n : ℕ} (hn : 0 < n) (x : Fin n) : embedOnRing hn x (1 : LocalObs D r) = 1 := by
  ext σ τ
  unfold embedOnRing
  simp only [Matrix.one_apply]
  by_cases hst : σ = τ
  · subst hst; simp
  · rw [if_neg hst]
    split_ifs with h1 h2
    · refine absurd (funext fun k => ?_) hst
      by_cases hk : ∃ j : Fin r, ringSite n hn x j.val = k
      · obtain ⟨j, rfl⟩ := hk
        exact congrFun h2 j
      · exact h1 k fun j hj => hk ⟨j, hj⟩
    · rfl
    · rfl

theorem actsOn_embedOnRing {D r L : ℕ} (hL : 0 < L) (x : Fin L) (A : LocalObs D r) :
    ActsOn (ringArc hL x.val r) (embedOnRing hL x A) := by
  have hx : (⟨x.val % L, Nat.mod_lt _ hL⟩ : Fin L) = x := Fin.ext (Nat.mod_eq_of_lt x.isLt)
  have h := embedOnRing_supportedOn hL x.val A
  rw [hx] at h
  exact ⟨h.1, fun σ τ σ' τ' h₁ h₂ h₃ => h.2 σ τ σ' τ' h₃ fun k hk => ⟨h₁ k hk, h₂ k hk⟩⟩

/-- An operator on `r` neighbouring sites of a ring has a norm bound that does not depend on the ring. -/
theorem opNorm_embedOnRing_le {D r : ℕ} {A : LocalObs D r} (hA : A.IsHermitian) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (L : ℕ) (hL : 0 < L), r < L → ∀ x : Fin L, opNorm (embedOnRing hL x A) ≤ M := by
  obtain ⟨M, hM, hsub, hadd⟩ := exists_hermitian_opNorm_bound hA
  refine ⟨M, hM, fun L hL hr x => ?_⟩
  have hone : embedOnRing hL x (1 : LocalObs D r) = 1 := embedOnRing_one_ring hL x
  refine opNorm_le_of_posSemidef_bounds (embedOnRing_isHermitian hL x hA) hM ?_ ?_
  · have := embedOnRing_posSemidef hL hr x hsub
    rwa [embedOnRing_sub, embedOnRing_smul, hone] at this
  · have := embedOnRing_posSemidef hL hr x hadd
    rwa [embedOnRing_add, embedOnRing_smul, hone] at this

/-- **The circuits of Section 5.** For a chain with a disentangler and truncated circuits, every large scale has a periodic circuit, and
all the errors of the window are exponentially small in the scale. -/
theorem uniform_family (spec : SpinChainSpec) {T : ∀ L : ℕ, LocalObs (spec.d * spec.d) L} (hT : IsDisentangler spec T)
    (hcirc : HasTruncatedCircuits T) (g₁ : ℝ) (N₀ : ℕ) : ∃ N₁ : ℕ, N₀ ≤ N₁ ∧ Nonempty (UniformLiZouFamily spec g₁ N₁) := by
  obtain ⟨κ, C', μ, L₁, hκ, -, -, hT⟩ := hT
  obtain ⟨C, c, r₀, C_stop, C_len, hC, hc, hr₀, hcirc⟩ := hcirc
  obtain ⟨M, hM, hbound⟩ := opNorm_embedOnRing_le (doubledInteraction_isHermitian spec)
  let q : ℕ := max 2 (max C_stop (spec.r + 2 * C_len + 1))
  have hq : 2 ≤ q := le_max_left _ _
  have hq_stop : C_stop ≤ q := (le_max_left _ _).trans (le_max_right _ _)
  have hq_len : spec.r + 2 * C_len < q := by simp only [q]; omega
  have hC₁ : 0 < C * spec.r * (M + 1) := by
    have hr : (0 : ℝ) < spec.r := Nat.cast_pos.mpr spec.hr
    positivity
  refine ⟨max N₀ L₁, le_max_left _ _, ⟨uniformLiZouFamily_of_lizou_448s_486s_periodic_bulk spec g₁ (max N₀ L₁) κ (C * spec.r * (M + 1)) c q
    (2 * r₀) hκ hC₁ hc hq (by omega) fun k => ?_⟩⟩
  intro s m hs
  have hs_pos : 0 < s := Nat.mul_pos (Nat.pow_pos Nat.zero_lt_two) (by omega)
  have h448 : 0 < 448 * s := by omega
  obtain ⟨layers, hsum, hrings⟩ := hcirc (k + 1) s (by simp only [s]; ring)
  have hqs : 448 * s ≤ q * (448 * s) := Nat.le_mul_of_pos_left _ (by omega)
  have hsupport : spec.r + 2 * (layers.map (·.maxGateLen)).sum < q * (448 * s) := by
    calc spec.r + 2 * (layers.map (·.maxGateLen)).sum ≤ spec.r * s + 2 * (C_len * s) :=
          Nat.add_le_add (Nat.le_mul_of_pos_right _ hs_pos) (Nat.mul_le_mul_left 2 hsum)
      _ = (spec.r + 2 * C_len) * s := by ring
      _ < q * s := Nat.mul_lt_mul_of_pos_right hq_len hs_pos
      _ ≤ q * (448 * s) := Nat.mul_le_mul_left q (Nat.le_mul_of_pos_left s (by norm_num))
  let circ₀ : UnroundedPeriodicCircuit spec :=
    { period := 448 * s
      hPeriod := h448
      layers := layers
      b := q * (448 * s)
      hb_pos := Nat.mul_pos (by omega) h448
      hb_dvd := ⟨q, Nat.mul_comm q (448 * s)⟩
      hb_support := hsupport }
  let L : ℕ := circ₀.b * (4 * m + 10)
  have hL : 0 < L := Nat.mul_pos circ₀.hb_pos (by omega)
  have hbL : circ₀.b ≤ L := Nat.le_mul_of_pos_right _ (by omega)
  have hper : 448 * s ∣ L := Dvd.dvd.mul_right ⟨q, Nat.mul_comm q (448 * s)⟩ _
  have hsL : s ≤ L := by
    have : circ₀.b = q * (448 * s) := rfl
    omega
  have hstop : C_stop * s ≤ L := by
    have h1 : C_stop * s ≤ q * s := Nat.mul_le_mul_right s hq_stop
    have h2 : q * s ≤ q * (448 * s) := Nat.mul_le_mul_left q (by omega)
    exact h1.trans (h2.trans hbL)
  have hrL : spec.r < L := by
    have : circ₀.b = q * (448 * s) := rfl
    omega
  obtain ⟨circuit, hlen, hgates, herr⟩ := hrings L hL hstop hper
  obtain ⟨hT1, hT2, hvac, hdef, -⟩ := hT L hL (((le_max_right N₀ L₁).trans hs).trans hsL)
  have hdbl : 0 < spec.d * spec.d := Nat.mul_pos (by have := spec.hd; omega) (by have := spec.hd; omega)
  refine ⟨circ₀, T L, circuit, rfl, rfl, hT1, hT2, vacuum_energy_zero spec L hL hT2 hvac, ?_, hlen, ?_, ?_⟩
  · rw [← sum_siteDefect spec L hdbl]
    exact hdef
  · intro ℓ h₁ h₂
    obtain ⟨hlenV, hperm⟩ := hgates ℓ h₁ h₂
    refine ⟨fun g hg => ?_, fun g hg => ?_, hperm⟩
    · refine (hlenV g hg).trans ?_
      have h1 : C_len * s ≤ q * s := Nat.mul_le_mul_right s (by omega)
      have h2 : q * s ≤ q * (448 * s) := Nat.mul_le_mul_left q (by omega)
      exact h1.trans h2
    · unfold UnroundedPeriodicGateLayer.toRingGateLayer at hg
      dsimp only at hg
      simp only [List.mem_flatMap, List.mem_map] at hg
      rcases hg with ⟨g₀, _, _, _, rfl⟩
      exact g₀.hLenLe.trans hqs
  · intro z A_z B_z η
    have hherm : (embedOnRing hL z (doubledInteraction spec)).IsHermitian :=
      embedOnRing_isHermitian hL z (doubledInteraction_isHermitian spec)
    have hA : A_z.IsHermitian := Matrix.isHermitian_mul_mul_conjTranspose _ hherm
    have hB : B_z.IsHermitian := Matrix.isHermitian_mul_mul_conjTranspose _ hherm
    refine posSemidef_bounds_of_opNorm_le (hA.sub hB) ?_
    refine (herr z.val spec.r _ (actsOn_embedOnRing hL z (doubledInteraction spec))).1.trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    exact mul_le_mul_of_nonneg_left ((hbound L hL hrL z).trans (by linarith)) (by positivity)

end Circuits

/-- **Theorem 5.2 (completeness).** If the chain has a unique ground state with gap `γ`, every rational `0 < h < γ` has a finite certificate.
Inputs: Ukai's bound for the entropies and the theorem of Li and Zou. -/
theorem thm_5_2_certificate_completeness (liZou : LiZouTheorem) (spec : SpinChainSpec) (ukai : UkaiEntropyBound spec)
    (ω : InfiniteLineState spec.d) (hω : IsGroundState spec ω) (huniq : HasUniqueGroundState spec) (h : ℚ) (hh : 0 < h)
    (hlt : (h : ℝ) < bulkGap spec ω) : HasFiniteCertificate spec h := by
  refine thm_5_2_certificate_completeness_of_truncated spec ?_
    (fun ω' hω' hu' hp' => (thm_3_1_twisted_ring_convergence spec ukai ω' hω' hu' hp').1) ω hω huniq h hh hlt
  intro ω' _ _ g₁ hg₁ _ hring
  obtain ⟨N₀, hring⟩ := hring
  obtain ⟨T, hT, hcirc⟩ := liZou spec g₁ N₀ hg₁ hring
  obtain ⟨N₁, hN, ⟨family⟩⟩ := Circuits.uniform_family spec hT hcirc g₁ N₀
  exact truncated_periodic_circuits_of_uniform_lizou_family spec hg₁ (fun n hn hle => hring n hn (hN.trans hle)) family

end UniqueGroundState1DSpectralGap
