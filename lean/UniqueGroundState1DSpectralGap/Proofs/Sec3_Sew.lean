-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import UniqueGroundState1DSpectralGap.Defs.Windows
public import UniqueGroundState1DSpectralGap.Proofs.Eq14_Compactness
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Topology.MetricSpace.HausdorffDistance

@[expose] public section

namespace UniqueGroundState1DSpectralGap

open scoped BigOperators
open Filter Topology

/-! ## Section 3: Spectral distance convergence and twisted ring gaps
`compact_uniform_infDist_convergence` proves compact-uniform convergence from two-sided spectral inclusions.
`thm_3_1_pos_of_estimates` proves Theorem 3.1 for a positive gap from energy and spectral estimates for long rings.
`thm_3_1_twisted_ring_convergence_zero_proof` proves Theorem 3.1 in the zero-gap case. -/

/-- Compact-uniform convergence of 1-Lipschitz spectral distance functions from uniform
two-sided spectral inclusions on `[0, 2R + 1]`. -/
theorem compact_uniform_infDist_convergence
    {ι : Type*} (S : Set ℝ) (Sn : ℕ → ι → Set ℝ)
    (hS0 : 0 ∈ S) (_hS_nonneg : ∀ lam ∈ S, 0 ≤ lam)
    (hSn0 : ∀ n i, 0 ∈ Sn n i) (_hSn_nonneg : ∀ n i, ∀ lam ∈ Sn n i, 0 ≤ lam)
    (hUpper : ∀ R > 0, ∀ ε > 0, ∃ N₀, ∀ n ≥ N₀, ∀ i, ∀ lam ∈ Sn n i, lam ≤ R →
      Metric.infDist lam S < ε)
    (hLower : ∀ lam ∈ S, ∀ ε > 0, ∃ N₀, ∀ n ≥ N₀, ∀ i,
      Metric.infDist lam (Sn n i) < ε) :
    ∀ R > 0, ∀ ε > 0, ∃ N₀, ∀ n ≥ N₀, ∀ i, ∀ x ∈ Set.Icc (0 : ℝ) R,
      |Metric.infDist x (Sn n i) - Metric.infDist x S| < ε := by
  intro R hR ε hε
  have hS_ne : S.Nonempty := ⟨0, hS0⟩
  have hSn_ne : ∀ n i, (Sn n i).Nonempty := fun n i => ⟨0, hSn0 n i⟩
  -- Build a finite grid of `M + 1` points covering `[0, R]` with spacing `≤ ε / 4`.
  obtain ⟨M, hM⟩ := exists_nat_gt (4 * R / ε)
  have hM_pos : (0 : ℝ) < ((M + 1 : ℕ) : ℝ) := by positivity
  let grid : Fin (M + 2) → ℝ := fun k => R * (k.val : ℝ) / ((M + 1 : ℕ) : ℝ)
  have hgrid_step : R / ((M + 1 : ℕ) : ℝ) < ε / 4 := by
    have h1 : 4 * R / ε < ((M + 1 : ℕ) : ℝ) :=
      lt_of_lt_of_le hM (by exact_mod_cast Nat.le_succ M)
    have h2 : 4 * R < ((M + 1 : ℕ) : ℝ) * ε := (div_lt_iff₀ hε).mp h1
    rw [div_lt_iff₀ hM_pos]
    linarith
  -- For each grid point `k`, pick `s_k ∈ S` with `|grid k - s_k| < infDist (grid k) S + ε / 4`.
  have hgrid_witness : ∀ k : Fin (M + 2), ∃ s ∈ S, |grid k - s| < Metric.infDist (grid k) S + ε / 4 := by
    intro k
    have hlt := Metric.infDist_lt_iff hS_ne |>.mp
      (lt_add_of_pos_right (Metric.infDist (grid k) S) (by linarith : (0 : ℝ) < ε / 4))
    obtain ⟨s, hs, hds⟩ := hlt
    exact ⟨s, hs, by simpa [Real.dist_eq] using hds⟩
  choose s_grid hs_mem hs_dist using hgrid_witness
  -- Uniform threshold `N₁` so every `s_grid k` is within `ε / 4` of `Sn n i`.
  have hN1_ex : ∃ N₁, ∀ n ≥ N₁, ∀ i, ∀ k : Fin (M + 2),
      Metric.infDist (s_grid k) (Sn n i) < ε / 4 := by
    have h_each : ∀ k : Fin (M + 2), ∃ Nk, ∀ n ≥ Nk, ∀ i,
        Metric.infDist (s_grid k) (Sn n i) < ε / 4 :=
      fun k => hLower (s_grid k) (hs_mem k) (ε / 4) (by linarith)
    choose Nk hNk using h_each
    exact ⟨Finset.univ.sup Nk, fun n hn i k => hNk k n (le_trans (Finset.le_sup (Finset.mem_univ k)) hn) i⟩
  obtain ⟨N₁, hN1⟩ := hN1_ex
  -- Uniform threshold `N₂` for upper inclusion up to `2 * R + 1` with tolerance `ε / 2`.
  obtain ⟨N₂, hN₂⟩ := hUpper (2 * R + 1) (by linarith) (ε / 2) (half_pos hε)
  refine ⟨max N₁ N₂, fun n hn i x hx => ?_⟩
  have hn1 : N₁ ≤ n := le_trans (le_max_left _ _) hn
  have hn2 : N₂ ≤ n := le_trans (le_max_right _ _) hn
  -- Direction 1: `infDist x (Sn n i) < infDist x S + ε`.
  have hdir1 : Metric.infDist x (Sn n i) < Metric.infDist x S + ε := by
    -- Pick nearest grid index `k = ⌊x * (M + 1) / R⌋`.
    let kNat : ℕ := Nat.floor (x * ((M + 1 : ℕ) : ℝ) / R)
    have hk_le : kNat ≤ M + 1 := by
      have hle : x * ((M + 1 : ℕ) : ℝ) / R ≤ ((M + 1 : ℕ) : ℝ) := by
        rw [div_le_iff₀ hR]
        nlinarith [hx.2]
      exact Nat.floor_le_of_le hle
    let k : Fin (M + 2) := ⟨kNat, Nat.lt_succ_of_le hk_le⟩
    have hx_grid : |x - grid k| ≤ R / ((M + 1 : ℕ) : ℝ) := by
      have hnn : 0 ≤ x * ((M + 1 : ℕ) : ℝ) / R :=
        div_nonneg (mul_nonneg hx.1 (Nat.cast_nonneg _)) (le_of_lt hR)
      have hlo : (kNat : ℝ) ≤ x * ((M + 1 : ℕ) : ℝ) / R := Nat.floor_le hnn
      have hhi : x * ((M + 1 : ℕ) : ℝ) / R < (kNat : ℝ) + 1 := Nat.lt_floor_add_one _
      have h1 : grid k ≤ x := by
        dsimp only [grid, k]
        rw [div_le_iff₀ hM_pos]
        have := (le_div_iff₀ hR).mp hlo
        linarith
      have h2 : x - grid k ≤ R / ((M + 1 : ℕ) : ℝ) := by
        dsimp only [grid, k]
        have := (div_lt_iff₀ hR).mp hhi
        have h3 : x * ((M + 1 : ℕ) : ℝ) ≤ ((kNat : ℝ) + 1) * R := le_of_lt this
        have h4 : (x - R * (kNat : ℝ) / ((M + 1 : ℕ) : ℝ)) * ((M + 1 : ℕ) : ℝ) ≤ R := by
          have hne : ((M + 1 : ℕ) : ℝ) ≠ 0 := ne_of_gt hM_pos
          field_simp [hne]
          linarith
        exact (le_div_iff₀ hM_pos).mpr h4
      rw [abs_of_nonneg (sub_nonneg.mpr h1)]
      exact h2
    have hlip1 : Metric.infDist x (Sn n i) ≤ Metric.infDist (grid k) (Sn n i) + |x - grid k| := by
      simpa [Real.dist_eq] using Metric.infDist_le_infDist_add_dist (x := x) (y := grid k) (s := Sn n i)
    have hlip2 : Metric.infDist (grid k) S ≤ Metric.infDist x S + |x - grid k| := by
      simpa [Real.dist_eq, abs_sub_comm] using
        Metric.infDist_le_infDist_add_dist (x := grid k) (y := x) (s := S)
    have htri : Metric.infDist (grid k) (Sn n i) ≤
        Metric.infDist (s_grid k) (Sn n i) + |grid k - s_grid k| := by
      simpa [Real.dist_eq] using
        Metric.infDist_le_infDist_add_dist (x := grid k) (y := s_grid k) (s := Sn n i)
    have h1 := hN1 n hn1 i k
    have h2 := hs_dist k
    linarith
  -- Direction 2: `infDist x S < infDist x (Sn n i) + ε`.
  have hdir2 : Metric.infDist x S < Metric.infDist x (Sn n i) + ε := by
    have hle_R : Metric.infDist x (Sn n i) ≤ R := by
      calc
        Metric.infDist x (Sn n i) ≤ dist x 0 := Metric.infDist_le_dist_of_mem (hSn0 n i)
        _ = x := by rw [Real.dist_eq, sub_zero, abs_of_nonneg hx.1]
        _ ≤ R := hx.2
    let δ_pick : ℝ := min (ε / 2) 1
    have hδ_pos : 0 < δ_pick := lt_min (half_pos hε) one_pos
    obtain ⟨y, hy_mem, hy_dist⟩ :=
      (Metric.infDist_lt_iff (hSn_ne n i)).mp
        (lt_add_of_pos_right (Metric.infDist x (Sn n i)) hδ_pos)
    have hy_le : y ≤ 2 * R + 1 := by
      rw [Real.dist_eq] at hy_dist
      have := (abs_lt.mp hy_dist).1
      have : δ_pick ≤ 1 := min_le_right _ _
      linarith [hx.2]
    have hy_S : Metric.infDist y S < ε / 2 := hN₂ n hn2 i y hy_mem hy_le
    have htri : Metric.infDist x S ≤ Metric.infDist y S + dist x y :=
      Metric.infDist_le_infDist_add_dist
    have hδ_le : δ_pick ≤ ε / 2 := min_le_left _ _
    linarith
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

/-- Theorem 3.1 for a positive gap, from the energy and spectral estimates for long rings. -/
theorem thm_3_1_pos_of_estimates (spec : SpinChainSpec)
    (ω : InfiniteLineState spec.d) (hpos : 0 < bulkGap spec ω)
    (hest : (∃ (c_shift : ℝ) (b_shift : (n : ℕ) → (hn : 1 ≤ n) → OnSiteSymmetry spec → ℝ),
      c_shift = -c_shift ∧
      (∀ ε > 0, ∃ N₀, ∀ n (hn : 1 ≤ n), N₀ ≤ n → ∀ g : OnSiteSymmetry spec, c_shift - ε ≤ b_shift n hn g) ∧
      (∀ ε > 0, ∃ N₀, ∀ n (hn : 1 ≤ n), N₀ ≤ n → ∀ g : OnSiteSymmetry spec, b_shift n hn g ≤ c_shift + ε) ∧
      (∀ ε > 0, ∃ N₀, ∀ n (hn : 1 ≤ n), N₀ ≤ n → ∀ g : OnSiteSymmetry spec,
        b_shift n hn g + bulkGap spec ω ≤ ringGap spec n hn g + ε) ∧
      (∀ ε > 0, ∃ N₀, ∀ n (hn : 1 ≤ n), N₀ ≤ n → ∀ g : OnSiteSymmetry spec,
        ringGap spec n hn g ≤ bulkGap spec ω + ε) ∧
      (∀ R > 0, ∀ ε > 0, ∃ N₀, ∀ n (hn : 1 ≤ n), N₀ ≤ n → ∀ g : OnSiteSymmetry spec,
        ∀ lam ∈ ringShiftedSpectrum spec n hn g, lam ≤ R →
          Metric.infDist lam (gnsSpectrum spec ω) < ε) ∧
      (∀ lam ∈ gnsSpectrum spec ω, ∀ ε > 0, ∃ N₀, ∀ n (hn : 1 ≤ n), N₀ ≤ n →
        ∀ g : OnSiteSymmetry spec,
          Metric.infDist lam (ringShiftedSpectrum spec n hn g) < ε) ∧
      (0 ∈ gnsSpectrum spec ω ∧ IsClosed (gnsSpectrum spec ω) ∧
        ∀ lam ∈ gnsSpectrum spec ω, 0 ≤ lam))) :
    (∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ (n : ℕ) (hn : 1 ≤ n), N₀ ≤ n →
      ∀ g : OnSiteSymmetry spec, |ringGap spec n hn g - bulkGap spec ω| < ε) ∧
    (∃ K₀ : ℕ, ∀ k : ℕ, K₀ ≤ k → ∀ g : OnSiteSymmetry spec,
      0 < ringGap spec (2 * k + 1) (Nat.succ_le_succ (Nat.zero_le (2 * k))) g) ∧
    (∀ R : ℝ, 0 < R → ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ (n : ℕ) (hn : 1 ≤ n), N₀ ≤ n →
      ∀ g : OnSiteSymmetry spec, ∀ x ∈ Set.Icc (0 : ℝ) R,
        |Metric.infDist x (ringShiftedSpectrum spec n hn g) -
          Metric.infDist x (gnsSpectrum spec ω)| < ε) := by
  obtain ⟨c_shift, b_shift, hc_neg, hb_lo, hb_hi, hgram, hrev, hUpper, hLower, hS0, _hScl, hSnn⟩ := hest
  -- Step 2: `c_shift = -c_shift ⟹ c_shift = 0`.
  have hc0 : c_shift = 0 := by linarith
  -- Step 3: Uniform spacing convergence `γ_{n,g} → γ`.
  have hconv : ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ (n : ℕ) (hn : 1 ≤ n), N₀ ≤ n →
      ∀ g : OnSiteSymmetry spec, |ringGap spec n hn g - bulkGap spec ω| < ε := by
    intro ε hε
    obtain ⟨N₁, hN₁⟩ := hb_lo (ε / 3) (by linarith)
    obtain ⟨N₂, hN₂⟩ := hgram (ε / 3) (by linarith)
    obtain ⟨N₃, hN₃⟩ := hrev (ε / 2) (half_pos hε)
    refine ⟨max N₁ (max N₂ N₃), fun n hn hle g => ?_⟩
    have h1 := hN₁ n hn (le_trans (le_max_left _ _) hle) g
    have h2 := hN₂ n hn (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hle) g
    have h3 := hN₃ n hn (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hle) g
    rw [hc0, zero_sub] at h1
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  -- Step 4: Eventual simplicity on odd lengths `2k + 1`.
  have hodd : ∃ K₀ : ℕ, ∀ k : ℕ, K₀ ≤ k → ∀ g : OnSiteSymmetry spec,
      0 < ringGap spec (2 * k + 1) (Nat.succ_le_succ (Nat.zero_le (2 * k))) g := by
    obtain ⟨N₀, hN₀⟩ := hconv (bulkGap spec ω / 2) (half_pos hpos)
    refine ⟨N₀, fun k hk g => ?_⟩
    have hlt := hN₀ (2 * k + 1) (Nat.succ_le_succ (Nat.zero_le (2 * k))) (by omega) g
    have := (abs_lt.mp hlt).1
    linarith
  -- Step 5: Compact-uniform convergence of shifted spectral distance functions.
  have hdist : ∀ R : ℝ, 0 < R → ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ (n : ℕ) (hn : 1 ≤ n), N₀ ≤ n →
      ∀ g : OnSiteSymmetry spec, ∀ x ∈ Set.Icc (0 : ℝ) R,
        |Metric.infDist x (ringShiftedSpectrum spec n hn g) -
          Metric.infDist x (gnsSpectrum spec ω)| < ε := by
    let Sn : ℕ → OnSiteSymmetry spec → Set ℝ := fun n g =>
      if hn : 1 ≤ n then ringShiftedSpectrum spec n hn g else {0}
    have hSn0 : ∀ n g, 0 ∈ Sn n g := by
      intro n g
      dsimp only [Sn]
      split_ifs with hn
      · refine ⟨⟨Fintype.card (Fin n → Fin spec.d) - 1,
          Nat.sub_lt (Nat.lt_of_lt_of_le Nat.zero_lt_one (one_le_card_ringConfig spec n hn))
            Nat.zero_lt_one⟩, ?_⟩
        simp [ringGroundEnergy]
      · exact Set.mem_singleton 0
    have hSn_nn : ∀ n g, ∀ lam ∈ Sn n g, 0 ≤ lam := by
      intro n g lam hlam
      dsimp only [Sn] at hlam
      split_ifs at hlam with hn
      · obtain ⟨i, rfl⟩ := hlam
        have hle : i ≤ ⟨Fintype.card (Fin n → Fin spec.d) - 1,
            Nat.sub_lt (Nat.lt_of_lt_of_le Nat.zero_lt_one (one_le_card_ringConfig spec n hn))
              Nat.zero_lt_one⟩ := by
          have := i.isLt
          exact Nat.le_sub_one_of_lt this
        exact sub_nonneg.mpr
          ((ringHamiltonian_isHermitian spec n (Nat.lt_of_lt_of_le Nat.zero_lt_one hn) g).eigenvalues₀_antitone hle)
      · rw [Set.mem_singleton_iff.mp hlam]
    have hUp : ∀ R > 0, ∀ ε > 0, ∃ N₀, ∀ n ≥ N₀, ∀ g, ∀ lam ∈ Sn n g, lam ≤ R →
        Metric.infDist lam (gnsSpectrum spec ω) < ε := by
      intro R hR ε hε
      obtain ⟨N₀, hN₀⟩ := hUpper R hR ε hε
      refine ⟨max 1 N₀, fun n hn g lam hlam hle => ?_⟩
      have hn1 : 1 ≤ n := le_trans (le_max_left 1 N₀) hn
      have hlam' : lam ∈ ringShiftedSpectrum spec n hn1 g := by
        simpa [Sn, hn1] using hlam
      exact hN₀ n hn1 (le_trans (le_max_right 1 N₀) hn) g lam hlam' hle
    have hLo : ∀ lam ∈ gnsSpectrum spec ω, ∀ ε > 0, ∃ N₀, ∀ n ≥ N₀, ∀ g,
        Metric.infDist lam (Sn n g) < ε := by
      intro lam hlam ε hε
      obtain ⟨N₀, hN₀⟩ := hLower lam hlam ε hε
      refine ⟨max 1 N₀, fun n hn g => ?_⟩
      have hn1 : 1 ≤ n := le_trans (le_max_left 1 N₀) hn
      simpa [Sn, hn1] using hN₀ n hn1 (le_trans (le_max_right 1 N₀) hn) g
    have hcomp := compact_uniform_infDist_convergence (gnsSpectrum spec ω) Sn
      hS0 hSnn hSn0 hSn_nn hUp hLo
    intro R hR ε hε
    obtain ⟨N₀, hN₀⟩ := hcomp R hR ε hε
    refine ⟨max 1 N₀, fun n hn hle g x hx => ?_⟩
    have h0 := hN₀ n (le_trans (le_max_right 1 N₀) hle) g x hx
    simpa [Sn, hn] using h0
  exact ⟨hconv, hodd, hdist⟩

/-- **Theorem 3.1 for gap zero:** uniform convergence of twisted ring spacings to zero under unique gapless ground state,
by `zero_gap_variational_unconditional`. -/
theorem thm_3_1_twisted_ring_convergence_zero_proof (spec : SpinChainSpec)
    (ω : InfiniteLineState spec.d) (hω : IsGroundState spec ω)
    (huniq : HasUniqueGroundState spec) (hzero : bulkGap spec ω = 0) :
    ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ (n : ℕ) (hn : 1 ≤ n), N₀ ≤ n →
      ∀ g : OnSiteSymmetry spec, |ringGap spec n hn g| < ε :=
  zero_gap_variational_unconditional spec ω hω huniq hzero

end UniqueGroundState1DSpectralGap
