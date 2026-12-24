-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import UniqueGroundState1DSpectralGap.Joining.RingGap
public import UniqueGroundState1DSpectralGap.Proofs.Sec3_Sew

@[expose] public section

namespace UniqueGroundState1DSpectralGap

open scoped BigOperators Matrix ComplexOrder Kronecker
open Filter Topology

/-! # Theorem 3.1 -/

theorem ringShiftedSpectrum_nonneg (spec : SpinChainSpec) (n : ℕ) (hn : 1 ≤ n) (g : OnSiteSymmetry spec) {x : ℝ}
    (hx : x ∈ ringShiftedSpectrum spec n hn g) : 0 ≤ x := by
  obtain ⟨i, rfl⟩ := hx
  simp only [ringGroundEnergy]
  refine sub_nonneg.mpr ((ringHamiltonian_isHermitian spec n _ g).eigenvalues₀_antitone ?_)
  exact Fin.le_def.mpr (by have := i.isLt; simp only; omega)

theorem zero_mem_ringShiftedSpectrum (spec : SpinChainSpec) (n : ℕ) (hn : 1 ≤ n) (g : OnSiteSymmetry spec) :
    (0 : ℝ) ∈ ringShiftedSpectrum spec n hn g :=
  ⟨_, sub_self _⟩

theorem ringGap_mem_ringShiftedSpectrum (spec : SpinChainSpec) (n : ℕ) (hn : 1 ≤ n) (g : OnSiteSymmetry spec) :
    ringGap spec n hn g ∈ ringShiftedSpectrum spec n hn g :=
  ⟨_, rfl⟩

/-- A point of a shifted ring spectrum is `0` or at least the first spacing. -/
theorem ringShiftedSpectrum_eq_zero_or_ge (spec : SpinChainSpec) (n : ℕ) (hn : 1 ≤ n) (g : OnSiteSymmetry spec) {x : ℝ}
    (hx : x ∈ ringShiftedSpectrum spec n hn g) : x = 0 ∨ ringGap spec n hn g ≤ x := by
  obtain ⟨i, rfl⟩ := hx
  have hcard := two_le_card_ringConfig spec n hn
  by_cases hi : i.val = Fintype.card (Fin n → Fin spec.d) - 1
  · left
    have : i = ⟨Fintype.card (Fin n → Fin spec.d) - 1, by omega⟩ := Fin.ext hi
    simp only [this, ringGroundEnergy, sub_self]
  · right
    simp only [ringGap, ringSecondEnergy]
    refine sub_le_sub_right ((ringHamiltonian_isHermitian spec n _ g).eigenvalues₀_antitone ?_) _
    exact Fin.le_def.mpr (by have := i.isLt; simp only; omega)

/-- For a set of nonnegative numbers that contains `0`, the distance of a negative number is its absolute value. -/
theorem infDist_of_nonpos {S : Set ℝ} (h0 : (0 : ℝ) ∈ S) (hS : ∀ y ∈ S, 0 ≤ y) {x : ℝ} (hx : x ≤ 0) :
    Metric.infDist x S = -x := by
  refine le_antisymm ?_ ?_
  · calc Metric.infDist x S ≤ dist x 0 := Metric.infDist_le_dist_of_mem h0
      _ = -x := by rw [Real.dist_eq, sub_zero, abs_of_nonpos hx]
  · refine (Metric.le_infDist ⟨0, h0⟩).mpr fun y hy => ?_
    rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith [hS y hy])]
    linarith [hS y hy]

/-- **Theorem 3.1 (positive gap)** with the entropy bound for the given state as hypothesis: uniform convergence of the first spacings, simple
ground levels, and uniform convergence of the distance functions of the spectra on bounded intervals. -/
theorem thm_3_1_twisted_ring_convergence_pos_of_entropy (spec : SpinChainSpec) (ukai : UkaiBoundedEntropyInput spec)
    (ω : InfiniteLineState spec.d) (hω : IsGroundState spec ω)
    (huniq : HasUniqueGroundState spec) (hpos : 0 < bulkGap spec ω) :
    (∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ (n : ℕ) (hn : 1 ≤ n), N₀ ≤ n →
      ∀ g : OnSiteSymmetry spec, |ringGap spec n hn g - bulkGap spec ω| < ε) ∧
    (∃ N₀ : ℕ, ∀ (n : ℕ) (hn : 1 ≤ n), N₀ ≤ n → ∀ g : OnSiteSymmetry spec, 0 < ringGap spec n hn g) ∧
    (∀ R : ℝ, ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ (n : ℕ) (hn : 1 ≤ n), N₀ ≤ n →
      ∀ g : OnSiteSymmetry spec, ∀ x ∈ Set.Icc (-R) R,
        |Metric.infDist x (ringShiftedSpectrum spec n hn g) - Metric.infDist x (gnsSpectrum spec ω)| < ε) ∧
    IsLeast (gnsSpectrum spec ω \ {0}) (bulkGap spec ω) := by
  have hest := reconnection_estimates_of_per_eps_transfers spec ω hω huniq hpos (fun _ _ _ => 0)
    (fun ε hε => ⟨0, fun _ _ _ _ => by linarith⟩) (fun ε hε => ⟨0, fun _ _ _ _ => le_of_lt hε⟩)
    (fun ε hε => by
      obtain ⟨N₀, h⟩ := ringGap_lower spec ukai ω hω huniq hpos ε hε
      exact ⟨N₀, fun n hn hle g => by simpa using h n hn hle g⟩)
    (fun R hR ε hε => ringSpectrum_near_line spec ukai ω hω huniq hpos R hR ε hε)
  obtain ⟨hconv, -, hspec⟩ := thm_3_1_pos_of_estimates spec ω hpos hest
  obtain ⟨h0, hcl, hnn⟩ := gnsSpectrum_properties_unconditional spec ω hω
  refine ⟨hconv, ?_, ?_, ⟨?_, ?_⟩, ?_⟩
  · obtain ⟨N₀, h⟩ := hconv (bulkGap spec ω / 2) (half_pos hpos)
    refine ⟨N₀, fun n hn hle g => ?_⟩
    have := (abs_lt.mp (h n hn hle g)).1
    linarith
  · intro R ε hε
    obtain ⟨N₀, h⟩ := hspec (|R| + 1) (by positivity) ε hε
    refine ⟨N₀, fun n hn hle g x hx => ?_⟩
    rcases le_total 0 x with hx0 | hx0
    · exact h n hn hle g x ⟨hx0, by linarith [hx.2, le_abs_self R]⟩
    · rw [infDist_of_nonpos (zero_mem_ringShiftedSpectrum spec n hn g)
        (fun y hy => ringShiftedSpectrum_nonneg spec n hn g hy) hx0, infDist_of_nonpos h0 hnn hx0]
      simpa using hε
  · -- `γ` lies in the spectrum of the line
    rw [hcl.mem_iff_infDist_zero ⟨0, h0⟩]
    refine le_antisymm (le_of_forall_pos_lt_add fun ε hε => ?_) Metric.infDist_nonneg
    obtain ⟨N₁, h₁⟩ := hconv (ε / 2) (half_pos hε)
    obtain ⟨N₂, h₂⟩ := hspec (bulkGap spec ω) hpos (ε / 2) (half_pos hε)
    have hn : 1 ≤ N₁ + N₂ + 1 := by omega
    have a₁ := h₁ _ hn (by omega) (OnSiteSymmetry.one spec)
    have a₂ := h₂ _ hn (by omega) (OnSiteSymmetry.one spec) (bulkGap spec ω) ⟨hpos.le, le_rfl⟩
    have a₃ := Metric.infDist_le_dist_of_mem (x := bulkGap spec ω)
      (ringGap_mem_ringShiftedSpectrum spec _ hn (OnSiteSymmetry.one spec))
    rw [Real.dist_eq, abs_sub_comm] at a₃
    linarith [(abs_lt.mp a₂).1]
  · simpa using hpos.ne'
  · -- no point of the spectrum lies between `0` and `γ`
    rintro x ⟨hx, hx0⟩
    by_contra hlt
    push Not at hlt
    have hxpos : 0 < x := lt_of_le_of_ne (hnn x hx) (fun h => hx0 (by simp [h.symm]))
    have hm : 0 < min x ((bulkGap spec ω - x) / 2) := lt_min hxpos (by linarith)
    obtain ⟨N₁, h₁⟩ := hconv _ hm
    obtain ⟨N₂, h₂⟩ := hspec (bulkGap spec ω) hpos _ hm
    have hn : 1 ≤ N₁ + N₂ + 1 := by omega
    have a₁ := h₁ _ hn (by omega) (OnSiteSymmetry.one spec)
    have a₂ := h₂ _ hn (by omega) (OnSiteSymmetry.one spec) x ⟨hxpos.le, hlt.le⟩
    rw [Metric.infDist_zero_of_mem hx, sub_zero, abs_of_nonneg Metric.infDist_nonneg,
      Metric.infDist_lt_iff ⟨0, zero_mem_ringShiftedSpectrum spec _ hn _⟩] at a₂
    obtain ⟨y, hy, hxy⟩ := a₂
    rw [Real.dist_eq] at hxy
    have b₁ := min_le_left x ((bulkGap spec ω - x) / 2)
    have b₂ := min_le_right x ((bulkGap spec ω - x) / 2)
    rcases ringShiftedSpectrum_eq_zero_or_ge spec _ hn _ hy with rfl | hge
    · rw [sub_zero, abs_of_pos hxpos] at hxy
      linarith
    · linarith [(abs_lt.mp a₁).1, (abs_lt.mp hxy).1]

end UniqueGroundState1DSpectralGap
