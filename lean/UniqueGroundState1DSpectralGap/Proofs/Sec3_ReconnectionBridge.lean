-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import UniqueGroundState1DSpectralGap.Proofs.Sec3_ReconnectionMath
public import UniqueGroundState1DSpectralGap.Proofs.Sec7_ThresholdLowerBridge

@[expose] public section

namespace UniqueGroundState1DSpectralGap

open scoped BigOperators Matrix ComplexOrder
open Filter Topology

/-! ## Section 3 Physical Reconnection Bridge (`Proofs/Sec3_ReconnectionBridge.lean`, TeX 518–644)

Derives **ALL EIGHT clauses** of `ReconnectionBridgeInput.reconnection_estimates` in pure Mathlib
from ONE single physical insertion family `(gns, eqv(m(n), n, g))` at the increasing window scale
`m(n) := Nat.sqrt n / 4 - 1` (keeping offset zero, zero dummy Hilbert spaces, and actual physical
swap shift `c_shift := data.c_swap` proved equal to `0` by `twoCopy_swap_shift_eq_zero`)!

Key pure-Mathlib components proved here:
1. **Centered subwindow restriction monotonicity (`m₂ ≤ m`, `δ := 2 * (m - m₂)`):**
   - `restrictSubinterval_satisfiesEq14_zero` & `restrictTwoCopy_admissibleEta`,
   - `embedTwoWindow_subwindow_eq` & `twoWindowZ_subwindow_eq` (valid for ALL `r < m₂`, `k ≤ m₂ ≤ m`),
   - `restrictChoi_twoVecCompressionChoi` & `twoVecCompressionChoi_shift_admissible` (via `T_g^δ`-covariance).
2. **Classical uniform sewing-bound extraction (`uniform_sewing_bounds_of_twoCopy_swap_core`):**
   instantiates `Sec7_ThresholdLowerComplete.canonical_threshold_lower_complete_of_sewing_witness`
   with a classical `RCFDecider` and exact rational box name for `spec.p`, with `q = l + δ_rat → l⁺`
   so `tlParamA l q → 1⁻`, `tlParamC l q → 1⁺`, `tlParamE l q → 0⁺`, yielding uniform strict
   `(a, c, e)` bounds across ALL `AdmissibleEta` and ALL `AdmissibleNu(..., l)` at a fixed `m₂`.
3. **General-eigenvalue forward equation (`ringInsertBOp_forward_eq_eigenvec`):**
   for ANY eigenvector `ψ_λ` of `H_{n,g}` with eigenvalue `E_0 + λ`, derives
   `B_op ⟨π_fwd Xe (J₀ 1), _⟩ = λ • π_fwd Xe (J₀ 1) + π_fwd Z (J₀ 1)`.
4. **Full 8/8 Reconnection Assembly (`reconnection_estimates_of_physical_insertion`):**
   fixes ONE `eqv(n, g)` at `(mOfN n, n, g)` BEFORE any tolerance/test, sets `b(n, g) := eqv(n, g).b`,
   sets `c_shift := data.c_swap`, and proves reverse shift (`-ε ≤ b`), forward shift (`b ≤ ε`),
   lower gap (`b + γ ≤ γ_{n,g} + ε`), and bounded-energy forward spectral inclusion (`λ ≤ R` via
   `ring_shifted_eigenvalue_admissible_witness` + `eqv.U` + self-adjoint spectral distance of `gns.K_line`)! -/

/-! ### Part 1: Centered Subwindow Restriction Monotonicity (`m₂ ≤ m`, `δ := 2 * (m - m₂)`) -/

theorem subwindow_bound {m₂ m : ℕ} (hm : m₂ ≤ m) :
    2 * (m - m₂) + (m₂ + (2 * m₂ + 1) + m₂) ≤ m + (2 * m + 1) + m := by omega

private theorem shiftEmbed_subwindow_eq {d m₂ m : ℕ} (hm : m₂ ≤ m)
    (X : LocalObs d (2 * m₂ + 1)) :
    let X' : LocalObs d (2 * m + 1) :=
      (shiftEmbed (m - m₂) (2 * m₂ + 1) (m - m₂) X).reindex
        (Equiv.piCongrLeft' (fun _ => Fin d) (finCongr (by omega)))
        (Equiv.piCongrLeft' (fun _ => Fin d) (finCongr (by omega)))
    embedSubinterval (2 * (m - m₂)) (subwindow_bound hm) (shiftEmbed m₂ (2 * m₂ + 1) m₂ X) =
      shiftEmbed m (2 * m + 1) m X' := by
  intro X'
  have hlen_eq : (m - m₂) + (2 * m₂ + 1) + (m - m₂) = 2 * m + 1 := by omega
  ext σ τ
  simp only [embedSubinterval, shiftEmbed, X', Matrix.reindex_apply, Matrix.submatrix_apply,
    Equiv.piCongrLeft'_symm_apply]
  have hiff :
      ((∀ k : Fin (m + (2 * m + 1) + m),
          (k.val < 2 * (m - m₂) ∨ 2 * (m - m₂) + (m₂ + (2 * m₂ + 1) + m₂) ≤ k.val) → σ k = τ k) ∧
        (∀ j : Fin (m₂ + (2 * m₂ + 1) + m₂),
          (j.val < m₂ ∨ m₂ + (2 * m₂ + 1) ≤ j.val) →
            σ ⟨2 * (m - m₂) + j.val, by have := j.isLt; omega⟩ =
            τ ⟨2 * (m - m₂) + j.val, by have := j.isLt; omega⟩)) ↔
      ((∀ k : Fin (m + (2 * m + 1) + m),
          (k.val < m ∨ m + (2 * m + 1) ≤ k.val) → σ k = τ k) ∧
        (∀ j : Fin (2 * m + 1),
          (j.val < m - m₂ ∨ (m - m₂) + (2 * m₂ + 1) ≤ j.val) →
            σ ⟨m + j.val, by have := j.isLt; omega⟩ =
            τ ⟨m + j.val, by have := j.isLt; omega⟩)) := by
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨fun k hk => ?_, fun j hj => ?_⟩
      · have hk_lt := k.isLt
        by_cases hk1 : k.val < 2 * (m - m₂) ∨ 2 * (m - m₂) + (m₂ + (2 * m₂ + 1) + m₂) ≤ k.val
        · exact h1 k hk1
        · have hj := h2 ⟨k.val - 2 * (m - m₂), by omega⟩ (by dsimp only; omega)
          have hidx : (⟨2 * (m - m₂) + (k.val - 2 * (m - m₂)), by omega⟩ : Fin (m + (2 * m + 1) + m)) = k :=
            Fin.ext (by dsimp only; omega)
          simpa [hidx] using hj
      · have hj_lt := j.isLt
        by_cases hkj : m + j.val < 2 * (m - m₂) ∨ 2 * (m - m₂) + (m₂ + (2 * m₂ + 1) + m₂) ≤ m + j.val
        · exact h1 ⟨m + j.val, by omega⟩ hkj
        · have hpos := h2 ⟨m + j.val - 2 * (m - m₂), by omega⟩ (by dsimp only; omega)
          have hidx : (⟨2 * (m - m₂) + (m + j.val - 2 * (m - m₂)), by omega⟩ :
              Fin (m + (2 * m + 1) + m)) = ⟨m + j.val, by omega⟩ :=
            Fin.ext (by dsimp only; omega)
          simpa [hidx] using hpos
    · rintro ⟨h1, h2⟩
      refine ⟨fun k hk => ?_, fun j hj => ?_⟩
      · have hk_lt := k.isLt
        by_cases hk1 : k.val < m ∨ m + (2 * m + 1) ≤ k.val
        · exact h1 k hk1
        · have hpos := h2 ⟨k.val - m, by omega⟩ (by dsimp only; omega)
          have hidx : (⟨m + (k.val - m), by omega⟩ : Fin (m + (2 * m + 1) + m)) = k :=
            Fin.ext (by dsimp only; omega)
          simpa [hidx] using hpos
      · have hj_lt := j.isLt
        by_cases hkj : 2 * (m - m₂) + j.val < m ∨ m + (2 * m + 1) ≤ 2 * (m - m₂) + j.val
        · exact h1 ⟨2 * (m - m₂) + j.val, by omega⟩ hkj
        · have hpos := h2 ⟨2 * (m - m₂) + j.val - m, by omega⟩ (by dsimp only; omega)
          have hidx : (⟨m + (2 * (m - m₂) + j.val - m), by omega⟩ :
              Fin (m + (2 * m + 1) + m)) = ⟨2 * (m - m₂) + j.val, by omega⟩ :=
            Fin.ext (by dsimp only; omega)
          simpa [hidx] using hpos
  by_cases hL :
      (∀ k : Fin (m + (2 * m + 1) + m),
        (k.val < 2 * (m - m₂) ∨ 2 * (m - m₂) + (m₂ + (2 * m₂ + 1) + m₂) ≤ k.val) → σ k = τ k) ∧
      (∀ j : Fin (m₂ + (2 * m₂ + 1) + m₂),
        (j.val < m₂ ∨ m₂ + (2 * m₂ + 1) ≤ j.val) →
          σ ⟨2 * (m - m₂) + j.val, by have := j.isLt; omega⟩ =
          τ ⟨2 * (m - m₂) + j.val, by have := j.isLt; omega⟩)
  · have hR := hiff.mp hL
    have hR2 : ∀ k : Fin ((m - m₂) + (2 * m₂ + 1) + (m - m₂)),
        (k.val < m - m₂ ∨ (m - m₂) + (2 * m₂ + 1) ≤ k.val) →
          σ ⟨m + (finCongr hlen_eq k).val, by have := k.isLt; change m + k.val < _; omega⟩ =
          τ ⟨m + (finCongr hlen_eq k).val, by have := k.isLt; change m + k.val < _; omega⟩ := fun k hk => by
      simpa using hR.2 ⟨k.val, by have := k.isLt; omega⟩ hk
    rw [ite_eq_left hL.1, ite_eq_left hL.2, ite_eq_left hR.1, ite_eq_left hR2]
    congr 1 <;> funext i <;> congr 1 <;> apply Fin.ext <;> simp only [finCongr_apply, Fin.val_cast] <;> omega
  · have hnotR : ¬ ((∀ k : Fin (m + (2 * m + 1) + m),
        (k.val < m ∨ m + (2 * m + 1) ≤ k.val) → σ k = τ k) ∧
      (∀ k : Fin ((m - m₂) + (2 * m₂ + 1) + (m - m₂)),
        (k.val < m - m₂ ∨ (m - m₂) + (2 * m₂ + 1) ≤ k.val) →
          σ ⟨m + (finCongr hlen_eq k).val, by have := k.isLt; change m + k.val < _; omega⟩ =
          τ ⟨m + (finCongr hlen_eq k).val, by have := k.isLt; change m + k.val < _; omega⟩)) := by
      rintro ⟨h1, h2⟩
      apply hL
      exact hiff.mpr ⟨h1, fun j hj => by simpa using h2 ⟨j.val, by have := j.isLt; omega⟩ hj⟩
    by_cases hL1 : ∀ k : Fin (m + (2 * m + 1) + m),
        (k.val < 2 * (m - m₂) ∨ 2 * (m - m₂) + (m₂ + (2 * m₂ + 1) + m₂) ≤ k.val) → σ k = τ k
    · have hL2 : ¬ ∀ j : Fin (m₂ + (2 * m₂ + 1) + m₂),
          (j.val < m₂ ∨ m₂ + (2 * m₂ + 1) ≤ j.val) →
            σ ⟨2 * (m - m₂) + j.val, by have := j.isLt; omega⟩ =
            τ ⟨2 * (m - m₂) + j.val, by have := j.isLt; omega⟩ := fun h2 => hL ⟨hL1, h2⟩
      rw [ite_eq_left hL1, ite_eq_right hL2]
      by_cases hR1 : ∀ k : Fin (m + (2 * m + 1) + m),
          (k.val < m ∨ m + (2 * m + 1) ≤ k.val) → σ k = τ k
      · have hR2 : ¬ ∀ k : Fin ((m - m₂) + (2 * m₂ + 1) + (m - m₂)),
            (k.val < m - m₂ ∨ (m - m₂) + (2 * m₂ + 1) ≤ k.val) →
              σ ⟨m + (finCongr hlen_eq k).val, by have := k.isLt; change m + k.val < _; omega⟩ =
              τ ⟨m + (finCongr hlen_eq k).val, by have := k.isLt; change m + k.val < _; omega⟩ := fun h2 => hnotR ⟨hR1, h2⟩
        rw [ite_eq_left hR1, ite_eq_right hR2]
      · rw [ite_eq_right hR1]
    · rw [ite_eq_right hL1]
      by_cases hR1 : ∀ k : Fin (m + (2 * m + 1) + m),
          (k.val < m ∨ m + (2 * m + 1) ≤ k.val) → σ k = τ k
      · have hR2 : ¬ ∀ k : Fin ((m - m₂) + (2 * m₂ + 1) + (m - m₂)),
            (k.val < m - m₂ ∨ (m - m₂) + (2 * m₂ + 1) ≤ k.val) →
              σ ⟨m + (finCongr hlen_eq k).val, by have := k.isLt; change m + k.val < _; omega⟩ =
              τ ⟨m + (finCongr hlen_eq k).val, by have := k.isLt; change m + k.val < _; omega⟩ := fun h2 => hnotR ⟨hR1, h2⟩
        rw [ite_eq_left hR1, ite_eq_right hR2]
      · rw [ite_eq_right hR1]

private theorem commOnI_subwindow_eq {d r m₂ m : ℕ} (hr : 1 ≤ r) (hrm₂ : r ≤ m₂) (hm : m₂ ≤ m)
    (p : LocalObs d r) (X : LocalObs d (2 * m₂ + 1)) :
    let X' : LocalObs d (2 * m + 1) :=
      (shiftEmbed (m - m₂) (2 * m₂ + 1) (m - m₂) X).reindex
        (Equiv.piCongrLeft' (fun _ => Fin d) (finCongr (by omega)))
        (Equiv.piCongrLeft' (fun _ => Fin d) (finCongr (by omega)))
    embedSubinterval (2 * (m - m₂)) (subwindow_bound hm) (commOnI d r m₂ hr hrm₂ p X) =
      commOnI d r m hr (le_trans hrm₂ hm) p X' := by
  intro X'
  let Xe_small := shiftEmbed m₂ (2 * m₂ + 1) m₂ X
  let Xe_big := shiftEmbed m (2 * m + 1) m X'
  have hXe_eq : embedSubinterval (2 * (m - m₂)) (subwindow_bound hm) Xe_small = Xe_big :=
    shiftEmbed_subwindow_eq hm X
  have hXe_emb : Xe_big = embedSubinterval (2 * m - m₂) (by omega) X := by
    rw [← hXe_eq]
    dsimp only [Xe_small]
    rw [shiftEmbed_eq_embedSubinterval, embedSubinterval_comp]
    exact embedSubinterval_congr (by omega) _ _ X
  unfold commOnI
  dsimp only
  rw [embedSubinterval_sub, embedSubinterval_mul, embedSubinterval_mul, hXe_eq]
  change (embedSubinterval (2 * (m - m₂)) (subwindow_bound hm) (meetingHamOnI d r m₂ hr hrm₂ p)) * Xe_big -
      Xe_big * (embedSubinterval (2 * (m - m₂)) (subwindow_bound hm) (meetingHamOnI d r m₂ hr hrm₂ p)) =
    (meetingHamOnI d r m hr (le_trans hrm₂ hm) p) * Xe_big -
      Xe_big * (meetingHamOnI d r m hr (le_trans hrm₂ hm) p)
  -- Express both sides as sums of commutators `[term_j, Xe_big]`; terms outside the `m₂`-block commute!
  unfold meetingHamOnI
  rw [embedSubinterval_sum, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib,
    Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  let S : Finset (Fin (2 * m + r)) :=
    Finset.univ.filter (fun j => m - m₂ ≤ j.val ∧ j.val < m - m₂ + (2 * m₂ + r))
  have hcomm_out : ∀ j : Fin (2 * m + r), j ∉ S →
      embedSubinterval (m - (r - 1) + j.val) (commOnI_bound hr (le_trans hrm₂ hm) j) p * Xe_big -
        Xe_big * embedSubinterval (m - (r - 1) + j.val) (commOnI_bound hr (le_trans hrm₂ hm) j) p = 0 := by
    intro j hj
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_and_or, not_le, not_lt] at hj
    rw [hXe_emb]
    have hdisj : (m - (r - 1) + j.val) + r ≤ 2 * m - m₂ ∨ (2 * m - m₂) + (2 * m₂ + 1) ≤ m - (r - 1) + j.val := by
      rcases hj with hlt | hge
      · left; omega
      · right; omega
    rw [embedSubinterval_comm_of_disjoint _ _ _ _ hdisj p X, sub_self]
  rw [← Finset.sum_subset (Finset.subset_univ S) (fun j _ hj => hcomm_out j hj)]
  refine Finset.sum_bij (fun (j : Fin (2 * m₂ + r)) _ =>
      (⟨(m - m₂) + j.val, by have := j.isLt; omega⟩ : Fin (2 * m + r)))
    (fun j _ => by simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]; have := j.isLt; omega)
    (fun j₁ _ j₂ _ h => by apply Fin.ext; have := congrArg Fin.val h; dsimp only at this; omega)
    (fun j hj => by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      refine ⟨⟨j.val - (m - m₂), by omega⟩, Finset.mem_univ _, ?_⟩
      apply Fin.ext; dsimp only; omega)
    (fun j _ => ?_)
  rw [embedSubinterval_comp]
  have hoff_eq : 2 * (m - m₂) + (m₂ - (r - 1) + j.val) = m - (r - 1) + ((m - m₂) + j.val) := by omega
  rw [embedSubinterval_congr hoff_eq _ (commOnI_bound hr (le_trans hrm₂ hm) ⟨(m - m₂) + j.val, by have := j.isLt; omega⟩) p]

/-- **Subwindow Restriction of `SatisfiesEq14 ... 0` (`m₂ ≤ m`):** -/
theorem restrictSubinterval_satisfiesEq14_zero {d r m₂ m : ℕ} (hr : 1 ≤ r) (hrm₂ : r ≤ m₂)
    (hm : m₂ ≤ m) (p : LocalObs d r) (α : LocalObs d (m + (2 * m + 1) + m))
    (hα : SatisfiesEq14 d r m hr (le_trans hrm₂ hm) p α 0) :
    SatisfiesEq14 d r m₂ hr hrm₂ p (restrictSubinterval (2 * (m - m₂)) (subwindow_bound hm) α) 0 := by
  intro X
  let X' : LocalObs d (2 * m + 1) :=
    (shiftEmbed (m - m₂) (2 * m₂ + 1) (m - m₂) X).reindex
      (Equiv.piCongrLeft' (fun _ => Fin d) (finCongr (by omega)))
      (Equiv.piCongrLeft' (fun _ => Fin d) (finCongr (by omega)))
  have h1 := hα X'
  dsimp only at h1 ⊢
  rw [zero_mul] at h1 ⊢
  rw [densityEval_restrictSubinterval, embedSubinterval_mul, ← embedSubinterval_conjTranspose,
    shiftEmbed_subwindow_eq hm X, commOnI_subwindow_eq hr hrm₂ hm p X]
  exact h1

/-- **Subwindow Restriction of `AdmissibleEta` (`m₂ ≤ m`):** -/
theorem restrictTwoCopy_admissibleEta {d r m₂ m : ℕ} (hr : 1 ≤ r) (hrm₂ : r ≤ m₂) (hm : m₂ ≤ m)
    (p : LocalObs d r) (η : TwoCopyObs d (m + (2 * m + 1) + m))
    (hη : AdmissibleEta d r m hr (le_trans hrm₂ hm) p η) :
    AdmissibleEta d r m₂ hr hrm₂ p (restrictTwoCopy (2 * (m - m₂)) (subwindow_bound hm) η) := by
  refine ⟨restrictTwoCopy_isTwoCopyDensityMatrix _ _ hη.1, ?_, ?_⟩
  · rw [twoCopyLeftMarginal_restrictTwoCopy]
    exact restrictSubinterval_satisfiesEq14_zero hr hrm₂ hm p _ hη.2.1
  · rw [twoCopyRightMarginal_restrictTwoCopy]
    exact restrictSubinterval_satisfiesEq14_zero hr hrm₂ hm p _ hη.2.2

/-- **Centered Subwindow Compatibility of `embedTwoWindow` (`k ≤ m₂ ≤ m`):** -/
theorem embedTwoWindow_subwindow_eq {d k m₂ m : ℕ} (hkm₂ : k ≤ m₂) (hm : m₂ ≤ m)
    (X : TwoCopyObs d (2 * k + 1)) :
    embedTwoWindow (le_trans hkm₂ hm) X =
      embedTwoCopySub (2 * (m - m₂)) (subwindow_bound hm) (embedTwoWindow hkm₂ X) := by
  rw [embedTwoWindow_eq_embedTwoCopySub, embedTwoWindow_eq_embedTwoCopySub, embedTwoCopySub_comp]
  exact embedTwoCopySub_congr (by omega) _ _ X

private theorem embedTwoCopySub_crossTerm_eq {d r m₂ m : ℕ} (hr : 1 ≤ r) (hrm₂ : r ≤ m₂)
    (hm : m₂ ≤ m) (j : Fin (r - 1)) (lc rc : Bool) (p : LocalObs d r) :
    embedCrossTerm hr (le_trans hrm₂ hm) j lc rc p =
      embedTwoCopySub (2 * (m - m₂)) (subwindow_bound hm) (embedCrossTerm hr hrm₂ j lc rc p) := by
  ext σ τ
  unfold embedCrossTerm embedTwoCopySub
  dsimp only
  have hiff :
      (∀ s : Fin (m + (2 * m + 1) + m),
        ((s.val < 2 * m - (r - 1) + j.val ∨ 2 * m - (r - 1) + j.val + r ≤ s.val) →
          σ.1 s = τ.1 s ∧ σ.2 s = τ.2 s) ∧
        ((2 * m - (r - 1) + j.val ≤ s.val ∧ s.val < 2 * m - (r - 1) + j.val + r) →
          if (if s.val < 2 * m then lc else rc) then σ.1 s = τ.1 s else σ.2 s = τ.2 s)) ↔
      ((∀ s : Fin (m + (2 * m + 1) + m),
          (s.val < 2 * (m - m₂) ∨ 2 * (m - m₂) + (m₂ + (2 * m₂ + 1) + m₂) ≤ s.val) →
            σ.1 s = τ.1 s ∧ σ.2 s = τ.2 s) ∧
        (∀ s : Fin (m₂ + (2 * m₂ + 1) + m₂),
          ((s.val < 2 * m₂ - (r - 1) + j.val ∨ 2 * m₂ - (r - 1) + j.val + r ≤ s.val) →
            σ.1 ⟨2 * (m - m₂) + s.val, by have := s.isLt; omega⟩ =
            τ.1 ⟨2 * (m - m₂) + s.val, by have := s.isLt; omega⟩ ∧
            σ.2 ⟨2 * (m - m₂) + s.val, by have := s.isLt; omega⟩ =
            τ.2 ⟨2 * (m - m₂) + s.val, by have := s.isLt; omega⟩) ∧
          ((2 * m₂ - (r - 1) + j.val ≤ s.val ∧ s.val < 2 * m₂ - (r - 1) + j.val + r) →
            if (if s.val < 2 * m₂ then lc else rc) then
              σ.1 ⟨2 * (m - m₂) + s.val, by have := s.isLt; omega⟩ =
              τ.1 ⟨2 * (m - m₂) + s.val, by have := s.isLt; omega⟩
            else
              σ.2 ⟨2 * (m - m₂) + s.val, by have := s.isLt; omega⟩ =
              τ.2 ⟨2 * (m - m₂) + s.val, by have := s.isLt; omega⟩))) := by
    have hj := j.isLt
    constructor
    · intro h
      refine ⟨fun s hs => (h s).1 (by have := s.isLt; omega), fun s => ⟨fun hs => ?_, fun hs => ?_⟩⟩
      · exact (h ⟨2 * (m - m₂) + s.val, by have := s.isLt; omega⟩).1 (by dsimp only; omega)
      · have h2 := (h ⟨2 * (m - m₂) + s.val, by have := s.isLt; omega⟩).2 (by dsimp only; omega)
        have hlt_iff : 2 * (m - m₂) + s.val < 2 * m ↔ s.val < 2 * m₂ := by omega
        simpa [hlt_iff] using h2
    · rintro ⟨h1, h2⟩ s
      have hs_lt := s.isLt
      constructor
      · intro hs
        by_cases hout : s.val < 2 * (m - m₂) ∨ 2 * (m - m₂) + (m₂ + (2 * m₂ + 1) + m₂) ≤ s.val
        · exact h1 s hout
        · have hpos := (h2 ⟨s.val - 2 * (m - m₂), by omega⟩).1 (by dsimp only; omega)
          have hidx : (⟨2 * (m - m₂) + (s.val - 2 * (m - m₂)), by omega⟩ :
              Fin (m + (2 * m + 1) + m)) = s := Fin.ext (by dsimp only; omega)
          simpa [hidx] using hpos
      · intro hs
        have hpos := (h2 ⟨s.val - 2 * (m - m₂), by omega⟩).2 (by dsimp only; omega)
        have hidx : (⟨2 * (m - m₂) + (s.val - 2 * (m - m₂)), by omega⟩ :
            Fin (m + (2 * m + 1) + m)) = s := Fin.ext (by dsimp only; omega)
        have hlt_iff : s.val - 2 * (m - m₂) < 2 * m₂ ↔ s.val < 2 * m := by omega
        simpa [hidx, hlt_iff] using hpos
  by_cases hL : ∀ s : Fin (m + (2 * m + 1) + m),
      ((s.val < 2 * m - (r - 1) + j.val ∨ 2 * m - (r - 1) + j.val + r ≤ s.val) →
        σ.1 s = τ.1 s ∧ σ.2 s = τ.2 s) ∧
      ((2 * m - (r - 1) + j.val ≤ s.val ∧ s.val < 2 * m - (r - 1) + j.val + r) →
        if (if s.val < 2 * m then lc else rc) then σ.1 s = τ.1 s else σ.2 s = τ.2 s)
  · have hR := hiff.mp hL
    rw [ite_eq_left hL, ite_eq_left hR.1, ite_eq_left hR.2]
    congr 1 <;> funext i
    · have hlt_iff : 2 * m - (r - 1) + j.val + i.val < 2 * m ↔
          2 * m₂ - (r - 1) + j.val + i.val < 2 * m₂ := by have := j.isLt; have := i.isLt; omega
      have hidx : (⟨2 * m - (r - 1) + j.val + i.val, by have := j.isLt; have := i.isLt; omega⟩ :
          Fin (m + (2 * m + 1) + m)) =
          ⟨2 * (m - m₂) + (2 * m₂ - (r - 1) + j.val + i.val), by have := j.isLt; have := i.isLt; omega⟩ :=
        Fin.ext (by dsimp only; have := j.isLt; have := i.isLt; omega)
      simp only [hlt_iff, hidx]
    · have hlt_iff : 2 * m - (r - 1) + j.val + i.val < 2 * m ↔
          2 * m₂ - (r - 1) + j.val + i.val < 2 * m₂ := by have := j.isLt; have := i.isLt; omega
      have hidx : (⟨2 * m - (r - 1) + j.val + i.val, by have := j.isLt; have := i.isLt; omega⟩ :
          Fin (m + (2 * m + 1) + m)) =
          ⟨2 * (m - m₂) + (2 * m₂ - (r - 1) + j.val + i.val), by have := j.isLt; have := i.isLt; omega⟩ :=
        Fin.ext (by dsimp only; have := j.isLt; have := i.isLt; omega)
      simp only [hlt_iff, hidx]
  · have hnotR : ¬ ((∀ s : Fin (m + (2 * m + 1) + m),
        (s.val < 2 * (m - m₂) ∨ 2 * (m - m₂) + (m₂ + (2 * m₂ + 1) + m₂) ≤ s.val) →
          σ.1 s = τ.1 s ∧ σ.2 s = τ.2 s) ∧
      (∀ s : Fin (m₂ + (2 * m₂ + 1) + m₂),
        ((s.val < 2 * m₂ - (r - 1) + j.val ∨ 2 * m₂ - (r - 1) + j.val + r ≤ s.val) →
          σ.1 ⟨2 * (m - m₂) + s.val, by have := s.isLt; omega⟩ =
          τ.1 ⟨2 * (m - m₂) + s.val, by have := s.isLt; omega⟩ ∧
          σ.2 ⟨2 * (m - m₂) + s.val, by have := s.isLt; omega⟩ =
          τ.2 ⟨2 * (m - m₂) + s.val, by have := s.isLt; omega⟩) ∧
        ((2 * m₂ - (r - 1) + j.val ≤ s.val ∧ s.val < 2 * m₂ - (r - 1) + j.val + r) →
          if (if s.val < 2 * m₂ then lc else rc) then
            σ.1 ⟨2 * (m - m₂) + s.val, by have := s.isLt; omega⟩ =
            τ.1 ⟨2 * (m - m₂) + s.val, by have := s.isLt; omega⟩
          else
            σ.2 ⟨2 * (m - m₂) + s.val, by have := s.isLt; omega⟩ =
            τ.2 ⟨2 * (m - m₂) + s.val, by have := s.isLt; omega⟩))) := mt hiff.mpr hL
    rw [ite_eq_right hL]
    by_cases h1 : ∀ s : Fin (m + (2 * m + 1) + m),
        (s.val < 2 * (m - m₂) ∨ 2 * (m - m₂) + (m₂ + (2 * m₂ + 1) + m₂) ≤ s.val) →
          σ.1 s = τ.1 s ∧ σ.2 s = τ.2 s
    · rw [ite_eq_left h1, ite_eq_right (fun h2 => hnotR ⟨h1, h2⟩)]
    · rw [ite_eq_right h1]

private theorem twoCopy_disjoint_comm_left {d r k N : ℕ}
    (offP : ℕ) (hoffP : offP + r ≤ N) (offX : ℕ) (hoffX : offX + (2 * k + 1) ≤ N)
    (hdisj : offP + r ≤ offX ∨ offX + (2 * k + 1) ≤ offP)
    (p : LocalObs d r) (X : TwoCopyObs d (2 * k + 1)) :
    tensorTwoCopy (embedSubinterval offP hoffP p) 1 * embedTwoCopySub offX hoffX X =
      embedTwoCopySub offX hoffX X * tensorTwoCopy (embedSubinterval offP hoffP p) 1 := by
  ext σ τ
  simp only [Matrix.mul_apply, tensorTwoCopy, embedSubinterval, embedTwoCopySub, Matrix.one_apply]
  have hL :
      ∑ ρ : (Fin N → Fin d) × (Fin N → Fin d),
        ((if ∀ s : Fin N, (s.val < offP ∨ offP + r ≤ s.val) → σ.1 s = ρ.1 s then
            p (fun i => σ.1 ⟨offP + i.val, by have := i.isLt; omega⟩)
              (fun i => ρ.1 ⟨offP + i.val, by have := i.isLt; omega⟩)
          else 0) * if σ.2 = ρ.2 then 1 else 0) *
        (if ∀ s : Fin N, (s.val < offX ∨ offX + (2 * k + 1) ≤ s.val) → ρ.1 s = τ.1 s ∧ ρ.2 s = τ.2 s then
            X (fun j => ρ.1 ⟨offX + j.val, by have := j.isLt; omega⟩,
               fun j => ρ.2 ⟨offX + j.val, by have := j.isLt; omega⟩)
              (fun j => τ.1 ⟨offX + j.val, by have := j.isLt; omega⟩,
               fun j => τ.2 ⟨offX + j.val, by have := j.isLt; omega⟩)
          else 0) =
      if (∀ s : Fin N, (s.val < offX ∨ offX + (2 * k + 1) ≤ s.val) →
            ((s.val < offP ∨ offP + r ≤ s.val) → σ.1 s = τ.1 s) ∧ σ.2 s = τ.2 s) then
        p (fun i => σ.1 ⟨offP + i.val, by have := i.isLt; omega⟩)
          (fun i => τ.1 ⟨offP + i.val, by have := i.isLt; omega⟩) *
        X (fun j => σ.1 ⟨offX + j.val, by have := j.isLt; omega⟩,
           fun j => σ.2 ⟨offX + j.val, by have := j.isLt; omega⟩)
          (fun j => τ.1 ⟨offX + j.val, by have := j.isLt; omega⟩,
           fun j => τ.2 ⟨offX + j.val, by have := j.isLt; omega⟩)
      else 0 := by
    let ρ₀ : (Fin N → Fin d) × (Fin N → Fin d) :=
      (fun s => if offP ≤ s.val ∧ s.val < offP + r then τ.1 s else σ.1 s, σ.2)
    by_cases hcond : ∀ s : Fin N, (s.val < offX ∨ offX + (2 * k + 1) ≤ s.val) →
        ((s.val < offP ∨ offP + r ≤ s.val) → σ.1 s = τ.1 s) ∧ σ.2 s = τ.2 s
    · rw [ite_eq_left hcond]
      rw [Finset.sum_eq_single ρ₀]
      · have h1 : ∀ s : Fin N, (s.val < offP ∨ offP + r ≤ s.val) → σ.1 s = ρ₀.1 s := fun s hs => by
          dsimp only [ρ₀]; rw [ite_eq_right (by omega)]
        have h2 : ∀ s : Fin N, (s.val < offX ∨ offX + (2 * k + 1) ≤ s.val) → ρ₀.1 s = τ.1 s ∧ ρ₀.2 s = τ.2 s := by
          intro s hs
          refine ⟨?_, (hcond s hs).2⟩
          dsimp only [ρ₀]
          by_cases hp : offP ≤ s.val ∧ s.val < offP + r
          · rw [ite_eq_left hp]
          · rw [ite_eq_right hp]; exact (hcond s hs).1 (by omega)
        rw [ite_eq_left h1, ite_eq_left rfl, mul_one, ite_eq_left h2]
        congr 1
        · congr 1; funext i; dsimp only [ρ₀]; rw [ite_eq_left (by have := i.isLt; omega)]
        · congr 1; apply Prod.ext
          · funext j; dsimp only [ρ₀]; rw [ite_eq_right (by have := j.isLt; omega)]
          · rfl
      · intro ρ _ hne
        by_cases ha : (∀ s : Fin N, (s.val < offP ∨ offP + r ≤ s.val) → σ.1 s = ρ.1 s) ∧ σ.2 = ρ.2 ∧
            (∀ s : Fin N, (s.val < offX ∨ offX + (2 * k + 1) ≤ s.val) → ρ.1 s = τ.1 s ∧ ρ.2 s = τ.2 s)
        · exfalso; apply hne
          apply Prod.ext
          · funext s; dsimp only [ρ₀]
            by_cases hp : offP ≤ s.val ∧ s.val < offP + r
            · rw [ite_eq_left hp]; exact (ha.2.2 s (by omega)).1
            · rw [ite_eq_right hp]; exact (ha.1 s (by omega)).symm
          · exact ha.2.1.symm
        · by_cases h1 : ∀ s : Fin N, (s.val < offP ∨ offP + r ≤ s.val) → σ.1 s = ρ.1 s
          · by_cases h2 : σ.2 = ρ.2
            · have h3 : ¬ ∀ s : Fin N, (s.val < offX ∨ offX + (2 * k + 1) ≤ s.val) → ρ.1 s = τ.1 s ∧ ρ.2 s = τ.2 s :=
                fun h3 => ha ⟨h1, h2, h3⟩
              rw [ite_eq_right h3, mul_zero]
            · rw [ite_eq_right h2, mul_zero, zero_mul]
          · rw [ite_eq_right h1, zero_mul, zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [ite_eq_right hcond]
      refine Finset.sum_eq_zero (fun ρ _ => ?_)
      by_cases h1 : ∀ s : Fin N, (s.val < offP ∨ offP + r ≤ s.val) → σ.1 s = ρ.1 s
      · by_cases h2 : σ.2 = ρ.2
        · have h3 : ¬ ∀ s : Fin N, (s.val < offX ∨ offX + (2 * k + 1) ≤ s.val) → ρ.1 s = τ.1 s ∧ ρ.2 s = τ.2 s := by
            intro h3; apply hcond; intro s hs
            exact ⟨fun hp => (h1 s hp).trans (h3 s hs).1, by rw [h2]; exact (h3 s hs).2⟩
          rw [ite_eq_right h3, mul_zero]
        · rw [ite_eq_right h2, mul_zero, zero_mul]
      · rw [ite_eq_right h1, zero_mul, zero_mul]
  have hR :
      ∑ ρ : (Fin N → Fin d) × (Fin N → Fin d),
        (if ∀ s : Fin N, (s.val < offX ∨ offX + (2 * k + 1) ≤ s.val) → σ.1 s = ρ.1 s ∧ σ.2 s = ρ.2 s then
            X (fun j => σ.1 ⟨offX + j.val, by have := j.isLt; omega⟩,
               fun j => σ.2 ⟨offX + j.val, by have := j.isLt; omega⟩)
              (fun j => ρ.1 ⟨offX + j.val, by have := j.isLt; omega⟩,
               fun j => ρ.2 ⟨offX + j.val, by have := j.isLt; omega⟩)
          else 0) *
        ((if ∀ s : Fin N, (s.val < offP ∨ offP + r ≤ s.val) → ρ.1 s = τ.1 s then
            p (fun i => ρ.1 ⟨offP + i.val, by have := i.isLt; omega⟩)
              (fun i => τ.1 ⟨offP + i.val, by have := i.isLt; omega⟩)
          else 0) * if ρ.2 = τ.2 then 1 else 0) =
      if (∀ s : Fin N, (s.val < offX ∨ offX + (2 * k + 1) ≤ s.val) →
            ((s.val < offP ∨ offP + r ≤ s.val) → σ.1 s = τ.1 s) ∧ σ.2 s = τ.2 s) then
        X (fun j => σ.1 ⟨offX + j.val, by have := j.isLt; omega⟩,
           fun j => σ.2 ⟨offX + j.val, by have := j.isLt; omega⟩)
          (fun j => τ.1 ⟨offX + j.val, by have := j.isLt; omega⟩,
           fun j => τ.2 ⟨offX + j.val, by have := j.isLt; omega⟩) *
        p (fun i => σ.1 ⟨offP + i.val, by have := i.isLt; omega⟩)
          (fun i => τ.1 ⟨offP + i.val, by have := i.isLt; omega⟩)
      else 0 := by
    let ρ₁ : (Fin N → Fin d) × (Fin N → Fin d) :=
      (fun s => if offP ≤ s.val ∧ s.val < offP + r then σ.1 s else τ.1 s, τ.2)
    by_cases hcond : ∀ s : Fin N, (s.val < offX ∨ offX + (2 * k + 1) ≤ s.val) →
        ((s.val < offP ∨ offP + r ≤ s.val) → σ.1 s = τ.1 s) ∧ σ.2 s = τ.2 s
    · rw [ite_eq_left hcond]
      rw [Finset.sum_eq_single ρ₁]
      · have h1 : ∀ s : Fin N, (s.val < offX ∨ offX + (2 * k + 1) ≤ s.val) → σ.1 s = ρ₁.1 s ∧ σ.2 s = ρ₁.2 s := by
          intro s hs
          refine ⟨?_, (hcond s hs).2⟩
          dsimp only [ρ₁]
          by_cases hp : offP ≤ s.val ∧ s.val < offP + r
          · rw [ite_eq_left hp]
          · rw [ite_eq_right hp]; exact (hcond s hs).1 (by omega)
        have h2 : ∀ s : Fin N, (s.val < offP ∨ offP + r ≤ s.val) → ρ₁.1 s = τ.1 s := fun s hs => by
          dsimp only [ρ₁]; rw [ite_eq_right (by omega)]
        rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left rfl, mul_one]
        congr 1
        · congr 1; apply Prod.ext
          · funext j; dsimp only [ρ₁]; rw [ite_eq_right (by have := j.isLt; omega)]
          · rfl
        · congr 1; funext i; dsimp only [ρ₁]; rw [ite_eq_left (by have := i.isLt; omega)]
      · intro ρ _ hne
        by_cases ha : (∀ s : Fin N, (s.val < offX ∨ offX + (2 * k + 1) ≤ s.val) → σ.1 s = ρ.1 s ∧ σ.2 s = ρ.2 s) ∧
            (∀ s : Fin N, (s.val < offP ∨ offP + r ≤ s.val) → ρ.1 s = τ.1 s) ∧ ρ.2 = τ.2
        · exfalso; apply hne
          apply Prod.ext
          · funext s; dsimp only [ρ₁]
            by_cases hp : offP ≤ s.val ∧ s.val < offP + r
            · rw [ite_eq_left hp]; exact (ha.1 s (by omega)).1.symm
            · rw [ite_eq_right hp]; exact ha.2.1 s (by omega)
          · exact ha.2.2
        · by_cases h1 : ∀ s : Fin N, (s.val < offX ∨ offX + (2 * k + 1) ≤ s.val) → σ.1 s = ρ.1 s ∧ σ.2 s = ρ.2 s
          · by_cases h2 : ∀ s : Fin N, (s.val < offP ∨ offP + r ≤ s.val) → ρ.1 s = τ.1 s
            · have h3 : ρ.2 ≠ τ.2 := fun h3 => ha ⟨h1, h2, h3⟩
              rw [ite_eq_right h3, mul_zero, mul_zero]
            · rw [ite_eq_right h2, zero_mul, mul_zero]
          · rw [ite_eq_right h1, zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [ite_eq_right hcond]
      refine Finset.sum_eq_zero (fun ρ _ => ?_)
      by_cases h1 : ∀ s : Fin N, (s.val < offX ∨ offX + (2 * k + 1) ≤ s.val) → σ.1 s = ρ.1 s ∧ σ.2 s = ρ.2 s
      · by_cases h2 : ∀ s : Fin N, (s.val < offP ∨ offP + r ≤ s.val) → ρ.1 s = τ.1 s
        · have h3 : ρ.2 ≠ τ.2 := by
            intro h3; apply hcond; intro s hs
            exact ⟨fun hp => (h1 s hs).1.trans (h2 s hp), (h1 s hs).2.trans (congrFun h3 s)⟩
          rw [ite_eq_right h3, mul_zero, mul_zero]
        · rw [ite_eq_right h2, zero_mul, mul_zero]
      · rw [ite_eq_right h1, zero_mul]
  rw [hL, hR]
  split_ifs <;> ring

private theorem twoCopy_disjoint_comm_right {d r k N : ℕ}
    (offP : ℕ) (hoffP : offP + r ≤ N) (offX : ℕ) (hoffX : offX + (2 * k + 1) ≤ N)
    (hdisj : offP + r ≤ offX ∨ offX + (2 * k + 1) ≤ offP)
    (p : LocalObs d r) (X : TwoCopyObs d (2 * k + 1)) :
    tensorTwoCopy 1 (embedSubinterval offP hoffP p) * embedTwoCopySub offX hoffX X =
      embedTwoCopySub offX hoffX X * tensorTwoCopy 1 (embedSubinterval offP hoffP p) := by
  -- Follows symmetrically by swapping the two copies!
  let sw : ((Fin N → Fin d) × (Fin N → Fin d)) ≃ ((Fin N → Fin d) × (Fin N → Fin d)) :=
    Equiv.prodComm _ _
  let Xsw : TwoCopyObs d (2 * k + 1) := fun a b => X (a.2, a.1) (b.2, b.1)
  have h1 := twoCopy_disjoint_comm_left offP hoffP offX hoffX hdisj p Xsw
  ext σ τ
  have hpt := congrFun (congrFun h1 (σ.2, σ.1)) (τ.2, τ.1)
  have hL : (tensorTwoCopy 1 (embedSubinterval offP hoffP p) * embedTwoCopySub offX hoffX X) σ τ =
      (tensorTwoCopy (embedSubinterval offP hoffP p) 1 * embedTwoCopySub offX hoffX Xsw) (σ.2, σ.1) (τ.2, τ.1) := by
    simp only [Matrix.mul_apply, tensorTwoCopy, embedTwoCopySub, Xsw]
    rw [← Equiv.sum_comp sw]
    refine Finset.sum_congr rfl (fun ρ _ => ?_)
    have heq : (∀ s : Fin N, (s.val < offX ∨ offX + (2 * k + 1) ≤ s.val) → ρ.2 s = τ.1 s ∧ ρ.1 s = τ.2 s) ↔
        (∀ s : Fin N, (s.val < offX ∨ offX + (2 * k + 1) ≤ s.val) → ρ.1 s = τ.2 s ∧ ρ.2 s = τ.1 s) :=
      ⟨fun h s hs => ⟨(h s hs).2, (h s hs).1⟩, fun h s hs => ⟨(h s hs).2, (h s hs).1⟩⟩
    simp only [sw, Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap, Matrix.one_apply, heq]
    by_cases h1' : σ.1 = ρ.2
    · simp only [h1', ↓reduceIte, one_mul, mul_one]
    · simp only [h1', ↓reduceIte, zero_mul, mul_zero]
  have hR : (embedTwoCopySub offX hoffX X * tensorTwoCopy 1 (embedSubinterval offP hoffP p)) σ τ =
      (embedTwoCopySub offX hoffX Xsw * tensorTwoCopy (embedSubinterval offP hoffP p) 1) (σ.2, σ.1) (τ.2, τ.1) := by
    simp only [Matrix.mul_apply, tensorTwoCopy, embedTwoCopySub, Xsw]
    rw [← Equiv.sum_comp sw]
    refine Finset.sum_congr rfl (fun ρ _ => ?_)
    have heq : (∀ s : Fin N, (s.val < offX ∨ offX + (2 * k + 1) ≤ s.val) → σ.1 s = ρ.2 s ∧ σ.2 s = ρ.1 s) ↔
        (∀ s : Fin N, (s.val < offX ∨ offX + (2 * k + 1) ≤ s.val) → σ.2 s = ρ.1 s ∧ σ.1 s = ρ.2 s) :=
      ⟨fun h s hs => ⟨(h s hs).2, (h s hs).1⟩, fun h s hs => ⟨(h s hs).2, (h s hs).1⟩⟩
    simp only [sw, Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap, Matrix.one_apply, heq]
    by_cases h1' : ρ.2 = τ.1
    · simp only [h1', ↓reduceIte, one_mul, mul_one]
    · simp only [h1', ↓reduceIte, zero_mul, mul_zero]
  rw [hL, hR, hpt]

/-- **Centered Subwindow Compatibility of `twoWindowZ` for ALL `r < m₂`, `k ≤ m₂ ≤ m`:** -/
theorem twoWindowZ_subwindow_eq {d r k m₂ m : ℕ} (hr : 1 ≤ r) (hrm₂ : r < m₂)
    (hkm₂ : k ≤ m₂) (hm : m₂ ≤ m) (p : LocalObs d r) (X : TwoCopyObs d (2 * k + 1)) :
    twoWindowZ d r k m hr (le_trans (le_of_lt hrm₂) hm) (le_trans hkm₂ hm) p X =
      embedTwoCopySub (2 * (m - m₂)) (subwindow_bound hm)
        (twoWindowZ d r k m₂ hr (le_of_lt hrm₂) hkm₂ p X) := by
  let δ := 2 * (m - m₂)
  have hXe := embedTwoWindow_subwindow_eq hkm₂ hm X
  have hD : twoWindowCrossDiff d r m hr (le_trans (le_of_lt hrm₂) hm) p =
      embedTwoCopySub δ (subwindow_bound hm) (twoWindowCrossDiff d r m₂ hr (le_of_lt hrm₂) p) := by
    unfold twoWindowCrossDiff
    rw [embedTwoCopySub_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [embedTwoCopySub_sub, embedTwoCopySub_sub, embedTwoCopySub_add]
    rw [← embedTwoCopySub_crossTerm_eq hr (le_of_lt hrm₂) hm j false true p,
      ← embedTwoCopySub_crossTerm_eq hr (le_of_lt hrm₂) hm j true false p,
      ← embedTwoCopySub_crossTerm_eq hr (le_of_lt hrm₂) hm j false false p,
      ← embedTwoCopySub_crossTerm_eq hr (le_of_lt hrm₂) hm j true true p]
  unfold twoWindowZ
  dsimp only
  rw [embedTwoCopySub_add, embedTwoCopySub_sub, embedTwoCopySub_mul, embedTwoCopySub_mul,
    embedTwoCopySub_mul, ← hD, ← hXe]
  congr 1
  -- Show `[twoWindowSumHam m, Xe_m] = [embedTwoCopySub δ (twoWindowSumHam m₂), Xe_m]`!
  have hH12_eq : ∀ {N : ℕ} (H : LocalObs d N),
      (fun σ τ => (if σ.2 = τ.2 then H σ.1 τ.1 else 0) + (if σ.1 = τ.1 then H σ.2 τ.2 else 0)) =
      tensorTwoCopy H 1 + tensorTwoCopy 1 H := by
    intro N H; ext σ τ; simp [tensorTwoCopy, Matrix.one_apply]
  have hH_big : twoWindowSumHam d r m hr (le_trans (le_of_lt hrm₂) hm) p =
      (∑ j : Fin (2 * m + r), tensorTwoCopy (embedSubinterval (m - (r - 1) + j.val)
        (commOnI_bound hr (le_trans (le_of_lt hrm₂) hm) j) p) 1) +
      (∑ j : Fin (2 * m + r), tensorTwoCopy 1 (embedSubinterval (m - (r - 1) + j.val)
        (commOnI_bound hr (le_trans (le_of_lt hrm₂) hm) j) p)) := by
    unfold twoWindowSumHam meetingHamOnI
    rw [hH12_eq]
    congr 1 <;> ext σ τ <;> simp [Matrix.sum_apply, tensorTwoCopy, Finset.sum_mul, Finset.mul_sum]
  have hH_small : embedTwoCopySub δ (subwindow_bound hm) (twoWindowSumHam d r m₂ hr (le_of_lt hrm₂) p) =
      (∑ j : Fin (2 * m₂ + r), tensorTwoCopy (embedSubinterval (δ + (m₂ - (r - 1) + j.val))
        (by have := j.isLt; omega) p) 1) +
      (∑ j : Fin (2 * m₂ + r), tensorTwoCopy 1 (embedSubinterval (δ + (m₂ - (r - 1) + j.val))
        (by have := j.isLt; omega) p)) := by
    unfold twoWindowSumHam meetingHamOnI
    rw [hH12_eq, embedTwoCopySub_add]
    have hL1 : tensorTwoCopy (∑ j : Fin (2 * m₂ + r), embedSubinterval (m₂ - (r - 1) + j.val)
        (commOnI_bound hr (le_of_lt hrm₂) j) p) (1 : LocalObs d (m₂ + (2 * m₂ + 1) + m₂)) =
        ∑ j : Fin (2 * m₂ + r), tensorTwoCopy (embedSubinterval (m₂ - (r - 1) + j.val)
          (commOnI_bound hr (le_of_lt hrm₂) j) p) 1 := by
      ext σ τ; simp [Matrix.sum_apply, tensorTwoCopy, Finset.sum_mul]
    have hR1 : tensorTwoCopy (1 : LocalObs d (m₂ + (2 * m₂ + 1) + m₂))
        (∑ j : Fin (2 * m₂ + r), embedSubinterval (m₂ - (r - 1) + j.val)
          (commOnI_bound hr (le_of_lt hrm₂) j) p) =
        ∑ j : Fin (2 * m₂ + r), tensorTwoCopy 1 (embedSubinterval (m₂ - (r - 1) + j.val)
          (commOnI_bound hr (le_of_lt hrm₂) j) p) := by
      ext σ τ; simp [Matrix.sum_apply, tensorTwoCopy, Finset.mul_sum]
    rw [hL1, hR1, embedTwoCopySub_sum, embedTwoCopySub_sum]
    congr 1
    · refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [embedTwoCopySub_tensorTwoCopy, embedSubinterval_comp, embedSubinterval_one]
    · refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [embedTwoCopySub_tensorTwoCopy, embedSubinterval_comp, embedSubinterval_one]
  set Xe := embedTwoWindow (le_trans hkm₂ hm) X
  have hXe_sub : Xe = embedTwoCopySub (2 * m - k) (by omega) X := embedTwoWindow_eq_embedTwoCopySub _ X
  rw [hH_big, hH_small, add_mul, mul_add, add_mul, mul_add]
  have hsub_split : ∀ (A B C D : TwoCopyObs d (m + (2 * m + 1) + m)),
      (A + B) - (C + D) = (A - C) + (B - D) := fun A B C D => by abel
  rw [hsub_split, hsub_split]
  congr 1
  · rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib,
      Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    let S : Finset (Fin (2 * m + r)) :=
      Finset.univ.filter (fun j => m - m₂ ≤ j.val ∧ j.val < m - m₂ + (2 * m₂ + r))
    rw [← Finset.sum_subset (Finset.subset_univ S)]
    · symm
      refine Finset.sum_bij (fun (j : Fin (2 * m₂ + r)) _ =>
          (⟨(m - m₂) + j.val, by have := j.isLt; omega⟩ : Fin (2 * m + r)))
        (fun j _ => by simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]; have := j.isLt; omega)
        (fun j₁ _ j₂ _ h => by apply Fin.ext; have := congrArg Fin.val h; dsimp only at this; omega)
        (fun j hj => by
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hj
          refine ⟨⟨j.val - (m - m₂), by omega⟩, Finset.mem_univ _, ?_⟩
          apply Fin.ext; dsimp only; omega)
        (fun j _ => ?_)
      have hoff_eq : δ + (m₂ - (r - 1) + j.val) = m - (r - 1) + ((m - m₂) + j.val) := by
        dsimp only [δ]; omega
      rw [embedSubinterval_congr hoff_eq _ (commOnI_bound hr (le_trans (le_of_lt hrm₂) hm)
        ⟨(m - m₂) + j.val, by have := j.isLt; omega⟩) p]
    · intro j _ hj
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_and_or, not_le, not_lt] at hj
      rw [hXe_sub]
      have hdisj : (m - (r - 1) + j.val) + r ≤ 2 * m - k ∨ (2 * m - k) + (2 * k + 1) ≤ m - (r - 1) + j.val := by
        rcases hj with hlt | hge
        · left; omega
        · right; omega
      rw [twoCopy_disjoint_comm_left _ _ _ _ hdisj p X, sub_self]
  · rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib,
      Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    let S : Finset (Fin (2 * m + r)) :=
      Finset.univ.filter (fun j => m - m₂ ≤ j.val ∧ j.val < m - m₂ + (2 * m₂ + r))
    rw [← Finset.sum_subset (Finset.subset_univ S)]
    · symm
      refine Finset.sum_bij (fun (j : Fin (2 * m₂ + r)) _ =>
          (⟨(m - m₂) + j.val, by have := j.isLt; omega⟩ : Fin (2 * m + r)))
        (fun j _ => by simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]; have := j.isLt; omega)
        (fun j₁ _ j₂ _ h => by apply Fin.ext; have := congrArg Fin.val h; dsimp only at this; omega)
        (fun j hj => by
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hj
          refine ⟨⟨j.val - (m - m₂), by omega⟩, Finset.mem_univ _, ?_⟩
          apply Fin.ext; dsimp only; omega)
        (fun j _ => ?_)
      have hoff_eq : δ + (m₂ - (r - 1) + j.val) = m - (r - 1) + ((m - m₂) + j.val) := by
        dsimp only [δ]; omega
      rw [embedSubinterval_congr hoff_eq _ (commOnI_bound hr (le_trans (le_of_lt hrm₂) hm)
        ⟨(m - m₂) + j.val, by have := j.isLt; omega⟩) p]
    · intro j _ hj
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_and_or, not_le, not_lt] at hj
      rw [hXe_sub]
      have hdisj : (m - (r - 1) + j.val) + r ≤ 2 * m - k ∨ (2 * m - k) + (2 * k + 1) ≤ m - (r - 1) + j.val := by
        rcases hj with hlt | hge
        · left; omega
        · right; omega
      rw [twoCopy_disjoint_comm_right _ _ _ _ hdisj p X, sub_self]

/-- **Subwindow Restriction of `twoVecCompressionChoi 0 _ ψ` equals `twoVecCompressionChoi off _ ψ`:** -/
theorem restrictChoi_twoVecCompressionChoi {d sub len n : ℕ}
    (off : ℕ) (hsub : off + sub ≤ len) (hN : 0 + len ≤ n)
    (ψ : Fin 2 → (Fin n → Fin d) → ℂ) :
    restrictChoi off hsub (twoVecCompressionChoi 0 hN ψ) =
      twoVecCompressionChoi off (by omega : off + sub ≤ n) ψ := by
  have hsingle : ∀ {ι : Type} [Fintype ι] [DecidableEq ι]
      (C : ChoiMatrix ι (Fin 2)) (a b : Fin 2) (i j : ι),
      applyUCPChoi C (Matrix.single i j 1) a b = C (a, i) (b, j) := by
    intro ι _ _ C a b i j
    unfold applyUCPChoi
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single j]
      · simp
      · intro y _ hy; simp [hy.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro x _ hx; exact Finset.sum_eq_zero (fun _ _ => by simp [hx.symm])
    · intro h; exact absurd (Finset.mem_univ _) h
  ext ⟨a, i⟩ ⟨b, j⟩
  rw [← hsingle (restrictChoi off hsub (twoVecCompressionChoi 0 hN ψ)) a b i j,
    ← hsingle (twoVecCompressionChoi off (by omega) ψ) a b i j,
    applyUCPChoi_restrictChoi, applyUCPChoi_twoVecCompressionChoi,
    applyUCPChoi_twoVecCompressionChoi]
  have heq : embedRingWindow 0 hN (embedSubinterval off hsub (Matrix.single i j 1)) =
      embedRingWindow off (by omega) (Matrix.single i j 1) := by
    rw [← embedSubinterval_eq_embedRingWindow, ← embedSubinterval_eq_embedRingWindow,
      embedSubinterval_comp]
    exact embedSubinterval_congr (by omega) _ _ _
  rw [heq]

/-- **Shifted-Offset `AdmissibleNu` via `T_g`-Covariance of Joint Eigenvectors:**
If `ψ` are orthonormal `T_g`-eigenvectors (`T_g *ᵥ ψ i = lamT i • ψ i`, `‖lamT i‖ = 1`) and
`twoVecCompressionChoi 0 _ ψ` satisfies `AdmissibleNu`, then `twoVecCompressionChoi off _ ψ`
at ANY offset `off + len ≤ n` ALSO satisfies `AdmissibleNu`! -/
theorem twoVecCompressionChoi_shift_admissible (spec : SpinChainSpec)
    (m n off : ℕ) (hrm : spec.r ≤ m) (hn1 : 1 ≤ n)
    (h0 : 0 + (m + (2 * m + 1) + m) ≤ n)
    (hoff : off + (m + (2 * m + 1) + m) ≤ n)
    (g : OnSiteSymmetry spec) (l : ℝ)
    (ψ : Fin 2 → (Fin n → Fin spec.d) → ℂ) (lamT : Fin 2 → ℂ)
    (hortho : ∀ i j, star (ψ i) ⬝ᵥ ψ j = if i = j then 1 else 0)
    (hψ_T : ∀ i, twistedShiftUnitary spec n (Nat.lt_of_lt_of_le Nat.zero_lt_one hn1) g *ᵥ ψ i =
      lamT i • ψ i)
    (hlam_1 : ∀ i, ‖lamT i‖ = 1)
    (hadm0 : AdmissibleNu spec.d spec.r m spec.hr hrm spec.p l (twoVecCompressionChoi 0 h0 ψ)) :
    AdmissibleNu spec.d spec.r m spec.hr hrm spec.p l (twoVecCompressionChoi off hoff ψ) := by
  have hn0 : 0 < n := Nat.lt_of_lt_of_le Nat.zero_lt_one hn1
  have hT_unit := twistedShiftUnitary_unitary spec n hn0 g
  refine ⟨twoVecCompressionChoi_isUCPChoi off hoff hortho, fun i C_T hC_T => ?_⟩
  let Δ := extendChannelId C_T (meetingHamOnI spec.d spec.r m spec.hr hrm spec.p) -
      meetingHamOnI spec.d spec.r m spec.hr hrm spec.p
  have hdiag_eq :
      applyUCPChoi (twoVecCompressionChoi off hoff ψ) Δ i i =
      applyUCPChoi (twoVecCompressionChoi 0 h0 ψ) Δ i i := by
    rw [applyUCPChoi_twoVecCompressionChoi, applyUCPChoi_twoVecCompressionChoi]
    have hconj := twistedShiftUnitary_pow_conj_embedRingWindow spec hn0 g 0 off (by omega) Δ
    have hTpow : ∀ k : ℕ, (twistedShiftUnitary spec n hn0 g ^ k)ᴴ *ᵥ ψ i = (star (lamT i) ^ k) • ψ i := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        have h1 : (twistedShiftUnitary spec n hn0 g)ᴴ *ᵥ ψ i = star (lamT i) • ψ i := by
          have ha := congrArg (fun v => (twistedShiftUnitary spec n hn0 g)ᴴ *ᵥ v) (hψ_T i)
          rw [Matrix.mulVec_mulVec, hT_unit.2, Matrix.one_mulVec, Matrix.mulVec_smul] at ha
          have hb := congrArg (fun v => star (lamT i) • v) ha.symm
          have hl2 : star (lamT i) * lamT i = 1 := by
            rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, hlam_1 i]; simp
          rw [smul_smul, hl2, one_smul] at hb; exact hb
        rw [pow_succ', Matrix.conjTranspose_mul, ← Matrix.mulVec_mulVec, h1, Matrix.mulVec_smul,
          ih, smul_smul, pow_succ']
    have hnorm_pow : star (star (lamT i) ^ off) * (star (lamT i) ^ off) = 1 := by
      rw [star_pow, star_star, ← mul_pow, Complex.star_def, Complex.mul_conj',
        ← Complex.ofReal_pow, hlam_1 i]; simp
    have hemb : embedRingWindow off hoff Δ = embedRingWindow (0 + off) (by omega) Δ := by
      ext σ τ; simp [embedRingWindow]
    calc star (ψ i) ⬝ᵥ (embedRingWindow off hoff Δ *ᵥ ψ i)
        = star (ψ i) ⬝ᵥ (((twistedShiftUnitary spec n hn0 g ^ off) *
            embedRingWindow 0 h0 Δ * (twistedShiftUnitary spec n hn0 g ^ off)ᴴ) *ᵥ ψ i) := by
            rw [hemb, hconj]
      _ = star ((twistedShiftUnitary spec n hn0 g ^ off)ᴴ *ᵥ ψ i) ⬝ᵥ
            (embedRingWindow 0 h0 Δ *ᵥ ((twistedShiftUnitary spec n hn0 g ^ off)ᴴ *ᵥ ψ i)) := by
            rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
            congr 1; rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose]
      _ = (star (star (lamT i) ^ off) * (star (lamT i) ^ off)) *
            (star (ψ i) ⬝ᵥ (embedRingWindow 0 h0 Δ *ᵥ ψ i)) := by
            rw [hTpow, Matrix.mulVec_smul, star_smul, smul_dotProduct, dotProduct_smul,
              smul_eq_mul, smul_eq_mul]; ring
      _ = star (ψ i) ⬝ᵥ (embedRingWindow 0 h0 Δ *ᵥ ψ i) := by rw [hnorm_pow, one_mul]
  rw [hdiag_eq]
  exact hadm0.2 i C_T hC_T

/-! ### Part 2: Classical Uniform Sewing-Bound Extraction (`uniform_sewing_bounds_of_twoCopy_swap_core`) -/

/-- **Pure-Mathlib Classical Extraction of Uniform Strict `(a, c, e)` Sewing Bounds:**
From `TwoCopySwapCoreData spec ω` + `HasUniqueGroundState spec` + `IsPureLineState ω`, for ANY
energy cutoff `R > 0` and tolerances `0 < a < 1 < c`, `0 < e`, returns a fixed window radius
`m₂ > spec.r`, a local witness `X : TwoCopyObs spec.d (2 * k + 1)` (`k ≤ m₂`), and a rational
cutoff `l ≥ R` such that EVERY `AdmissibleEta` at `m₂` and EVERY `AdmissibleNu(..., l)` at `m₂`
satisfies the strict `(a, c, e)` inequalities! -/
theorem uniform_sewing_bounds_of_twoCopy_swap_core (spec : SpinChainSpec)
    (ω : InfiniteLineState spec.d) (hω : IsGroundState spec ω)
    (huniq : HasUniqueGroundState spec) (hpure : IsPureLineState ω)
    (data : TwoCopySwapCoreData spec ω)
    (R a c e : ℝ) (hR : 0 < R) (ha0 : 0 < a) (ha1 : a < 1) (hc1 : 1 < c) (he0 : 0 < e) :
    ∃ (l : ℚ) (k m₂ : ℕ) (hrm₂ : spec.r < m₂) (hkm₂ : k ≤ m₂) (X : TwoCopyObs spec.d (2 * k + 1)),
      R ≤ (l : ℝ) ∧
      let Xe := embedTwoWindow hkm₂ X
      let Z := twoWindowZ spec.d spec.r k m₂ spec.hr (le_of_lt hrm₂) hkm₂ spec.p X
      (∀ η : TwoCopyObs spec.d (m₂ + (2 * m₂ + 1) + m₂),
        AdmissibleEta spec.d spec.r m₂ spec.hr (le_of_lt hrm₂) spec.p η →
        a ^ 2 < (twoCopyEval η (Xeᴴ * Xe)).re ∧
        (twoCopyEval η (Xeᴴ * Xe)).re < c ^ 2 ∧
        (twoCopyEval η (Zᴴ * Z)).re < e ^ 2) ∧
      (∀ C_ν : ChoiMatrix (Fin (m₂ + (2 * m₂ + 1) + m₂) → Fin spec.d) (Fin 2),
        AdmissibleNu spec.d spec.r m₂ spec.hr (le_of_lt hrm₂) spec.p (l : ℝ) C_ν →
        let α := stateDensityMatrix ω (-(2 * (m₂ : ℤ))) (m₂ + (2 * m₂ + 1) + m₂)
        (stateTensorChoi α C_ν (Xeᴴ * Xe) - ((a ^ 2 : ℝ) : ℂ) • 1).PosDef ∧
        (((c ^ 2 : ℝ) : ℂ) • 1 - stateTensorChoi α C_ν (Xeᴴ * Xe)).PosDef ∧
        (((e ^ 2 : ℝ) : ℂ) • 1 - stateTensorChoi α C_ν (Zᴴ * Z)).PosDef) := by
  classical
  -- Choose rational `l ≥ max 1 R` and tiny positive rational `δ_rat` so `tlParamA/C/E` tighten `(a, c, e)`.
  obtain ⟨l, hl_gt⟩ := exists_rat_gt (max 1 R)
  have hl_pos : (0 : ℚ) < l := by
    have : (0 : ℝ) < (l : ℝ) := lt_of_lt_of_le zero_lt_one (le_trans (le_max_left 1 R) (le_of_lt hl_gt))
    exact_mod_cast this
  have hlR : R ≤ (l : ℝ) := le_trans (le_max_right 1 R) (le_of_lt hl_gt)
  let tol : ℝ := min (min (4 * (l : ℝ) * (1 - a)) (4 * (l : ℝ) * (c - 1))) (8 * e)
  have htol_pos : 0 < tol := by
    have hlR0 : (0 : ℝ) < (l : ℝ) := by exact_mod_cast hl_pos
    exact lt_min (lt_min (by nlinarith) (by nlinarith)) (by linarith)
  obtain ⟨δ_rat, hδ_pos, hδ_lt⟩ := exists_rat_btwn htol_pos
  have hδ_qpos : (0 : ℚ) < δ_rat := by exact_mod_cast hδ_pos
  let q : ℚ := l + δ_rat
  have hlq : l < q := lt_add_of_pos_right l hδ_qpos
  have ha_le : a ≤ (tlParamA l q : ℝ) := by
    have hl0 : (0 : ℝ) < (l : ℝ) := by exact_mod_cast hl_pos
    have hq0 : (0 : ℝ) < (q : ℝ) := by exact_mod_cast lt_trans hl_pos hlq
    have hδ_le1 : (δ_rat : ℝ) ≤ 4 * (l : ℝ) * (1 - a) :=
      le_trans (le_of_lt hδ_lt) (le_trans (min_le_left _ _) (min_le_left _ _))
    have hA_eq : (tlParamA l q : ℝ) = (3 * (q : ℝ) + (l : ℝ)) / (4 * (q : ℝ)) := by
      unfold tlParamA; push_cast; ring
    rw [hA_eq, le_div_iff₀ (by positivity : (0 : ℝ) < 4 * (q : ℝ))]
    have hq_eq : (q : ℝ) = (l : ℝ) + (δ_rat : ℝ) := by dsimp only [q]; push_cast; ring
    nlinarith
  have hc_le : (tlParamC l q : ℝ) ≤ c := by
    have hl0 : (0 : ℝ) < (l : ℝ) := by exact_mod_cast hl_pos
    have hδ_le2 : (δ_rat : ℝ) ≤ 4 * (l : ℝ) * (c - 1) :=
      le_trans (le_of_lt hδ_lt) (le_trans (min_le_left _ _) (min_le_right _ _))
    have hC_eq : (tlParamC l q : ℝ) = ((q : ℝ) + 3 * (l : ℝ)) / (4 * (l : ℝ)) := by
      unfold tlParamC; push_cast; ring
    rw [hC_eq, div_le_iff₀ (by positivity : (0 : ℝ) < 4 * (l : ℝ))]
    have hq_eq : (q : ℝ) = (l : ℝ) + (δ_rat : ℝ) := by dsimp only [q]; push_cast; ring
    nlinarith
  have he_le : (tlParamE l q : ℝ) ≤ e := by
    have hδ_le3 : (δ_rat : ℝ) ≤ 8 * e := le_trans (le_of_lt hδ_lt) (min_le_right _ _)
    have hE_eq : (tlParamE l q : ℝ) = ((q : ℝ) - (l : ℝ)) / 8 := by
      unfold tlParamE; push_cast; ring
    have hq_eq : (q : ℝ) = (l : ℝ) + (δ_rat : ℝ) := by dsimp only [q]; push_cast; ring
    rw [hE_eq, hq_eq]; linarith
  -- Classical `RCFDecider` and exact `EntryName` for `spec.p`:
  let rcf_cl : RCFDecider :=
    { decide := fun φ => decide (φ.Holds (fun _ => 0))
      sound_complete := fun φ => decide_eq_true_iff }
  have hex_box : ∀ (t : ℕ) (σ τ : Fin spec.r → Fin spec.d),
      ∃ B : RatComplexBox, B.Mem (spec.p σ τ) ∧
        (B.hiRe - B.loRe : ℚ) ≤ (1 / 2 : ℚ) ^ t ∧
        (B.hiIm - B.loIm : ℚ) ≤ (1 / 2 : ℚ) ^ t := by
    intro t σ τ
    have hrad : (0 : ℝ) < (1 / 2 : ℝ) ^ (t + 1) := by positivity
    obtain ⟨rLo, hrLo_lt, hrLo_gt⟩ := exists_rat_btwn (sub_lt_self (spec.p σ τ).re hrad)
    obtain ⟨rHi, hrHi_gt, hrHi_lt⟩ := exists_rat_btwn (lt_add_of_pos_right (spec.p σ τ).re hrad)
    obtain ⟨iLo, hiLo_lt, hiLo_gt⟩ := exists_rat_btwn (sub_lt_self (spec.p σ τ).im hrad)
    obtain ⟨iHi, hiHi_gt, hiHi_lt⟩ := exists_rat_btwn (lt_add_of_pos_right (spec.p σ τ).im hrad)
    have h2 : (1 / 2 : ℝ) ^ (t + 1) + (1 / 2 : ℝ) ^ (t + 1) = (1 / 2 : ℝ) ^ t := by
      rw [pow_succ]; ring
    refine ⟨{ loRe := rLo, hiRe := rHi, loIm := iLo, hiIm := iHi,
              hRe := by exact_mod_cast le_of_lt (lt_trans hrLo_gt hrHi_gt),
              hIm := by exact_mod_cast le_of_lt (lt_trans hiLo_gt hiHi_gt) },
            ⟨le_of_lt hrLo_gt, le_of_lt hrHi_gt, le_of_lt hiLo_gt, le_of_lt hiHi_gt⟩, ?_, ?_⟩
    · have h1 : ((rHi - rLo : ℚ) : ℝ) ≤ ((1 / 2 : ℚ) ^ t : ℝ) := by push_cast; linarith
      exact_mod_cast h1
    · have h1 : ((iHi - iLo : ℚ) : ℝ) ≤ ((1 / 2 : ℚ) ^ t : ℝ) := by push_cast; linarith
      exact_mod_cast h1
  choose boxF hbox_mem hbox_re hbox_im using hex_box
  let name_cl : EntryName spec.d spec.r :=
    { box := boxF
      width_re := hbox_re
      width_im := hbox_im }
  have hname_cl : NamesInteraction spec name_cl := hbox_mem
  obtain ⟨k0, X0, hX0⟩ := sewing_local_witness_of_twoCopy_swap_core spec ω data l q hl_pos hlq
  obtain ⟨s, m₂, φ, hcode, hdec⟩ :=
    canonical_threshold_lower_complete_of_sewing_witness rcf_cl spec name_cl hname_cl
      ω hω huniq hpure l q hl_pos hlq k0 X0 hX0
  have hholds := (rcf_cl.sound_complete φ).mp hdec
  have hm₂_eq : m₂ = (Nat.unpair s).2 := by
    unfold canonicalEncodeThresholdLower encodeThresholdLowerCode at hcode
    dsimp only at hcode
    split_ifs at hcode with h
    · simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hcode
      exact hcode.1.symm
    · simp at hcode
  subst hm₂_eq
  obtain ⟨_, _, hrm₂, hkm₂, _, _, X, hX⟩ :=
    (canonicalEncodeThresholdLower_holds_iff spec.d spec.r (name_cl.box s) l q s).mp ⟨_, φ, hcode, hholds⟩
  obtain ⟨heta_tl, hnu_tl⟩ := hX spec.p (hname_cl s) spec.hp_herm
  have htlA_pos : 0 < (tlParamA l q : ℝ) := (tlParam_bounds hl_pos hlq).1
  have htlC_pos : 0 < (tlParamC l q : ℝ) := lt_trans zero_lt_one (tlParam_bounds hl_pos hlq).2.2.1
  have htlE_pos : 0 < (tlParamE l q : ℝ) := (tlParam_bounds hl_pos hlq).2.2.2.1
  have ha2_le : a ^ 2 ≤ (tlParamA l q : ℝ) ^ 2 := pow_le_pow_left₀ (le_of_lt ha0) ha_le 2
  have hc2_le : (tlParamC l q : ℝ) ^ 2 ≤ c ^ 2 := pow_le_pow_left₀ (le_of_lt htlC_pos) hc_le 2
  have he2_le : (tlParamE l q : ℝ) ^ 2 ≤ e ^ 2 := pow_le_pow_left₀ (le_of_lt htlE_pos) he_le 2
  refine ⟨l, (Nat.unpair s).1, (Nat.unpair s).2, hrm₂, hkm₂, X, hlR, fun η hη => ?_, fun C_ν hC_ν => ?_⟩
  · obtain ⟨h1, h2, h3⟩ := heta_tl η hη
    exact ⟨lt_of_le_of_lt ha2_le h1, lt_of_lt_of_le h2 hc2_le, lt_of_lt_of_le h3 he2_le⟩
  · let α := stateDensityMatrix ω (-(2 * ((Nat.unpair s).2 : ℤ)))
      ((Nat.unpair s).2 + (2 * (Nat.unpair s).2 + 1) + (Nat.unpair s).2)
    have hα_dm : IsDensityMatrix α := stateDensityMatrix_isDensityMatrix ω _ _
    have hα_eq14 : SatisfiesEq14 spec.d spec.r (Nat.unpair s).2 spec.hr (le_of_lt hrm₂) spec.p α 0 :=
      line_state_satisfies_eq14_zero_at spec ω hω (-(2 * ((Nat.unpair s).2 : ℤ)))
        (Nat.unpair s).2 (le_of_lt hrm₂)
    obtain ⟨h1, h2, h3⟩ := hnu_tl α C_ν hα_dm hα_eq14 hC_ν
    have hshift_lo : ∀ {M : Matrix (Fin 2) (Fin 2) ℂ} {r₁ r₂ : ℝ}, r₁ ≤ r₂ →
        (M - (r₂ : ℂ) • 1).PosDef → (M - (r₁ : ℂ) • 1).PosDef := by
      intro M r₁ r₂ hle hpd
      have heq : M - (r₁ : ℂ) • 1 = (M - (r₂ : ℂ) • 1) + (((r₂ - r₁ : ℝ) : ℂ) • 1) := by
        rw [Complex.ofReal_sub, sub_smul]; abel
      rw [heq]
      refine hpd.add_posSemidef ?_
      rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨?_, fun v => ?_⟩
      · ext i j; simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
        split_ifs with h1 h2 h2
        · simp
        · exact absurd h1.symm h2
        · exact absurd h2.symm h1
        · simp
      · rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
        have hv : star v ⬝ᵥ v = ((∑ k : Fin 2, ‖v k‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.ofReal_sum]; simp only [dotProduct, Pi.star_apply]
          exact Finset.sum_congr rfl (fun k _ => by rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow])
        rw [hv, ← Complex.ofReal_mul, Complex.le_def]
        exact ⟨mul_nonneg (sub_nonneg.mpr hle) (Finset.sum_nonneg (fun _ _ => sq_nonneg _)), rfl⟩
    have hshift_hi : ∀ {M : Matrix (Fin 2) (Fin 2) ℂ} {r₁ r₂ : ℝ}, r₁ ≤ r₂ →
        ((r₁ : ℂ) • 1 - M).PosDef → ((r₂ : ℂ) • 1 - M).PosDef := by
      intro M r₁ r₂ hle hpd
      have heq : (r₂ : ℂ) • 1 - M = ((r₁ : ℂ) • 1 - M) + (((r₂ - r₁ : ℝ) : ℂ) • 1) := by
        rw [Complex.ofReal_sub, sub_smul]; abel
      rw [heq]
      refine hpd.add_posSemidef ?_
      rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨?_, fun v => ?_⟩
      · ext i j; simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
        split_ifs with h1 h2 h2
        · simp
        · exact absurd h1.symm h2
        · exact absurd h2.symm h1
        · simp
      · rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
        have hv : star v ⬝ᵥ v = ((∑ k : Fin 2, ‖v k‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.ofReal_sum]; simp only [dotProduct, Pi.star_apply]
          exact Finset.sum_congr rfl (fun k _ => by rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow])
        rw [hv, ← Complex.ofReal_mul, Complex.le_def]
        exact ⟨mul_nonneg (sub_nonneg.mpr hle) (Finset.sum_nonneg (fun _ _ => sq_nonneg _)), rfl⟩
    exact ⟨hshift_lo ha2_le h1, hshift_hi hc2_le h2, hshift_hi he2_le h3⟩

/-! ### Part 3: General-Eigenvalue Forward Intertwining Equation -/

/-- **Derived Forward Equation for ANY Shifted Ring Eigenvalue `lam_ev` (`H_{n,g} ψ 1 = (E_0 + lam_ev) ψ 1`):** -/
theorem ringInsertBOp_forward_eq_eigenvec (spec : SpinChainSpec) (ω : InfiniteLineState spec.d)
    (gns : SingleLineGNSDomain spec ω)
    (m k n : ℕ) (hrm : spec.r < m) (hkm : k ≤ m) (hn1 : 1 ≤ n) (hn : 16 * (m + 1) ^ 2 ≤ n)
    (g : OnSiteSymmetry spec) (X : TwoCopyObs spec.d (2 * k + 1))
    (ψ : Fin 2 → (Fin n → Fin spec.d) → ℂ) (lam_ev : ℝ)
    (hψ0 : ringHamiltonian spec n (Nat.lt_of_lt_of_le Nat.zero_lt_one hn1) g *ᵥ ψ 0 =
      (ringGroundEnergy spec n hn1 g : ℂ) • ψ 0)
    (hψ1 : ringHamiltonian spec n (Nat.lt_of_lt_of_le Nat.zero_lt_one hn1) g *ᵥ ψ 1 =
      ((ringGroundEnergy spec n hn1 g + lam_ev : ℝ) : ℂ) • ψ 1) :
    let len := m + (2 * m + 1) + m
    let hoff : 0 + len ≤ n := by dsimp only [len]; nlinarith
    let Xe := embedTwoWindow hkm X
    let Z := twoWindowZ spec.d spec.r k m spec.hr (le_of_lt hrm) hkm spec.p X
    let π_fwd := ringInsertFwdRep spec ω gns m n hoff
    let J₀ := ringInsertJ0 spec ω gns n ψ
    let B_op := ringInsertBOp spec ω gns m n hrm hn1 hoff g
    let hdom0 := ringInsertFwdRep_mem_dom spec ω gns m n hoff Xe (J₀ 0) (ringInsertJ0_mem_dom spec ω gns n ψ 0)
    let hdom1 := ringInsertFwdRep_mem_dom spec ω gns m n hoff Xe (J₀ 1) (ringInsertJ0_mem_dom spec ω gns n ψ 1)
    B_op ⟨π_fwd Xe (J₀ 0), hdom0⟩ = π_fwd Z (J₀ 0) ∧
    B_op ⟨π_fwd Xe (J₀ 1), hdom1⟩ = (lam_ev : ℂ) • π_fwd Xe (J₀ 1) + π_fwd Z (J₀ 1) := by
  intro len hoff Xe Z π_fwd J₀ B_op hdom0 hdom1
  obtain ⟨X', hX'⟩ := embedTwoWindow_eq_inner hkm X
  have hA0 : ringInsertAOp spec ω gns n hn1 g ⟨J₀ 0, ringInsertJ0_mem_dom spec ω gns n ψ 0⟩ = 0 := by
    ext σ
    change gns.K_line ⟨ψ 0 σ • gns.Ω_line, gns.Dom_line.smul_mem _ gns.hΩ_dom⟩ +
      ∑ τ : Fin n → Fin spec.d,
        (ringHamiltonian spec n (Nat.lt_of_lt_of_le Nat.zero_lt_one hn1) g -
          (ringGroundEnergy spec n hn1 g : ℂ) • 1) σ τ • (ψ 0 τ • gns.Ω_line) = 0
    have hK0 : gns.K_line ⟨ψ 0 σ • gns.Ω_line, gns.Dom_line.smul_mem _ gns.hΩ_dom⟩ = 0 := by
      have heq : (⟨ψ 0 σ • gns.Ω_line, gns.Dom_line.smul_mem _ gns.hΩ_dom⟩ : gns.Dom_line) =
          ψ 0 σ • ⟨gns.Ω_line, gns.hΩ_dom⟩ := rfl
      rw [heq, map_smul, gns.hK_vac, smul_zero]
    rw [hK0, zero_add]
    have hsum : (∑ τ : Fin n → Fin spec.d,
        (ringHamiltonian spec n (Nat.lt_of_lt_of_le Nat.zero_lt_one hn1) g -
          (ringGroundEnergy spec n hn1 g : ℂ) • 1) σ τ • (ψ 0 τ • gns.Ω_line)) =
        (((ringHamiltonian spec n (Nat.lt_of_lt_of_le Nat.zero_lt_one hn1) g -
          (ringGroundEnergy spec n hn1 g : ℂ) • 1) *ᵥ ψ 0) σ) • gns.Ω_line := by
      simp only [Matrix.mulVec, dotProduct, smul_smul, ← Finset.sum_smul]
    rw [hsum, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hψ0, sub_self, Pi.zero_apply, zero_smul]
  have hA1 : ringInsertAOp spec ω gns n hn1 g ⟨J₀ 1, ringInsertJ0_mem_dom spec ω gns n ψ 1⟩ =
      (lam_ev : ℂ) • J₀ 1 := by
    ext σ
    change gns.K_line ⟨ψ 1 σ • gns.Ω_line, gns.Dom_line.smul_mem _ gns.hΩ_dom⟩ +
      ∑ τ : Fin n → Fin spec.d,
        (ringHamiltonian spec n (Nat.lt_of_lt_of_le Nat.zero_lt_one hn1) g -
          (ringGroundEnergy spec n hn1 g : ℂ) • 1) σ τ • (ψ 1 τ • gns.Ω_line) =
      (lam_ev : ℂ) • (ψ 1 σ • gns.Ω_line)
    have hK0 : gns.K_line ⟨ψ 1 σ • gns.Ω_line, gns.Dom_line.smul_mem _ gns.hΩ_dom⟩ = 0 := by
      have heq : (⟨ψ 1 σ • gns.Ω_line, gns.Dom_line.smul_mem _ gns.hΩ_dom⟩ : gns.Dom_line) =
          ψ 1 σ • ⟨gns.Ω_line, gns.hΩ_dom⟩ := rfl
      rw [heq, map_smul, gns.hK_vac, smul_zero]
    rw [hK0, zero_add]
    have hsum : (∑ τ : Fin n → Fin spec.d,
        (ringHamiltonian spec n (Nat.lt_of_lt_of_le Nat.zero_lt_one hn1) g -
          (ringGroundEnergy spec n hn1 g : ℂ) • 1) σ τ • (ψ 1 τ • gns.Ω_line)) =
        (((ringHamiltonian spec n (Nat.lt_of_lt_of_le Nat.zero_lt_one hn1) g -
          (ringGroundEnergy spec n hn1 g : ℂ) • 1) *ᵥ ψ 1) σ) • gns.Ω_line := by
      simp only [Matrix.mulVec, dotProduct, smul_smul, ← Finset.sum_smul]
    rw [hsum, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hψ1,
      Complex.ofReal_add, add_smul, add_sub_cancel_left, Pi.smul_apply, smul_eq_mul, smul_smul]
  have hgen : ∀ u : ringInsertDomSubmodule spec ω gns n,
      B_op ⟨π_fwd Xe u.1, ringInsertFwdRep_mem_dom spec ω gns m n hoff Xe u.1 u.2⟩ =
        π_fwd Xe (ringInsertAOp spec ω gns n hn1 g u) + π_fwd Z u.1 := by
    intro u
    have hcomm := ringInsertAOp_comm_fwdRep spec ω gns m n hrm hn1 hn g X' u
    have hsub_eq :
        (⟨π_fwd Xe u.1, ringInsertFwdRep_mem_dom spec ω gns m n hoff Xe u.1 u.2⟩ :
          ringInsertDomSubmodule spec ω gns n) =
        ⟨ringInsertFwdRep spec ω gns m n hoff (embedTwoWindow (le_refl m) X') u.1,
          ringInsertFwdRep_mem_dom spec ω gns m n hoff _ u.1 u.2⟩ := by
      apply Subtype.ext; rw [← hX']
    have hD : ringInsertDOp spec ω gns m n hrm hoff (π_fwd Xe u.1) =
        π_fwd (twoWindowCrossDiff spec.d spec.r m spec.hr (le_of_lt hrm) spec.p * Xe) u.1 := by
      unfold ringInsertDOp
      exact (ringInsertFwdRep_mul spec ω gns m n hoff _ Xe u.1).symm
    have hZ : π_fwd Z u.1 =
        π_fwd (twoWindowSumHam spec.d spec.r m spec.hr (le_of_lt hrm) spec.p * Xe -
               Xe * twoWindowSumHam spec.d spec.r m spec.hr (le_of_lt hrm) spec.p) u.1 +
        π_fwd (twoWindowCrossDiff spec.d spec.r m spec.hr (le_of_lt hrm) spec.p * Xe) u.1 := by
      unfold Z twoWindowZ
      rw [map_add, LinearMap.add_apply]
    dsimp only [B_op, ringInsertBOp]
    rw [LinearMap.add_apply, LinearMap.comp_apply, Submodule.coe_subtype, hsub_eq, hZ, ← hD]
    have hcomm' : ringInsertAOp spec ω gns n hn1 g
        ⟨ringInsertFwdRep spec ω gns m n hoff (embedTwoWindow (le_refl m) X') u.1,
          ringInsertFwdRep_mem_dom spec ω gns m n hoff _ u.1 u.2⟩ =
        π_fwd Xe (ringInsertAOp spec ω gns n hn1 g u) +
        π_fwd (twoWindowSumHam spec.d spec.r m spec.hr (le_of_lt hrm) spec.p * Xe -
               Xe * twoWindowSumHam spec.d spec.r m spec.hr (le_of_lt hrm) spec.p) u.1 := by
      have hcomm2 : ringInsertAOp spec ω gns n hn1 g
          ⟨ringInsertFwdRep spec ω gns m n hoff (embedTwoWindow (le_refl m) X') u.1,
            ringInsertFwdRep_mem_dom spec ω gns m n hoff _ u.1 u.2⟩ -
          π_fwd Xe (ringInsertAOp spec ω gns n hn1 g u) =
          π_fwd (twoWindowSumHam spec.d spec.r m spec.hr (le_of_lt hrm) spec.p * Xe -
                 Xe * twoWindowSumHam spec.d spec.r m spec.hr (le_of_lt hrm) spec.p) u.1 := by
        simpa only [← hX'] using hcomm
      exact eq_add_of_sub_eq' hcomm2
    rw [hcomm']
    have hD2 : ringInsertDOp spec ω gns m n hrm hoff
        (ringInsertFwdRep spec ω gns m n hoff (embedTwoWindow (le_refl m) X') u.1) =
        ringInsertDOp spec ω gns m n hrm hoff (π_fwd Xe u.1) := by rw [← hX']
    rw [hD2]; abel
  constructor
  · have h0 := hgen ⟨J₀ 0, ringInsertJ0_mem_dom spec ω gns n ψ 0⟩
    rw [hA0, map_zero, zero_add] at h0; exact h0
  · have h1 := hgen ⟨J₀ 1, ringInsertJ0_mem_dom spec ω gns n ψ 1⟩
    rw [hA1, map_smul] at h1; exact h1

/-! ### Part 4: Full 8/8 Reconnection Assembly from ONE Single Physical Insertion at `m(n) = √n / 4 - 1` -/

/-- Canonical increasing window radius `m(n) = ⌊√n⌋ / 4 - 1` (satisfies `16 * (m(n) + 1)^2 ≤ n`
and `m(n) → ∞`, choosing ONE physical `RingInsertionEquiv` per `(n, g)` BEFORE any tolerance/test!). -/
def mOfN (n : ℕ) : ℕ := Nat.sqrt n / 4 - 1

private theorem mOfN_spec (r n : ℕ) (hn : 16 * (r + 2) ^ 2 ≤ n) :
    r < mOfN n ∧ 16 * (mOfN n + 1) ^ 2 ≤ n := by
  have hsq_ge : 4 * (r + 2) ≤ Nat.sqrt n := by
    rw [Nat.le_sqrt]
    have h1 : (4 * (r + 2)) * (4 * (r + 2)) = 16 * (r + 2) ^ 2 := by ring
    omega
  have hdiv_ge : r + 2 ≤ Nat.sqrt n / 4 := by omega
  have hr_lt : r < mOfN n := by unfold mOfN; omega
  have hmul : 4 * (mOfN n + 1) ≤ Nat.sqrt n := by unfold mOfN; omega
  have hsq_le : (4 * (mOfN n + 1)) * (4 * (mOfN n + 1)) ≤ Nat.sqrt n * Nat.sqrt n :=
    Nat.mul_le_mul hmul hmul
  have hle_n : Nat.sqrt n * Nat.sqrt n ≤ n := Nat.sqrt_le n
  have h16 : 16 * (mOfN n + 1) ^ 2 = (4 * (mOfN n + 1)) * (4 * (mOfN n + 1)) := by ring
  exact ⟨hr_lt, by omega⟩

private theorem mOfN_ge_of_sq {m₂ n : ℕ} (hn : 16 * (m₂ + 1) ^ 2 ≤ n) :
    m₂ ≤ mOfN n := by
  have hsq_ge : 4 * (m₂ + 1) ≤ Nat.sqrt n := by
    rw [Nat.le_sqrt]
    have h1 : (4 * (m₂ + 1)) * (4 * (m₂ + 1)) = 16 * (m₂ + 1) ^ 2 := by ring
    omega
  unfold mOfN; omega

private theorem stateTensorChoi_subwindow_eq (spec : SpinChainSpec) (ω : InfiniteLineState spec.d)
    {k m₂ m n : ℕ} (hrm₂ : spec.r < m₂) (hkm₂ : k ≤ m₂) (hm : m₂ ≤ m)
    (hN : 0 + (m + (2 * m + 1) + m) ≤ n)
    (X : TwoCopyObs spec.d (2 * k + 1)) (ψ : Fin 2 → (Fin n → Fin spec.d) → ℂ) :
    let δ := 2 * (m - m₂)
    let Xe_m := embedTwoWindow (le_trans hkm₂ hm) X
    let Z_m := twoWindowZ spec.d spec.r k m spec.hr (le_trans (le_of_lt hrm₂) hm) (le_trans hkm₂ hm) spec.p X
    let Xe₂ := embedTwoWindow hkm₂ X
    let Z₂ := twoWindowZ spec.d spec.r k m₂ spec.hr (le_of_lt hrm₂) hkm₂ spec.p X
    let α_m := stateDensityMatrix ω (-(2 * (m : ℤ))) (m + (2 * m + 1) + m)
    let α₂ := stateDensityMatrix ω (-(2 * (m₂ : ℤ))) (m₂ + (2 * m₂ + 1) + m₂)
    stateTensorChoi α_m (twoVecCompressionChoi 0 hN ψ) (Xe_mᴴ * Xe_m) =
      stateTensorChoi α₂ (twoVecCompressionChoi δ (by omega) ψ) (Xe₂ᴴ * Xe₂) ∧
    stateTensorChoi α_m (twoVecCompressionChoi 0 hN ψ) (Z_mᴴ * Z_m) =
      stateTensorChoi α₂ (twoVecCompressionChoi δ (by omega) ψ) (Z₂ᴴ * Z₂) := by
  intro δ Xe_m Z_m Xe₂ Z₂ α_m α₂
  have hα_rest : restrictSubinterval δ (subwindow_bound hm) α_m = α₂ := by
    dsimp only [α_m, α₂, δ]
    rw [restrictSubinterval_stateDensityMatrix]
    have hidx : -(2 * (m : ℤ)) + ((2 * (m - m₂) : ℕ) : ℤ) = -(2 * (m₂ : ℤ)) := by omega
    rw [hidx]
  have hC_rest : restrictChoi δ (subwindow_bound hm) (twoVecCompressionChoi 0 hN ψ) =
      twoVecCompressionChoi δ (by omega) ψ :=
    restrictChoi_twoVecCompressionChoi δ (subwindow_bound hm) hN ψ
  constructor
  · have hmul : Xe_mᴴ * Xe_m = embedTwoCopySub δ (subwindow_bound hm) (Xe₂ᴴ * Xe₂) := by
      dsimp only [Xe_m, Xe₂]
      rw [embedTwoWindow_subwindow_eq hkm₂ hm X, embedTwoCopySub_conjTranspose, embedTwoCopySub_mul]
    rw [hmul, stateTensorChoi_embedTwoCopySub, hα_rest, hC_rest]
  · have hmul : Z_mᴴ * Z_m = embedTwoCopySub δ (subwindow_bound hm) (Z₂ᴴ * Z₂) := by
      dsimp only [Z_m, Z₂]
      rw [twoWindowZ_subwindow_eq spec.hr hrm₂ hkm₂ hm spec.p X,
        embedTwoCopySub_conjTranspose, embedTwoCopySub_mul]
    rw [hmul, stateTensorChoi_embedTwoCopySub, hα_rest, hC_rest]

private theorem reconnection_hb_lo (spec : SpinChainSpec)
    (ω : InfiniteLineState spec.d) (hω : IsGroundState spec ω) (huniq : HasUniqueGroundState spec)
    (hpure : IsPureLineState ω) (data : TwoCopySwapCoreData spec ω)
    (gns : SingleLineGNSDomain spec ω)
    (eqvOf : ∀ (n : ℕ) (hn1 : 1 ≤ n) (hbig : 16 * (spec.r + 2) ^ 2 ≤ n) (g : OnSiteSymmetry spec),
      RingInsertionEquiv spec ω gns (mOfN n) n (mOfN_spec spec.r n hbig).1 hn1 (mOfN_spec spec.r n hbig).2 g)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ N₀, ∀ n (hn : 1 ≤ n), N₀ ≤ n → ∀ g : OnSiteSymmetry spec,
      -ε ≤ if hbig : 16 * (spec.r + 2) ^ 2 ≤ n then (eqvOf n hn hbig g).b else 0 := by
  obtain ⟨l, k, m₂, hrm₂, hkm₂, X, _, heta_b, _⟩ :=
    uniform_sewing_bounds_of_twoCopy_swap_core spec ω hω huniq hpure data
      1 (1 / 2) 2 (ε / 2) zero_lt_one (by norm_num) (by norm_num) (by norm_num) (half_pos hε)
  refine ⟨max (16 * (spec.r + 2) ^ 2) (16 * (m₂ + 1) ^ 2), fun n hn1 hNn g => ?_⟩
  have hbig : 16 * (spec.r + 2) ^ 2 ≤ n := le_trans (le_max_left _ _) hNn
  have hm₂_le : m₂ ≤ mOfN n := mOfN_ge_of_sq (le_trans (le_max_right _ _) hNn)
  set m := mOfN n
  have hrm : spec.r < m := (mOfN_spec spec.r n hbig).1
  have hmn : 16 * (m + 1) ^ 2 ≤ n := (mOfN_spec spec.r n hbig).2
  let eqv := eqvOf n hn1 hbig g
  rw [dite_eq_left hbig]
  obtain ⟨hΦ_dom, hη_adm, hη_eval, hrev_eq, _⟩ :=
    ringInsertion_derived_properties spec ω hω gns m k n hrm (le_trans hkm₂ hm₂_le) hn1 hmn g X eqv
  let len := m + (2 * m + 1) + m
  let hoff : 0 + len ≤ n := by dsimp only [len]; nlinarith
  let Φ_B : RingInsertAmbient gns.H_line spec.d n := eqv.U.symm gns.Ω_line
  let π_rev := ringInsertRevRep spec ω gns m n hoff
  let η_rev := repTwoCopyDensityMatrix Φ_B π_rev
  have hη_rest := restrictTwoCopy_admissibleEta spec.hr (le_of_lt hrm₂) hm₂_le spec.p η_rev hη_adm
  obtain ⟨hlo, _, hZ⟩ := heta_b _ hη_rest
  rw [twoCopyEval_restrictTwoCopy, embedTwoCopySub_mul, ← embedTwoCopySub_conjTranspose,
    ← embedTwoWindow_subwindow_eq hkm₂ hm₂_le X] at hlo
  rw [twoCopyEval_restrictTwoCopy, embedTwoCopySub_mul, ← embedTwoCopySub_conjTranspose,
    ← twoWindowZ_subwindow_eq spec.hr hrm₂ hkm₂ hm₂_le spec.p X] at hZ
  have hrev_dom := ringInsertRevRep_mem_dom spec ω gns m n hoff (embedTwoWindow (le_trans hkm₂ hm₂_le) X) Φ_B hΦ_dom
  have hbound := reverse_shift_lower_bound_of_admissibleEta η_rev Φ_B π_rev
    (ringInsertRevRep_mul spec ω gns m n hoff)
    (ringInsertRevRep_adj spec ω gns m n hoff)
    hη_eval (embedTwoWindow (le_trans hkm₂ hm₂_le) X)
    (twoWindowZ spec.d spec.r k m spec.hr (le_of_lt hrm) (le_trans hkm₂ hm₂_le) spec.p X)
    (by norm_num) (half_pos hε) hlo hZ (ringInsertDomSubmodule spec ω gns n)
    (ringInsertAOp spec ω gns n hn1 g) (ringInsertAOp_nonneg spec ω gns n hn1 g) hrev_dom hrev_eq
  have heq : -(ε / 2) / (1 / 2 : ℝ) = -ε := by ring
  linarith

private theorem reconnection_hb_hi (spec : SpinChainSpec)
    (ω : InfiniteLineState spec.d) (hω : IsGroundState spec ω) (huniq : HasUniqueGroundState spec)
    (hgap_pos : 0 < bulkGap spec ω) (hpure : IsPureLineState ω) (data : TwoCopySwapCoreData spec ω)
    (gns : SingleLineGNSDomain spec ω)
    (eqvOf : ∀ (n : ℕ) (hn1 : 1 ≤ n) (hbig : 16 * (spec.r + 2) ^ 2 ≤ n) (g : OnSiteSymmetry spec),
      RingInsertionEquiv spec ω gns (mOfN n) n (mOfN_spec spec.r n hbig).1 hn1 (mOfN_spec spec.r n hbig).2 g)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ N₀, ∀ n (hn : 1 ≤ n), N₀ ≤ n → ∀ g : OnSiteSymmetry spec,
      (if hbig : 16 * (spec.r + 2) ^ 2 ≤ n then (eqvOf n hn hbig g).b else 0) ≤ ε := by
  obtain ⟨N_up, hN_up⟩ := ringGap_upper_unconditional spec ω hω huniq (bulkGap spec ω + 1)
    (by linarith) (by linarith)
  obtain ⟨l, k, m₂, hrm₂, hkm₂, X, hl_ge, _, hnu_b⟩ :=
    uniform_sewing_bounds_of_twoCopy_swap_core spec ω hω huniq hpure data
      (bulkGap spec ω + 1) (1 / 2) 2 (ε / 2) (by linarith) (by norm_num) (by norm_num) (by norm_num) (half_pos hε)
  refine ⟨max N_up (max (16 * (spec.r + 2) ^ 2) (16 * (m₂ + 1) ^ 2)), fun n hn1 hNn g => ?_⟩
  have hn_up : N_up ≤ n := le_trans (le_max_left _ _) hNn
  have hbig : 16 * (spec.r + 2) ^ 2 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hNn
  have hm₂_sq : 16 * (m₂ + 1) ^ 2 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hNn
  have hm₂_le : m₂ ≤ mOfN n := mOfN_ge_of_sq hm₂_sq
  set m := mOfN n
  have hrm : spec.r < m := (mOfN_spec spec.r n hbig).1
  have hmn : 16 * (m + 1) ^ 2 ≤ n := (mOfN_spec spec.r n hbig).2
  let eqv := eqvOf n hn1 hbig g
  rw [dite_eq_left hbig]
  have hgap_le_l : ringGap spec n hn1 g ≤ (l : ℝ) :=
    le_trans (le_of_lt (hN_up n hn1 hn_up g)) hl_ge
  obtain ⟨ψ, lamT, hortho, hψ0, hψ1, hψT, hlam1, hadm0⟩ :=
    ring_two_eigenvector_admissible_witness spec m₂ (le_of_lt hrm₂) n hn1 hm₂_sq g (l : ℝ) hgap_le_l
  let len := m + (2 * m + 1) + m
  have hlen_le_n : 0 + len ≤ n := by dsimp only [len]; nlinarith
  let δ := 2 * (m - m₂)
  have hδ_le_n : δ + (m₂ + (2 * m₂ + 1) + m₂) ≤ n := by
    have hsub := subwindow_bound hm₂_le; dsimp only [δ]; dsimp only [len] at hlen_le_n; omega
  have hadm_sh := twoVecCompressionChoi_shift_admissible spec m₂ n δ (le_of_lt hrm₂) hn1
    (by nlinarith) hδ_le_n g (l : ℝ) ψ lamT hortho hψT hlam1 hadm0
  obtain ⟨hXX_lo, _, hZZ_up⟩ := hnu_b _ hadm_sh
  obtain ⟨hE1, hE2⟩ := stateTensorChoi_subwindow_eq spec ω hrm₂ hkm₂ hm₂_le hlen_le_n X ψ
  rw [← hE1] at hXX_lo
  rw [← hE2] at hZZ_up
  let Xe := embedTwoWindow (le_trans hkm₂ hm₂_le) X
  let Z := twoWindowZ spec.d spec.r k m spec.hr (le_of_lt hrm) (le_trans hkm₂ hm₂_le) spec.p X
  let π_fwd := ringInsertFwdRep spec ω gns m n hlen_le_n
  let J₀ := ringInsertJ0 spec ω gns n ψ
  let B_op := ringInsertBOp spec ω gns m n hrm hn1 hlen_le_n g
  let v0 := π_fwd Xe (J₀ 0)
  have hdom0 := ringInsertFwdRep_mem_dom spec ω gns m n hlen_le_n Xe (J₀ 0) (ringInsertJ0_mem_dom spec ω gns n ψ 0)
  have hB0 : B_op ⟨v0, hdom0⟩ = π_fwd Z (J₀ 0) :=
    (ringInsertBOp_forward_eqs spec ω gns m k n hrm (le_trans hkm₂ hm₂_le) hn1 hmn g X ψ hψ0 hψ1).1
  let e0 : Fin 2 → ℂ := Pi.single 0 1
  have he0_ne : e0 ≠ 0 := fun h => by have := congrFun h 0; simp [e0] at this
  have he0_1 : star e0 ⬝ᵥ e0 = 1 := by simp [e0, dotProduct, Pi.single_apply]
  have hnorm_v0_sq : ‖v0‖ ^ 2 = (stateTensorChoi (stateDensityMatrix ω (-(2 * (m : ℤ))) len)
      (twoVecCompressionChoi 0 hlen_le_n ψ) (Xeᴴ * Xe) 0 0).re := by
    have h := (norm_sq_rep_col_eq 0 hlen_le_n (stateDensityMatrix ω (-(2 * (m : ℤ))) len) ψ J₀ π_fwd
      (ringInsertFwdRep_mul spec ω gns m n hlen_le_n) (ringInsertFwdRep_adj spec ω gns m n hlen_le_n)
      (ringInsertJ0_inner_tensor spec ω gns m n hlen_le_n ψ) Xe).1 e0
    have hsum : (∑ j : Fin 2, e0 j • π_fwd Xe (J₀ j)) = v0 := by simp [e0, Pi.single_apply, v0]
    have hdot : star e0 ⬝ᵥ (stateTensorChoi (stateDensityMatrix ω (-(2 * (m : ℤ))) len)
        (twoVecCompressionChoi 0 hlen_le_n ψ) (Xeᴴ * Xe) *ᵥ e0) =
        stateTensorChoi (stateDensityMatrix ω (-(2 * (m : ℤ))) len)
          (twoVecCompressionChoi 0 hlen_le_n ψ) (Xeᴴ * Xe) 0 0 := by
      simp [e0, dotProduct, Matrix.mulVec, Pi.single_apply]
    rw [hsum, hdot] at h; exact h
  have hnorm_Z0_sq : ‖π_fwd Z (J₀ 0)‖ ^ 2 = (stateTensorChoi (stateDensityMatrix ω (-(2 * (m : ℤ))) len)
      (twoVecCompressionChoi 0 hlen_le_n ψ) (Zᴴ * Z) 0 0).re := by
    have h := (norm_sq_rep_col_eq 0 hlen_le_n (stateDensityMatrix ω (-(2 * (m : ℤ))) len) ψ J₀ π_fwd
      (ringInsertFwdRep_mul spec ω gns m n hlen_le_n) (ringInsertFwdRep_adj spec ω gns m n hlen_le_n)
      (ringInsertJ0_inner_tensor spec ω gns m n hlen_le_n ψ) Z).1 e0
    have hsum : (∑ j : Fin 2, e0 j • π_fwd Z (J₀ j)) = π_fwd Z (J₀ 0) := by simp [e0, Pi.single_apply]
    have hdot : star e0 ⬝ᵥ (stateTensorChoi (stateDensityMatrix ω (-(2 * (m : ℤ))) len)
        (twoVecCompressionChoi 0 hlen_le_n ψ) (Zᴴ * Z) *ᵥ e0) =
        stateTensorChoi (stateDensityMatrix ω (-(2 * (m : ℤ))) len)
          (twoVecCompressionChoi 0 hlen_le_n ψ) (Zᴴ * Z) 0 0 := by
      simp [e0, dotProduct, Matrix.mulVec, Pi.single_apply]
    rw [hsum, hdot] at h; exact h
  have hv0_ge : (1 / 2 : ℝ) ≤ ‖v0‖ := by
    have hpos := (Matrix.posDef_iff_dotProduct_mulVec.mp hXX_lo).2 he0_ne
    rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_smul, he0_1, smul_eq_mul, mul_one, Complex.lt_def] at hpos
    have hdot : star e0 ⬝ᵥ (stateTensorChoi (stateDensityMatrix ω (-(2 * (m : ℤ))) len)
        (twoVecCompressionChoi 0 hlen_le_n ψ) (Xeᴴ * Xe) *ᵥ e0) =
        stateTensorChoi (stateDensityMatrix ω (-(2 * (m : ℤ))) len)
          (twoVecCompressionChoi 0 hlen_le_n ψ) (Xeᴴ * Xe) 0 0 := by
      simp [e0, dotProduct, Matrix.mulVec, Pi.single_apply]
    rw [hdot] at hpos
    simp only [Complex.zero_re, Complex.sub_re, Complex.ofReal_re] at hpos
    have hsq : (1 / 2 : ℝ) ^ 2 ≤ ‖v0‖ ^ 2 := by rw [hnorm_v0_sq]; linarith
    exact le_of_sq_le_sq hsq (norm_nonneg _)
  have hBv0_le : ‖B_op ⟨v0, hdom0⟩‖ ≤ ε / 2 := by
    rw [hB0]
    have hpos := (Matrix.posDef_iff_dotProduct_mulVec.mp hZZ_up).2 he0_ne
    rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_smul, he0_1, smul_eq_mul, mul_one, Complex.lt_def] at hpos
    have hdot : star e0 ⬝ᵥ (stateTensorChoi (stateDensityMatrix ω (-(2 * (m : ℤ))) len)
        (twoVecCompressionChoi 0 hlen_le_n ψ) (Zᴴ * Z) *ᵥ e0) =
        stateTensorChoi (stateDensityMatrix ω (-(2 * (m : ℤ))) len)
          (twoVecCompressionChoi 0 hlen_le_n ψ) (Zᴴ * Z) 0 0 := by
      simp [e0, dotProduct, Matrix.mulVec, Pi.single_apply]
    rw [hdot] at hpos
    simp only [Complex.zero_re, Complex.sub_re, Complex.ofReal_re] at hpos
    have hsq : ‖π_fwd Z (J₀ 0)‖ ^ 2 ≤ (ε / 2) ^ 2 := by rw [hnorm_Z0_sq]; linarith
    exact le_of_sq_le_sq hsq (le_of_lt (half_pos hε))
  have hB_ge : eqv.b * ‖v0‖ ^ 2 ≤ (@inner ℂ _ _ v0 (B_op ⟨v0, hdom0⟩)).re := by
    have hiso : @inner ℂ _ _ v0 (B_op ⟨v0, hdom0⟩) =
        inner ℂ (eqv.U v0) (eqv.U (B_op ⟨v0, hdom0⟩)) := (eqv.U.inner_map_map _ _).symm
    rw [hiso, eqv.hU_gen ⟨v0, hdom0⟩, inner_add_right, inner_smul_right,
      inner_self_eq_norm_sq_to_K, Complex.add_re, eqv.U.norm_map]
    simp only [Complex.coe_algebraMap, ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
    linarith [gns.hK_nonneg ⟨eqv.U v0, (eqv.hU_dom v0).mp hdom0⟩]
  have hbound := forward_shift_upper_bound (by norm_num : (0 : ℝ) < 1 / 2) hv0_ge hB_ge hBv0_le
  have heq : (ε / 2) / (1 / 2 : ℝ) = ε := by ring
  linarith

private theorem reconnection_hgap_lo (spec : SpinChainSpec)
    (ω : InfiniteLineState spec.d) (hω : IsGroundState spec ω) (huniq : HasUniqueGroundState spec)
    (hgap_pos : 0 < bulkGap spec ω) (hpure : IsPureLineState ω) (data : TwoCopySwapCoreData spec ω)
    (gns : SingleLineGNSDomain spec ω)
    (eqvOf : ∀ (n : ℕ) (hn1 : 1 ≤ n) (hbig : 16 * (spec.r + 2) ^ 2 ≤ n) (g : OnSiteSymmetry spec),
      RingInsertionEquiv spec ω gns (mOfN n) n (mOfN_spec spec.r n hbig).1 hn1 (mOfN_spec spec.r n hbig).2 g)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ N₀, ∀ n (hn : 1 ≤ n), N₀ ≤ n → ∀ g : OnSiteSymmetry spec,
      (if hbig : 16 * (spec.r + 2) ^ 2 ≤ n then (eqvOf n hn hbig g).b else 0) + bulkGap spec ω ≤
        ringGap spec n hn g + ε := by
  let M : ℝ := bulkGap spec ω + 2
  have hM_pos : 0 < M := by dsimp only [M]; linarith
  let δt : ℝ := min (1 / 2) (ε / (6 * M))
  have hδt_pos : 0 < δt := lt_min (by norm_num) (div_pos hε (by positivity))
  let a : ℝ := 1 - δt
  let c : ℝ := 1 + δt
  let e : ℝ := ε / 6
  have ha_pos : 0 < a := by dsimp only [a, δt]; linarith [min_le_left (1 / 2 : ℝ) (ε / (6 * M))]
  have ha_lt1 : a < 1 := by dsimp only [a]; linarith
  have hc_gt1 : 1 < c := by dsimp only [c]; linarith
  have he_pos : 0 < e := by dsimp only [e]; linarith
  obtain ⟨N₁, hN₁⟩ := reconnection_hb_lo spec ω hω huniq hpure data gns eqvOf (bulkGap spec ω / 2) (half_pos hgap_pos)
  obtain ⟨N₂, hN₂⟩ := reconnection_hb_hi spec ω hω huniq hgap_pos hpure data gns eqvOf 1 zero_lt_one
  obtain ⟨N₃, hN₃⟩ := ringGap_upper_unconditional spec ω hω huniq (bulkGap spec ω + 1)
    (by linarith) (by linarith)
  obtain ⟨l, k, m₂, hrm₂, hkm₂, X, hl_ge, _, hnu_b⟩ :=
    uniform_sewing_bounds_of_twoCopy_swap_core spec ω hω huniq hpure data
      (bulkGap spec ω + 1) a c e (by linarith) ha_pos ha_lt1 hc_gt1 he_pos
  let N₀ := max (max N₁ N₂) (max N₃ (max (16 * (spec.r + 2) ^ 2) (16 * (m₂ + 1) ^ 2)))
  refine ⟨N₀, fun n hn1 hNn g => ?_⟩
  have hn1' : N₁ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hNn
  have hn2' : N₂ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hNn
  have hn3' : N₃ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hNn
  have hbig : 16 * (spec.r + 2) ^ 2 ≤ n :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hNn
  have hm₂_sq : 16 * (m₂ + 1) ^ 2 ≤ n :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hNn
  have hm₂_le : m₂ ≤ mOfN n := mOfN_ge_of_sq hm₂_sq
  set m := mOfN n
  have hrm : spec.r < m := (mOfN_spec spec.r n hbig).1
  have hmn : 16 * (m + 1) ^ 2 ≤ n := (mOfN_spec spec.r n hbig).2
  let eqv := eqvOf n hn1 hbig g
  have hb_ge := hN₁ n hn1 hn1' g
  have hb_le := hN₂ n hn1 hn2' g
  have hγ_lt := hN₃ n hn1 hn3' g
  rw [dite_eq_left hbig] at hb_ge hb_le ⊢
  have hgap_le_l : ringGap spec n hn1 g ≤ (l : ℝ) := le_trans (le_of_lt hγ_lt) hl_ge
  obtain ⟨ψ, lamT, hortho, hψ0, hψ1, hψT, hlam1, hadm0⟩ :=
    ring_two_eigenvector_admissible_witness spec m₂ (le_of_lt hrm₂) n hn1 hm₂_sq g (l : ℝ) hgap_le_l
  let len := m + (2 * m + 1) + m
  have hlen_le_n : 0 + len ≤ n := by dsimp only [len]; nlinarith
  let δ := 2 * (m - m₂)
  have hδ_le_n : δ + (m₂ + (2 * m₂ + 1) + m₂) ≤ n := by
    have hsub := subwindow_bound hm₂_le; dsimp only [δ]; dsimp only [len] at hlen_le_n; omega
  have hadm_sh := twoVecCompressionChoi_shift_admissible spec m₂ n δ (le_of_lt hrm₂) hn1
    (by nlinarith) hδ_le_n g (l : ℝ) ψ lamT hortho hψT hlam1 hadm0
  obtain ⟨hXX_lo, hXX_up, hZZ_up⟩ := hnu_b _ hadm_sh
  obtain ⟨hE1, hE2⟩ := stateTensorChoi_subwindow_eq spec ω hrm₂ hkm₂ hm₂_le hlen_le_n X ψ
  rw [← hE1] at hXX_lo hXX_up
  rw [← hE2] at hZZ_up
  let Φ_B : RingInsertAmbient gns.H_line spec.d n := eqv.U.symm gns.Ω_line
  let π_fwd := ringInsertFwdRep spec ω gns m n hlen_le_n
  let J₀ := ringInsertJ0 spec ω gns n ψ
  let Dom_AB := ringInsertDomSubmodule spec ω gns n
  let B_op := ringInsertBOp spec ω gns m n hrm hn1 hlen_le_n g
  let Xe := embedTwoWindow (le_trans hkm₂ hm₂_le) X
  let Z := twoWindowZ spec.d spec.r k m spec.hr (le_of_lt hrm) (le_trans hkm₂ hm₂_le) spec.p X
  obtain ⟨_, _, _, _, horth_gap⟩ :=
    ringInsertion_derived_properties spec ω hω gns m k n hrm (le_trans hkm₂ hm₂_le) hn1 hmn g X eqv
  obtain ⟨hB0, hB1⟩ :=
    ringInsertBOp_forward_eqs spec ω gns m k n hrm (le_trans hkm₂ hm₂_le) hn1 hmn g X ψ hψ0 hψ1
  obtain ⟨v, hv_unit, hv_orth⟩ := exists_unit_vec_orth_in_C2 Φ_B (fun j => π_fwd Xe (J₀ j))
  have hdom0 := ringInsertFwdRep_mem_dom spec ω gns m n hlen_le_n Xe (J₀ 0) (ringInsertJ0_mem_dom spec ω gns n ψ 0)
  have hdom1 := ringInsertFwdRep_mem_dom spec ω gns m n hlen_le_n Xe (J₀ 1) (ringInsertJ0_mem_dom spec ω gns n ψ 1)
  have hγ_nn : 0 ≤ ringGap spec n hn1 g := ringGap_nonneg spec n hn1 g
  obtain ⟨hWv_dom, ha_lt_Wv, hBWv_lt⟩ :=
    forward_norm_BWv_bounds_of_hilbert_intertwining 0 hlen_le_n
      (stateDensityMatrix ω (-(2 * (m : ℤ))) len) ψ
      J₀ π_fwd
      (ringInsertFwdRep_mul spec ω gns m n hlen_le_n)
      (ringInsertFwdRep_adj spec ω gns m n hlen_le_n)
      (ringInsertJ0_inner_tensor spec ω gns m n hlen_le_n ψ)
      Xe Z ha_pos (by linarith) he_pos hγ_nn
      hXX_lo hXX_up hZZ_up Dom_AB B_op hdom0 hdom1 hB0 hB1 hv_unit
  have hbg_nn : 0 ≤ eqv.b + bulkGap spec ω := by linarith
  have hlb : (eqv.b + bulkGap spec ω) * a ≤ ‖B_op ⟨∑ j : Fin 2, v j • π_fwd Xe (J₀ j), hWv_dom⟩‖ :=
    le_trans (mul_le_mul_of_nonneg_left (le_of_lt ha_lt_Wv) hbg_nn)
      (horth_gap ⟨_, hWv_dom⟩ hv_orth hbg_nn)
  have htr : (eqv.b + bulkGap spec ω) * a < c * ringGap spec n hn1 g + e := lt_of_le_of_lt hlb hBWv_lt
  have hδt_le_eps : δt ≤ ε / (6 * M) := min_le_right _ _
  have hδtM : δt * M ≤ ε / 6 := by
    have h1 := mul_le_mul_of_nonneg_right hδt_le_eps (le_of_lt hM_pos)
    have heq : ε / (6 * M) * M = ε / 6 := by field_simp [ne_of_gt hM_pos]
    linarith
  have h1 : δt * (eqv.b + bulkGap spec ω) ≤ δt * M :=
    mul_le_mul_of_nonneg_left (by dsimp only [M]; linarith) (le_of_lt hδt_pos)
  have h2 : δt * ringGap spec n hn1 g ≤ δt * M :=
    mul_le_mul_of_nonneg_left (by dsimp only [M]; linarith) (le_of_lt hδt_pos)
  dsimp only [a, c, e] at htr
  nlinarith

private theorem reconnection_hfwd_spec (spec : SpinChainSpec)
    (ω : InfiniteLineState spec.d) (hω : IsGroundState spec ω) (huniq : HasUniqueGroundState spec)
    (hgap_pos : 0 < bulkGap spec ω) (hpure : IsPureLineState ω) (data : TwoCopySwapCoreData spec ω)
    (gns : SingleLineGNSDomain spec ω)
    (hK_spec_dist : ∀ (lam : ℝ) (u : gns.Dom_line),
      Metric.infDist lam (gnsSpectrum spec ω) * ‖(u : gns.H_line)‖ ≤
        ‖gns.K_line u - (lam : ℂ) • (u : gns.H_line)‖)
    (eqvOf : ∀ (n : ℕ) (hn1 : 1 ≤ n) (hbig : 16 * (spec.r + 2) ^ 2 ≤ n) (g : OnSiteSymmetry spec),
      RingInsertionEquiv spec ω gns (mOfN n) n (mOfN_spec spec.r n hbig).1 hn1 (mOfN_spec spec.r n hbig).2 g)
    (R : ℝ) (hR : 0 < R) (ε : ℝ) (hε : 0 < ε) :
    ∃ N₀, ∀ n (hn : 1 ≤ n), N₀ ≤ n → ∀ g : OnSiteSymmetry spec,
      ∀ lam ∈ ringShiftedSpectrum spec n hn g, lam ≤ R →
        Metric.infDist lam (gnsSpectrum spec ω) < ε := by
  obtain ⟨N₁, hN₁⟩ := reconnection_hb_lo spec ω hω huniq hpure data gns eqvOf (ε / 3) (by linarith)
  obtain ⟨N₂, hN₂⟩ := reconnection_hb_hi spec ω hω huniq hgap_pos hpure data gns eqvOf (ε / 3) (by linarith)
  obtain ⟨l, k, m₂, hrm₂, hkm₂, X, hl_ge, _, hnu_b⟩ :=
    uniform_sewing_bounds_of_twoCopy_swap_core spec ω hω huniq hpure data
      R (1 / 2) 2 (ε / 6) hR (by norm_num) (by norm_num) (by norm_num) (by linarith)
  let N₀ := max (max N₁ N₂) (max (16 * (spec.r + 2) ^ 2) (16 * (m₂ + 1) ^ 2))
  refine ⟨N₀, fun n hn1 hNn g lam hlam hlamR => ?_⟩
  have hlam_nn : 0 ≤ lam := by
    rcases hlam with ⟨k1, rfl⟩
    have hH := ringHamiltonian_isHermitian spec n (Nat.lt_of_lt_of_le Nat.zero_lt_one hn1) g
    have hle : k1 ≤ ⟨Fintype.card (Fin n → Fin spec.d) - 1, by
        have := two_le_card_ringConfig spec n hn1; omega⟩ := by
      change k1.val ≤ Fintype.card (Fin n → Fin spec.d) - 1; omega
    have hge := hH.eigenvalues₀_antitone hle
    dsimp only [ringGroundEnergy]; linarith
  by_cases hlam0 : lam = 0
  · subst hlam0
    have h0mem : (0 : ℝ) ∈ gnsSpectrum spec ω :=
      (gnsSpectrum_properties_unconditional spec ω hω).1
    rw [Metric.infDist_zero_of_mem h0mem]; exact hε
  · have hlam_pos : 0 < lam := lt_of_le_of_ne hlam_nn (Ne.symm hlam0)
    have hn1' : N₁ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hNn
    have hn2' : N₂ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hNn
    have hbig : 16 * (spec.r + 2) ^ 2 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hNn
    have hm₂_sq : 16 * (m₂ + 1) ^ 2 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hNn
    have hm₂_le : m₂ ≤ mOfN n := mOfN_ge_of_sq hm₂_sq
    set m := mOfN n
    have hrm : spec.r < m := (mOfN_spec spec.r n hbig).1
    have hmn : 16 * (m + 1) ^ 2 ≤ n := (mOfN_spec spec.r n hbig).2
    let eqv := eqvOf n hn1 hbig g
    have hb_ge := hN₁ n hn1 hn1' g
    have hb_le := hN₂ n hn1 hn2' g
    rw [dite_eq_left hbig] at hb_ge hb_le
    have hb_abs : |eqv.b| ≤ ε / 3 := abs_le.mpr ⟨hb_ge, hb_le⟩
    obtain ⟨ψ, lamT, hortho, hψ0, hψ1, hψT, hlam1, hadm0⟩ :=
      ring_shifted_eigenvalue_admissible_witness spec m₂ (le_of_lt hrm₂) n hn1 hm₂_sq g (l : ℝ) lam
        hlam hlam_pos (le_trans hlamR hl_ge)
    let len := m + (2 * m + 1) + m
    have hlen_le_n : 0 + len ≤ n := by dsimp only [len]; nlinarith
    let δ := 2 * (m - m₂)
    have hδ_le_n : δ + (m₂ + (2 * m₂ + 1) + m₂) ≤ n := by
      have hsub := subwindow_bound hm₂_le; dsimp only [δ]; dsimp only [len] at hlen_le_n; omega
    have hadm_sh := twoVecCompressionChoi_shift_admissible spec m₂ n δ (le_of_lt hrm₂) hn1
      (by nlinarith) hδ_le_n g (l : ℝ) ψ lamT hortho hψT hlam1 hadm0
    obtain ⟨hXX_lo, _, hZZ_up⟩ := hnu_b _ hadm_sh
    obtain ⟨hE1, hE2⟩ := stateTensorChoi_subwindow_eq spec ω hrm₂ hkm₂ hm₂_le hlen_le_n X ψ
    rw [← hE1] at hXX_lo
    rw [← hE2] at hZZ_up
    let Xe := embedTwoWindow (le_trans hkm₂ hm₂_le) X
    let Z := twoWindowZ spec.d spec.r k m spec.hr (le_of_lt hrm) (le_trans hkm₂ hm₂_le) spec.p X
    let π_fwd := ringInsertFwdRep spec ω gns m n hlen_le_n
    let J₀ := ringInsertJ0 spec ω gns n ψ
    let B_op := ringInsertBOp spec ω gns m n hrm hn1 hlen_le_n g
    let v1 := π_fwd Xe (J₀ 1)
    have hdom1 := ringInsertFwdRep_mem_dom spec ω gns m n hlen_le_n Xe (J₀ 1) (ringInsertJ0_mem_dom spec ω gns n ψ 1)
    have hB1 : B_op ⟨v1, hdom1⟩ = (lam : ℂ) • v1 + π_fwd Z (J₀ 1) :=
      (ringInsertBOp_forward_eq_eigenvec spec ω gns m k n hrm (le_trans hkm₂ hm₂_le) hn1 hmn g X ψ lam hψ0 hψ1).2
    let e1 : Fin 2 → ℂ := Pi.single 1 1
    have he1_ne : e1 ≠ 0 := fun h => by have := congrFun h 1; simp [e1] at this
    have he1_1 : star e1 ⬝ᵥ e1 = 1 := by simp [e1, dotProduct, Pi.single_apply]
    have hnorm_v1_sq : ‖v1‖ ^ 2 = (stateTensorChoi (stateDensityMatrix ω (-(2 * (m : ℤ))) len)
        (twoVecCompressionChoi 0 hlen_le_n ψ) (Xeᴴ * Xe) 1 1).re := by
      have h := (norm_sq_rep_col_eq 0 hlen_le_n (stateDensityMatrix ω (-(2 * (m : ℤ))) len) ψ J₀ π_fwd
        (ringInsertFwdRep_mul spec ω gns m n hlen_le_n) (ringInsertFwdRep_adj spec ω gns m n hlen_le_n)
        (ringInsertJ0_inner_tensor spec ω gns m n hlen_le_n ψ) Xe).1 e1
      have hsum : (∑ j : Fin 2, e1 j • π_fwd Xe (J₀ j)) = v1 := by simp [e1, Pi.single_apply, v1]
      have hdot : star e1 ⬝ᵥ (stateTensorChoi (stateDensityMatrix ω (-(2 * (m : ℤ))) len)
          (twoVecCompressionChoi 0 hlen_le_n ψ) (Xeᴴ * Xe) *ᵥ e1) =
          stateTensorChoi (stateDensityMatrix ω (-(2 * (m : ℤ))) len)
            (twoVecCompressionChoi 0 hlen_le_n ψ) (Xeᴴ * Xe) 1 1 := by
        simp [e1, dotProduct, Matrix.mulVec, Pi.single_apply]
      rw [hsum, hdot] at h; exact h
    have hnorm_Z1_sq : ‖π_fwd Z (J₀ 1)‖ ^ 2 = (stateTensorChoi (stateDensityMatrix ω (-(2 * (m : ℤ))) len)
        (twoVecCompressionChoi 0 hlen_le_n ψ) (Zᴴ * Z) 1 1).re := by
      have h := (norm_sq_rep_col_eq 0 hlen_le_n (stateDensityMatrix ω (-(2 * (m : ℤ))) len) ψ J₀ π_fwd
        (ringInsertFwdRep_mul spec ω gns m n hlen_le_n) (ringInsertFwdRep_adj spec ω gns m n hlen_le_n)
        (ringInsertJ0_inner_tensor spec ω gns m n hlen_le_n ψ) Z).1 e1
      have hsum : (∑ j : Fin 2, e1 j • π_fwd Z (J₀ j)) = π_fwd Z (J₀ 1) := by simp [e1, Pi.single_apply]
      have hdot : star e1 ⬝ᵥ (stateTensorChoi (stateDensityMatrix ω (-(2 * (m : ℤ))) len)
          (twoVecCompressionChoi 0 hlen_le_n ψ) (Zᴴ * Z) *ᵥ e1) =
          stateTensorChoi (stateDensityMatrix ω (-(2 * (m : ℤ))) len)
            (twoVecCompressionChoi 0 hlen_le_n ψ) (Zᴴ * Z) 1 1 := by
        simp [e1, dotProduct, Matrix.mulVec, Pi.single_apply]
      rw [hsum, hdot] at h; exact h
    have hv1_ge : (1 / 2 : ℝ) ≤ ‖v1‖ := by
      have hpos := (Matrix.posDef_iff_dotProduct_mulVec.mp hXX_lo).2 he1_ne
      rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec,
        dotProduct_smul, he1_1, smul_eq_mul, mul_one, Complex.lt_def] at hpos
      have hdot : star e1 ⬝ᵥ (stateTensorChoi (stateDensityMatrix ω (-(2 * (m : ℤ))) len)
          (twoVecCompressionChoi 0 hlen_le_n ψ) (Xeᴴ * Xe) *ᵥ e1) =
          stateTensorChoi (stateDensityMatrix ω (-(2 * (m : ℤ))) len)
            (twoVecCompressionChoi 0 hlen_le_n ψ) (Xeᴴ * Xe) 1 1 := by
        simp [e1, dotProduct, Matrix.mulVec, Pi.single_apply]
      rw [hdot] at hpos
      simp only [Complex.zero_re, Complex.sub_re, Complex.ofReal_re] at hpos
      have hsq : (1 / 2 : ℝ) ^ 2 ≤ ‖v1‖ ^ 2 := by rw [hnorm_v1_sq]; linarith
      exact le_of_sq_le_sq hsq (norm_nonneg _)
    have hZ1_le : ‖π_fwd Z (J₀ 1)‖ ≤ ε / 6 := by
      have hpos := (Matrix.posDef_iff_dotProduct_mulVec.mp hZZ_up).2 he1_ne
      rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec,
        dotProduct_smul, he1_1, smul_eq_mul, mul_one, Complex.lt_def] at hpos
      have hdot : star e1 ⬝ᵥ (stateTensorChoi (stateDensityMatrix ω (-(2 * (m : ℤ))) len)
          (twoVecCompressionChoi 0 hlen_le_n ψ) (Zᴴ * Z) *ᵥ e1) =
          stateTensorChoi (stateDensityMatrix ω (-(2 * (m : ℤ))) len)
            (twoVecCompressionChoi 0 hlen_le_n ψ) (Zᴴ * Z) 1 1 := by
        simp [e1, dotProduct, Matrix.mulVec, Pi.single_apply]
      rw [hdot] at hpos
      simp only [Complex.zero_re, Complex.sub_re, Complex.ofReal_re] at hpos
      have hsq : ‖π_fwd Z (J₀ 1)‖ ^ 2 ≤ (ε / 6) ^ 2 := by rw [hnorm_Z1_sq]; linarith
      exact le_of_sq_le_sq hsq (by linarith)
    let u : gns.Dom_line := ⟨eqv.U v1, (eqv.hU_dom v1).mp hdom1⟩
    have hspec := hK_spec_dist (lam - eqv.b) u
    have hu_norm : ‖(u : gns.H_line)‖ = ‖v1‖ := eqv.U.norm_map v1
    have hres_eq : gns.K_line u - ((lam - eqv.b : ℝ) : ℂ) • (u : gns.H_line) =
        eqv.U (π_fwd Z (J₀ 1)) := by
      have hU := eqv.hU_gen ⟨v1, hdom1⟩
      rw [hB1, map_add, LinearIsometryEquiv.map_smul] at hU
      have h1 : gns.K_line u = (lam : ℂ) • (u : gns.H_line) + eqv.U (π_fwd Z (J₀ 1)) -
          (eqv.b : ℂ) • (u : gns.H_line) := eq_sub_of_add_eq hU.symm
      rw [h1, Complex.ofReal_sub, sub_smul]; abel
    rw [hu_norm, hres_eq, eqv.U.norm_map] at hspec
    have hinf_le : Metric.infDist (lam - eqv.b) (gnsSpectrum spec ω) ≤ ε / 3 := by
      have h1 : Metric.infDist (lam - eqv.b) (gnsSpectrum spec ω) * (1 / 2 : ℝ) ≤ ε / 6 :=
        le_trans (mul_le_mul_of_nonneg_left hv1_ge Metric.infDist_nonneg) (le_trans hspec hZ1_le)
      linarith
    have htri : Metric.infDist lam (gnsSpectrum spec ω) ≤
        Metric.infDist (lam - eqv.b) (gnsSpectrum spec ω) + dist lam (lam - eqv.b) :=
      Metric.infDist_le_infDist_add_dist
    have hdist_b : dist lam (lam - eqv.b) = |eqv.b| := by rw [Real.dist_eq]; ring_nf
    linarith

/-- **Full Section 3 Reconnection Assembly Directly from ONE Physical Insertion Family (TeX 518–644):**
Derives **ALL EIGHT clauses** of `ReconnectionBridgeInput.reconnection_estimates` from:
- `ground_state_face` (deriving `IsPureLineState ω`),
- `TwoCopySwapCoreData spec ω` (deriving actual physical swap shift `c_shift = data.c_shift = 0`),
- `SingleLineGNSDomain spec ω` + the ONE self-adjoint spectral distance inequality for `gns.K_line`,
- `RingInsertionEquiv spec ω gns (mOfN n) n ... g` (ONE physical insertion per `(n, g)` chosen BEFORE
  any tolerance or spectral test, with zero dummy Hilbert spaces!). -/
theorem reconnection_estimates_of_physical_insertion (spec : SpinChainSpec)
    (ω : InfiniteLineState spec.d) (hω : IsGroundState spec ω) (huniq : HasUniqueGroundState spec)
    (hgap_pos : 0 < bulkGap spec ω)
    (hface : ∀ (ω₁ ω₂ : InfiniteLineState spec.d) (t : ℝ), 0 < t → t < 1 →
      (∀ (a : ℤ) (m : ℕ) (A : LocalObs spec.d m),
        ω.eval a m A = (t : ℂ) * ω₁.eval a m A + ((1 - t : ℝ) : ℂ) * ω₂.eval a m A) →
      IsGroundState spec ω₁ ∧ IsGroundState spec ω₂)
    (data : TwoCopySwapCoreData spec ω)
    (gns : SingleLineGNSDomain spec ω)
    (hK_spec_dist : ∀ (lam : ℝ) (u : gns.Dom_line),
      Metric.infDist lam (gnsSpectrum spec ω) * ‖(u : gns.H_line)‖ ≤
        ‖gns.K_line u - (lam : ℂ) • (u : gns.H_line)‖)
    (hins : ∀ (m : ℕ) (hrm : spec.r < m) (n : ℕ) (hn1 : 1 ≤ n) (hn : 16 * (m + 1) ^ 2 ≤ n)
      (g : OnSiteSymmetry spec),
      Nonempty (RingInsertionEquiv spec ω gns m n hrm hn1 hn g)) :
    ∃ (c_shift : ℝ) (b : (n : ℕ) → (hn : 1 ≤ n) → OnSiteSymmetry spec → ℝ),
      c_shift = -c_shift ∧
      (∀ ε > 0, ∃ N₀, ∀ n (hn : 1 ≤ n), N₀ ≤ n → ∀ g : OnSiteSymmetry spec, c_shift - ε ≤ b n hn g) ∧
      (∀ ε > 0, ∃ N₀, ∀ n (hn : 1 ≤ n), N₀ ≤ n → ∀ g : OnSiteSymmetry spec, b n hn g ≤ c_shift + ε) ∧
      (∀ ε > 0, ∃ N₀, ∀ n (hn : 1 ≤ n), N₀ ≤ n → ∀ g : OnSiteSymmetry spec,
        b n hn g + bulkGap spec ω ≤ ringGap spec n hn g + ε) ∧
      (∀ ε > 0, ∃ N₀, ∀ n (hn : 1 ≤ n), N₀ ≤ n → ∀ g : OnSiteSymmetry spec,
        ringGap spec n hn g ≤ bulkGap spec ω + ε) ∧
      (∀ R > 0, ∀ ε > 0, ∃ N₀, ∀ n (hn : 1 ≤ n), N₀ ≤ n → ∀ g : OnSiteSymmetry spec,
        ∀ lam ∈ ringShiftedSpectrum spec n hn g, lam ≤ R →
          Metric.infDist lam (gnsSpectrum spec ω) < ε) ∧
      (∀ lam ∈ gnsSpectrum spec ω, ∀ ε > 0, ∃ N₀, ∀ n (hn : 1 ≤ n), N₀ ≤ n →
        ∀ g : OnSiteSymmetry spec,
          Metric.infDist lam (ringShiftedSpectrum spec n hn g) < ε) ∧
      (0 ∈ gnsSpectrum spec ω ∧ IsClosed (gnsSpectrum spec ω) ∧
        ∀ lam ∈ gnsSpectrum spec ω, 0 ≤ lam) := by
  have hpure : IsPureLineState ω := pure_of_unique_and_face spec ω hω huniq hface
  have hc_zero : data.c_shift = 0 := twoCopy_swap_shift_eq_zero spec ω data
  let eqvOf (n : ℕ) (hn1 : 1 ≤ n) (hbig : 16 * (spec.r + 2) ^ 2 ≤ n) (g : OnSiteSymmetry spec) :
      RingInsertionEquiv spec ω gns (mOfN n) n (mOfN_spec spec.r n hbig).1 hn1 (mOfN_spec spec.r n hbig).2 g :=
    Classical.choice (hins (mOfN n) (mOfN_spec spec.r n hbig).1 n hn1 (mOfN_spec spec.r n hbig).2 g)
  let b_shift : (n : ℕ) → (hn : 1 ≤ n) → OnSiteSymmetry spec → ℝ := fun n hn1 g =>
    if hbig : 16 * (spec.r + 2) ^ 2 ≤ n then (eqvOf n hn1 hbig g).b else 0
  have h8 := reconnection_estimates_of_per_eps_transfers spec ω hω huniq hgap_pos b_shift
    (reconnection_hb_lo spec ω hω huniq hpure data gns eqvOf)
    (reconnection_hb_hi spec ω hω huniq hgap_pos hpure data gns eqvOf)
    (reconnection_hgap_lo spec ω hω huniq hgap_pos hpure data gns eqvOf)
    (reconnection_hfwd_spec spec ω hω huniq hgap_pos hpure data gns hK_spec_dist eqvOf)
  obtain ⟨c0, b0, _, h2, h3, h4, h5, h6, h7, h8'⟩ := h8
  have hc0_eq : c0 = data.c_shift := by
    have : c0 = 0 := by linarith
    rw [this, hc_zero]
  refine ⟨data.c_shift, b0, by rw [hc_zero]; ring, ?_, ?_, h4, h5, h6, h7, h8'⟩
  · simpa [hc0_eq] using h2
  · simpa [hc0_eq] using h3

end UniqueGroundState1DSpectralGap
