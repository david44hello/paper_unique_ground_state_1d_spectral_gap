-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import UniqueGroundState1DSpectralGap.Proofs.Sec4_Spectral
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

namespace UniqueGroundState1DSpectralGap

open scoped BigOperators Matrix ComplexOrder Matrix.Norms.L2Operator
open Filter Topology MeasureTheory

/-! ## Section 4 (Part 3): Ring geometry, support commutator bound, Gronwall propagation & Eq. (7)

Proves completely from first principles:
1. Ring distance `ringDist L x y`, balls `ringBall L x r`, `|B_r(x)| ≤ 2r + 1`.
2. Support predicate `IsSupportedOn D Z A`, disjoint-support commutation, preservation under
   `traceOutSite` / `traceOutList`, and for `IsSupportedOn D Z T` the commutator bound
   `opNorm (A * T - T * A) ≤ 2 * opNorm T * ∑ y ∈ Z, siteCommNorm D y A` (`opNorm_comm_le_of_isSupportedOn`).
3. Integral Gronwall inequality and `weighted_siteCommNorm_propagation` for a `C¹` unitary `Y' = i K(t) Y`, `Y(0) = 1`
   whose generator `K(t)` is a real scalar plus continuous Hermitian supported terms under the weighted bound.
4. Heisenberg evolution `heisenbergUnitary H t = exp(i t H)` and **Equation (7)**
   (for `A` supported on edge `x` and Hermitian nearest-neighbor edge terms of norm `≤ J`):
   `L_{7,x}(τ_t(A)) ≤ 2 * 10^7 * (1 + 48 J |t|)^8 * opNorm A`.
-/

/-! ### Part 1: Bridge between `Matrix.Norms.L2Operator` and `opNorm` -/

theorem l2_norm_eq_opNorm {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) :
    ‖A‖ = opNorm A := by
  rw [Matrix.l2_opNorm_def]
  rfl

/-- `conjTranspose` preserves `HasDerivAt` (by `opNorm Aᴴ = opNorm A`). -/
theorem hasDerivAt_conjTranspose {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : ℝ → Matrix ι ι ℂ} {f' : Matrix ι ι ℂ} {t : ℝ}
    (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s => (f s)ᴴ) f'ᴴ t := by
  rw [hasDerivAt_iff_tendsto_slope_zero] at hf ⊢
  rw [Metric.tendsto_nhds] at hf ⊢
  intro ε hε
  filter_upwards [hf ε hε] with h hh
  rw [dist_eq_norm, l2_norm_eq_opNorm] at hh ⊢
  have heq : h⁻¹ • ((f (t + h))ᴴ - (f t)ᴴ) - f'ᴴ = (h⁻¹ • (f (t + h) - f t) - f')ᴴ := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub]
    ext i j
    simp [Matrix.conjTranspose_apply, Matrix.smul_apply, Complex.real_smul]
  rw [heq, opNorm_conjTranspose]
  exact hh

/-! ### Part 2: Ring distance and balls on `Fin L` -/

/-- Ring distance `d(x, y)` on `Fin L`. -/
def ringDist (L : ℕ) (x y : Fin L) : ℕ :=
  min ((x.val + L - y.val) % L) ((y.val + L - x.val) % L)

theorem ringDist_self (L : ℕ) (x : Fin L) : ringDist L x x = 0 := by
  unfold ringDist
  have h : (x.val + L - x.val) % L = 0 := by
    have : x.val + L - x.val = L := by omega
    rw [this, Nat.mod_self]
  simp [h]

theorem ringDist_comm (L : ℕ) (x y : Fin L) : ringDist L x y = ringDist L y x := by
  unfold ringDist; exact min_comm _ _

theorem ringDist_eq_zero_iff (L : ℕ) (x y : Fin L) : ringDist L x y = 0 ↔ x = y := by
  constructor
  · intro h
    unfold ringDist at h
    rcases min_eq_iff.mp h with ⟨h1, _⟩ | ⟨h2, _⟩
    · have hlt : x.val < L := x.isLt
      have hylt : y.val < L := y.isLt
      by_cases hxy : y.val ≤ x.val
      · have hmod : (x.val + L - y.val) % L = x.val - y.val := by
          have : x.val + L - y.val = (x.val - y.val) + L := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hmod] at h1; exact Fin.ext (by omega)
      · have hmod : (x.val + L - y.val) % L = x.val + L - y.val :=
          Nat.mod_eq_of_lt (by omega)
        rw [hmod] at h1; omega
    · have hlt : x.val < L := x.isLt
      have hylt : y.val < L := y.isLt
      by_cases hxy : x.val ≤ y.val
      · have hmod : (y.val + L - x.val) % L = y.val - x.val := by
          have : y.val + L - x.val = (y.val - x.val) + L := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hmod] at h2; exact Fin.ext (by omega)
      · have hmod : (y.val + L - x.val) % L = y.val + L - x.val :=
          Nat.mod_eq_of_lt (by omega)
        rw [hmod] at h2; omega
  · rintro rfl; exact ringDist_self L x

theorem ringDist_le_half (L : ℕ) (x y : Fin L) : ringDist L x y ≤ L / 2 := by
  unfold ringDist
  have hx := x.isLt; have hy := y.isLt
  by_cases hxy : y.val ≤ x.val
  · have h1 : (x.val + L - y.val) % L = x.val - y.val := by
      have : x.val + L - y.val = (x.val - y.val) + L := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    by_cases heq : x.val = y.val
    · rw [h1, heq]; simp
    · have h2 : (y.val + L - x.val) % L = L - (x.val - y.val) := by
        have : y.val + L - x.val = L - (x.val - y.val) := by omega
        rw [this, Nat.mod_eq_of_lt (by omega)]
      rw [h1, h2]; omega
  · have h2 : (y.val + L - x.val) % L = y.val - x.val := by
      have : y.val + L - x.val = (y.val - x.val) + L := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have h1 : (x.val + L - y.val) % L = L - (y.val - x.val) := by
      have : x.val + L - y.val = L - (y.val - x.val) := by omega
      rw [this, Nat.mod_eq_of_lt (by omega)]
    rw [h1, h2]; omega

theorem ringDist_triangle (L : ℕ) (x y z : Fin L) :
    ringDist L x z ≤ ringDist L x y + ringDist L y z := by
  have hcw : ∀ a b : Fin L, (a.val + L - b.val) % L < L := fun a b =>
    Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) a.isLt)
  have hadd : ∀ a b c : Fin L,
      (a.val + L - c.val) % L ≤ (a.val + L - b.val) % L + (b.val + L - c.val) % L := by
    intro a b c
    have hL : 0 < L := Nat.lt_of_le_of_lt (Nat.zero_le _) a.isLt
    have hmod_eq : ((a.val + L - b.val) % L + (b.val + L - c.val) % L) % L =
        (a.val + L - c.val) % L := by
      rw [← Nat.add_mod]
      have ha := a.isLt; have hb := b.isLt; have hc := c.isLt
      have hsum : (a.val + L - b.val) + (b.val + L - c.val) = (a.val + L - c.val) + L := by omega
      rw [hsum, Nat.add_mod_right]
    rw [← hmod_eq]
    exact Nat.mod_le _ L
  have hsub_le : ∀ a b c : Fin L,
      ringDist L a c ≤ (a.val + L - b.val) % L + (c.val + L - b.val) % L := by
    intro a b c
    have ha := a.isLt; have hb := b.isLt; have hc := c.isLt
    let p := (a.val + L - b.val) % L
    let q := (c.val + L - b.val) % L
    have hp : p < L := Nat.mod_lt _ (by omega)
    have hq : q < L := Nat.mod_lt _ (by omega)
    have ha_eq : a.val = (b.val + p) % L := by
      dsimp only [p]
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have : b.val + (a.val + L - b.val) = a.val + L := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt ha]
    have hc_eq : c.val = (b.val + q) % L := by
      dsimp only [q]
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have : b.val + (c.val + L - b.val) = c.val + L := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hc]
    by_cases hpq : q ≤ p
    · have h1 : (a.val + L - c.val) % L = p - q := by
        have hmod : ((b.val + p) % L + L - (b.val + q) % L) % L = p - q := by
          have hL0 : 0 < L := by omega
          have hlt1 : (b.val + p) % L < L := Nat.mod_lt _ hL0
          have hlt2 : (b.val + q) % L < L := Nat.mod_lt _ hL0
          have h1' : (b.val + q) % L + (p - q) ≡ (b.val + p) % L [MOD L] := by
            calc (b.val + q) % L + (p - q)
                ≡ (b.val + q) + (p - q) [MOD L] := (Nat.mod_modEq _ _).add_right _
              _ = b.val + p := by omega
              _ ≡ (b.val + p) % L [MOD L] := (Nat.mod_modEq _ _).symm
          have hcong : ((b.val + p) % L + L - (b.val + q) % L) + (b.val + q) % L ≡
              (p - q) + (b.val + q) % L [MOD L] := by
            have hA : ((b.val + p) % L + L - (b.val + q) % L) + (b.val + q) % L =
                (b.val + p) % L + L := by omega
            rw [hA, add_comm (p - q)]
            have hLmod : (b.val + p) % L + L ≡ (b.val + p) % L [MOD L] := by
              rw [Nat.ModEq, Nat.add_mod_right]
            exact hLmod.trans h1'.symm
          have hres := Nat.ModEq.add_right_cancel' ((b.val + q) % L) hcong
          rw [Nat.ModEq] at hres
          rw [hres, Nat.mod_eq_of_lt (by omega)]
        rw [ha_eq, hc_eq]; exact hmod
      exact le_trans (min_le_left _ _) (by rw [h1]; omega)
    · have h2 : (c.val + L - a.val) % L = q - p := by
        have hmod : ((b.val + q) % L + L - (b.val + p) % L) % L = q - p := by
          have hL0 : 0 < L := by omega
          have hlt1 : (b.val + p) % L < L := Nat.mod_lt _ hL0
          have hlt2 : (b.val + q) % L < L := Nat.mod_lt _ hL0
          have h1' : (b.val + p) % L + (q - p) ≡ (b.val + q) % L [MOD L] := by
            calc (b.val + p) % L + (q - p)
                ≡ (b.val + p) + (q - p) [MOD L] := (Nat.mod_modEq _ _).add_right _
              _ = b.val + q := by omega
              _ ≡ (b.val + q) % L [MOD L] := (Nat.mod_modEq _ _).symm
          have hcong : ((b.val + q) % L + L - (b.val + p) % L) + (b.val + p) % L ≡
              (q - p) + (b.val + p) % L [MOD L] := by
            have hA : ((b.val + q) % L + L - (b.val + p) % L) + (b.val + p) % L =
                (b.val + q) % L + L := by omega
            rw [hA, add_comm (q - p)]
            have hLmod : (b.val + q) % L + L ≡ (b.val + q) % L [MOD L] := by
              rw [Nat.ModEq, Nat.add_mod_right]
            exact hLmod.trans h1'.symm
          have hres := Nat.ModEq.add_right_cancel' ((b.val + p) % L) hcong
          rw [Nat.ModEq] at hres
          rw [hres, Nat.mod_eq_of_lt (by omega)]
        rw [ha_eq, hc_eq]; exact hmod
      exact le_trans (min_le_right _ _) (by rw [h2]; omega)
  have hsub_le' : ∀ a b c : Fin L,
      ringDist L a c ≤ (b.val + L - a.val) % L + (b.val + L - c.val) % L := by
    intro a b c
    have ha := a.isLt; have hb := b.isLt; have hc := c.isLt
    let p := (b.val + L - a.val) % L
    let q := (b.val + L - c.val) % L
    have hL0 : 0 < L := by omega
    have hp : p < L := Nat.mod_lt _ hL0
    have hq : q < L := Nat.mod_lt _ hL0
    have hb_a : (a.val + p) % L = b.val := by
      dsimp only [p]
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have : a.val + (b.val + L - a.val) = b.val + L := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hb]
    have hb_c : (c.val + q) % L = b.val := by
      dsimp only [q]
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have : c.val + (b.val + L - c.val) = b.val + L := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hb]
    by_cases hpq : p ≤ q
    · have h1 : (a.val + L - c.val) % L = q - p := by
        have hcong : (a.val + L - c.val) + (c.val + p) ≡ (q - p) + (c.val + p) [MOD L] := by
          have hA : (a.val + L - c.val) + (c.val + p) = (a.val + p) + L := by omega
          have hB : (q - p) + (c.val + p) = c.val + q := by omega
          rw [hA, hB, Nat.ModEq, Nat.add_mod_right, hb_a, hb_c]
        have hres := Nat.ModEq.add_right_cancel' (c.val + p) hcong
        rw [Nat.ModEq] at hres
        rw [hres, Nat.mod_eq_of_lt (by omega)]
      exact le_trans (min_le_left _ _) (by rw [h1]; omega)
    · have h2 : (c.val + L - a.val) % L = p - q := by
        have hcong : (c.val + L - a.val) + (a.val + q) ≡ (p - q) + (a.val + q) [MOD L] := by
          have hA : (c.val + L - a.val) + (a.val + q) = (c.val + q) + L := by omega
          have hB : (p - q) + (a.val + q) = a.val + p := by omega
          rw [hA, hB, Nat.ModEq, Nat.add_mod_right, hb_c, hb_a]
        have hres := Nat.ModEq.add_right_cancel' (a.val + q) hcong
        rw [Nat.ModEq] at hres
        rw [hres, Nat.mod_eq_of_lt (by omega)]
      exact le_trans (min_le_right _ _) (by rw [h2]; omega)
  have hcase : ∀ a b c : Fin L,
      ringDist L a c ≤ min ((a.val + L - b.val) % L) ((b.val + L - a.val) % L) +
                       min ((b.val + L - c.val) % L) ((c.val + L - b.val) % L) := by
    intro a b c
    rcases min_cases ((a.val + L - b.val) % L) ((b.val + L - a.val) % L) with ⟨hab, _⟩ | ⟨hab, _⟩ <;>
    rcases min_cases ((b.val + L - c.val) % L) ((c.val + L - b.val) % L) with ⟨hbc, _⟩ | ⟨hbc, _⟩
    · rw [hab, hbc]; exact le_trans (min_le_left _ _) (hadd a b c)
    · rw [hab, hbc]; exact hsub_le a b c
    · rw [hab, hbc]; exact hsub_le' a b c
    · rw [hab, hbc, add_comm]; exact le_trans (min_le_right _ _) (hadd c b a)
  exact hcase x y z

theorem ringDist_ringSite_one {L : ℕ} (hL : 3 ≤ L) (x : Fin L) :
    ringDist L x (ringSite L (Nat.lt_of_lt_of_le (Nat.succ_pos 2) hL) x 1) = 1 := by
  unfold ringDist ringSite
  have hx := x.isLt
  by_cases hlast : x.val + 1 < L
  · simp only [Nat.mod_eq_of_lt hlast]
    have h1 : (x.val + L - (x.val + 1)) % L = L - 1 := by
      have : x.val + L - (x.val + 1) = L - 1 := by omega
      rw [this, Nat.mod_eq_of_lt (by omega)]
    have h2 : (x.val + 1 + L - x.val) % L = 1 := by
      have : x.val + 1 + L - x.val = 1 + L := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [h1, h2]; omega
  · have heq : x.val + 1 = L := by omega
    simp only [heq, Nat.mod_self]
    have h1 : (x.val + L - 0) % L = L - 1 := by
      have : x.val + L - 0 = (L - 1) + L := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have h2 : (0 + L - x.val) % L = 1 := by
      have : 0 + L - x.val = 1 := by omega
      rw [this, Nat.mod_eq_of_lt (by omega)]
    rw [h1, h2]; omega

/-- Closed ball `B_r(x)` on the ring `Fin L`. -/
def ringBall (L : ℕ) (x : Fin L) (r : ℕ) : Finset (Fin L) :=
  Finset.univ.filter (fun y => ringDist L x y ≤ r)

theorem mem_ringBall {L : ℕ} {x y : Fin L} {r : ℕ} :
    y ∈ ringBall L x r ↔ ringDist L x y ≤ r := by
  simp [ringBall]

theorem ringBall_zero {L : ℕ} (x : Fin L) : ringBall L x 0 = {x} := by
  ext y
  simp only [ringBall, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
    Nat.le_zero, ringDist_eq_zero_iff]
  exact eq_comm

theorem ringBall_full {L : ℕ} (x : Fin L) {r : ℕ} (hr : L / 2 ≤ r) :
    ringBall L x r = Finset.univ := by
  ext y
  simp [ringBall, le_trans (ringDist_le_half L x y) hr]

theorem card_ringBall_le {L : ℕ} (hL : 0 < L) (x : Fin L) (r : ℕ) :
    (ringBall L x r).card ≤ 2 * r + 1 := by
  let S1 : Finset (Fin L) := (Finset.range (r + 1)).image (fun k => ⟨(x.val + k) % L, Nat.mod_lt _ hL⟩)
  let S2 : Finset (Fin L) := (Finset.Icc 1 r).image (fun k => ⟨(x.val + L - k % L) % L, Nat.mod_lt _ hL⟩)
  have hsub : ringBall L x r ⊆ S1 ∪ S2 := by
    intro y hy
    rw [mem_ringBall] at hy
    rw [Finset.mem_union]
    unfold ringDist at hy
    rcases min_le_iff.mp hy with h1 | h2
    · let k := (x.val + L - y.val) % L
      by_cases hk0 : k = 0
      · left
        have hxy : x = y := (ringDist_eq_zero_iff L x y).mp (by
          unfold ringDist; exact Nat.eq_zero_of_le_zero (le_trans (min_le_left _ _) (le_of_eq hk0)))
        subst hxy
        exact Finset.mem_image.mpr ⟨0, by simp, Fin.ext (by simp [Nat.mod_eq_of_lt x.isLt])⟩
      · right
        have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
        have hklt : k < L := Nat.mod_lt _ hL
        refine Finset.mem_image.mpr ⟨k, Finset.mem_Icc.mpr ⟨hk1, h1⟩, Fin.ext ?_⟩
        change (x.val + L - k % L) % L = y.val
        rw [Nat.mod_eq_of_lt hklt]
        have hx := x.isLt; have hy' := y.isLt
        by_cases hyx : y.val ≤ x.val
        · have hk_val : k = x.val - y.val := by
            dsimp only [k]
            have : x.val + L - y.val = (x.val - y.val) + L := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [hk_val]
          have : x.val + L - (x.val - y.val) = y.val + L := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hy']
        · have hk_val : k = x.val + L - y.val := by
            dsimp only [k]; exact Nat.mod_eq_of_lt (by omega)
          rw [hk_val]
          have : x.val + L - (x.val + L - y.val) = y.val := by omega
          rw [this, Nat.mod_eq_of_lt hy']
    · left
      let k := (y.val + L - x.val) % L
      refine Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (Nat.lt_succ_of_le h2), Fin.ext ?_⟩
      change (x.val + k) % L = y.val
      have hx := x.isLt; have hy' := y.isLt
      by_cases hxy : x.val ≤ y.val
      · have hk_val : k = y.val - x.val := by
          dsimp only [k]
          have : y.val + L - x.val = (y.val - x.val) + L := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hk_val]
        have : x.val + (y.val - x.val) = y.val := by omega
        rw [this, Nat.mod_eq_of_lt hy']
      · have hk_val : k = y.val + L - x.val := by
          dsimp only [k]; exact Nat.mod_eq_of_lt (by omega)
        rw [hk_val]
        have : x.val + (y.val + L - x.val) = y.val + L := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hy']
  calc (ringBall L x r).card
      ≤ (S1 ∪ S2).card := Finset.card_le_card hsub
    _ ≤ S1.card + S2.card := Finset.card_union_le _ _
    _ ≤ (Finset.range (r + 1)).card + (Finset.Icc 1 r).card :=
        add_le_add Finset.card_image_le Finset.card_image_le
    _ = (r + 1) + r := by simp
    _ = 2 * r + 1 := by omega

/-! ### Part 3: Support predicate, partial-trace invariance, and Commutator Bound -/

/-- Matrix `T` is supported on site subset `Z ⊆ Fin L` (acts as identity outside `Z`). -/
def IsSupportedOn {L : ℕ} (D : Fin L → ℕ) (Z : Finset (Fin L))
    (T : Matrix ((x : Fin L) → Fin (D x)) ((x : Fin L) → Fin (D x)) ℂ) : Prop :=
  (∀ σ τ, (∃ y, y ∉ Z ∧ σ y ≠ τ y) → T σ τ = 0) ∧
  (∀ σ τ σ' τ',
    (∀ y ∈ Z, σ y = σ' y ∧ τ y = τ' y) →
    (∀ y, y ∉ Z → σ y = τ y) →
    (∀ y, y ∉ Z → σ' y = τ' y) →
    T σ τ = T σ' τ')

theorem isSupportedOn_mono {L : ℕ} {D : Fin L → ℕ} {Z₁ Z₂ : Finset (Fin L)} (hsub : Z₁ ⊆ Z₂)
    {T : Matrix ((x : Fin L) → Fin (D x)) ((x : Fin L) → Fin (D x)) ℂ}
    (hT : IsSupportedOn D Z₁ T) : IsSupportedOn D Z₂ T := by
  refine ⟨fun σ τ ⟨y, hy2, hne⟩ => hT.1 σ τ ⟨y, fun hy1 => hy2 (hsub hy1), hne⟩,
    fun σ τ σ' τ' hZ2 hout hout' => ?_⟩
  by_cases h1 : ∀ y, y ∉ Z₁ → σ y = τ y
  · have h2 : ∀ y, y ∉ Z₁ → σ' y = τ' y := by
      intro y hy1
      by_cases hy2 : y ∈ Z₂
      · rw [← (hZ2 y hy2).1, ← (hZ2 y hy2).2]; exact h1 y hy1
      · exact hout' y hy2
    exact hT.2 σ τ σ' τ' (fun y hy1 => hZ2 y (hsub hy1)) h1 h2
  · push Not at h1
    rcases h1 with ⟨y, hy1, hne⟩
    have hy2 : y ∈ Z₂ := by
      by_contra hnot; exact hne (hout y hnot)
    have hne' : σ' y ≠ τ' y := by
      rw [← (hZ2 y hy2).1, ← (hZ2 y hy2).2]; exact hne
    rw [hT.1 σ τ ⟨y, hy1, hne⟩, hT.1 σ' τ' ⟨y, hy1, hne'⟩]

theorem isSupportedOn_add {L : ℕ} {D : Fin L → ℕ} {Z : Finset (Fin L)}
    {A B : Matrix ((x : Fin L) → Fin (D x)) ((x : Fin L) → Fin (D x)) ℂ}
    (hA : IsSupportedOn D Z A) (hB : IsSupportedOn D Z B) : IsSupportedOn D Z (A + B) :=
  ⟨fun σ τ h => by simp [hA.1 σ τ h, hB.1 σ τ h],
   fun σ τ σ' τ' hZ ho ho' => by simp [hA.2 σ τ σ' τ' hZ ho ho', hB.2 σ τ σ' τ' hZ ho ho']⟩

theorem isSupportedOn_sub {L : ℕ} {D : Fin L → ℕ} {Z : Finset (Fin L)}
    {A B : Matrix ((x : Fin L) → Fin (D x)) ((x : Fin L) → Fin (D x)) ℂ}
    (hA : IsSupportedOn D Z A) (hB : IsSupportedOn D Z B) : IsSupportedOn D Z (A - B) :=
  ⟨fun σ τ h => by simp [hA.1 σ τ h, hB.1 σ τ h],
   fun σ τ σ' τ' hZ ho ho' => by simp [hA.2 σ τ σ' τ' hZ ho ho', hB.2 σ τ σ' τ' hZ ho ho']⟩

theorem isSupportedOn_smul {L : ℕ} {D : Fin L → ℕ} {Z : Finset (Fin L)} (c : ℂ)
    {A : Matrix ((x : Fin L) → Fin (D x)) ((x : Fin L) → Fin (D x)) ℂ}
    (hA : IsSupportedOn D Z A) : IsSupportedOn D Z (c • A) :=
  ⟨fun σ τ h => by simp [hA.1 σ τ h],
   fun σ τ σ' τ' hZ ho ho' => by simp [hA.2 σ τ σ' τ' hZ ho ho']⟩

theorem isSupportedOn_mul {L : ℕ} {D : Fin L → ℕ} {Z : Finset (Fin L)}
    {A B : Matrix ((x : Fin L) → Fin (D x)) ((x : Fin L) → Fin (D x)) ℂ}
    (hA : IsSupportedOn D Z A) (hB : IsSupportedOn D Z B) : IsSupportedOn D Z (A * B) := by
  constructor
  · intro σ τ ⟨y, hy, hne⟩
    simp only [Matrix.mul_apply]
    refine Finset.sum_eq_zero (fun ρ _ => ?_)
    by_cases h1 : σ y = ρ y
    · have h2 : ρ y ≠ τ y := fun h => hne (h1.trans h)
      rw [hB.1 ρ τ ⟨y, hy, h2⟩, mul_zero]
    · rw [hA.1 σ ρ ⟨y, hy, h1⟩, zero_mul]
  · intro σ τ σ' τ' hZ ho ho'
    simp only [Matrix.mul_apply]
    let e : ((x : Fin L) → Fin (D x)) ≃ ((x : Fin L) → Fin (D x)) :=
      { toFun := fun ρ x => if x ∈ Z then ρ x else if ρ x = σ x then σ' x else if ρ x = σ' x then σ x else ρ x
        invFun := fun ρ x => if x ∈ Z then ρ x else if ρ x = σ' x then σ x else if ρ x = σ x then σ' x else ρ x
        left_inv := fun ρ => by
          funext x
          by_cases hx : x ∈ Z
          · simp [hx]
          · simp only [hx, ↓reduceIte]
            by_cases h1 : ρ x = σ x
            · simp [h1]
            · by_cases h2 : ρ x = σ' x
              · have h3 : σ x ≠ σ' x := fun h => h1 (h2.trans h.symm)
                simp [h1, h2, h3, Ne.symm h3]
              · simp [h1, h2]
        right_inv := fun ρ => by
          funext x
          by_cases hx : x ∈ Z
          · simp [hx]
          · simp only [hx, ↓reduceIte]
            by_cases h1 : ρ x = σ' x
            · simp [h1]
            · by_cases h2 : ρ x = σ x
              · have h3 : σ' x ≠ σ x := fun h => h1 (h2.trans h.symm)
                simp [h1, h2, h3, Ne.symm h3]
              · simp [h1, h2] }
    rw [Fintype.sum_equiv e (fun ρ => A σ ρ * B ρ τ) (fun ρ' => A σ' ρ' * B ρ' τ')]
    intro ρ
    by_cases hρ : ∀ y, y ∉ Z → σ y = ρ y
    · have hρ' : ∀ y, y ∉ Z → σ' y = e ρ y := by
        intro y hy
        dsimp only [e]; simp [hy, (hρ y hy).symm]
      have hρZ : ∀ y ∈ Z, ρ y = e ρ y := fun y hy => by dsimp only [e]; simp [hy]
      have hAeq : A σ ρ = A σ' (e ρ) :=
        hA.2 σ ρ σ' (e ρ) (fun y hy => ⟨(hZ y hy).1, hρZ y hy⟩) hρ hρ'
      have hBeq : B ρ τ = B (e ρ) τ' :=
        hB.2 ρ τ (e ρ) τ' (fun y hy => ⟨hρZ y hy, (hZ y hy).2⟩)
          (fun y hy => (hρ y hy).symm.trans (ho y hy))
          (fun y hy => (hρ' y hy).symm.trans (ho' y hy))
      rw [hAeq, hBeq]
    · push Not at hρ
      rcases hρ with ⟨y, hy, hne⟩
      have hne' : σ' y ≠ e ρ y := by
        change σ' y ≠ (if y ∈ Z then ρ y else if ρ y = σ y then σ' y else if ρ y = σ' y then σ y else ρ y)
        rw [if_neg hy, if_neg hne.symm]
        by_cases h2 : ρ y = σ' y
        · rw [if_pos h2]
          intro hEq; exact hne (hEq.symm.trans h2.symm)
        · rw [if_neg h2]; exact Ne.symm h2
      rw [hA.1 σ ρ ⟨y, hy, hne⟩, hA.1 σ' (e ρ) ⟨y, hy, hne'⟩, zero_mul, zero_mul]

theorem isSupportedOn_embedEdgeGeneral {L : ℕ} (hL : 0 < L) (D : Fin L → ℕ) (x : Fin L)
    (A : Matrix (Fin (D x) × Fin (D (ringSite L hL x 1)))
                (Fin (D x) × Fin (D (ringSite L hL x 1))) ℂ) :
    IsSupportedOn D {x, ringSite L hL x 1} (embedEdgeGeneral hL D x A) := by
  constructor
  · intro σ τ ⟨y, hy, hne⟩
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy
    unfold embedEdgeGeneral
    have hnot : ¬ ∀ w : Fin L, w ≠ x → w ≠ ringSite L hL x 1 → σ w = τ w :=
      fun hall => hne (hall y hy.1 hy.2)
    simp [hnot]
  · intro σ τ σ' τ' hZ ho ho'
    have h1 : ∀ w : Fin L, w ≠ x → w ≠ ringSite L hL x 1 → σ w = τ w :=
      fun w hw1 hw2 => ho w (by simp [hw1, hw2])
    have h2 : ∀ w : Fin L, w ≠ x → w ≠ ringSite L hL x 1 → σ' w = τ' w :=
      fun w hw1 hw2 => ho' w (by simp [hw1, hw2])
    unfold embedEdgeGeneral
    rw [if_pos h1, if_pos h2]
    have hx := hZ x (by simp)
    have hx1 := hZ (ringSite L hL x 1) (by simp)
    rw [hx.1, hx.2, hx1.1, hx1.2]

theorem isSupportedOn_embedSiteGeneral {L : ℕ} (D : Fin L → ℕ) (y : Fin L)
    (u : Matrix (Fin (D y)) (Fin (D y)) ℂ) :
    IsSupportedOn D {y} (embedSiteGeneral D y u) := by
  constructor
  · intro σ τ ⟨w, hw, hne⟩
    simp only [Finset.mem_singleton] at hw
    unfold embedSiteGeneral
    have hnot : ¬ ∀ z : Fin L, z ≠ y → σ z = τ z := fun h => hne (h w hw)
    simp [hnot]
  · intro σ τ σ' τ' hZ ho ho'
    have h1 : ∀ z : Fin L, z ≠ y → σ z = τ z := fun z hz => ho z (by simp [hz])
    have h2 : ∀ z : Fin L, z ≠ y → σ' z = τ' z := fun z hz => ho' z (by simp [hz])
    unfold embedSiteGeneral
    rw [if_pos h1, if_pos h2]
    have hy := hZ y (by simp)
    rw [hy.1, hy.2]

/-- Operators with disjoint supports commute. -/
theorem comm_of_disjoint_isSupportedOn {L : ℕ} {D : Fin L → ℕ} {Z₁ Z₂ : Finset (Fin L)}
    (hdisj : Disjoint Z₁ Z₂)
    {A B : Matrix ((x : Fin L) → Fin (D x)) ((x : Fin L) → Fin (D x)) ℂ}
    (hA : IsSupportedOn D Z₁ A) (hB : IsSupportedOn D Z₂ B) :
    A * B = B * A := by
  ext σ τ
  simp only [Matrix.mul_apply]
  by_cases hout : ∀ y : Fin L, y ∉ Z₁ → y ∉ Z₂ → σ y = τ y
  · let ρ₁ : (x : Fin L) → Fin (D x) := fun y => if y ∈ Z₁ then τ y else σ y
    let ρ₂ : (x : Fin L) → Fin (D x) := fun y => if y ∈ Z₂ then τ y else σ y
    have hL : ∑ ρ, A σ ρ * B ρ τ = A σ ρ₁ * B ρ₁ τ := by
      rw [Finset.sum_eq_single ρ₁]
      · intro ρ _ hρ
        by_cases h1 : ∀ y, y ∉ Z₁ → σ y = ρ y
        · have h2 : ∃ y, y ∉ Z₂ ∧ ρ y ≠ τ y := by
            by_contra hall; push Not at hall
            apply hρ; funext y; dsimp only [ρ₁]
            by_cases hy1 : y ∈ Z₁
            · simp only [hy1, ↓reduceIte]
              exact hall y (Finset.disjoint_left.mp hdisj hy1)
            · simp only [hy1, ↓reduceIte]
              exact (h1 y hy1).symm
          rw [hB.1 ρ τ h2, mul_zero]
        · push Not at h1
          rw [hA.1 σ ρ h1, zero_mul]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    have hR : ∑ ρ, B σ ρ * A ρ τ = B σ ρ₂ * A ρ₂ τ := by
      rw [Finset.sum_eq_single ρ₂]
      · intro ρ _ hρ
        by_cases h1 : ∀ y, y ∉ Z₂ → σ y = ρ y
        · have h2 : ∃ y, y ∉ Z₁ ∧ ρ y ≠ τ y := by
            by_contra hall; push Not at hall
            apply hρ; funext y; dsimp only [ρ₂]
            by_cases hy2 : y ∈ Z₂
            · simp only [hy2, ↓reduceIte]
              exact hall y (Finset.disjoint_right.mp hdisj hy2)
            · simp only [hy2, ↓reduceIte]
              exact (h1 y hy2).symm
          rw [hA.1 ρ τ h2, mul_zero]
        · push Not at h1
          rw [hB.1 σ ρ h1, zero_mul]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    rw [hL, hR]
    have hAeq : A σ ρ₁ = A ρ₂ τ :=
      hA.2 σ ρ₁ ρ₂ τ
        (fun y hy1 => by
          have hy2 : y ∉ Z₂ := Finset.disjoint_left.mp hdisj hy1
          simp [ρ₁, ρ₂, hy1, hy2])
        (fun y hy1 => by simp [ρ₁, hy1])
        (fun y hy1 => by
          by_cases hy2 : y ∈ Z₂
          · simp [ρ₂, hy2]
          · simp [ρ₂, hy2, hout y hy1 hy2])
    have hBeq : B ρ₁ τ = B σ ρ₂ :=
      hB.2 ρ₁ τ σ ρ₂
        (fun y hy2 => by
          have hy1 : y ∉ Z₁ := Finset.disjoint_right.mp hdisj hy2
          simp [ρ₁, ρ₂, hy1, hy2])
        (fun y hy2 => by
          by_cases hy1 : y ∈ Z₁
          · simp [ρ₁, hy1]
          · simp [ρ₁, hy1, hout y hy1 hy2])
        (fun y hy2 => by simp [ρ₂, hy2])
    rw [hAeq, hBeq, mul_comm]
  · push Not at hout
    rcases hout with ⟨y, hy1, hy2, hne⟩
    have hL : ∑ ρ, A σ ρ * B ρ τ = 0 := by
      refine Finset.sum_eq_zero (fun ρ _ => ?_)
      by_cases h1 : σ y = ρ y
      · rw [hB.1 ρ τ ⟨y, hy2, fun h => hne (h1.trans h)⟩, mul_zero]
      · rw [hA.1 σ ρ ⟨y, hy1, h1⟩, zero_mul]
    have hR : ∑ ρ, B σ ρ * A ρ τ = 0 := by
      refine Finset.sum_eq_zero (fun ρ _ => ?_)
      by_cases h1 : σ y = ρ y
      · rw [hA.1 ρ τ ⟨y, hy1, fun h => hne (h1.trans h)⟩, mul_zero]
      · rw [hB.1 σ ρ ⟨y, hy2, h1⟩, zero_mul]
    rw [hL, hR]

theorem isSupportedOn_traceOutSite {L : ℕ} {D : Fin L → ℕ} {X : Finset (Fin L)} (y : Fin L)
    {A : Matrix ((x : Fin L) → Fin (D x)) ((x : Fin L) → Fin (D x)) ℂ}
    (hA : IsSupportedOn D X A) :
    IsSupportedOn D (X.erase y) (traceOutSite D y A) := by
  constructor
  · intro σ τ ⟨w, hw, hne⟩
    unfold traceOutSite
    by_cases hwy : w = y
    · subst hwy
      simp [hne]
    · have hwX : w ∉ X := fun h => hw (Finset.mem_erase.mpr ⟨hwy, h⟩)
      split_ifs with hsy
      · refine mul_eq_zero_of_right _ (Finset.sum_eq_zero (fun a _ => ?_))
        refine hA.1 _ _ ⟨w, hwX, ?_⟩
        simp [Function.update_of_ne hwy, hne]
      · rfl
  · intro σ τ σ' τ' hZ ho ho'
    have hsy : σ y = τ y := ho y (Finset.notMem_erase y X)
    have hsy' : σ' y = τ' y := ho' y (Finset.notMem_erase y X)
    unfold traceOutSite
    simp only [hsy, hsy', ↓reduceIte]
    congr 1
    refine Finset.sum_congr rfl (fun a _ => ?_)
    refine hA.2 (Function.update σ y a) (Function.update τ y a)
      (Function.update σ' y a) (Function.update τ' y a) ?_ ?_ ?_
    · intro w hw
      by_cases hwy : w = y
      · subst hwy; simp
      · simp only [Function.update_of_ne hwy]
        exact hZ w (Finset.mem_erase.mpr ⟨hwy, hw⟩)
    · intro w hw
      by_cases hwy : w = y
      · subst hwy; simp
      · simp only [Function.update_of_ne hwy]
        exact ho w (fun h => hw (Finset.mem_erase.mp h).2)
    · intro w hw
      by_cases hwy : w = y
      · subst hwy; simp
      · simp only [Function.update_of_ne hwy]
        exact ho' w (fun h => hw (Finset.mem_erase.mp h).2)

theorem isSupportedOn_univ {L : ℕ} (D : Fin L → ℕ)
    (A : Matrix ((x : Fin L) → Fin (D x)) ((x : Fin L) → Fin (D x)) ℂ) :
    IsSupportedOn D Finset.univ A := by
  refine ⟨fun _ _ ⟨y, hy, _⟩ => absurd (Finset.mem_univ y) hy,
    fun σ τ σ' τ' hZ _ _ => ?_⟩
  have hσ : σ = σ' := funext (fun y => (hZ y (Finset.mem_univ y)).1)
  have hτ : τ = τ' := funext (fun y => (hZ y (Finset.mem_univ y)).2)
  rw [hσ, hτ]

theorem isSupportedOn_traceOutList {L : ℕ} (D : Fin L → ℕ) (ys : List (Fin L))
    (A : Matrix ((x : Fin L) → Fin (D x)) ((x : Fin L) → Fin (D x)) ℂ) :
    IsSupportedOn D (Finset.univ \ ys.toFinset) (traceOutList D ys A) := by
  have hgen : ∀ (l : List (Fin L)) (X : Finset (Fin L))
      (B : Matrix ((x : Fin L) → Fin (D x)) ((x : Fin L) → Fin (D x)) ℂ),
      IsSupportedOn D X B → IsSupportedOn D (X \ l.toFinset) (traceOutList D l B) := by
    intro l
    induction l with
    | nil => intro X B hB; simpa [traceOutList] using hB
    | cons y tl ih =>
      intro X B hB
      have h1 : IsSupportedOn D (X.erase y) (traceOutSite D y B) := isSupportedOn_traceOutSite y hB
      have h2 := ih (X.erase y) (traceOutSite D y B) h1
      have hset : X.erase y \ tl.toFinset = X \ (y :: tl).toFinset := by
        ext w; simp only [Finset.mem_sdiff, Finset.mem_erase, List.toFinset_cons, Finset.mem_insert,
          List.mem_toFinset, not_or]; tauto
      simpa [traceOutList, hset] using h2
  exact hgen ys Finset.univ A (isSupportedOn_univ D A)

/-- **Commutator bound from Equation (6):**
if `T` is supported on `Z`, then `opNorm (A * T - T * A) ≤ 2 * opNorm T * ∑ y ∈ Z, siteCommNorm D y A`. -/
theorem opNorm_comm_le_of_isSupportedOn {L : ℕ} (D : Fin L → ℕ) (hD : ∀ x, 0 < D x)
    (Z : Finset (Fin L))
    (A T : Matrix ((x : Fin L) → Fin (D x)) ((x : Fin L) → Fin (D x)) ℂ)
    (hT : IsSupportedOn D Z T) :
    opNorm (A * T - T * A) ≤ 2 * opNorm T * ∑ y ∈ Z, siteCommNorm D y A := by
  let B := traceOutList D Z.toList A
  have hB_supp : IsSupportedOn D (Finset.univ \ Z.toList.toFinset) B :=
    isSupportedOn_traceOutList D Z.toList A
  have hdisj : Disjoint (Finset.univ \ Z.toList.toFinset) Z := by
    rw [Finset.disjoint_left]
    intro y hy
    simp only [Finset.mem_sdiff, Finset.mem_univ, List.mem_toFinset, Finset.mem_toList, true_and] at hy
    exact hy
  have hcomm : B * T = T * B := comm_of_disjoint_isSupportedOn hdisj hB_supp hT
  have hsub_comm : A * T - T * A = (A - B) * T - T * (A - B) := by
    rw [Matrix.sub_mul, Matrix.mul_sub, hcomm]; abel
  rw [hsub_comm]
  have htri : opNorm ((A - B) * T - T * (A - B)) ≤ 2 * opNorm T * opNorm (A - B) := by
    calc opNorm ((A - B) * T - T * (A - B))
        ≤ opNorm ((A - B) * T) + opNorm (T * (A - B)) := opNorm_sub_le _ _
      _ ≤ opNorm (A - B) * opNorm T + opNorm T * opNorm (A - B) :=
          add_le_add (opNorm_mul_le _ _) (opNorm_mul_le _ _)
      _ = 2 * opNorm T * opNorm (A - B) := by ring
  have htwirl := opNorm_sub_traceOutList_le D hD Z.toList (Finset.nodup_toList Z) A
  have hsum_eq : (Z.toList.map (fun y => siteCommNorm D y A)).sum = ∑ y ∈ Z, siteCommNorm D y A := by
    rw [← Finset.sum_map_toList]
  rw [hsum_eq] at htwirl
  exact le_trans htri (mul_le_mul_of_nonneg_left htwirl (mul_nonneg (by norm_num) (opNorm_nonneg T)))

/-! ### Part 4: Basic `siteCommNorm` bounds & Lipschitz continuity -/

theorem siteCommNorm_nonneg {L : ℕ} (D : Fin L → ℕ) (y : Fin L)
    (A : Matrix ((x : Fin L) → Fin (D x)) ((x : Fin L) → Fin (D x)) ℂ) :
    0 ≤ siteCommNorm D y A := by
  have h1 : (1 : Matrix (Fin (D y)) (Fin (D y)) ℂ) * 1ᴴ = 1 := by simp
  have h2 : (1 : Matrix (Fin (D y)) (Fin (D y)) ℂ)ᴴ * 1 = 1 := by simp
  exact le_trans (opNorm_nonneg _) (le_siteCommNorm D y A h1 h2)

theorem siteCommNorm_le_two_mul_opNorm {L : ℕ} (D : Fin L → ℕ) (y : Fin L)
    (A : Matrix ((x : Fin L) → Fin (D x)) ((x : Fin L) → Fin (D x)) ℂ) :
    siteCommNorm D y A ≤ 2 * opNorm A := by
  unfold siteCommNorm
  apply csSup_le
  · exact ⟨_, 1, by simp, by simp, rfl⟩
  · rintro r ⟨u, hu1, hu2, rfl⟩
    have hU := embedSiteGeneral_unitary D y hu1 hu2
    calc opNorm (A * embedSiteGeneral D y u - embedSiteGeneral D y u * A)
        ≤ opNorm (A * embedSiteGeneral D y u) + opNorm (embedSiteGeneral D y u * A) := opNorm_sub_le _ _
      _ = opNorm A + opNorm A := by
          rw [opNorm_mul_unitary_right hU.1 hU.2, opNorm_mul_unitary_left hU.1 hU.2]
      _ = 2 * opNorm A := by ring

theorem siteCommNorm_eq_zero_of_isSupportedOn {L : ℕ} (D : Fin L → ℕ) {Z : Finset (Fin L)}
    {A : Matrix ((x : Fin L) → Fin (D x)) ((x : Fin L) → Fin (D x)) ℂ}
    (hA : IsSupportedOn D Z A) {y : Fin L} (hy : y ∉ Z) :
    siteCommNorm D y A = 0 := by
  apply le_antisymm _ (siteCommNorm_nonneg D y A)
  unfold siteCommNorm
  apply csSup_le
  · exact ⟨_, 1, by simp, by simp, rfl⟩
  · rintro r ⟨u, _, _, rfl⟩
    have hdisj : Disjoint Z {y} := Finset.disjoint_singleton_right.mpr hy
    have hcomm := comm_of_disjoint_isSupportedOn hdisj hA (isSupportedOn_embedSiteGeneral D y u)
    rw [hcomm, sub_self, opNorm_zero]

theorem abs_siteCommNorm_sub_le {L : ℕ} (D : Fin L → ℕ) (y : Fin L)
    (A B : Matrix ((x : Fin L) → Fin (D x)) ((x : Fin L) → Fin (D x)) ℂ) :
    |siteCommNorm D y A - siteCommNorm D y B| ≤ 2 * opNorm (A - B) := by
  have hone : ∀ X Y : Matrix ((x : Fin L) → Fin (D x)) ((x : Fin L) → Fin (D x)) ℂ,
      siteCommNorm D y X - siteCommNorm D y Y ≤ 2 * opNorm (X - Y) := by
    intro X Y
    have hle : siteCommNorm D y X ≤ siteCommNorm D y Y + 2 * opNorm (X - Y) := by
      unfold siteCommNorm
      apply csSup_le
      · exact ⟨_, 1, by simp, by simp, rfl⟩
      · rintro r ⟨u, hu1, hu2, rfl⟩
        have hU := embedSiteGeneral_unitary D y hu1 hu2
        have hsplit : X * embedSiteGeneral D y u - embedSiteGeneral D y u * X =
            (Y * embedSiteGeneral D y u - embedSiteGeneral D y u * Y) +
            ((X - Y) * embedSiteGeneral D y u - embedSiteGeneral D y u * (X - Y)) := by
          rw [Matrix.sub_mul, Matrix.mul_sub]; abel
        rw [hsplit]
        have h1 : opNorm (Y * embedSiteGeneral D y u - embedSiteGeneral D y u * Y) ≤
            siteCommNorm D y Y := le_siteCommNorm D y Y hu1 hu2
        have h2 : opNorm ((X - Y) * embedSiteGeneral D y u - embedSiteGeneral D y u * (X - Y)) ≤
            2 * opNorm (X - Y) := by
          calc opNorm ((X - Y) * embedSiteGeneral D y u - embedSiteGeneral D y u * (X - Y))
              ≤ opNorm ((X - Y) * embedSiteGeneral D y u) + opNorm (embedSiteGeneral D y u * (X - Y)) :=
                opNorm_sub_le _ _
            _ = opNorm (X - Y) + opNorm (X - Y) := by
                rw [opNorm_mul_unitary_right hU.1 hU.2, opNorm_mul_unitary_left hU.1 hU.2]
            _ = 2 * opNorm (X - Y) := by ring
        exact le_trans (opNorm_add_le _ _) (add_le_add h1 h2)
    linarith
  have h1 := hone A B
  have h2 := hone B A
  rw [← neg_sub A B, opNorm_neg] at h2
  exact abs_le.mpr ⟨by linarith, h1⟩

theorem continuousOn_siteCommNorm {L : ℕ} (D : Fin L → ℕ) (y : Fin L) {s : Set ℝ}
    {A : ℝ → Matrix ((x : Fin L) → Fin (D x)) ((x : Fin L) → Fin (D x)) ℂ}
    (hA : ContinuousOn A s) :
    ContinuousOn (fun t => siteCommNorm D y (A t)) s := by
  intro t ht
  have hAt := Metric.continuousWithinAt_iff.mp (hA t ht)
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  rcases hAt (ε / 2) (by linarith) with ⟨δ, hδ, hmap⟩
  refine ⟨δ, hδ, fun u hu hdu => ?_⟩
  have hd := hmap hu hdu
  rw [dist_eq_norm, l2_norm_eq_opNorm] at hd
  rw [Real.dist_eq]
  have hlip := abs_siteCommNorm_sub_le D y (A u) (A t)
  linarith

/-! ### Part 5: Integral Gronwall inequality & Unified Unitary Propagation Bound -/

/-- Elementary integral Gronwall inequality on `[0, T]` (`0 ≤ b`, `0 ≤ T`):
if `S` is continuous on `[0, T]` and `S t ≤ C + ∫ u in 0..t, b * S u`, then
`S t ≤ C * exp(b * t)` for all `t ∈ [0, T]`. -/
theorem gronwall_integral {S : ℝ → ℝ} {C b T : ℝ} (hb : 0 ≤ b) (hT : 0 ≤ T)
    (hcont : ContinuousOn S (Set.Icc 0 T))
    (hineq : ∀ t ∈ Set.Icc 0 T, S t ≤ C + ∫ u in (0 : ℝ)..t, b * S u) :
    ∀ t ∈ Set.Icc 0 T, S t ≤ C * Real.exp (b * t) := by
  let F : ℝ → ℝ := fun t => C + ∫ u in (0 : ℝ)..t, b * S u
  let G : ℝ → ℝ := fun t => Real.exp (-b * t) * F t
  have hcont_bS : ContinuousOn (fun u => b * S u) (Set.Icc 0 T) :=
    continuousOn_const.mul hcont
  have hint_sub : ∀ a c, a ∈ Set.Icc 0 T → c ∈ Set.Icc 0 T →
      IntervalIntegrable (fun u => b * S u) volume a c := fun a c ha hc =>
    (hcont_bS.mono (Set.uIcc_subset_Icc ha hc)).intervalIntegrable
  have hF_cont : ContinuousOn F (Set.Icc 0 T) := by
    refine continuousOn_const.add ?_
    intro t ht
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    -- `b * S` is bounded on compact `[0, T]`
    have hbdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ u ∈ Set.Icc 0 T, |b * S u| ≤ M := by
      have hne : (Set.Icc (0 : ℝ) T).Nonempty := ⟨0, le_rfl, hT⟩
      rcases isCompact_Icc.exists_isMaxOn hne hcont_bS.abs with ⟨u₀, hu₀, hmax⟩
      exact ⟨|b * S u₀|, abs_nonneg _, fun u hu => hmax hu⟩
    rcases hbdd with ⟨M, hM, hMbdd⟩
    refine ⟨ε / (M + 1), div_pos hε (by linarith), fun x hx hxt => ?_⟩
    rw [Real.dist_eq] at hxt ⊢
    have hsub : (∫ u in (0 : ℝ)..x, b * S u) - (∫ u in (0 : ℝ)..t, b * S u) =
        ∫ u in t..x, b * S u := by
      have h1 := intervalIntegral.integral_add_adjacent_intervals
        (hint_sub 0 t ⟨le_rfl, hT⟩ ht) (hint_sub t x ht hx)
      linarith
    rw [hsub]
    have hnorm : |∫ u in t..x, b * S u| ≤ M * |x - t| := by
      simpa [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_of_norm_le_const
        (f := fun u => b * S u) (a := t) (b := x) (C := M)
        (fun u hu => by
          have hu' : u ∈ Set.Icc 0 T := Set.uIcc_subset_Icc ht hx (Set.Ioc_subset_Icc_self hu)
          simpa [Real.norm_eq_abs] using hMbdd u hu')
    have hlt : M * |x - t| < (M + 1) * (ε / (M + 1)) := by
      calc M * |x - t| ≤ (M + 1) * |x - t| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
        _ < (M + 1) * (ε / (M + 1)) := mul_lt_mul_of_pos_left hxt (by linarith)
    rw [mul_div_cancel₀ _ (by linarith)] at hlt
    linarith
  have hG_cont : ContinuousOn G (Set.Icc 0 T) :=
    ((continuous_const.mul continuous_id).rexp.continuousOn).mul hF_cont
  have hG_deriv : ∀ t ∈ Set.Ioo 0 T, HasDerivAt G (Real.exp (-b * t) * (b * (S t - F t))) t := by
    intro t ht
    have hmem : Set.Icc 0 T ∈ nhds t := Icc_mem_nhds ht.1 ht.2
    have hF_d : HasDerivAt F (b * S t) t := by
      have h1 := intervalIntegral.integral_hasDerivAt_right
        (hint_sub 0 t ⟨le_rfl, hT⟩ ⟨le_of_lt ht.1, le_of_lt ht.2⟩)
        ((hcont_bS.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t).filter_mono
          (by rw [nhdsWithin_eq_nhds.mpr hmem]))
        (hcont_bS.continuousAt hmem)
      simpa [F] using h1.const_add C
    have hexp_d : HasDerivAt (fun u => Real.exp (-b * u)) (-b * Real.exp (-b * t)) t := by
      have hlin : HasDerivAt (fun u => -b * u) (-b) t := by
        simpa using (hasDerivAt_id t).const_mul (-b)
      simpa [mul_comm] using hlin.exp
    have hmul := hexp_d.mul hF_d
    have heq : (-b * Real.exp (-b * t)) * F t + Real.exp (-b * t) * (b * S t) =
        Real.exp (-b * t) * (b * (S t - F t)) := by ring
    rwa [heq] at hmul
  intro t ht
  have hGt_le : G t ≤ G 0 := by
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · exact le_rfl
    · have hmvt := exists_hasDerivAt_eq_slope G (fun u => deriv G u) ht_pos
        (hG_cont.mono (Set.Icc_subset_Icc_right ht.2))
        (fun u hu => by
          have hd := hG_deriv u ⟨hu.1, lt_of_lt_of_le hu.2 ht.2⟩
          rwa [hd.deriv])
      rcases hmvt with ⟨c, hc, hslope⟩
      have hc_Ioo : c ∈ Set.Ioo 0 T := ⟨hc.1, lt_of_lt_of_le hc.2 ht.2⟩
      have hd := hG_deriv c hc_Ioo
      rw [hd.deriv, sub_zero] at hslope
      have hnonpos : Real.exp (-b * c) * (b * (S c - F c)) ≤ 0 := by
        have hSF : S c - F c ≤ 0 := sub_nonpos.mpr (hineq c ⟨le_of_lt hc_Ioo.1, le_of_lt hc_Ioo.2⟩)
        exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt (Real.exp_pos _))
          (mul_nonpos_of_nonneg_of_nonpos hb hSF)
      have hmul : (G t - G 0) = (Real.exp (-b * c) * (b * (S c - F c))) * t := by
        have := (eq_div_iff (ne_of_gt ht_pos)).mp hslope
        linarith
      nlinarith
  have hG0 : G 0 = C := by simp [G, F]
  rw [hG0] at hGt_le
  have hFt_le : F t ≤ C * Real.exp (b * t) := by
    have hmul := mul_le_mul_of_nonneg_right hGt_le (le_of_lt (Real.exp_pos (b * t)))
    have hsimp : G t * Real.exp (b * t) = F t := by
      dsimp only [G]
      calc Real.exp (-b * t) * F t * Real.exp (b * t)
          = (Real.exp (-b * t) * Real.exp (b * t)) * F t := by ring
        _ = Real.exp (-b * t + b * t) * F t := by rw [← Real.exp_add]
        _ = F t := by simp
    rwa [hsimp] at hmul
  exact le_trans (hineq t ht) hFt_le

/-- **Unified weighted `siteCommNorm` propagation bound:**
for any `C¹` unitary family `Y : ℝ → Matrix _ _ ℂ` on `[0, T]` with `Y 0 = 1`,
`HasDerivAt Y (I • (K t * Y t)) t`, where `K t = (c t : ℂ) • 1 + ∑ α ∈ S, K_term α t`
with `K_term α` continuous, Hermitian, supported on `Z α`, and `w : ℕ → ℝ` nondecreasing
submultiplicative (`w (a + b) ≤ w a * w b`, `0 ≤ w`), if for all `u ∈ [0, T]` and `z : Fin L`:
`∑ y : Fin L, w (ringDist L y z) * (4 * ∑ α ∈ S, if y ∈ Z α ∧ z ∈ Z α then opNorm (K_term α u) else 0) ≤ b`,
then for `A t = Y t * A₀ * (Y t)ᴴ` and all `t ∈ [0, T]`:
`∑ y : Fin L, w (ringDist L x y) * siteCommNorm D y (A t) ≤
  (∑ y : Fin L, w (ringDist L x y) * siteCommNorm D y A₀) * Real.exp (b * t)`. -/
theorem weighted_siteCommNorm_propagation {L : ℕ} (D : Fin L → ℕ) (hD : ∀ x, 0 < D x)
    {ι_term : Type*} (S : Finset ι_term)
    (Z : ι_term → Finset (Fin L))
    (K_term : ι_term → ℝ → Matrix ((x : Fin L) → Fin (D x)) ((x : Fin L) → Fin (D x)) ℂ)
    (c_scalar : ℝ → ℝ)
    {T : ℝ} (hT : 0 ≤ T)
    (hK_cont : ∀ α ∈ S, ContinuousOn (K_term α) (Set.Icc 0 T))
    (hK_supp : ∀ α ∈ S, ∀ u ∈ Set.Icc 0 T, IsSupportedOn D (Z α) (K_term α u))
    (hK_herm : ∀ α ∈ S, ∀ u ∈ Set.Icc 0 T, (K_term α u).IsHermitian)
    (Y : ℝ → Matrix ((x : Fin L) → Fin (D x)) ((x : Fin L) → Fin (D x)) ℂ)
    (hY0 : Y 0 = 1)
    (hY_unit : ∀ t ∈ Set.Icc 0 T, Y t * (Y t)ᴴ = 1 ∧ (Y t)ᴴ * Y t = 1)
    (hY_deriv : ∀ t ∈ Set.Icc 0 T,
      HasDerivAt Y (Complex.I • (((c_scalar t : ℂ) • 1 + ∑ α ∈ S, K_term α t) * Y t)) t)
    (w : ℕ → ℝ) (hw_nonneg : ∀ r, 0 ≤ w r) (hw_mono : Monotone w)
    (hw_submul : ∀ a b, w (a + b) ≤ w a * w b)
    {b : ℝ} (hb : 0 ≤ b)
    (hb_bound : ∀ u ∈ Set.Icc 0 T, ∀ z : Fin L,
      ∑ y : Fin L, w (ringDist L y z) *
        (4 * ∑ α ∈ S, if y ∈ Z α ∧ z ∈ Z α then opNorm (K_term α u) else 0) ≤ b)
    (x : Fin L)
    (A₀ : Matrix ((x : Fin L) → Fin (D x)) ((x : Fin L) → Fin (D x)) ℂ) :
    ∀ t ∈ Set.Icc 0 T,
      ∑ y : Fin L, w (ringDist L x y) * siteCommNorm D y (Y t * A₀ * (Y t)ᴴ) ≤
        (∑ y : Fin L, w (ringDist L x y) * siteCommNorm D y A₀) * Real.exp (b * t) := by
  let K : ℝ → Matrix ((x : Fin L) → Fin (D x)) ((x : Fin L) → Fin (D x)) ℂ :=
    fun t => (c_scalar t : ℂ) • 1 + ∑ α ∈ S, K_term α t
  let A : ℝ → Matrix ((x : Fin L) → Fin (D x)) ((x : Fin L) → Fin (D x)) ℂ :=
    fun t => Y t * A₀ * (Y t)ᴴ
  have hK_herm_all : ∀ t ∈ Set.Icc 0 T, (K t).IsHermitian := by
    intro t ht
    dsimp only [K]
    rw [Matrix.IsHermitian, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_one, Complex.star_def, Complex.conj_ofReal, Matrix.conjTranspose_sum]
    congr 1
    exact Finset.sum_congr rfl (fun α hα => (hK_herm α hα t ht).eq)
  have hY_cont : ContinuousOn Y (Set.Icc 0 T) :=
    fun t ht => (hY_deriv t ht).continuousAt.continuousWithinAt
  have hYstar_deriv : ∀ t ∈ Set.Icc 0 T,
      HasDerivAt (fun u => (Y u)ᴴ) (-Complex.I • ((Y t)ᴴ * K t)) t := by
    intro t ht
    have hd := hasDerivAt_conjTranspose (hY_deriv t ht)
    have hKeq : ((c_scalar t : ℂ) • (1 : Matrix _ _ ℂ) + ∑ α ∈ S, K_term α t)ᴴ = K t :=
      (hK_herm_all t ht).eq
    have hsimp : (Complex.I • (((c_scalar t : ℂ) • (1 : Matrix _ _ ℂ) + ∑ α ∈ S, K_term α t) * Y t))ᴴ =
        -Complex.I • ((Y t)ᴴ * K t) := by
      rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, hKeq]
      simp
    rwa [hsimp] at hd
  have hA_deriv : ∀ t ∈ Set.Icc 0 T,
      HasDerivAt A (Complex.I • (K t * A t - A t * K t)) t := by
    intro t ht
    have h1 : HasDerivAt (fun u => Y u * A₀) ((Complex.I • (K t * Y t)) * A₀) t :=
      (hY_deriv t ht).mul_const A₀
    have h2 : HasDerivAt (fun u => (Y u * A₀) * (Y u)ᴴ)
        ((Complex.I • (K t * Y t)) * A₀ * (Y t)ᴴ + Y t * A₀ * (-Complex.I • ((Y t)ᴴ * K t))) t :=
      h1.fun_mul (hYstar_deriv t ht)
    have hsimp :
        (Complex.I • (K t * Y t)) * A₀ * (Y t)ᴴ + Y t * A₀ * (-Complex.I • ((Y t)ᴴ * K t)) =
        Complex.I • (K t * A t - A t * K t) := by
      dsimp only [A]
      rw [Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, neg_smul, ← sub_eq_add_neg, ← smul_sub]
      congr 1
      simp only [Matrix.mul_assoc]
    rwa [hsimp] at h2
  have hA_cont : ContinuousOn A (Set.Icc 0 T) :=
    fun t ht => (hA_deriv t ht).continuousAt.continuousWithinAt
  -- Step 1: pointwise integral inequality for `siteCommNorm D y (A t)`.
  have hstep_y : ∀ y : Fin L, ∀ t ∈ Set.Icc 0 T,
      siteCommNorm D y (A t) ≤ siteCommNorm D y A₀ +
        ∫ u in (0 : ℝ)..t, ∑ z : Fin L,
          (4 * ∑ α ∈ S, if y ∈ Z α ∧ z ∈ Z α then opNorm (K_term α u) else 0) *
            siteCommNorm D z (A u) := by
    intro y t ht
    unfold siteCommNorm
    apply csSup_le
    · exact ⟨_, 1, by simp, by simp, rfl⟩
    · rintro r ⟨v, hv1, hv2, rfl⟩
      let U_y := embedSiteGeneral D y v
      have hUy_unit := embedSiteGeneral_unitary D y hv1 hv2
      let C : ℝ → Matrix ((x : Fin L) → Fin (D x)) ((x : Fin L) → Fin (D x)) ℂ :=
        fun u => A u * U_y - U_y * A u
      let B : ℝ → Matrix ((x : Fin L) → Fin (D x)) ((x : Fin L) → Fin (D x)) ℂ :=
        fun u => (Y u)ᴴ * C u * Y u
      -- Compute `B'(u) = -I • ((Y u)ᴴ * [A u, [K u, U_y]] * Y u)`.
      have hB_deriv : ∀ u ∈ Set.Icc 0 T,
          HasDerivAt B (-Complex.I • ((Y u)ᴴ *
            (A u * (K u * U_y - U_y * K u) - (K u * U_y - U_y * K u) * A u) * Y u)) u := by
        intro u hu
        have hC_d : HasDerivAt C
            ((Complex.I • (K u * A u - A u * K u)) * U_y -
              U_y * (Complex.I • (K u * A u - A u * K u))) u :=
          ((hA_deriv u hu).mul_const U_y).fun_sub ((hA_deriv u hu).const_mul U_y)
        have h1 := ((hYstar_deriv u hu).fun_mul hC_d).fun_mul (hY_deriv u hu)
        have hsimp :
            ((-Complex.I • ((Y u)ᴴ * K u)) * C u +
              (Y u)ᴴ * ((Complex.I • (K u * A u - A u * K u)) * U_y -
                U_y * (Complex.I • (K u * A u - A u * K u)))) * Y u +
            (Y u)ᴴ * C u * (Complex.I • (K u * Y u)) =
            -Complex.I • ((Y u)ᴴ *
              (A u * (K u * U_y - U_y * K u) - (K u * U_y - U_y * K u) * A u) * Y u) := by
          dsimp only [C]
          simp only [neg_smul, Matrix.neg_mul, Matrix.mul_neg, Matrix.smul_mul, Matrix.mul_smul,
            smul_sub, Matrix.add_mul, Matrix.sub_mul, Matrix.mul_add, Matrix.mul_sub,
            Matrix.mul_assoc]
          abel
        rwa [hsimp] at h1
      -- Rewrite `[K u, U_y]` as `∑ α ∈ S, if y ∈ Z α then [K_term α u, U_y] else 0`.
      have hKU_eq : ∀ u ∈ Set.Icc 0 T,
          K u * U_y - U_y * K u =
          ∑ α ∈ S, if y ∈ Z α then K_term α u * U_y - U_y * K_term α u else 0 := by
        intro u hu
        dsimp only [K]
        rw [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
          Matrix.one_mul, Matrix.mul_one, Finset.sum_mul, Finset.mul_sum]
        have hsub : ((c_scalar u : ℂ) • U_y + ∑ α ∈ S, K_term α u * U_y) -
            ((c_scalar u : ℂ) • U_y + ∑ α ∈ S, U_y * K_term α u) =
            ∑ α ∈ S, (K_term α u * U_y - U_y * K_term α u) := by
          rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
        rw [hsub]
        refine Finset.sum_congr rfl (fun α hα => ?_)
        by_cases hy : y ∈ Z α
        · simp [hy]
        · simp only [hy, ↓reduceIte]
          have hdisj : Disjoint (Z α) {y} := Finset.disjoint_singleton_right.mpr hy
          have hcomm := comm_of_disjoint_isSupportedOn hdisj (hK_supp α hα u hu)
            (isSupportedOn_embedSiteGeneral D y v)
          rw [hcomm, sub_self]
      -- Continuity of the integrand `B'`.
      let dB : ℝ → Matrix ((x : Fin L) → Fin (D x)) ((x : Fin L) → Fin (D x)) ℂ :=
        fun u => -Complex.I • ((Y u)ᴴ *
          (A u * (∑ α ∈ S, if y ∈ Z α then K_term α u * U_y - U_y * K_term α u else 0) -
           (∑ α ∈ S, if y ∈ Z α then K_term α u * U_y - U_y * K_term α u else 0) * A u) * Y u)
      have hdB_cont : ContinuousOn dB (Set.Icc 0 T) := by
        have hYstar_cont : ContinuousOn (fun u => (Y u)ᴴ) (Set.Icc 0 T) :=
          fun u hu => (hYstar_deriv u hu).continuousAt.continuousWithinAt
        have hsum_cont : ContinuousOn
            (fun u => ∑ α ∈ S, if y ∈ Z α then K_term α u * U_y - U_y * K_term α u else 0)
            (Set.Icc 0 T) := by
          refine continuousOn_finset_sum S (fun α hα => ?_)
          by_cases hy : y ∈ Z α
          · simp only [hy, ↓reduceIte]
            exact ((hK_cont α hα).mul continuousOn_const).sub (continuousOn_const.mul (hK_cont α hα))
          · simp only [hy, ↓reduceIte]; exact continuousOn_const
        exact continuousOn_const.fun_smul
          ((hYstar_cont.fun_mul ((hA_cont.fun_mul hsum_cont).fun_sub (hsum_cont.fun_mul hA_cont))).fun_mul hY_cont)
      have hB_deriv' : ∀ u ∈ Set.Icc 0 T, HasDerivAt B (dB u) u := by
        intro u hu
        have h1 := hB_deriv u hu
        rwa [hKU_eq u hu] at h1
      have hftc : ∫ u in (0 : ℝ)..t, dB u = B t - B 0 :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun u hu => hB_deriv' u (Set.uIcc_subset_Icc ⟨le_rfl, hT⟩ ht hu))
          ((hdB_cont.mono (Set.uIcc_subset_Icc ⟨le_rfl, hT⟩ ht)).intervalIntegrable)
      have hBt_norm : opNorm (C t) ≤ opNorm (C 0) + opNorm (B t - B 0) := by
        have h1 : opNorm (B t) = opNorm (C t) := by
          dsimp only [B]
          have hu := hY_unit t ht
          have hYstar1 : (Y t)ᴴ * ((Y t)ᴴ)ᴴ = 1 := by rw [Matrix.conjTranspose_conjTranspose]; exact hu.2
          have hYstar2 : ((Y t)ᴴ)ᴴ * (Y t)ᴴ = 1 := by rw [Matrix.conjTranspose_conjTranspose]; exact hu.1
          rw [opNorm_mul_unitary_right hu.1 hu.2, opNorm_mul_unitary_left hYstar1 hYstar2]
        have h0 : B 0 = C 0 := by simp [B, hY0]
        rw [← h1, ← h0]
        have hsplit : B t = B 0 + (B t - B 0) := by abel
        conv_lhs => rw [hsplit]
        exact opNorm_add_le _ _
      have hC0_le : opNorm (C 0) ≤ siteCommNorm D y A₀ := by
        have hA0 : A 0 = A₀ := by simp [A, hY0]
        simpa [C, U_y, hA0] using le_siteCommNorm D y A₀ hv1 hv2
      have hnorm_int : opNorm (B t - B 0) ≤ ∫ u in (0 : ℝ)..t, opNorm (dB u) := by
        rw [← hftc, ← l2_norm_eq_opNorm]
        have h := intervalIntegral.norm_integral_le_integral_norm (μ := volume) (f := dB) ht.1
        simpa [l2_norm_eq_opNorm] using h
      have hdB_bound : ∀ u ∈ Set.Icc 0 t,
          opNorm (dB u) ≤ ∑ z : Fin L,
            (4 * ∑ α ∈ S, if y ∈ Z α ∧ z ∈ Z α then opNorm (K_term α u) else 0) *
              siteCommNorm D z (A u) := by
        intro u hu
        have huT : u ∈ Set.Icc 0 T := ⟨hu.1, le_trans hu.2 ht.2⟩
        have hYu := hY_unit u huT
        have hYstar1 : (Y u)ᴴ * ((Y u)ᴴ)ᴴ = 1 := by rw [Matrix.conjTranspose_conjTranspose]; exact hYu.2
        have hYstar2 : ((Y u)ᴴ)ᴴ * (Y u)ᴴ = 1 := by rw [Matrix.conjTranspose_conjTranspose]; exact hYu.1
        dsimp only [dB]
        rw [opNorm_smul, norm_neg, Complex.norm_I, one_mul,
          opNorm_mul_unitary_right hYu.1 hYu.2, opNorm_mul_unitary_left hYstar1 hYstar2]
        rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
        refine le_trans (opNorm_sum_le _ _) ?_
        have hterm : ∀ α ∈ S,
            opNorm (A u * (if y ∈ Z α then K_term α u * U_y - U_y * K_term α u else 0) -
              (if y ∈ Z α then K_term α u * U_y - U_y * K_term α u else 0) * A u) ≤
            ∑ z : Fin L,
              (if y ∈ Z α ∧ z ∈ Z α then 4 * opNorm (K_term α u) * siteCommNorm D z (A u) else 0) := by
          intro α hα
          by_cases hy : y ∈ Z α
          · simp only [hy, ↓reduceIte, true_and]
            have hT_supp : IsSupportedOn D (Z α) (K_term α u * U_y - U_y * K_term α u) := by
              have hUy_supp : IsSupportedOn D (Z α) U_y :=
                isSupportedOn_mono (Finset.singleton_subset_iff.mpr hy)
                  (isSupportedOn_embedSiteGeneral D y v)
              exact isSupportedOn_sub
                (isSupportedOn_mul (hK_supp α hα u huT) hUy_supp)
                (isSupportedOn_mul hUy_supp (hK_supp α hα u huT))
            have hcomm_b := opNorm_comm_le_of_isSupportedOn D hD (Z α) (A u) _ hT_supp
            have hT_norm : opNorm (K_term α u * U_y - U_y * K_term α u) ≤ 2 * opNorm (K_term α u) := by
              calc opNorm (K_term α u * U_y - U_y * K_term α u)
                  ≤ opNorm (K_term α u * U_y) + opNorm (U_y * K_term α u) := opNorm_sub_le _ _
                _ = opNorm (K_term α u) + opNorm (K_term α u) := by
                    rw [opNorm_mul_unitary_right hUy_unit.1 hUy_unit.2,
                      opNorm_mul_unitary_left hUy_unit.1 hUy_unit.2]
                _ = 2 * opNorm (K_term α u) := by ring
            have h1 : 2 * opNorm (K_term α u * U_y - U_y * K_term α u) *
                ∑ z ∈ Z α, siteCommNorm D z (A u) ≤
                (4 * opNorm (K_term α u)) * ∑ z ∈ Z α, siteCommNorm D z (A u) := by
              have hsum_nn : 0 ≤ ∑ z ∈ Z α, siteCommNorm D z (A u) :=
                Finset.sum_nonneg (fun z _ => siteCommNorm_nonneg D z (A u))
              have hmul := mul_le_mul_of_nonneg_right hT_norm (by linarith : (0 : ℝ) ≤ 2)
              nlinarith
            have h2 := le_trans hcomm_b h1
            rw [Finset.mul_sum] at h2
            rw [← Finset.sum_filter]
            simpa [Finset.filter_mem_eq_inter] using h2
          · simp [hy, opNorm_zero]
        refine le_trans (Finset.sum_le_sum hterm) ?_
        rw [Finset.sum_comm]
        refine Finset.sum_le_sum (fun z _ => ?_)
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_le_sum (fun α _ => ?_)
        split_ifs <;> ring_nf <;> linarith
      have hrhs_cont : ContinuousOn (fun u => ∑ z : Fin L,
          (4 * ∑ α ∈ S, if y ∈ Z α ∧ z ∈ Z α then opNorm (K_term α u) else 0) *
            siteCommNorm D z (A u)) (Set.Icc 0 T) := by
        refine continuousOn_finset_sum Finset.univ (fun z _ => ?_)
        refine (continuousOn_const.mul (continuousOn_finset_sum S (fun α hα => ?_))).mul
          (continuousOn_siteCommNorm D z hA_cont)
        by_cases hcond : y ∈ Z α ∧ z ∈ Z α
        · simp only [hcond, ↓reduceIte]
          have hnorm_c : ContinuousOn (fun u => ‖K_term α u‖) (Set.Icc 0 T) := (hK_cont α hα).norm
          simpa [l2_norm_eq_opNorm] using hnorm_c
        · simp only [hcond, ↓reduceIte]; exact continuousOn_const
      have hint_le : ∫ u in (0 : ℝ)..t, opNorm (dB u) ≤
          ∫ u in (0 : ℝ)..t, ∑ z : Fin L,
            (4 * ∑ α ∈ S, if y ∈ Z α ∧ z ∈ Z α then opNorm (K_term α u) else 0) *
              siteCommNorm D z (A u) := by
        refine intervalIntegral.integral_mono_on ht.1 ?_ ?_ hdB_bound
        · have hnorm_c : ContinuousOn (fun u => ‖dB u‖) (Set.Icc 0 t) :=
            (hdB_cont.mono (Set.Icc_subset_Icc_right ht.2)).norm
          simpa [l2_norm_eq_opNorm] using hnorm_c.intervalIntegrable_of_Icc ht.1
        · exact (hrhs_cont.mono (Set.Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
      change opNorm (C t) ≤ _
      exact le_trans hBt_norm (add_le_add hC0_le (le_trans hnorm_int hint_le))
  -- Step 2: sum over `y` with weight `w (ringDist L x y)` and apply `gronwall_integral`.
  let Sfun : ℝ → ℝ := fun t => ∑ y : Fin L, w (ringDist L x y) * siteCommNorm D y (A t)
  have hS_cont : ContinuousOn Sfun (Set.Icc 0 T) :=
    continuousOn_finset_sum Finset.univ (fun y _ =>
      continuousOn_const.mul (continuousOn_siteCommNorm D y hA_cont))
  have hS_ineq : ∀ t ∈ Set.Icc 0 T, Sfun t ≤ Sfun 0 + ∫ u in (0 : ℝ)..t, b * Sfun u := by
    intro t ht
    have hA0 : A 0 = A₀ := by simp [A, hY0]
    have hsum_step : Sfun t ≤
        Sfun 0 + ∑ y : Fin L, w (ringDist L x y) *
          ∫ u in (0 : ℝ)..t, ∑ z : Fin L,
            (4 * ∑ α ∈ S, if y ∈ Z α ∧ z ∈ Z α then opNorm (K_term α u) else 0) *
              siteCommNorm D z (A u) := by
      dsimp only [Sfun]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum (fun y _ => ?_)
      have hmul := mul_le_mul_of_nonneg_left (hstep_y y t ht) (hw_nonneg (ringDist L x y))
      simpa [hA0, mul_add] using hmul
    have hcont_term : ∀ y : Fin L, ContinuousOn (fun u =>
        w (ringDist L x y) * ∑ z : Fin L,
          (4 * ∑ α ∈ S, if y ∈ Z α ∧ z ∈ Z α then opNorm (K_term α u) else 0) *
            siteCommNorm D z (A u)) (Set.Icc 0 T) := by
      intro y
      refine continuousOn_const.mul (continuousOn_finset_sum Finset.univ (fun z _ => ?_))
      refine (continuousOn_const.mul (continuousOn_finset_sum S (fun α hα => ?_))).mul
        (continuousOn_siteCommNorm D z hA_cont)
      by_cases hcond : y ∈ Z α ∧ z ∈ Z α
      · simp only [hcond, ↓reduceIte]
        simpa [l2_norm_eq_opNorm] using (hK_cont α hα).norm
      · simp only [hcond, ↓reduceIte]; exact continuousOn_const
    have hswap :
        ∑ y : Fin L, w (ringDist L x y) *
          ∫ u in (0 : ℝ)..t, ∑ z : Fin L,
            (4 * ∑ α ∈ S, if y ∈ Z α ∧ z ∈ Z α then opNorm (K_term α u) else 0) *
              siteCommNorm D z (A u) =
        ∫ u in (0 : ℝ)..t, ∑ y : Fin L, w (ringDist L x y) *
          ∑ z : Fin L,
            (4 * ∑ α ∈ S, if y ∈ Z α ∧ z ∈ Z α then opNorm (K_term α u) else 0) *
              siteCommNorm D z (A u) := by
      simp_rw [← intervalIntegral.integral_const_mul]
      rw [← intervalIntegral.integral_finset_sum]
      intro y _
      exact ((hcont_term y).mono (Set.Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
    rw [hswap] at hsum_step
    refine le_trans hsum_step (add_le_add_right ?_ _)
    refine intervalIntegral.integral_mono_on ht.1 ?_ ?_ ?_
    · exact ((continuousOn_finset_sum Finset.univ (fun y _ => hcont_term y)).mono
        (Set.Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
    · exact ((continuousOn_const.mul hS_cont).mono
        (Set.Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
    · intro u hu
      have huT : u ∈ Set.Icc 0 T := ⟨hu.1, le_trans hu.2 ht.2⟩
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      dsimp only [Sfun]
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum (fun z _ => ?_)
      have hterm_le : ∀ y : Fin L,
          w (ringDist L x y) *
            ((∑ α ∈ S, 4 * (if y ∈ Z α ∧ z ∈ Z α then opNorm (K_term α u) else 0)) *
              siteCommNorm D z (A u)) ≤
          (w (ringDist L y z) *
            (4 * ∑ α ∈ S, if y ∈ Z α ∧ z ∈ Z α then opNorm (K_term α u) else 0)) *
            (w (ringDist L x z) * siteCommNorm D z (A u)) := by
        intro y
        rw [← Finset.mul_sum]
        have htri : w (ringDist L x y) ≤ w (ringDist L x z) * w (ringDist L y z) := by
          calc w (ringDist L x y)
              ≤ w (ringDist L x z + ringDist L z y) := hw_mono (ringDist_triangle L x z y)
            _ ≤ w (ringDist L x z) * w (ringDist L z y) := hw_submul _ _
            _ = w (ringDist L x z) * w (ringDist L y z) := by rw [ringDist_comm L z y]
        have hR_nn : 0 ≤ 4 * ∑ α ∈ S, if y ∈ Z α ∧ z ∈ Z α then opNorm (K_term α u) else 0 := by
          refine mul_nonneg (by norm_num) (Finset.sum_nonneg (fun α _ => ?_))
          split_ifs
          · exact opNorm_nonneg _
          · exact le_rfl
        have hc_nn : 0 ≤ siteCommNorm D z (A u) := siteCommNorm_nonneg D z (A u)
        have hmul := mul_le_mul_of_nonneg_right htri (mul_nonneg hR_nn hc_nn)
        linarith
      refine le_trans (Finset.sum_le_sum (fun y _ => hterm_le y)) ?_
      rw [← Finset.sum_mul]
      have hws_nn : 0 ≤ w (ringDist L x z) * siteCommNorm D z (A u) :=
        mul_nonneg (hw_nonneg _) (siteCommNorm_nonneg D z (A u))
      have hb_z := hb_bound u huT z
      have hmul := mul_le_mul_of_nonneg_right hb_z hws_nn
      linarith
  intro t ht
  have hgron := gronwall_integral hb hT hS_cont hS_ineq t ht
  have hA0 : A 0 = A₀ := by simp [A, hY0]
  simpa [Sfun, A, hA0] using hgron

/-! ### Part 6: Spectral Heisenberg evolution `exp(i t H)`, Duhamel Lipschitz bound & Eq. (7) -/

/-- Spectral unitary time-evolution operator `exp(i t H)` for a Hermitian matrix `H`. -/
noncomputable def heisenbergUnitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (t : ℝ) : Matrix ι ι ℂ :=
  (hH.eigenvectorUnitary : Matrix ι ι ℂ) *
    Matrix.diagonal (fun j => Complex.exp (Complex.I * (t : ℂ) * (hH.eigenvalues j : ℂ))) *
    (hH.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ

/-- Heisenberg time evolution `τ_t(A) = exp(i t H) A exp(-i t H)`. -/
noncomputable def heisenbergEvol {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (t : ℝ) (A : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  heisenbergUnitary hH t * A * (heisenbergUnitary hH t)ᴴ

theorem heisenbergUnitary_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) :
    heisenbergUnitary hH 0 = 1 := by
  unfold heisenbergUnitary
  have hdiag : Matrix.diagonal (fun j : ι => Complex.exp (Complex.I * ((0 : ℝ) : ℂ) * (hH.eigenvalues j : ℂ))) = 1 := by
    ext i j; simp [Matrix.diagonal, Matrix.one_apply]
  rw [hdiag, Matrix.mul_one]
  exact Matrix.mem_unitaryGroup_iff.mp hH.eigenvectorUnitary.property

theorem heisenbergUnitary_conjTranspose {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (t : ℝ) :
    (heisenbergUnitary hH t)ᴴ = heisenbergUnitary hH (-t) := by
  unfold heisenbergUnitary
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.mul_assoc]
  congr 1; congr 1
  ext i j
  simp only [Matrix.conjTranspose_apply, Matrix.diagonal_apply]
  split_ifs with h1 h2 h2
  · subst h1
    rw [Complex.star_def, ← Complex.exp_conj]
    congr 1; simp [map_mul]
  · exact absurd h1.symm h2
  · exact absurd h2.symm h1
  · exact star_zero ℂ

theorem heisenbergUnitary_unitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (t : ℝ) :
    heisenbergUnitary hH t * (heisenbergUnitary hH t)ᴴ = 1 ∧
    (heisenbergUnitary hH t)ᴴ * heisenbergUnitary hH t = 1 := by
  let U : Matrix ι ι ℂ := (hH.eigenvectorUnitary : Matrix ι ι ℂ)
  have hU1 : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hH.eigenvectorUnitary.property
  have hU2 : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.property
  have hdiag_mul :
      Matrix.diagonal (fun j => Complex.exp (Complex.I * (t : ℂ) * (hH.eigenvalues j : ℂ))) *
      Matrix.diagonal (fun j => Complex.exp (Complex.I * ((-t : ℝ) : ℂ) * (hH.eigenvalues j : ℂ))) = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    simp only [Matrix.diagonal_apply, Matrix.one_apply]
    split_ifs with h
    · rw [← Complex.exp_add]; push_cast
      have : Complex.I * (t : ℂ) * (hH.eigenvalues i : ℂ) +
          Complex.I * -(t : ℂ) * (hH.eigenvalues i : ℂ) = 0 := by ring
      rw [this, Complex.exp_zero]
    · rfl
  have hdiag_mul' :
      Matrix.diagonal (fun j => Complex.exp (Complex.I * ((-t : ℝ) : ℂ) * (hH.eigenvalues j : ℂ))) *
      Matrix.diagonal (fun j => Complex.exp (Complex.I * (t : ℂ) * (hH.eigenvalues j : ℂ))) = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    simp only [Matrix.diagonal_apply, Matrix.one_apply]
    split_ifs with h
    · rw [← Complex.exp_add]; push_cast
      have : Complex.I * -(t : ℂ) * (hH.eigenvalues i : ℂ) +
          Complex.I * (t : ℂ) * (hH.eigenvalues i : ℂ) = 0 := by ring
      rw [this, Complex.exp_zero]
    · rfl
  rw [heisenbergUnitary_conjTranspose hH t]
  unfold heisenbergUnitary
  change U * Matrix.diagonal _ * Uᴴ * (U * Matrix.diagonal _ * Uᴴ) = 1 ∧
         U * Matrix.diagonal _ * Uᴴ * (U * Matrix.diagonal _ * Uᴴ) = 1
  constructor
  · calc U * Matrix.diagonal (fun j => Complex.exp (Complex.I * (t : ℂ) * (hH.eigenvalues j : ℂ))) * Uᴴ *
          (U * Matrix.diagonal (fun j => Complex.exp (Complex.I * ((-t : ℝ) : ℂ) * (hH.eigenvalues j : ℂ))) * Uᴴ)
        = U * (Matrix.diagonal (fun j => Complex.exp (Complex.I * (t : ℂ) * (hH.eigenvalues j : ℂ))) *
            (Uᴴ * U) *
            Matrix.diagonal (fun j => Complex.exp (Complex.I * ((-t : ℝ) : ℂ) * (hH.eigenvalues j : ℂ)))) * Uᴴ := by
            simp only [Matrix.mul_assoc]
      _ = U * 1 * Uᴴ := by rw [hU2, Matrix.mul_one, hdiag_mul]
      _ = 1 := by rw [Matrix.mul_one, hU1]
  · calc U * Matrix.diagonal (fun j => Complex.exp (Complex.I * ((-t : ℝ) : ℂ) * (hH.eigenvalues j : ℂ))) * Uᴴ *
          (U * Matrix.diagonal (fun j => Complex.exp (Complex.I * (t : ℂ) * (hH.eigenvalues j : ℂ))) * Uᴴ)
        = U * (Matrix.diagonal (fun j => Complex.exp (Complex.I * ((-t : ℝ) : ℂ) * (hH.eigenvalues j : ℂ))) *
            (Uᴴ * U) *
            Matrix.diagonal (fun j => Complex.exp (Complex.I * (t : ℂ) * (hH.eigenvalues j : ℂ)))) * Uᴴ := by
            simp only [Matrix.mul_assoc]
      _ = U * 1 * Uᴴ := by rw [hU2, Matrix.mul_one, hdiag_mul']
      _ = 1 := by rw [Matrix.mul_one, hU1]

theorem hasDerivAt_heisenbergUnitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (t : ℝ) :
    HasDerivAt (heisenbergUnitary hH) (Complex.I • (H * heisenbergUnitary hH t)) t := by
  let U : Matrix ι ι ℂ := (hH.eigenvectorUnitary : Matrix ι ι ℂ)
  have hU2 : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.property
  let E : ι → Matrix ι ι ℂ := fun j => U * Matrix.single j j 1 * Uᴴ
  have hdecomp : ∀ u : ℝ, heisenbergUnitary hH u =
      ∑ j : ι, Complex.exp (Complex.I * (u : ℂ) * (hH.eigenvalues j : ℂ)) • E j := by
    intro u
    unfold heisenbergUnitary
    have hdiag : Matrix.diagonal (fun j : ι => Complex.exp (Complex.I * (u : ℂ) * (hH.eigenvalues j : ℂ))) =
        ∑ j : ι, Complex.exp (Complex.I * (u : ℂ) * (hH.eigenvalues j : ℂ)) • Matrix.single j j (1 : ℂ) := by
      ext a b
      simp only [Matrix.diagonal_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul]
      rw [Finset.sum_eq_single a]
      · by_cases hab : a = b <;> simp [hab]
      · intro j _ hja; simp [hja]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    rw [hdiag, Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    dsimp only [E, U]
    rw [Matrix.mul_smul, Matrix.smul_mul]
  have hfun_eq : heisenbergUnitary hH =
      fun u : ℝ => ∑ j : ι, Complex.exp (Complex.I * (u : ℂ) * (hH.eigenvalues j : ℂ)) • E j :=
    funext hdecomp
  have hterm : ∀ j : ι, HasDerivAt
      (fun u : ℝ => Complex.exp (Complex.I * (u : ℂ) * (hH.eigenvalues j : ℂ)) • E j)
      ((Complex.exp (Complex.I * (t : ℂ) * (hH.eigenvalues j : ℂ)) *
        (Complex.I * (hH.eigenvalues j : ℂ))) • E j) t := by
    intro j
    have hlin : HasDerivAt (fun u : ℝ => Complex.I * (u : ℂ) * (hH.eigenvalues j : ℂ))
        (Complex.I * (hH.eigenvalues j : ℂ)) t := by
      have h1 : HasDerivAt (fun u : ℝ => (u : ℂ)) (1 : ℂ) t := Complex.ofRealCLM.hasDerivAt
      have h2 := h1.const_mul Complex.I
      have h3 := h2.mul_const (hH.eigenvalues j : ℂ)
      simpa using h3
    have hexp : HasDerivAt (fun u : ℝ => Complex.exp (Complex.I * (u : ℂ) * (hH.eigenvalues j : ℂ)))
        (Complex.exp (Complex.I * (t : ℂ) * (hH.eigenvalues j : ℂ)) *
          (Complex.I * (hH.eigenvalues j : ℂ))) t := hlin.cexp
    exact hexp.smul_const (E j)
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) (fun j _ => hterm j)
  have hrhs :
      ∑ j : ι, (Complex.exp (Complex.I * (t : ℂ) * (hH.eigenvalues j : ℂ)) *
        (Complex.I * (hH.eigenvalues j : ℂ))) • E j =
      Complex.I • (H * heisenbergUnitary hH t) := by
    have hspec : H = U * Matrix.diagonal (fun j => ((hH.eigenvalues j : ℝ) : ℂ)) * Uᴴ := by
      simpa [U, Unitary.conjStarAlgAut_apply, Function.comp_def, Matrix.star_eq_conjTranspose]
        using hH.spectral_theorem
    have hHmul : Complex.I • (H * heisenbergUnitary hH t) =
        U * Matrix.diagonal (fun j =>
          Complex.exp (Complex.I * (t : ℂ) * (hH.eigenvalues j : ℂ)) *
            (Complex.I * (hH.eigenvalues j : ℂ))) * Uᴴ := by
      have hHt : H * heisenbergUnitary hH t =
          (U * Matrix.diagonal (fun j => ((hH.eigenvalues j : ℝ) : ℂ)) * Uᴴ) *
            (U * Matrix.diagonal (fun j => Complex.exp (Complex.I * (t : ℂ) * (hH.eigenvalues j : ℂ))) * Uᴴ) := by
        rw [← hspec]; rfl
      rw [hHt]
      calc Complex.I • (U * Matrix.diagonal (fun j => ((hH.eigenvalues j : ℝ) : ℂ)) * Uᴴ *
            (U * Matrix.diagonal (fun j => Complex.exp (Complex.I * (t : ℂ) * (hH.eigenvalues j : ℂ))) * Uᴴ))
          = Complex.I • (U * (Matrix.diagonal (fun j => ((hH.eigenvalues j : ℝ) : ℂ)) * (Uᴴ * U) *
              Matrix.diagonal (fun j => Complex.exp (Complex.I * (t : ℂ) * (hH.eigenvalues j : ℂ)))) * Uᴴ) := by
            simp only [Matrix.mul_assoc]
        _ = U * (Complex.I • (Matrix.diagonal (fun j => ((hH.eigenvalues j : ℝ) : ℂ)) *
              Matrix.diagonal (fun j => Complex.exp (Complex.I * (t : ℂ) * (hH.eigenvalues j : ℂ))))) * Uᴴ := by
            rw [hU2, Matrix.mul_one, ← Matrix.smul_mul, ← Matrix.mul_smul]
        _ = _ := by
            congr 1; congr 1
            rw [Matrix.diagonal_mul_diagonal]
            ext a b
            simp only [Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul]
            split_ifs <;> ring
    rw [hHmul]
    have hdiag : Matrix.diagonal (fun j : ι =>
        Complex.exp (Complex.I * (t : ℂ) * (hH.eigenvalues j : ℂ)) *
          (Complex.I * (hH.eigenvalues j : ℂ))) =
        ∑ j : ι, (Complex.exp (Complex.I * (t : ℂ) * (hH.eigenvalues j : ℂ)) *
          (Complex.I * (hH.eigenvalues j : ℂ))) • Matrix.single j j (1 : ℂ) := by
      ext a b
      simp only [Matrix.diagonal_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul]
      rw [Finset.sum_eq_single a]
      · by_cases hab : a = b <;> simp [hab]
      · intro j _ hja; simp [hja]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    rw [hdiag, Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    dsimp only [E, U]
    rw [Matrix.mul_smul, Matrix.smul_mul]
  rw [← hfun_eq, hrhs] at hsum
  exact hsum

/-- Duhamel Lipschitz bound in `H`: `opNorm (exp(i t H₁) - exp(i t H₂)) ≤ |t| * opNorm (H₁ - H₂)`. -/
theorem opNorm_heisenbergUnitary_sub_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H₁ H₂ : Matrix ι ι ℂ} (hH₁ : H₁.IsHermitian) (hH₂ : H₂.IsHermitian) (t : ℝ) :
    opNorm (heisenbergUnitary hH₁ t - heisenbergUnitary hH₂ t) ≤ |t| * opNorm (H₁ - H₂) := by
  let Z : ℝ → Matrix ι ι ℂ := fun u => (heisenbergUnitary hH₁ u)ᴴ * heisenbergUnitary hH₂ u
  let dZ : ℝ → Matrix ι ι ℂ := fun u =>
    Complex.I • ((heisenbergUnitary hH₁ u)ᴴ * (H₂ - H₁) * heisenbergUnitary hH₂ u)
  have hZ_deriv : ∀ u : ℝ, HasDerivAt Z (dZ u) u := by
    intro u
    have h1 : HasDerivAt (fun s => (heisenbergUnitary hH₁ s)ᴴ)
        (-Complex.I • ((heisenbergUnitary hH₁ u)ᴴ * H₁)) u := by
      have hd := hasDerivAt_conjTranspose (hasDerivAt_heisenbergUnitary hH₁ u)
      have hsimp : (Complex.I • (H₁ * heisenbergUnitary hH₁ u))ᴴ =
          -Complex.I • ((heisenbergUnitary hH₁ u)ᴴ * H₁) := by
        rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, hH₁.eq]
        simp
      simpa [hsimp] using hd
    have h2 := hasDerivAt_heisenbergUnitary hH₂ u
    have hmul := h1.fun_mul h2
    have hsimp :
        (-Complex.I • ((heisenbergUnitary hH₁ u)ᴴ * H₁)) * heisenbergUnitary hH₂ u +
        (heisenbergUnitary hH₁ u)ᴴ * (Complex.I • (H₂ * heisenbergUnitary hH₂ u)) = dZ u := by
      dsimp only [dZ]
      rw [neg_smul, Matrix.neg_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_sub,
        Matrix.sub_mul, smul_sub, Matrix.mul_assoc, Matrix.mul_assoc]
      abel
    rwa [hsimp] at hmul
  have hdZ_cont : Continuous dZ := by
    have h1 : Continuous (fun u => (heisenbergUnitary hH₁ u)ᴴ) :=
      continuous_iff_continuousAt.mpr (fun u => (hasDerivAt_conjTranspose (hasDerivAt_heisenbergUnitary hH₁ u)).continuousAt)
    have h2 : Continuous (heisenbergUnitary hH₂) :=
      continuous_iff_continuousAt.mpr (fun u => (hasDerivAt_heisenbergUnitary hH₂ u).continuousAt)
    exact continuous_const.fun_smul ((h1.fun_mul continuous_const).fun_mul h2)
  have hftc : ∫ u in (0 : ℝ)..t, dZ u = Z t - Z 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hZ_deriv u)
      (hdZ_cont.intervalIntegrable 0 t)
  have hdZ_norm : ∀ u : ℝ, ‖dZ u‖ = opNorm (H₁ - H₂) := by
    intro u
    rw [l2_norm_eq_opNorm]
    dsimp only [dZ]
    have hu1 := heisenbergUnitary_unitary hH₁ u
    have hu2 := heisenbergUnitary_unitary hH₂ u
    have h1s : (heisenbergUnitary hH₁ u)ᴴ * ((heisenbergUnitary hH₁ u)ᴴ)ᴴ = 1 := by
      rw [Matrix.conjTranspose_conjTranspose]; exact hu1.2
    have h2s : ((heisenbergUnitary hH₁ u)ᴴ)ᴴ * (heisenbergUnitary hH₁ u)ᴴ = 1 := by
      rw [Matrix.conjTranspose_conjTranspose]; exact hu1.1
    rw [opNorm_smul, Complex.norm_I, one_mul, opNorm_mul_unitary_right hu2.1 hu2.2,
      opNorm_mul_unitary_left h1s h2s, ← neg_sub H₁ H₂, opNorm_neg]
  have hZ_bound : opNorm (Z t - Z 0) ≤ |t| * opNorm (H₁ - H₂) := by
    rw [← hftc, ← l2_norm_eq_opNorm]
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (C := opNorm (H₁ - H₂))
      (f := dZ) (a := 0) (b := t) (fun u _ => le_of_eq (hdZ_norm u))
    simpa [mul_comm] using h
  have heq : heisenbergUnitary hH₁ t - heisenbergUnitary hH₂ t =
      -(heisenbergUnitary hH₁ t * (Z t - Z 0)) := by
    have hZ0 : Z 0 = 1 := by simp [Z, heisenbergUnitary_zero]
    have hu1 := heisenbergUnitary_unitary hH₁ t
    rw [hZ0, Matrix.mul_sub, Matrix.mul_one]
    dsimp only [Z]
    rw [← Matrix.mul_assoc, hu1.1, Matrix.one_mul, neg_sub]
  rw [heq, opNorm_neg]
  have hu1 := heisenbergUnitary_unitary hH₁ t
  rwa [opNorm_mul_unitary_left hu1.1 hu1.2]

theorem opNorm_heisenbergEvol_sub_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H₁ H₂ : Matrix ι ι ℂ} (hH₁ : H₁.IsHermitian) (hH₂ : H₂.IsHermitian)
    (t : ℝ) (A : Matrix ι ι ℂ) :
    opNorm (heisenbergEvol hH₁ t A - heisenbergEvol hH₂ t A) ≤
      2 * |t| * opNorm (H₁ - H₂) * opNorm A := by
  let U₁ := heisenbergUnitary hH₁ t
  let U₂ := heisenbergUnitary hH₂ t
  have hu1 := heisenbergUnitary_unitary hH₁ t
  have hu2 := heisenbergUnitary_unitary hH₂ t
  have hsplit : U₁ * A * U₁ᴴ - U₂ * A * U₂ᴴ =
      (U₁ - U₂) * A * U₁ᴴ + U₂ * A * (U₁ - U₂)ᴴ := by
    rw [Matrix.conjTranspose_sub, Matrix.sub_mul, Matrix.sub_mul, Matrix.mul_sub]; abel
  change opNorm (U₁ * A * U₁ᴴ - U₂ * A * U₂ᴴ) ≤ _
  rw [hsplit]
  have h1 : opNorm ((U₁ - U₂) * A * U₁ᴴ) ≤ opNorm (U₁ - U₂) * opNorm A := by
    have h1s : U₁ᴴ * (U₁ᴴ)ᴴ = 1 := by rw [Matrix.conjTranspose_conjTranspose]; exact hu1.2
    have h2s : (U₁ᴴ)ᴴ * U₁ᴴ = 1 := by rw [Matrix.conjTranspose_conjTranspose]; exact hu1.1
    rw [opNorm_mul_unitary_right h1s h2s]
    exact opNorm_mul_le _ _
  have h2 : opNorm (U₂ * A * (U₁ - U₂)ᴴ) ≤ opNorm (U₁ - U₂) * opNorm A := by
    rw [Matrix.mul_assoc, opNorm_mul_unitary_left hu2.1 hu2.2]
    calc opNorm (A * (U₁ - U₂)ᴴ) ≤ opNorm A * opNorm (U₁ - U₂)ᴴ := opNorm_mul_le _ _
      _ = opNorm (U₁ - U₂) * opNorm A := by rw [opNorm_conjTranspose, mul_comm]
  have hU := opNorm_heisenbergUnitary_sub_le hH₁ hH₂ t
  have hnn := opNorm_nonneg A
  calc opNorm ((U₁ - U₂) * A * U₁ᴴ + U₂ * A * (U₁ - U₂)ᴴ)
      ≤ opNorm ((U₁ - U₂) * A * U₁ᴴ) + opNorm (U₂ * A * (U₁ - U₂)ᴴ) := opNorm_add_le _ _
    _ ≤ opNorm (U₁ - U₂) * opNorm A + opNorm (U₁ - U₂) * opNorm A := add_le_add h1 h2
    _ = 2 * opNorm (U₁ - U₂) * opNorm A := by ring
    _ ≤ 2 * (|t| * opNorm (H₁ - H₂)) * opNorm A :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hU (by norm_num)) hnn
    _ = 2 * |t| * opNorm (H₁ - H₂) * opNorm A := by ring

theorem opNorm_heisenbergEvol {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (t : ℝ) (A : Matrix ι ι ℂ) :
    opNorm (heisenbergEvol hH t A) = opNorm A := by
  have hu := heisenbergUnitary_unitary hH t
  exact opNorm_conj_unitary hu.1 hu.2 A

/-- Auxiliary bound `(1 + d)^7 * exp(-d / 2) ≤ 2 * 128 * 5040` for all `d : ℕ`. -/
theorem pow7_mul_exp_neg_half_le (d : ℕ) :
    ((1 + (d : ℝ)) ^ 7) * Real.exp (-((d : ℝ) / 2)) ≤ 2 * 128 * 5040 := by
  let u : ℝ := (1 + (d : ℝ)) / 2
  have hu_pos : 0 < u := by positivity
  have hexp_ge : u ^ 7 / (Nat.factorial 7 : ℝ) ≤ Real.exp u := by
    have h := Real.sum_le_exp_of_nonneg (le_of_lt hu_pos) 8
    have hterm : u ^ 7 / (Nat.factorial 7 : ℝ) ≤ ∑ i ∈ Finset.range 8, u ^ i / (Nat.factorial i : ℝ) :=
      Finset.single_le_sum (f := fun i => u ^ i / (Nat.factorial i : ℝ))
        (fun i _ => by positivity) (Finset.mem_range.mpr (by omega))
    exact le_trans hterm h
  have hfac : (Nat.factorial 7 : ℝ) = 5040 := by norm_num [Nat.factorial]
  rw [hfac] at hexp_ge
  have hu_le : u ^ 7 * Real.exp (-u) ≤ 5040 := by
    have hmul := mul_le_mul_of_nonneg_right hexp_ge (le_of_lt (Real.exp_pos (-u)))
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hmul
    have : u ^ 7 * Real.exp (-u) / 5040 ≤ 1 := by linarith
    linarith
  have hehalf : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    have h1 : Real.exp 1 ≤ 3 := le_of_lt (lt_trans Real.exp_one_lt_d9 (by norm_num))
    have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 = Real.exp 1 := by
      rw [sq, ← Real.exp_add]; norm_num
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  have hdecomp : ((1 + (d : ℝ)) ^ 7) * Real.exp (-((d : ℝ) / 2)) =
      Real.exp (1 / 2 : ℝ) * 128 * (u ^ 7 * Real.exp (-u)) := by
    have h1 : (1 + (d : ℝ)) ^ 7 = 128 * u ^ 7 := by dsimp only [u]; ring
    have h2 : Real.exp (-((d : ℝ) / 2)) = Real.exp (1 / 2 : ℝ) * Real.exp (-u) := by
      rw [← Real.exp_add]; congr 1; dsimp only [u]; ring
    rw [h1, h2]; ring
  rw [hdecomp]
  have h1 : Real.exp (1 / 2 : ℝ) * 128 ≤ 2 * 128 := by linarith
  have h2 : 0 ≤ u ^ 7 * Real.exp (-u) := mul_nonneg (by positivity) (le_of_lt (Real.exp_pos _))
  nlinarith

/-- **Equation (7) (Lieb–Robinson 7th-moment bound for nearest-neighbor ring Hamiltonians):**
for `H = c • 1 + ∑ x, K_x` with `K_x` Hermitian supported on `{x, x+1}` of norm `≤ J` (`0 ≤ J`),
and `A` supported on `{x, x+1}`, for every `t : ℝ`:
`∑ y, (1 + ringDist L x y)^7 * siteCommNorm D y (heisenbergEvol hH t A) ≤
  2 * 10^7 * (1 + 48 * J * |t|)^8 * opNorm A`. -/
theorem L7_heisenbergEvol_le {L : ℕ} (hL : 3 ≤ L) (D : Fin L → ℕ) (hD : ∀ x, 0 < D x)
    (c : ℝ)
    (K_edge : Fin L → Matrix ((y : Fin L) → Fin (D y)) ((y : Fin L) → Fin (D y)) ℂ)
    {J : ℝ} (hJ : 0 ≤ J)
    (hK_supp : ∀ z : Fin L, IsSupportedOn D {z, ringSite L (Nat.lt_of_lt_of_le (Nat.succ_pos 2) hL) z 1} (K_edge z))
    (hK_herm : ∀ z : Fin L, (K_edge z).IsHermitian)
    (hK_norm : ∀ z : Fin L, opNorm (K_edge z) ≤ J)
    (hH_herm : ((c : ℂ) • (1 : Matrix ((y : Fin L) → Fin (D y)) ((y : Fin L) → Fin (D y)) ℂ) +
      ∑ z : Fin L, K_edge z).IsHermitian)
    (x : Fin L)
    (A : Matrix ((y : Fin L) → Fin (D y)) ((y : Fin L) → Fin (D y)) ℂ)
    (hA_supp : IsSupportedOn D {x, ringSite L (Nat.lt_of_lt_of_le (Nat.succ_pos 2) hL) x 1} A)
    (t : ℝ) :
    ∑ y : Fin L, ((1 + (ringDist L x y : ℝ)) ^ 7) *
      siteCommNorm D y (heisenbergEvol hH_herm t A) ≤
      2 * (10 : ℝ) ^ 7 * (1 + 48 * J * |t|) ^ 8 * opNorm A := by
  let hL0 : 0 < L := Nat.lt_of_lt_of_le (Nat.succ_pos 2) hL
  -- Unified propagation for `Y(u) = heisenbergUnitary hH_herm (sgn * u)` on `[0, |t|]`.
  let sgn : ℝ := if 0 ≤ t then 1 else -1
  let τ : ℝ := |t|
  have hτ : 0 ≤ τ := abs_nonneg t
  have hsgn_tau : sgn * τ = t := by
    dsimp only [sgn, τ]
    by_cases ht : 0 ≤ t
    · simp [ht, abs_of_nonneg ht]
    · push Not at ht
      simp [not_le.mpr ht, abs_of_neg ht]
  let Y : ℝ → Matrix ((y : Fin L) → Fin (D y)) ((y : Fin L) → Fin (D y)) ℂ :=
    fun u => heisenbergUnitary hH_herm (sgn * u)
  let c' : ℝ := sgn * c
  let K' : Fin L → Matrix ((y : Fin L) → Fin (D y)) ((y : Fin L) → Fin (D y)) ℂ :=
    fun z => (sgn : ℂ) • K_edge z
  have hK'_supp : ∀ z, IsSupportedOn D {z, ringSite L hL0 z 1} (K' z) := fun z =>
    isSupportedOn_smul (sgn : ℂ) (hK_supp z)
  have hK'_herm : ∀ z, (K' z).IsHermitian := fun z => by
    dsimp only [K']
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
      (hK_herm z).eq]
  have hK'_norm : ∀ z, opNorm (K' z) ≤ J := fun z => by
    dsimp only [K']
    rw [opNorm_smul, Complex.norm_real, Real.norm_eq_abs]
    have hs1 : |sgn| = 1 := by dsimp only [sgn]; split_ifs <;> norm_num
    rw [hs1, one_mul]
    exact hK_norm z
  have hY0 : Y 0 = 1 := by simp [Y, heisenbergUnitary_zero]
  have hY_unit : ∀ u ∈ Set.Icc 0 τ, Y u * (Y u)ᴴ = 1 ∧ (Y u)ᴴ * Y u = 1 := fun u _ =>
    heisenbergUnitary_unitary hH_herm (sgn * u)
  have hY_deriv : ∀ u ∈ Set.Icc 0 τ,
      HasDerivAt Y (Complex.I • (((c' : ℂ) • 1 + ∑ z : Fin L, K' z) * Y u)) u := by
    intro u _
    have hcomp := (hasDerivAt_heisenbergUnitary hH_herm (sgn * u)).scomp u
      (by simpa using (hasDerivAt_id u).const_mul sgn)
    have hsimp : sgn • (Complex.I • (((c : ℂ) • 1 + ∑ z : Fin L, K_edge z) * Y u)) =
        Complex.I • (((c' : ℂ) • 1 + ∑ z : Fin L, K' z) * Y u) := by
      dsimp only [c', K']
      have hreal : ∀ (r : ℝ) (M : Matrix ((y : Fin L) → Fin (D y)) ((y : Fin L) → Fin (D y)) ℂ),
          r • M = (r : ℂ) • M := fun r M => by ext a b; simp [Complex.real_smul]
      rw [hreal sgn, smul_smul, mul_comm (sgn : ℂ) Complex.I, ← smul_smul,
        ← Matrix.smul_mul, smul_add, smul_smul, Finset.smul_sum]
      congr 1; congr 1
      push_cast; ring_nf
    exact hcomp.congr_deriv hsimp
  -- Exponential weight `w(r) = exp(r)` gives `b = 48 * J`.
  have hb_bound : ∀ u ∈ Set.Icc 0 τ, ∀ z : Fin L,
      ∑ y : Fin L, Real.exp (ringDist L y z : ℝ) *
        (4 * ∑ α ∈ (Finset.univ : Finset (Fin L)),
          if y ∈ ({α, ringSite L hL0 α 1} : Finset (Fin L)) ∧
             z ∈ ({α, ringSite L hL0 α 1} : Finset (Fin L))
          then opNorm (K' α) else 0) ≤ 48 * J := by
    intro _ _ z
    have hswap :
        ∑ y : Fin L, Real.exp (ringDist L y z : ℝ) *
          (4 * ∑ α : Fin L,
            if y ∈ ({α, ringSite L hL0 α 1} : Finset (Fin L)) ∧
               z ∈ ({α, ringSite L hL0 α 1} : Finset (Fin L))
            then opNorm (K' α) else 0) =
        4 * ∑ α : Fin L, if z ∈ ({α, ringSite L hL0 α 1} : Finset (Fin L)) then
            opNorm (K' α) * ∑ y ∈ ({α, ringSite L hL0 α 1} : Finset (Fin L)),
              Real.exp (ringDist L y z : ℝ)
          else 0 := by
      have h1 : ∀ y : Fin L,
          Real.exp (ringDist L y z : ℝ) *
            (4 * ∑ α : Fin L,
              if y ∈ ({α, ringSite L hL0 α 1} : Finset (Fin L)) ∧
                 z ∈ ({α, ringSite L hL0 α 1} : Finset (Fin L))
              then opNorm (K' α) else 0) =
          ∑ α : Fin L, 4 * (Real.exp (ringDist L y z : ℝ) *
              if y ∈ ({α, ringSite L hL0 α 1} : Finset (Fin L)) ∧
                 z ∈ ({α, ringSite L hL0 α 1} : Finset (Fin L))
              then opNorm (K' α) else 0) := by
        intro y
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun α _ => by ring)
      simp_rw [h1]
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun α _ => ?_)
      rw [← Finset.mul_sum]
      congr 1
      by_cases hz : z ∈ ({α, ringSite L hL0 α 1} : Finset (Fin L))
      · simp only [hz, and_true, ↓reduceIte, mul_ite, mul_zero]
        rw [Finset.mul_sum, ← Finset.sum_filter]
        have hfilt : Finset.univ.filter (fun y => y ∈ ({α, ringSite L hL0 α 1} : Finset (Fin L))) =
            {α, ringSite L hL0 α 1} := by ext y; simp
        rw [hfilt]
        refine Finset.sum_congr rfl (fun y _ => by ring)
      · simp [hz]
    rw [hswap]
    let zprev : Fin L := ⟨(z.val + L - 1) % L, Nat.mod_lt _ hL0⟩
    have hsub : Finset.univ.filter (fun α : Fin L => z ∈ ({α, ringSite L hL0 α 1} : Finset (Fin L))) ⊆
        {z, zprev} := by
      intro α hα
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton] at hα ⊢
      rcases hα with rfl | h1
      · left; rfl
      · right
        apply Fin.ext
        have hzv : z.val = (α.val + 1) % L := congrArg Fin.val h1
        have hαlt := α.isLt
        dsimp only [zprev]
        rw [hzv]
        by_cases hlast : α.val + 1 < L
        · rw [Nat.mod_eq_of_lt hlast]
          have : α.val + 1 + L - 1 = α.val + L := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hαlt]
        · have heq : α.val + 1 = L := by omega
          rw [heq, Nat.mod_self]
          have : 0 + L - 1 = α.val := by omega
          rw [this, Nat.mod_eq_of_lt hαlt]
    have hsum_filt :
        ∑ α : Fin L, (if z ∈ ({α, ringSite L hL0 α 1} : Finset (Fin L)) then
            opNorm (K' α) * ∑ y ∈ ({α, ringSite L hL0 α 1} : Finset (Fin L)),
              Real.exp (ringDist L y z : ℝ)
          else 0) ≤
        ∑ α ∈ ({z, zprev} : Finset (Fin L)), (J * (1 + Real.exp 1)) := by
      rw [← Finset.sum_filter]
      refine le_trans (Finset.sum_le_sum (fun α hα => ?_))
        (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity))
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton] at hα
      have hpair_le : ∑ y ∈ ({α, ringSite L hL0 α 1} : Finset (Fin L)),
          Real.exp (ringDist L y z : ℝ) ≤ 1 + Real.exp 1 := by
        have hne : α ≠ ringSite L hL0 α 1 := by
          intro heq
          have hd := ringDist_ringSite_one hL α
          rw [← heq, ringDist_self] at hd; omega
        rw [Finset.sum_pair hne]
        rcases hα with rfl | rfl
        · rw [ringDist_self, ringDist_comm, ringDist_ringSite_one hL]; simp
        · rw [ringDist_ringSite_one hL, ringDist_self]; simp [add_comm]
      have hK_le := hK'_norm α
      have hnn : 0 ≤ ∑ y ∈ ({α, ringSite L hL0 α 1} : Finset (Fin L)),
          Real.exp (ringDist L y z : ℝ) := Finset.sum_nonneg (fun _ _ => le_of_lt (Real.exp_pos _))
      exact mul_le_mul hK_le hpair_le hnn hJ
    have hcard_le : (({z, zprev} : Finset (Fin L)).card : ℝ) ≤ 2 := by
      exact_mod_cast Finset.card_le_two
    have he3 : Real.exp 1 ≤ 3 := le_of_lt (lt_trans Real.exp_one_lt_d9 (by norm_num))
    have hsum_le : ∑ α ∈ ({z, zprev} : Finset (Fin L)), (J * (1 + Real.exp 1)) ≤ 2 * (J * 4) := by
      rw [Finset.sum_const, nsmul_eq_mul]
      have h1 : J * (1 + Real.exp 1) ≤ J * 4 := mul_le_mul_of_nonneg_left (by linarith) hJ
      have h2 : (({z, zprev} : Finset (Fin L)).card : ℝ) * (J * (1 + Real.exp 1)) ≤
          2 * (J * (1 + Real.exp 1)) :=
        mul_le_mul_of_nonneg_right hcard_le (mul_nonneg hJ (by positivity))
      linarith
    linarith
  have hprop := weighted_siteCommNorm_propagation D hD Finset.univ
    (fun z => {z, ringSite L hL0 z 1}) (fun z _ => K' z) (fun _ => c') hτ
    (fun _ _ => continuousOn_const) (fun z _ _ _ => hK'_supp z) (fun z _ _ _ => hK'_herm z)
    Y hY0 hY_unit hY_deriv
    (fun r => Real.exp (r : ℝ)) (fun r => le_of_lt (Real.exp_pos _))
    (fun a b hab => Real.exp_le_exp.mpr (Nat.cast_le.mpr hab))
    (fun a b => by push_cast; rw [Real.exp_add])
    (mul_nonneg (by norm_num) hJ) hb_bound x A τ ⟨hτ, le_rfl⟩
  have hYtau : Y τ * A * (Y τ)ᴴ = heisenbergEvol hH_herm t A := by
    simp [Y, hsgn_tau, heisenbergEvol]
  rw [hYtau] at hprop
  have hinit : ∑ y : Fin L, Real.exp (ringDist L x y : ℝ) * siteCommNorm D y A ≤ 8 * opNorm A := by
    have hfilt : ∑ y : Fin L, Real.exp (ringDist L x y : ℝ) * siteCommNorm D y A =
        ∑ y ∈ ({x, ringSite L hL0 x 1} : Finset (Fin L)),
          Real.exp (ringDist L x y : ℝ) * siteCommNorm D y A := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) (fun y _ hy => ?_)
      rw [siteCommNorm_eq_zero_of_isSupportedOn D hA_supp hy, mul_zero]
    rw [hfilt]
    have hne : x ≠ ringSite L hL0 x 1 := by
      intro heq
      have hd := ringDist_ringSite_one hL x
      rw [← heq, ringDist_self] at hd; omega
    rw [Finset.sum_pair hne, ringDist_self, ringDist_ringSite_one hL]
    have h1 := siteCommNorm_le_two_mul_opNorm D x A
    have h2 := siteCommNorm_le_two_mul_opNorm D (ringSite L hL0 x 1) A
    have he3 : Real.exp 1 ≤ 3 := le_of_lt (lt_trans Real.exp_one_lt_d9 (by norm_num))
    simp only [Nat.cast_zero, Real.exp_zero, one_mul, Nat.cast_one]
    have hnn := opNorm_nonneg A
    have hmul2 : Real.exp 1 * siteCommNorm D (ringSite L hL0 x 1) A ≤ 3 * (2 * opNorm A) :=
      mul_le_mul he3 h2 (siteCommNorm_nonneg D _ A) (by norm_num)
    linarith
  let v : ℝ := 48 * J * τ
  have hv_nn : 0 ≤ v := by positivity
  have hexp_bound :
      ∑ y : Fin L, Real.exp (ringDist L x y : ℝ) * siteCommNorm D y (heisenbergEvol hH_herm t A) ≤
        8 * Real.exp v * opNorm A := by
    have hmul := mul_le_mul_of_nonneg_right hinit (le_of_lt (Real.exp_pos v))
    linarith
  let nearSet := Finset.univ.filter (fun y : Fin L => (ringDist L x y : ℝ) ≤ 2 * v)
  let farSet := Finset.univ.filter (fun y : Fin L => 2 * v < (ringDist L x y : ℝ))
  have hsplit :
      ∑ y : Fin L, ((1 + (ringDist L x y : ℝ)) ^ 7) * siteCommNorm D y (heisenbergEvol hH_herm t A) =
      (∑ y ∈ nearSet, ((1 + (ringDist L x y : ℝ)) ^ 7) * siteCommNorm D y (heisenbergEvol hH_herm t A)) +
      (∑ y ∈ farSet, ((1 + (ringDist L x y : ℝ)) ^ 7) * siteCommNorm D y (heisenbergEvol hH_herm t A)) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun y : Fin L => (ringDist L x y : ℝ) ≤ 2 * v)]
    simp only [nearSet, farSet, not_le]
  rw [hsplit]
  have hnear :
      ∑ y ∈ nearSet, ((1 + (ringDist L x y : ℝ)) ^ 7) * siteCommNorm D y (heisenbergEvol hH_herm t A) ≤
      1024 * (1 + v) ^ 8 * opNorm A := by
    have hsub : nearSet ⊆ ringBall L x (Nat.floor (2 * v)) := by
      intro y hy
      simp only [nearSet, Finset.mem_filter, Finset.mem_univ, true_and] at hy
      rw [mem_ringBall]
      exact Nat.le_floor hy
    have hcard : (nearSet.card : ℝ) ≤ 1 + 4 * v := by
      have hc1 : nearSet.card ≤ (ringBall L x (Nat.floor (2 * v))).card := Finset.card_le_card hsub
      have hc2 : (ringBall L x (Nat.floor (2 * v))).card ≤ 2 * Nat.floor (2 * v) + 1 :=
        card_ringBall_le hL0 x _
      have hc3 : ((Nat.floor (2 * v) : ℕ) : ℝ) ≤ 2 * v := Nat.floor_le (by linarith)
      have hc12 : (nearSet.card : ℝ) ≤ 2 * ((Nat.floor (2 * v) : ℕ) : ℝ) + 1 := by
        exact_mod_cast le_trans hc1 hc2
      linarith
    have hterm : ∀ y ∈ nearSet,
        ((1 + (ringDist L x y : ℝ)) ^ 7) * siteCommNorm D y (heisenbergEvol hH_herm t A) ≤
        (2 * (1 + v)) ^ 7 * (2 * opNorm A) := by
      intro y hy
      simp only [nearSet, Finset.mem_filter, Finset.mem_univ, true_and] at hy
      have h1 : 1 + (ringDist L x y : ℝ) ≤ 2 * (1 + v) := by linarith
      have hpow : (1 + (ringDist L x y : ℝ)) ^ 7 ≤ (2 * (1 + v)) ^ 7 :=
        pow_le_pow_left₀ (by positivity) h1 7
      have hc := siteCommNorm_le_two_mul_opNorm D y (heisenbergEvol hH_herm t A)
      rw [opNorm_heisenbergEvol hH_herm t A] at hc
      exact mul_le_mul hpow hc (siteCommNorm_nonneg D y _) (by positivity)
    have hsum_le :
        ∑ y ∈ nearSet, ((1 + (ringDist L x y : ℝ)) ^ 7) * siteCommNorm D y (heisenbergEvol hH_herm t A) ≤
        (nearSet.card : ℝ) * ((2 * (1 + v)) ^ 7 * (2 * opNorm A)) := by
      calc _ ≤ ∑ _y ∈ nearSet, ((2 * (1 + v)) ^ 7 * (2 * opNorm A)) := Finset.sum_le_sum hterm
        _ = (nearSet.card : ℝ) * ((2 * (1 + v)) ^ 7 * (2 * opNorm A)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
    have h14 : 1 + 4 * v ≤ 4 * (1 + v) := by linarith
    have hfac_nn : 0 ≤ (2 * (1 + v)) ^ 7 * (2 * opNorm A) :=
      mul_nonneg (by positivity) (mul_nonneg (by norm_num) (opNorm_nonneg A))
    have hmul : (nearSet.card : ℝ) * ((2 * (1 + v)) ^ 7 * (2 * opNorm A)) ≤
        (4 * (1 + v)) * ((2 * (1 + v)) ^ 7 * (2 * opNorm A)) :=
      mul_le_mul_of_nonneg_right (le_trans hcard h14) hfac_nn
    have hring : (4 * (1 + v)) * ((2 * (1 + v)) ^ 7 * (2 * opNorm A)) =
        1024 * (1 + v) ^ 8 * opNorm A := by ring
    linarith
  have hfar :
      ∑ y ∈ farSet, ((1 + (ringDist L x y : ℝ)) ^ 7) * siteCommNorm D y (heisenbergEvol hH_herm t A) ≤
      (2 * 128 * 5040 * 8) * opNorm A := by
    have hterm : ∀ y ∈ farSet,
        ((1 + (ringDist L x y : ℝ)) ^ 7) * siteCommNorm D y (heisenbergEvol hH_herm t A) ≤
        (2 * 128 * 5040 * Real.exp (-v)) *
          (Real.exp (ringDist L x y : ℝ) * siteCommNorm D y (heisenbergEvol hH_herm t A)) := by
      intro y hy
      simp only [farSet, Finset.mem_filter, Finset.mem_univ, true_and] at hy
      have hp7 := pow7_mul_exp_neg_half_le (ringDist L x y)
      have hexp_half : Real.exp (ringDist L x y : ℝ) * Real.exp (-v) ≥
          Real.exp ((ringDist L x y : ℝ) / 2) := by
        rw [← Real.exp_add]
        exact Real.exp_le_exp.mpr (by linarith)
      have hbound : (1 + (ringDist L x y : ℝ)) ^ 7 ≤
          (2 * 128 * 5040 * Real.exp (-v)) * Real.exp (ringDist L x y : ℝ) := by
        have h1 : (1 + (ringDist L x y : ℝ)) ^ 7 =
            ((1 + (ringDist L x y : ℝ)) ^ 7 * Real.exp (-((ringDist L x y : ℝ) / 2))) *
              Real.exp ((ringDist L x y : ℝ) / 2) := by
          rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
        rw [h1]
        calc ((1 + (ringDist L x y : ℝ)) ^ 7 * Real.exp (-((ringDist L x y : ℝ) / 2))) *
              Real.exp ((ringDist L x y : ℝ) / 2)
            ≤ (2 * 128 * 5040) * Real.exp ((ringDist L x y : ℝ) / 2) :=
              mul_le_mul_of_nonneg_right hp7 (le_of_lt (Real.exp_pos _))
          _ ≤ (2 * 128 * 5040) * (Real.exp (ringDist L x y : ℝ) * Real.exp (-v)) :=
              mul_le_mul_of_nonneg_left hexp_half (by norm_num)
          _ = (2 * 128 * 5040 * Real.exp (-v)) * Real.exp (ringDist L x y : ℝ) := by ring
      have hc_nn := siteCommNorm_nonneg D y (heisenbergEvol hH_herm t A)
      have hmul := mul_le_mul_of_nonneg_right hbound hc_nn
      linarith
    have hsum1 := Finset.sum_le_sum hterm
    rw [← Finset.mul_sum] at hsum1
    have hsub : ∑ y ∈ farSet, Real.exp (ringDist L x y : ℝ) * siteCommNorm D y (heisenbergEvol hH_herm t A) ≤
        ∑ y : Fin L, Real.exp (ringDist L x y : ℝ) * siteCommNorm D y (heisenbergEvol hH_herm t A) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun y _ _ => mul_nonneg (le_of_lt (Real.exp_pos _)) (siteCommNorm_nonneg D y _))
    have hcomb := le_trans hsub hexp_bound
    have hmul := mul_le_mul_of_nonneg_left hcomb
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2 * 128 * 5040) (le_of_lt (Real.exp_pos (-v))))
    have hcancel : (2 * 128 * 5040 * Real.exp (-v)) * (8 * Real.exp v * opNorm A) =
        (2 * 128 * 5040 * 8) * opNorm A := by
      calc (2 * 128 * 5040 * Real.exp (-v)) * (8 * Real.exp v * opNorm A)
          = (2 * 128 * 5040 * 8) * (Real.exp (-v) * Real.exp v) * opNorm A := by ring
        _ = (2 * 128 * 5040 * 8) * Real.exp (-v + v) * opNorm A := by rw [← Real.exp_add]
        _ = (2 * 128 * 5040 * 8) * opNorm A := by simp
    linarith
  have h1le : (1 : ℝ) ≤ (1 + v) ^ 8 := one_le_pow₀ (by linarith)
  have hfar2 : (2 * 128 * 5040 * 8) * opNorm A ≤ (2 * 128 * 5040 * 8) * (1 + v) ^ 8 * opNorm A := by
    have hmul := mul_le_mul_of_nonneg_left h1le (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2 * 128 * 5040 * 8) (opNorm_nonneg A))
    linarith
  have hconst : (1024 + 2 * 128 * 5040 * 8 : ℝ) ≤ 2 * (10 : ℝ) ^ 7 := by norm_num
  have hmul_c := mul_le_mul_of_nonneg_right hconst (mul_nonneg (by positivity : 0 ≤ (1 + v) ^ 8) (opNorm_nonneg A))
  linarith

end UniqueGroundState1DSpectralGap
