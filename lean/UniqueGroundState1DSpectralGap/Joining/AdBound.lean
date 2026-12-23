-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib

@[expose] public section

namespace UniqueGroundState1DSpectralGap

open scoped BigOperators Matrix ComplexOrder Kronecker
open Filter Topology

/-! # Iterated commutators with a sum of local terms -/

namespace Adbound

variable {𝔄 : Type*} [NormedRing 𝔄]

/-- The commutator with a fixed element, as an additive map. -/
def ad (H : 𝔄) : 𝔄 →+ 𝔄 where
  toFun B := H * B - B * H
  map_zero' := by simp
  map_add' B B' := by rw [mul_add, add_mul]; abel

theorem iterate_ad_sum {ι : Type*} (H : 𝔄) (s : Finset ι) (f : ι → 𝔄) (j : ℕ) :
    (ad H)^[j] (∑ x ∈ s, f x) = ∑ x ∈ s, (ad H)^[j] (f x) := by
  induction j generalizing f with
  | zero => rfl
  | succ j ih => simp only [Function.iterate_succ_apply, map_sum, ih]

theorem norm_iterate_ad_le {ι σ : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq σ]
    (t : ι → 𝔄) (arc : ι → Finset σ) (r : ℕ) (p : ℝ) (hp : 0 ≤ p) (ht : ∀ x, ‖t x‖ ≤ p)
    (harc : ∀ x, (arc x).card ≤ r) (hdeg : ∀ s : σ, (Finset.univ.filter fun x => s ∈ arc x).card ≤ r)
    (hcomm : ∀ x z, Disjoint (arc x) (arc z) → Commute (t x) (t z)) (j : ℕ) :
    ∀ (A : 𝔄) (S : Finset σ), (∀ z, Disjoint (arc z) S → Commute (t z) A) →
      ‖(ad (∑ x, t x))^[j] A‖ ≤ ‖A‖ * ∏ i ∈ Finset.range j, (2 * p * r * (S.card + i * r)) := by
  induction j with
  | zero => intro A S _; simp
  | succ j ih =>
    intro A S hA
    set X : Finset ι := Finset.univ.filter fun x => ¬ Disjoint (arc x) S with hX
    have hXcard : X.card ≤ S.card * r := by
      have hsub : X ⊆ S.biUnion fun s => Finset.univ.filter fun x => s ∈ arc x := by
        intro x hx
        obtain ⟨s, hs1, hs2⟩ := Finset.not_disjoint_iff.mp (Finset.mem_filter.mp hx).2
        exact Finset.mem_biUnion.mpr ⟨s, hs2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs1⟩⟩
      exact (Finset.card_le_card hsub).trans (Finset.card_biUnion_le_card_mul _ _ _ fun s _ => hdeg s)
    have hsum : ad (∑ x, t x) A = ∑ x ∈ X, (t x * A - A * t x) := by
      change (∑ x, t x) * A - A * (∑ x, t x) = _
      rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine (Finset.sum_subset (Finset.subset_univ X) fun x _ hx => ?_).symm
      have hdis : Disjoint (arc x) S := by
        by_contra h
        exact hx (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      exact sub_eq_zero.mpr (hA x hdis)
    rw [Function.iterate_succ_apply, hsum, iterate_ad_sum]
    have hstep : ∀ x ∈ X, ‖(ad (∑ x, t x))^[j] (t x * A - A * t x)‖ ≤
        2 * p * ‖A‖ * ∏ i ∈ Finset.range j, (2 * p * r * (S.card + (i + 1 : ℕ) * r)) := by
      intro x _
      have hcardS : (S ∪ arc x).card ≤ S.card + r := (Finset.card_union_le _ _).trans (Nat.add_le_add_left (harc x) _)
      have h1 := ih (t x * A - A * t x) (S ∪ arc x) (by
        intro z hz
        rw [Finset.disjoint_union_right] at hz
        have c1 := hA z hz.1
        have c2 := hcomm z x hz.2
        exact (c2.mul_right c1).sub_right (c1.mul_right c2))
      have h2 : ‖t x * A - A * t x‖ ≤ 2 * p * ‖A‖ := by
        refine (norm_sub_le _ _).trans ?_
        have a1 := (norm_mul_le (t x) A).trans (mul_le_mul_of_nonneg_right (ht x) (norm_nonneg A))
        have a2 := (norm_mul_le A (t x)).trans (mul_le_mul_of_nonneg_left (ht x) (norm_nonneg A))
        linarith
      refine h1.trans (mul_le_mul h2 ?_ (Finset.prod_nonneg fun i _ => by positivity) (by positivity))
      refine Finset.prod_le_prod₀ (fun i _ => by positivity) fun i _ => ?_
      have hc : ((S ∪ arc x).card : ℝ) ≤ S.card + r := by exact_mod_cast hcardS
      have : ((S ∪ arc x).card : ℝ) + i * r ≤ S.card + ((i + 1 : ℕ) : ℝ) * r := by push_cast; linarith
      gcongr
    refine (norm_sum_le_of_le _ hstep).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, Finset.prod_range_succ']
    have hXc : (X.card : ℝ) ≤ S.card * r := by exact_mod_cast hXcard
    have hP : 0 ≤ ∏ i ∈ Finset.range j, (2 * p * r * ((S.card : ℝ) + (i + 1 : ℕ) * r)) :=
      Finset.prod_nonneg fun i _ => by positivity
    calc (X.card : ℝ) * (2 * p * ‖A‖ * ∏ i ∈ Finset.range j, (2 * p * r * ((S.card : ℝ) + (i + 1 : ℕ) * r)))
        ≤ (S.card * r) * (2 * p * ‖A‖ * ∏ i ∈ Finset.range j, (2 * p * r * ((S.card : ℝ) + (i + 1 : ℕ) * r))) := by gcongr
      _ = _ := by push_cast; ring

end Adbound

/-- A sum `∑ x, t x` of terms on small sets of sites: the `j`-fold commutator with an element on the sites `S` is a sum of at most
`∏ i < j, r (|S| + i r)` nested commutators. -/
theorem norm_iterate_commutator_le {𝔄 : Type*} [NormedRing 𝔄] {ι σ : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq σ]
    (t : ι → 𝔄) (arc : ι → Finset σ) (r : ℕ) (p : ℝ) (hp : 0 ≤ p) (ht : ∀ x, ‖t x‖ ≤ p)
    (harc : ∀ x, (arc x).card ≤ r) (hdeg : ∀ s : σ, (Finset.univ.filter fun x => s ∈ arc x).card ≤ r)
    (hcomm : ∀ x z, Disjoint (arc x) (arc z) → Commute (t x) (t z))
    (A : 𝔄) (S : Finset σ) (hA : ∀ z, Disjoint (arc z) S → Commute (t z) A) (j : ℕ) :
    ‖(fun B => (∑ x, t x) * B - B * ∑ x, t x)^[j] A‖ ≤
      ‖A‖ * ∏ i ∈ Finset.range j, (2 * p * r * (S.card + i * r)) :=
  Adbound.norm_iterate_ad_le t arc r p hp ht harc hdeg hcomm j A S hA

/-- The bound grows only like `j!` times a power. -/
theorem prod_commutator_bound_le (p : ℝ) (hp : 0 ≤ p) (r s : ℕ) (hr : 1 ≤ r) (j : ℕ) :
    ∏ i ∈ Finset.range j, (2 * p * r * ((s : ℝ) + i * r)) ≤ 2 ^ s * (4 * p * r ^ 2) ^ j * (j.factorial : ℝ) := by
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have h1 : ∏ i ∈ Finset.range j, (2 * p * r * ((s : ℝ) + i * r)) ≤ ∏ i ∈ Finset.range j, (2 * p * r ^ 2 * ((s : ℝ) + i)) := by
    refine Finset.prod_le_prod₀ (fun i _ => by positivity) fun i _ => ?_
    have h2 : (s : ℝ) + i * r ≤ r * (s + i) := by nlinarith [Nat.cast_nonneg (α := ℝ) s]
    calc 2 * p * r * ((s : ℝ) + i * r) ≤ 2 * p * r * (r * (s + i)) := by gcongr
      _ = 2 * p * r ^ 2 * (s + i) := by ring
  have h3 : ∀ j : ℕ, ∏ i ∈ Finset.range j, ((s : ℝ) + i) ≤ ((s + j).choose j : ℝ) * (j.factorial : ℝ) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Finset.prod_range_succ]
      have h4 : ((s + (j + 1)).choose (j + 1) : ℝ) * ((j + 1).factorial : ℝ) = (s + j + 1) * (((s + j).choose j : ℝ) * (j.factorial : ℝ)) := by
        have h5 := Nat.add_one_mul_choose_eq (s + j) j
        have h6 : ((s + j + 1 : ℕ) : ℝ) * ((s + j).choose j : ℝ) = ((s + j + 1).choose (j + 1) : ℝ) * ((j + 1 : ℕ) : ℝ) := by exact_mod_cast h5
        rw [Nat.factorial_succ, show s + (j + 1) = s + j + 1 by ring]
        push_cast at h6 ⊢
        linear_combination (-(j.factorial : ℝ)) * h6
      rw [h4]
      have h7 : 0 ≤ ((s + j).choose j : ℝ) * (j.factorial : ℝ) := by positivity
      calc (∏ i ∈ Finset.range j, ((s : ℝ) + i)) * (s + j) ≤ (((s + j).choose j : ℝ) * (j.factorial : ℝ)) * (s + j) := by gcongr
        _ ≤ _ := by nlinarith
  refine h1.trans ?_
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
  have h8 : ((s + j).choose j : ℝ) ≤ 2 ^ (s + j) := by exact_mod_cast Nat.choose_le_two_pow (s + j) j
  calc (2 * p * (r : ℝ) ^ 2) ^ j * ∏ i ∈ Finset.range j, ((s : ℝ) + i)
      ≤ (2 * p * (r : ℝ) ^ 2) ^ j * (2 ^ (s + j) * (j.factorial : ℝ)) := by
        gcongr
        exact (h3 j).trans (by gcongr)
    _ = 2 ^ s * (4 * p * r ^ 2) ^ j * (j.factorial : ℝ) := by
        rw [show (4 * p * (r : ℝ) ^ 2) = 2 * (2 * p * r ^ 2) by ring, mul_pow 2 (2 * p * (r : ℝ) ^ 2), pow_add]
        generalize (2 * p * (r : ℝ) ^ 2) ^ j = z
        ring

end UniqueGroundState1DSpectralGap
