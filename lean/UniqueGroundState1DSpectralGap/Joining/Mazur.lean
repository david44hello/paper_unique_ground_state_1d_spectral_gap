-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Order.Filter.Ultrafilter.Basic

@[expose] public section

namespace UniqueGroundState1DSpectralGap.Joinoperator

open Filter Topology
open scoped InnerProductSpace

/-! # Weak limits of bounded sequences in a Hilbert space -/

section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- `v` is the weak limit of the sequence `a` along the filter `l`. -/
def WeakLimit (l : Filter ℕ) (a : ℕ → H) (v : H) : Prop :=
  ∀ u : H, Tendsto (fun K => ⟪u, a K⟫_ℂ) l (𝓝 ⟪u, v⟫_ℂ)

/-- Bounded sequences have weak limits along every ultrafilter. -/
theorem exists_weakLimit [CompleteSpace H] (𝒰 : Ultrafilter ℕ) (a : ℕ → H) (C : ℝ) (ha : ∀ K, ‖a K‖ ≤ C) :
    ∃ v : H, WeakLimit (𝒰 : Filter ℕ) a v := by
  have hbound : ∀ (u : H) (K : ℕ), ‖⟪a K, u⟫_ℂ‖ ≤ C * ‖u‖ := fun u K =>
    (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (ha K) (norm_nonneg u))
  have hlim : ∀ u : H, ∃ z : ℂ, ‖z‖ ≤ C * ‖u‖ ∧ Tendsto (fun K => ⟪a K, u⟫_ℂ) 𝒰 (𝓝 z) := by
    intro u
    have hcomp : IsCompact (Metric.closedBall (0 : ℂ) (C * ‖u‖)) := isCompact_closedBall _ _
    obtain ⟨z, hz, hle⟩ := hcomp.ultrafilter_le_nhds (𝒰.map (fun K => ⟪a K, u⟫_ℂ)) (by
      rw [le_principal_iff]
      exact Filter.mem_map.mpr (Filter.Eventually.of_forall (fun K => by
        simpa [Metric.mem_closedBall, dist_zero_right] using hbound u K)))
    exact ⟨z, by simpa [dist_zero_right] using hz, hle⟩
  choose f hf_bound hf_lim using hlim
  let F : H →ₗ[ℂ] ℂ :=
    { toFun := f
      map_add' := fun x y => tendsto_nhds_unique (hf_lim (x + y)) (by
        simpa only [inner_add_right] using (hf_lim x).add (hf_lim y))
      map_smul' := fun c x => tendsto_nhds_unique (hf_lim (c • x)) (by
        simpa only [inner_smul_right, RingHom.id_apply, smul_eq_mul] using (hf_lim x).const_mul c) }
  let Fc : StrongDual ℂ H := F.mkContinuous C hf_bound
  refine ⟨(InnerProductSpace.toDual ℂ H).symm Fc, fun u => ?_⟩
  have h1 : ⟪(InnerProductSpace.toDual ℂ H).symm Fc, u⟫_ℂ = f u := InnerProductSpace.toDual_symm_apply
  have h2 := (Complex.continuous_conj.tendsto (f u)).comp (hf_lim u)
  rw [← h1, inner_conj_symm] at h2
  refine h2.congr (fun K => ?_)
  simp only [Function.comp_apply]
  exact inner_conj_symm _ _

theorem WeakLimit.add {l : Filter ℕ} {a b : ℕ → H} {v w : H} (ha : WeakLimit l a v) (hb : WeakLimit l b w) :
    WeakLimit l (fun K => a K + b K) (v + w) := fun u => by
  simpa only [inner_add_right] using (ha u).add (hb u)

theorem WeakLimit.smul {l : Filter ℕ} {a : ℕ → H} {v : H} (c : ℂ) (ha : WeakLimit l a v) :
    WeakLimit l (fun K => c • a K) (c • v) := fun u => by
  simpa only [inner_smul_right] using (ha u).const_mul c

/-- Operators with an adjoint respect weak limits. -/
theorem WeakLimit.map {l : Filter ℕ} {a : ℕ → H} {v : H} (ha : WeakLimit l a v) (A B : H →L[ℂ] H)
    (hAB : ∀ x y, ⟪x, A y⟫_ℂ = ⟪B x, y⟫_ℂ) : WeakLimit l (fun K => A (a K)) (A v) := fun u => by
  simpa only [hAB] using ha (B u)

/-- The norm does not grow in the weak limit. -/
theorem WeakLimit.norm_le {l : Filter ℕ} [l.NeBot] {a : ℕ → H} {v : H} (ha : WeakLimit l a v) {C : ℝ}
    (hC : 0 ≤ C) (hbound : ∀ᶠ K in l, ‖a K‖ ≤ C) : ‖v‖ ≤ C := by
  by_cases hv : ‖v‖ = 0
  · rw [hv]; exact hC
  have hpos : 0 < ‖v‖ := lt_of_le_of_ne (norm_nonneg v) (Ne.symm hv)
  have h1 : ‖⟪v, v⟫_ℂ‖ ≤ ‖v‖ * C := by
    refine le_of_tendsto (ha v).norm ?_
    filter_upwards [hbound] with K hK
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hK (norm_nonneg v))
  have h2 : ‖⟪v, v⟫_ℂ‖ = ‖v‖ * ‖v‖ := by
    rw [inner_self_eq_norm_sq_to_K, norm_pow, sq]
    simp
  rw [h2] at h1
  exact le_of_mul_le_mul_left h1 hpos

/-- **Mazur's theorem for a subspace.** The weak limit of a sequence of pairs in a subspace lies in the norm closure of it. -/
theorem mem_closure_of_weakLimit [CompleteSpace H] (P : Submodule ℂ (H × H)) {l : Filter ℕ} [l.NeBot]
    {a b : ℕ → H} {v w : H} (ha : WeakLimit l a v) (hb : WeakLimit l b w) (hP : ∀ᶠ K in l, (a K, b K) ∈ P) :
    (v, w) ∈ closure (P : Set (H × H)) := by
  by_contra hnot
  have hconv : Convex ℝ (closure (P : Set (H × H))) := (P.restrictScalars ℝ).convex.closure
  obtain ⟨f, t, hft, htx⟩ :=
    RCLike.geometric_hahn_banach_closed_point (𝕜 := ℂ) hconv isClosed_closure hnot
  let f₁ : StrongDual ℂ H := f.comp (ContinuousLinearMap.inl ℂ H H)
  let f₂ : StrongDual ℂ H := f.comp (ContinuousLinearMap.inr ℂ H H)
  let p := (InnerProductSpace.toDual ℂ H).symm f₁
  let q := (InnerProductSpace.toDual ℂ H).symm f₂
  have hsplit : ∀ x y : H, f (x, y) = ⟪p, x⟫_ℂ + ⟪q, y⟫_ℂ := by
    intro x y
    have hp : ⟪p, x⟫_ℂ = f (x, 0) := InnerProductSpace.toDual_symm_apply
    have hq : ⟪q, y⟫_ℂ = f (0, y) := InnerProductSpace.toDual_symm_apply
    rw [hp, hq, ← map_add, Prod.mk_add_mk, add_zero, zero_add]
  have hlim : Tendsto (fun K => (f (a K, b K)).re) l (𝓝 (f (v, w)).re) := by
    simp only [hsplit]
    exact (Complex.continuous_re.tendsto _).comp ((ha p).add (hb q))
  have hle : (f (v, w)).re ≤ t := by
    refine le_of_tendsto hlim ?_
    filter_upwards [hP] with K hK
    exact (hft _ (subset_closure hK)).le
  exact absurd htx (not_lt.mpr hle)

/-- A quadratic form that vanishes on a complex plane has vanishing mixed terms. -/
theorem inner_eq_zero_of_diag {A : H →L[ℂ] H} {v w : H}
    (h : ∀ c : ℂ, ⟪v + c • w, A (v + c • w)⟫_ℂ = 0) : ⟪v, A w⟫_ℂ = 0 := by
  have hexp : ∀ c : ℂ, ⟪v, A v⟫_ℂ + c * ⟪v, A w⟫_ℂ + (starRingEnd ℂ) c * ⟪w, A v⟫_ℂ +
      (starRingEnd ℂ) c * c * ⟪w, A w⟫_ℂ = 0 := by
    intro c
    rw [← h c, map_add, map_smul, inner_add_left, inner_add_right, inner_add_right, inner_smul_left,
      inner_smul_left, inner_smul_right, inner_smul_right]
    ring
  have h0 := hexp 0
  have h1 := hexp 1
  have h2 := hexp (-1)
  have h3 := hexp Complex.I
  simp only [map_zero, map_one, map_neg, Complex.conj_I, zero_mul, one_mul, add_zero] at h0 h1 h2 h3
  have hI : -Complex.I * Complex.I = 1 := by rw [neg_mul, Complex.I_mul_I, neg_neg]
  rw [hI, one_mul] at h3
  have hw : ⟪w, A w⟫_ℂ = 0 := by linear_combination (1 / 2 : ℂ) * h1 + (1 / 2 : ℂ) * h2 - h0
  have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
  linear_combination (1 / 2 : ℂ) * (h1 - h0 - hw) - (Complex.I / 2) * (h3 - h0 - hw) +
    (1 / 2 : ℂ) * (⟪v, A w⟫_ℂ - ⟪w, A v⟫_ℂ) * hI2

end

end UniqueGroundState1DSpectralGap.Joinoperator
