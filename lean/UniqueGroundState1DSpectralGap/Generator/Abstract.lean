-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import UniqueGroundState1DSpectralGap.Defs.RingGap
public import Mathlib.Analysis.InnerProductSpace.LinearPMap

@[expose] public section

namespace UniqueGroundState1DSpectralGap

open Filter Topology

/-! # Self-adjoint operators given on a subspace of pairs

`S` is a subspace of pairs `(v, w)`, meant as `w = T v`. -/

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

namespace Operator

/-- A bounded map that is bounded below on `S` and has dense range on `S` maps the closure of `S` onto the whole space. -/
theorem surjective_of_bound [CompleteSpace H] (S : Submodule ℂ (H × H)) (A : H × H →L[ℂ] H) (K : ℝ)
    (hK : ∀ p ∈ S, ‖p‖ ≤ K * ‖A p‖) (hd : ∀ (w : H) (ε : ℝ), 0 < ε → ∃ p ∈ S, ‖A p - w‖ < ε) (w : H) :
    ∃ p ∈ closure (S : Set (H × H)), A p = w := by
  have hK0 : 0 ≤ |K| := abs_nonneg K
  choose p hpS hp using fun n : ℕ => hd w (1 / ((n : ℝ) + 1)) (by positivity)
  have hcauchy : CauchySeq p := by
    refine cauchySeq_of_le_tendsto_0 (fun N : ℕ => |K| * (2 * (1 / ((N : ℝ) + 1)))) (fun n m N hn hm => ?_) ?_
    · rw [dist_eq_norm]
      have h1 : 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hn)
      have h2 : 1 / ((m : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hm)
      have h3 : ‖A (p n - p m)‖ ≤ 2 * (1 / ((N : ℝ) + 1)) := by
        rw [map_sub, show A (p n) - A (p m) = (A (p n) - w) - (A (p m) - w) by abel]
        linarith [norm_sub_le (A (p n) - w) (A (p m) - w), hp n, hp m]
      calc ‖p n - p m‖ ≤ K * ‖A (p n - p m)‖ := hK _ (S.sub_mem (hpS n) (hpS m))
        _ ≤ |K| * ‖A (p n - p m)‖ := mul_le_mul_of_nonneg_right (le_abs_self K) (norm_nonneg _)
        _ ≤ _ := mul_le_mul_of_nonneg_left h3 hK0
    · have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2 |>.const_mul |K|
      simpa using h
  obtain ⟨q, hq⟩ := cauchySeq_tendsto_of_complete hcauchy
  refine ⟨q, mem_closure_of_tendsto hq (Eventually.of_forall hpS), ?_⟩
  refine tendsto_nhds_unique ((A.continuous.tendsto q).comp hq) ?_
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero (fun n => norm_nonneg _) (fun n => (hp n).le) tendsto_one_div_add_atTop_nhds_zero_nat

/-- The map `(v, w) ↦ w - z v`. -/
noncomputable def shiftMap (z : ℂ) : H × H →L[ℂ] H := ContinuousLinearMap.snd ℂ H H - z • ContinuousLinearMap.fst ℂ H H

theorem shiftMap_apply (z : ℂ) (p : H × H) : shiftMap z p = p.2 - z • p.1 := rfl

theorem norm_le_shiftMap {p : H × H} (hp : 0 ≤ (Inner.inner ℂ p.1 p.2 : ℂ).re) : ‖p‖ ≤ 1 * ‖shiftMap (-1) p‖ := by
  rw [one_mul, shiftMap_apply, neg_one_smul, sub_neg_eq_add]
  have h := @norm_add_sq ℂ H _ _ _ p.2 p.1
  have h1 : RCLike.re (Inner.inner ℂ p.2 p.1 : ℂ) = (Inner.inner ℂ p.1 p.2 : ℂ).re := by
    rw [← inner_conj_symm]
    exact Complex.conj_re _
  rw [h1] at h
  refine max_le ?_ ?_
  · exact le_of_sq_le_sq (by nlinarith [sq_nonneg ‖p.2‖]) (norm_nonneg _)
  · exact le_of_sq_le_sq (by nlinarith [sq_nonneg ‖p.1‖]) (norm_nonneg _)

theorem exists_solution [CompleteSpace H] (S : Submodule ℂ (H × H)) (hpos : ∀ p ∈ S, 0 ≤ (Inner.inner ℂ p.1 p.2 : ℂ).re)
    (hrange : ∀ (w : H) (ε : ℝ), 0 < ε → ∃ p ∈ S, ‖p.2 + p.1 - w‖ < ε) (w : H) :
    ∃ p ∈ closure (S : Set (H × H)), p.2 + p.1 = w := by
  have key : ∀ p : H × H, shiftMap (-1) p = p.2 + p.1 := fun p => by rw [shiftMap_apply, neg_one_smul, sub_neg_eq_add]
  obtain ⟨p, hp, h⟩ := surjective_of_bound S (shiftMap (-1)) 1 (fun p hp => norm_le_shiftMap (hpos p hp))
    (fun w ε hε => by simpa only [key] using hrange w ε hε) w
  exact ⟨p, hp, by rw [← key, h]⟩

theorem mem_adjoint_graph [CompleteSpace H] {T : H →ₗ.[ℂ] H} (hd : Dense (T.domain : Set H)) (x : H × H) :
    x ∈ T.adjoint.graph ↔ ∀ p ∈ T.graph, (Inner.inner ℂ p.2 x.1 : ℂ) = Inner.inner ℂ p.1 x.2 := by
  rw [LinearPMap.adjoint_graph_eq_graph_adjoint hd, Submodule.mem_adjoint_iff]
  exact ⟨fun h p hp => sub_eq_zero.mp (h p.1 p.2 hp), fun h a b hab => sub_eq_zero.mpr (h (a, b) hab)⟩

variable [CompleteSpace H] {T : H →ₗ.[ℂ] H}

theorem mem_graph_iff_inner (hT : IsSelfAdjoint T) (x : H × H) :
    x ∈ T.graph ↔ ∀ p ∈ T.graph, (Inner.inner ℂ p.2 x.1 : ℂ) = Inner.inner ℂ p.1 x.2 := by
  have h := mem_adjoint_graph hT.dense_domain x
  rwa [LinearPMap.isSelfAdjoint_def.mp hT] at h

/-- A solution of `T d + d = 0` vanishes if `T + 1` is onto. -/
theorem eq_zero_of_add_eq_zero {G : Set (H × H)} (hsolve : ∀ w : H, ∃ p ∈ G, p.2 + p.1 = w) {d : H × H}
    (hd : ∀ p ∈ G, (Inner.inner ℂ p.2 d.1 : ℂ) = Inner.inner ℂ p.1 d.2) (h0 : d.2 + d.1 = 0) : d = 0 := by
  obtain ⟨q, hq, hqd⟩ := hsolve d.1
  have h2 : d.2 = -d.1 := eq_neg_of_add_eq_zero_left h0
  have h1 : (Inner.inner ℂ d.1 d.1 : ℂ) = 0 := by
    have h4 : (Inner.inner ℂ (q.2 + q.1) d.1 : ℂ) = 0 := by
      rw [inner_add_left, hd q hq, h2, inner_neg_right, neg_add_cancel]
    rwa [hqd] at h4
  have h3 := inner_self_eq_zero.mp h1
  exact Prod.ext h3 (by rw [h2, h3, neg_zero]; rfl)

/-- A criterion for the resolvent set. -/
theorem notMem_opSpectrum (hT : IsSelfAdjoint T) (z : ℂ) (c : ℝ) (hc : 0 < c)
    (h1 : ∀ p ∈ T.graph, c * ‖p.1‖ ≤ ‖p.2 - z • p.1‖)
    (h2 : ∀ p ∈ T.graph, c * ‖p.1‖ ≤ ‖p.2 - (starRingEnd ℂ) z • p.1‖) : z ∉ opSpectrum T := by
  have hclosed : closure (T.graph : Set (H × H)) = T.graph := hT.isClosed.closure_eq
  have hbound : ∀ p ∈ T.graph, ‖p‖ ≤ (1 / c + (1 + ‖z‖ / c)) * ‖shiftMap z p‖ := by
    intro p hp
    have h3 : ‖p.1‖ ≤ 1 / c * ‖shiftMap z p‖ := by
      rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hc, mul_comm]
      exact h1 p hp
    have h4 : ‖p.2‖ ≤ (1 + ‖z‖ / c) * ‖shiftMap z p‖ := by
      have h5 : ‖p.2‖ ≤ ‖shiftMap z p‖ + ‖z‖ * ‖p.1‖ := by
        rw [← norm_smul]
        calc ‖p.2‖ = ‖shiftMap z p + z • p.1‖ := by rw [shiftMap_apply, sub_add_cancel]
          _ ≤ _ := norm_add_le _ _
      have h6 := mul_le_mul_of_nonneg_left h3 (norm_nonneg z)
      calc ‖p.2‖ ≤ ‖shiftMap z p‖ + ‖z‖ * (1 / c * ‖shiftMap z p‖) := by linarith
        _ = _ := by ring
    have h7 : 0 ≤ 1 / c * ‖shiftMap z p‖ := by positivity
    have h8 : 0 ≤ (1 + ‖z‖ / c) * ‖shiftMap z p‖ := by positivity
    rw [add_mul]
    exact max_le (by linarith) (by linarith)
  have hdense : ∀ (w : H) (ε : ℝ), 0 < ε → ∃ p ∈ T.graph, ‖shiftMap z p - w‖ < ε := by
    intro w ε hε
    have htop : (T.graph.map (shiftMap z).toLinearMap).topologicalClosure = ⊤ := by
      rw [Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
      intro v hv
      rw [Submodule.mem_orthogonal] at hv
      have hmem : (v, (starRingEnd ℂ) z • v) ∈ T.graph := by
        rw [mem_graph_iff_inner hT]
        intro p hp
        have h3 : (Inner.inner ℂ (p.2 - z • p.1) v : ℂ) = 0 := hv _ ⟨p, hp, rfl⟩
        rw [inner_sub_left, inner_smul_left, sub_eq_zero] at h3
        rw [inner_smul_right]
        exact h3
      have h3 := h2 _ hmem
      dsimp only at h3
      rw [sub_self, norm_zero] at h3
      exact norm_le_zero_iff.mp (nonpos_of_mul_nonpos_right h3 hc)
    have hw : w ∈ closure ((T.graph.map (shiftMap z).toLinearMap : Submodule ℂ H) : Set H) := by
      rw [← Submodule.topologicalClosure_coe, htop]
      trivial
    obtain ⟨_, ⟨p, hp, rfl⟩, h3⟩ := Metric.mem_closure_iff.mp hw ε hε
    refine ⟨p, hp, ?_⟩
    rw [← dist_eq_norm, dist_comm]
    exact h3
  let A : T.graph →ₗ[ℂ] H := (shiftMap z).toLinearMap ∘ₗ T.graph.subtype
  have hA : ∀ p : T.graph, A p = p.1.2 - z • p.1.1 := fun p => rfl
  have hbij : Function.Bijective A := by
    constructor
    · rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro p hp
      have h3 := hbound p.1 p.2
      have h4 : shiftMap z p.1 = 0 := hp
      rw [h4, norm_zero, mul_zero] at h3
      exact Subtype.ext (norm_le_zero_iff.mp h3)
    · intro w
      obtain ⟨p, hp, h3⟩ := surjective_of_bound T.graph (shiftMap z) _ hbound hdense w
      rw [hclosed] at hp
      exact ⟨⟨p, hp⟩, h3⟩
  let e : T.graph ≃ₗ[ℂ] H := LinearEquiv.ofBijective A hbij
  have he : ∀ v, (e.symm v).1.2 - z • (e.symm v).1.1 = v := fun v => e.apply_symm_apply v
  let B : H →L[ℂ] H := (LinearMap.fst ℂ H H ∘ₗ T.graph.subtype ∘ₗ e.symm.toLinearMap).mkContinuous (1 / c) fun v => by
    change ‖(e.symm v).1.1‖ ≤ _
    rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hc, mul_comm]
    have h3 := h1 _ (e.symm v).2
    rwa [he] at h3
  have hB : ∀ v, B v = (e.symm v).1.1 := fun v => rfl
  intro hz
  refine hz ⟨B, fun v => ?_, fun u => ?_⟩
  · obtain ⟨y, hy1, hy2⟩ := (LinearPMap.mem_graph_iff T).mp (e.symm v).2
    have h3 : B v ∈ T.domain := by rw [hB, ← hy1]; exact y.2
    refine ⟨h3, ?_⟩
    have h4 : (⟨B v, h3⟩ : T.domain) = y := Subtype.ext ((hB v).trans hy1.symm)
    rw [h4, hy2, hB]
    exact he v
  · have h3 : e ⟨((u : H), T u), T.mem_graph u⟩ = T u - z • (u : H) := rfl
    rw [hB, ← h3, e.symm_apply_apply]

theorem mem_closure_of_core {S : Submodule ℂ (H × H)}
    (hcore : ∀ (u : T.domain) (ε : ℝ), 0 < ε → ∃ p ∈ S, ‖p.1 - u‖ < ε ∧ ‖p.2 - T u‖ < ε) :
    ∀ x ∈ T.graph, x ∈ closure (S : Set (H × H)) := by
  intro x hx
  obtain ⟨u, h1, h2⟩ := (LinearPMap.mem_graph_iff T).mp hx
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨p, hp, h3, h4⟩ := hcore u ε hε
  refine ⟨p, hp, ?_⟩
  rw [dist_comm, dist_eq_norm]
  rw [h1] at h3
  rw [h2] at h4
  exact max_lt h3 h4

end Operator

open Operator

variable [CompleteSpace H]

/-- A symmetric nonnegative operator for which `T + 1` has dense range has a self-adjoint extension. -/
theorem exists_selfAdjoint_extension (S : Submodule ℂ (H × H))
    (hsym : ∀ p ∈ S, ∀ q ∈ S, Inner.inner ℂ p.1 q.2 = (Inner.inner ℂ p.2 q.1 : ℂ))
    (hpos : ∀ p ∈ S, 0 ≤ (Inner.inner ℂ p.1 p.2 : ℂ).re)
    (hrange : ∀ (w : H) (ε : ℝ), 0 < ε → ∃ p ∈ S, ‖p.2 + p.1 - w‖ < ε)
    (hdom : ∀ u : H, (∀ p ∈ S, Inner.inner ℂ u p.1 = (0 : ℂ)) → u = 0) :
    ∃ T : H →ₗ.[ℂ] H, IsSelfAdjoint T ∧ ∀ p ∈ S, p ∈ T.graph := by
  have hmem : ∀ p, p ∈ S.topologicalClosure ↔ p ∈ closure (S : Set (H × H)) := fun p => Iff.rfl
  have hsym1 : ∀ p ∈ S.topologicalClosure, ∀ q ∈ S, Inner.inner ℂ p.1 q.2 = (Inner.inner ℂ p.2 q.1 : ℂ) := by
    intro p hp q hq
    exact closure_minimal (s := (S : Set (H × H))) (t := {p | Inner.inner ℂ p.1 q.2 = (Inner.inner ℂ p.2 q.1 : ℂ)})
      (fun p hp => hsym p hp q hq) (isClosed_eq (by fun_prop) (by fun_prop)) hp
  have hsym2 : ∀ p ∈ S.topologicalClosure, ∀ q ∈ S.topologicalClosure, Inner.inner ℂ p.1 q.2 = (Inner.inner ℂ p.2 q.1 : ℂ) := by
    intro p hp q hq
    exact closure_minimal (s := (S : Set (H × H))) (t := {q | Inner.inner ℂ p.1 q.2 = (Inner.inner ℂ p.2 q.1 : ℂ)})
      (fun q hq => hsym1 p hp q hq) (isClosed_eq (by fun_prop) (by fun_prop)) hq
  have hzero : ∀ x ∈ S.topologicalClosure, x.1 = 0 → x.2 = 0 := by
    intro x hx h0
    refine hdom _ fun q hq => ?_
    rw [← hsym1 x hx q hq, h0, inner_zero_left]
  set T := S.topologicalClosure.toLinearPMap with hTdef
  have hgraph : T.graph = S.topologicalClosure := Submodule.toLinearPMap_graph_eq _ hzero
  have hST : ∀ p ∈ S, p ∈ T.graph := fun p hp => by
    rw [hgraph]
    exact S.le_topologicalClosure hp
  have hd : Dense (T.domain : Set H) := by
    rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
    intro u hu
    refine hdom u fun p hp => ?_
    rw [Submodule.mem_orthogonal'] at hu
    exact hu _ (LinearPMap.mem_domain_of_mem_graph (hST p hp))
  refine ⟨T, ?_, hST⟩
  rw [LinearPMap.isSelfAdjoint_def]
  refine LinearPMap.eq_of_eq_graph ?_
  ext x
  constructor
  · intro hx
    obtain ⟨p, hp, hpx⟩ := exists_solution S hpos hrange (x.2 + x.1)
    have hp' : p ∈ T.graph := by rw [hgraph]; exact hp
    have hpa : p ∈ T.adjoint.graph := by
      rw [mem_adjoint_graph hd]
      intro q hq
      rw [hgraph] at hq
      exact (hsym2 q hq p hp).symm
    have hdiff : x - p = 0 := by
      refine eq_zero_of_add_eq_zero (exists_solution S hpos hrange) (fun q hq => ?_) ?_
      · exact (mem_adjoint_graph hd _).mp (T.adjoint.graph.sub_mem hx hpa) q (by rw [hgraph]; exact hq)
      · change (x.2 - p.2) + (x.1 - p.1) = 0
        rw [sub_add_sub_comm, hpx, sub_self]
    rw [sub_eq_zero.mp hdiff]
    exact hp'
  · intro hx
    rw [mem_adjoint_graph hd]
    intro q hq
    rw [hgraph] at hx hq
    exact (hsym2 q hq x hx).symm

/-- Under the same conditions `S` is a core of every self-adjoint extension. -/
theorem core_of_dense_range (S : Submodule ℂ (H × H)) (T : H →ₗ.[ℂ] H) (hT : IsSelfAdjoint T) (hS : ∀ p ∈ S, p ∈ T.graph)
    (hpos : ∀ p ∈ S, 0 ≤ (Inner.inner ℂ p.1 p.2 : ℂ).re)
    (hrange : ∀ (w : H) (ε : ℝ), 0 < ε → ∃ p ∈ S, ‖p.2 + p.1 - w‖ < ε) (u : T.domain) (ε : ℝ) (hε : 0 < ε) :
    ∃ p ∈ S, ‖p.1 - u‖ < ε ∧ ‖p.2 - T u‖ < ε := by
  have hle : closure (S : Set (H × H)) ⊆ T.graph := closure_minimal hS hT.isClosed
  obtain ⟨p, hp, hpx⟩ := exists_solution S hpos hrange (T u + u)
  have hdiff : ((u : H), T u) - p = 0 := by
    refine eq_zero_of_add_eq_zero (exists_solution S hpos hrange) (fun q hq => ?_) ?_
    · exact (mem_graph_iff_inner hT _).mp (T.graph.sub_mem (T.mem_graph u) (hle hp)) q (hle hq)
    · change (T u - p.2) + ((u : H) - p.1) = 0
      rw [sub_add_sub_comm, hpx, sub_self]
  rw [← sub_eq_zero.mp hdiff] at hp
  obtain ⟨q, hq, h1⟩ := Metric.mem_closure_iff.mp hp ε hε
  rw [dist_comm, dist_eq_norm] at h1
  exact ⟨q, hq, (le_max_left _ _).trans_lt h1, (le_max_right _ _).trans_lt h1⟩

/-- The spectrum of a self-adjoint operator is real. -/
theorem im_eq_zero_of_mem_opSpectrum (T : H →ₗ.[ℂ] H) (hT : IsSelfAdjoint T) (z : ℂ) (hz : z ∈ opSpectrum T) : z.im = 0 := by
  by_contra him
  have key : ∀ (y : ℂ) (p : H × H), p ∈ T.graph → |y.im| * ‖p.1‖ ≤ ‖p.2 - y • p.1‖ := by
    intro y p hp
    have h1 : (Inner.inner ℂ p.1 p.2 : ℂ).im = 0 := by
      have h2 := (mem_graph_iff_inner hT p).mp hp p hp
      rw [← inner_conj_symm] at h2
      exact Complex.conj_eq_iff_im.mp h2
    have h2 : (Inner.inner ℂ p.1 (p.2 - y • p.1) : ℂ).im = -(y.im * ‖p.1‖ ^ 2) := by
      rw [inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, Complex.sub_im, h1, zero_sub]
      have h3 : ((‖p.1‖ : ℂ)) ^ 2 = ((‖p.1‖ ^ 2 : ℝ) : ℂ) := by push_cast; rfl
      change -(y * ((‖p.1‖ : ℂ)) ^ 2).im = _
      rw [h3, Complex.im_mul_ofReal]
    have h3 : |y.im| * ‖p.1‖ ^ 2 ≤ ‖p.1‖ * ‖p.2 - y • p.1‖ := by
      have h4 := (Complex.abs_im_le_norm _).trans (norm_inner_le_norm (𝕜 := ℂ) p.1 (p.2 - y • p.1))
      rwa [h2, abs_neg, abs_mul, abs_of_nonneg (sq_nonneg ‖p.1‖)] at h4
    rcases (norm_nonneg p.1).eq_or_lt with h0 | h0
    · rw [← h0, mul_zero]
      exact norm_nonneg _
    · refine le_of_mul_le_mul_left ?_ h0
      linarith [h3, show ‖p.1‖ * (|y.im| * ‖p.1‖) = |y.im| * ‖p.1‖ ^ 2 by ring]
  refine notMem_opSpectrum hT z |z.im| (abs_pos.mpr him) (key z) (fun p hp => ?_) hz
  have h := key ((starRingEnd ℂ) z) p hp
  rwa [Complex.conj_im, abs_neg] at h

/-- A real number is in the spectrum if and only if it has approximate eigenvectors in the core. -/
theorem mem_opSpectrum_iff (S : Submodule ℂ (H × H)) (T : H →ₗ.[ℂ] H) (hT : IsSelfAdjoint T) (hS : ∀ p ∈ S, p ∈ T.graph)
    (hcore : ∀ (u : T.domain) (ε : ℝ), 0 < ε → ∃ p ∈ S, ‖p.1 - u‖ < ε ∧ ‖p.2 - T u‖ < ε) (lam : ℝ) :
    (lam : ℂ) ∈ opSpectrum T ↔ ∀ ε : ℝ, 0 < ε → ∃ p ∈ S, p.1 ≠ 0 ∧ ‖p.2 - (lam : ℂ) • p.1‖ < ε * ‖p.1‖ := by
  constructor
  · intro hlam
    by_contra hc
    push Not at hc
    obtain ⟨ε, hε, h⟩ := hc
    have h1 : ∀ p ∈ T.graph, ε * ‖p.1‖ ≤ ‖p.2 - (lam : ℂ) • p.1‖ := by
      intro p hp
      refine closure_minimal (s := (S : Set (H × H))) (t := {p | ε * ‖p.1‖ ≤ ‖p.2 - (lam : ℂ) • p.1‖}) (fun p hp => ?_)
        (isClosed_le (by fun_prop) (by fun_prop)) (mem_closure_of_core hcore p hp)
      by_cases h0 : p.1 = 0
      · change ε * ‖p.1‖ ≤ _
        rw [h0, norm_zero, mul_zero]
        exact norm_nonneg _
      · exact h p hp h0
    exact notMem_opSpectrum hT _ ε hε h1 (fun p hp => by rw [Complex.conj_ofReal]; exact h1 p hp) hlam
  · intro h hz
    obtain ⟨B, -, hB⟩ := hz
    obtain ⟨p, hp, h0, h1⟩ := h (1 / (‖B‖ + 1)) (by positivity)
    obtain ⟨u, hu1, hu2⟩ := (LinearPMap.mem_graph_iff T).mp (hS p hp)
    have h2 := hB u
    rw [hu1, hu2] at h2
    have h3 : ‖p.1‖ ≤ ‖B‖ * ‖p.2 - (lam : ℂ) • p.1‖ := by
      conv_lhs => rw [← h2]
      exact B.le_opNorm _
    have h4 : 0 < ‖p.1‖ := norm_pos_iff.mpr h0
    rw [one_div, inv_mul_eq_div, lt_div_iff₀ (by positivity)] at h1
    nlinarith [norm_nonneg (p.2 - (lam : ℂ) • p.1)]

/-- A variance bound on the core gives a simple eigenvalue `0` and a gap. -/
theorem gap_of_variance_bound (S : Submodule ℂ (H × H)) (T : H →ₗ.[ℂ] H) (hT : IsSelfAdjoint T) (hS : ∀ p ∈ S, p ∈ T.graph)
    (hcore : ∀ (u : T.domain) (ε : ℝ), 0 < ε → ∃ p ∈ S, ‖p.1 - u‖ < ε ∧ ‖p.2 - T u‖ < ε)
    (Ω : H) (hΩ : ‖Ω‖ = 1) (hΩS : (Ω, 0) ∈ S) (γ : ℝ) (hγ : 0 < γ)
    (hvar : ∀ p ∈ S, γ * (‖p.1‖ ^ 2 - ‖(Inner.inner ℂ Ω p.1 : ℂ)‖ ^ 2) ≤ (Inner.inner ℂ p.1 p.2 : ℂ).re) :
    (∀ u : T.domain, T u = 0 → ∃ c : ℂ, (u : H) = c • Ω) ∧
      ∀ lam : ℝ, (lam : ℂ) ∈ opSpectrum T → lam ≠ 0 → γ ≤ lam := by
  have hvarT : ∀ p ∈ T.graph, γ * (‖p.1‖ ^ 2 - ‖(Inner.inner ℂ Ω p.1 : ℂ)‖ ^ 2) ≤ (Inner.inner ℂ p.1 p.2 : ℂ).re := by
    intro p hp
    exact closure_minimal (s := (S : Set (H × H)))
      (t := {p | γ * (‖p.1‖ ^ 2 - ‖(Inner.inner ℂ Ω p.1 : ℂ)‖ ^ 2) ≤ (Inner.inner ℂ p.1 p.2 : ℂ).re}) hvar
      (isClosed_le (by fun_prop) (Complex.continuous_re.comp (by fun_prop))) (mem_closure_of_core hcore p hp)
  have hΩΩ : (Inner.inner ℂ Ω Ω : ℂ) = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hΩ]
    norm_num
  -- the part of a vector orthogonal to `Ω`
  have hsplit : ∀ v : H, ‖v‖ ^ 2 = ‖(Inner.inner ℂ Ω v : ℂ)‖ ^ 2 + ‖v - (Inner.inner ℂ Ω v : ℂ) • Ω‖ ^ 2 := by
    intro v
    have h1 : (Inner.inner ℂ ((Inner.inner ℂ Ω v : ℂ) • Ω) (v - (Inner.inner ℂ Ω v : ℂ) • Ω) : ℂ) = 0 := by
      rw [inner_smul_left, inner_sub_right, inner_smul_right, hΩΩ, mul_one, sub_self, mul_zero]
    have h2 := @norm_add_sq ℂ H _ _ _ ((Inner.inner ℂ Ω v : ℂ) • Ω) (v - (Inner.inner ℂ Ω v : ℂ) • Ω)
    rw [h1, add_sub_cancel, norm_smul, hΩ, mul_one] at h2
    simpa using h2
  constructor
  · intro u hu
    refine ⟨Inner.inner ℂ Ω (u : H), ?_⟩
    have h1 := hvarT _ (T.mem_graph u)
    dsimp only at h1
    rw [hu, inner_zero_right, Complex.zero_re] at h1
    have h2 := hsplit u
    have h3 : ‖(u : H)‖ ^ 2 - ‖(Inner.inner ℂ Ω (u : H) : ℂ)‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right h1 hγ
    have h4 : ‖(u : H) - (Inner.inner ℂ Ω (u : H) : ℂ) • Ω‖ ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
    exact sub_eq_zero.mp (norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h4))
  · intro lam hlam h0
    by_contra hlt
    push Not at hlt
    have hc : 0 < min |lam| (γ - lam) := lt_min (abs_pos.mpr h0) (by linarith)
    refine absurd hlam ?_
    have key : ∀ p ∈ T.graph, min |lam| (γ - lam) * ‖p.1‖ ≤ ‖p.2 - (lam : ℂ) • p.1‖ := by
      intro p hp
      set a : ℂ := Inner.inner ℂ Ω p.1 with ha
      set v := p.1 - a • Ω with hv
      have hvG : (v, p.2) ∈ T.graph := by
        have h1 := T.graph.sub_mem hp (T.graph.smul_mem a (hS _ hΩS))
        have h2 : p - a • ((Ω, 0) : H × H) = (v, p.2) := Prod.ext rfl (by simp)
        rwa [h2] at h1
      have hΩv : (Inner.inner ℂ Ω v : ℂ) = 0 := by rw [hv, inner_sub_right, inner_smul_right, hΩΩ, mul_one, ← ha, sub_self]
      have hΩw : (Inner.inner ℂ Ω p.2 : ℂ) = 0 := by
        have h1 := (mem_graph_iff_inner hT _).mp hp _ (hS _ hΩS)
        dsimp only at h1
        rw [← h1, inner_zero_left]
      have h1 := hvarT _ hvG
      dsimp only at h1
      rw [hΩv, norm_zero, zero_pow two_ne_zero, sub_zero] at h1
      -- the residual splits into orthogonal parts
      have h2 := hsplit (p.2 - (lam : ℂ) • p.1)
      have h3 : (Inner.inner ℂ Ω (p.2 - (lam : ℂ) • p.1) : ℂ) = -((lam : ℂ) * a) := by
        rw [inner_sub_right, hΩw, inner_smul_right, zero_sub]
      have h4 : p.2 - (lam : ℂ) • p.1 - (Inner.inner ℂ Ω (p.2 - (lam : ℂ) • p.1) : ℂ) • Ω = p.2 - (lam : ℂ) • v := by
        rw [h3, hv, smul_sub, smul_smul, neg_smul]
        abel
      rw [h4, h3, norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs] at h2
      have h5 : (γ - lam) * ‖v‖ ≤ ‖p.2 - (lam : ℂ) • v‖ := by
        have h6 : (γ - lam) * ‖v‖ ^ 2 ≤ (Inner.inner ℂ v (p.2 - (lam : ℂ) • v) : ℂ).re := by
          have h7 : (Inner.inner ℂ v ((lam : ℂ) • v) : ℂ).re = lam * ‖v‖ ^ 2 := by
            rw [inner_smul_right, Complex.re_ofReal_mul]
            congr 1
            exact inner_self_eq_norm_sq (𝕜 := ℂ) v
          rw [inner_sub_right, Complex.sub_re, h7]
          linarith
        have h8 := h6.trans ((Complex.re_le_norm _).trans (norm_inner_le_norm v (p.2 - (lam : ℂ) • v)))
        rcases (norm_nonneg v).eq_or_lt with h9 | h9
        · rw [← h9, mul_zero]
          exact norm_nonneg _
        · refine le_of_mul_le_mul_left ?_ h9
          linarith [h8, show ‖v‖ * ((γ - lam) * ‖v‖) = (γ - lam) * ‖v‖ ^ 2 by ring]
      have h6 := hsplit p.1
      rw [← ha, ← hv] at h6
      refine le_of_sq_le_sq ?_ (norm_nonneg _)
      have h7 : (min |lam| (γ - lam) * ‖a‖) ^ 2 ≤ (|lam| * ‖a‖) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg _)) 2
      have h8 : (min |lam| (γ - lam) * ‖v‖) ^ 2 ≤ ‖p.2 - (lam : ℂ) • v‖ ^ 2 :=
        pow_le_pow_left₀ (by positivity) ((mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _)).trans h5) 2
      calc (min |lam| (γ - lam) * ‖p.1‖) ^ 2 = (min |lam| (γ - lam) * ‖a‖) ^ 2 + (min |lam| (γ - lam) * ‖v‖) ^ 2 := by
            rw [mul_pow, h6]; ring
        _ ≤ _ := by rw [h2]; exact add_le_add h7 h8
    exact notMem_opSpectrum hT _ _ hc key fun p hp => by rw [Complex.conj_ofReal]; exact key p hp

end UniqueGroundState1DSpectralGap
