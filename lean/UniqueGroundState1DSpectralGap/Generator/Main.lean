-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import UniqueGroundState1DSpectralGap.Generator.Abstract
public import UniqueGroundState1DSpectralGap.Generator.DenseRange
public import UniqueGroundState1DSpectralGap.Generator.LineRep
public import UniqueGroundState1DSpectralGap.Generator.Window
public import UniqueGroundState1DSpectralGap.Joining.JoinResidual

@[expose] public section

namespace UniqueGroundState1DSpectralGap

open scoped BigOperators Matrix ComplexOrder
open Filter Topology

/-! # The spectrum of the line is the spectrum of the Hamiltonian in the cyclic representation -/

namespace Generator

section
variable {spec : SpinChainSpec} {ω : InfiniteLineState spec.d} (R : LineRepresentation ω)

theorem pi_embed (a : ℤ) {len N : ℕ} (o : ℕ) (h : o + len ≤ N) (X : LocalObs spec.d len) :
    R.π a N (embedSubinterval o h X) = R.π (a + o) len X := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le h
  have h1 := R.π_shiftEmbed (a + o) o len r X
  rw [add_sub_cancel_right, shiftEmbed_eq_embedSubinterval] at h1
  exact h1

theorem commutatorVector_embed (a : ℤ) {len N : ℕ} (o : ℕ) (h : o + len ≤ N) (X : LocalObs spec.d len) :
    R.commutatorVector a N (embedSubinterval o h X) = R.commutatorVector (a + o) len X := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le h
  have h1 := localCommutator_shiftEmbed spec o len r X
  rw [shiftEmbed_eq_embedSubinterval] at h1
  unfold LineRepresentation.commutatorVector
  rw [h1, pi_embed]
  congr 3
  ring

theorem localCommutator_add (m : ℕ) (X Y : LocalObs spec.d m) :
    localCommutator spec m (X + Y) = localCommutator spec m X + localCommutator spec m Y := by
  unfold localCommutator
  simp only [shiftEmbed_eq_embedSubinterval, embedSubinterval_add]
  noncomm_ring

theorem localCommutator_smul (m : ℕ) (c : ℂ) (X : LocalObs spec.d m) :
    localCommutator spec m (c • X) = c • localCommutator spec m X := by
  unfold localCommutator
  simp only [shiftEmbed_eq_embedSubinterval, embedSubinterval_smul, Matrix.mul_smul, Matrix.smul_mul, smul_sub]

/-- The pair `(X Ω, [H, X] Ω)`. -/
noncomputable def pair (a : ℤ) (m : ℕ) (X : LocalObs spec.d m) : R.H × R.H := (R.π a m X R.Ω, R.commutatorVector a m X)

theorem pair_embed (a : ℤ) {len N : ℕ} (o : ℕ) (h : o + len ≤ N) (X : LocalObs spec.d len) :
    pair R a N (embedSubinterval o h X) = pair R (a + o) len X := by
  unfold pair
  rw [pi_embed, commutatorVector_embed]

theorem pair_add (a : ℤ) (m : ℕ) (X Y : LocalObs spec.d m) : pair R a m (X + Y) = pair R a m X + pair R a m Y := by
  unfold pair LineRepresentation.commutatorVector
  rw [localCommutator_add, map_add, map_add, ContinuousLinearMap.add_apply, ContinuousLinearMap.add_apply, Prod.mk_add_mk]

theorem pair_smul (a : ℤ) (m : ℕ) (c : ℂ) (X : LocalObs spec.d m) : pair R a m (c • X) = c • pair R a m X := by
  unfold pair LineRepresentation.commutatorVector
  rw [localCommutator_smul, map_smul, map_smul, ContinuousLinearMap.smul_apply, ContinuousLinearMap.smul_apply, Prod.smul_mk]

/-- Two local operators, seen in a common window. -/
theorem exists_common_window (a a' : ℤ) (m m' : ℕ) (X : LocalObs spec.d m) (X' : LocalObs spec.d m') :
    ∃ (b : ℤ) (N : ℕ) (Y Y' : LocalObs spec.d N), pair R b N Y = pair R a m X ∧ pair R b N Y' = pair R a' m' X' := by
  obtain ⟨o, ho⟩ : ∃ o : ℕ, min a a' + o = a := ⟨(a - min a a').toNat, by omega⟩
  obtain ⟨o', ho'⟩ : ∃ o' : ℕ, min a a' + o' = a' := ⟨(a' - min a a').toNat, by omega⟩
  refine ⟨min a a', max (o + m) (o' + m'), embedSubinterval o (le_max_left _ _) X, embedSubinterval o' (le_max_right _ _) X', ?_, ?_⟩
  · rw [pair_embed, ho]
  · rw [pair_embed, ho']

/-- The space of all pairs `(X Ω, [H, X] Ω)`. -/
noncomputable def pairs : Submodule ℂ (R.H × R.H) where
  carrier := { p | ∃ (a : ℤ) (m : ℕ) (X : LocalObs spec.d m), pair R a m X = p }
  zero_mem' := ⟨0, 0, 0, by simpa using pair_smul R 0 0 0 0⟩
  add_mem' := by
    rintro _ _ ⟨a, m, X, rfl⟩ ⟨a', m', X', rfl⟩
    obtain ⟨b, N, Y, Y', h, h'⟩ := exists_common_window R a a' m m' X X'
    exact ⟨b, N, Y + Y', by rw [pair_add, h, h']⟩
  smul_mem' := by
    rintro c _ ⟨a, m, X, rfl⟩
    exact ⟨a, m, c • X, pair_smul R a m c X⟩

theorem inner_pi (a : ℤ) (m : ℕ) (X Y : LocalObs spec.d m) :
    Inner.inner ℂ (R.π a m X R.Ω) (R.π a m Y R.Ω) = ω.eval a m (Xᴴ * Y) := by
  rw [← R.π_star, ← R.π_state, R.π_mul]
  rfl

theorem pi_enlarge (a : ℤ) (m : ℕ) (X : LocalObs spec.d m) : R.π a m X =
    R.π (a - ↑(spec.r - 1)) ((spec.r - 1) + m + (spec.r - 1)) (shiftEmbed (spec.r - 1) m (spec.r - 1) X) :=
  (R.π_shiftEmbed a _ m _ X).symm

theorem norm_sq_pi (a : ℤ) (m : ℕ) (X : LocalObs spec.d m) : ‖R.π a m X R.Ω‖ ^ 2 = (ω.eval a m (Xᴴ * X)).re := by
  rw [← inner_pi]
  exact (inner_self_eq_norm_sq (𝕜 := ℂ) _).symm

theorem inner_pi_commutator (a : ℤ) (m : ℕ) (X : LocalObs spec.d m) :
    Inner.inner ℂ (R.π a m X R.Ω) (R.commutatorVector a m X) = localEnergy spec ω a m X := by
  rw [pi_enlarge]
  exact inner_pi R _ _ _ _

theorem norm_sq_residual (a : ℤ) (m : ℕ) (X : LocalObs spec.d m) (lam : ℝ) :
    ‖R.commutatorVector a m X - (lam : ℂ) • R.π a m X R.Ω‖ ^ 2 = (localResidualSq spec ω a m lam X).re := by
  unfold localResidualSq
  dsimp only
  rw [← norm_sq_pi R, map_sub, map_smul, ← pi_enlarge]
  rfl

theorem norm_Ω : ‖R.Ω‖ = 1 := by
  have h := norm_sq_pi R 0 0 1
  rw [R.π_one, Matrix.conjTranspose_one, one_mul, ω.map_one, Complex.one_re] at h
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp h

theorem Ω_mem_pairs : (R.Ω, (0 : R.H)) ∈ pairs R := by
  refine ⟨0, 0, 1, ?_⟩
  unfold pair LineRepresentation.commutatorVector localCommutator
  simp [R.π_one, meetingHam]

theorem pairs_pos (hω : IsGroundState spec ω) (p : R.H × R.H) (hp : p ∈ pairs R) : 0 ≤ (Inner.inner ℂ p.1 p.2 : ℂ).re := by
  obtain ⟨a, m, X, rfl⟩ := hp
  unfold pair
  rw [inner_pi_commutator]
  exact (hω a m X).2

theorem pairs_symm (hω : IsGroundState spec ω) (p : R.H × R.H) (hp : p ∈ pairs R) (q : R.H × R.H) (hq : q ∈ pairs R) :
    Inner.inner ℂ p.1 q.2 = (Inner.inner ℂ p.2 q.1 : ℂ) := by
  obtain ⟨a, m, X, rfl⟩ := hp
  obtain ⟨a', m', X', rfl⟩ := hq
  obtain ⟨b, N, Y, Y', h, h'⟩ := exists_common_window R a a' m m' X X'
  rw [← h, ← h']
  unfold pair
  rw [pi_enlarge, pi_enlarge R b N Y']
  unfold LineRepresentation.commutatorVector
  rw [inner_pi, inner_pi]
  have hM : (meetingHam spec N)ᴴ = meetingHam spec N := by
    unfold meetingHam
    cases N with
    | zero => exact Matrix.conjTranspose_zero
    | succ N =>
      rw [Matrix.conjTranspose_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [embedSubinterval_conjTranspose, spec.hp_herm.eq]
  have hc := Joinoperator.groundState_commutator hω b N (Yᴴ * Y')
  have hs : (shiftEmbed (spec.r - 1) N (spec.r - 1) Y)ᴴ * localCommutator spec N Y' -
      (localCommutator spec N Y)ᴴ * shiftEmbed (spec.r - 1) N (spec.r - 1) Y' = localCommutator spec N (Yᴴ * Y') := by
    unfold localCommutator
    simp only [shiftEmbed_eq_embedSubinterval, embedSubinterval_mul, ← embedSubinterval_conjTranspose, Matrix.conjTranspose_sub,
      Matrix.conjTranspose_mul, hM]
    noncomm_ring
  rw [← sub_eq_zero, ← Purity2.eval_sub, hs]
  exact hc

theorem dense_pairs_fst (w : R.H) (ε : ℝ) (hε : 0 < ε) : ∃ (a : ℤ) (m : ℕ) (X : LocalObs spec.d m), ‖R.π a m X R.Ω - w‖ < ε := by
  have h : ((pairs R).map (LinearMap.fst ℂ R.H R.H)).topologicalClosure = ⊤ := by
    rw [Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
    intro u hu
    refine R.cyclic u fun a m X => ?_
    rw [Submodule.mem_orthogonal'] at hu
    exact hu _ ⟨pair R a m X, ⟨a, m, X, rfl⟩, rfl⟩
  have hw : w ∈ closure (((pairs R).map (LinearMap.fst ℂ R.H R.H) : Submodule ℂ R.H) : Set R.H) := by
    rw [← Submodule.topologicalClosure_coe, h]
    trivial
  obtain ⟨_, ⟨_, ⟨a, m, X, rfl⟩, rfl⟩, h1⟩ := Metric.mem_closure_iff.mp hw ε hε
  refine ⟨a, m, X, ?_⟩
  rw [← dist_eq_norm, dist_comm]
  exact h1

/-- The operator plus one has dense range on the local vectors. -/
theorem pairs_dense_range (hω : IsGroundState spec ω) (huniq : HasUniqueGroundState spec) (w : R.H) (ε : ℝ) (hε : 0 < ε) :
    ∃ p ∈ pairs R, ‖p.2 + p.1 - w‖ < ε := by
  obtain ⟨a, m, x, hx⟩ := dense_pairs_fst R w (ε / 2) (half_pos hε)
  obtain ⟨j, y, hy⟩ := exists_local_resolvent spec ω hω huniq a m x ((ε / 4) ^ 2) (by positivity)
  refine ⟨pair R (a - j) (j + m + j) y, ⟨_, _, _, rfl⟩, ?_⟩
  rw [← norm_sq_pi R] at hy
  have h1 : R.π (a - j - ↑(spec.r - 1)) ((spec.r - 1) + (j + m + j) + (spec.r - 1)) (defect spec x j y) R.Ω =
      R.commutatorVector (a - j) (j + m + j) y + R.π (a - j) (j + m + j) y R.Ω - R.π a m x R.Ω := by
    unfold defect
    rw [map_add, ← pi_enlarge, map_sub, R.π_shiftEmbed, ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply, ← add_sub_assoc]
    rfl
  rw [h1] at hy
  have h2 := (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp hy
  calc _ = ‖(R.commutatorVector (a - j) (j + m + j) y + R.π (a - j) (j + m + j) y R.Ω - R.π a m x R.Ω) + (R.π a m x R.Ω - w)‖ := by
        rw [sub_add_sub_cancel]
        rfl
    _ ≤ ε / 4 + ‖R.π a m x R.Ω - w‖ := (norm_add_le _ _).trans (add_le_add h2 le_rfl)
    _ < ε := by linarith

theorem pairs_le_graph {T : R.H →ₗ.[ℂ] R.H} (hT : IsHamiltonian spec R T) : ∀ p ∈ pairs R, p ∈ T.graph := by
  rintro _ ⟨a, m, X, rfl⟩
  exact hT.apply_local a m X

end

end Generator

open Generator

/-- **The Hamiltonian exists.** For a unique ground state every cyclic representation carries a self-adjoint operator `T` with
`T X Ω = [H, X] Ω` for all local `X`. -/
theorem exists_hamiltonian (spec : SpinChainSpec) (ω : InfiniteLineState spec.d) (hω : IsGroundState spec ω)
    (huniq : HasUniqueGroundState spec) (R : LineRepresentation ω) : ∃ T : R.H →ₗ.[ℂ] R.H, IsHamiltonian spec R T := by
  obtain ⟨T, hT, hS⟩ := exists_selfAdjoint_extension (pairs R) (pairs_symm R hω) (pairs_pos R hω) (pairs_dense_range R hω huniq)
    fun u hu => R.cyclic u fun a m X => hu _ ⟨a, m, X, rfl⟩
  exact ⟨T, hT, fun a m X => hS _ ⟨a, m, X, rfl⟩⟩

/-- **The local vectors are a core.** Every vector of the domain is a limit of local vectors in the graph norm. -/
theorem local_vectors_core (spec : SpinChainSpec) (ω : InfiniteLineState spec.d) (hω : IsGroundState spec ω)
    (huniq : HasUniqueGroundState spec) (R : LineRepresentation ω) (T : R.H →ₗ.[ℂ] R.H) (hT : IsHamiltonian spec R T)
    (u : T.domain) (ε : ℝ) (hε : 0 < ε) :
    ∃ (a : ℤ) (m : ℕ) (X : LocalObs spec.d m), ‖R.π a m X R.Ω - u‖ < ε ∧ ‖R.commutatorVector a m X - T u‖ < ε := by
  obtain ⟨_, ⟨a, m, X, rfl⟩, h⟩ := core_of_dense_range (pairs R) T hT.selfAdjoint (pairs_le_graph R hT) (pairs_pos R hω)
    (pairs_dense_range R hω huniq) u ε hε
  exact ⟨a, m, X, h⟩

theorem pairs_core (spec : SpinChainSpec) (ω : InfiniteLineState spec.d) (hω : IsGroundState spec ω)
    (huniq : HasUniqueGroundState spec) (R : LineRepresentation ω) (T : R.H →ₗ.[ℂ] R.H) (hT : IsHamiltonian spec R T) :
    ∀ (u : T.domain) (ε : ℝ), 0 < ε → ∃ p ∈ pairs R, ‖p.1 - u‖ < ε ∧ ‖p.2 - T u‖ < ε :=
  core_of_dense_range (pairs R) T hT.selfAdjoint (pairs_le_graph R hT) (pairs_pos R hω) (pairs_dense_range R hω huniq)

/-- **The spectrum of the line.** `gnsSpectrum` is the spectrum of the Hamiltonian in every cyclic representation. -/
theorem opSpectrum_hamiltonian (spec : SpinChainSpec) (ω : InfiniteLineState spec.d) (hω : IsGroundState spec ω)
    (huniq : HasUniqueGroundState spec) (R : LineRepresentation ω) (T : R.H →ₗ.[ℂ] R.H) (hT : IsHamiltonian spec R T) :
    opSpectrum T = (fun lam : ℝ => (lam : ℂ)) '' gnsSpectrum spec ω := by
  have key : ∀ lam : ℝ, (lam : ℂ) ∈ opSpectrum T ↔ lam ∈ gnsSpectrum spec ω := by
    intro lam
    rw [mem_opSpectrum_iff (pairs R) T hT.selfAdjoint (pairs_le_graph R hT) (pairs_core spec ω hω huniq R T hT)]
    refine forall_congr' fun ε => forall_congr' fun hε => ?_
    constructor
    · rintro ⟨_, ⟨a, m, X, rfl⟩, h0, h1⟩
      unfold pair at h0 h1
      refine ⟨a, m, X, ?_, ?_⟩
      · rw [← norm_sq_pi R]
        exact pow_pos (norm_pos_iff.mpr h0) 2
      · rw [← norm_sq_pi R, ← norm_sq_residual R, ← mul_pow]
        exact pow_lt_pow_left₀ h1 (norm_nonneg _) two_ne_zero
    · rintro ⟨a, m, X, h0, h1⟩
      rw [← norm_sq_pi R] at h0
      rw [← norm_sq_pi R, ← norm_sq_residual R, ← mul_pow] at h1
      refine ⟨pair R a m X, ⟨a, m, X, rfl⟩, fun h => ?_, ?_⟩
      · unfold pair at h
        dsimp only at h
        rw [h, norm_zero] at h0
        norm_num at h0
      · exact lt_of_pow_lt_pow_left₀ 2 (by positivity) h1
  ext z
  constructor
  · intro hz
    have him := im_eq_zero_of_mem_opSpectrum T hT.selfAdjoint z hz
    have hzr : ((z.re : ℝ) : ℂ) = z := Complex.ext (Complex.ofReal_re _) (by rw [Complex.ofReal_im, him])
    exact ⟨z.re, (key z.re).mp (by rwa [hzr]), hzr⟩
  · rintro ⟨lam, hlam, rfl⟩
    exact (key lam).mpr hlam

/-- **The meaning of `bulkGap`.** If the unique ground state has `0 < bulkGap`, then `0` is a simple eigenvalue of the Hamiltonian and
the rest of its spectrum starts at `bulkGap` or above it. -/
theorem hamiltonian_gap (spec : SpinChainSpec) (ω : InfiniteLineState spec.d) (hω : IsGroundState spec ω)
    (huniq : HasUniqueGroundState spec) (hgap : 0 < bulkGap spec ω) (R : LineRepresentation ω) (T : R.H →ₗ.[ℂ] R.H)
    (hT : IsHamiltonian spec R T) :
    (∀ u : T.domain, T u = 0 → ∃ c : ℂ, (u : R.H) = c • R.Ω) ∧
      ∀ lam : ℝ, (lam : ℂ) ∈ opSpectrum T → lam ≠ 0 → bulkGap spec ω ≤ lam := by
  refine gap_of_variance_bound (pairs R) T hT.selfAdjoint (pairs_le_graph R hT) (pairs_core spec ω hω huniq R T hT) R.Ω
    (norm_Ω R) (Ω_mem_pairs R) (bulkGap spec ω) hgap ?_
  rintro _ ⟨a, m, X, rfl⟩
  unfold pair
  rw [inner_pi_commutator, norm_sq_pi, R.π_state]
  exact Purity2.gap_mul_variance_le spec ω hω a m X

/-- A unique ground state with `0 < bulkGap` is a gapped ground state in the usual sense. -/
theorem isGappedGroundState_of_bulkGap_pos (spec : SpinChainSpec) (ω : InfiniteLineState spec.d) (hω : IsGroundState spec ω)
    (huniq : HasUniqueGroundState spec) (hgap : 0 < bulkGap spec ω) : IsGappedGroundState spec ω := by
  obtain ⟨R⟩ := exists_lineRepresentation ω
  obtain ⟨T, hT⟩ := exists_hamiltonian spec ω hω huniq R
  obtain ⟨h1, h2⟩ := hamiltonian_gap spec ω hω huniq hgap R T hT
  refine ⟨hω, R, T, hT, local_vectors_core spec ω hω huniq R T hT, h1, bulkGap spec ω, hgap, fun z hz hz0 => ?_⟩
  have him := im_eq_zero_of_mem_opSpectrum T hT.selfAdjoint z hz
  have hzr : ((z.re : ℝ) : ℂ) = z := Complex.ext (Complex.ofReal_re _) (by rw [Complex.ofReal_im, him])
  have h3 := h2 z.re (by rwa [hzr]) fun h => hz0 (by rw [← hzr, h, Complex.ofReal_zero])
  exact h3.trans ((le_abs_self _).trans (Complex.abs_re_le_norm z))

end UniqueGroundState1DSpectralGap
