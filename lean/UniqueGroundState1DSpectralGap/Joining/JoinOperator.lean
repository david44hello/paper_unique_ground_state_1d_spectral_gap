-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import UniqueGroundState1DSpectralGap.Joining.FarCut
public import UniqueGroundState1DSpectralGap.Joining.Gns
public import UniqueGroundState1DSpectralGap.Joining.JoinResidual
public import UniqueGroundState1DSpectralGap.Joining.Mazur
public import UniqueGroundState1DSpectralGap.Joining.ProductPurity
public import UniqueGroundState1DSpectralGap.Joining.Purity
public import UniqueGroundState1DSpectralGap.Joining.SwapTrace

@[expose] public section

namespace UniqueGroundState1DSpectralGap

open scoped BigOperators Matrix ComplexOrder Kronecker
open Filter Topology

/-! # The local joining operator -/

namespace Joinoperator

open scoped InnerProductSpace

/-! ### Local operators in the cyclic representation -/

section
variable {d : ℕ} {ω : InfiniteLineState d} (G : TwoCopyGns ω)

theorem pi_embed {K N j : ℕ} (hN : N = K + j) (hj : j + (2 * K + 1) ≤ 2 * N + 1) (A : TwoCopyObs d (2 * K + 1)) :
    G.π N (embedTwoCopySub j hj A) = G.π K A := by
  subst hN; exact G.π_embed K j A

theorem pi_mul_apply (K : ℕ) (A B : TwoCopyObs d (2 * K + 1)) (u : G.H) :
    G.π K (A * B) u = G.π K A (G.π K B u) := by
  rw [G.π_mul]; rfl

theorem pi_one_apply (K : ℕ) (u : G.H) : G.π K 1 u = u := by
  rw [G.π_one]; rfl

theorem inner_pi_pi (K : ℕ) (A B : TwoCopyObs d (2 * K + 1)) (u v : G.H) :
    ⟪G.π K A u, G.π K B v⟫_ℂ = ⟪u, G.π K (Aᴴ * B) v⟫_ℂ := by
  rw [pi_mul_apply, G.π_star]

theorem norm_sq_pi (K : ℕ) (A : TwoCopyObs d (2 * K + 1)) (u : G.H) :
    (⟪u, G.π K (Aᴴ * A) u⟫_ℂ).re = ‖G.π K A u‖ ^ 2 := by
  rw [← inner_pi_pi, inner_self_eq_norm_sq_to_K]
  norm_cast

theorem inner_pi_vac (K : ℕ) (A : TwoCopyObs d (2 * K + 1)) :
    ⟪G.Φ, G.π K A G.Φ⟫_ℂ = prodState ω K A := G.π_state K A

theorem norm_sq_pi_vac (K : ℕ) (A : TwoCopyObs d (2 * K + 1)) :
    (prodState ω K (Aᴴ * A)).re = ‖G.π K A G.Φ‖ ^ 2 := by
  rw [← inner_pi_vac G, norm_sq_pi]

theorem norm_vac : ‖G.Φ‖ = 1 := by
  have h := norm_sq_pi_vac G 0 1
  rw [Matrix.conjTranspose_one, Matrix.one_mul, prodState_one, pi_one_apply, Complex.one_re] at h
  nlinarith [norm_nonneg G.Φ]

/-- The product of two local operators is local. -/
theorem exists_pi_mul (K L : ℕ) (A : TwoCopyObs d (2 * K + 1)) (B : TwoCopyObs d (2 * L + 1)) :
    ∃ (M : ℕ) (Y : TwoCopyObs d (2 * M + 1)), ∀ u, G.π M Y u = G.π K A (G.π L B u) :=
  ⟨K + L, embedTwoCopySub L (by omega) A * embedTwoCopySub K (by omega) B, fun u => by
    rw [pi_mul_apply, pi_embed G rfl, pi_embed G (Nat.add_comm K L)]⟩

theorem star_dotProduct_self {ι : Type*} [Fintype ι] (v : ι → ℂ) : star v ⬝ᵥ v = ((vecNorm v ^ 2 : ℝ) : ℂ) := by
  have h := (Complex.le_def.mp (dotProduct_star_self_nonneg v)).2
  refine Complex.ext ?_ ?_
  · rw [Complex.ofReal_re, vecNorm_sq]
  · rw [Complex.ofReal_im, ← h, Complex.zero_im]

/-- A norm bound of a matrix is a norm bound of its operator. -/
theorem norm_pi_le {K : ℕ} {A : TwoCopyObs d (2 * K + 1)} {C : ℝ} (hC : 0 ≤ C)
    (hA : ∀ v, vecNorm (A *ᵥ v) ≤ C * vecNorm v) (u : G.H) : ‖G.π K A u‖ ≤ C * ‖u‖ := by
  have hnn : ∀ v : ((Fin (2 * K + 1) → Fin d) × (Fin (2 * K + 1) → Fin d)) → ℂ, 0 ≤ vecNorm v := fun v => norm_nonneg _
  have hpsd : (((C ^ 2 : ℝ) : ℂ) • (1 : TwoCopyObs d (2 * K + 1)) - Aᴴ * A).PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun v => ?_⟩
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
        Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Complex.star_def, Complex.conj_ofReal]
    · have h1 : star v ⬝ᵥ ((Aᴴ * A) *ᵥ v) = star (A *ᵥ v) ⬝ᵥ (A *ᵥ v) := by
        rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.star_mulVec]
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub, dotProduct_smul, h1,
        star_dotProduct_self, star_dotProduct_self, smul_eq_mul, ← Complex.ofReal_mul, ← Complex.ofReal_sub]
      refine Complex.zero_le_real.mpr (sub_nonneg.mpr ?_)
      rw [← mul_pow]
      exact pow_le_pow_left₀ (hnn _) (hA v) 2
  obtain ⟨B, hB⟩ := exists_eq_conjTranspose_mul_self hpsd
  have h2 := norm_sq_pi G K B u
  rw [← hB, map_sub, map_smul, G.π_one, ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply, inner_sub_right,
    inner_smul_right, Complex.sub_re, norm_sq_pi, Complex.re_ofReal_mul] at h2
  have h3 : (⟪u, (1 : G.H →L[ℂ] G.H) u⟫_ℂ).re = ‖u‖ ^ 2 := by
    change (⟪u, u⟫_ℂ).re = _
    rw [inner_self_eq_norm_sq_to_K]; norm_cast
  rw [h3] at h2
  refine le_of_sq_le_sq ?_ (mul_nonneg hC (norm_nonneg u))
  rw [mul_pow]
  nlinarith [sq_nonneg ‖G.π K B u‖]

/-! ### Vector states dominated by the cyclic vector -/

/-- The functional `Y ↦ ⟨u, π(f(Y)) u⟩`. -/
noncomputable def vecState (f : ∀ K : ℕ, TwoCopyObs d (2 * K + 1) →ₗ[ℂ] TwoCopyObs d (2 * K + 1)) (u : G.H) (K : ℕ) :
    TwoCopyObs d (2 * K + 1) →ₗ[ℂ] ℂ where
  toFun Y := ⟪u, G.π K (f K Y) u⟫_ℂ
  map_add' X Y := by rw [map_add, map_add, ContinuousLinearMap.add_apply, inner_add_right]
  map_smul' c X := by
    rw [map_smul, map_smul, ContinuousLinearMap.smul_apply, inner_smul_right]; rfl

/-- Let `f` be a family of local *-homomorphisms. If the vector `u` is dominated by the cyclic vector, then its state, twisted by
`f`, is a multiple of `ω ⊗ ω`. -/
theorem vector_state (hpure : IsPureLineState ω)
    (f : ∀ K : ℕ, TwoCopyObs d (2 * K + 1) →ₗ[ℂ] TwoCopyObs d (2 * K + 1))
    (hembed : ∀ (K j : ℕ) (Y : TwoCopyObs d (2 * K + 1)),
      f (K + j) (embedTwoCopySub j (by omega : j + (2 * K + 1) ≤ 2 * (K + j) + 1) Y) =
        embedTwoCopySub j (by omega : j + (2 * K + 1) ≤ 2 * (K + j) + 1) (f K Y))
    (hstar : ∀ K Y, f K Yᴴ = (f K Y)ᴴ) (hmul : ∀ K X Y, f K (X * Y) = f K X * f K Y) (hone : f 0 1 = 1)
    (u : G.H) (c : ℝ) (hu : ∀ K Y, ‖G.π K (f K Y) u‖ ≤ c * ‖G.π K Y G.Φ‖) (K : ℕ) (Y : TwoCopyObs d (2 * K + 1)) :
    ⟪u, G.π K (f K Y) u⟫_ℂ = ⟪u, u⟫_ℂ * prodState ω K Y := by
  have hd : Dominated ω (c ^ 2) (vecState G f u) :=
    { embed := fun K j Y => by
        change ⟪u, G.π (K + j) (f (K + j) _) u⟫_ℂ = ⟪u, G.π K (f K Y) u⟫_ℂ
        rw [hembed, pi_embed G rfl]
      star := fun K Y => by
        change ⟪u, G.π K (f K Yᴴ) u⟫_ℂ = star ⟪u, G.π K (f K Y) u⟫_ℂ
        rw [hstar, G.π_star, Complex.star_def, inner_conj_symm]
      pos := fun K Y => by
        change 0 ≤ (⟪u, G.π K (f K (Yᴴ * Y)) u⟫_ℂ).re
        rw [hmul, hstar, norm_sq_pi]
        exact sq_nonneg _
      le := fun K Y => by
        change (⟪u, G.π K (f K (Yᴴ * Y)) u⟫_ℂ).re ≤ _
        rw [hmul, hstar, norm_sq_pi, norm_sq_pi_vac G, ← mul_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) (hu K Y) 2 }
  have h := hd.eq_smul hpure (sq_nonneg c) K Y
  change ⟪u, G.π K (f K Y) u⟫_ℂ = ⟪u, G.π 0 (f 0 1) u⟫_ℂ * _ at h
  rwa [hone, pi_one_apply] at h

/-- If `v` is not orthogonal to the cyclic vector, then only the vector `0` is orthogonal to all `Y v`. -/
theorem eq_zero_of_orthogonal (hpure : IsPureLineState ω) {v w : G.H} (hv : ⟪v, G.Φ⟫_ℂ ≠ 0)
    (hw : ∀ K Y, ⟪v, G.π K Y w⟫_ℂ = 0) : w = 0 := by
  let N : Submodule ℂ G.H := (Submodule.span ℂ {x | ∃ (K : ℕ) (Y : TwoCopyObs d (2 * K + 1)), x = G.π K Y v})ᗮ
  have hmem : ∀ x, x ∈ N ↔ ∀ K Y, ⟪v, G.π K Y x⟫_ℂ = 0 := by
    intro x
    constructor
    · intro hx K Y
      have h := (Submodule.mem_orthogonal _ x).mp hx (G.π K Yᴴ v) (Submodule.subset_span ⟨K, Yᴴ, rfl⟩)
      rwa [← G.π_star, Matrix.conjTranspose_conjTranspose] at h
    · intro hx
      refine (Submodule.mem_orthogonal _ x).mpr (fun y hy => ?_)
      induction hy using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨K, Y, rfl⟩ := hy
        rw [← G.π_star]; exact hx K Yᴴ
      | zero => exact inner_zero_left _
      | add y z _ _ hy hz => rw [inner_add_left, hy, hz, add_zero]
      | smul c y _ hy => rw [inner_smul_left, hy, mul_zero]
  have hinv : ∀ x ∈ N, ∀ K Y, G.π K Y x ∈ N := by
    intro x hx K Y
    refine (hmem _).mpr (fun L Z => ?_)
    obtain ⟨M, W, hW⟩ := exists_pi_mul G L K Z Y
    rw [← hW]; exact (hmem x).mp hx M W
  have hinv' : ∀ x ∈ Nᗮ, ∀ K Y, G.π K Y x ∈ Nᗮ := by
    intro x hx K Y
    refine (Submodule.mem_orthogonal _ _).mpr (fun n hn => ?_)
    have h := (Submodule.mem_orthogonal _ _).mp hx _ (hinv n hn K Yᴴ)
    rwa [← G.π_star, Matrix.conjTranspose_conjTranspose] at h
  set q : G.H := N.starProjection G.Φ with hq
  have hqN : q ∈ N := Submodule.starProjection_apply_mem _ _
  have hpN : G.Φ - q ∈ Nᗮ := Submodule.sub_starProjection_mem_orthogonal _
  have hsplit : ∀ K Y, ⟪q, G.π K Y G.Φ⟫_ℂ = ⟪q, G.π K Y q⟫_ℂ := by
    intro K Y
    have h := (Submodule.mem_orthogonal _ _).mp (hinv' _ hpN K Y) q hqN
    rw [map_sub, inner_sub_right, sub_eq_zero] at h
    exact h
  have hle : ∀ K Y, ‖G.π K Y q‖ ≤ 1 * ‖G.π K Y G.Φ‖ := by
    intro K Y
    rw [one_mul]
    have h := (Submodule.mem_orthogonal _ _).mp (hinv' _ hpN K Y) _ (hinv q hqN K Y)
    rw [map_sub, inner_sub_right, sub_eq_zero] at h
    have h1 : ‖G.π K Y q‖ * ‖G.π K Y q‖ ≤ ‖G.π K Y q‖ * ‖G.π K Y G.Φ‖ := by
      have h2 := norm_inner_le_norm (𝕜 := ℂ) (G.π K Y q) (G.π K Y G.Φ)
      rwa [h, inner_self_eq_norm_sq_to_K, norm_pow, sq, RCLike.norm_ofReal, abs_norm] at h2
    by_cases h0 : ‖G.π K Y q‖ = 0
    · rw [h0]; exact norm_nonneg _
    · exact le_of_mul_le_mul_left h1 (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0))
  have hstate := vector_state G hpure (fun _ => LinearMap.id) (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl) rfl
    q 1 hle
  have hq_eq : q = ⟪q, q⟫_ℂ • G.Φ := by
    refine sub_eq_zero.mp (G.cyclic _ (fun K Y => ?_))
    rw [inner_sub_left, inner_smul_left, inner_conj_symm, hsplit, inner_pi_vac]
    exact sub_eq_zero.mpr (hstate K Y)
  have hq0 : q = 0 := by
    have h := (hmem q).mp hqN 0 1
    rw [pi_one_apply, hq_eq, inner_smul_right] at h
    have h2 := (mul_eq_zero.mp h).resolve_right hv
    exact inner_self_eq_zero.mp h2
  rw [hq0, sub_zero] at hpN
  have hwN : w ∈ N := (hmem w).mpr hw
  refine G.cyclic w (fun K Y => ?_)
  have h := (Submodule.mem_orthogonal _ _).mp hpN _ (hinv w hwN K Yᴴ)
  rwa [← G.π_star, Matrix.conjTranspose_conjTranspose] at h

/-! ### The exchange of the right halves -/

/-- Conjugation with the exchange of the two copies on the right half of the window. -/
noncomputable def swapConj (d K : ℕ) : TwoCopyObs d (2 * K + 1) →ₗ[ℂ] TwoCopyObs d (2 * K + 1) where
  toFun Y := localSwapRightHalf d K * Y * localSwapRightHalf d K
  map_add' X Y := by rw [Matrix.mul_add, Matrix.add_mul]
  map_smul' c X := by rw [Matrix.mul_smul, Matrix.smul_mul]; rfl

theorem swapConj_apply (K : ℕ) (Y : TwoCopyObs d (2 * K + 1)) :
    swapConj d K Y = localSwapRightHalf d K * Y * localSwapRightHalf d K := rfl

theorem swapConj_swapConj (K : ℕ) (Y : TwoCopyObs d (2 * K + 1)) : swapConj d K (swapConj d K Y) = Y := by
  rw [swapConj_apply, swapConj_apply, Matrix.mul_assoc, Matrix.mul_assoc, localSwapRightHalf_mul_self, Matrix.mul_one,
    ← Matrix.mul_assoc, localSwapRightHalf_mul_self, Matrix.one_mul]

theorem swapConj_one (K : ℕ) : swapConj d K 1 = 1 := by
  rw [swapConj_apply, Matrix.mul_one, localSwapRightHalf_mul_self]

theorem swapConj_conjTranspose (K : ℕ) (Y : TwoCopyObs d (2 * K + 1)) : swapConj d K Yᴴ = (swapConj d K Y)ᴴ := by
  rw [swapConj_apply, swapConj_apply, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    localSwapRightHalf_conjTranspose, Matrix.mul_assoc]

theorem swapConj_mul (K : ℕ) (X Y : TwoCopyObs d (2 * K + 1)) :
    swapConj d K (X * Y) = swapConj d K X * swapConj d K Y := by
  have h : ∀ S X Y : TwoCopyObs d (2 * K + 1), S * S = 1 → S * (X * Y) * S = S * X * S * (S * Y * S) := by
    intro S X Y hS
    calc S * (X * Y) * S = S * X * 1 * Y * S := by simp only [Matrix.mul_assoc, Matrix.one_mul]
      _ = S * X * (S * S) * Y * S := by rw [hS]
      _ = _ := by simp only [Matrix.mul_assoc]
  exact h _ X Y (localSwapRightHalf_mul_self d K)

theorem swapConj_embed (K j : ℕ) (Y : TwoCopyObs d (2 * K + 1)) :
    swapConj d (K + j) (embedTwoCopySub j (by omega : j + (2 * K + 1) ≤ 2 * (K + j) + 1) Y) =
      embedTwoCopySub j (by omega : j + (2 * K + 1) ≤ 2 * (K + j) + 1) (swapConj d K Y) :=
  localSwapRightHalf_conj_embedTwoCopySub Y

/-- The exchange of the sites `0, …, K` as an operator. -/
noncomputable def swapOp (K : ℕ) : G.H →L[ℂ] G.H := G.π K (localSwapRightHalf d K)

theorem swapOp_swapOp (K : ℕ) (u : G.H) : swapOp G K (swapOp G K u) = u := by
  unfold swapOp
  rw [← pi_mul_apply, localSwapRightHalf_mul_self, pi_one_apply]

theorem swapOp_symm (K : ℕ) (u v : G.H) : ⟪u, swapOp G K v⟫_ℂ = ⟪swapOp G K u, v⟫_ℂ := by
  have h := G.π_star K (localSwapRightHalf d K) u v
  rwa [localSwapRightHalf_conjTranspose] at h

theorem norm_swapOp (K : ℕ) (u : G.H) : ‖swapOp G K u‖ = ‖u‖ := by
  have h : ‖swapOp G K u‖ ^ 2 = ‖u‖ ^ 2 := by
    unfold swapOp
    rw [← norm_sq_pi, localSwapRightHalf_conjTranspose, localSwapRightHalf_mul_self, pi_one_apply,
      inner_self_eq_norm_sq_to_K]
    norm_cast
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

/-- The large exchange carries a local operator to its small exchange. -/
theorem pi_swapOp {L K : ℕ} (hLK : L ≤ K) (Y : TwoCopyObs d (2 * L + 1)) (u : G.H) :
    G.π L (swapConj d L Y) (swapOp G K u) = swapOp G K (G.π L Y u) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hLK
  rw [← pi_embed G (N := L + j) rfl (by omega) (swapConj d L Y), ← swapConj_embed, swapConj_apply, pi_mul_apply,
    pi_mul_apply, pi_embed G rfl]
  change swapOp G (L + j) (G.π L Y (swapOp G (L + j) (swapOp G (L + j) u))) = _
  rw [swapOp_swapOp]

end

/-! ### The far cut -/

section
variable {spec : SpinChainSpec} {ω : InfiniteLineState spec.d} (G : TwoCopyGns ω)

/-- The residual of the operator does not see the window. -/
theorem pi_joinZ_embed {K N j : ℕ} (hN : N = K + j) (hj : j + (2 * K + 1) ≤ 2 * N + 1)
    (X : TwoCopyObs spec.d (2 * K + 1)) :
    G.π (N + spec.r) (joinZ spec N (embedTwoCopySub j hj X)) = G.π (K + spec.r) (joinZ spec K X) := by
  subst hN
  have h := congrArg (fun Z => G.π (2 * (K + j + spec.r)) (embedTwoCopySub 0 (by omega) Z))
    (embed_joinZ_embed (spec := spec) K j hj X (K + j + spec.r) le_rfl)
  simp only [embedTwoCopySub_comp] at h
  rwa [pi_embed G (by omega), pi_embed G (by omega)] at h

/-- The operators at the far end of the exchanged sites. -/
theorem exists_farOps : ∃ (C : ℝ) (T : ℕ → G.H →L[ℂ] G.H), 0 ≤ C ∧ (∀ K u, ‖T K u‖ ≤ C * ‖u‖) ∧
    (∀ K u v, ⟪u, T K v⟫_ℂ = ⟪T K u, v⟫_ℂ) ∧ (∀ K u, swapOp G K (T K (swapOp G K u)) = -T K u) ∧
    (∀ K, spec.r ≤ K → ∀ u, G.π (K + spec.r) (joinZ spec K (localSwapRightHalf spec.d K)) u = -T K (swapOp G K u)) ∧
    ∀ (L K : ℕ) (Y : TwoCopyObs spec.d (2 * L + 1)) (u : G.H), L + spec.r ≤ K → T K (G.π L Y u) = G.π L Y (T K u) := by
  obtain ⟨C, hC, hfar⟩ := exists_farCut spec
  choose T hherm hbound hres hanti hcomm using hfar
  have hS : ∀ K, G.π (K + spec.r) (joinX spec K (localSwapRightHalf spec.d K)) = swapOp G K := fun K =>
    pi_embed G rfl _ _
  refine ⟨C, fun K => if h : spec.r ≤ K then G.π (K + spec.r) (T K h) else 0, hC, ?_, ?_, ?_, ?_, ?_⟩
  · intro K u
    by_cases h : spec.r ≤ K
    · simp only [h, dite_true]; exact norm_pi_le G hC (hbound K h) u
    · simp only [h, dite_false, ContinuousLinearMap.zero_apply, norm_zero]
      exact mul_nonneg hC (norm_nonneg u)
  · intro K u v
    by_cases h : spec.r ≤ K
    · simp only [h, dite_true]
      have h1 := G.π_star (K + spec.r) (T K h) u v
      rwa [(hherm K h).eq] at h1
    · simp only [h, dite_false, ContinuousLinearMap.zero_apply, inner_zero_left, inner_zero_right]
  · intro K u
    by_cases h : spec.r ≤ K
    · simp only [h, dite_true]
      rw [← hS, ← pi_mul_apply, ← pi_mul_apply, hanti K h, map_neg, ContinuousLinearMap.neg_apply]
    · simp only [h, dite_false, ContinuousLinearMap.zero_apply, map_zero, neg_zero]
  · intro K h u
    simp only [h, dite_true]
    rw [hres K h, map_neg, ContinuousLinearMap.neg_apply, pi_mul_apply, hS]
  · intro L K Y u h
    have hr : spec.r ≤ K := by omega
    simp only [hr, dite_true]
    have h1 := congrArg (fun Z => G.π (K + spec.r) Z u) (hcomm K hr L (K + spec.r - L) (by omega) Y h)
    simp only [pi_mul_apply] at h1
    rwa [pi_embed G (by omega)] at h1

/-- The pairs `(X Φ, - Z Φ)` with a local operator `X` and its residual `Z`. -/
noncomputable def residualPairs : Submodule ℂ (G.H × G.H) where
  carrier := {x | ∃ (k : ℕ) (X : TwoCopyObs spec.d (2 * k + 1)),
    x = (G.π k X G.Φ, -G.π (k + spec.r) (joinZ spec k X) G.Φ)}
  zero_mem' := ⟨0, 0, by
    have h : joinZ spec 0 0 = 0 := by
      have := joinZ_smul (spec := spec) 0 0 0
      rwa [zero_smul, zero_smul] at this
    rw [h, map_zero, map_zero, ContinuousLinearMap.zero_apply, neg_zero]; rfl⟩
  add_mem' := by
    rintro x y ⟨k, X, rfl⟩ ⟨l, Y, rfl⟩
    refine ⟨k + l, embedTwoCopySub l (by omega) X + embedTwoCopySub k (by omega) Y, ?_⟩
    rw [joinZ_add, map_add, map_add, pi_embed G rfl, pi_embed G (Nat.add_comm k l), pi_joinZ_embed G rfl,
      pi_joinZ_embed G (Nat.add_comm k l), ContinuousLinearMap.add_apply, ContinuousLinearMap.add_apply, neg_add,
      Prod.mk_add_mk]
  smul_mem' := by
    rintro c x ⟨k, X, rfl⟩
    refine ⟨k, c • X, ?_⟩
    rw [joinZ_smul, map_smul, map_smul, ContinuousLinearMap.smul_apply, ContinuousLinearMap.smul_apply, Prod.smul_mk,
      smul_neg]

theorem residualPairs_im (hω : IsGroundState spec ω) {x : G.H × G.H}
    (hx : x ∈ closure (residualPairs G : Set (G.H × G.H))) : (⟪x.1, x.2⟫_ℂ).im = 0 := by
  have hclosed : IsClosed {x : G.H × G.H | (⟪x.1, x.2⟫_ℂ).im = 0} :=
    isClosed_eq (Complex.continuous_im.comp (continuous_fst.inner continuous_snd)) continuous_const
  refine closure_minimal ?_ hclosed hx
  rintro _ ⟨k, X, rfl⟩
  have h := prodState_residual_im hω k X
  rw [← inner_pi_vac G, ← inner_pi_pi] at h
  have h2 : G.π (k + spec.r) (joinX spec k X) = G.π k X := pi_embed G rfl _ _
  rw [h2] at h
  change (⟪G.π k X G.Φ, -G.π (k + spec.r) (joinZ spec k X) G.Φ⟫_ℂ).im = 0
  rw [inner_neg_right, Complex.neg_im, h, neg_zero]

/-- **The weak limit.** Some vector `v ≠ 0` is approximated by local operators on the cyclic vector whose residual tends to `0`. -/
theorem exists_limit (ukai : UkaiBoundedEntropyInput spec) (hω : IsGroundState spec ω) (hpure : IsPureLineState ω)
    (hgap : 0 < bulkGap spec ω) :
    ∃ v : G.H, v ≠ 0 ∧ (v, (0 : G.H)) ∈ closure (residualPairs G : Set (G.H × G.H)) := by
  obtain ⟨E, hE⟩ := ukai.entropy_bounded ω hω hpure hgap
  obtain ⟨C, T, hC, hTnorm, hTsymm, hTanti, hTres, hTcomm⟩ := exists_farOps G
  let 𝒰 : Ultrafilter ℕ := hyperfilter ℕ
  have hlarge : ∀ K₀ : ℕ, ∀ᶠ K in (𝒰 : Filter ℕ), K₀ ≤ K := fun K₀ =>
    Nat.hyperfilter_le_atTop (eventually_ge_atTop K₀)
  let a : ℕ → G.H := fun K => swapOp G K G.Φ
  let b : ℕ → G.H := fun K => T K (swapOp G K G.Φ)
  have ha_norm : ∀ K, ‖a K‖ ≤ 1 := fun K => by
    change ‖swapOp G K G.Φ‖ ≤ 1
    rw [norm_swapOp, norm_vac]
  have hb_norm : ∀ K, ‖b K‖ ≤ C := fun K => by
    refine (hTnorm K _).trans ?_
    rw [norm_swapOp, norm_vac, mul_one]
  obtain ⟨v, hv⟩ := exists_weakLimit 𝒰 a 1 ha_norm
  obtain ⟨v', hv'⟩ := exists_weakLimit 𝒰 b C hb_norm
  -- the expectation of the exchange stays away from zero
  have hvac_im : (⟪G.Φ, v⟫_ℂ).im = 0 := by
    refine tendsto_nhds_unique ((Complex.continuous_im.tendsto _).comp (hv G.Φ)) ?_
    refine tendsto_const_nhds.congr (fun K => ?_)
    exact ((congrArg Complex.im (G.π_state K _)).trans (swap_expectation spec.d ω K).1).symm
  have hvac_re : 0 < (⟪G.Φ, v⟫_ℂ).re := by
    refine lt_of_lt_of_le (Real.exp_pos (-E)) ?_
    refine ge_of_tendsto ((Complex.continuous_re.tendsto _).comp (hv G.Φ)) (Eventually.of_forall (fun K => ?_))
    have h1 : (⟪G.Φ, a K⟫_ℂ).re = (twoCopyEval (prodDensity ω K) (localSwapRightHalf spec.d K)).re :=
      congrArg Complex.re (G.π_state K _)
    change _ ≤ (⟪G.Φ, a K⟫_ℂ).re
    rw [h1]
    exact (Real.exp_le_exp.mpr (neg_le_neg (hE 0 (K + 1)))).trans (swap_expectation spec.d ω K).2
  have hvac : ⟪G.Φ, v⟫_ℂ ≠ 0 := fun h => by rw [h] at hvac_re; exact lt_irrefl _ hvac_re
  have hvac' : ⟪v, G.Φ⟫_ℂ ≠ 0 := fun h => hvac (inner_eq_zero_symm.mp h)
  have hv0 : v ≠ 0 := fun h => hvac (by rw [h, inner_zero_right])
  -- every combination of the two limits is dominated by the cyclic vector
  have hdom : ∀ (c₁ c₂ : ℂ) (L : ℕ) (Y : TwoCopyObs spec.d (2 * L + 1)),
      ‖G.π L (swapConj spec.d L Y) (c₁ • v + c₂ • v')‖ ≤ (‖c₁‖ + ‖c₂‖ * C) * ‖G.π L Y G.Φ‖ := by
    intro c₁ c₂ L Y
    have hlim := ((hv.smul c₁).add (hv'.smul c₂)).map (G.π L (swapConj spec.d L Y)) (G.π L (swapConj spec.d L Y)ᴴ)
      (fun x y => by rw [← G.π_star, Matrix.conjTranspose_conjTranspose])
    refine hlim.norm_le (mul_nonneg (add_nonneg (norm_nonneg _) (mul_nonneg (norm_nonneg _) hC)) (norm_nonneg _)) ?_
    filter_upwards [hlarge (L + spec.r)] with K hK
    have h1 : G.π L (swapConj spec.d L Y) (a K) = swapOp G K (G.π L Y G.Φ) := pi_swapOp G (by omega) Y G.Φ
    have h2 : G.π L (swapConj spec.d L Y) (b K) = T K (swapOp G K (G.π L Y G.Φ)) := by
      rw [← h1]; exact (hTcomm L K _ _ hK).symm
    rw [map_add, map_smul, map_smul, h1, h2, add_mul]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul, norm_swapOp]
    · rw [norm_smul, mul_assoc]
      refine mul_le_mul_of_nonneg_left ((hTnorm K _).trans ?_) (norm_nonneg _)
      rw [norm_swapOp]
  have hstate : ∀ (c₁ c₂ : ℂ) (L : ℕ) (Y : TwoCopyObs spec.d (2 * L + 1)),
      ⟪c₁ • v + c₂ • v', G.π L (swapConj spec.d L Y) (c₁ • v + c₂ • v')⟫_ℂ =
        ⟪c₁ • v + c₂ • v', c₁ • v + c₂ • v'⟫_ℂ * prodState ω L Y := fun c₁ c₂ =>
    vector_state G hpure (swapConj spec.d) swapConj_embed swapConj_conjTranspose swapConj_mul (swapConj_one 0) _ _
      (hdom c₁ c₂)
  -- the two limits are parallel
  have hvv : ⟪v, v⟫_ℂ ≠ 0 := fun h => hv0 (inner_self_eq_zero.mp h)
  let μ : ℂ := ⟪v, v'⟫_ℂ / ⟪v, v⟫_ℂ
  let w : G.H := v' - μ • v
  have hvw : ⟪v, w⟫_ℂ = 0 := by
    change ⟪v, v' - μ • v⟫_ℂ = 0
    rw [inner_sub_right, inner_smul_right, div_mul_cancel₀ _ hvv, sub_self]
  have hw_orth : ∀ (L : ℕ) (Y : TwoCopyObs spec.d (2 * L + 1)), ⟪v, G.π L Y w⟫_ℂ = 0 := by
    intro L Y
    have h := inner_eq_zero_of_diag (A := G.π L Y - prodState ω L (swapConj spec.d L Y) • (1 : G.H →L[ℂ] G.H)) (v := v)
      (w := w) (fun c => by
        have hu : v + c • w = (1 - c * μ) • v + c • v' := by
          change v + c • (v' - μ • v) = _
          rw [smul_sub, smul_smul, sub_smul, one_smul]; abel
        have h1 := hstate (1 - c * μ) c L (swapConj spec.d L Y)
        rw [swapConj_swapConj] at h1
        rw [hu, ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply, inner_sub_right, inner_smul_right, h1,
          mul_comm]
        exact sub_self _)
    rw [ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply, inner_sub_right, inner_smul_right] at h
    change ⟪v, G.π L Y w⟫_ℂ - _ * ⟪v, w⟫_ℂ = 0 at h
    rwa [hvw, mul_zero, sub_zero] at h
  have hw0 : w = 0 := eq_zero_of_orthogonal G hpure hvac' hw_orth
  have hv'_eq : v' = μ • v := sub_eq_zero.mp hw0
  -- the pair of limits is a norm limit of local pairs
  have hmem : (v, v') ∈ closure (residualPairs G : Set (G.H × G.H)) := by
    refine mem_closure_of_weakLimit _ hv hv' ?_
    filter_upwards [hlarge spec.r] with K hK
    exact ⟨K, localSwapRightHalf spec.d K, by rw [hTres K hK, neg_neg]; rfl⟩
  -- the factor is real
  have hμ_im : μ.im = 0 := by
    have h := residualPairs_im G hω hmem
    have hnorm : ⟪v, v⟫_ℂ = ((‖v‖ ^ 2 : ℝ) : ℂ) := by rw [inner_self_eq_norm_sq_to_K]; norm_cast
    change (⟪v, v'⟫_ℂ).im = 0 at h
    rw [hv'_eq, inner_smul_right, hnorm, Complex.im_mul_ofReal] at h
    exact (mul_eq_zero.mp h).resolve_right (pow_ne_zero 2 (norm_ne_zero_iff.mpr hv0))
  -- the factor is purely imaginary
  have hμ_re : μ.re = 0 := by
    have h1 : ∀ K, (⟪G.Φ, b K⟫_ℂ).re = 0 := by
      intro K
      have h2 : swapOp G K (T K G.Φ) = -T K (swapOp G K G.Φ) := by
        have h3 := hTanti K (swapOp G K G.Φ)
        rwa [swapOp_swapOp] at h3
      have h4 : (starRingEnd ℂ) ⟪G.Φ, b K⟫_ℂ = -⟪G.Φ, b K⟫_ℂ := by
        change (starRingEnd ℂ) ⟪G.Φ, T K (swapOp G K G.Φ)⟫_ℂ = -⟪G.Φ, T K (swapOp G K G.Φ)⟫_ℂ
        rw [inner_conj_symm, ← hTsymm, ← swapOp_symm, h2, inner_neg_right]
      have h5 := congrArg Complex.re h4
      rw [Complex.conj_re, Complex.neg_re] at h5
      linarith
    have h6 : (⟪G.Φ, v'⟫_ℂ).re = 0 := by
      refine tendsto_nhds_unique ((Complex.continuous_re.tendsto _).comp (hv' G.Φ)) ?_
      exact tendsto_const_nhds.congr (fun K => (h1 K).symm)
    rw [hv'_eq, inner_smul_right, Complex.mul_re, hvac_im, mul_zero, sub_zero] at h6
    exact (mul_eq_zero.mp h6).resolve_right hvac_re.ne'
  have hμ : μ = 0 := Complex.ext hμ_re hμ_im
  rw [hμ, zero_smul] at hv'_eq
  rw [hv'_eq] at hmem
  exact ⟨v, hv0, hmem⟩

end

end Joinoperator

open Joinoperator in
/-- **Existence of the joining operator.** For a unique gapped ground state with bounded interval entropies there is, for every
accuracy, a local operator on two lines that crosses them almost without energy. -/
theorem exists_joinOperator (spec : SpinChainSpec) (ukai : UkaiBoundedEntropyInput spec)
    (ω : InfiniteLineState spec.d) (hω : IsGroundState spec ω) (huniq : HasUniqueGroundState spec)
    (hgap : 0 < bulkGap spec ω) (ε : ℝ) (hε : 0 < ε) :
    ∃ (k : ℕ) (X : TwoCopyObs spec.d (2 * k + 1)), IsJoinOperator spec ω ε k X := by
  obtain ⟨G⟩ := exists_twoCopyGns ω
  obtain ⟨v, hv0, hv⟩ := exists_limit G ukai hω (pure_of_unique_gapped spec ω hω huniq hgap) hgap
  have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
  let η : ℝ := min 1 (ε / 4)
  have hη : 0 < η := lt_min one_pos (by linarith)
  have hη1 : η ≤ 1 := min_le_left _ _
  have hη2 : η ≤ ε / 4 := min_le_right _ _
  obtain ⟨_, ⟨k, X, rfl⟩, hdist⟩ := Metric.mem_closure_iff.mp hv (‖v‖ * η) (mul_pos hvpos hη)
  rw [Prod.dist_eq, max_lt_iff, dist_eq_norm, dist_eq_norm] at hdist
  obtain ⟨h1, h2⟩ := hdist
  change ‖v - G.π k X G.Φ‖ < _ at h1
  change ‖0 - -G.π (k + spec.r) (joinZ spec k X) G.Φ‖ < _ at h2
  rw [zero_sub, neg_neg] at h2
  let c : ℂ := ((‖v‖⁻¹ : ℝ) : ℂ)
  have hc : ‖c‖ = ‖v‖⁻¹ := by
    change ‖((‖v‖⁻¹ : ℝ) : ℂ)‖ = _
    rw [Complex.norm_real, norm_inv, norm_norm]
  have hx : |‖G.π (k + spec.r) (joinX spec k (c • X)) G.Φ‖ - 1| < η := by
    have h3 : G.π (k + spec.r) (joinX spec k (c • X)) = G.π k (c • X) := pi_embed G rfl _ _
    rw [h3, map_smul, ContinuousLinearMap.smul_apply, norm_smul, hc]
    have h4 : |‖G.π k X G.Φ‖ - ‖v‖| < ‖v‖ * η := by
      refine lt_of_le_of_lt (abs_norm_sub_norm_le _ _) ?_
      rwa [norm_sub_rev]
    have h5 : ‖v‖⁻¹ * ‖G.π k X G.Φ‖ - 1 = ‖v‖⁻¹ * (‖G.π k X G.Φ‖ - ‖v‖) := by
      rw [mul_sub, inv_mul_cancel₀ hvpos.ne']
    rw [h5, abs_mul, abs_of_pos (inv_pos.mpr hvpos), inv_mul_lt_iff₀ hvpos]
    exact h4
  have hz : ‖G.π (k + spec.r) (joinZ spec k (c • X)) G.Φ‖ < η := by
    rw [joinZ_smul, map_smul, ContinuousLinearMap.smul_apply, norm_smul, hc, inv_mul_lt_iff₀ hvpos]
    exact h2
  refine ⟨k, c • X, ?_, ?_⟩
  · have h3 := norm_sq_pi_vac G (k + spec.r) (joinX spec k (c • X))
    rw [prodState_apply] at h3
    rw [h3]
    set t := ‖G.π (k + spec.r) (joinX spec k (c • X)) G.Φ‖
    rw [abs_lt] at hx ⊢
    constructor <;> nlinarith [hx.1, hx.2]
  · have h3 := norm_sq_pi_vac G (k + spec.r) (joinZ spec k (c • X))
    rw [prodState_apply] at h3
    rw [h3]
    set t := ‖G.π (k + spec.r) (joinZ spec k (c • X)) G.Φ‖
    have ht : 0 ≤ t := norm_nonneg _
    nlinarith

end UniqueGroundState1DSpectralGap
