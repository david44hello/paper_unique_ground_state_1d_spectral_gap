-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import UniqueGroundState1DSpectralGap.Joining.Defs
public import UniqueGroundState1DSpectralGap.Joining.ProductState
public import UniqueGroundState1DSpectralGap.Joining.SiteMap
public import UniqueGroundState1DSpectralGap.Proofs.Sec7_ThresholdLowerComplete
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.Normed.Operator.Extend

@[expose] public section

namespace UniqueGroundState1DSpectralGap

open scoped BigOperators Matrix ComplexOrder Kronecker
open Filter Topology

/-! # The cyclic representation of `ω ⊗ ω` -/

/-- A cyclic representation of the local operators on two lines for the state `ω ⊗ ω`. -/
structure TwoCopyGns {d : ℕ} (ω : InfiniteLineState d) where
  H : Type
  [normed : NormedAddCommGroup H]
  [inner : InnerProductSpace ℂ H]
  [complete : CompleteSpace H]
  Φ : H
  π : ∀ K : ℕ, TwoCopyObs d (2 * K + 1) →ₗ[ℂ] (H →L[ℂ] H)
  π_one : ∀ K, π K 1 = 1
  π_mul : ∀ K A B, π K (A * B) = π K A * π K B
  π_star : ∀ K A (u v : H), Inner.inner ℂ u (π K Aᴴ v) = Inner.inner ℂ (π K A u) v
  π_embed : ∀ (K j : ℕ) (A : TwoCopyObs d (2 * K + 1)),
    π (K + j) (embedTwoCopySub j (by omega : j + (2 * K + 1) ≤ 2 * (K + j) + 1) A) = π K A
  π_state : ∀ K A, Inner.inner ℂ Φ (π K A Φ) = twoCopyEval (prodDensity ω K) A
  cyclic : ∀ u : H, (∀ K A, Inner.inner ℂ u (π K A Φ) = 0) → u = 0

attribute [instance] TwoCopyGns.normed TwoCopyGns.inner TwoCopyGns.complete

namespace Gns

/-! ## Finite-window product states -/

theorem trace_tensorTwoCopy {d len : ℕ} (α β : LocalObs d len) :
    Matrix.trace (tensorTwoCopy α β) = Matrix.trace α * Matrix.trace β := by
  classical
  change
    (∑ σ : (Fin len → Fin d) × (Fin len → Fin d),
      α σ.1 σ.1 * β σ.2 σ.2) =
    (∑ σ : Fin len → Fin d, α σ σ) *
      (∑ τ : Fin len → Fin d, β τ τ)
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro σ hσ
  rw [Finset.mul_sum]

theorem twoCopyEval_tensorTwoCopy {d len : ℕ} (α β A B : LocalObs d len) :
    twoCopyEval (tensorTwoCopy α β) (tensorTwoCopy A B) =
      densityEval α A * densityEval β B := by
  classical
  change
    (∑ σ : (Fin len → Fin d) × (Fin len → Fin d),
      ∑ τ : (Fin len → Fin d) × (Fin len → Fin d),
        (α σ.1 τ.1 * β σ.2 τ.2) *
          (A τ.1 σ.1 * B τ.2 σ.2)) =
    (∑ σ : Fin len → Fin d,
      ∑ τ : Fin len → Fin d, α σ τ * A τ σ) *
    (∑ σ : Fin len → Fin d,
      ∑ τ : Fin len → Fin d, β σ τ * B τ σ)
  simp only [Fintype.sum_prod_type]
  calc
    (∑ σ, ∑ μ, ∑ τ, ∑ ν,
        (α σ τ * β μ ν) * (A τ σ * B ν μ)) =
        ∑ σ, ∑ τ, ∑ μ, ∑ ν,
          (α σ τ * A τ σ) * (β μ ν * B ν μ) := by
      apply Finset.sum_congr rfl
      intro σ hσ
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro τ hτ
      apply Finset.sum_congr rfl
      intro μ hμ
      apply Finset.sum_congr rfl
      intro ν hν
      ring
    _ =
        (∑ σ : Fin len → Fin d,
          ∑ τ : Fin len → Fin d, α σ τ * A τ σ) *
        (∑ μ : Fin len → Fin d,
          ∑ ν : Fin len → Fin d, β μ ν * B ν μ) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro σ hσ
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro τ hτ
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro μ hμ
      rw [Finset.mul_sum]

theorem prodDensity_isTwoCopyDensityMatrix {d : ℕ}
    (ω : InfiniteLineState d) (K : ℕ) :
    IsTwoCopyDensityMatrix (prodDensity ω K) := by
  constructor
  · exact tensorTwoCopy_posSemidef
      (stateDensityMatrix_isDensityMatrix ω (-(K : ℤ)) (2 * K + 1)).1
      (stateDensityMatrix_isDensityMatrix ω (-(K : ℤ)) (2 * K + 1)).1
  · change
      Matrix.trace
        (tensorTwoCopy
          (stateDensityMatrix ω (-(K : ℤ)) (2 * K + 1))
          (stateDensityMatrix ω (-(K : ℤ)) (2 * K + 1))) = 1
    rw [trace_tensorTwoCopy,
      (stateDensityMatrix_isDensityMatrix ω (-(K : ℤ)) (2 * K + 1)).2]
    exact one_mul 1

/-- Centered restrictions of the product density matrices agree exactly. -/
theorem prodDensity_restrict {d : ℕ} (ω : InfiniteLineState d) (K j : ℕ) :
    restrictTwoCopy j
      (by omega : j + (2 * K + 1) ≤ 2 * (K + j) + 1)
      (prodDensity ω (K + j)) = prodDensity ω K := by
  let hoff : j + (2 * K + 1) ≤ 2 * (K + j) + 1 := by omega
  have hρ :
      restrictSubinterval j hoff
        (stateDensityMatrix ω (-((K + j : ℕ) : ℤ)) (2 * (K + j) + 1)) =
      stateDensityMatrix ω (-(K : ℤ)) (2 * K + 1) := by
    simpa only [Nat.cast_add, neg_add, add_assoc, neg_add_cancel, add_zero] using
      (restrictSubinterval_stateDensityMatrix
        ω (-((K + j : ℕ) : ℤ)) j hoff)
  change
    restrictTwoCopy j hoff
      (tensorTwoCopy
        (stateDensityMatrix ω (-((K + j : ℕ) : ℤ)) (2 * (K + j) + 1))
        (stateDensityMatrix ω (-((K + j : ℕ) : ℤ)) (2 * (K + j) + 1))) =
    tensorTwoCopy
      (stateDensityMatrix ω (-(K : ℤ)) (2 * K + 1))
      (stateDensityMatrix ω (-(K : ℤ)) (2 * K + 1))
  apply twoCopyEval_eq_tensor_of_prod
  intro A B
  rw [twoCopyEval_restrictTwoCopy, embedTwoCopySub_tensorTwoCopy,
    twoCopyEval_tensorTwoCopy,
    ← densityEval_restrictSubinterval,
    ← densityEval_restrictSubinterval]
  simp only [hρ]

/-- The product-state functional is unchanged by a centered embedding. -/
theorem prodDensity_eval_embed {d : ℕ} (ω : InfiniteLineState d)
    (K j : ℕ) (A : TwoCopyObs d (2 * K + 1)) :
    twoCopyEval (prodDensity ω (K + j))
      (embedTwoCopySub j
        (by omega : j + (2 * K + 1) ≤ 2 * (K + j) + 1) A) =
    twoCopyEval (prodDensity ω K) A := by
  rw [← twoCopyEval_restrictTwoCopy, prodDensity_restrict]

theorem prodDensity_eval_star {d : ℕ} (ω : InfiniteLineState d)
    (K : ℕ) (A : TwoCopyObs d (2 * K + 1)) :
    twoCopyEval (prodDensity ω K) Aᴴ =
      star (twoCopyEval (prodDensity ω K) A) := by
  exact twoCopyEval_conjTranspose
    (prodDensity_isTwoCopyDensityMatrix ω K).1.isHermitian A

theorem prodDensity_eval_nonneg {d : ℕ} (ω : InfiniteLineState d)
    (K : ℕ) (A : TwoCopyObs d (2 * K + 1)) :
    (twoCopyEval (prodDensity ω K) (Aᴴ * A)).im = 0 ∧
      0 ≤ (twoCopyEval (prodDensity ω K) (Aᴴ * A)).re := by
  exact twoCopyEval_pos
    (prodDensity_isTwoCopyDensityMatrix ω K).1
    (Matrix.posSemidef_conjTranspose_mul_self A)

/-! ## Centered embeddings and compatible sesquilinear forms -/

/-- The centered inclusion from radius `K` into radius `M`. -/
noncomputable def centeredEmbedding {d K M : ℕ} (hKM : K ≤ M) :
    TwoCopyObs d (2 * K + 1) →ₗ[ℂ] TwoCopyObs d (2 * M + 1) where
  toFun A := embedTwoCopySub (M - K) (by omega) A
  map_add' A B := embedTwoCopySub_add (M - K) (by omega) A B
  map_smul' c A := embedTwoCopySub_smul (M - K) (by omega) c A

theorem centeredEmbedding_mul {d K M : ℕ} (hKM : K ≤ M)
    (A B : TwoCopyObs d (2 * K + 1)) :
    centeredEmbedding hKM (A * B) =
      centeredEmbedding hKM A * centeredEmbedding hKM B := by
  exact embedTwoCopySub_mul (M - K) (by omega) A B

theorem centeredEmbedding_star {d K M : ℕ} (hKM : K ≤ M)
    (A : TwoCopyObs d (2 * K + 1)) :
    (centeredEmbedding hKM A)ᴴ = centeredEmbedding hKM Aᴴ := by
  exact embedTwoCopySub_conjTranspose (M - K) (by omega) A

theorem centeredEmbedding_comp {d K L M : ℕ}
    (hKL : K ≤ L) (hLM : L ≤ M) (A : TwoCopyObs d (2 * K + 1)) :
    centeredEmbedding hLM (centeredEmbedding hKL A) =
      centeredEmbedding (hKL.trans hLM) A := by
  change
    embedTwoCopySub (N := 2 * M + 1) (M - L) (by omega)
      (embedTwoCopySub (N := 2 * L + 1) (L - K) (by omega) A) =
    embedTwoCopySub (N := 2 * M + 1) (M - K) (by omega) A
  rw [embedTwoCopySub_comp]
  exact embedTwoCopySub_congr (by omega) _ _ A

theorem prodDensity_eval_centeredEmbedding {d K M : ℕ}
    (ω : InfiniteLineState d) (hKM : K ≤ M)
    (A : TwoCopyObs d (2 * K + 1)) :
    twoCopyEval (prodDensity ω M) (centeredEmbedding hKM A) =
      twoCopyEval (prodDensity ω K) A := by
  obtain ⟨j, rfl⟩ : ∃ j, M = K + j := ⟨M - K, by omega⟩
  have hsub : K + j - K = j := by omega
  change
    twoCopyEval (prodDensity ω (K + j))
      (embedTwoCopySub (K + j - K)
        (by omega : (K + j - K) + (2 * K + 1) ≤ 2 * (K + j) + 1) A) =
      twoCopyEval (prodDensity ω K) A
  refine (congrArg (twoCopyEval (prodDensity ω (K + j))) ?_).trans
    (prodDensity_eval_embed ω K j A)
  exact embedTwoCopySub_congr hsub _ _ A

/-- The positive sesquilinear form on one finite window. -/
noncomputable def windowPairing {d : ℕ} (ω : InfiniteLineState d) (K : ℕ)
    (A B : TwoCopyObs d (2 * K + 1)) : ℂ :=
  twoCopyEval (prodDensity ω K) (Aᴴ * B)

theorem windowPairing_embed {d K M : ℕ} (ω : InfiniteLineState d)
    (hKM : K ≤ M) (A B : TwoCopyObs d (2 * K + 1)) :
    windowPairing ω M (centeredEmbedding hKM A) (centeredEmbedding hKM B) =
      windowPairing ω K A B := by
  unfold windowPairing
  rw [centeredEmbedding_star, ← centeredEmbedding_mul,
    prodDensity_eval_centeredEmbedding]

theorem windowPairing_conj_symm {d : ℕ} (ω : InfiniteLineState d)
    (K : ℕ) (A B : TwoCopyObs d (2 * K + 1)) :
    windowPairing ω K B A = star (windowPairing ω K A B) := by
  simpa only [windowPairing, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose] using
      (prodDensity_eval_star ω K (Aᴴ * B))

theorem windowPairing_add_right {d : ℕ} (ω : InfiniteLineState d)
    (K : ℕ) (A B C : TwoCopyObs d (2 * K + 1)) :
    windowPairing ω K A (B + C) =
      windowPairing ω K A B + windowPairing ω K A C := by
  unfold windowPairing
  rw [mul_add, twoCopyEval_add]

theorem windowPairing_smul_right {d : ℕ} (ω : InfiniteLineState d)
    (K : ℕ) (c : ℂ) (A B : TwoCopyObs d (2 * K + 1)) :
    windowPairing ω K A (c • B) = c * windowPairing ω K A B := by
  classical
  have hmul : Aᴴ * (c • B) = c • (Aᴴ * B) := by
    ext σ τ
    change
      (∑ υ, Aᴴ σ υ * (c * B υ τ)) =
        c * (∑ υ, Aᴴ σ υ * B υ τ)
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro υ hυ
    ring
  unfold windowPairing
  rw [hmul, twoCopyEval_smul]

/-- Left multiplication and multiplication by the adjoint are adjoint for the state form. -/
theorem windowPairing_mul_left {d : ℕ} (ω : InfiniteLineState d)
    (K : ℕ) (A B C : TwoCopyObs d (2 * K + 1)) :
    windowPairing ω K (A * B) C =
      windowPairing ω K B (Aᴴ * C) := by
  unfold windowPairing
  rw [Matrix.conjTranspose_mul, mul_assoc]

/-! ## A positive kernel on all finite-window vectors -/

/-- A finite-window observable together with its window radius. -/
abbrev LocalVectorIndex (d : ℕ) : Type :=
  Σ K : ℕ, TwoCopyObs d (2 * K + 1)

/-- The Gram kernel, computed in a common centered window. -/
noncomputable def gramKernel {d : ℕ} (ω : InfiniteLineState d) :
    Matrix (LocalVectorIndex d) (LocalVectorIndex d) ℂ :=
  fun x y =>
    windowPairing ω (max x.1 y.1)
      (centeredEmbedding (le_max_left x.1 y.1) x.2)
      (centeredEmbedding (le_max_right x.1 y.1) y.2)

/-- The kernel can be computed in any common larger window. -/
theorem gramKernel_eq_common {d : ℕ} (ω : InfiniteLineState d)
    (x y : LocalVectorIndex d) {M : ℕ} (hx : x.1 ≤ M) (hy : y.1 ≤ M) :
    gramKernel ω x y =
      windowPairing ω M (centeredEmbedding hx x.2) (centeredEmbedding hy y.2) := by
  have h := windowPairing_embed ω (max_le hx hy)
    (centeredEmbedding (le_max_left x.1 y.1) x.2)
    (centeredEmbedding (le_max_right x.1 y.1) y.2)
  simpa only [gramKernel, centeredEmbedding_comp] using h.symm

theorem gramKernel_conj_symm {d : ℕ} (ω : InfiniteLineState d)
    (x y : LocalVectorIndex d) :
    gramKernel ω y x = star (gramKernel ω x y) := by
  rw [gramKernel_eq_common ω y x
      (le_max_right x.1 y.1) (le_max_left x.1 y.1),
    gramKernel_eq_common ω x y
      (le_max_left x.1 y.1) (le_max_right x.1 y.1)]
  exact windowPairing_conj_symm ω _ _ _

theorem gramKernel_diag {d : ℕ} (ω : InfiniteLineState d)
    (K : ℕ) (A : TwoCopyObs d (2 * K + 1)) :
    gramKernel ω ⟨K, A⟩ ⟨K, A⟩ = windowPairing ω K A A := by
  calc
    gramKernel ω ⟨K, A⟩ ⟨K, A⟩ =
        windowPairing ω K
          (centeredEmbedding (le_refl K) A)
          (centeredEmbedding (le_refl K) A) :=
      gramKernel_eq_common ω ⟨K, A⟩ ⟨K, A⟩ (le_refl K) (le_refl K)
    _ = windowPairing ω K A A :=
      windowPairing_embed ω (le_refl K) A A

theorem gramKernel_add_right {d : ℕ} (ω : InfiniteLineState d)
    (x : LocalVectorIndex d) (K : ℕ) (A B : TwoCopyObs d (2 * K + 1)) :
    gramKernel ω x ⟨K, A + B⟩ =
      gramKernel ω x ⟨K, A⟩ + gramKernel ω x ⟨K, B⟩ := by
  rw [gramKernel_eq_common ω x ⟨K, A + B⟩
      (le_max_left x.1 K) (le_max_right x.1 K),
    gramKernel_eq_common ω x ⟨K, A⟩
      (le_max_left x.1 K) (le_max_right x.1 K),
    gramKernel_eq_common ω x ⟨K, B⟩
      (le_max_left x.1 K) (le_max_right x.1 K)]
  rw [map_add, windowPairing_add_right]

theorem gramKernel_smul_right {d : ℕ} (ω : InfiniteLineState d)
    (x : LocalVectorIndex d) (K : ℕ) (c : ℂ) (A : TwoCopyObs d (2 * K + 1)) :
    gramKernel ω x ⟨K, c • A⟩ = c * gramKernel ω x ⟨K, A⟩ := by
  rw [gramKernel_eq_common ω x ⟨K, c • A⟩
      (le_max_left x.1 K) (le_max_right x.1 K),
    gramKernel_eq_common ω x ⟨K, A⟩
      (le_max_left x.1 K) (le_max_right x.1 K)]
  rw [map_smul, windowPairing_smul_right]

theorem gramKernel_centeredEmbedding_right {d K L : ℕ}
    (ω : InfiniteLineState d) (x : LocalVectorIndex d)
    (hKL : K ≤ L) (A : TwoCopyObs d (2 * K + 1)) :
    gramKernel ω x ⟨L, centeredEmbedding hKL A⟩ =
      gramKernel ω x ⟨K, A⟩ := by
  rw [gramKernel_eq_common ω x ⟨L, centeredEmbedding hKL A⟩
      (le_max_left x.1 L) (le_max_right x.1 L),
    gramKernel_eq_common ω x ⟨K, A⟩
      (le_max_left x.1 L) (hKL.trans (le_max_right x.1 L)),
    centeredEmbedding_comp]

/-! ## Kernel sections and algebraic left multiplication -/

/-- Left multiplication of a local vector, computed in a common centered window. -/
noncomputable def localLeftAction {d : ℕ} (K : ℕ)
    (A : TwoCopyObs d (2 * K + 1)) (x : LocalVectorIndex d) :
    LocalVectorIndex d :=
  ⟨max K x.1,
    centeredEmbedding (le_max_left K x.1) A *
      centeredEmbedding (le_max_right K x.1) x.2⟩

/-- Left multiplication by an observable and by its adjoint are adjoint for the Gram kernel. -/
theorem gramKernel_localLeftAction {d : ℕ} (ω : InfiniteLineState d)
    (K : ℕ) (A : TwoCopyObs d (2 * K + 1)) (x y : LocalVectorIndex d) :
    gramKernel ω x (localLeftAction K A y) =
      gramKernel ω (localLeftAction K Aᴴ x) y := by
  let M : ℕ := max K (max x.1 y.1)
  have hK : K ≤ M := le_max_left K (max x.1 y.1)
  have hx : x.1 ≤ M :=
    (le_max_left x.1 y.1).trans (le_max_right K (max x.1 y.1))
  have hy : y.1 ≤ M :=
    (le_max_right x.1 y.1).trans (le_max_right K (max x.1 y.1))
  rw [gramKernel_eq_common ω x (localLeftAction K A y) hx (max_le hK hy),
    gramKernel_eq_common ω (localLeftAction K Aᴴ x) y (max_le hK hx) hy]
  change
    windowPairing ω M
      (centeredEmbedding hx x.2)
      (centeredEmbedding (max_le hK hy)
        (centeredEmbedding (le_max_left K y.1) A *
          centeredEmbedding (le_max_right K y.1) y.2)) =
    windowPairing ω M
      (centeredEmbedding (max_le hK hx)
        (centeredEmbedding (le_max_left K x.1) Aᴴ *
          centeredEmbedding (le_max_right K x.1) x.2))
      (centeredEmbedding hy y.2)
  simp only [centeredEmbedding_mul, centeredEmbedding_comp,
    windowPairing_mul_left, centeredEmbedding_star,
    Matrix.conjTranspose_conjTranspose]

/-- A window observable determines a kernel section, linearly in the observable. -/
noncomputable def windowKernelSection {d : ℕ} (ω : InfiniteLineState d) (K : ℕ) :
    TwoCopyObs d (2 * K + 1) →ₗ[ℂ] (LocalVectorIndex d → ℂ) where
  toFun A x := gramKernel ω x ⟨K, A⟩
  map_add' A B := by
    funext x
    exact gramKernel_add_right ω x K A B
  map_smul' c A := by
    funext x
    exact gramKernel_smul_right ω x K c A

/-- Centered embeddings leave the corresponding kernel section unchanged. -/
theorem windowKernelSection_centeredEmbedding {d K L : ℕ}
    (ω : InfiniteLineState d) (hKL : K ≤ L)
    (A : TwoCopyObs d (2 * K + 1)) :
    windowKernelSection ω L (centeredEmbedding hKL A) =
      windowKernelSection ω K A := by
  funext x
  exact gramKernel_centeredEmbedding_right ω x hKL A

/-- Two kernel sections can be added in a common centered window. -/
theorem windowKernelSection_add_common {d : ℕ}
    (ω : InfiniteLineState d) (K L : ℕ)
    (A : TwoCopyObs d (2 * K + 1)) (B : TwoCopyObs d (2 * L + 1)) :
    windowKernelSection ω (max K L)
        (centeredEmbedding (le_max_left K L) A +
          centeredEmbedding (le_max_right K L) B) =
      windowKernelSection ω K A + windowKernelSection ω L B := by
  rw [map_add, windowKernelSection_centeredEmbedding,
    windowKernelSection_centeredEmbedding]

/-- Pullback of functions along adjoint left multiplication of local indices. -/
noncomputable def kernelSectionPullback {d : ℕ} (K : ℕ)
    (A : TwoCopyObs d (2 * K + 1)) :
    (LocalVectorIndex d → ℂ) →ₗ[ℂ] (LocalVectorIndex d → ℂ) where
  toFun f x := f (localLeftAction K Aᴴ x)
  map_add' f g := rfl
  map_smul' c f := rfl

/-- On kernel sections, adjoint pullback realizes left multiplication. -/
theorem kernelSectionPullback_windowKernelSection {d : ℕ}
    (ω : InfiniteLineState d) (K L : ℕ)
    (A : TwoCopyObs d (2 * K + 1)) (B : TwoCopyObs d (2 * L + 1)) :
    kernelSectionPullback K A (windowKernelSection ω L B) =
      windowKernelSection ω (max K L)
        (centeredEmbedding (le_max_left K L) A *
          centeredEmbedding (le_max_right K L) B) := by
  funext x
  exact (gramKernel_localLeftAction ω K A x ⟨L, B⟩).symm

theorem kernelSectionPullback_add_on_section {d : ℕ}
    (ω : InfiniteLineState d) (K L : ℕ)
    (A B : TwoCopyObs d (2 * K + 1)) (C : TwoCopyObs d (2 * L + 1)) :
    kernelSectionPullback K (A + B) (windowKernelSection ω L C) =
      kernelSectionPullback K A (windowKernelSection ω L C) +
        kernelSectionPullback K B (windowKernelSection ω L C) := by
  simp only [kernelSectionPullback_windowKernelSection, map_add, add_mul]

theorem kernelSectionPullback_smul_on_section {d : ℕ}
    (ω : InfiniteLineState d) (K L : ℕ) (c : ℂ)
    (A : TwoCopyObs d (2 * K + 1)) (B : TwoCopyObs d (2 * L + 1)) :
    kernelSectionPullback K (c • A) (windowKernelSection ω L B) =
      c • kernelSectionPullback K A (windowKernelSection ω L B) := by
  simp only [kernelSectionPullback_windowKernelSection, map_smul, smul_mul_assoc]

/-- The algebraic space of kernel sections; every element has a single-window representative. -/
noncomputable def kernelSectionSpace {d : ℕ} (ω : InfiniteLineState d) :
    Submodule ℂ (LocalVectorIndex d → ℂ) where
  carrier := {f | ∃ (K : ℕ) (A : TwoCopyObs d (2 * K + 1)), windowKernelSection ω K A = f}
  zero_mem' := by
    refine ⟨0, 0, ?_⟩
    exact map_zero (windowKernelSection ω 0)
  add_mem' := by
    rintro f g ⟨K, A, rfl⟩ ⟨L, B, rfl⟩
    exact ⟨max K L,
      centeredEmbedding (le_max_left K L) A +
        centeredEmbedding (le_max_right K L) B,
      windowKernelSection_add_common ω K L A B⟩
  smul_mem' := by
    rintro c f ⟨K, A, rfl⟩
    refine ⟨K, c • A, ?_⟩
    rw [map_smul]

theorem kernelSectionSpace_exists {d : ℕ} (ω : InfiniteLineState d)
    (f : kernelSectionSpace ω) :
    ∃ (K : ℕ) (A : TwoCopyObs d (2 * K + 1)),
      windowKernelSection ω K A = (f : LocalVectorIndex d → ℂ) := by
  exact f.property

/-- Algebraic left multiplication preserves the space of kernel sections. -/
theorem kernelSectionPullback_mem {d : ℕ} (ω : InfiniteLineState d)
    (K : ℕ) (A : TwoCopyObs d (2 * K + 1))
    {f : LocalVectorIndex d → ℂ} (hf : f ∈ kernelSectionSpace ω) :
    kernelSectionPullback K A f ∈ kernelSectionSpace ω := by
  change ∃ (L : ℕ) (B : TwoCopyObs d (2 * L + 1)),
    windowKernelSection ω L B = f at hf
  rcases hf with ⟨L, B, rfl⟩
  exact ⟨max K L,
    centeredEmbedding (le_max_left K L) A *
      centeredEmbedding (le_max_right K L) B,
    (kernelSectionPullback_windowKernelSection ω K L A B).symm⟩

/-- Left multiplication restricted to the algebraic space of kernel sections. -/
noncomputable def kernelSectionAction {d : ℕ} (ω : InfiniteLineState d)
    (K : ℕ) (A : TwoCopyObs d (2 * K + 1)) :
    kernelSectionSpace ω →ₗ[ℂ] kernelSectionSpace ω where
  toFun f :=
    ⟨kernelSectionPullback K A (f : LocalVectorIndex d → ℂ),
      kernelSectionPullback_mem ω K A f.property⟩
  map_add' f g := by
    apply Subtype.ext
    exact map_add (kernelSectionPullback K A)
      (f : LocalVectorIndex d → ℂ) (g : LocalVectorIndex d → ℂ)
  map_smul' c f := by
    apply Subtype.ext
    exact map_smul (kernelSectionPullback K A) c (f : LocalVectorIndex d → ℂ)

theorem kernelSectionAction_add {d : ℕ} (ω : InfiniteLineState d)
    (K : ℕ) (A B : TwoCopyObs d (2 * K + 1)) :
    kernelSectionAction ω K (A + B) =
      kernelSectionAction ω K A + kernelSectionAction ω K B := by
  apply LinearMap.ext
  intro f
  apply Subtype.ext
  obtain ⟨L, C, hC⟩ := kernelSectionSpace_exists ω f
  change
    kernelSectionPullback K (A + B) (f : LocalVectorIndex d → ℂ) =
      kernelSectionPullback K A (f : LocalVectorIndex d → ℂ) +
        kernelSectionPullback K B (f : LocalVectorIndex d → ℂ)
  rw [← hC]
  exact kernelSectionPullback_add_on_section ω K L A B C

theorem kernelSectionAction_smul {d : ℕ} (ω : InfiniteLineState d)
    (K : ℕ) (c : ℂ) (A : TwoCopyObs d (2 * K + 1)) :
    kernelSectionAction ω K (c • A) = c • kernelSectionAction ω K A := by
  apply LinearMap.ext
  intro f
  apply Subtype.ext
  obtain ⟨L, B, hB⟩ := kernelSectionSpace_exists ω f
  change
    kernelSectionPullback K (c • A) (f : LocalVectorIndex d → ℂ) =
      c • kernelSectionPullback K A (f : LocalVectorIndex d → ℂ)
  rw [← hB]
  exact kernelSectionPullback_smul_on_section ω K L c A B

/-! ## The space of local vectors -/

/-- The kernel section of a local vector. -/
noncomputable def sec {d : ℕ} (ω : InfiniteLineState d) (x : LocalVectorIndex d) : kernelSectionSpace ω :=
  ⟨windowKernelSection ω x.1 x.2, x.1, x.2, rfl⟩

theorem exists_sec {d : ℕ} (ω : InfiniteLineState d) (f : kernelSectionSpace ω) : ∃ x, sec ω x = f := by
  obtain ⟨K, A, hA⟩ := kernelSectionSpace_exists ω f
  exact ⟨⟨K, A⟩, Subtype.ext hA⟩

/-- The space of kernel sections, without the topology of pointwise convergence. -/
def LocalVectors {d : ℕ} (ω : InfiniteLineState d) : Type := kernelSectionSpace ω

noncomputable instance {d : ℕ} (ω : InfiniteLineState d) : AddCommGroup (LocalVectors ω) :=
  inferInstanceAs (AddCommGroup (kernelSectionSpace ω))

noncomputable instance {d : ℕ} (ω : InfiniteLineState d) : Module ℂ (LocalVectors ω) :=
  inferInstanceAs (Module ℂ (kernelSectionSpace ω))

/-- A local vector as an element of the space. -/
noncomputable def vec {d : ℕ} (ω : InfiniteLineState d) (x : LocalVectorIndex d) : LocalVectors ω := sec ω x

/-- The function that belongs to an element of the space. -/
def val {d : ℕ} {ω : InfiniteLineState d} (f : LocalVectors ω) : LocalVectorIndex d → ℂ :=
  (show kernelSectionSpace ω from f).1

theorem val_vec {d : ℕ} (ω : InfiniteLineState d) (x y : LocalVectorIndex d) : val (vec ω x) y = gramKernel ω y x := rfl

theorem val_add {d : ℕ} {ω : InfiniteLineState d} (f g : LocalVectors ω) (x : LocalVectorIndex d) :
    val (f + g) x = val f x + val g x := rfl

theorem val_smul {d : ℕ} {ω : InfiniteLineState d} (c : ℂ) (f : LocalVectors ω) (x : LocalVectorIndex d) :
    val (c • f) x = c * val f x := rfl

theorem val_injective {d : ℕ} {ω : InfiniteLineState d} {f g : LocalVectors ω} (h : ∀ x, val f x = val g x) : f = g :=
  Subtype.ext (funext h)

theorem exists_vec {d : ℕ} {ω : InfiniteLineState d} (f : LocalVectors ω) : ∃ x, vec ω x = f := exists_sec ω f

/-- The inner product of two local vectors, computed with a representative of the first one. -/
noncomputable def pairing {d : ℕ} {ω : InfiniteLineState d} (f g : LocalVectors ω) : ℂ :=
  val g (Classical.choose (exists_vec f))

/-- The inner product does not depend on the representative. -/
theorem pairing_vec_left {d : ℕ} {ω : InfiniteLineState d} (x : LocalVectorIndex d) (g : LocalVectors ω) :
    pairing (vec ω x) g = val g x := by
  obtain ⟨z, rfl⟩ := exists_vec g
  unfold pairing
  have hy := Classical.choose_spec (exists_vec (vec ω x))
  set y := Classical.choose (exists_vec (vec ω x))
  rw [val_vec, val_vec, gramKernel_conj_symm ω z y, gramKernel_conj_symm ω z x, ← val_vec, ← val_vec, hy]

theorem pairing_vec {d : ℕ} {ω : InfiniteLineState d} (x y : LocalVectorIndex d) :
    pairing (vec ω x) (vec ω y) = gramKernel ω x y := by
  rw [pairing_vec_left, val_vec]

theorem pairing_conj {d : ℕ} {ω : InfiniteLineState d} (f g : LocalVectors ω) : star (pairing g f) = pairing f g := by
  obtain ⟨x, rfl⟩ := exists_vec f
  obtain ⟨y, rfl⟩ := exists_vec g
  rw [pairing_vec, pairing_vec, gramKernel_conj_symm ω x y, star_star]

theorem pairing_add_right {d : ℕ} {ω : InfiniteLineState d} (f g h : LocalVectors ω) :
    pairing f (g + h) = pairing f g + pairing f h := val_add g h _

theorem pairing_smul_right {d : ℕ} {ω : InfiniteLineState d} (c : ℂ) (f g : LocalVectors ω) :
    pairing f (c • g) = c * pairing f g := val_smul c g _

noncomputable def preCore {d : ℕ} (ω : InfiniteLineState d) : PreInnerProductSpace.Core ℂ (LocalVectors ω) where
  inner := pairing
  conj_inner_symm f g := pairing_conj f g
  re_inner_nonneg f := by
    obtain ⟨⟨K, A⟩, rfl⟩ := exists_vec f
    rw [pairing_vec, gramKernel_diag]
    exact (prodDensity_eval_nonneg ω K A).2
  add_left f g h := by
    rw [← pairing_conj, pairing_add_right, star_add, pairing_conj, pairing_conj]
  smul_left f g c := by
    rw [← pairing_conj, pairing_smul_right, star_mul', pairing_conj]
    rfl

theorem pairing_definite {d : ℕ} {ω : InfiniteLineState d} (f : LocalVectors ω) (hf : pairing f f = 0) : f = 0 := by
  refine val_injective fun x => ?_
  have h := @InnerProductSpace.Core.inner_mul_inner_self_le ℂ (LocalVectors ω) _ _ _ (preCore ω) (vec ω x) f
  change ‖pairing (vec ω x) f‖ * ‖pairing f (vec ω x)‖ ≤ (pairing (vec ω x) (vec ω x)).re * (pairing f f).re at h
  rw [hf, Complex.zero_re, mul_zero, ← pairing_conj f (vec ω x), norm_star, pairing_vec_left] at h
  have h0 : ‖val f x‖ = 0 := by nlinarith [norm_nonneg (val f x)]
  exact norm_eq_zero.mp h0

noncomputable def core {d : ℕ} (ω : InfiniteLineState d) : InnerProductSpace.Core ℂ (LocalVectors ω) :=
  { preCore ω with definite := pairing_definite }

noncomputable instance {d : ℕ} (ω : InfiniteLineState d) : NormedAddCommGroup (LocalVectors ω) :=
  @InnerProductSpace.Core.toNormedAddCommGroup ℂ (LocalVectors ω) _ _ _ (core ω)

noncomputable instance {d : ℕ} (ω : InfiniteLineState d) : InnerProductSpace ℂ (LocalVectors ω) :=
  InnerProductSpace.ofCore (preCore ω)

theorem inner_eq {d : ℕ} {ω : InfiniteLineState d} (f g : LocalVectors ω) : Inner.inner ℂ f g = pairing f g := rfl

/-! ## The action of the local operators -/

theorem centeredEmbedding_one {d K M : ℕ} (hKM : K ≤ M) :
    centeredEmbedding hKM (1 : TwoCopyObs d (2 * K + 1)) = 1 :=
  Joinoperator.embed_one (M - K) (by omega)

theorem vec_embed {d : ℕ} (ω : InfiniteLineState d) {K L : ℕ} (hKL : K ≤ L) (A : TwoCopyObs d (2 * K + 1)) :
    vec ω ⟨L, centeredEmbedding hKL A⟩ = vec ω ⟨K, A⟩ :=
  Subtype.ext (windowKernelSection_centeredEmbedding ω hKL A)

/-- The action of a local operator on the local vectors. -/
noncomputable def act {d : ℕ} (ω : InfiniteLineState d) (K : ℕ) (A : TwoCopyObs d (2 * K + 1)) :
    LocalVectors ω →ₗ[ℂ] LocalVectors ω := kernelSectionAction ω K A

/-- The action, computed in any common window. -/
theorem act_vec {d : ℕ} (ω : InfiniteLineState d) {K L M : ℕ} (hK : K ≤ M) (hL : L ≤ M) (A : TwoCopyObs d (2 * K + 1))
    (B : TwoCopyObs d (2 * L + 1)) :
    act ω K A (vec ω ⟨L, B⟩) = vec ω ⟨M, centeredEmbedding hK A * centeredEmbedding hL B⟩ := by
  have h : act ω K A (vec ω ⟨L, B⟩) =
      vec ω ⟨max K L, centeredEmbedding (le_max_left K L) A * centeredEmbedding (le_max_right K L) B⟩ :=
    Subtype.ext (kernelSectionPullback_windowKernelSection ω K L A B)
  rw [h, ← vec_embed ω (max_le hK hL), centeredEmbedding_mul, centeredEmbedding_comp, centeredEmbedding_comp]

theorem act_add {d : ℕ} (ω : InfiniteLineState d) (K : ℕ) (A B : TwoCopyObs d (2 * K + 1)) (f : LocalVectors ω) :
    act ω K (A + B) f = act ω K A f + act ω K B f := LinearMap.congr_fun (kernelSectionAction_add ω K A B) f

theorem act_smul {d : ℕ} (ω : InfiniteLineState d) (K : ℕ) (c : ℂ) (A : TwoCopyObs d (2 * K + 1)) (f : LocalVectors ω) :
    act ω K (c • A) f = c • act ω K A f := LinearMap.congr_fun (kernelSectionAction_smul ω K c A) f

theorem act_one {d : ℕ} (ω : InfiniteLineState d) (K : ℕ) (f : LocalVectors ω) : act ω K 1 f = f := by
  obtain ⟨⟨L, B⟩, rfl⟩ := exists_vec f
  rw [act_vec ω (le_max_left K L) (le_max_right K L), centeredEmbedding_one, one_mul, vec_embed]

theorem act_mul {d : ℕ} (ω : InfiniteLineState d) (K : ℕ) (A B : TwoCopyObs d (2 * K + 1)) (f : LocalVectors ω) :
    act ω K (A * B) f = act ω K A (act ω K B f) := by
  obtain ⟨⟨L, C⟩, rfl⟩ := exists_vec f
  rw [act_vec ω (le_max_left K L) (le_max_right K L), act_vec ω (le_max_left K L) (le_max_right K L),
    act_vec ω (le_max_left K L) le_rfl, centeredEmbedding_mul, centeredEmbedding_mul, centeredEmbedding_comp,
    centeredEmbedding_comp, mul_assoc]

theorem act_embed {d : ℕ} (ω : InfiniteLineState d) {K M : ℕ} (hKM : K ≤ M) (A : TwoCopyObs d (2 * K + 1))
    (f : LocalVectors ω) : act ω M (centeredEmbedding hKM A) f = act ω K A f := by
  obtain ⟨⟨L, B⟩, rfl⟩ := exists_vec f
  rw [act_vec ω (le_max_left M L) (le_max_right M L), act_vec ω (hKM.trans (le_max_left M L)) (le_max_right M L),
    centeredEmbedding_comp]

theorem act_star {d : ℕ} (ω : InfiniteLineState d) (K : ℕ) (A : TwoCopyObs d (2 * K + 1)) (f g : LocalVectors ω) :
    Inner.inner ℂ f (act ω K Aᴴ g) = Inner.inner ℂ (act ω K A f) g := by
  obtain ⟨⟨L, B⟩, rfl⟩ := exists_vec f
  obtain ⟨⟨N, C⟩, rfl⟩ := exists_vec g
  rw [inner_eq, inner_eq, act_vec ω (le_max_left K N) (le_max_right K N), act_vec ω (le_max_left K L) (le_max_right K L),
    pairing_vec, pairing_vec]
  have h := gramKernel_localLeftAction ω K Aᴴ ⟨L, B⟩ ⟨N, C⟩
  rw [Matrix.conjTranspose_conjTranspose] at h
  exact h

/-- Every local operator acts as a bounded operator. -/
theorem act_bound {d : ℕ} (ω : InfiniteLineState d) (K : ℕ) (A : TwoCopyObs d (2 * K + 1)) :
    ∃ C : ℝ, ∀ f : LocalVectors ω, ‖act ω K A f‖ ≤ C * ‖f‖ := by
  have hpos : (((entrySum A ^ 2 : ℝ) : ℂ) • (1 : TwoCopyObs d (2 * K + 1)) - Aᴴ * A).PosSemidef := by
    have hherm : (((entrySum A ^ 2 : ℝ) : ℂ) • (1 : TwoCopyObs d (2 * K + 1)) - Aᴴ * A).IsHermitian := by
      refine Matrix.IsHermitian.sub ?_ (Matrix.isHermitian_conjTranspose_mul_self A)
      rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_one]
      simp
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨hherm, fun v => ?_⟩
    rw [Complex.nonneg_iff]
    refine ⟨?_, (hherm.im_star_dotProduct_mulVec_self v).symm⟩
    have h1 : (star v ⬝ᵥ ((Aᴴ * A) *ᵥ v)).re = vecNorm (A *ᵥ v) ^ 2 := by
      rw [vecNorm_sq, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub, dotProduct_smul, Complex.sub_re,
      smul_eq_mul, Complex.re_ofReal_mul, h1, ← vecNorm_sq, ← mul_pow]
    exact sub_nonneg.mpr (pow_le_pow_left₀ (Joinring.vecNorm_nonneg _) (vecNorm_mulVec_le_entrySum A v) 2)
  obtain ⟨D, hD⟩ := Joinoperator.exists_eq_conjTranspose_mul_self hpos
  refine ⟨entrySum A, fun f => ?_⟩
  have hsum : Aᴴ * A + Dᴴ * D = ((entrySum A ^ 2 : ℝ) : ℂ) • (1 : TwoCopyObs d (2 * K + 1)) := by
    rw [← hD]
    abel
  have hsq : ∀ B : TwoCopyObs d (2 * K + 1), (Inner.inner ℂ f (act ω K (Bᴴ * B) f) : ℂ) = ((‖act ω K B f‖ ^ 2 : ℝ) : ℂ) := by
    intro B
    rw [act_mul, act_star, inner_self_eq_norm_sq_to_K]
    norm_cast
  have h2 : ((‖act ω K A f‖ ^ 2 : ℝ) : ℂ) + ((‖act ω K D f‖ ^ 2 : ℝ) : ℂ) = ((entrySum A ^ 2 * ‖f‖ ^ 2 : ℝ) : ℂ) := by
    rw [← hsq, ← hsq, ← inner_add_right, ← act_add, hsum, act_smul, act_one, inner_smul_right, inner_self_eq_norm_sq_to_K]
    push_cast
    rfl
  have h3 : ‖act ω K A f‖ ^ 2 + ‖act ω K D f‖ ^ 2 = entrySum A ^ 2 * ‖f‖ ^ 2 := by exact_mod_cast h2
  have hE : 0 ≤ entrySum A := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
  refine le_of_sq_le_sq ?_ (mul_nonneg hE (norm_nonneg f))
  rw [mul_pow]
  nlinarith [sq_nonneg ‖act ω K D f‖]

/-! ## The Hilbert space -/

/-- The completion of the space of local vectors. -/
abbrev Hilb {d : ℕ} (ω : InfiniteLineState d) : Type := UniformSpace.Completion (LocalVectors ω)

/-- The inclusion of the local vectors. -/
noncomputable def incl {d : ℕ} (ω : InfiniteLineState d) : LocalVectors ω →ₗ[ℂ] Hilb ω :=
  (UniformSpace.Completion.toComplₗᵢ : LocalVectors ω →ₗᵢ[ℂ] Hilb ω).toLinearMap

theorem incl_dense {d : ℕ} (ω : InfiniteLineState d) : DenseRange (incl ω) := UniformSpace.Completion.denseRange_coe

theorem norm_incl {d : ℕ} (ω : InfiniteLineState d) (f : LocalVectors ω) : ‖incl ω f‖ = ‖f‖ := UniformSpace.Completion.norm_coe f

theorem inner_incl {d : ℕ} (ω : InfiniteLineState d) (f g : LocalVectors ω) :
    Inner.inner ℂ (incl ω f) (incl ω g) = (Inner.inner ℂ f g : ℂ) := UniformSpace.Completion.inner_coe f g

/-- The action on the Hilbert space. -/
noncomputable def hilbAct {d : ℕ} (ω : InfiniteLineState d) (K : ℕ) (A : TwoCopyObs d (2 * K + 1)) : Hilb ω →L[ℂ] Hilb ω :=
  LinearMap.extendOfNorm (incl ω ∘ₗ act ω K A) (incl ω)

theorem hilbAct_incl {d : ℕ} (ω : InfiniteLineState d) (K : ℕ) (A : TwoCopyObs d (2 * K + 1)) (f : LocalVectors ω) :
    hilbAct ω K A (incl ω f) = incl ω (act ω K A f) := by
  refine LinearMap.extendOfNorm_eq (incl_dense ω) ?_ f
  obtain ⟨C, hC⟩ := act_bound ω K A
  refine ⟨C, fun g => ?_⟩
  rw [LinearMap.comp_apply, norm_incl, norm_incl]
  exact hC g

/-- Two continuous linear maps that agree on the local vectors are equal. -/
theorem ext_incl {d : ℕ} {ω : InfiniteLineState d} {S T : Hilb ω →L[ℂ] Hilb ω} (h : ∀ f, S (incl ω f) = T (incl ω f)) : S = T :=
  ContinuousLinearMap.ext fun u => (incl_dense ω).induction_on (p := fun u => S u = T u) u
    (isClosed_eq S.continuous T.continuous) h

end Gns

open Gns in
theorem exists_twoCopyGns {d : ℕ} (ω : InfiniteLineState d) : Nonempty (TwoCopyGns ω) := by
  have hΦ : ∀ (K : ℕ) (A : TwoCopyObs d (2 * K + 1)), hilbAct ω K A (incl ω (vec ω ⟨0, 1⟩)) = incl ω (vec ω ⟨K, A⟩) := by
    intro K A
    rw [hilbAct_incl, act_vec ω le_rfl (Nat.zero_le K), centeredEmbedding_one, mul_one, vec_embed]
  refine ⟨{
    H := Hilb ω
    Φ := incl ω (vec ω ⟨0, 1⟩)
    π := fun K =>
      { toFun := hilbAct ω K
        map_add' := fun A B => ext_incl fun f => by
          rw [ContinuousLinearMap.add_apply, hilbAct_incl, hilbAct_incl, hilbAct_incl, act_add, map_add]
        map_smul' := fun c A => ext_incl fun f => by
          rw [RingHom.id_apply, ContinuousLinearMap.smul_apply, hilbAct_incl, hilbAct_incl, act_smul, map_smul] }
    π_one := fun K => ext_incl fun f => by
      change hilbAct ω K 1 (incl ω f) = incl ω f
      rw [hilbAct_incl, act_one]
    π_mul := fun K A B => ext_incl fun f => by
      change hilbAct ω K (A * B) (incl ω f) = hilbAct ω K A (hilbAct ω K B (incl ω f))
      rw [hilbAct_incl, hilbAct_incl, hilbAct_incl, act_mul]
    π_star := fun K A u v => ?_
    π_embed := fun K j A => ext_incl fun f => ?_
    π_state := fun K A => ?_
    cyclic := fun u hu => ?_ }⟩
  · change Inner.inner ℂ u (hilbAct ω K Aᴴ v) = Inner.inner ℂ (hilbAct ω K A u) v
    refine (incl_dense ω).induction_on (p := fun u => Inner.inner ℂ u (hilbAct ω K Aᴴ v) = (Inner.inner ℂ (hilbAct ω K A u) v : ℂ)) u
      (isClosed_eq (by fun_prop) (by fun_prop)) fun f => ?_
    refine (incl_dense ω).induction_on
      (p := fun v => Inner.inner ℂ (incl ω f) (hilbAct ω K Aᴴ v) = (Inner.inner ℂ (hilbAct ω K A (incl ω f)) v : ℂ)) v
      (isClosed_eq (by fun_prop) (by fun_prop)) fun g => ?_
    rw [hilbAct_incl, hilbAct_incl, inner_incl, inner_incl, act_star]
  · change hilbAct ω (K + j) (embedTwoCopySub j _ A) (incl ω f) = hilbAct ω K A (incl ω f)
    have h : embedTwoCopySub j (by omega : j + (2 * K + 1) ≤ 2 * (K + j) + 1) A = centeredEmbedding (Nat.le_add_right K j) A :=
      embedTwoCopySub_congr (by omega) (by omega) (by omega) A
    rw [h, hilbAct_incl, hilbAct_incl, act_embed]
  · change Inner.inner ℂ (incl ω (vec ω ⟨0, 1⟩)) (hilbAct ω K A (incl ω (vec ω ⟨0, 1⟩))) = _
    rw [hΦ, inner_incl, inner_eq, pairing_vec, gramKernel_eq_common ω ⟨0, 1⟩ ⟨K, A⟩ (Nat.zero_le K) le_rfl]
    unfold windowPairing
    rw [centeredEmbedding_one, Matrix.conjTranspose_one, one_mul, prodDensity_eval_centeredEmbedding]
  · have h : ∀ w : Hilb ω, Inner.inner ℂ u w = (0 : ℂ) := fun w =>
      (incl_dense ω).induction_on (p := fun w => Inner.inner ℂ u w = (0 : ℂ)) w (isClosed_eq (by fun_prop) continuous_const) fun f => by
        obtain ⟨⟨K, A⟩, rfl⟩ := exists_vec f
        have h1 := hu K A
        change Inner.inner ℂ u (hilbAct ω K A (incl ω (vec ω ⟨0, 1⟩))) = (0 : ℂ) at h1
        rwa [hΦ] at h1
    exact inner_self_eq_zero.mp (h u)

end UniqueGroundState1DSpectralGap
