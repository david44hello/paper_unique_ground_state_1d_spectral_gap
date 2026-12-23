-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import UniqueGroundState1DSpectralGap.Joining.Defs
public import UniqueGroundState1DSpectralGap.Proofs.Sec3_ReconnectionBridge

@[expose] public section

namespace UniqueGroundState1DSpectralGap

open scoped BigOperators Matrix ComplexOrder Kronecker
open Filter Topology

/-! # Windows of two joint eigenvectors of energy and translation -/

/-- Bounds on matrix units control a linear functional by the sum of entry norms. -/
private theorem eigenpair_matrix_linear_bound
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : Matrix ι ι ℂ →ₗ[ℂ] ℂ) (τ : ℝ)
    (hsingle : ∀ σ ρ, ‖f (Matrix.single σ ρ 1)‖ ≤ τ)
    (A : Matrix ι ι ℂ) :
    ‖f A‖ ≤ τ * (∑ σ, ∑ ρ, ‖A σ ρ‖) := by
  classical
  have hA : A = ∑ σ, ∑ ρ, A σ ρ • Matrix.single σ ρ 1 := by
    apply Matrix.ext
    intro σ ρ
    simp [Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply,
      smul_eq_mul, ite_and, mul_ite]
  have hf :
      f A = ∑ σ, ∑ ρ, A σ ρ * f (Matrix.single σ ρ 1) := by
    calc
      f A = f (∑ σ, ∑ ρ, A σ ρ • Matrix.single σ ρ 1) :=
        congrArg f hA
      _ = ∑ σ, ∑ ρ, A σ ρ * f (Matrix.single σ ρ 1) := by
        simp only [map_sum, map_smul, smul_eq_mul]
  calc
    ‖f A‖ = ‖∑ σ, ∑ ρ, A σ ρ * f (Matrix.single σ ρ 1)‖ :=
      congrArg norm hf
    _ ≤ ∑ σ, ∑ ρ, ‖A σ ρ * f (Matrix.single σ ρ 1)‖ := by
      refine (norm_sum_le _ _).trans ?_
      exact Finset.sum_le_sum fun σ _ => norm_sum_le _ _
    _ ≤ ∑ σ, ∑ ρ, τ * ‖A σ ρ‖ := by
      apply Finset.sum_le_sum
      intro σ _
      apply Finset.sum_le_sum
      intro ρ _
      rw [norm_mul]
      calc
        ‖A σ ρ‖ * ‖f (Matrix.single σ ρ 1)‖ ≤ ‖A σ ρ‖ * τ :=
          mul_le_mul_of_nonneg_left (hsingle σ ρ) (norm_nonneg _)
        _ = τ * ‖A σ ρ‖ := mul_comm _ _
    _ = τ * (∑ σ, ∑ ρ, ‖A σ ρ‖) := by
      simp only [Finset.mul_sum]

/-- A matrix entry of vector compression is linear in the window observable. -/
private noncomputable def eigenpair_compressionFunctional
    {d len n : ℕ} (off : ℕ) (h : off + len ≤ n)
    (u v : (Fin n → Fin d) → ℂ) :
    LocalObs d len →ₗ[ℂ] ℂ where
  toFun A := star u ⬝ᵥ (embedRingWindow off h A *ᵥ v)
  map_add' := by
    intro A B
    change
      star u ⬝ᵥ (embedSubinterval off h (A + B) *ᵥ v) =
        star u ⬝ᵥ (embedSubinterval off h A *ᵥ v) +
          star u ⬝ᵥ (embedSubinterval off h B *ᵥ v)
    rw [embedSubinterval_add]
    simp [Matrix.mulVec, dotProduct, add_mul, mul_add,
      Finset.sum_add_distrib]
  map_smul' := by
    intro c A
    change
      star u ⬝ᵥ (embedSubinterval off h (c • A) *ᵥ v) =
        c • (star u ⬝ᵥ (embedSubinterval off h A *ᵥ v))
    rw [embedSubinterval_smul]
    simp [Matrix.mulVec, dotProduct, smul_eq_mul, Finset.mul_sum,
      mul_assoc, mul_left_comm]

/-- Compactness and purity give the window estimate for a fixed matrix unit and
a fixed entry of the two-vector compression. -/
private theorem eigenpair_window_matrixUnit
    (spec : SpinChainSpec) (ω : InfiniteLineState spec.d)
    (hω : IsGroundState spec ω)
    (huniq : HasUniqueGroundState spec) (hpure : IsPureLineState ω)
    (K : ℕ) (R : ℝ) (hR : 0 ≤ R) (τ : ℝ) (hτ : 0 < τ)
    (i j : Fin 2)
    (σ ρ : Fin (2 * K + 1) → Fin spec.d) :
    ∃ M : ℕ, ∀ (n : ℕ) (hn : 1 ≤ n), M ≤ n →
      ∀ (o : ℕ) (h : o + (2 * K + 1) ≤ n),
        n ≤ 4 * o → 4 * (o + (2 * K + 1)) ≤ 3 * n →
        ∀ (g : OnSiteSymmetry spec)
          (ψ : Fin 2 → (Fin n → Fin spec.d) → ℂ)
          (l : ℝ) (lam : Fin 2 → ℂ),
          0 ≤ l → l ≤ R →
          (∀ a b, star (ψ a) ⬝ᵥ ψ b = if a = b then 1 else 0) →
          ringHamiltonian spec n (Nat.lt_of_lt_of_le Nat.zero_lt_one hn) g *ᵥ ψ 0 =
            (ringGroundEnergy spec n hn g : ℂ) • ψ 0 →
          ringHamiltonian spec n (Nat.lt_of_lt_of_le Nat.zero_lt_one hn) g *ᵥ ψ 1 =
            ((ringGroundEnergy spec n hn g + l : ℝ) : ℂ) • ψ 1 →
          (∀ a, twistedShiftUnitary spec n
            (Nat.lt_of_lt_of_le Nat.zero_lt_one hn) g *ᵥ ψ a =
              lam a • ψ a) →
          (∀ a, ‖lam a‖ = 1) →
          ‖star (ψ i) ⬝ᵥ
              (embedRingWindow o h (Matrix.single σ ρ 1) *ᵥ ψ j) -
            (if i = j then
              ω.eval (-(K : ℤ)) (2 * K + 1) (Matrix.single σ ρ 1)
            else 0)‖ ≤ τ := by
  classical
  by_contra hfail
  push_neg at hfail
  let mSeq : ℕ → ℕ := fun k => k + spec.r + K + 1
  choose n hn hnbig o ho hleft hright g ψ l lam hl hRl
    hortho hψ0 hψ1 hψT hlam hbad using
      (fun k : ℕ => hfail (16 * (mSeq k + 1) ^ 2))
  have hm_ge : ∀ k, spec.r ≤ mSeq k := by
    intro k
    dsimp only [mSeq]
    omega
  have hKm : ∀ k, K ≤ mSeq k := by
    intro k
    dsimp only [mSeq]
    omega
  have hm_top : Tendsto mSeq atTop atTop := by
    refine Filter.tendsto_atTop.2 ?_
    intro b
    filter_upwards [eventually_ge_atTop b] with k hk
    dsimp only [mSeq]
    omega
  have h0 : ∀ k, 0 + (mSeq k + (2 * mSeq k + 1) + mSeq k) ≤ n k := by
    intro k
    nlinarith [hnbig k]
  have hlo : ∀ k, 2 * mSeq k ≤ o k + K := by
    intro k
    nlinarith [hnbig k, hleft k]
  have hhi : ∀ k, o k + K + 2 * mSeq k + 1 ≤ n k := by
    intro k
    nlinarith [hnbig k, hright k]
  let off : ℕ → ℕ := fun k => o k + K - 2 * mSeq k
  have hoff :
      ∀ k, off k + (mSeq k + (2 * mSeq k + 1) + mSeq k) ≤ n k := by
    intro k
    dsimp only [off]
    have hlow := hlo k
    have hhigh := hhi k
    omega
  let νSeq :
      ∀ k, ChoiMatrix
        (Fin (mSeq k + (2 * mSeq k + 1) + mSeq k) → Fin spec.d)
        (Fin 2) :=
    fun k => twoVecCompressionChoi (off k) (hoff k) (ψ k)
  have hν_adm :
      ∀ k, AdmissibleNu spec.d spec.r (mSeq k) spec.hr (hm_ge k)
        spec.p R (νSeq k) := by
    intro k
    have hbase :=
      ring_joint_eigenvectors_admissible spec
        (mSeq k) (hm_ge k) (n k) (hn k) (hnbig k) (g k) R
        (ψ k) (lam k) (ringGroundEnergy spec (n k) (hn k) (g k) + l k)
        (by linarith [hRl k]) hR
        (hortho k) (hψ0 k) (hψ1 k) (hψT k) (hlam k)
    exact twoVecCompressionChoi_shift_admissible spec
      (mSeq k) (n k) (off k) (hm_ge k) (hn k)
      (h0 k) (hoff k) (g k) R (ψ k) (lam k)
      (hortho k) (hψT k) (hlam k) hbase
  obtain ⟨φ, ν_inf, _hφ, hlim, hgs0, hgs1⟩ :=
    nu_limit_diagonals_groundState spec R mSeq hm_ge hm_top
      (fun _ => spec.p) tendsto_const_nhds νSeq hν_adm
  have hdiag0 : ν_inf.diagState 0 = ω :=
    ExistsUnique.unique huniq hgs0 hω
  have hdiag1 : ν_inf.diagState 1 = ω :=
    ExistsUnique.unique huniq hgs1 hω
  have hpol := pure_ucp_polarization hpure ν_inf hdiag0 hdiag1
  let A : LocalObs spec.d (2 * K + 1) := Matrix.single σ ρ 1
  let z : ℂ :=
    if i = j then ω.eval (-(K : ℤ)) (2 * K + 1) A else 0
  let seq : ℕ → Matrix (Fin 2) (Fin 2) ℂ := fun k =>
    if h : K ≤ mSeq (φ k) then
      applyUCPChoi (νSeq (φ k))
        (embedSubinterval (2 * mSeq (φ k) - K) (by omega) A)
    else 0
  have hseq :
      Tendsto seq atTop
        (nhds (ν_inf.eval (-(K : ℤ)) (2 * K + 1) A)) :=
    hlim K A
  have heval :
      ν_inf.eval (-(K : ℤ)) (2 * K + 1) A i j = z := by
    rw [hpol (-(K : ℤ)) (2 * K + 1) A]
    dsimp only [z]
    by_cases hij : i = j <;>
      simp [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, hij]
  have hcoord :
      Continuous (fun B : Matrix (Fin 2) (Fin 2) ℂ => B i j) :=
    (continuous_apply j).comp (continuous_apply i)
  have hentry :
      Tendsto (fun k => seq k i j) atTop (nhds z) := by
    rw [← heval]
    exact hcoord.continuousAt.tendsto.comp hseq
  have hembed (k : ℕ) :
      embedRingWindow (off k) (hoff k)
          (embedSubinterval (2 * mSeq k - K)
            (by have := hKm k; omega) A) =
        embedRingWindow (o k) (ho k) A := by
    change
      embedSubinterval (off k) (hoff k)
          (embedSubinterval (2 * mSeq k - K) _ A) =
        embedSubinterval (o k) (ho k) A
    rw [embedSubinterval_comp]
    apply embedSubinterval_congr
    dsimp only [off]
    have hlow := hlo k
    have hsmall := hKm k
    omega
  have hseq_eq (k : ℕ) :
      seq k i j =
        star (ψ (φ k) i) ⬝ᵥ
          (embedRingWindow (o (φ k)) (ho (φ k)) A *ᵥ ψ (φ k) j) := by
    dsimp only [seq]
    rw [dif_pos (hKm (φ k))]
    dsimp only [νSeq]
    rw [applyUCPChoi_twoVecCompressionChoi, hembed (φ k)]
  have hnear : ∀ᶠ k in atTop, ‖seq k i j - z‖ < τ := by
    simpa only [dist_eq_norm] using
      (Metric.tendsto_nhds.mp hentry) τ hτ
  obtain ⟨k, hk⟩ := hnear.exists
  rw [hseq_eq k] at hk
  exact (not_lt_of_ge (le_of_lt hk)) (hbad (φ k))

/-- Two orthonormal joint eigenvectors with bounded excess energy look like `ω` in every window of a long ring far from
the twist, and their mixed functional vanishes there. -/
theorem eigenpair_window (spec : SpinChainSpec) (ω : InfiniteLineState spec.d) (hω : IsGroundState spec ω)
    (huniq : HasUniqueGroundState spec) (hpure : IsPureLineState ω) (K : ℕ) (R : ℝ) (hR : 0 ≤ R) (τ : ℝ) (hτ : 0 < τ) :
    ∃ M : ℕ, ∀ (n : ℕ) (hn : 1 ≤ n), M ≤ n → ∀ (o : ℕ) (h : o + (2 * K + 1) ≤ n),
      n ≤ 4 * o → 4 * (o + (2 * K + 1)) ≤ 3 * n →
      ∀ (g : OnSiteSymmetry spec) (ψ : Fin 2 → (Fin n → Fin spec.d) → ℂ) (l : ℝ) (lam : Fin 2 → ℂ), 0 ≤ l → l ≤ R →
        (∀ i j, star (ψ i) ⬝ᵥ ψ j = if i = j then 1 else 0) →
        ringHamiltonian spec n (Nat.lt_of_lt_of_le Nat.zero_lt_one hn) g *ᵥ ψ 0 = (ringGroundEnergy spec n hn g : ℂ) • ψ 0 →
        ringHamiltonian spec n (Nat.lt_of_lt_of_le Nat.zero_lt_one hn) g *ᵥ ψ 1 =
          ((ringGroundEnergy spec n hn g + l : ℝ) : ℂ) • ψ 1 →
        (∀ i, twistedShiftUnitary spec n (Nat.lt_of_lt_of_le Nat.zero_lt_one hn) g *ᵥ ψ i = lam i • ψ i) →
        (∀ i, ‖lam i‖ = 1) →
        ∀ (i j : Fin 2) (A : LocalObs spec.d (2 * K + 1)),
          ‖star (ψ i) ⬝ᵥ (embedRingWindow o h A *ᵥ ψ j) - (if i = j then ω.eval (-(K : ℤ)) (2 * K + 1) A else 0)‖ ≤
            τ * entrySum A := by
  classical
  have hchoices :=
    fun p : (Fin 2 × Fin 2) ×
        ((Fin (2 * K + 1) → Fin spec.d) ×
          (Fin (2 * K + 1) → Fin spec.d)) =>
      eigenpair_window_matrixUnit spec ω hω huniq hpure K R hR τ hτ
        p.1.1 p.1.2 p.2.1 p.2.2
  choose cutoff hcutoff using hchoices
  refine ⟨∑ p, cutoff p, ?_⟩
  intro n hn hMn o h hleft hright g ψ l lam hl hRl
    hortho hψ0 hψ1 hψT hlam i j A
  let expected : LocalObs spec.d (2 * K + 1) →ₗ[ℂ] ℂ :=
    { toFun := fun B =>
        if i = j then ω.eval (-(K : ℤ)) (2 * K + 1) B else 0
      map_add' := by
        intro B C
        by_cases hij : i = j <;> simp [hij, ω.map_add]
      map_smul' := by
        intro c B
        by_cases hij : i = j <;>
          simp [hij, ω.map_smul, smul_eq_mul] }
  let f : LocalObs spec.d (2 * K + 1) →ₗ[ℂ] ℂ :=
    eigenpair_compressionFunctional o h (ψ i) (ψ j) - expected
  have hsingle :
      ∀ σ ρ : Fin (2 * K + 1) → Fin spec.d,
        ‖f (Matrix.single σ ρ 1)‖ ≤ τ := by
    intro σ ρ
    have hbound :
        cutoff ((i, j), (σ, ρ)) ≤ ∑ p, cutoff p :=
      Finset.single_le_sum
        (fun p _ => Nat.zero_le (cutoff p)) (Finset.mem_univ _)
    exact hcutoff ((i, j), (σ, ρ)) n hn (le_trans hbound hMn)
      o h hleft hright g ψ l lam hl hRl hortho hψ0 hψ1 hψT hlam
  exact eigenpair_matrix_linear_bound f τ hsingle A

end UniqueGroundState1DSpectralGap
