-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import UniqueGroundState1DSpectralGap.Joining.JoinCore
public import UniqueGroundState1DSpectralGap.Joining.JoinRing
public import UniqueGroundState1DSpectralGap.Joining.RingBasics
public import UniqueGroundState1DSpectralGap.Joining.WindowAlgebra
public import UniqueGroundState1DSpectralGap.Proofs.Sec7_ThresholdLowerComplete

@[expose] public section

namespace UniqueGroundState1DSpectralGap

open scoped BigOperators Matrix ComplexOrder Kronecker
open Filter Topology

/-! # Carrying two eigenvectors: the estimate for fixed rings -/

theorem vecNorm_nonneg {ι : Type*} [Fintype ι] (v : ι → ℂ) : 0 ≤ vecNorm v := norm_nonneg _

theorem vecNorm_comp_equiv {ι κ : Type*} [Fintype ι] [Fintype κ] (e : ι ≃ κ) (v : κ → ℂ) : vecNorm (v ∘ e) = vecNorm v := by
  unfold vecNorm
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  exact Equiv.sum_comp e fun x => ‖v x‖ ^ 2

theorem star_dotProduct_comp_equiv {ι κ : Type*} [Fintype ι] [Fintype κ] (e : ι ≃ κ) (u v : κ → ℂ) :
    star (u ∘ e) ⬝ᵥ (v ∘ e) = star u ⬝ᵥ v :=
  Equiv.sum_comp e fun x => star u x * v x

theorem star_mulVec_dotProduct {ι κ : Type*} [Fintype ι] [Fintype κ] (M M' : Matrix κ ι ℂ) (u v : ι → ℂ) :
    star (M *ᵥ u) ⬝ᵥ (M' *ᵥ v) = star u ⬝ᵥ ((Mᴴ * M') *ᵥ v) := by
  rw [Matrix.star_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec (star u) Mᴴ]

theorem vecNorm_mulVec_sq {ι κ : Type*} [Fintype ι] [Fintype κ] (M : Matrix κ ι ℂ) (u : ι → ℂ) :
    vecNorm (M *ᵥ u) ^ 2 = (star u ⬝ᵥ ((Mᴴ * M) *ᵥ u)).re := by
  rw [vecNorm_sq, star_mulVec_dotProduct]

theorem onPairs_mulVec {d n n' q p : ℕ} (hq : q ≤ n) (hp : p ≤ n') (A : LocalObs d (n + n')) (v : (Fin (n + n') → Fin d) → ℂ) :
    onPairs q p hq hp A *ᵥ (v ∘ (joinConfig d n n' q p hq hp).symm) = (A *ᵥ v) ∘ (joinConfig d n n' q p hq hp).symm := by
  unfold onPairs
  rw [Matrix.submatrix_mulVec_equiv]
  congr 2
  ext x
  simp

theorem vecNorm_vecTensor {ι κ : Type*} [Fintype ι] [Fintype κ] (u : ι → ℂ) (v : κ → ℂ) :
    vecNorm (vecTensor u v) = vecNorm u * vecNorm v := by
  have h : vecNorm (vecTensor u v) ^ 2 = (vecNorm u * vecNorm v) ^ 2 := by
    rw [mul_pow]
    unfold vecNorm
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp [vecTensor, mul_pow]
  exact (pow_left_inj₀ (vecNorm_nonneg _) (mul_nonneg (vecNorm_nonneg _) (vecNorm_nonneg _)) two_ne_zero).mp h

theorem vecNorm_slice_le {ι κ : Type*} [Fintype ι] [Fintype κ] (v : ι × κ → ℂ) (s : ι) :
    vecNorm (fun t => v (s, t)) ≤ vecNorm v := by
  have h : vecNorm (fun t => v (s, t)) ^ 2 ≤ vecNorm v ^ 2 := by
    unfold vecNorm
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    exact Finset.single_le_sum (f := fun i => ∑ j, ‖v (i, j)‖ ^ 2) (fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _)
      (Finset.mem_univ s)
  exact (pow_le_pow_iff_left₀ (vecNorm_nonneg _) (vecNorm_nonneg _) two_ne_zero).mp h

theorem vecNorm_of_unit {ι : Type*} [Fintype ι] {v : ι → ℂ} (hv : star v ⬝ᵥ v = 1) : vecNorm v = 1 := by
  have h := vecNorm_sq v
  rw [hv, Complex.one_re] at h
  exact (pow_eq_one_iff_of_nonneg (vecNorm_nonneg v) two_ne_zero).mp h

theorem vecNorm_smul {ι : Type*} [Fintype ι] (c : ℂ) (v : ι → ℂ) : vecNorm (c • v) = ‖c‖ * vecNorm v :=
  norm_smul c (WithLp.toLp 2 v : EuclideanSpace ℂ ι)

/-- The matrix that replaces the slice at `s` by a tensor factor `u`. -/
theorem slice_op_mulVec {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (c : ℂ) (u : ι → ℂ) (s : ι)
    (v : ι × κ → ℂ) :
    ((c • Matrix.vecMulVec u (Pi.single s 1)) ⊗ₖ (1 : Matrix κ κ ℂ)) *ᵥ v = vecTensor u (fun t => c * v (s, t)) := by
  ext ⟨i, t⟩
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.smul_apply,
    Matrix.vecMulVec_apply, smul_eq_mul, vecTensor, Matrix.one_apply]
  rw [Finset.sum_eq_single s, Finset.sum_eq_single t]
  · simp; ring
  · intro t' _ ht'; simp [ht'.symm]
  · simp
  · intro s' _ hs'
    refine Finset.sum_eq_zero fun t' _ => ?_
    simp [Pi.single_eq_of_ne hs']
  · simp

theorem prodDensity_eval_im {d : ℕ} (ω : InfiniteLineState d) (K : ℕ) (A : TwoCopyObs d (2 * K + 1)) :
    (twoCopyEval (prodDensity ω K) (Aᴴ * A)).im = 0 :=
  (twoCopyEval_pos (tensorTwoCopy_posSemidef (stateDensityMatrix_isDensityMatrix ω _ _).1
    (stateDensityMatrix_isDensityMatrix ω _ _).1) (Matrix.posSemidef_conjTranspose_mul_self A)).1

theorem entrySum_nonneg {ι κ : Type*} [Fintype ι] [Fintype κ] (A : Matrix ι κ ℂ) : 0 ≤ entrySum A :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _

set_option maxHeartbeats 1600000 in
/-- **The carried pair for fixed rings.** All windows are assumed to be close to `ω`, with the errors `t₁` and `t₂`. -/
theorem carried_pair_core (spec : SpinChainSpec) (ω : InfiniteLineState spec.d) (g : OnSiteSymmetry spec)
    (n n' q p k₁ k₂ : ℕ) (hn : 1 ≤ n) (hn' : 1 ≤ n')
    (hq₁ : k₁ + spec.r ≤ q) (hq₁' : q + (k₁ + spec.r) + 1 ≤ n) (hp₁ : k₁ + spec.r ≤ p) (hp₁' : p + (k₁ + spec.r) + 1 ≤ n')
    (hq₂ : k₂ + spec.r ≤ q) (hq₂' : q + (k₂ + spec.r) + 1 ≤ n) (hp₂ : k₂ + spec.r ≤ p) (hp₂' : p + (k₂ + spec.r) + 1 ≤ n')
    (X₁ : TwoCopyObs spec.d (2 * k₁ + 1)) (X₂ : TwoCopyObs spec.d (2 * k₂ + 1))
    (δ e : ℝ) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) (he : 0 < e) (he' : e ≤ 1 / 10)
    (hX₁ : IsJoinOperator spec ω δ k₁ X₁) (hX₂ : IsJoinOperator spec ω (e ^ 2) k₂ X₂)
    (t₁ t₂ : ℝ) (ht₁ : 0 ≤ t₁) (ht₁1 : t₁ ≤ 1) (ht₂ : 0 ≤ t₂) (ht₂1 : t₂ ≤ 1)
    (hS₁ : 3 * t₁ * (entrySum ((joinX spec k₁ X₁)ᴴ * joinX spec k₁ X₁) + entrySum ((joinZ spec k₁ X₁)ᴴ * joinZ spec k₁ X₁)) ≤ δ)
    (hS₂ : 3 * t₂ * (entrySum ((joinX spec k₂ X₂)ᴴ * joinX spec k₂ X₂) + entrySum ((joinZ spec k₂ X₂)ᴴ * joinZ spec k₂ X₂)) ≤ e ^ 2)
    (ψ : Fin 2 → (Fin n → Fin spec.d) → ℂ) (l : ℝ)
    (hψ : ∀ i j, star (ψ i) ⬝ᵥ ψ j = if i = j then 1 else 0)
    (hψ0 : ringHamiltonian spec n (Nat.lt_of_lt_of_le Nat.zero_lt_one hn) g *ᵥ ψ 0 = (ringGroundEnergy spec n hn g : ℂ) • ψ 0)
    (hψ1 : ringHamiltonian spec n (Nat.lt_of_lt_of_le Nat.zero_lt_one hn) g *ᵥ ψ 1 =
      ((ringGroundEnergy spec n hn g + l : ℝ) : ℂ) • ψ 1)
    (φ₂ : (Fin n' → Fin spec.d) → ℂ) (hφ₂ : star φ₂ ⬝ᵥ φ₂ = 1)
    (hHφ₂ : ringHamiltonian spec n' (Nat.lt_of_lt_of_le Nat.zero_lt_one hn') (OnSiteSymmetry.one spec) *ᵥ φ₂ =
      (ringGroundEnergy spec n' hn' (OnSiteSymmetry.one spec) : ℂ) • φ₂)
    (hN : 1 ≤ n + n') (φ : (Fin (n + n') → Fin spec.d) → ℂ) (hφ : star φ ⬝ᵥ φ = 1)
    (hHφ : ringHamiltonian spec (n + n') (Nat.lt_of_lt_of_le Nat.zero_lt_one hN) g *ᵥ φ = (ringGroundEnergy spec (n + n') hN g : ℂ) • φ)
    (c₁ : ∀ i j (A : LocalObs spec.d (2 * (k₁ + spec.r) + 1)),
      ‖star (ψ i) ⬝ᵥ (embedRingWindow (q - (k₁ + spec.r)) (by omega) A *ᵥ ψ j) -
        (if i = j then ω.eval (-((k₁ + spec.r : ℕ) : ℤ)) (2 * (k₁ + spec.r) + 1) A else 0)‖ ≤ t₁ * entrySum A)
    (c₂ : ∀ y : (Fin n' → Fin spec.d) → ℂ, star y ⬝ᵥ y = 1 →
      vecNorm (ringHamiltonian spec n' (Nat.lt_of_lt_of_le Nat.zero_lt_one hn') (OnSiteSymmetry.one spec) *ᵥ y -
        (ringGroundEnergy spec n' hn' (OnSiteSymmetry.one spec) : ℂ) • y) ≤ 9 * e →
      ∀ A : LocalObs spec.d (2 * (k₁ + spec.r) + 1),
        ‖star y ⬝ᵥ (embedRingWindow (p - (k₁ + spec.r)) (by omega) A *ᵥ y) -
          ω.eval (-((k₁ + spec.r : ℕ) : ℤ)) (2 * (k₁ + spec.r) + 1) A‖ ≤ t₁ * entrySum A)
    (c₃ : ∀ A : LocalObs spec.d (2 * (k₂ + spec.r) + 1),
      ‖star (ψ 0) ⬝ᵥ (embedRingWindow (q - (k₂ + spec.r)) (by omega) A *ᵥ ψ 0) -
        ω.eval (-((k₂ + spec.r : ℕ) : ℤ)) (2 * (k₂ + spec.r) + 1) A‖ ≤ t₂ * entrySum A)
    (c₄ : ∀ A : LocalObs spec.d (2 * (k₂ + spec.r) + 1),
      ‖star φ₂ ⬝ᵥ (embedRingWindow (p - (k₂ + spec.r)) (by omega) A *ᵥ φ₂) -
        ω.eval (-((k₂ + spec.r : ℕ) : ℤ)) (2 * (k₂ + spec.r) + 1) A‖ ≤ t₂ * entrySum A)
    (c₅ : ∀ Y : TwoCopyObs spec.d (2 * (k₂ + spec.r) + 1),
      ‖star φ ⬝ᵥ (embedTwoWindowsRing (q - (k₂ + spec.r)) (by omega) (q + n' - (k₂ + spec.r)) (by omega) Y *ᵥ φ) -
        twoCopyEval (prodDensity ω (k₂ + spec.r)) Y‖ ≤ t₂ * entrySum Y) :
    ∃ (B : Fin 2 → LocalObs spec.d n) (W : Fin 2 → LocalObs spec.d (n + n')),
      (∀ i, onPairs q p (by omega) (by omega) (W i) =
        embedPairWindow (q - (k₁ + spec.r)) (by omega) (p - (k₁ + spec.r)) (by omega) (joinX spec k₁ X₁) *
          (B i ⊗ₖ (1 : LocalObs spec.d n')) *
          onPairs q p (by omega) (by omega)
            (embedTwoWindowsRing (q - (k₂ + spec.r)) (by omega) (q + n' - (k₂ + spec.r)) (by omega) (joinX spec k₂ X₂))) ∧
      (∀ i v, vecNorm (W i *ᵥ v) ≤
        entrySum (joinX spec k₁ X₁) * Real.sqrt (2 * (Fintype.card (Fin n → Fin spec.d) : ℝ)) * entrySum (joinX spec k₂ X₂) * vecNorm v) ∧
      (∀ i j, ‖star (W i *ᵥ φ) ⬝ᵥ (W j *ᵥ φ) - (if i = j then 1 else 0)‖ ≤ 2 * δ) ∧
      ∀ i, vecNorm (ringHamiltonian spec (n + n') (Nat.lt_of_lt_of_le Nat.zero_lt_one hN) g *ᵥ (W i *ᵥ φ) -
        ((ringGroundEnergy spec (n + n') hN g + (if i = 0 then 0 else l) : ℝ) : ℂ) • (W i *ᵥ φ)) ≤
          4 * e + entrySum (joinX spec k₁ X₁) * (9 * e) + Real.sqrt (2 * δ) := by
  have hq : q ≤ n := by omega
  have hp : p ≤ n' := by omega
  set r := spec.r with hr
  set H₁ := ringHamiltonian spec n (Nat.lt_of_lt_of_le Nat.zero_lt_one hn) g with hH₁
  set H₂ := ringHamiltonian spec n' (Nat.lt_of_lt_of_le Nat.zero_lt_one hn') (OnSiteSymmetry.one spec) with hH₂
  set H := ringHamiltonian spec (n + n') (Nat.lt_of_lt_of_le Nat.zero_lt_one hN) g with hH
  set E₁ := ringGroundEnergy spec n hn g with hE₁
  set E₂ := ringGroundEnergy spec n' hn' (OnSiteSymmetry.one spec) with hE₂
  set EN := ringGroundEnergy spec (n + n') hN g with hEN
  set ec := joinConfig spec.d n n' q p hq hp with hec
  set φp : PairConfig spec.d n n' → ℂ := φ ∘ ec.symm with hφp
  set A₁ := joinX spec k₁ X₁ with hA₁
  set Z₁ := joinZ spec k₁ X₁ with hZ₁
  set A₂ := joinX spec k₂ X₂ with hA₂
  set Z₂ := joinZ spec k₂ X₂ with hZ₂
  have hE₂nn := entrySum_nonneg (A₂ᴴ * A₂)
  have hE₂nn' := entrySum_nonneg (Z₂ᴴ * Z₂)
  have hE₁nn := entrySum_nonneg (A₁ᴴ * A₁)
  have hE₁nn' := entrySum_nonneg (Z₁ᴴ * Z₁)
  have hfw₁ := join_forward spec g n n' q p k₁ (Nat.lt_of_lt_of_le Nat.zero_lt_one hn) (Nat.lt_of_lt_of_le Nat.zero_lt_one hn')
    hq₁ hq₁' hp₁ hp₁' X₁
  have hfw₂ := join_forward spec g n n' q p k₂ (Nat.lt_of_lt_of_le Nat.zero_lt_one hn) (Nat.lt_of_lt_of_le Nat.zero_lt_one hn')
    hq₂ hq₂' hp₂ hp₂' X₂
  have hrv₂ := join_reverse spec g n n' q p k₂ (Nat.lt_of_lt_of_le Nat.zero_lt_one hn) (Nat.lt_of_lt_of_le Nat.zero_lt_one hn')
    hq₂ hq₂' hp₂ hp₂' X₂
  simp only [pairHamiltonian] at hfw₁ hfw₂ hrv₂
  have hdisj : q - (k₂ + r) + (2 * (k₂ + r) + 1) ≤ q + n' - (k₂ + r) := by omega
  -- windows of the product of the two ground vectors
  have hpw : ∀ Y : TwoCopyObs spec.d (2 * (k₂ + r) + 1),
      ‖star (vecTensor (ψ 0) φ₂) ⬝ᵥ (embedPairWindow (q - (k₂ + r)) (by omega) (p - (k₂ + r)) (by omega) Y *ᵥ vecTensor (ψ 0) φ₂) -
        twoCopyEval (prodDensity ω (k₂ + r)) Y‖ ≤ 3 * t₂ * entrySum Y := by
    intro Y
    have := pair_window_close ω (k₂ + r) n n' (q - (k₂ + r)) (by omega) (p - (k₂ + r)) (by omega) (ψ 0) (ψ 0) φ₂ 1
      (by simp) t₂ ht₂ ht₂1 (fun A => by simpa using c₃ A) c₄ Y
    simpa using this
  have hsq : ∀ Y : TwoCopyObs spec.d (2 * (k₂ + r) + 1),
      |vecNorm (embedPairWindow (q - (k₂ + r)) (by omega : _ ≤ n) (p - (k₂ + r)) (by omega : _ ≤ n') Y *ᵥ vecTensor (ψ 0) φ₂) ^ 2 -
        (twoCopyEval (prodDensity ω (k₂ + r)) (Yᴴ * Y)).re| ≤ 3 * t₂ * entrySum (Yᴴ * Y) := by
    intro Y
    rw [vecNorm_mulVec_sq, embedPairWindow_conjTranspose, ← embedPairWindow_mul, ← Complex.sub_re]
    exact (Complex.abs_re_le_norm _).trans (hpw _)
  have hsqG : ∀ Y : TwoCopyObs spec.d (2 * (k₂ + r) + 1),
      |vecNorm (onPairs q p hq hp (embedTwoWindowsRing (q - (k₂ + r)) (by omega) (q + n' - (k₂ + r)) (by omega) Y) *ᵥ φp) ^ 2 -
        (twoCopyEval (prodDensity ω (k₂ + r)) (Yᴴ * Y)).re| ≤ 3 * t₂ * entrySum (Yᴴ * Y) := by
    intro Y
    rw [hφp, onPairs_mulVec, vecNorm_comp_equiv, vecNorm_mulVec_sq, embedTwoWindowsRing_conjTranspose,
      ← embedTwoWindowsRing_mul _ _ _ _ hdisj, ← Complex.sub_re]
    refine (Complex.abs_re_le_norm _).trans ((c₅ _).trans ?_)
    nlinarith [entrySum_nonneg (Yᴴ * Y), mul_nonneg ht₂ (entrySum_nonneg (Yᴴ * Y))]
  have hA₂s := abs_lt.mp hX₂.1
  have hZ₂s := hX₂.2
  have he2 : e ^ 2 ≤ 1 / 100 := by nlinarith
  have htA : 3 * t₂ * entrySum (A₂ᴴ * A₂) ≤ e ^ 2 := by nlinarith [mul_nonneg ht₂ hE₂nn']
  have htZ : 3 * t₂ * entrySum (Z₂ᴴ * Z₂) ≤ e ^ 2 := by nlinarith [mul_nonneg ht₂ hE₂nn]
  have hsmall : ∀ x : ℝ, 0 ≤ x → x ^ 2 ≤ 2 * e ^ 2 → x ≤ 3 / 2 * e := by
    intro x hx hx2
    nlinarith
  -- the energy of the joined ring on pairs
  have hHNφ : onPairs q p hq hp H *ᵥ φp = (EN : ℂ) • φp := by
    rw [hφp, onPairs_mulVec, hHφ]; rfl
  have hENle : ∀ v : PairConfig spec.d n n' → ℂ, EN * (star v ⬝ᵥ v).re ≤ (star v ⬝ᵥ (onPairs q p hq hp H *ᵥ v)).re := by
    intro v
    have hv : (v ∘ ec) ∘ ec.symm = v := by ext x; simp
    have h1 := ringGroundEnergy_mul_le spec (n + n') hN g (v ∘ ec)
    have h2 : star (v ∘ ec) ⬝ᵥ (H *ᵥ (v ∘ ec)) = star v ⬝ᵥ (onPairs q p hq hp H *ᵥ v) := by
      rw [← star_dotProduct_comp_equiv ec.symm, ← onPairs_mulVec hq hp, ← hec, hv]
    rw [star_dotProduct_comp_equiv ec v v, h2] at h1
    exact h1
  obtain ⟨hb, s, a, y, ha, hacard, hy, hslice, hyres⟩ := join_slice H₁ H₂ (onPairs q p hq hp H)
    (embedPairWindow (q - (k₂ + r)) (by omega) (p - (k₂ + r)) (by omega) A₂)
    (embedPairWindow (q - (k₂ + r)) (by omega) (p - (k₂ + r)) (by omega) Z₂)
    (onPairs q p hq hp (embedTwoWindowsRing (q - (k₂ + r)) (by omega) (q + n' - (k₂ + r)) (by omega) A₂))
    (onPairs q p hq hp (embedTwoWindowsRing (q - (k₂ + r)) (by omega) (q + n' - (k₂ + r)) (by omega) Z₂))
    (ringHamiltonian_isHermitian _ _ _ _) (ringHamiltonian_isHermitian _ _ _ _)
    (Matrix.IsHermitian.submatrix (ringHamiltonian_isHermitian _ _ _ _) _) E₁ E₂ EN
    (ringGroundEnergy_mul_le spec n hn g) (ringGroundEnergy_mul_le spec n' hn' _) hENle hfw₂ hrv₂ (ψ 0) φ₂ φp hψ0 hHφ₂ hHNφ e he he'
    (by linarith [(abs_le.mp (hsq A₂)).1]) (hsmall _ (vecNorm_nonneg _) (by linarith [(abs_le.mp (hsq Z₂)).2]))
    (by linarith [(abs_le.mp (hsqG A₂)).1]) (by linarith [(abs_le.mp (hsqG A₂)).2])
    (hsmall _ (vecNorm_nonneg _) (by linarith [(abs_le.mp (hsqG Z₂)).2]))
  -- the carried vectors
  set F₁ := embedPairWindow (q - (k₁ + r)) (by omega : _ ≤ n) (p - (k₁ + r)) (by omega : _ ≤ n') A₁ with hF₁
  set FZ₁ := embedPairWindow (q - (k₁ + r)) (by omega : _ ≤ n) (p - (k₁ + r)) (by omega : _ ≤ n') Z₁ with hFZ₁
  set G₂ := onPairs q p hq hp (embedTwoWindowsRing (q - (k₂ + r)) (by omega) (q + n' - (k₂ + r)) (by omega) A₂) with hG₂
  set B : Fin 2 → LocalObs spec.d n := fun i => ((1 / a : ℝ) : ℂ) • Matrix.vecMulVec (ψ i) (Pi.single s 1) with hB
  set W : Fin 2 → LocalObs spec.d (n + n') := fun i => (F₁ * (B i ⊗ₖ (1 : LocalObs spec.d n')) * G₂).submatrix ec ec with hW
  have hWp : ∀ i, onPairs q p hq hp (W i) = F₁ * (B i ⊗ₖ (1 : LocalObs spec.d n')) * G₂ := by
    intro i
    simp only [hW, onPairs, Matrix.submatrix_submatrix, ← hec, Equiv.self_comp_symm, Matrix.submatrix_id_id]
  have hBG : ∀ i, (B i ⊗ₖ (1 : LocalObs spec.d n')) *ᵥ (G₂ *ᵥ φp) = vecTensor (ψ i) y := by
    intro i
    rw [hB, slice_op_mulVec]
    congr 1
    ext t
    rw [hslice t, ← mul_assoc, ← Complex.ofReal_mul, one_div_mul_cancel ha.ne', Complex.ofReal_one, one_mul]
  have hWφ : ∀ i, (W i *ᵥ φ) ∘ ec.symm = F₁ *ᵥ vecTensor (ψ i) y := by
    intro i
    rw [← onPairs_mulVec hq hp, hWp, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← hφp, hBG]
  have hywin := c₂ y hy hyres
  have hpair : ∀ i j (Y : TwoCopyObs spec.d (2 * (k₁ + r) + 1)),
      ‖star (vecTensor (ψ i) y) ⬝ᵥ (embedPairWindow (q - (k₁ + r)) (by omega) (p - (k₁ + r)) (by omega) Y *ᵥ vecTensor (ψ j) y) -
        (if i = j then 1 else 0) * twoCopyEval (prodDensity ω (k₁ + r)) Y‖ ≤ 3 * t₁ * entrySum Y := by
    intro i j Y
    refine pair_window_close ω (k₁ + r) n n' (q - (k₁ + r)) (by omega) (p - (k₁ + r)) (by omega) (ψ i) (ψ j) y (if i = j then 1 else 0)
      (by split_ifs <;> simp) t₁ ht₁ ht₁1 (fun A => ?_) hywin Y
    have := c₁ i j A
    split_ifs at this ⊢ with hij
    · simpa using this
    · simpa using this
  have hA₁s := hX₁.1
  have htA₁ : 3 * t₁ * entrySum (A₁ᴴ * A₁) ≤ δ := by nlinarith [mul_nonneg ht₁ hE₁nn']
  have htZ₁ : 3 * t₁ * entrySum (Z₁ᴴ * Z₁) ≤ δ := by nlinarith [mul_nonneg ht₁ hE₁nn]
  have hgram : ∀ i j, ‖star (W i *ᵥ φ) ⬝ᵥ (W j *ᵥ φ) - (if i = j then 1 else 0)‖ ≤ 2 * δ := by
    intro i j
    rw [← star_dotProduct_comp_equiv ec.symm, hWφ, hWφ, star_mulVec_dotProduct, hF₁, embedPairWindow_conjTranspose, ← embedPairWindow_mul]
    have h1 := hpair i j (A₁ᴴ * A₁)
    have h2 : ‖(if i = j then (1 : ℂ) else 0) * twoCopyEval (prodDensity ω (k₁ + r)) (A₁ᴴ * A₁) - (if i = j then 1 else 0)‖ ≤ δ := by
      have h3 : ‖twoCopyEval (prodDensity ω (k₁ + r)) (A₁ᴴ * A₁) - 1‖ ≤ δ := by
        have : twoCopyEval (prodDensity ω (k₁ + r)) (A₁ᴴ * A₁) - 1 =
            (((twoCopyEval (prodDensity ω (k₁ + r)) (A₁ᴴ * A₁)).re - 1 : ℝ) : ℂ) := by
          apply Complex.ext
          · simp
          · simp [prodDensity_eval_im]
        rw [this, Complex.norm_real, Real.norm_eq_abs]
        exact hA₁s.le
      split_ifs with hij
      · simpa using h3
      · simpa using hδ
    calc _ ≤ _ := norm_sub_le_norm_sub_add_norm_sub _ ((if i = j then (1 : ℂ) else 0) * twoCopyEval (prodDensity ω (k₁ + r)) (A₁ᴴ * A₁)) _
      _ ≤ δ + δ := add_le_add (h1.trans htA₁) h2
      _ = 2 * δ := by ring
  refine ⟨B, W, hWp, ?_, hgram, ?_⟩
  · -- the norm of the operators
    intro i v
    have hv : vecNorm (W i *ᵥ v) = vecNorm (F₁ *ᵥ ((B i ⊗ₖ (1 : LocalObs spec.d n')) *ᵥ (G₂ *ᵥ (v ∘ ec.symm)))) := by
      rw [← vecNorm_comp_equiv ec.symm (W i *ᵥ v), ← onPairs_mulVec hq hp, hWp, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    rw [hv]
    have hψn : vecNorm (ψ i) = 1 := vecNorm_of_unit (by simpa using hψ i i)
    have hBn : ∀ u : PairConfig spec.d n n' → ℂ, vecNorm ((B i ⊗ₖ (1 : LocalObs spec.d n')) *ᵥ u) ≤
        Real.sqrt (2 * (Fintype.card (Fin n → Fin spec.d) : ℝ)) * vecNorm u := by
      intro u
      rw [hB, slice_op_mulVec, vecNorm_vecTensor, hψn, one_mul]
      have h1 : vecNorm (fun t => ((1 / a : ℝ) : ℂ) * u (s, t)) = 1 / a * vecNorm (fun t => u (s, t)) := by
        have := vecNorm_smul ((1 / a : ℝ) : ℂ) (fun t => u (s, t))
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)] at this
        exact this
      rw [h1]
      have hcard : (0 : ℝ) < Fintype.card (Fin n → Fin spec.d) := by
        have := one_le_card_ringConfig spec n hn
        exact_mod_cast this
      have h2 : 1 / a ≤ Real.sqrt (2 * (Fintype.card (Fin n → Fin spec.d) : ℝ)) := by
        refine Real.le_sqrt_of_sq_le ?_
        rw [div_pow, one_pow, div_le_iff₀ (by positivity)]
        rw [div_lt_iff₀ (by positivity)] at hacard
        linarith
      exact mul_le_mul h2 (vecNorm_slice_le u s) (vecNorm_nonneg _) (Real.sqrt_nonneg _)
    have hGn : vecNorm (G₂ *ᵥ (v ∘ ec.symm)) ≤ entrySum A₂ * vecNorm v := by
      rw [hG₂, onPairs_mulVec, vecNorm_comp_equiv]
      exact vecNorm_embedTwoWindowsRing_le _ _ _ _ hdisj A₂ v
    calc vecNorm (F₁ *ᵥ ((B i ⊗ₖ (1 : LocalObs spec.d n')) *ᵥ (G₂ *ᵥ (v ∘ ec.symm))))
        ≤ entrySum A₁ * vecNorm ((B i ⊗ₖ (1 : LocalObs spec.d n')) *ᵥ (G₂ *ᵥ (v ∘ ec.symm))) := vecNorm_embedPairWindow_le _ _ _ _ _ _
      _ ≤ entrySum A₁ * (Real.sqrt (2 * (Fintype.card (Fin n → Fin spec.d) : ℝ)) * (entrySum A₂ * vecNorm v)) := by
          refine mul_le_mul_of_nonneg_left ((hBn _).trans ?_) (entrySum_nonneg _)
          exact mul_le_mul_of_nonneg_left hGn (Real.sqrt_nonneg _)
      _ = _ := by ring
  · -- the residuals
    intro i
    have hHψ : H₁ *ᵥ ψ i = ((E₁ + (if i = 0 then 0 else l) : ℝ) : ℂ) • ψ i := by
      fin_cases i
      · simpa using hψ0
      · simpa using hψ1
    have key := join_carried H₁ H₂ (onPairs q p hq hp H) F₁ FZ₁ E₁ E₂ EN (if i = 0 then 0 else l) hfw₁ (ψ i) y hHψ
      (by simpa using hψ i i) (entrySum A₁) (entrySum_nonneg _) (vecNorm_embedPairWindow_le _ _ _ _ _)
    have hconv : vecNorm (H *ᵥ (W i *ᵥ φ) - ((EN + (if i = 0 then 0 else l) : ℝ) : ℂ) • (W i *ᵥ φ)) =
        vecNorm (onPairs q p hq hp H *ᵥ (F₁ *ᵥ vecTensor (ψ i) y) -
          ((EN + (if i = 0 then 0 else l) : ℝ) : ℂ) • (F₁ *ᵥ vecTensor (ψ i) y)) := by
      rw [← hWφ, onPairs_mulVec, ← vecNorm_comp_equiv ec.symm]
      rfl
    rw [hconv]
    refine key.trans ?_
    have hw2 : vecNorm (F₁ *ᵥ vecTensor (ψ i) y) ≤ 2 := by
      have h1 := hgram i i
      rw [← star_dotProduct_comp_equiv ec.symm, hWφ] at h1
      simp only [↓reduceIte] at h1
      have h2 := (Complex.re_le_norm _).trans h1
      rw [Complex.sub_re, ← vecNorm_sq, Complex.one_re] at h2
      nlinarith [vecNorm_nonneg (F₁ *ᵥ vecTensor (ψ i) y)]
    have hz : vecNorm (FZ₁ *ᵥ vecTensor (ψ i) y) ≤ Real.sqrt (2 * δ) := by
      refine Real.le_sqrt_of_sq_le ?_
      rw [vecNorm_mulVec_sq, hFZ₁, embedPairWindow_conjTranspose, ← embedPairWindow_mul]
      have h1 := (Complex.re_le_norm _).trans (hpair i i (Z₁ᴴ * Z₁))
      simp only [↓reduceIte, one_mul, Complex.sub_re] at h1
      linarith [hX₁.2]
    have h3 : |EN - E₁ - E₂| * vecNorm (F₁ *ᵥ vecTensor (ψ i) y) ≤ 2 * e * 2 := mul_le_mul hb hw2 (vecNorm_nonneg _) (by positivity)
    have h4 : entrySum A₁ * vecNorm (H₂ *ᵥ y - (E₂ : ℂ) • y) ≤ entrySum A₁ * (9 * e) := mul_le_mul_of_nonneg_left hyres (entrySum_nonneg _)
    linarith

end UniqueGroundState1DSpectralGap
