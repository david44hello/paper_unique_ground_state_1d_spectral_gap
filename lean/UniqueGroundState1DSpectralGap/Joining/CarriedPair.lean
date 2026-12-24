-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import UniqueGroundState1DSpectralGap.Joining.CarriedCore
public import UniqueGroundState1DSpectralGap.Joining.EigenpairWindow
public import UniqueGroundState1DSpectralGap.Joining.JoinCore
public import UniqueGroundState1DSpectralGap.Joining.JoinOperator
public import UniqueGroundState1DSpectralGap.Joining.JoinRing
public import UniqueGroundState1DSpectralGap.Joining.NearGround
public import UniqueGroundState1DSpectralGap.Joining.RingBasics
public import UniqueGroundState1DSpectralGap.Joining.Sandwich
public import UniqueGroundState1DSpectralGap.Joining.TwoWindows
public import UniqueGroundState1DSpectralGap.Joining.WindowAlgebra

@[expose] public section

namespace UniqueGroundState1DSpectralGap

open scoped BigOperators Matrix ComplexOrder Kronecker
open Filter Topology

/-! # Two eigenvectors of a ring, carried into a long ring -/

theorem dotProduct_ground_energy {ι : Type*} [Fintype ι] (H : Matrix ι ι ℂ) (E : ℝ) (ψ : ι → ℂ) (hψ : star ψ ⬝ᵥ ψ = 1)
    (h : H *ᵥ ψ = (E : ℂ) • ψ) : (star ψ ⬝ᵥ (H *ᵥ ψ)).re = E := by
  rw [h, dotProduct_smul, hψ, smul_eq_mul, mul_one, Complex.ofReal_re]

/-- A unit vector with a small residual at the energy `E` has an energy close to `E`. -/
theorem energy_le_of_residual {ι : Type*} [Fintype ι] (H : Matrix ι ι ℂ) (E : ℝ) (y : ι → ℂ) (hy : star y ⬝ᵥ y = 1) (c : ℝ)
    (h : vecNorm (H *ᵥ y - (E : ℂ) • y) ≤ c) : (star y ⬝ᵥ (H *ᵥ y)).re ≤ E + c := by
  have h1 : star y ⬝ᵥ (H *ᵥ y) = (E : ℂ) + star y ⬝ᵥ (H *ᵥ y - (E : ℂ) • y) := by
    rw [dotProduct_sub, dotProduct_smul, hy, smul_eq_mul, mul_one]
    ring
  have h2 : ‖star y ⬝ᵥ (H *ᵥ y - (E : ℂ) • y)‖ ≤ vecNorm y * vecNorm (H *ᵥ y - (E : ℂ) • y) := by
    have := norm_inner_le_norm (𝕜 := ℂ) (WithLp.toLp 2 y : EuclideanSpace ℂ ι) (WithLp.toLp 2 (H *ᵥ y - (E : ℂ) • y))
    rwa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at this
  rw [vecNorm_of_unit hy, one_mul] at h2
  rw [h1, Complex.add_re, Complex.ofReal_re]
  linarith [(Complex.re_le_norm (star y ⬝ᵥ (H *ᵥ y - (E : ℂ) • y))).trans h2]

/-- Powers of the twisted translation are unitary and commute with the Hamiltonian. -/
theorem twistedShift_pow_props (spec : SpinChainSpec) (N : ℕ) (hN : 0 < N) (hr : spec.r ≤ N) (g : OnSiteSymmetry spec) (s : ℕ) :
    (twistedShiftUnitary spec N hN g ^ s)ᴴ * twistedShiftUnitary spec N hN g ^ s = 1 ∧
      ringHamiltonian spec N hN g * twistedShiftUnitary spec N hN g ^ s = twistedShiftUnitary spec N hN g ^ s * ringHamiltonian spec N hN g := by
  have hu := twistedShiftUnitary_unitary spec N hN g
  have hc := twistedShiftUnitary_conj_ringHamiltonian spec N hN hr g
  constructor
  · rw [Matrix.conjTranspose_pow, ← (Commute.mul_pow (show Commute _ _ from hu.2.trans hu.1.symm)), hu.2, one_pow]
  · have h1 : ringHamiltonian spec N hN g * twistedShiftUnitary spec N hN g = twistedShiftUnitary spec N hN g * ringHamiltonian spec N hN g := by
      conv_lhs => rw [← hc]
      rw [Matrix.mul_assoc, hu.2, Matrix.mul_one]
    exact (Commute.pow_right (show Commute _ _ from h1) s)

set_option maxHeartbeats 1600000 in
/-- **The carried pair.** For long rings of `n` sites and much longer rings of `N` sites, a ground vector and an eigenvector of excess energy `l`
of the short ring are carried to two almost orthogonal vectors of the long ring with almost the same excess energies. Both are images of one
ground vector under operators on `len` neighbouring sites, at any chosen place, with entries bounded independently of `N`. -/
theorem exists_carried_pair (spec : SpinChainSpec) (ukai : UkaiBoundedEntropyInput spec)
    (ω : InfiniteLineState spec.d) (hω : IsGroundState spec ω) (huniq : HasUniqueGroundState spec)
    (hgap : 0 < bulkGap spec ω) (R : ℝ) (hR : 0 ≤ R) (ε : ℝ) (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ (n : ℕ) (hn : 1 ≤ n), n₀ ≤ n → ∃ (len : ℕ) (b : ℝ) (N₀ : ℕ), 0 ≤ b ∧
      ∀ (g : OnSiteSymmetry spec) (ψ : Fin 2 → (Fin n → Fin spec.d) → ℂ) (l : ℝ) (lam : Fin 2 → ℂ), 0 ≤ l → l ≤ R →
        (∀ i j, star (ψ i) ⬝ᵥ ψ j = if i = j then 1 else 0) →
        ringHamiltonian spec n (Nat.lt_of_lt_of_le Nat.zero_lt_one hn) g *ᵥ ψ 0 = (ringGroundEnergy spec n hn g : ℂ) • ψ 0 →
        ringHamiltonian spec n (Nat.lt_of_lt_of_le Nat.zero_lt_one hn) g *ᵥ ψ 1 =
          ((ringGroundEnergy spec n hn g + l : ℝ) : ℂ) • ψ 1 →
        (∀ i, twistedShiftUnitary spec n (Nat.lt_of_lt_of_le Nat.zero_lt_one hn) g *ᵥ ψ i = lam i • ψ i) →
        (∀ i, ‖lam i‖ = 1) →
        ∀ (N : ℕ) (hN : 1 ≤ N), N₀ ≤ N → ∀ (o : ℕ) (ho : o + len ≤ N),
          ∃ (φ : (Fin N → Fin spec.d) → ℂ) (Z : Fin 2 → LocalObs spec.d len),
            star φ ⬝ᵥ φ = 1 ∧
            ringHamiltonian spec N (Nat.lt_of_lt_of_le Nat.zero_lt_one hN) g *ᵥ φ = (ringGroundEnergy spec N hN g : ℂ) • φ ∧
            (∀ i σ τ, ‖Z i σ τ‖ ≤ b) ∧
            (∀ i j, ‖star (embedRingWindow o ho (Z i) *ᵥ φ) ⬝ᵥ (embedRingWindow o ho (Z j) *ᵥ φ) - (if i = j then 1 else 0)‖ ≤ ε) ∧
            ∀ i, vecNorm (ringHamiltonian spec N (Nat.lt_of_lt_of_le Nat.zero_lt_one hN) g *ᵥ (embedRingWindow o ho (Z i) *ᵥ φ) -
              ((ringGroundEnergy spec N hN g + (if i = 0 then 0 else l) : ℝ) : ℂ) • (embedRingWindow o ho (Z i) *ᵥ φ)) ≤ ε := by
  have hpure := pure_of_unique_gapped spec ω hω huniq hgap
  -- the forward operator
  obtain ⟨δ, hδ, hδ1, hδ2, hδ3⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ 2 * δ ≤ ε ∧ Real.sqrt (2 * δ) ≤ ε / 2 := by
    refine ⟨min 1 (min (ε / 2) (ε ^ 2 / 8)), by positivity, min_le_left _ _, ?_, ?_⟩
    · have : min 1 (min (ε / 2) (ε ^ 2 / 8)) ≤ ε / 2 := (min_le_right _ _).trans (min_le_left _ _)
      linarith
    · have : min 1 (min (ε / 2) (ε ^ 2 / 8)) ≤ ε ^ 2 / 8 := (min_le_right _ _).trans (min_le_right _ _)
      refine Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
  obtain ⟨k₁, X₁, hX₁⟩ := exists_joinOperator spec ukai ω hω huniq hgap δ hδ
  have hS₁a := entrySum_nonneg ((joinX spec k₁ X₁)ᴴ * joinX spec k₁ X₁)
  have hS₁b := entrySum_nonneg ((joinZ spec k₁ X₁)ᴴ * joinZ spec k₁ X₁)
  have pick : ∀ S c : ℝ, 0 ≤ S → 0 < c → ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ 3 * t * S ≤ c := by
    intro S c hS hc
    refine ⟨min 1 (c / (3 * (S + 1))), by positivity, min_le_left _ _, ?_⟩
    have h1 : min 1 (c / (3 * (S + 1))) ≤ c / (3 * (S + 1)) := min_le_right _ _
    have h2 : 0 < min 1 (c / (3 * (S + 1))) := by positivity
    rw [le_div_iff₀ (by positivity)] at h1
    nlinarith
  obtain ⟨t₁, ht₁, ht₁1, hS₁⟩ := pick _ δ (add_nonneg hS₁a hS₁b) hδ
  obtain ⟨M₁, hM₁, hnear₁⟩ := nearGround_window spec ω hω huniq (k₁ + spec.r) t₁ ht₁
  obtain ⟨M₂, heig⟩ := eigenpair_window spec ω hω huniq hpure (k₁ + spec.r) R hR t₁ ht₁
  -- the reverse operator
  have hf := entrySum_nonneg (joinX spec k₁ X₁)
  have hM₁' : (0 : ℝ) < M₁ := by exact_mod_cast hM₁
  obtain ⟨e, he, he1, he2, he3⟩ : ∃ e : ℝ, 0 < e ∧ e ≤ 1 / 10 ∧ 4 * e + entrySum (joinX spec k₁ X₁) * (9 * e) ≤ ε / 2 ∧ 9 * e ≤ 1 / (M₁ : ℝ) := by
    refine ⟨min (1 / 10) (min (ε / (2 * (4 + 9 * entrySum (joinX spec k₁ X₁)))) (1 / (9 * M₁))), by positivity, min_le_left _ _, ?_, ?_⟩
    · have h1 : min (1 / 10) (min (ε / (2 * (4 + 9 * entrySum (joinX spec k₁ X₁)))) (1 / (9 * (M₁ : ℝ)))) ≤
          ε / (2 * (4 + 9 * entrySum (joinX spec k₁ X₁))) := (min_le_right _ _).trans (min_le_left _ _)
      rw [le_div_iff₀ (by positivity)] at h1
      nlinarith
    · have h1 : min (1 / 10) (min (ε / (2 * (4 + 9 * entrySum (joinX spec k₁ X₁)))) (1 / (9 * (M₁ : ℝ)))) ≤ 1 / (9 * (M₁ : ℝ)) :=
        (min_le_right _ _).trans (min_le_right _ _)
      rw [le_div_iff₀ (by positivity)] at h1 ⊢
      nlinarith
  obtain ⟨k₂, X₂, hX₂⟩ := exists_joinOperator spec ukai ω hω huniq hgap (e ^ 2) (by positivity)
  have hS₂a := entrySum_nonneg ((joinX spec k₂ X₂)ᴴ * joinX spec k₂ X₂)
  have hS₂b := entrySum_nonneg ((joinZ spec k₂ X₂)ᴴ * joinZ spec k₂ X₂)
  obtain ⟨t₂, ht₂, ht₂1, hS₂⟩ := pick _ (e ^ 2) (add_nonneg hS₂a hS₂b) (by positivity)
  obtain ⟨M₃, htwo⟩ := ground_two_windows spec ω hω huniq hpure (k₂ + spec.r) t₂ ht₂
  obtain ⟨M₄, hM₄, hnear₂⟩ := nearGround_window spec ω hω huniq (k₂ + spec.r) t₂ ht₂
  obtain ⟨K, hK⟩ : ∃ K, K = k₁ + k₂ + spec.r := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D, D = K + M₁ + M₃ + M₄ + 2 := ⟨_, rfl⟩
  refine ⟨M₂ + 8 * D, fun n hn hnle => ⟨n + 2 * K + 1,
    entrySum (joinX spec k₁ X₁) * Real.sqrt (2 * (Fintype.card (Fin n → Fin spec.d) : ℝ)) * entrySum (joinX spec k₂ X₂),
    n + 8 * D, by have := entrySum_nonneg (joinX spec k₂ X₂); positivity, ?_⟩⟩
  intro g ψ l lam hl0 hlR hψ hψ0 hψ1 hT hlam N hN hNle o ho
  obtain ⟨n', rfl⟩ := Nat.exists_eq_add_of_le (show n ≤ N by omega)
  obtain ⟨q, hq⟩ : ∃ q, q = n / 2 := ⟨_, rfl⟩
  obtain ⟨p, hp⟩ : ∃ p, p = n' / 2 := ⟨_, rfl⟩
  have hn' : 1 ≤ n' := by omega
  obtain ⟨φ₂, hφ₂, hHφ₂⟩ := exists_ring_ground_vector spec n' hn' (OnSiteSymmetry.one spec)
  obtain ⟨φ₀, hφ₀, hHφ₀⟩ := exists_ring_ground_vector spec (n + n') hN g
  have hψ00 : star (ψ 0) ⬝ᵥ ψ 0 = 1 := by simpa using hψ 0 0
  have hinv : ∀ M : ℕ, 0 ≤ 1 / (M : ℝ) := fun M => by positivity
  obtain ⟨B, W, hW, hWb, hgram, hres⟩ := carried_pair_core spec ω g n n' q p k₁ k₂ hn hn' (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) X₁ X₂ δ e hδ.le hδ1 he he1 hX₁ hX₂ t₁ t₂ ht₁.le ht₁1 ht₂.le ht₂1 hS₁ hS₂
    ψ l hψ hψ0 hψ1 φ₂ hφ₂ hHφ₂ hN φ₀ hφ₀ hHφ₀
    (fun i j A => heig n hn (by omega) (q - (k₁ + spec.r)) (by omega) (by omega) (by omega) g ψ l lam hl0 hlR hψ hψ0 hψ1 hT hlam i j A)
    (fun y hy hyr A => hnear₁ n' hn' (p - (k₁ + spec.r)) (by omega) (by omega) (by omega) (OnSiteSymmetry.one spec) y hy
      ((energy_le_of_residual _ _ y hy _ hyr).trans (by linarith)) A)
    (fun A => hnear₂ n hn (q - (k₂ + spec.r)) (by omega) (by omega) (by omega) g (ψ 0) hψ00
      (by rw [dotProduct_ground_energy _ _ _ hψ00 hψ0]; linarith [hinv M₄]) A)
    (fun A => hnear₂ n' hn' (p - (k₂ + spec.r)) (by omega) (by omega) (by omega) (OnSiteSymmetry.one spec) φ₂ hφ₂
      (by rw [dotProduct_ground_energy _ _ _ hφ₂ hHφ₂]; linarith [hinv M₄]) A)
    (fun Y => htwo (n + n') hN (q - (k₂ + spec.r)) (by omega) (q + n' - (k₂ + spec.r)) (by omega) (by omega) (by omega) (by omega)
      g φ₀ hφ₀ hHφ₀ Y)
  -- moving the operators away from the twist
  have hsand := fun i => sandwich_window spec g n n' q p K (k₁ + spec.r) (k₂ + spec.r) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (joinX spec k₁ X₁) (joinX spec k₂ X₂) (B i) (W i) (hW i) _ (hWb i) o ho
  choose Z hZb hZ using hsand
  obtain ⟨hU, hUH⟩ := twistedShift_pow_props spec (n + n') (Nat.lt_of_lt_of_le Nat.zero_lt_one hN) (by omega) g (o + (n - q + K))
  set U := twistedShiftUnitary spec (n + n') (Nat.lt_of_lt_of_le Nat.zero_lt_one hN) g ^ (o + (n - q + K)) with hUdef
  have hZφ : ∀ i, embedRingWindow o ho (Z i) *ᵥ (U *ᵥ φ₀) = U *ᵥ (W i *ᵥ φ₀) := by
    intro i
    rw [← hZ i, Matrix.mulVec_mulVec, Matrix.mul_assoc, hU, Matrix.mul_one, ← Matrix.mulVec_mulVec]
  have hdot : ∀ u v, star (U *ᵥ u) ⬝ᵥ (U *ᵥ v) = star u ⬝ᵥ v := by
    intro u v
    rw [star_mulVec_dotProduct, hU, Matrix.one_mulVec]
  have hnormU : ∀ v, vecNorm (U *ᵥ v) = vecNorm v := by
    intro v
    refine (pow_left_inj₀ (vecNorm_nonneg _) (vecNorm_nonneg _) two_ne_zero).mp ?_
    rw [vecNorm_sq, vecNorm_sq, hdot]
  have hHU : ∀ v, ringHamiltonian spec (n + n') (Nat.lt_of_lt_of_le Nat.zero_lt_one hN) g *ᵥ (U *ᵥ v) =
      U *ᵥ (ringHamiltonian spec (n + n') (Nat.lt_of_lt_of_le Nat.zero_lt_one hN) g *ᵥ v) := by
    intro v
    rw [Matrix.mulVec_mulVec, hUH, ← Matrix.mulVec_mulVec]
  refine ⟨U *ᵥ φ₀, Z, by rw [hdot, hφ₀], by rw [hHU, hHφ₀, Matrix.mulVec_smul], hZb, ?_, ?_⟩
  · intro i j
    rw [hZφ, hZφ, hdot]
    exact (hgram i j).trans hδ2
  · intro i
    rw [hZφ, hHU, ← Matrix.mulVec_smul, ← Matrix.mulVec_sub, hnormU]
    exact (hres i).trans (by linarith)

end UniqueGroundState1DSpectralGap
