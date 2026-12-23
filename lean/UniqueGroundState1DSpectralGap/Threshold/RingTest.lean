-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import UniqueGroundState1DSpectralGap.Threshold.Place
public import UniqueGroundState1DSpectralGap.Threshold.RingTestCore
public import UniqueGroundState1DSpectralGap.Threshold.RingVariational

@[expose] public section

namespace UniqueGroundState1DSpectralGap

open scoped BigOperators Matrix ComplexOrder Kronecker

/-! # The lower test for a ring that is joined to a second ring

The ring of `n` sites is cut open at the site `2m`, in the middle of the window of the test, and the ring of `n'` sites is inserted
there. The second ring takes the place of the infinite line. -/

/-- An operator on two copies, the first copy in a window of the second ring, the second copy in a window of the first ring. -/
def placePair {d len n n' : ℕ} (o₁ : ℕ) (h₁ : o₁ + len ≤ n) (o₂ : ℕ) (h₂ : o₂ + len ≤ n') :
    TwoCopyObs d len →ₗ[ℂ] Matrix (PairConfig d n n') (PairConfig d n n') ℂ where
  toFun Y := embedPairWindow o₁ h₁ o₂ h₂ (swapCopies Y)
  map_add' Y Y' := by
    ext σ τ
    simp only [embedPairWindow, swapCopies_add, Matrix.add_apply]
    split_ifs <;> simp
  map_smul' z Y := by
    ext σ τ
    simp only [embedPairWindow, swapCopies_smul, Matrix.smul_apply, RingHom.id_apply]
    split_ifs <;> simp

/-- An operator on two copies, placed at the two junctions of the joined ring. -/
def placeRing {d len n n' : ℕ} (q p : ℕ) (hq : q ≤ n) (hp : p ≤ n') (o₁ : ℕ) (h₁ : o₁ + len ≤ n + n') (o₂ : ℕ)
    (h₂ : o₂ + len ≤ n + n') : TwoCopyObs d len →ₗ[ℂ] Matrix (PairConfig d n n') (PairConfig d n n') ℂ where
  toFun Y := onPairs q p hq hp (embedTwoWindowsRing o₁ h₁ o₂ h₂ (swapCopies Y))
  map_add' Y Y' := by
    ext σ τ
    simp only [onPairs, Matrix.submatrix_apply, embedTwoWindowsRing, swapCopies_add, Matrix.add_apply]
    split_ifs <;> simp
  map_smul' z Y := by
    ext σ τ
    simp only [onPairs, Matrix.submatrix_apply, embedTwoWindowsRing, swapCopies_smul, Matrix.smul_apply, RingHom.id_apply]
    split_ifs <;> simp

/-- The energy of two separate rings is at least the sum of the two ground energies. -/
theorem pairHamiltonian_lower (spec : SpinChainSpec) (n : ℕ) (hn : 1 ≤ n) (g : OnSiteSymmetry spec) (n' : ℕ) (hn' : 1 ≤ n')
    (v : PairConfig spec.d n n' → ℂ) :
    (ringGroundEnergy spec n hn g + ringGroundEnergy spec n' hn' (OnSiteSymmetry.one spec)) * (star v ⬝ᵥ v).re ≤
      (star v ⬝ᵥ (pairHamiltonian spec n (Nat.lt_of_lt_of_le Nat.zero_lt_one hn) g n' (Nat.lt_of_lt_of_le Nat.zero_lt_one hn') *ᵥ v)).re := by
  set H₁ := ringHamiltonian spec n (Nat.lt_of_lt_of_le Nat.zero_lt_one hn) g with hH₁
  set H₂ := ringHamiltonian spec n' (Nat.lt_of_lt_of_le Nat.zero_lt_one hn') (OnSiteSymmetry.one spec) with hH₂
  set E₁ := ringGroundEnergy spec n hn g with hE₁
  set E₂ := ringGroundEnergy spec n' hn' (OnSiteSymmetry.one spec) with hE₂
  have p₁ := Joincore.posSemidef_sub (ringHamiltonian_isHermitian spec n _ g) (ringGroundEnergy_mul_le spec n hn g)
  have p₂ := Joincore.posSemidef_sub (ringHamiltonian_isHermitian spec n' _ (OnSiteSymmetry.one spec))
    (ringGroundEnergy_mul_le spec n' hn' (OnSiteSymmetry.one spec))
  have hpos := (p₁.kronecker (Matrix.PosSemidef.one (n := Fin n' → Fin spec.d) (R := ℂ))).add
    ((Matrix.PosSemidef.one (n := Fin n → Fin spec.d) (R := ℂ)).kronecker p₂)
  have heq : (H₁ - (E₁ : ℂ) • 1) ⊗ₖ (1 : LocalObs spec.d n') + (1 : LocalObs spec.d n) ⊗ₖ (H₂ - (E₂ : ℂ) • 1) =
      pairHamiltonian spec n (Nat.lt_of_lt_of_le Nat.zero_lt_one hn) g n' (Nat.lt_of_lt_of_le Nat.zero_lt_one hn') -
        ((E₁ + E₂ : ℝ) : ℂ) • 1 := by
    rw [show (1 : Matrix (PairConfig spec.d n n') (PairConfig spec.d n n') ℂ) =
      (1 : LocalObs spec.d n) ⊗ₖ (1 : LocalObs spec.d n') from Matrix.one_kronecker_one.symm]
    unfold pairHamiltonian
    ext σ τ
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply, smul_eq_mul, ← hH₁, ← hH₂]
    push_cast
    ring
  rw [heq] at hpos
  have h := (Complex.nonneg_iff.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.mp hpos).2 v)).1
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub, dotProduct_smul, Complex.sub_re, smul_eq_mul,
    Complex.re_ofReal_mul] at h
  linarith

theorem star_dotProduct_vecTensor {ι κ : Type*} [Fintype ι] [Fintype κ] (u u' : ι → ℂ) (v v' : κ → ℂ) :
    star (vecTensor u v) ⬝ᵥ vecTensor u' v' = (star u ⬝ᵥ u') * (star v ⬝ᵥ v') := by
  simp only [dotProduct, vecTensor, Fintype.sum_prod_type, Pi.star_apply, star_mul', Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- The density matrix of a ground vector of the joined ring in the two windows at its junctions is admissible for the test. -/
theorem junction_marginal_admissible (spec : SpinChainSpec) (m : ℕ) (hrm : spec.r < m) (n n' : ℕ) (hN : 1 ≤ n + n')
    (hn : 16 * (m + 1) ^ 2 ≤ n) (hn' : m + (2 * m + 1) + m ≤ n') (h₁ : n' + (m + (2 * m + 1) + m) ≤ n + n')
    (h₂ : 0 + (m + (2 * m + 1) + m) ≤ n + n') (g : OnSiteSymmetry spec) (φ : (Fin (n + n') → Fin spec.d) → ℂ)
    (hφ : star φ ⬝ᵥ φ = 1)
    (hHφ : ringHamiltonian spec (n + n') (Nat.lt_of_lt_of_le Nat.zero_lt_one hN) g *ᵥ φ =
      (ringGroundEnergy spec (n + n') hN g : ℂ) • φ) :
    AdmissibleEta spec.d spec.r m spec.hr hrm.le spec.p (Twowindows.twoWindowsVectorMarginal n' h₁ 0 h₂ φ) := by
  have hbig : m + (2 * m + 1) + m + spec.r ≤ n := by nlinarith
  refine ⟨Twowindows.twoWindowsVectorMarginal_isDensityMatrix n' h₁ 0 h₂ φ hφ, fun X => ?_, fun X => ?_⟩
  · dsimp only
    simpa only [zero_mul, Twowindows.twoWindowsVectorMarginal_left_eval n' h₁ 0 h₂ (Or.inr (by omega)) φ] using
      Twowindows.interior_window_ground_variational spec m hrm.le (n + n') hN n' h₁ (by omega) (by omega) g φ hHφ X
  · dsimp only
    simpa only [zero_mul, Twowindows.twoWindowsVectorMarginal_right_eval n' h₁ 0 h₂ (Or.inr (by omega)) φ] using
      Twowindows.window_ground_variational_of_commutator spec m hrm.le (n + n') hN 0 h₂ g φ hHφ X
        (ringHamiltonian_comm_embedRingWindow spec m (n + n') hrm hN (by omega) g X).symm

/-- **The test bounds the gap of the joined ring.** `X` satisfies the inequalities of the lower test for all admissible states of two
windows, and for the pair of low vectors `ψ` of the ring of `n` sites together with a ground vector `φ₂` of a second ring of `n'` sites
in place of the line. Then the gap of the ring of `n + n'` sites is at most `(c γ + 2 e) / a`, where `γ` is the gap of the ring of `n`
sites. -/
theorem ring_test_bound (spec : SpinChainSpec) (g : OnSiteSymmetry spec) (m k n n' o : ℕ) (hkm : k ≤ m) (hrm : spec.r < m)
    (hn1 : 1 ≤ n) (hn : 16 * (m + 1) ^ 2 ≤ n) (hlen : 0 + (m + (2 * m + 1) + m) ≤ n) (hn'1 : 1 ≤ n')
    (ho : o + (m + (2 * m + 1) + m) ≤ n') (hN : 1 ≤ n + n') (X : TwoCopyObs spec.d (2 * k + 1))
    {a c e : ℝ} (ha : 0 < a) (hc : 0 < c) (he : 0 < e)
    (heta : ∀ η : TwoCopyObs spec.d (m + (2 * m + 1) + m), AdmissibleEta spec.d spec.r m spec.hr hrm.le spec.p η →
      a ^ 2 < (twoCopyEval η ((embedTwoWindow hkm X)ᴴ * embedTwoWindow hkm X)).re ∧
      (twoCopyEval η ((twoWindowZ spec.d spec.r k m spec.hr hrm.le hkm spec.p X)ᴴ *
        twoWindowZ spec.d spec.r k m spec.hr hrm.le hkm spec.p X)).re < e ^ 2)
    (ψ : Fin 2 → (Fin n → Fin spec.d) → ℂ)
    (hψ0 : ringHamiltonian spec n (Nat.lt_of_lt_of_le Nat.zero_lt_one hn1) g *ᵥ ψ 0 = (ringGroundEnergy spec n hn1 g : ℂ) • ψ 0)
    (hψ1 : ringHamiltonian spec n (Nat.lt_of_lt_of_le Nat.zero_lt_one hn1) g *ᵥ ψ 1 = (ringSecondEnergy spec n hn1 g : ℂ) • ψ 1)
    (φ₂ : (Fin n' → Fin spec.d) → ℂ)
    (hHφ₂ : ringHamiltonian spec n' (Nat.lt_of_lt_of_le Nat.zero_lt_one hn'1) (OnSiteSymmetry.one spec) *ᵥ φ₂ =
      (ringGroundEnergy spec n' hn'1 (OnSiteSymmetry.one spec) : ℂ) • φ₂)
    (hXX_lo : (stateTensorChoi (vectorRingMarginal o ho φ₂) (twoVecCompressionChoi 0 hlen ψ)
      ((embedTwoWindow hkm X)ᴴ * embedTwoWindow hkm X) - ((a ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)).PosDef)
    (hXX_up : (((c ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
      stateTensorChoi (vectorRingMarginal o ho φ₂) (twoVecCompressionChoi 0 hlen ψ)
        ((embedTwoWindow hkm X)ᴴ * embedTwoWindow hkm X)).PosDef)
    (hZZ_up : (((e ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
      stateTensorChoi (vectorRingMarginal o ho φ₂) (twoVecCompressionChoi 0 hlen ψ)
        ((twoWindowZ spec.d spec.r k m spec.hr hrm.le hkm spec.p X)ᴴ *
          twoWindowZ spec.d spec.r k m spec.hr hrm.le hkm spec.p X)).PosDef) :
    ringGap spec (n + n') hN g * a < c * ringGap spec n hn1 g + 2 * e := by
  have hq : 2 * m ≤ n := by omega
  have hp : o + 2 * m ≤ n' := by omega
  have h₁ : 0 + (m + (2 * m + 1) + m) ≤ n + n' := by omega
  have h₂ : n' + (m + (2 * m + 1) + m) ≤ n + n' := by omega
  obtain ⟨φ, hφ, hHφ, hgap⟩ := exists_ring_ground_vector_gap spec (n + n') hN g
  set ec := joinConfig spec.d n n' (2 * m) (o + 2 * m) hq hp with hec
  have hfw := join_forward spec g n n' (2 * m) (o + 2 * m) k (Nat.lt_of_lt_of_le Nat.zero_lt_one hn1)
    (Nat.lt_of_lt_of_le Nat.zero_lt_one hn'1) (by omega) (by omega) (by omega) (by omega) (swapCopies X)
  have hrv := join_reverse spec g n n' (2 * m) (o + 2 * m) k (Nat.lt_of_lt_of_le Nat.zero_lt_one hn1)
    (Nat.lt_of_lt_of_le Nat.zero_lt_one hn'1) (by omega) (by omega) (by omega) (by omega) (swapCopies X)
  rw [joinX_swapCopies, joinZ_swapCopies] at hfw hrv
  -- the operators of the test are the joining operators
  have hF : ∀ Y : TwoCopyObs spec.d (2 * (k + spec.r) + 1),
      placePair 0 hlen o ho (embedTwoCopySub (2 * m - (k + spec.r)) (by omega) Y) =
        embedPairWindow (2 * m - (k + spec.r)) (by omega) (o + 2 * m - (k + spec.r)) (by omega) (swapCopies Y) := by
    intro Y
    change embedPairWindow 0 hlen o ho (swapCopies _) = _
    rw [swapCopies_embedTwoCopySub, embedPairWindow_embedTwoCopySub]
    exact embedPairWindow_congr (by omega) (by omega) _ _ _ _ _
  have hG : ∀ Y : TwoCopyObs spec.d (2 * (k + spec.r) + 1),
      placeRing (2 * m) (o + 2 * m) hq hp 0 h₁ n' h₂ (embedTwoCopySub (2 * m - (k + spec.r)) (by omega) Y) =
        onPairs (2 * m) (o + 2 * m) hq hp
          (embedTwoWindowsRing (2 * m - (k + spec.r)) (by omega) (2 * m + n' - (k + spec.r)) (by omega) (swapCopies Y)) := by
    intro Y
    change onPairs _ _ _ _ (embedTwoWindowsRing 0 h₁ n' h₂ (swapCopies _)) = _
    rw [swapCopies_embedTwoCopySub, embedTwoWindowsRing_embedTwoCopySub 0 h₁ n' h₂ (by omega)]
    exact congrArg _ (embedTwoWindowsRing_congr' (by omega) (by omega) _ _ _ _ _)
  have hE1 : ringSecondEnergy spec n hn1 g = ringGroundEnergy spec n hn1 g + ringGap spec n hn1 g := by rw [ringGap]; ring
  have hpairT : ∀ (u : (Fin n → Fin spec.d) → ℂ) (E : ℝ),
      ringHamiltonian spec n (Nat.lt_of_lt_of_le Nat.zero_lt_one hn1) g *ᵥ u = (E : ℂ) • u →
      pairHamiltonian spec n (Nat.lt_of_lt_of_le Nat.zero_lt_one hn1) g n' (Nat.lt_of_lt_of_le Nat.zero_lt_one hn'1) *ᵥ
        vecTensor u φ₂ = ((E + ringGroundEnergy spec n' hn'1 (OnSiteSymmetry.one spec) : ℝ) : ℂ) • vecTensor u φ₂ := by
    intro u E hu
    unfold pairHamiltonian
    rw [Matrix.add_mulVec, Joincore.kronecker_mulVec_vecTensor, Joincore.kronecker_mulVec_vecTensor, hu, hHφ₂, Matrix.one_mulVec,
      Matrix.one_mulVec]
    funext x
    simp only [vecTensor, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    push_cast
    ring
  refine ring_test_core (onPairs (2 * m) (o + 2 * m) hq hp (ringHamiltonian spec (n + n') (Nat.lt_of_lt_of_le Nat.zero_lt_one hN) g))
    (pairHamiltonian spec n (Nat.lt_of_lt_of_le Nat.zero_lt_one hn1) g n' (Nat.lt_of_lt_of_le Nat.zero_lt_one hn'1))
    (ringGroundEnergy spec (n + n') hN g)
    (ringGroundEnergy spec n hn1 g + ringGroundEnergy spec n' hn'1 (OnSiteSymmetry.one spec)) _ _
    (placePair 0 hlen o ho) (placeRing (2 * m) (o + 2 * m) hq hp 0 h₁ n' h₂) ?_ ?_ ?_ ?_
    (embedTwoWindow hkm X) (twoWindowZ spec.d spec.r k m spec.hr hrm.le hkm spec.p X) ?_ ?_
    (pairHamiltonian_lower spec n hn1 g n' hn'1) (φ ∘ ec.symm) ?_ ?_ 0 hlen (vectorRingMarginal o ho φ₂) ψ
    (fun i => vecTensor (ψ i) φ₂) ?_ ?_ ?_ ha hc he (ringGap_nonneg spec n hn1 g) hXX_lo hXX_up hZZ_up
    (Twowindows.twoWindowsVectorMarginal n' h₂ 0 h₁ φ) ?_
    (heta _ (junction_marginal_admissible spec m hrm n n' hN hn (by omega) h₂ h₁ g φ hφ hHφ)).1
    (heta _ (junction_marginal_admissible spec m hrm n n' hN hn (by omega) h₂ h₁ g φ hφ hHφ)).2
  · intro A B
    change embedPairWindow 0 hlen o ho (swapCopies (A * B)) = _
    rw [swapCopies_mul, embedPairWindow_mul]
    rfl
  · intro A
    exact (embedPairWindow_conjTranspose 0 hlen o ho (swapCopies A)).symm
  · intro A B
    change onPairs (2 * m) (o + 2 * m) hq hp (embedTwoWindowsRing 0 h₁ n' h₂ (swapCopies (A * B))) = _
    rw [swapCopies_mul, embedTwoWindowsRing_mul 0 h₁ n' h₂ (by omega)]
    exact (Matrix.submatrix_mul_equiv _ _ _ _ _).symm
  · intro A
    change onPairs (2 * m) (o + 2 * m) hq hp (embedTwoWindowsRing 0 h₁ n' h₂ (swapCopies A)ᴴ) = _
    rw [← embedTwoWindowsRing_conjTranspose]
    rfl
  · rw [embedTwoWindow_eq_joinX spec hkm hrm.le, twoWindowZ_eq_joinZ spec hkm hrm.le, hF, hF]
    exact hfw
  · rw [embedTwoWindow_eq_joinX spec hkm hrm.le, twoWindowZ_eq_joinZ spec hkm hrm.le, hG, hG]
    exact hrv
  · rw [onPairs_mulVec, hHφ]
    rfl
  · intro w hw
    have hw' : w = (w ∘ ec) ∘ ec.symm := by funext x; simp
    have hφ' : φ = (φ ∘ ec.symm) ∘ ec := by funext x; simp
    have e₁ : star w ⬝ᵥ w = star (w ∘ ec) ⬝ᵥ (w ∘ ec) := (star_dotProduct_comp_equiv ec w w).symm
    have e₂ : star w ⬝ᵥ (onPairs (2 * m) (o + 2 * m) hq hp
        (ringHamiltonian spec (n + n') (Nat.lt_of_lt_of_le Nat.zero_lt_one hN) g) *ᵥ w) =
        star (w ∘ ec) ⬝ᵥ (ringHamiltonian spec (n + n') (Nat.lt_of_lt_of_le Nat.zero_lt_one hN) g *ᵥ (w ∘ ec)) := by
      conv_lhs => rw [hw', onPairs_mulVec]
      exact star_dotProduct_comp_equiv ec.symm (w ∘ ec) _
    rw [e₁, e₂]
    refine hgap (w ∘ ec) ?_
    rw [← hw, ← star_dotProduct_comp_equiv ec (φ ∘ ec.symm) w, ← hφ']
  · exact hpairT (ψ 0) _ hψ0
  · have h := hpairT (ψ 1) _ hψ1
    rw [h, hE1]
    congr 2
    ring
  · intro A B i j
    change star (vecTensor (ψ i) φ₂) ⬝ᵥ (embedPairWindow 0 hlen o ho (swapCopies (tensorTwoCopy A B)) *ᵥ vecTensor (ψ j) φ₂) = _
    rw [swapCopies_tensorTwoCopy, windowPair_tensor, Joincore.kronecker_mulVec_vecTensor, star_dotProduct_vecTensor,
      densityEval_vectorRingMarginal, mul_comm]
  · intro Y
    change star (φ ∘ ec.symm) ⬝ᵥ (onPairs (2 * m) (o + 2 * m) hq hp (embedTwoWindowsRing 0 h₁ n' h₂ (swapCopies Y)) *ᵥ (φ ∘ ec.symm)) = _
    rw [onPairs_mulVec, star_dotProduct_comp_equiv, embedTwoWindowsRing_swapCopies, Twowindows.twoCopyEval_twoWindowsVectorMarginal]

end UniqueGroundState1DSpectralGap
