-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import UniqueGroundState1DSpectralGap.Joining.JoinRing
public import UniqueGroundState1DSpectralGap.Proofs.Sec7_ThresholdLowerBridge

@[expose] public section

namespace UniqueGroundState1DSpectralGap

open scoped BigOperators Matrix ComplexOrder Kronecker
open Filter Topology

/-! # Swapping the right half of a long window -/

namespace Farcut

open Joinring

section Swap
variable {d : ℕ} {U V : Type*}

/-- The exchange of the two copies at the sites with the property `P`. -/
def swapFun (P : V → Prop) [DecidablePred P] : V ⊕ V → V ⊕ V :=
  Sum.elim (fun s => if P s then Sum.inr s else Sum.inl s) (fun s => if P s then Sum.inl s else Sum.inr s)

theorem swapFun_involutive (P : V → Prop) [DecidablePred P] : Function.Involutive (swapFun P) := by
  rintro (s | s) <;> by_cases h : P s <;> simp [swapFun, h]

/-- The exchange of the two copies at the sites with the property `P`, as a permutation. -/
def swapOn (P : V → Prop) [DecidablePred P] : Equiv.Perm (V ⊕ V) :=
  (swapFun_involutive P).toPerm

theorem swapOn_inl (P : V → Prop) [DecidablePred P] (s : V) :
    swapOn P (Sum.inl s) = if P s then Sum.inr s else Sum.inl s := rfl

theorem swapOn_inr (P : V → Prop) [DecidablePred P] (s : V) :
    swapOn P (Sum.inr s) = if P s then Sum.inl s else Sum.inr s := rfl

variable [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]

/-- A permutation of the sites of two copies as a matrix on pairs of configurations. -/
def pairPerm (d : ℕ) (π : Equiv.Perm (V ⊕ V)) :
    Matrix ((V → Fin d) × (V → Fin d)) ((V → Fin d) × (V → Fin d)) ℂ :=
  (sitePerm d π).submatrix (Equiv.sumArrowEquivProdArrow V V (Fin d)).symm (Equiv.sumArrowEquivProdArrow V V (Fin d)).symm

theorem pairPerm_conj (π : Equiv.Perm (V ⊕ V)) (f : U → V ⊕ V) (A : Matrix (U → Fin d) (U → Fin d) ℂ) :
    pairPerm d π * pairOp f A * (pairPerm d π)ᴴ = pairOp (π ∘ f) A := by
  unfold pairPerm pairOp
  rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, sitePerm_conj]

omit [Fintype V] in
theorem swapOn_comp_iff (P : V → Prop) [DecidablePred P] (σ τ : (V → Fin d) × (V → Fin d)) :
    Sum.elim σ.1 σ.2 ∘ swapOn P = Sum.elim τ.1 τ.2 ↔
      ∀ s, (if P s then σ.2 s else σ.1 s) = τ.1 s ∧ (if P s then σ.1 s else σ.2 s) = τ.2 s := by
  constructor
  · intro h s
    have h1 := congrFun h (Sum.inl s)
    have h2 := congrFun h (Sum.inr s)
    rw [Function.comp_apply, swapOn_inl] at h1
    rw [Function.comp_apply, swapOn_inr] at h2
    by_cases hs : P s
    · simp only [hs, if_true, Sum.elim_inl, Sum.elim_inr] at h1 h2 ⊢
      exact ⟨h1, h2⟩
    · simp only [hs, if_false, Sum.elim_inl, Sum.elim_inr] at h1 h2 ⊢
      exact ⟨h1, h2⟩
  · intro h
    funext v
    rcases v with s | s
    · have h1 := (h s).1
      rw [Function.comp_apply, swapOn_inl]
      by_cases hs : P s
      · simpa only [hs, if_true, Sum.elim_inl, Sum.elim_inr] using h1
      · simpa only [hs, if_false, Sum.elim_inl, Sum.elim_inr] using h1
    · have h1 := (h s).2
      rw [Function.comp_apply, swapOn_inr]
      by_cases hs : P s
      · simpa only [hs, if_true, Sum.elim_inl, Sum.elim_inr] using h1
      · simpa only [hs, if_false, Sum.elim_inl, Sum.elim_inr] using h1

/-- The entries of the exchange, for any description `Q` of the condition. -/
theorem pairPerm_swapOn_apply (P : V → Prop) [DecidablePred P] (σ τ : (V → Fin d) × (V → Fin d)) {Q : Prop} [Decidable Q]
    (hQ : Q ↔ ∀ s, (if P s then σ.2 s else σ.1 s) = τ.1 s ∧ (if P s then σ.1 s else σ.2 s) = τ.2 s) :
    pairPerm d (swapOn P) σ τ = if Q then 1 else 0 := by
  change (if Sum.elim σ.1 σ.2 ∘ swapOn P = Sum.elim τ.1 τ.2 then (1 : ℂ) else 0) = _
  exact if_congr ((swapOn_comp_iff P σ τ).trans hQ.symm) rfl rfl

theorem pairPerm_mul_conjTranspose (π : Equiv.Perm (V ⊕ V)) : pairPerm d π * (pairPerm d π)ᴴ = 1 := by
  unfold pairPerm
  rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, sitePerm_mul_conjTranspose,
    Matrix.submatrix_one_equiv]

theorem pairPerm_conjTranspose {π : Equiv.Perm (V ⊕ V)} (hπ : Function.Involutive π) :
    (pairPerm d π)ᴴ = pairPerm d π := by
  unfold pairPerm
  rw [Matrix.conjTranspose_submatrix]
  congr 1
  ext σ τ
  rw [Matrix.conjTranspose_apply]
  have key : ∀ α β : V ⊕ V → Fin d, α ∘ π = β → β ∘ π = α := by
    rintro α _ rfl
    funext v
    simp [hπ v]
  unfold sitePerm
  by_cases h : σ ∘ π = τ
  · rw [if_pos h, if_pos (key _ _ h), star_one]
  · rw [if_neg h, if_neg fun h' => h (key _ _ h'), star_zero]

theorem pairOp_isHermitian (f : U → V ⊕ V) {A : Matrix (U → Fin d) (U → Fin d) ℂ} (hA : A.IsHermitian) :
    (pairOp f A).IsHermitian := by
  unfold pairOp Matrix.IsHermitian
  rw [Matrix.conjTranspose_submatrix, siteOp_conjTranspose, hA.eq]

theorem vecNorm_pairOp_mulVec_le {f : U → V ⊕ V} (hf : Function.Injective f) (A : Matrix (U → Fin d) (U → Fin d) ℂ)
    (v : (V → Fin d) × (V → Fin d) → ℂ) : vecNorm (pairOp f A *ᵥ v) ≤ entrySum A * vecNorm v := by
  classical
  have hnorm : ∀ w : (V → Fin d) × (V → Fin d) → ℂ,
      vecNorm (w ∘ Equiv.sumArrowEquivProdArrow V V (Fin d)) = vecNorm w := by
    intro w
    refine (pow_left_inj₀ (Joinring.vecNorm_nonneg _) (Joinring.vecNorm_nonneg _) two_ne_zero).mp ?_
    rw [Joinring.vecNorm_sq_eq_sum, Joinring.vecNorm_sq_eq_sum]
    exact Equiv.sum_comp (Equiv.sumArrowEquivProdArrow V V (Fin d)) fun i => ‖w i‖ ^ 2
  have h := vecNorm_siteOp_mulVec_le hf A (vecNorm_mulVec_le_entrySum A)
    (v ∘ Equiv.sumArrowEquivProdArrow V V (Fin d))
  rw [hnorm] at h
  refine le_of_eq_of_le ?_ h
  rw [← hnorm]
  congr 1
  unfold pairOp
  rw [Matrix.submatrix_mulVec_equiv]
  funext x
  simp

end Swap

/-! ### The two exchanges as permutations of sites -/

theorem rightSwap_eq (d K : ℕ) :
    localSwapRightHalf d K = pairPerm d (swapOn fun s : Fin (2 * K + 1) => K ≤ s.val) := by
  ext σ τ
  refine (pairPerm_swapOn_apply _ σ τ ?_).symm
  unfold localSwapRightConfig
  rw [Prod.ext_iff, funext_iff, funext_iff, ← forall_and]
  refine forall_congr' fun s => ?_
  by_cases hs : s.val < K
  · simp [hs, not_le.mpr hs]
  · simp [hs, not_lt.mp hs]

theorem joinX_swap_eq (spec : SpinChainSpec) (K : ℕ) :
    joinX spec K (localSwapRightHalf spec.d K) =
      pairPerm spec.d (swapOn fun s : Fin (2 * (K + spec.r) + 1) =>
        K + spec.r ≤ s.val ∧ s.val < spec.r + (2 * K + 1)) := by
  ext σ τ
  unfold joinX embedTwoCopySub localSwapRightHalf localSwapRightConfig
  by_cases hout : ∀ s : Fin (2 * (K + spec.r) + 1), (s.val < spec.r ∨ spec.r + (2 * K + 1) ≤ s.val) →
      σ.1 s = τ.1 s ∧ σ.2 s = τ.2 s
  · rw [if_pos hout]
    refine (pairPerm_swapOn_apply _ σ τ ?_).symm
    rw [Prod.ext_iff, funext_iff, funext_iff, ← forall_and]
    constructor
    · intro h s
      by_cases hs : s.val < spec.r ∨ spec.r + (2 * K + 1) ≤ s.val
      · have hn : ¬ (K + spec.r ≤ s.val ∧ s.val < spec.r + (2 * K + 1)) := by omega
        simpa only [hn, if_false] using hout s hs
      · have h1 := h ⟨s.val - spec.r, by omega⟩
        have hval : (⟨spec.r + (s.val - spec.r), by omega⟩ : Fin (2 * (K + spec.r) + 1)) = s :=
          Fin.ext (by dsimp only; omega)
        dsimp only at h1
        simp only [hval] at h1
        by_cases hc : s.val - spec.r < K
        · have hn : ¬ (K + spec.r ≤ s.val ∧ s.val < spec.r + (2 * K + 1)) := by omega
          simpa only [hc, hn, if_true, if_false] using h1
        · have hn : K + spec.r ≤ s.val ∧ s.val < spec.r + (2 * K + 1) := by omega
          simpa only [hc, hn, and_self, if_true, if_false] using h1
    · intro h j
      have hj := j.isLt
      have h1 := h ⟨spec.r + j.val, by omega⟩
      dsimp only at h1 ⊢
      by_cases hc : j.val < K
      · have hn : ¬ (K + spec.r ≤ spec.r + j.val ∧ spec.r + j.val < spec.r + (2 * K + 1)) := by omega
        simpa only [hc, hn, if_true, if_false] using h1
      · have hn : K + spec.r ≤ spec.r + j.val ∧ spec.r + j.val < spec.r + (2 * K + 1) := by omega
        simpa only [hc, hn, and_self, if_true, if_false] using h1
  · rw [if_neg hout]
    refine ((pairPerm_swapOn_apply (Q := False) _ σ τ ?_).trans (if_neg id)).symm
    refine ⟨False.elim, fun h => hout fun s hs => ?_⟩
    have hn : ¬ (K + spec.r ≤ s.val ∧ s.val < spec.r + (2 * K + 1)) := by omega
    simpa only [hn, if_false] using h s

/-! ### The operator at the far end -/

variable (spec : SpinChainSpec) (K : ℕ)

/-- The exchange on the sites `0, …, K`. -/
def nearSwap : Equiv.Perm (Fin (2 * (K + spec.r) + 1) ⊕ Fin (2 * (K + spec.r) + 1)) :=
  swapOn fun s => K + spec.r ≤ s.val ∧ s.val < spec.r + (2 * K + 1)

/-- The change of the interaction terms that start at the offset `t` in one of the two copies. -/
noncomputable def farTerm (t : Fin (2 * K + spec.r)) : TwoCopyObs spec.d (2 * (K + spec.r) + 1) :=
  (pairOp (nearSwap spec K ∘ locMap (Sum.inl t)) spec.p + pairOp (nearSwap spec K ∘ locMap (Sum.inr t)) spec.p) -
    (pairOp (locMap (Sum.inl t)) spec.p + pairOp (locMap (Sum.inr t)) spec.p)

/-- The operator at the far end: the sum of the terms that reach beyond the site `K`. -/
noncomputable def farCut : TwoCopyObs spec.d (2 * (K + spec.r) + 1) :=
  ∑ t ∈ Finset.univ.filter (fun t : Fin (2 * K + spec.r) => 2 * K + 1 ≤ t.val), farTerm spec K t

/-- The exchange on all sites from the middle on. -/
def fullSwap : Equiv.Perm (Fin (2 * (K + spec.r) + 1) ⊕ Fin (2 * (K + spec.r) + 1)) :=
  swapOn fun s => K + spec.r ≤ s.val

variable {spec K}

theorem nearSwap_comp_locMap {t : Fin (2 * K + spec.r)} (ht : ¬ 2 * K + 1 ≤ t.val) :
    nearSwap spec K ∘ locMap (Sum.inl t) = fullSwap spec K ∘ locMap (Sum.inl t) ∧
      nearSwap spec K ∘ locMap (Sum.inr t) = fullSwap spec K ∘ locMap (Sum.inr t) := by
  have key : ∀ i : Fin spec.r, (K + spec.r ≤ t.val + 1 + i.val ∧ t.val + 1 + i.val < spec.r + (2 * K + 1)) ↔
      K + spec.r ≤ t.val + 1 + i.val := fun i => by have := i.isLt; omega
  constructor <;> funext i
  · simp only [Function.comp_apply, locMap, nearSwap, fullSwap, swapOn_inl, shift, key i]
  · simp only [Function.comp_apply, locMap, nearSwap, fullSwap, swapOn_inr, shift, key i]

theorem fullSwap_comp_locMap (hK : spec.r ≤ K) {t : Fin (2 * K + spec.r)} (ht : 2 * K + 1 ≤ t.val) :
    fullSwap spec K ∘ locMap (Sum.inl t) = locMap (Sum.inr t) ∧
      fullSwap spec K ∘ locMap (Sum.inr t) = locMap (Sum.inl t) := by
  have key : ∀ i : Fin spec.r, K + spec.r ≤ t.val + 1 + i.val := fun i => by omega
  constructor <;> funext i
  · simp only [Function.comp_apply, locMap, fullSwap, swapOn_inl, shift, key i, if_true]
  · simp only [Function.comp_apply, locMap, fullSwap, swapOn_inr, shift, key i, if_true]

theorem conj_localSumHam (π : Equiv.Perm (Fin (2 * (K + spec.r) + 1) ⊕ Fin (2 * (K + spec.r) + 1))) :
    pairPerm spec.d π * localSumHam spec.d spec.r K spec.p * (pairPerm spec.d π)ᴴ =
      ∑ t : Fin (2 * K + spec.r),
        (pairOp (π ∘ locMap (Sum.inl t)) spec.p + pairOp (π ∘ locMap (Sum.inr t)) spec.p) := by
  rw [localSumHam_eq, Matrix.mul_sum, Matrix.sum_mul, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
  simp only [pairPerm_conj]

/-- The two exchanges change the local Hamiltonian in the same way, except at the far end. -/
theorem conj_sub_conj (hK : spec.r ≤ K) :
    pairPerm spec.d (nearSwap spec K) * localSumHam spec.d spec.r K spec.p * (pairPerm spec.d (nearSwap spec K))ᴴ -
        pairPerm spec.d (fullSwap spec K) * localSumHam spec.d spec.r K spec.p * (pairPerm spec.d (fullSwap spec K))ᴴ =
      farCut spec K := by
  rw [conj_localSumHam, conj_localSumHam, ← Finset.sum_sub_distrib, farCut, Finset.sum_filter]
  refine Finset.sum_congr rfl fun t _ => ?_
  by_cases ht : 2 * K + 1 ≤ t.val
  · rw [if_pos ht, (fullSwap_comp_locMap hK ht).1, (fullSwap_comp_locMap hK ht).2, farTerm,
      add_comm (pairOp (locMap (Sum.inr t)) spec.p)]
  · rw [if_neg ht, (nearSwap_comp_locMap ht).1, (nearSwap_comp_locMap ht).2, sub_self]

theorem farCut_isHermitian : (farCut spec K).IsHermitian := by
  unfold farCut
  rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  exact (((pairOp_isHermitian _ spec.hp_herm).add (pairOp_isHermitian _ spec.hp_herm)).sub
    ((pairOp_isHermitian _ spec.hp_herm).add (pairOp_isHermitian _ spec.hp_herm))).eq

theorem conj_farCut :
    pairPerm spec.d (nearSwap spec K) * farCut spec K * (pairPerm spec.d (nearSwap spec K))ᴴ = -farCut spec K := by
  have hinv : ∀ f : Fin spec.r → Fin (2 * (K + spec.r) + 1) ⊕ Fin (2 * (K + spec.r) + 1),
      nearSwap spec K ∘ nearSwap spec K ∘ f = f := fun f => funext fun i => swapFun_involutive _ _
  unfold farCut
  rw [Matrix.mul_sum, Matrix.sum_mul, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  unfold farTerm
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_add, Matrix.add_mul]
  simp only [pairPerm_conj, hinv]
  abel

theorem locMap_injective (s : Fin (2 * K + spec.r) ⊕ Fin (2 * K + spec.r)) :
    Function.Injective (locMap (r := spec.r) (k := K) s) := by
  rcases s with t | t
  · exact Sum.inl_injective.comp (shift_injective _ _)
  · exact Sum.inr_injective.comp (shift_injective _ _)

theorem vecNorm_add_le {ι : Type*} [Fintype ι] (v w : ι → ℂ) : vecNorm (v + w) ≤ vecNorm v + vecNorm w :=
  norm_add_le (WithLp.toLp 2 v : EuclideanSpace ℂ ι) (WithLp.toLp 2 w)

theorem vecNorm_sub_le {ι : Type*} [Fintype ι] (v w : ι → ℂ) : vecNorm (v - w) ≤ vecNorm v + vecNorm w :=
  norm_sub_le (WithLp.toLp 2 v : EuclideanSpace ℂ ι) (WithLp.toLp 2 w)

theorem vecNorm_farTerm_le (t : Fin (2 * K + spec.r)) (v : _ → ℂ) :
    vecNorm (farTerm spec K t *ᵥ v) ≤ 4 * entrySum spec.p * vecNorm v := by
  have hloc : ∀ s, vecNorm (pairOp (locMap (r := spec.r) (k := K) s) spec.p *ᵥ v) ≤ entrySum spec.p * vecNorm v :=
    fun s => vecNorm_pairOp_mulVec_le (locMap_injective s) _ _
  have hnear : ∀ s, vecNorm (pairOp (nearSwap spec K ∘ locMap (r := spec.r) (k := K) s) spec.p *ᵥ v) ≤
      entrySum spec.p * vecNorm v :=
    fun s => vecNorm_pairOp_mulVec_le ((nearSwap spec K).injective.comp (locMap_injective s)) _ _
  unfold farTerm
  rw [Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.add_mulVec]
  have h1 := vecNorm_sub_le (pairOp (nearSwap spec K ∘ locMap (Sum.inl t)) spec.p *ᵥ v +
    pairOp (nearSwap spec K ∘ locMap (Sum.inr t)) spec.p *ᵥ v)
    (pairOp (locMap (Sum.inl t)) spec.p *ᵥ v + pairOp (locMap (Sum.inr t)) spec.p *ᵥ v)
  have h2 := vecNorm_add_le (pairOp (nearSwap spec K ∘ locMap (Sum.inl t)) spec.p *ᵥ v)
    (pairOp (nearSwap spec K ∘ locMap (Sum.inr t)) spec.p *ᵥ v)
  have h3 := vecNorm_add_le (pairOp (locMap (Sum.inl t)) spec.p *ᵥ v) (pairOp (locMap (Sum.inr t)) spec.p *ᵥ v)
  linarith [hloc (Sum.inl t), hloc (Sum.inr t), hnear (Sum.inl t), hnear (Sum.inr t)]

theorem entrySum_nonneg {ι κ : Type*} [Fintype ι] [Fintype κ] (A : Matrix ι κ ℂ) : 0 ≤ entrySum A :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _

theorem vecNorm_farCut_le (v : _ → ℂ) :
    vecNorm (farCut spec K *ᵥ v) ≤ spec.r * (4 * entrySum spec.p) * vecNorm v := by
  unfold farCut
  rw [Matrix.sum_mulVec]
  have h0 : vecNorm (0 : (Fin (2 * (K + spec.r) + 1) → Fin spec.d) × (Fin (2 * (K + spec.r) + 1) → Fin spec.d) → ℂ) = 0 :=
    norm_zero (E := EuclideanSpace ℂ _)
  refine (Finset.le_sum_of_subadditive vecNorm h0.le vecNorm_add_le _ _).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ _ fun t _ => vecNorm_farTerm_le t v).trans ?_
  rw [nsmul_eq_mul, mul_assoc (spec.r : ℝ)]
  refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (mul_nonneg (by norm_num) (entrySum_nonneg _)) (Joinring.vecNorm_nonneg v))
  have hcard : (Finset.univ.filter fun t : Fin (2 * K + spec.r) => 2 * K + 1 ≤ t.val).card ≤ (Finset.range spec.r).card := by
    refine Finset.card_le_card_of_injOn (fun t => t.val - (2 * K + 1)) ?_ ?_
    · intro t ht
      have h1 := (Finset.mem_filter.mp ht).2
      have h2 := t.isLt
      exact Finset.mem_coe.mpr (Finset.mem_range.mpr (by dsimp only; omega))
    · intro s hs t ht hst
      have h1 := (Finset.mem_filter.mp hs).2
      have h2 := (Finset.mem_filter.mp ht).2
      dsimp only at hst
      exact Fin.ext (by omega)
  rw [Finset.card_range] at hcard
  exact_mod_cast hcard

/-- The position of a site in its copy. -/
def pos {n : ℕ} : Fin n ⊕ Fin n → ℕ := Sum.elim Fin.val Fin.val

theorem pos_nearSwap (v : Fin (2 * (K + spec.r) + 1) ⊕ Fin (2 * (K + spec.r) + 1)) : pos (nearSwap spec K v) = pos v := by
  rcases v with s | s
  · unfold nearSwap
    rw [swapOn_inl]
    split_ifs <;> rfl
  · unfold nearSwap
    rw [swapOn_inr]
    split_ifs <;> rfl

theorem farCut_comm {L j : ℕ} (hj : L + j = K + spec.r) (hL : L + spec.r ≤ K) (Y : TwoCopyObs spec.d (2 * L + 1)) :
    farCut spec K * embedTwoCopySub j (by omega) Y = embedTwoCopySub j (by omega) Y * farCut spec K := by
  rw [embedTwoCopySub_eq]
  unfold win farCut
  rw [Matrix.sum_mul, Matrix.mul_sum]
  refine Finset.sum_congr rfl fun t ht => ?_
  have ht := (Finset.mem_filter.mp ht).2
  have hwin : ∀ v, pos (pairWin j (by omega : j + (2 * L + 1) ≤ 2 * (K + spec.r) + 1) j (by omega) v) ≤ 2 * K := by
    rintro (v | v) <;> · have := v.isLt; simp only [pairWin, Sum.map_inl, Sum.map_inr, pos, Sum.elim_inl, Sum.elim_inr, shift]; omega
  have hloc : ∀ i, 2 * K < pos (locMap (r := spec.r) (k := K) (Sum.inl t) i) ∧
      2 * K < pos (locMap (r := spec.r) (k := K) (Sum.inr t) i) := by
    intro i
    simp only [locMap, pos, Sum.elim_inl, Sum.elim_inr, shift]
    omega
  have hdisj : ∀ f : Fin spec.r → Fin (2 * (K + spec.r) + 1) ⊕ Fin (2 * (K + spec.r) + 1), (∀ i, 2 * K < pos (f i)) →
      Disjoint (Set.range f) (Set.range (pairWin j (by omega : j + (2 * L + 1) ≤ 2 * (K + spec.r) + 1) j (by omega))) := by
    intro f hf
    rw [Set.disjoint_left]
    rintro _ ⟨i, rfl⟩ ⟨v, hv⟩
    have h1 := hf i
    have h2 := hwin v
    rw [hv] at h2
    omega
  unfold farTerm
  rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.add_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_add,
    pairOp_comm (hdisj _ fun i => (hloc i).1), pairOp_comm (hdisj _ fun i => (hloc i).2),
    pairOp_comm (hdisj (nearSwap spec K ∘ locMap (Sum.inl t)) fun i => by
      rw [Function.comp_apply, pos_nearSwap]; exact (hloc i).1),
    pairOp_comm (hdisj (nearSwap spec K ∘ locMap (Sum.inr t)) fun i => by
      rw [Function.comp_apply, pos_nearSwap]; exact (hloc i).2)]

end Farcut

open Farcut in
/-- Let `S` exchange the two copies on the sites `0, …, K`. The residual of `S` lives at the far end of these sites: there is a
Hermitian operator `T` at the sites near `K` with `[H₁ + H₂, S] + D S = - T S`. Its norm does not depend on `K`. -/
theorem exists_farCut (spec : SpinChainSpec) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ K : ℕ, spec.r ≤ K →
      ∃ T : TwoCopyObs spec.d (2 * (K + spec.r) + 1),
        T.IsHermitian ∧
        (∀ v, vecNorm (T *ᵥ v) ≤ C * vecNorm v) ∧
        joinZ spec K (localSwapRightHalf spec.d K) = -(T * joinX spec K (localSwapRightHalf spec.d K)) ∧
        joinX spec K (localSwapRightHalf spec.d K) * T * joinX spec K (localSwapRightHalf spec.d K) = -T ∧
        ∀ (L j : ℕ) (hj : L + j = K + spec.r) (Y : TwoCopyObs spec.d (2 * L + 1)), L + spec.r ≤ K →
          T * embedTwoCopySub j (by omega) Y = embedTwoCopySub j (by omega) Y * T := by
  refine ⟨spec.r * (4 * entrySum spec.p),
    mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (by norm_num) (Farcut.entrySum_nonneg _)), fun K hK => ?_⟩
  have hS : joinX spec K (localSwapRightHalf spec.d K) = pairPerm spec.d (nearSwap spec K) := joinX_swap_eq spec K
  have hSH : (pairPerm spec.d (nearSwap spec K))ᴴ = pairPerm spec.d (nearSwap spec K) :=
    pairPerm_conjTranspose (swapFun_involutive _)
  have hSS : pairPerm spec.d (nearSwap spec K) * pairPerm spec.d (nearSwap spec K) = 1 := by
    have h := pairPerm_mul_conjTranspose (d := spec.d) (nearSwap spec K)
    rwa [hSH] at h
  have hF : localSwapRightHalf spec.d (K + spec.r) = pairPerm spec.d (fullSwap spec K) := rightSwap_eq _ _
  have hFH : (pairPerm spec.d (fullSwap spec K))ᴴ = pairPerm spec.d (fullSwap spec K) :=
    pairPerm_conjTranspose (swapFun_involutive _)
  have hFF : pairPerm spec.d (fullSwap spec K) * pairPerm spec.d (fullSwap spec K) = 1 := by
    have h := pairPerm_mul_conjTranspose (d := spec.d) (fullSwap spec K)
    rwa [hFH] at h
  refine ⟨farCut spec K, farCut_isHermitian, vecNorm_farCut_le, ?_, ?_, fun L j hj Y hL => farCut_comm hj hL Y⟩
  · have hHD : localSumHam spec.d spec.r K spec.p + localCrossDiff spec.d spec.r K spec.hr spec.p =
        pairPerm spec.d (fullSwap spec K) * localSumHam spec.d spec.r K spec.p * pairPerm spec.d (fullSwap spec K) := by
      have h := localSwapRightHalf_conj_sumHam_add_crossDiff (k := K) spec.hr spec.p
      rw [hF] at h
      conv_rhs => rw [← h]
      simp only [Matrix.mul_assoc, hFF, Matrix.mul_one]
      rw [← Matrix.mul_assoc, hFF, Matrix.one_mul]
    have hT := conj_sub_conj (spec := spec) hK
    rw [hSH, hFH, ← hHD] at hT
    unfold joinZ
    rw [hS, ← hT, Matrix.sub_mul, Matrix.mul_assoc _ (pairPerm spec.d (nearSwap spec K)) (pairPerm spec.d (nearSwap spec K)),
      hSS, Matrix.mul_one, Matrix.add_mul]
    abel
  · have h := conj_farCut (spec := spec) (K := K)
    rw [hSH] at h
    rw [hS, h]

end UniqueGroundState1DSpectralGap
