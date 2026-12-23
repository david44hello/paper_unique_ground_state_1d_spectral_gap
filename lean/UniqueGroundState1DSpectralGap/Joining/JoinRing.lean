-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import UniqueGroundState1DSpectralGap.Joining.SiteMap

@[expose] public section

namespace UniqueGroundState1DSpectralGap

open scoped BigOperators Matrix ComplexOrder Kronecker
open Filter Topology

/-! # The Hamiltonian of the joined ring -/

namespace Joinring

/-! ### Operators on pairs of configurations -/

section Pairs
variable {d : ℕ} {U V V' W W' : Type*}

/-- `siteOp` on the sites of two systems, written on pairs of configurations. -/
noncomputable def pairOp (f : U → V ⊕ V') (A : Matrix (U → Fin d) (U → Fin d) ℂ) :
    Matrix ((V → Fin d) × (V' → Fin d)) ((V → Fin d) × (V' → Fin d)) ℂ :=
  (siteOp f A).submatrix (Equiv.sumArrowEquivProdArrow V V' (Fin d)).symm (Equiv.sumArrowEquivProdArrow V V' (Fin d)).symm

/-- A matrix on pairs of configurations as a matrix on the configurations of all sites. -/
def flat (Y : Matrix ((V → Fin d) × (V' → Fin d)) ((V → Fin d) × (V' → Fin d)) ℂ) :
    Matrix (V ⊕ V' → Fin d) (V ⊕ V' → Fin d) ℂ :=
  Y.submatrix (Equiv.sumArrowEquivProdArrow V V' (Fin d)) (Equiv.sumArrowEquivProdArrow V V' (Fin d))

/-- A matrix on pairs of configurations, placed along a map of sites. -/
noncomputable def win (w : V ⊕ V' → W ⊕ W') (Y : Matrix ((V → Fin d) × (V' → Fin d)) ((V → Fin d) × (V' → Fin d)) ℂ) :
    Matrix ((W → Fin d) × (W' → Fin d)) ((W → Fin d) × (W' → Fin d)) ℂ :=
  pairOp w (flat Y)

theorem pairOp_apply (f : U → V ⊕ V') (A : Matrix (U → Fin d) (U → Fin d) ℂ) (σ τ : (V → Fin d) × (V' → Fin d)) :
    pairOp f A σ τ = siteOp f A (Sum.elim σ.1 σ.2) (Sum.elim τ.1 τ.2) := rfl

theorem flat_pairOp (f : U → V ⊕ V') (A : Matrix (U → Fin d) (U → Fin d) ℂ) : flat (pairOp f A) = siteOp f A := by
  unfold flat pairOp
  rw [Matrix.submatrix_submatrix]
  simp

theorem win_pairOp {w : V ⊕ V' → W ⊕ W'} (hw : Function.Injective w) (f : U → V ⊕ V')
    (A : Matrix (U → Fin d) (U → Fin d) ℂ) : win w (pairOp f A) = pairOp (w ∘ f) A := by
  unfold win
  rw [flat_pairOp]
  unfold pairOp
  rw [siteOp_comp f hw]

theorem win_add (w : V ⊕ V' → W ⊕ W') (Y Z : Matrix ((V → Fin d) × (V' → Fin d)) ((V → Fin d) × (V' → Fin d)) ℂ) :
    win w (Y + Z) = win w Y + win w Z :=
  congrArg (fun M => Matrix.submatrix M _ _) (siteOp_add w (flat Y) (flat Z))

theorem win_sub (w : V ⊕ V' → W ⊕ W') (Y Z : Matrix ((V → Fin d) × (V' → Fin d)) ((V → Fin d) × (V' → Fin d)) ℂ) :
    win w (Y - Z) = win w Y - win w Z :=
  congrArg (fun M => Matrix.submatrix M _ _) (siteOp_sub w (flat Y) (flat Z))

theorem win_sum {ι : Type*} (s : Finset ι) (w : V ⊕ V' → W ⊕ W')
    (Y : ι → Matrix ((V → Fin d) × (V' → Fin d)) ((V → Fin d) × (V' → Fin d)) ℂ) :
    win w (∑ i ∈ s, Y i) = ∑ i ∈ s, win w (Y i) := by
  classical
  have h0 : win w (0 : Matrix ((V → Fin d) × (V' → Fin d)) ((V → Fin d) × (V' → Fin d)) ℂ) = 0 := by
    simpa using win_sub w (0 : Matrix ((V → Fin d) × (V' → Fin d)) ((V → Fin d) × (V' → Fin d)) ℂ) 0
  induction s using Finset.induction_on with
  | empty => simpa using h0
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, win_add, ih]

variable [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V] [Fintype V'] [DecidableEq V']
  [Fintype W] [DecidableEq W] [Fintype W'] [DecidableEq W']

theorem win_mul {w : V ⊕ V' → W ⊕ W'} (hw : Function.Injective w)
    (Y Z : Matrix ((V → Fin d) × (V' → Fin d)) ((V → Fin d) × (V' → Fin d)) ℂ) :
    win w (Y * Z) = win w Y * win w Z := by
  unfold win pairOp
  rw [Matrix.submatrix_mul_equiv, ← siteOp_mul hw]
  unfold flat
  rw [Matrix.submatrix_mul_equiv]

theorem pairOp_comm {U' : Type*} [Fintype U'] [DecidableEq U'] {f : U → V ⊕ V'} {g : U' → V ⊕ V'}
    (hdisj : Disjoint (Set.range f) (Set.range g)) (A : Matrix (U → Fin d) (U → Fin d) ℂ)
    (B : Matrix (U' → Fin d) (U' → Fin d) ℂ) : pairOp f A * pairOp g B = pairOp g B * pairOp f A := by
  unfold pairOp
  rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, siteOp_comm_of_disjoint hdisj]

omit [Fintype U] [DecidableEq U] in
theorem pairOp_inl (f : U → V) (A : Matrix (U → Fin d) (U → Fin d) ℂ) (σ τ : (V → Fin d) × (V' → Fin d)) :
    pairOp (Sum.inl ∘ f) A σ τ = siteOp f A σ.1 τ.1 * (1 : Matrix (V' → Fin d) (V' → Fin d) ℂ) σ.2 τ.2 := by
  rw [pairOp_apply, ← siteOp_comp f Sum.inl_injective, Matrix.one_apply]
  by_cases h : σ.2 = τ.2
  · rw [siteOp_pos, ite_eq_left h, mul_one]
    · rfl
    · rintro (v | v) hv
      · exact absurd ⟨v, rfl⟩ hv
      · exact congrFun h v
  · rw [siteOp_neg, ite_eq_right h, mul_zero]
    intro h'
    exact h (funext fun v => h' (Sum.inr v) (by simp))

omit [Fintype U] [DecidableEq U] in
theorem pairOp_inr (f : U → V') (A : Matrix (U → Fin d) (U → Fin d) ℂ) (σ τ : (V → Fin d) × (V' → Fin d)) :
    pairOp (Sum.inr ∘ f) A σ τ = (1 : Matrix (V → Fin d) (V → Fin d) ℂ) σ.1 τ.1 * siteOp f A σ.2 τ.2 := by
  rw [pairOp_apply, ← siteOp_comp f Sum.inr_injective, Matrix.one_apply]
  by_cases h : σ.1 = τ.1
  · rw [siteOp_pos, ite_eq_left h, one_mul]
    · rfl
    · rintro (v | v) hv
      · exact congrFun h v
      · exact absurd ⟨v, rfl⟩ hv
  · rw [siteOp_neg, ite_eq_right h, zero_mul]
    intro h'
    exact h (funext fun v => h' (Sum.inl v) (by simp))

omit [DecidableEq W] [DecidableEq W'] [Fintype W] [Fintype W'] in
/-- In the commutator of a sum of placed terms with a placed operator only those terms remain that meet its sites. -/
theorem commutator_sum {S T : Type*} [Fintype S] [Fintype T] (h : T → U → V ⊕ V')
    (a : T → Matrix (U → Fin d) (U → Fin d) ℂ) (e : S → T) (he : Function.Injective e) (l : S → U → V ⊕ V')
    (P : Matrix (U → Fin d) (U → Fin d) ℂ) (hl : ∀ s, h (e s) = l s) (ha : ∀ s, a (e s) = P)
    {M : Type*} [Fintype M] [DecidableEq M] (m : M → V ⊕ V') (B : Matrix (M → Fin d) (M → Fin d) ℂ)
    (hdisj : ∀ t, t ∉ Set.range e → Disjoint (Set.range (h t)) (Set.range m)) :
    (∑ t, pairOp (h t) (a t)) * pairOp m B - pairOp m B * ∑ t, pairOp (h t) (a t) =
      (∑ s, pairOp (l s) P) * pairOp m B - pairOp m B * ∑ s, pairOp (l s) P := by
  rw [Matrix.sum_mul, Matrix.mul_sum, ← Finset.sum_sub_distrib, Matrix.sum_mul, Matrix.mul_sum,
    ← Finset.sum_sub_distrib]
  symm
  refine Fintype.sum_of_injective e he _ _ ?_ ?_
  · intro t ht
    rw [pairOp_comm (hdisj t ht), sub_self]
  · intro s
    rw [hl, ha]

end Pairs

/-! ### Bridges to the operators on windows and rings -/

theorem ite_eq_siteOp {d : ℕ} {U V : Type*} {f : U → V} {A : Matrix (U → Fin d) (U → Fin d) ℂ} {σ τ : V → Fin d}
    {P : Prop} [Decidable P] {a : ℂ} (hP : P ↔ ∀ v, v ∉ Set.range f → σ v = τ v) (ha : a = A (σ ∘ f) (τ ∘ f)) :
    (if P then a else 0) = siteOp f A σ τ := by
  by_cases h : P
  · rw [ite_eq_left h, siteOp_pos (hP.mp h), ha]
  · rw [ite_eq_right h, siteOp_neg fun h' => h (hP.mpr h')]

/-- The window of `len` sites that starts at the site `o`. -/
def shift {len N : ℕ} (o : ℕ) (h : o + len ≤ N) (j : Fin len) : Fin N := ⟨o + j.val, by omega⟩

theorem notMem_range_shift {len N : ℕ} (o : ℕ) (h : o + len ≤ N) (s : Fin N) :
    s ∉ Set.range (shift o h) ↔ (s.val < o ∨ o + len ≤ s.val) := by
  constructor
  · intro hs
    by_contra hc
    exact hs ⟨⟨s.val - o, by omega⟩, Fin.ext (show o + (s.val - o) = s.val by omega)⟩
  · rintro hs ⟨j, rfl⟩
    have hj := j.isLt
    simp only [shift] at hs
    omega

theorem shift_injective {len N : ℕ} (o : ℕ) (h : o + len ≤ N) : Function.Injective (shift o h) := by
  intro i j hij
  have := congrArg Fin.val hij
  simp only [shift] at this
  exact Fin.ext (by omega)

theorem embedSubinterval_eq {d len r : ℕ} (o : ℕ) (h : o + r ≤ len) (A : LocalObs d r) :
    embedSubinterval o h A = siteOp (shift o h) A := by
  ext σ τ
  refine ite_eq_siteOp ?_ rfl
  simp only [notMem_range_shift]

theorem embedOnRing_eq {d r n : ℕ} (hn : 0 < n) (x : Fin n) (A : LocalObs d r) :
    embedOnRing hn x A = siteOp (fun i : Fin r => ringSite n hn x i.val) A := by
  ext σ τ
  refine ite_eq_siteOp ?_ rfl
  simp only [Set.mem_range, not_exists, ne_eq]

theorem tensor_one_eq {d len : ℕ} {U : Type*} (f : U → Fin len) (A : Matrix (U → Fin d) (U → Fin d) ℂ) :
    tensorTwoCopy (siteOp f A) 1 = pairOp (Sum.inl ∘ f) A := by
  ext σ τ
  rw [pairOp_inl]
  rfl

theorem one_tensor_eq {d len : ℕ} {U : Type*} (f : U → Fin len) (A : Matrix (U → Fin d) (U → Fin d) ℂ) :
    tensorTwoCopy 1 (siteOp f A) = pairOp (Sum.inr ∘ f) A := by
  ext σ τ
  rw [pairOp_inr]
  rfl

theorem kronecker_one_eq {d n n' : ℕ} {U : Type*} (f : U → Fin n) (A : Matrix (U → Fin d) (U → Fin d) ℂ) :
    siteOp f A ⊗ₖ (1 : LocalObs d n') = pairOp (Sum.inl ∘ f) A := by
  ext σ τ
  rw [pairOp_inl]
  rfl

theorem one_kronecker_eq {d n n' : ℕ} {U : Type*} (f : U → Fin n') (A : Matrix (U → Fin d) (U → Fin d) ℂ) :
    (1 : LocalObs d n) ⊗ₖ siteOp f A = pairOp (Sum.inr ∘ f) A := by
  ext σ τ
  rw [pairOp_inr]
  rfl

/-- One window in each of two systems. -/
def pairWin {len n n' : ℕ} (o₁ : ℕ) (h₁ : o₁ + len ≤ n) (o₂ : ℕ) (h₂ : o₂ + len ≤ n') :
    Fin len ⊕ Fin len → Fin n ⊕ Fin n' :=
  Sum.map (shift o₁ h₁) (shift o₂ h₂)

theorem pairWin_injective {len n n' : ℕ} (o₁ : ℕ) (h₁ : o₁ + len ≤ n) (o₂ : ℕ) (h₂ : o₂ + len ≤ n') :
    Function.Injective (pairWin o₁ h₁ o₂ h₂) :=
  (shift_injective o₁ h₁).sumMap (shift_injective o₂ h₂)

theorem embedPairWindow_eq {d len n n' : ℕ} (o₁ : ℕ) (h₁ : o₁ + len ≤ n) (o₂ : ℕ) (h₂ : o₂ + len ≤ n')
    (Y : TwoCopyObs d len) : embedPairWindow o₁ h₁ o₂ h₂ Y = win (pairWin o₁ h₁ o₂ h₂) Y := by
  ext σ τ
  refine ite_eq_siteOp ?_ rfl
  simp only [← notMem_range_shift _ h₁, ← notMem_range_shift _ h₂]
  constructor
  · rintro ⟨ha, hb⟩ (v | v) hv
    · exact ha v fun ⟨j, hj⟩ => hv ⟨Sum.inl j, congrArg Sum.inl hj⟩
    · exact hb v fun ⟨j, hj⟩ => hv ⟨Sum.inr j, congrArg Sum.inr hj⟩
  · intro h
    refine ⟨fun v hv => h (Sum.inl v) ?_, fun v hv => h (Sum.inr v) ?_⟩
    · rintro ⟨j | j, hj⟩
      · exact hv ⟨j, Sum.inl_injective hj⟩
      · exact absurd hj (by simp [pairWin])
    · rintro ⟨j | j, hj⟩
      · exact absurd hj (by simp [pairWin])
      · exact hv ⟨j, Sum.inr_injective hj⟩

theorem embedTwoCopySub_eq {d len N : ℕ} (o : ℕ) (h : o + len ≤ N) (Y : TwoCopyObs d len) :
    embedTwoCopySub o h Y = win (pairWin o h o h) Y := by
  rw [← embedPairWindow_eq]
  ext σ τ
  unfold embedTwoCopySub embedPairWindow
  refine if_congr ?_ rfl rfl
  exact ⟨fun h => ⟨fun k hk => (h k hk).1, fun k hk => (h k hk).2⟩, fun h k hk => ⟨h.1 k hk, h.2 k hk⟩⟩

theorem embedTwoWindowsRing_eq {d len N : ℕ} (o₁ : ℕ) (h₁ : o₁ + len ≤ N) (o₂ : ℕ) (h₂ : o₂ + len ≤ N)
    (Y : TwoCopyObs d len) :
    embedTwoWindowsRing o₁ h₁ o₂ h₂ Y = siteOp (Sum.elim (shift o₁ h₁) (shift o₂ h₂)) (flat Y) := by
  ext σ τ
  refine ite_eq_siteOp ?_ rfl
  simp only [← notMem_range_shift _ h₁, ← notMem_range_shift _ h₂, Set.Sum.elim_range, Set.mem_union, not_or, and_imp]

theorem onPairs_siteOp {d n n' : ℕ} {U : Type*} (q p : ℕ) (hq : q ≤ n) (hp : p ≤ n') (f : U → Fin (n + n'))
    (A : Matrix (U → Fin d) (U → Fin d) ℂ) :
    onPairs q p hq hp (siteOp f A) = pairOp ((joinSites n n' q p hq hp).symm ∘ f) A := by
  ext σ τ
  exact siteOp_comp_equiv_apply (joinSites n n' q p hq hp).symm f A (Sum.elim σ.1 σ.2) (Sum.elim τ.1 τ.2)

theorem onPairs_sum {d n n' : ℕ} {ι : Type*} (s : Finset ι) (q p : ℕ) (hq : q ≤ n) (hp : p ≤ n')
    (A : ι → LocalObs d (n + n')) : onPairs q p hq hp (∑ i ∈ s, A i) = ∑ i ∈ s, onPairs q p hq hp (A i) := by
  ext σ τ
  simp [onPairs, Matrix.sum_apply]

/-- The site `s` of the first copy (`false`) or of the second copy (`true`). -/
def onCopy {V : Type*} (b : Bool) (s : V) : V ⊕ V := if b then Sum.inr s else Sum.inl s

theorem onCopy_isRight {V : Type*} (b : Bool) (s : V) : (onCopy b s).isRight = b := by
  cases b <;> rfl

/-- The sites of the crossing term with index `j`. -/
def crossMap {r k : ℕ} (j : Fin (r - 1)) (a b : Bool) (i : Fin r) : Fin (2 * (k + r) + 1) ⊕ Fin (2 * (k + r) + 1) :=
  onCopy (if (k + r) - (r - 1) + j.val + i.val < k + r then a else b)
    ⟨(k + r) - (r - 1) + j.val + i.val, localEmbedCrossTerm_bound j i⟩

theorem crossTerm_eq {d r k : ℕ} (hr : 1 ≤ r) (j : Fin (r - 1)) (a b : Bool) (A : LocalObs d r) :
    localEmbedCrossTerm (k := k) hr j a b A = pairOp (crossMap j a b) A := by
  ext σ τ
  rw [pairOp_apply]
  refine ite_eq_siteOp ?_ ?_
  · constructor
    · intro h v hv
      have key : ∀ (c : Bool) (s : Fin (2 * (k + r) + 1)), onCopy c s ∉ Set.range (crossMap (k := k) j a b) →
          (if c then σ.2 s = τ.2 s else σ.1 s = τ.1 s) := by
        intro c s hs
        obtain ⟨h1, h2⟩ := h s
        by_cases hin : (k + r) - (r - 1) + j.val ≤ s.val ∧ s.val < (k + r) - (r - 1) + j.val + r
        · have h2 : if (if s.val < k + r then a else b) = true then σ.1 s = τ.1 s else σ.2 s = τ.2 s := h2 hin
          have hne : (if s.val < k + r then a else b) ≠ c := by
            intro hc
            refine hs ⟨⟨s.val - ((k + r) - (r - 1) + j.val), by omega⟩, ?_⟩
            have hval : (k + r) - (r - 1) + j.val + (s.val - ((k + r) - (r - 1) + j.val)) = s.val := by omega
            unfold crossMap
            simp only [hval, hc]
          generalize (if s.val < k + r then a else b) = e at h2 hne
          cases e <;> cases c <;> simp_all
        · have h1 := h1 (by omega)
          cases c
          · simpa using h1.1
          · simpa using h1.2
      rcases v with v | v
      · exact key false v hv
      · exact key true v hv
    · intro h s
      have hnot : ∀ c : Bool, ((s.val < (k + r) - (r - 1) + j.val ∨ (k + r) - (r - 1) + j.val + r ≤ s.val) ∨
          (if s.val < k + r then a else b) ≠ c) → onCopy c s ∉ Set.range (crossMap (k := k) j a b) := by
        rintro c hc ⟨i, hi⟩
        have hi' := i.isLt
        have hs : (k + r) - (r - 1) + j.val + i.val = s.val := by
          have h3 := congrArg (Sum.elim Fin.val Fin.val) hi
          unfold crossMap onCopy at h3
          split_ifs at h3 <;> simpa using h3
        rcases hc with hc | hc
        · omega
        · refine hc ?_
          have h3 := congrArg Sum.isRight hi
          unfold crossMap at h3
          rw [onCopy_isRight, onCopy_isRight, hs] at h3
          exact h3
      refine ⟨fun hs => ⟨h (Sum.inl s) (hnot false (Or.inl hs)), h (Sum.inr s) (hnot true (Or.inl hs))⟩, fun _ => ?_⟩
      by_cases hc : (if s.val < k + r then a else b) = true
      · rw [ite_eq_left hc]
        exact h (Sum.inl s) (hnot false (Or.inr (by rw [hc]; simp)))
      · rw [ite_eq_right hc]
        exact h (Sum.inr s) (hnot true (Or.inr hc))
  · congr 1 <;>
    · funext i
      simp only [Function.comp_apply, crossMap, onCopy]
      split_ifs <;> simp_all

/-! ### The Hamiltonians as sums of placed terms -/

/-- The sites of the terms of the local Hamiltonian of two copies. -/
def locMap {r k : ℕ} : Fin (2 * k + r) ⊕ Fin (2 * k + r) → Fin r → Fin (2 * (k + r) + 1) ⊕ Fin (2 * (k + r) + 1)
  | Sum.inl t, i => Sum.inl (shift (t.val + 1) (localSumHam_bound t) i)
  | Sum.inr t, i => Sum.inr (shift (t.val + 1) (localSumHam_bound t) i)

theorem localSumHam_eq (d r k : ℕ) (A : LocalObs d r) :
    localSumHam d r k A = ∑ s : Fin (2 * k + r) ⊕ Fin (2 * k + r), pairOp (locMap s) A := by
  have h1 : ∀ B : Fin (2 * k + r) → LocalObs d (2 * (k + r) + 1),
      tensorTwoCopy (∑ t, B t) 1 = ∑ t, tensorTwoCopy (B t) 1 := by
    intro B
    ext σ τ
    simp only [tensorTwoCopy, Matrix.sum_apply, Finset.sum_mul]
  have h2 : ∀ B : Fin (2 * k + r) → LocalObs d (2 * (k + r) + 1),
      tensorTwoCopy 1 (∑ t, B t) = ∑ t, tensorTwoCopy 1 (B t) := by
    intro B
    ext σ τ
    simp only [tensorTwoCopy, Matrix.sum_apply, Finset.mul_sum]
  unfold localSumHam
  dsimp only
  rw [h1, h2, Fintype.sum_sum_type]
  simp only [embedSubinterval_eq, tensor_one_eq, one_tensor_eq]
  rfl

theorem win_localSumHam {d r k n n' : ℕ} {w : Fin (2 * (k + r) + 1) ⊕ Fin (2 * (k + r) + 1) → Fin n ⊕ Fin n'}
    (hw : Function.Injective w) (A : LocalObs d r) :
    win w (localSumHam d r k A) = ∑ s : Fin (2 * k + r) ⊕ Fin (2 * k + r), pairOp (w ∘ locMap s) A := by
  rw [localSumHam_eq, win_sum]
  exact Finset.sum_congr rfl fun s _ => win_pairOp hw _ _

/-- The sites of `X` in the larger window. -/
def innerWin (r k : ℕ) : Fin (2 * k + 1) ⊕ Fin (2 * k + 1) → Fin (2 * (k + r) + 1) ⊕ Fin (2 * (k + r) + 1) :=
  pairWin r (by omega) r (by omega)

theorem win_joinX (spec : SpinChainSpec) {k n n' : ℕ}
    {w : Fin (2 * (k + spec.r) + 1) ⊕ Fin (2 * (k + spec.r) + 1) → Fin n ⊕ Fin n'} (hw : Function.Injective w)
    (X : TwoCopyObs spec.d (2 * k + 1)) : win w (joinX spec k X) = pairOp (w ∘ innerWin spec.r k) (flat X) := by
  unfold joinX
  rw [embedTwoCopySub_eq]
  exact win_pairOp hw _ _

/-- The sites of the terms of two separate rings. -/
def pairMap {r n n' : ℕ} (hn : 0 < n) (hn' : 0 < n') : Fin n ⊕ Fin n' → Fin r → Fin n ⊕ Fin n'
  | Sum.inl x, i => Sum.inl (ringSite n hn x i.val)
  | Sum.inr y, i => Sum.inr (ringSite n' hn' y i.val)

/-- The terms of two separate rings, the first one twisted. -/
def pairTerm (spec : SpinChainSpec) (g : OnSiteSymmetry spec) {n n' : ℕ} : Fin n ⊕ Fin n' → LocalObs spec.d spec.r
  | Sum.inl x => twistTerm spec n x g
  | Sum.inr _ => spec.p

theorem twistUnitary_eq_one {d r n : ℕ} (x : Fin n) (U : Matrix (Fin d) (Fin d) ℂ)
    (h : ∀ j : Fin r, n ≤ x.val + j.val → U = 1) : twistUnitary r n x U = 1 := by
  ext σ τ
  have hfac : ∀ j : Fin r, (if n ≤ x.val + j.val then U (σ j) (τ j) else (if σ j = τ j then 1 else 0)) =
      if σ j = τ j then (1 : ℂ) else 0 := by
    intro j
    by_cases hj : n ≤ x.val + j.val
    · rw [ite_eq_left hj, h j hj, Matrix.one_apply]
    · rw [ite_eq_right hj]
  unfold twistUnitary
  simp only [hfac]
  by_cases hστ : σ = τ
  · subst hστ
    simp
  · rw [Matrix.one_apply_ne hστ]
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hστ
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])

theorem twistTerm_eq_p (spec : SpinChainSpec) (g : OnSiteSymmetry spec) {n : ℕ} (x : Fin n)
    (h : ∀ j : Fin spec.r, n ≤ x.val + j.val → g.U = 1) : twistTerm spec n x g = spec.p := by
  unfold twistTerm
  rw [twistUnitary_eq_one x g.U h]
  simp

theorem twistTerm_congr (spec : SpinChainSpec) (g : OnSiteSymmetry spec) {n m : ℕ} (x : Fin n) (y : Fin m)
    (h : ∀ j : Fin spec.r, n ≤ x.val + j.val ↔ m ≤ y.val + j.val) : twistTerm spec n x g = twistTerm spec m y g := by
  have hU : twistUnitary spec.r n x g.U = twistUnitary spec.r m y g.U := by
    ext σ τ
    unfold twistUnitary
    simp only [h]
  unfold twistTerm
  rw [hU]

theorem pairHamiltonian_eq (spec : SpinChainSpec) (n : ℕ) (hn : 0 < n) (g : OnSiteSymmetry spec) (n' : ℕ) (hn' : 0 < n') :
    pairHamiltonian spec n hn g n' hn' = ∑ s : Fin n ⊕ Fin n', pairOp (pairMap hn hn' s) (pairTerm spec g s) := by
  have h1 : ∀ B : Fin n → LocalObs spec.d n,
      (∑ t, B t) ⊗ₖ (1 : LocalObs spec.d n') = ∑ t, B t ⊗ₖ (1 : LocalObs spec.d n') := by
    intro B
    ext σ τ
    simp only [Matrix.kroneckerMap_apply, Matrix.sum_apply, Finset.sum_mul]
  have h2 : ∀ B : Fin n' → LocalObs spec.d n',
      (1 : LocalObs spec.d n) ⊗ₖ (∑ t, B t) = ∑ t, (1 : LocalObs spec.d n) ⊗ₖ B t := by
    intro B
    ext σ τ
    simp only [Matrix.kroneckerMap_apply, Matrix.sum_apply, Finset.mul_sum]
  have h3 : ∀ y : Fin n', twistTerm spec n' y (OnSiteSymmetry.one spec) = spec.p := fun y =>
    twistTerm_eq_p spec _ y fun _ _ => rfl
  unfold pairHamiltonian ringHamiltonian
  rw [h1, h2, Fintype.sum_sum_type]
  simp only [embedOnRing_eq, kronecker_one_eq, one_kronecker_eq, h3]
  rfl

theorem onPairs_ringHamiltonian (spec : SpinChainSpec) (g : OnSiteSymmetry spec) {n n' : ℕ} (q p : ℕ) (hq : q ≤ n)
    (hp : p ≤ n') (hN : 0 < n + n') :
    onPairs q p hq hp (ringHamiltonian spec (n + n') hN g) =
      ∑ x : Fin (n + n'), pairOp ((joinSites n n' q p hq hp).symm ∘ fun i : Fin spec.r => ringSite (n + n') hN x i.val)
        (twistTerm spec (n + n') x g) := by
  unfold ringHamiltonian
  rw [onPairs_sum]
  simp only [embedOnRing_eq, onPairs_siteOp]

/-! ### Sites of the joined ring -/

theorem joinSites_inl_val {n n' q p : ℕ} (hq : q ≤ n) (hp : p ≤ n') (i : Fin n) :
    (joinSites n n' q p hq hp (Sum.inl i)).val = if i.val < q then i.val else i.val + n' := by
  by_cases h : i.val < q <;> simp [joinSites, joinSitesFun, h]

theorem joinSites_inr_val {n n' q p : ℕ} (hq : q ≤ n) (hp : p ≤ n') (j : Fin n') :
    (joinSites n n' q p hq hp (Sum.inr j)).val = if p ≤ j.val then q + (j.val - p) else q + (n' - p) + j.val := by
  by_cases h : p ≤ j.val <;> simp [joinSites, joinSitesFun, h]

theorem ringSite_val {n : ℕ} (hn : 0 < n) (x : Fin n) {j : ℕ} (hj : j < n) :
    (ringSite n hn x j).val = if x.val + j < n then x.val + j else x.val + j - n := by
  have hx := x.isLt
  change (x.val + j) % n = _
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

/-- The start sites of the terms that cross one of the two cuts. -/
def cutStart {r n n' : ℕ} (q p : ℕ) (hq : q ≤ n) (hp : p ≤ n') (hrq : r ≤ q) (hrp : r ≤ p) :
    Fin (r - 1) ⊕ Fin (r - 1) → Fin n ⊕ Fin n' :=
  Sum.map (fun j => ⟨q - (r - 1) + j.val, by omega⟩) (fun j => ⟨p - (r - 1) + j.val, by omega⟩)

theorem cutStart_injective {r n n' : ℕ} (q p : ℕ) (hq : q ≤ n) (hp : p ≤ n') (hrq : r ≤ q) (hrp : r ≤ p) :
    Function.Injective (cutStart q p hq hp hrq hrp) := by
  refine Function.Injective.sumMap ?_ ?_ <;>
  · intro i j hij
    have := congrArg Fin.val hij
    dsimp only at this
    exact Fin.ext (by omega)

/-- Away from the cuts the terms of the joined ring sit on the same sites as the terms of the separate rings. -/
theorem joined_sites_eq {r n n' : ℕ} (q p : ℕ) (hn : 0 < n) (hn' : 0 < n') (hN : 0 < n + n') (hq : q + r ≤ n)
    (hp : p + r ≤ n') (hrq : r ≤ q) (hrp : r ≤ p) (s : Fin n ⊕ Fin n')
    (hs : s ∉ Set.range (cutStart (r := r) (n := n) (n' := n') q p (by omega) (by omega) hrq hrp)) (i : Fin r) :
    (joinSites n n' q p (by omega) (by omega)).symm
      (ringSite (n + n') hN (joinSites n n' q p (by omega) (by omega) s) i.val) = pairMap hn hn' s i := by
  have hi := i.isLt
  rw [Equiv.symm_apply_eq]
  apply Fin.ext
  rcases s with x | y
  · have hx := x.isLt
    have hout : x.val + r ≤ q ∨ q ≤ x.val := by
      by_contra hc
      exact hs ⟨Sum.inl ⟨x.val - (q - (r - 1)), by omega⟩,
        congrArg Sum.inl (Fin.ext (show q - (r - 1) + (x.val - (q - (r - 1))) = x.val by omega))⟩
    unfold pairMap
    rw [ringSite_val hN _ (by omega), joinSites_inl_val, joinSites_inl_val, ringSite_val hn _ (by omega)]
    split_ifs <;> omega
  · have hy := y.isLt
    have hout : y.val + r ≤ p ∨ p ≤ y.val := by
      by_contra hc
      exact hs ⟨Sum.inr ⟨y.val - (p - (r - 1)), by omega⟩,
        congrArg Sum.inr (Fin.ext (show p - (r - 1) + (y.val - (p - (r - 1))) = y.val by omega))⟩
    unfold pairMap
    rw [ringSite_val hN _ (by omega), joinSites_inr_val, joinSites_inr_val, ringSite_val hn' _ (by omega)]
    split_ifs <;> omega

theorem joined_term_eq (spec : SpinChainSpec) (g : OnSiteSymmetry spec) {n n' : ℕ} (q p : ℕ) (hq : q + spec.r ≤ n)
    (hp : p + spec.r ≤ n') (hrp : spec.r ≤ p) (s : Fin n ⊕ Fin n') :
    twistTerm spec (n + n') (joinSites n n' q p (by omega) (by omega) s) g = pairTerm spec g s := by
  rcases s with x | y
  · refine twistTerm_congr spec g _ _ fun j => ?_
    have hj := j.isLt
    have hx := x.isLt
    rw [joinSites_inl_val]
    split_ifs <;> omega
  · refine twistTerm_eq_p spec g _ fun j hj' => ?_
    exfalso
    have hj := j.isLt
    have hy := y.isLt
    rw [joinSites_inr_val] at hj'
    split_ifs at hj' <;> omega

/-- **The crossing identity.** The Hamiltonian of the joined ring is the Hamiltonian of the two separate rings plus the change
of the interaction at the two cuts. -/
theorem joined_eq_pair_add_cross (spec : SpinChainSpec) (g : OnSiteSymmetry spec) (n n' q p k : ℕ) (hn : 0 < n)
    (hn' : 0 < n') (hN : 0 < n + n') (hq₁ : k + spec.r ≤ q) (hq₂ : q + (k + spec.r) + 1 ≤ n) (hp₁ : k + spec.r ≤ p)
    (hp₂ : p + (k + spec.r) + 1 ≤ n') :
    onPairs q p (by omega) (by omega) (ringHamiltonian spec (n + n') hN g) =
      pairHamiltonian spec n hn g n' hn' +
        win (pairWin (q - (k + spec.r)) (by omega) (p - (k + spec.r)) (by omega))
          (localCrossDiff spec.d spec.r k spec.hr spec.p) := by
  have hr := spec.hr
  have hw := pairWin_injective (len := 2 * (k + spec.r) + 1) (n := n) (n' := n') (q - (k + spec.r)) (by omega)
    (p - (k + spec.r)) (by omega)
  rw [onPairs_ringHamiltonian, pairHamiltonian_eq, ← Equiv.sum_comp (joinSites n n' q p (by omega) (by omega)),
    ← sub_eq_iff_eq_add', ← Finset.sum_sub_distrib]
  unfold localCrossDiff
  simp only [crossTerm_eq, win_sum, win_add, win_sub, win_pairOp hw]
  have hsplit : ∀ a b c e : Fin (spec.r - 1) → Matrix (PairConfig spec.d n n') (PairConfig spec.d n n') ℂ,
      ∑ j, (a j + b j - c j - e j) = ∑ u : Fin (spec.r - 1) ⊕ Fin (spec.r - 1),
        Sum.elim (fun j => a j - c j) (fun j => b j - e j) u := by
    intro a b c e
    rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by abel
  rw [hsplit]
  symm
  refine Fintype.sum_of_injective
    (cutStart (r := spec.r) (n := n) (n' := n') q p (by omega) (by omega) (by omega) (by omega))
    (cutStart_injective _ _ _ _ _ _) _ _ ?_ ?_
  · intro s hs
    rw [joined_term_eq spec g q p (by omega) (by omega) (by omega) s, sub_eq_zero]
    congr 1
    funext i
    exact joined_sites_eq q p hn hn' hN (by omega) (by omega) (by omega) (by omega) s hs i
  · rintro (j | j)
    · have hj := j.isLt
      simp only [Sum.elim_inl]
      rw [joined_term_eq spec g q p (by omega) (by omega) (by omega)]
      have hterm : pairTerm spec g (n := n) (n' := n')
          (cutStart (r := spec.r) q p (by omega) (by omega) (by omega) (by omega) (Sum.inl j)) = spec.p := by
        refine twistTerm_eq_p spec g _ fun i hi => ?_
        exfalso
        have hi' := i.isLt
        simp only at hi
        omega
      rw [hterm]
      congr 2
      · funext i
        have hi := i.isLt
        symm
        simp only [Function.comp_apply]
        rw [Equiv.symm_apply_eq]
        apply Fin.ext
        rw [ringSite_val hN _ (by omega)]
        by_cases hc : k + spec.r - (spec.r - 1) + j.val + i.val < k + spec.r <;>
        · simp only [cutStart, crossMap, onCopy, hc, ite_true, ite_false, Bool.false_eq_true, pairWin, Sum.map_inl,
            Sum.map_inr, joinSites_inl_val, joinSites_inr_val, shift]
          split_ifs <;> omega
      · funext i
        have hi := i.isLt
        simp only [Function.comp_apply, crossMap, onCopy, ite_self, Bool.false_eq_true, ite_false, pairWin, Sum.map_inl,
          cutStart, pairMap]
        refine congrArg Sum.inl (Fin.ext ?_)
        rw [ringSite_val hn _ (by omega)]
        simp only [shift]
        split_ifs <;> omega
    · have hj := j.isLt
      simp only [Sum.elim_inr]
      rw [joined_term_eq spec g q p (by omega) (by omega) (by omega)]
      have hterm : pairTerm spec g (n := n) (n' := n')
          (cutStart (r := spec.r) q p (by omega) (by omega) (by omega) (by omega) (Sum.inr j)) = spec.p := rfl
      rw [hterm]
      congr 2
      · funext i
        have hi := i.isLt
        symm
        simp only [Function.comp_apply]
        rw [Equiv.symm_apply_eq]
        apply Fin.ext
        rw [ringSite_val hN _ (by omega)]
        by_cases hc : k + spec.r - (spec.r - 1) + j.val + i.val < k + spec.r <;>
        · simp only [cutStart, crossMap, onCopy, hc, ite_true, ite_false, Bool.false_eq_true, pairWin, Sum.map_inl,
            Sum.map_inr, joinSites_inl_val, joinSites_inr_val, shift]
          split_ifs <;> omega
      · funext i
        have hi := i.isLt
        simp only [Function.comp_apply, crossMap, onCopy, ite_self, ite_true, pairWin, Sum.map_inr, cutStart, pairMap]
        refine congrArg Sum.inr (Fin.ext ?_)
        rw [ringSite_val hn' _ (by omega)]
        simp only [shift]
        split_ifs <;> omega

/-- The commutator of the pair of rings with the operator `X` at the two cuts. -/
theorem pair_commutator (spec : SpinChainSpec) (g : OnSiteSymmetry spec) (n n' q p k : ℕ) (hn : 0 < n)
    (hn' : 0 < n') (hq₁ : k + spec.r ≤ q) (hq₂ : q + (k + spec.r) + 1 ≤ n) (hp₁ : k + spec.r ≤ p)
    (hp₂ : p + (k + spec.r) + 1 ≤ n') (X : TwoCopyObs spec.d (2 * k + 1)) :
    let F := win (d := spec.d) (pairWin (len := 2 * (k + spec.r) + 1) (n := n) (n' := n')
      (q - (k + spec.r)) (by omega) (p - (k + spec.r)) (by omega))
    pairHamiltonian spec n hn g n' hn' * F (joinX spec k X) - F (joinX spec k X) * pairHamiltonian spec n hn g n' hn' =
      F (localSumHam spec.d spec.r k spec.p) * F (joinX spec k X) -
        F (joinX spec k X) * F (localSumHam spec.d spec.r k spec.p) := by
  intro F
  have hr := spec.hr
  have hw := pairWin_injective (len := 2 * (k + spec.r) + 1) (n := n) (n' := n') (q - (k + spec.r)) (by omega)
    (p - (k + spec.r)) (by omega)
  have hX : F (joinX spec k X) = _ := win_joinX spec hw X
  have hL : F (localSumHam spec.d spec.r k spec.p) = _ := win_localSumHam hw spec.p
  rw [hX, hL, pairHamiltonian_eq]
  refine commutator_sum _ _
    (Sum.map (fun t : Fin (2 * k + spec.r) => (⟨q - (k + spec.r) + 1 + t.val, by omega⟩ : Fin n))
      (fun t : Fin (2 * k + spec.r) => (⟨p - (k + spec.r) + 1 + t.val, by omega⟩ : Fin n'))) ?_ _ _ ?_ ?_ _ _ ?_
  · refine Function.Injective.sumMap ?_ ?_ <;>
    · intro i j hij
      have := congrArg Fin.val hij
      dsimp only at this
      exact Fin.ext (by omega)
  · rintro (t | t) <;> funext i <;> have hi := i.isLt <;> have ht := t.isLt
    · refine congrArg Sum.inl (Fin.ext ?_)
      rw [ringSite_val hn _ (by omega)]
      simp only [shift]
      split_ifs <;> omega
    · refine congrArg Sum.inr (Fin.ext ?_)
      rw [ringSite_val hn' _ (by omega)]
      simp only [shift]
      split_ifs <;> omega
  · rintro (t | t)
    · refine twistTerm_eq_p spec g _ fun i hi => ?_
      exfalso
      have hi' := i.isLt
      have ht := t.isLt
      simp only at hi
      omega
    · rfl
  · intro s hs
    rw [Set.disjoint_left]
    rintro _ ⟨i, rfl⟩ ⟨z, hz⟩
    have hi := i.isLt
    rcases s with x | y <;> rcases z with z | z
    · have h1 := congrArg Fin.val (Sum.inl_injective hz)
      rw [ringSite_val hn _ (by omega)] at h1
      simp only [shift] at h1
      have hx := x.isLt
      have hz' := z.isLt
      have hin : q - (k + spec.r) + 1 ≤ x.val ∧ x.val < q - (k + spec.r) + 1 + (2 * k + spec.r) := by
        split_ifs at h1 <;> omega
      exact hs ⟨Sum.inl ⟨x.val - (q - (k + spec.r) + 1), by omega⟩, congrArg Sum.inl (Fin.ext (show
        q - (k + spec.r) + 1 + (x.val - (q - (k + spec.r) + 1)) = x.val by omega))⟩
    · exact absurd hz (by simp [pairWin, innerWin, pairMap])
    · exact absurd hz (by simp [pairWin, innerWin, pairMap])
    · have h1 := congrArg Fin.val (Sum.inr_injective hz)
      rw [ringSite_val hn' _ (by omega)] at h1
      simp only [shift] at h1
      have hy := y.isLt
      have hz' := z.isLt
      have hin : p - (k + spec.r) + 1 ≤ y.val ∧ y.val < p - (k + spec.r) + 1 + (2 * k + spec.r) := by
        split_ifs at h1 <;> omega
      exact hs ⟨Sum.inr ⟨y.val - (p - (k + spec.r) + 1), by omega⟩, congrArg Sum.inr (Fin.ext (show
        p - (k + spec.r) + 1 + (y.val - (p - (k + spec.r) + 1)) = y.val by omega))⟩

/-- The two windows of the joined ring at its two junctions, as sites of the separate rings. -/
def ringWin₂ {len n n' : ℕ} (q p : ℕ) (hq : q ≤ n) (hp : p ≤ n') (o₁ : ℕ) (h₁ : o₁ + len ≤ n + n') (o₂ : ℕ)
    (h₂ : o₂ + len ≤ n + n') : Fin len ⊕ Fin len → Fin n ⊕ Fin n' :=
  (joinSites n n' q p hq hp).symm ∘ Sum.elim (shift o₁ h₁) (shift o₂ h₂)

theorem ringWin₂_injective {len n n' : ℕ} (q p : ℕ) (hq : q ≤ n) (hp : p ≤ n') (o₁ : ℕ) (h₁ : o₁ + len ≤ n + n') (o₂ : ℕ)
    (h₂ : o₂ + len ≤ n + n') (h : o₁ + len ≤ o₂) : Function.Injective (ringWin₂ q p hq hp o₁ h₁ o₂ h₂) := by
  refine (Equiv.injective _).comp ((shift_injective _ _).sumElim (shift_injective _ _) ?_)
  intro i j hij
  have := congrArg Fin.val hij
  have hi := i.isLt
  simp only [shift] at this
  omega

/-- At the junctions of the joined ring the change of the interaction has the opposite sign. -/
theorem ringWin₂_cross (spec : SpinChainSpec) (n n' q p k : ℕ) (hq₁ : k + spec.r ≤ q) (hq₂ : q + (k + spec.r) + 1 ≤ n)
    (hp₁ : k + spec.r ≤ p) (hp₂ : p + (k + spec.r) + 1 ≤ n') :
    win (ringWin₂ (n := n) (n' := n') q p (by omega) (by omega) (q - (k + spec.r)) (by omega) (q + n' - (k + spec.r))
        (by omega)) (localCrossDiff spec.d spec.r k spec.hr spec.p) =
      -win (pairWin (n := n) (n' := n') (q - (k + spec.r)) (by omega) (p - (k + spec.r)) (by omega))
        (localCrossDiff spec.d spec.r k spec.hr spec.p) := by
  have hr := spec.hr
  have hw := pairWin_injective (len := 2 * (k + spec.r) + 1) (n := n) (n' := n') (q - (k + spec.r)) (by omega)
    (p - (k + spec.r)) (by omega)
  have hw₂ := ringWin₂_injective (len := 2 * (k + spec.r) + 1) (n := n) (n' := n') q p (by omega) (by omega)
    (q - (k + spec.r)) (by omega) (q + n' - (k + spec.r)) (by omega) (by omega)
  have hmap : ∀ (j : Fin (spec.r - 1)) (a b : Bool),
      ringWin₂ (n := n) (n' := n') q p (by omega) (by omega) (q - (k + spec.r)) (by omega) (q + n' - (k + spec.r))
          (by omega) ∘ crossMap (k := k) j a b =
        pairWin (n := n) (n' := n') (q - (k + spec.r)) (by omega) (p - (k + spec.r)) (by omega) ∘
          crossMap (k := k) j a (!b) := by
    intro j a b
    funext i
    have hj := j.isLt
    have hi := i.isLt
    simp only [Function.comp_apply, ringWin₂]
    rw [Equiv.symm_apply_eq]
    apply Fin.ext
    by_cases hc : k + spec.r - (spec.r - 1) + j.val + i.val < k + spec.r
    · cases a <;>
      · simp only [crossMap, onCopy, hc, ite_true, ite_false, Bool.false_eq_true, Sum.elim_inl, Sum.elim_inr, pairWin,
          Sum.map_inl, Sum.map_inr, joinSites_inl_val, joinSites_inr_val, shift]
        split_ifs <;> omega
    · cases b <;>
      · simp only [crossMap, onCopy, hc, ite_true, ite_false, Bool.false_eq_true, Sum.elim_inl, Sum.elim_inr, pairWin,
          Sum.map_inl, Sum.map_inr, joinSites_inl_val, joinSites_inr_val, shift, Bool.not_true, Bool.not_false]
        split_ifs <;> omega
  unfold localCrossDiff
  simp only [crossTerm_eq, win_sum, win_add, win_sub, win_pairOp hw, win_pairOp hw₂, hmap, Bool.not_true, Bool.not_false]
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun j _ => by abel

/-- The commutator of the joined ring with the operator `X` at its two junctions. -/
theorem joined_commutator (spec : SpinChainSpec) (g : OnSiteSymmetry spec) (n n' q p k : ℕ) (hN : 0 < n + n')
    (hq₁ : k + spec.r ≤ q) (hq₂ : q + (k + spec.r) + 1 ≤ n) (hp₁ : k + spec.r ≤ p)
    (hp₂ : p + (k + spec.r) + 1 ≤ n') (X : TwoCopyObs spec.d (2 * k + 1)) :
    let G := win (d := spec.d) (ringWin₂ (len := 2 * (k + spec.r) + 1) (n := n) (n' := n') q p (by omega) (by omega)
      (q - (k + spec.r)) (by omega) (q + n' - (k + spec.r)) (by omega))
    let H := onPairs q p (by omega : q ≤ n) (by omega : p ≤ n') (ringHamiltonian spec (n + n') hN g)
    H * G (joinX spec k X) - G (joinX spec k X) * H =
      G (localSumHam spec.d spec.r k spec.p) * G (joinX spec k X) -
        G (joinX spec k X) * G (localSumHam spec.d spec.r k spec.p) := by
  intro G H
  have hr := spec.hr
  have hw := ringWin₂_injective (len := 2 * (k + spec.r) + 1) (n := n) (n' := n') q p (by omega) (by omega)
    (q - (k + spec.r)) (by omega) (q + n' - (k + spec.r)) (by omega) (by omega)
  have hX : G (joinX spec k X) = _ := win_joinX spec hw X
  have hL : G (localSumHam spec.d spec.r k spec.p) = _ := win_localSumHam hw spec.p
  have hH : H = _ := onPairs_ringHamiltonian spec g q p _ _ hN
  rw [hX, hL, hH]
  refine commutator_sum _ _
    (Sum.elim (fun t : Fin (2 * k + spec.r) => (⟨q - (k + spec.r) + 1 + t.val, by omega⟩ : Fin (n + n')))
      (fun t : Fin (2 * k + spec.r) => (⟨q + n' - (k + spec.r) + 1 + t.val, by omega⟩ : Fin (n + n')))) ?_ _ _ ?_ ?_ _ _ ?_
  · refine Function.Injective.sumElim ?_ ?_ ?_
    · intro i j hij
      have := congrArg Fin.val hij
      dsimp only at this
      exact Fin.ext (by omega)
    · intro i j hij
      have := congrArg Fin.val hij
      dsimp only at this
      exact Fin.ext (by omega)
    · intro i j hij
      have := congrArg Fin.val hij
      have hi := i.isLt
      dsimp only at this
      omega
  · rintro (t | t) <;> funext i <;> have hi := i.isLt <;> have ht := t.isLt <;>
    · refine congrArg (joinSites n n' q p _ _).symm (Fin.ext ?_)
      have hval : ∀ x : Fin (n + n'), x.val + i.val < n + n' →
          (ringSite (n + n') hN x i.val).val = x.val + i.val := by
        intro x hx
        rw [ringSite_val hN _ (by omega), ite_eq_left hx]
      rw [hval _ (by simp only [Sum.elim_inl, Sum.elim_inr]; omega)]
      simp only [shift, locMap, Sum.elim_inl, Sum.elim_inr]
      omega
  · rintro (t | t) <;>
    · refine twistTerm_eq_p spec g _ fun i hi => ?_
      exfalso
      have hi' := i.isLt
      have ht := t.isLt
      simp only [Sum.elim_inl, Sum.elim_inr] at hi
      omega
  · intro x hx
    rw [Set.disjoint_left]
    rintro _ ⟨i, rfl⟩ ⟨z, hz⟩
    have hi := i.isLt
    have hx' := x.isLt
    have h1 := congrArg Fin.val ((joinSites n n' q p _ _).symm.injective hz)
    rw [ringSite_val hN _ (by omega)] at h1
    rcases z with z | z <;> have hz' := z.isLt <;>
      simp only [shift, innerWin, pairWin, Sum.map_inl, Sum.map_inr, Sum.elim_inl, Sum.elim_inr] at h1
    · have hin : q - (k + spec.r) + 1 ≤ x.val ∧ x.val < q - (k + spec.r) + 1 + (2 * k + spec.r) := by
        split_ifs at h1 <;> omega
      exact hx ⟨Sum.inl ⟨x.val - (q - (k + spec.r) + 1), by omega⟩, Fin.ext (show
        q - (k + spec.r) + 1 + (x.val - (q - (k + spec.r) + 1)) = x.val by omega)⟩
    · have hin : q + n' - (k + spec.r) + 1 ≤ x.val ∧ x.val < q + n' - (k + spec.r) + 1 + (2 * k + spec.r) := by
        split_ifs at h1 <;> omega
      exact hx ⟨Sum.inr ⟨x.val - (q + n' - (k + spec.r) + 1), by omega⟩, Fin.ext (show
        q + n' - (k + spec.r) + 1 + (x.val - (q + n' - (k + spec.r) + 1)) = x.val by omega)⟩

end Joinring

/-- **Joining, forward.** The local operator `X`, placed at the two cuts of the separate rings, carries the pair of rings to the
joined ring, up to the residual `[H₁ + H₂, X] + D X`. -/
theorem join_forward (spec : SpinChainSpec) (g : OnSiteSymmetry spec) (n n' q p k : ℕ) (hn : 0 < n) (hn' : 0 < n')
    (hq₁ : k + spec.r ≤ q) (hq₂ : q + (k + spec.r) + 1 ≤ n) (hp₁ : k + spec.r ≤ p) (hp₂ : p + (k + spec.r) + 1 ≤ n')
    (X : TwoCopyObs spec.d (2 * k + 1)) :
    let F := fun Y : TwoCopyObs spec.d (2 * (k + spec.r) + 1) =>
      embedPairWindow (q - (k + spec.r)) (by omega : _ ≤ n) (p - (k + spec.r)) (by omega : _ ≤ n') Y
    onPairs q p (by omega) (by omega) (ringHamiltonian spec (n + n') (by omega) g) * F (joinX spec k X) =
      F (joinX spec k X) * pairHamiltonian spec n hn g n' hn' + F (joinZ spec k X) := by
  intro F
  have hw := Joinring.pairWin_injective (len := 2 * (k + spec.r) + 1) (n := n) (n' := n') (q - (k + spec.r)) (by omega)
    (p - (k + spec.r)) (by omega)
  have hcomm := Joinring.pair_commutator spec g n n' q p k hn hn' hq₁ hq₂ hp₁ hp₂ X
  dsimp only at hcomm
  simp only [F, Joinring.embedPairWindow_eq]
  rw [Joinring.joined_eq_pair_add_cross spec g n n' q p k hn hn' (by omega) hq₁ hq₂ hp₁ hp₂]
  unfold joinZ
  rw [Joinring.win_add, Joinring.win_sub, Joinring.win_mul hw, Joinring.win_mul hw, Joinring.win_mul hw, ← hcomm,
    Matrix.add_mul]
  abel

/-- **Joining, reverse.** The same matrix `X`, placed at the two junctions of the joined ring, carries the joined ring back to
the pair of rings. -/
theorem join_reverse (spec : SpinChainSpec) (g : OnSiteSymmetry spec) (n n' q p k : ℕ) (hn : 0 < n) (hn' : 0 < n')
    (hq₁ : k + spec.r ≤ q) (hq₂ : q + (k + spec.r) + 1 ≤ n) (hp₁ : k + spec.r ≤ p) (hp₂ : p + (k + spec.r) + 1 ≤ n')
    (X : TwoCopyObs spec.d (2 * k + 1)) :
    let G := fun Y : TwoCopyObs spec.d (2 * (k + spec.r) + 1) =>
      onPairs (n := n) (n' := n') q p (by omega) (by omega)
        (embedTwoWindowsRing (q - (k + spec.r)) (by omega) (q + n' - (k + spec.r)) (by omega) Y)
    pairHamiltonian spec n hn g n' hn' * G (joinX spec k X) =
      G (joinX spec k X) * onPairs q p (by omega) (by omega) (ringHamiltonian spec (n + n') (by omega) g) +
        G (joinZ spec k X) := by
  intro G
  have hw := Joinring.ringWin₂_injective (len := 2 * (k + spec.r) + 1) (n := n) (n' := n') q p (by omega) (by omega)
    (q - (k + spec.r)) (by omega) (q + n' - (k + spec.r)) (by omega) (by omega)
  have hG : ∀ Y, G Y = Joinring.win (Joinring.ringWin₂ (n := n) (n' := n') q p (by omega) (by omega)
      (q - (k + spec.r)) (by omega) (q + n' - (k + spec.r)) (by omega)) Y := by
    intro Y
    simp only [G]
    rw [Joinring.embedTwoWindowsRing_eq, Joinring.onPairs_siteOp]
    rfl
  have hcomm := Joinring.joined_commutator spec g n n' q p k (by omega) hq₁ hq₂ hp₁ hp₂ X
  have hcross := Joinring.joined_eq_pair_add_cross spec g n n' q p k hn hn' (by omega) hq₁ hq₂ hp₁ hp₂
  have hneg := Joinring.ringWin₂_cross spec n n' q p k hq₁ hq₂ hp₁ hp₂
  dsimp only at hcomm
  have hpair := eq_sub_of_add_eq hcross.symm
  rw [hG, hG]
  unfold joinZ
  rw [Joinring.win_add, Joinring.win_sub, Joinring.win_mul hw, Joinring.win_mul hw, Joinring.win_mul hw, ← hcomm, hneg,
    hpair, Matrix.sub_mul, Matrix.neg_mul]
  abel

end UniqueGroundState1DSpectralGap
