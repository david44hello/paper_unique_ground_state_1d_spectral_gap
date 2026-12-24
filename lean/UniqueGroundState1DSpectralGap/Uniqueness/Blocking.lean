-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import UniqueGroundState1DSpectralGap.Joining.ProductState
public import UniqueGroundState1DSpectralGap.Joining.Purity
public import UniqueGroundState1DSpectralGap.Joining.SiteMap
public import UniqueGroundState1DSpectralGap.Proofs.Sec2_DoubledDefectCompression
public import UniqueGroundState1DSpectralGap.Uniqueness.Defs

@[expose] public section

namespace UniqueGroundState1DSpectralGap

open scoped BigOperators Matrix ComplexOrder

/-! # Grouping `b` sites into one site -/

/-- Configurations of `m` blocks of `b` sites as configurations of `b m` sites: the site `b x + j` is the site `j` of the block `x`. -/
def blockConfig (d b m : ℕ) : (Fin m → Fin (d ^ b)) ≃ (Fin (b * m) → Fin d) :=
  ((Equiv.arrowCongr (Equiv.refl (Fin m)) (finFunctionFinEquiv (m := d) (n := b)).symm).trans
    (Equiv.curry (Fin m) (Fin b) (Fin d)).symm).trans
      (Equiv.arrowCongr (finProdFinEquiv.trans (finCongr (Nat.mul_comm m b))) (Equiv.refl (Fin d)))

/-- The chain whose sites are blocks of `b` sites. Its interaction collects the `b` terms that start in the first block. -/
abbrev blockSpec (spec : SpinChainSpec) (b : ℕ) (hb : 1 ≤ b) : SpinChainSpec where
  d := spec.d ^ b
  r := spec.r
  hd := spec.hd.trans (Nat.le_self_pow (Nat.one_le_iff_ne_zero.mp hb) spec.d)
  hr := spec.hr
  p := (∑ j : Fin b, embedSubinterval j.val (by have := j.isLt; have := spec.hr; nlinarith : j.val + spec.r ≤ b * spec.r) spec.p).submatrix
    (blockConfig spec.d b spec.r) (blockConfig spec.d b spec.r)
  hp_herm := by
    refine Matrix.IsHermitian.submatrix ?_ _
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [embedSubinterval_conjTranspose, spec.hp_herm.eq]

namespace Blocking

/-- The number of the site `j` of the block `x`. -/
def site (m b : ℕ) : Fin m × Fin b ≃ Fin (b * m) := finProdFinEquiv.trans (finCongr (Nat.mul_comm m b))

theorem site_val {m b : ℕ} (x : Fin m) (j : Fin b) : (site m b (x, j)).val = b * x.val + j.val := by
  simp [site, finProdFinEquiv, Nat.add_comm]

theorem site_symm_fst {m b : ℕ} (v : Fin (b * m)) : ((site m b).symm v).1.val = v.val / b := by
  obtain ⟨⟨x, j⟩, rfl⟩ := (site m b).surjective v
  have hb : 0 < b := Nat.pos_of_ne_zero fun h => by subst h; exact j.elim0
  rw [Equiv.symm_apply_apply, site_val, Nat.mul_add_div hb, Nat.div_eq_of_lt j.isLt, Nat.add_zero]

theorem site_symm_snd {m b : ℕ} (v : Fin (b * m)) : ((site m b).symm v).2.val = v.val % b := by
  obtain ⟨⟨x, j⟩, rfl⟩ := (site m b).surjective v
  rw [Equiv.symm_apply_apply, site_val, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]

theorem blockConfig_site {d b m : ℕ} (κ : Fin m → Fin (d ^ b)) (x : Fin m) (j : Fin b) :
    blockConfig d b m κ (site m b (x, j)) = finFunctionFinEquiv.symm (κ x) j := by
  simp [blockConfig, site]

/-- A map of blocks as a map of sites. -/
def lift (b : ℕ) {m n : ℕ} (f : Fin m → Fin n) : Fin (b * m) → Fin (b * n) :=
  fun v => site n b (f ((site m b).symm v).1, ((site m b).symm v).2)

theorem lift_site {b m n : ℕ} (f : Fin m → Fin n) (x : Fin m) (j : Fin b) : lift b f (site m b (x, j)) = site n b (f x, j) := by
  unfold lift
  rw [Equiv.symm_apply_apply]

theorem lift_injective {b m n : ℕ} {f : Fin m → Fin n} (hf : Function.Injective f) : Function.Injective (lift b f) := by
  intro v w h
  obtain ⟨⟨x, j⟩, rfl⟩ := (site m b).surjective v
  obtain ⟨⟨y, i⟩, rfl⟩ := (site m b).surjective w
  rw [lift_site, lift_site] at h
  have h' := Prod.ext_iff.mp ((site n b).injective h)
  rw [hf h'.1, show j = i from h'.2]

theorem blockConfig_comp {d b m n : ℕ} (κ : Fin n → Fin (d ^ b)) (f : Fin m → Fin n) :
    blockConfig d b n κ ∘ lift b f = blockConfig d b m (κ ∘ f) := by
  funext v
  obtain ⟨⟨x, j⟩, rfl⟩ := (site m b).surjective v
  rw [Function.comp_apply, lift_site, blockConfig_site, blockConfig_site]
  rfl

/-- An operator placed along a map of blocks is the same operator placed along the map of sites. -/
theorem siteOp_block {d b m n : ℕ} (f : Fin m → Fin n) (A : LocalObs d (b * m)) :
    siteOp f (A.submatrix (blockConfig d b m) (blockConfig d b m)) =
      (siteOp (lift b f) A).submatrix (blockConfig d b n) (blockConfig d b n) := by
  ext κ l
  have hiff : (∀ y, y ∉ Set.range f → κ y = l y) ↔
      ∀ v, v ∉ Set.range (lift b f) → blockConfig d b n κ v = blockConfig d b n l v := by
    constructor
    · intro h v hv
      obtain ⟨⟨y, j⟩, rfl⟩ := (site n b).surjective v
      rw [blockConfig_site, blockConfig_site, h y]
      rintro ⟨x, rfl⟩
      exact hv ⟨site m b (x, j), lift_site f x j⟩
    · intro h y hy
      refine finFunctionFinEquiv.symm.injective (funext fun j => ?_)
      have := h (site n b (y, j)) ?_
      · rwa [blockConfig_site, blockConfig_site] at this
      · rintro ⟨w, hw⟩
        obtain ⟨⟨x, i⟩, rfl⟩ := (site m b).surjective w
        rw [lift_site] at hw
        exact hy ⟨x, (Prod.ext_iff.mp ((site n b).injective hw)).1⟩
  rw [Matrix.submatrix_apply]
  by_cases h : ∀ y, y ∉ Set.range f → κ y = l y
  · rw [Joinring.siteOp_pos h, Joinring.siteOp_pos (hiff.mp h), Matrix.submatrix_apply, blockConfig_comp, blockConfig_comp]
  · rw [Joinring.siteOp_neg h, Joinring.siteOp_neg fun h' => h (hiff.mpr h')]

theorem embedSubinterval_eq_siteOp {d r n : ℕ} (off : ℕ) (hoff : off + r ≤ n) (A : LocalObs d r) :
    embedSubinterval off hoff A = siteOp (fun j : Fin r => (⟨off + j.val, by omega⟩ : Fin n)) A := by
  ext σ τ
  have hiff : (∀ k : Fin n, (k.val < off ∨ off + r ≤ k.val) → σ k = τ k) ↔
      ∀ v, v ∉ Set.range (fun j : Fin r => (⟨off + j.val, by omega⟩ : Fin n)) → σ v = τ v := by
    refine forall_congr' fun k => imp_congr_left ?_
    constructor
    · rintro hk ⟨j, rfl⟩
      simp only at hk
      omega
    · intro hk
      by_contra hnot
      exact hk ⟨⟨k.val - off, by omega⟩, Fin.ext (by simp only; omega)⟩
  unfold embedSubinterval
  by_cases h : ∀ k : Fin n, (k.val < off ∨ off + r ≤ k.val) → σ k = τ k
  · rw [if_pos h, Joinring.siteOp_pos (hiff.mp h)]
    rfl
  · rw [if_neg h, Joinring.siteOp_neg fun h' => h (hiff.mpr h')]

theorem embedOnRing_eq_siteOp {d r n : ℕ} (hn : 0 < n) (x : Fin n) (A : LocalObs d r) :
    embedOnRing hn x A = siteOp (fun j : Fin r => ringSite n hn x j.val) A := by
  ext σ τ
  have hiff : (∀ k : Fin n, (∀ j : Fin r, ringSite n hn x j.val ≠ k) → σ k = τ k) ↔
      ∀ v, v ∉ Set.range (fun j : Fin r => ringSite n hn x j.val) → σ v = τ v := by
    refine forall_congr' fun k => imp_congr_left ?_
    simp only [Set.mem_range, not_exists, ne_eq]
  unfold embedOnRing
  by_cases h : ∀ k : Fin n, (∀ j : Fin r, ringSite n hn x j.val ≠ k) → σ k = τ k
  · rw [if_pos h, Joinring.siteOp_pos (hiff.mp h)]
    rfl
  · rw [if_neg h, Joinring.siteOp_neg fun h' => h (hiff.mpr h')]

theorem submatrix_sum {ι κ l : Type*} (s : Finset ι) (F : ι → Matrix κ κ ℂ) (e : l → κ) :
    (∑ i ∈ s, F i).submatrix e e = ∑ i ∈ s, (F i).submatrix e e := by
  ext x y
  simp only [Matrix.submatrix_apply, Matrix.sum_apply]

/-- The interaction of the blocks, placed along an injective map of blocks, is the sum of its `b` terms. -/
theorem siteOp_blockTerm {d r b n : ℕ} (hb : 1 ≤ b) (hr : 1 ≤ r) (p : LocalObs d r) (f : Fin r → Fin n) (hf : Function.Injective f) :
    siteOp f ((∑ j : Fin b, embedSubinterval j.val (by have := j.isLt; nlinarith : j.val + r ≤ b * r) p).submatrix
      (blockConfig d b r) (blockConfig d b r)) =
      ∑ j : Fin b, (siteOp (fun i : Fin r => lift b f ⟨j.val + i.val, by have := j.isLt; have := i.isLt; nlinarith⟩) p).submatrix
        (blockConfig d b n) (blockConfig d b n) := by
  rw [siteOp_block, siteOp_sum, submatrix_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [embedSubinterval_eq_siteOp, siteOp_comp _ (lift_injective hf)]
  rfl

/-! ### Rings -/

theorem ringSite_injective {r n : ℕ} (hn : 0 < n) (hr : r ≤ n) (x : Fin n) :
    Function.Injective fun i : Fin r => ringSite n hn x i.val := by
  intro i i' h
  have h' : (x.val + i.val) % n = (x.val + i'.val) % n := congrArg Fin.val h
  have h2 : i.val % n = i'.val % n := Nat.ModEq.add_left_cancel' x.val h'
  rw [Nat.mod_eq_of_lt (i.isLt.trans_le hr), Nat.mod_eq_of_lt (i'.isLt.trans_le hr)] at h2
  exact Fin.ext h2

/-- The ring of `n` blocks is the ring of `b n` sites. -/
theorem ringHamiltonian_block (spec : SpinChainSpec) (b : ℕ) (hb : 1 ≤ b) (n : ℕ) (hn : 0 < n) (hr : spec.r ≤ n) (hbn : 0 < b * n) :
    ringHamiltonian (blockSpec spec b hb) n hn (OnSiteSymmetry.one _) =
      (ringHamiltonian spec (b * n) hbn (OnSiteSymmetry.one spec)).submatrix (blockConfig spec.d b n) (blockConfig spec.d b n) := by
  rw [ringHamiltonian_one_eq_sum, ringHamiltonian_one_eq_sum, submatrix_sum]
  have hterm : ∀ x : Fin n, embedOnRing hn x (blockSpec spec b hb).p =
      ∑ j : Fin b, (embedOnRing hbn (site n b (x, j)) spec.p).submatrix (blockConfig spec.d b n) (blockConfig spec.d b n) := by
    intro x
    rw [embedOnRing_eq_siteOp]
    refine (siteOp_blockTerm hb spec.hr spec.p _ (ringSite_injective hn hr x)).trans ?_
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [embedOnRing_eq_siteOp]
    congr 2
    funext i
    refine Fin.ext ?_
    unfold lift
    rw [site_val]
    have h1 := site_symm_fst (m := spec.r) (b := b) ⟨j.val + i.val, by have := j.isLt; have := i.isLt; nlinarith⟩
    have h2 := site_symm_snd (m := spec.r) (b := b) ⟨j.val + i.val, by have := j.isLt; have := i.isLt; nlinarith⟩
    simp only [ringSite] at h1 h2 ⊢
    rw [h1, h2, site_val, Nat.mod_mul, Nat.add_assoc, Nat.mul_add_mod, Nat.mul_add_div (by omega : 0 < b), Nat.add_comm]
  rw [Finset.sum_congr rfl fun x _ => hterm x, ← Fintype.sum_prod_type',
    ← Equiv.sum_comp (site n b) fun v => (embedOnRing hbn v spec.p).submatrix (blockConfig spec.d b n) (blockConfig spec.d b n)]

theorem eigenvalues_submatrix {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (e : κ ≃ ι) {A : Matrix ι ι ℂ}
    {B : Matrix κ κ ℂ} (hB : B = A.submatrix e e) (hA : A.IsHermitian) (hB' : B.IsHermitian) (i : Fin (Fintype.card κ))
    (i' : Fin (Fintype.card ι)) (hi : i.val = i'.val) : hB'.eigenvalues₀ i = hA.eigenvalues₀ i' := by
  have hcp : B.charpoly = A.charpoly := by
    rw [hB]
    exact Matrix.charpoly_reindex e.symm A
  have hlist : List.ofFn hB'.eigenvalues₀ = List.ofFn hA.eigenvalues₀ := by
    rw [← hB'.sort_roots_charpoly_eq_eigenvalues₀, ← hA.sort_roots_charpoly_eq_eigenvalues₀, hcp]
  have hget := congrArg (fun l : List ℝ => l[i.val]?) hlist
  have hi2 : i.val < Fintype.card ι := hi ▸ i'.isLt
  simp only [List.getElem?_ofFn, i.isLt, hi2, ↓reduceDIte, Option.some.injEq] at hget
  rw [hget]
  exact congrArg _ (Fin.ext hi)

end Blocking

open Blocking

/-- The rings of the blocked chain are the rings of the chain whose length is divisible by `b`. -/
theorem ringUntwistedGap_blockSpec (spec : SpinChainSpec) (b : ℕ) (hb : 1 ≤ b) (n : ℕ) (hn : 1 ≤ n) (hr : spec.r ≤ n)
    (hbn : 1 ≤ b * n) : ringUntwistedGap (blockSpec spec b hb) n hn = ringUntwistedGap spec (b * n) hbn := by
  have hcard : Fintype.card (Fin n → Fin (blockSpec spec b hb).d) = Fintype.card (Fin (b * n) → Fin spec.d) :=
    Fintype.card_congr (blockConfig spec.d b n)
  have hH := ringHamiltonian_block spec b hb n hn hr hbn
  unfold ringUntwistedGap ringGap ringSecondEnergy ringGroundEnergy
  refine congrArg₂ (· - ·) ?_ ?_
  · exact eigenvalues_submatrix (blockConfig spec.d b n) hH _ _ _ _ (by simp only [hcard])
  · exact eigenvalues_submatrix (blockConfig spec.d b n) hH _ _ _ _ (by simp only [hcard])

namespace Blocking

/-! ### States -/

theorem submatrix_symm_cancel {d b m : ℕ} (X : LocalObs (d ^ b) m) :
    (X.submatrix (blockConfig d b m).symm (blockConfig d b m).symm).submatrix (blockConfig d b m) (blockConfig d b m) = X := by
  ext κ l
  simp only [Matrix.submatrix_apply, Equiv.symm_apply_apply]

theorem submatrix_cancel_symm {d b m : ℕ} (X : LocalObs d (b * m)) :
    (X.submatrix (blockConfig d b m) (blockConfig d b m)).submatrix (blockConfig d b m).symm (blockConfig d b m).symm = X := by
  ext κ l
  simp only [Matrix.submatrix_apply, Equiv.apply_symm_apply]

/-- A block operator in the middle of a window of blocks, written in sites. -/
theorem embedSubinterval_block {d b m n : ℕ} (off : ℕ) (hoff : off + m ≤ n) (X : LocalObs (d ^ b) m) :
    (embedSubinterval off hoff X).submatrix (blockConfig d b n).symm (blockConfig d b n).symm =
      embedSubinterval (b * off) (by rw [← Nat.mul_add]; exact Nat.mul_le_mul_left b hoff)
        (X.submatrix (blockConfig d b m).symm (blockConfig d b m).symm) := by
  have h := siteOp_block (d := d) (b := b) (fun j : Fin m => (⟨off + j.val, by omega⟩ : Fin n))
    (X.submatrix (blockConfig d b m).symm (blockConfig d b m).symm)
  rw [submatrix_symm_cancel] at h
  rw [embedSubinterval_eq_siteOp, h, submatrix_cancel_symm, embedSubinterval_eq_siteOp]
  congr 1
  funext v
  refine Fin.ext ?_
  unfold lift
  rw [site_val]
  simp only [site_symm_fst, site_symm_snd]
  rw [Nat.mul_add, Nat.add_assoc, Nat.div_add_mod]

/-- A state of the chain as a state of the blocked chain. -/
def blockState {d : ℕ} (b : ℕ) (σ : InfiniteLineState d) : InfiniteLineState (d ^ b) where
  eval a m A := σ.eval (b * a) (b * m) (A.submatrix (blockConfig d b m).symm (blockConfig d b m).symm)
  map_add a m X Y := σ.map_add _ _ _ _
  map_smul a m c X := σ.map_smul _ _ _ _
  map_one a m := by
    rw [Matrix.submatrix_one_equiv]
    exact σ.map_one _ _
  map_conjTranspose a m X := by
    rw [← Matrix.conjTranspose_submatrix]
    exact σ.map_conjTranspose _ _ _
  map_pos a m X := by
    have h : (Xᴴ * X).submatrix (blockConfig d b m).symm (blockConfig d b m).symm =
        (X.submatrix (blockConfig d b m).symm (blockConfig d b m).symm)ᴴ * X.submatrix (blockConfig d b m).symm (blockConfig d b m).symm := by
      rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv]
    rw [h]
    exact σ.map_pos _ _ _
  map_shiftEmbed a l m r X := by
    rw [shiftEmbed_eq_embedSubinterval, embedSubinterval_block]
    refine Joinoperator.eval_embedSubinterval σ _ _ _ _ ?_ _
    push_cast
    ring

theorem embedSubinterval_offset {d r n o o' : ℕ} (h : o = o') (ho : o + r ≤ n) (ho' : o' + r ≤ n) (A : LocalObs d r) :
    embedSubinterval o ho A = embedSubinterval o' ho' A := by
  subst h
  rfl

/-- The commutator with all terms of a large window is the commutator with the terms that meet the operator. -/
theorem commutator_window (spec : SpinChainSpec) (M : ℕ) (hM : 1 ≤ M) (X : LocalObs spec.d M) (N Y o : ℕ) (ho : spec.r - 1 ≤ o)
    (hoM : o + M ≤ N) (hN : o + M + (spec.r - 1) ≤ N) (hY : o + M ≤ Y) (hYN : Y + spec.r ≤ N + 1) :
    (∑ y : Fin Y, embedSubinterval y.val (by have := y.isLt; omega : y.val + spec.r ≤ N) spec.p) * embedSubinterval o hoM X -
      embedSubinterval o hoM X * ∑ y : Fin Y, embedSubinterval y.val (by have := y.isLt; omega : y.val + spec.r ≤ N) spec.p =
      embedSubinterval (o - (spec.r - 1)) (by omega) (localCommutator spec M X) := by
  obtain ⟨M, rfl⟩ : ∃ M', M = M' + 1 := ⟨M - 1, by omega⟩
  have hr := spec.hr
  let G : ℕ → LocalObs spec.d N := fun y =>
    if h : y + spec.r ≤ N then embedSubinterval y h spec.p * embedSubinterval o hoM X - embedSubinterval o hoM X * embedSubinterval y h spec.p
    else 0
  have hleft : (∑ y : Fin Y, embedSubinterval y.val (by have := y.isLt; omega : y.val + spec.r ≤ N) spec.p) * embedSubinterval o hoM X -
      embedSubinterval o hoM X * ∑ y : Fin Y, embedSubinterval y.val (by have := y.isLt; omega : y.val + spec.r ≤ N) spec.p =
      ∑ y ∈ Finset.range Y, G y := by
    rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_range]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [G]
    rw [dif_pos (by have := y.isLt; omega : y.val + spec.r ≤ N)]
  have hright : embedSubinterval (o - (spec.r - 1)) (by omega) (localCommutator spec (M + 1) X) =
      ∑ y ∈ Finset.Ico (o - (spec.r - 1)) (o - (spec.r - 1) + (M + spec.r)), G y := by
    rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left, Finset.sum_range]
    change embedSubinterval _ _ ((∑ j : Fin (M + spec.r), embedSubinterval j.val (meetingHam_bound spec.hr j) spec.p) *
      shiftEmbed (spec.r - 1) (M + 1) (spec.r - 1) X - shiftEmbed (spec.r - 1) (M + 1) (spec.r - 1) X *
        ∑ j : Fin (M + spec.r), embedSubinterval j.val (meetingHam_bound spec.hr j) spec.p) = _
    rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, embedSubinterval_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [G]
    have hy := y.isLt
    rw [dif_pos (by omega : o - (spec.r - 1) + y.val + spec.r ≤ N), embedSubinterval_sub, embedSubinterval_mul, embedSubinterval_mul,
      shiftEmbed_eq_embedSubinterval, embedSubinterval_comp, embedSubinterval_comp]
    rw [embedSubinterval_offset (by omega : o - (spec.r - 1) + (spec.r - 1) = o) _ hoM]
  rw [hleft, hright]
  symm
  refine Finset.sum_subset (fun y hy => ?_) fun y hy hy' => ?_
  · rw [Finset.mem_Ico] at hy
    rw [Finset.mem_range]
    omega
  · rw [Finset.mem_range] at hy
    rw [Finset.mem_Ico] at hy'
    simp only [G]
    rw [dif_pos (by omega : y + spec.r ≤ N), embedSubinterval_comm_of_disjoint y _ o _ (by omega), sub_self]

/-- All terms of the blocked chain in a window of blocks, written in sites. -/
theorem meetingHam_block (spec : SpinChainSpec) (b : ℕ) (hb : 1 ≤ b) (m : ℕ) :
    (meetingHam (blockSpec spec b hb) (m + 1)).submatrix (blockConfig spec.d b ((spec.r - 1) + (m + 1) + (spec.r - 1))).symm
        (blockConfig spec.d b ((spec.r - 1) + (m + 1) + (spec.r - 1))).symm =
      ∑ y : Fin (b * (m + spec.r)), embedSubinterval y.val (by
        have hy := y.isLt
        have hr := spec.hr
        have h1 : b * ((spec.r - 1) + (m + 1) + (spec.r - 1)) = b * (m + spec.r) + b * (spec.r - 1) := by
          rw [← Nat.mul_add]; congr 1; omega
        have h2 : spec.r - 1 ≤ b * (spec.r - 1) := Nat.le_mul_of_pos_left _ hb
        omega : y.val + spec.r ≤ b * ((spec.r - 1) + (m + 1) + (spec.r - 1))) spec.p := by
  have hr := spec.hr
  change (∑ J : Fin (m + spec.r), embedSubinterval J.val (meetingHam_bound spec.hr J) (blockSpec spec b hb).p).submatrix _ _ = _
  rw [submatrix_sum]
  have hterm : ∀ J : Fin (m + spec.r), (embedSubinterval J.val (meetingHam_bound spec.hr J) (blockSpec spec b hb).p).submatrix
      (blockConfig spec.d b ((spec.r - 1) + (m + 1) + (spec.r - 1))).symm (blockConfig spec.d b ((spec.r - 1) + (m + 1) + (spec.r - 1))).symm =
      ∑ j : Fin b, embedSubinterval (b * J.val + j.val) (by
        have hJ := J.isLt
        have hj := j.isLt
        have h1 : b * ((spec.r - 1) + (m + 1) + (spec.r - 1)) = b * (m + spec.r) + b * (spec.r - 1) := by
          rw [← Nat.mul_add]; congr 1; omega
        have h2 : spec.r - 1 ≤ b * (spec.r - 1) := Nat.le_mul_of_pos_left _ hb
        have h3 : b * J.val + b ≤ b * (m + spec.r) := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left b hJ
        omega : b * J.val + j.val + spec.r ≤ b * ((spec.r - 1) + (m + 1) + (spec.r - 1))) spec.p := by
    intro J
    refine (embedSubinterval_block J.val (meetingHam_bound spec.hr J) _).trans ?_
    change embedSubinterval _ _ (((∑ j : Fin b, embedSubinterval j.val _ spec.p).submatrix _ _).submatrix _ _) = _
    rw [submatrix_cancel_symm, embedSubinterval_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [embedSubinterval_comp]
  rw [Finset.sum_congr rfl fun J _ => hterm J, ← Fintype.sum_prod_type', ← Equiv.sum_comp (site (m + spec.r) b)]
  refine Finset.sum_congr rfl fun q _ => ?_
  obtain ⟨J, j⟩ := q
  exact embedSubinterval_offset (site_val J j).symm _ _ _

/-- The local energies of the blocked chain are local energies of the chain. -/
theorem localEnergy_block (spec : SpinChainSpec) (b : ℕ) (hb : 1 ≤ b) (σ : InfiniteLineState spec.d) (a : ℤ) (m : ℕ)
    (X : LocalObs (spec.d ^ b) (m + 1)) :
    localEnergy (blockSpec spec b hb) (blockState b σ) a (m + 1) X =
      localEnergy spec σ (b * a) (b * (m + 1)) (X.submatrix (blockConfig spec.d b (m + 1)).symm (blockConfig spec.d b (m + 1)).symm) := by
  have hr := spec.hr
  set X' := X.submatrix (blockConfig spec.d b (m + 1)).symm (blockConfig spec.d b (m + 1)).symm with hX'
  have hsize : b * ((spec.r - 1) + (m + 1) + (spec.r - 1)) = b * (spec.r - 1) + b * (m + 1) + b * (spec.r - 1) := by ring
  have hpad : spec.r - 1 ≤ b * (spec.r - 1) := Nat.le_mul_of_pos_left _ hb
  have hterms : b * (m + spec.r) = b * (spec.r - 1) + b * (m + 1) := by rw [← Nat.mul_add]; congr 1; omega
  have hXe : (shiftEmbed (spec.r - 1) (m + 1) (spec.r - 1) X).submatrix (blockConfig spec.d b ((spec.r - 1) + (m + 1) + (spec.r - 1))).symm
      (blockConfig spec.d b ((spec.r - 1) + (m + 1) + (spec.r - 1))).symm =
      embedSubinterval (b * (spec.r - 1)) (by omega : b * (spec.r - 1) + b * (m + 1) ≤ b * ((spec.r - 1) + (m + 1) + (spec.r - 1))) X' := by
    rw [shiftEmbed_eq_embedSubinterval, embedSubinterval_block]
  have hpos : 1 ≤ b * (m + 1) := Nat.mul_pos hb m.succ_pos
  have hcomm := commutator_window spec (b * (m + 1)) hpos X' (b * ((spec.r - 1) + (m + 1) + (spec.r - 1))) (b * (m + spec.r)) (b * (spec.r - 1))
    hpad (by omega) (by omega) (by omega) (by omega)
  have hmul : ∀ A B : LocalObs (spec.d ^ b) ((spec.r - 1) + (m + 1) + (spec.r - 1)),
      (A * B).submatrix (blockConfig spec.d b _).symm (blockConfig spec.d b _).symm =
        A.submatrix (blockConfig spec.d b _).symm (blockConfig spec.d b _).symm *
          B.submatrix (blockConfig spec.d b _).symm (blockConfig spec.d b _).symm := fun A B =>
    (Matrix.submatrix_mul_equiv A B _ _ _).symm
  have hkey : ((shiftEmbed (spec.r - 1) (m + 1) (spec.r - 1) X)ᴴ * localCommutator (blockSpec spec b hb) (m + 1) X).submatrix
      (blockConfig spec.d b ((spec.r - 1) + (m + 1) + (spec.r - 1))).symm (blockConfig spec.d b ((spec.r - 1) + (m + 1) + (spec.r - 1))).symm =
      embedSubinterval (b * (spec.r - 1) - (spec.r - 1)) (by omega)
        ((shiftEmbed (spec.r - 1) (b * (m + 1)) (spec.r - 1) X')ᴴ * localCommutator spec (b * (m + 1)) X') := by
    have hright : embedSubinterval (b * (spec.r - 1) - (spec.r - 1)) (by omega : b * (spec.r - 1) - (spec.r - 1) +
        ((spec.r - 1) + b * (m + 1) + (spec.r - 1)) ≤ b * ((spec.r - 1) + (m + 1) + (spec.r - 1)))
        (shiftEmbed (spec.r - 1) (b * (m + 1)) (spec.r - 1) X')ᴴ =
        (embedSubinterval (b * (spec.r - 1)) (by omega : b * (spec.r - 1) + b * (m + 1) ≤ b * ((spec.r - 1) + (m + 1) + (spec.r - 1))) X')ᴴ := by
      rw [← embedSubinterval_conjTranspose, shiftEmbed_eq_embedSubinterval, embedSubinterval_comp]
      exact congrArg _ (embedSubinterval_offset (by omega) _ _ _)
    rw [embedSubinterval_mul, ← hcomm, hright]
    refine (hmul _ _).trans ?_
    congr 1
    · rw [← Matrix.conjTranspose_submatrix, hXe]
    · change (meetingHam (blockSpec spec b hb) (m + 1) * shiftEmbed (spec.r - 1) (m + 1) (spec.r - 1) X -
        shiftEmbed (spec.r - 1) (m + 1) (spec.r - 1) X * meetingHam (blockSpec spec b hb) (m + 1)).submatrix _ _ = _
      rw [Matrix.submatrix_sub]
      refine congrArg₂ (· - ·) ((hmul _ _).trans ?_) ((hmul _ _).trans ?_)
      · rw [hXe, meetingHam_block]
      · rw [hXe, meetingHam_block]
  change σ.eval (b * (a - ((spec.r - 1 : ℕ) : ℤ))) (b * ((spec.r - 1) + (m + 1) + (spec.r - 1)))
    (((shiftEmbed (spec.r - 1) (m + 1) (spec.r - 1) X)ᴴ * localCommutator (blockSpec spec b hb) (m + 1) X).submatrix _ _) = _
  rw [hkey]
  refine Joinoperator.eval_embedSubinterval σ _ _ _ _ ?_ _
  rw [Nat.cast_sub hpad]
  push_cast
  ring

/-- A ground state of the chain is a ground state of the blocked chain. -/
theorem isGroundState_blockState (spec : SpinChainSpec) (b : ℕ) (hb : 1 ≤ b) {σ : InfiniteLineState spec.d} (hσ : IsGroundState spec σ) :
    IsGroundState (blockSpec spec b hb) (blockState b σ) := by
  intro a m X
  rcases m with _ | m
  · have hzero : localEnergy (blockSpec spec b hb) (blockState b σ) a 0 X = 0 := by
      have h0 : localCommutator (blockSpec spec b hb) 0 X = 0 := by
        unfold localCommutator meetingHam
        simp only [Matrix.zero_mul, Matrix.mul_zero, sub_zero]
      have hz : ∀ (ω : InfiniteLineState (blockSpec spec b hb).d) (a' : ℤ) (n : ℕ), ω.eval a' n 0 = 0 := by
        intro ω a' n
        have := ω.map_smul a' n 0 0
        simpa using this
      unfold localEnergy
      simp only [h0, Matrix.mul_zero]
      exact hz _ _ _
    rw [hzero]
    simp
  · have h := localEnergy_block spec b hb σ a m X
    rw [show localEnergy (blockSpec spec b hb) (blockState b σ) a (m + 1) X = _ from h]
    exact hσ _ _ _

end Blocking

/-- If the blocked chain has at most one ground state, so has the chain. -/
theorem groundState_eq_of_blockSpec (spec : SpinChainSpec) (b : ℕ) (hb : 1 ≤ b)
    (h : ∀ σ₁ σ₂ : InfiniteLineState (blockSpec spec b hb).d, IsGroundState (blockSpec spec b hb) σ₁ →
      IsGroundState (blockSpec spec b hb) σ₂ → σ₁ = σ₂)
    (σ₁ σ₂ : InfiniteLineState spec.d) (h₁ : IsGroundState spec σ₁) (h₂ : IsGroundState spec σ₂) : σ₁ = σ₂ := by
  have heq : blockState b σ₁ = blockState b σ₂ :=
    h _ _ (isGroundState_blockState spec b hb h₁) (isGroundState_blockState spec b hb h₂)
  refine Purity2.state_ext fun a m A => ?_
  have hb' : (0 : ℤ) < b := by exact_mod_cast hb
  obtain ⟨off, hoff⟩ : ∃ off : ℕ, (off : ℤ) = a % b := ⟨(a % b).toNat, Int.toNat_of_nonneg (Int.emod_nonneg _ hb'.ne')⟩
  have hlt : off < b := by
    have := Int.emod_lt_of_pos a hb'
    omega
  have hfit : off + m ≤ b * (m + 1) := by
    have : m ≤ b * m := Nat.le_mul_of_pos_left m hb
    rw [Nat.mul_succ]
    omega
  have hpos : (b : ℤ) * (a / b) + (off : ℤ) = a := by rw [hoff]; exact Int.mul_ediv_add_emod a b
  have key : ∀ σ : InfiniteLineState spec.d, σ.eval a m A = (blockState b σ).eval (a / b) (m + 1)
      ((embedSubinterval off hfit A).submatrix (blockConfig spec.d b (m + 1)) (blockConfig spec.d b (m + 1))) := by
    intro σ
    change _ = σ.eval (b * (a / b)) (b * (m + 1)) (((embedSubinterval off hfit A).submatrix _ _).submatrix _ _)
    rw [submatrix_cancel_symm]
    exact (Joinoperator.eval_embedSubinterval σ _ _ _ _ hpos A).symm
  rw [key σ₁, key σ₂, heq]

end UniqueGroundState1DSpectralGap
