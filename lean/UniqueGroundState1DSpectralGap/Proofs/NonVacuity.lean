-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import UniqueGroundState1DSpectralGap.Defs.Windows
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum

@[expose] public section

namespace UniqueGroundState1DSpectralGap

open scoped BigOperators Matrix ComplexOrder

/-! This file proves a gap equality under uniqueness and gives classical Ising examples.
`xuSupGap_eq_bulkGap_of_unique` equates the supremum gap and the ground-state gap under uniqueness.
`classicalIsing_ringUntwistedGap_zero` gives zero untwisted ring gaps for lengths at least two.
`classicalIsing_two_distinct_gapped_groundStates` gives two distinct uniform ground states with gap at least two.
-/

/-! ### Part 1: Coincidence with Xu et al. supremum gap under uniqueness -/

theorem xuSupGap_eq_bulkGap_of_unique (spec : SpinChainSpec) (ω : InfiniteLineState spec.d)
    (hω : IsGroundState spec ω) (huniq : HasUniqueGroundState spec) :
    xuSupGap spec = bulkGap spec ω := by
  unfold xuSupGap
  have hset :
      { v : ℝ | ∃ σ : InfiniteLineState spec.d, IsGroundState spec σ ∧ v = bulkGap spec σ } =
        {bulkGap spec ω} := by
    ext v
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨σ, hσ, rfl⟩
      obtain ⟨ω₀, _, hunique⟩ := huniq
      rw [hunique σ hσ, hunique ω hω]
    · intro hv
      exact ⟨ω, hω, hv⟩
  rw [hset, csSup_singleton]

/-! ### Part 2: General eigenvalue gap helpers for real diagonal Hermitian matrices -/

private theorem diagonal_posSemidef_of_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : ι → ℝ) (hf : ∀ σ, 0 ≤ f σ) :
    (Matrix.diagonal (fun σ => (f σ : ℂ))).PosSemidef := by
  rw [Matrix.posSemidef_diagonal_iff]
  intro σ
  rw [Complex.le_def]
  exact ⟨by simpa using hf σ, by simp⟩

private theorem hermitian_dotProduct_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (x y : ι → ℂ) :
    star (H *ᵥ x) ⬝ᵥ y = star x ⬝ᵥ (H *ᵥ y) := by
  calc
    star (H *ᵥ x) ⬝ᵥ y = (star x ᵥ* Hᴴ) ⬝ᵥ y := by rw [Matrix.star_mulVec]
    _ = (star x ᵥ* H) ⬝ᵥ y := by rw [hH.eq]
    _ = star x ⬝ᵥ (H *ᵥ y) := (Matrix.dotProduct_mulVec (star x) H y).symm

private theorem ker_inner_eigenvector_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) {v : ι → ℂ} (hv : H *ᵥ v = 0)
    (j : ι) (hlam : hH.eigenvalues j ≠ 0) :
    inner ℂ (hH.eigenvectorBasis j) (WithLp.toLp 2 v) = 0 := by
  have h1 : star (⇑(hH.eigenvectorBasis j)) ⬝ᵥ (H *ᵥ v) = 0 := by rw [hv, dotProduct_zero]
  rw [← hermitian_dotProduct_mulVec hH, hH.mulVec_eigenvectorBasis j] at h1
  have h2 : star ((hH.eigenvalues j) • ⇑(hH.eigenvectorBasis j)) ⬝ᵥ v =
      (hH.eigenvalues j : ℂ) * (star (⇑(hH.eigenvectorBasis j)) ⬝ᵥ v) := by
    simp only [dotProduct, Pi.star_apply, Pi.smul_apply, RCLike.real_smul_eq_coe_smul (K := ℂ),
      smul_eq_mul, star_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun σ _ => ?_)
    rw [RCLike.star_def, RCLike.conj_ofReal,
      mul_comm ((starRingEnd ℂ) ((hH.eigenvectorBasis j).ofLp σ)), mul_assoc]
    rfl
  rw [h2] at h1
  have hdot0 : star (⇑(hH.eigenvectorBasis j)) ⬝ᵥ v = 0 :=
    (mul_eq_zero.mp h1).resolve_left (Complex.ofReal_ne_zero.mpr hlam)
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  exact hdot0

/-- General lemma 1: if `H = diagonal f` with `f ≥ 0` vanishes at two distinct indices `s0 ≠ s1`,
then the first spectral spacing of `H` is `0`. -/
private theorem diagonal_gap_zero_of_two_zeros {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) {f : ι → ℝ}
    (hdiag : H = Matrix.diagonal (fun σ => (f σ : ℂ)))
    (hf : ∀ σ, 0 ≤ f σ) (hcard : 2 ≤ Fintype.card ι)
    {s0 s1 : ι} (hs01 : s0 ≠ s1) (hf0 : f s0 = 0) (hf1 : f s1 = 0)
    (h2lt : Fintype.card ι - 2 < Fintype.card ι)
    (h1lt : Fintype.card ι - 1 < Fintype.card ι) :
    hH.eigenvalues₀ ⟨Fintype.card ι - 2, h2lt⟩ -
      hH.eigenvalues₀ ⟨Fintype.card ι - 1, h1lt⟩ = 0 := by
  have hpsd : H.PosSemidef := by rw [hdiag]; exact diagonal_posSemidef_of_nonneg f hf
  have hnn : ∀ i, 0 ≤ hH.eigenvalues₀ i := fun i => by
    have h := hpsd.eigenvalues_nonneg ((Fintype.equivOfCardEq (Fintype.card_fin _)) i)
    simpa [Matrix.IsHermitian.eigenvalues] using h
  have hle : hH.eigenvalues₀ ⟨Fintype.card ι - 1, h1lt⟩ ≤
      hH.eigenvalues₀ ⟨Fintype.card ι - 2, h2lt⟩ :=
    hH.eigenvalues₀_antitone (Nat.sub_le_sub_left (Nat.le_succ 1) _)
  let v₁ : ι → ℂ := Pi.single s0 1
  let v₂ : ι → ℂ := Pi.single s1 1
  have hH₁ : H *ᵥ v₁ = 0 := by
    rw [hdiag]; ext σ
    simp only [Matrix.mulVec_diagonal, Pi.zero_apply, v₁, Pi.single_apply]
    split_ifs with h
    · subst h; simp [hf0]
    · simp
  have hH₂ : H *ᵥ v₂ = 0 := by
    rw [hdiag]; ext σ
    simp only [Matrix.mulVec_diagonal, Pi.zero_apply, v₂, Pi.single_apply]
    split_ifs with h
    · subst h; simp [hf1]
    · simp
  have htop_le : hH.eigenvalues₀ ⟨Fintype.card ι - 2, h2lt⟩ ≤ 0 := by
    by_contra hgt; push Not at hgt
    let e : ι ≃ Fin (Fintype.card ι) := (Fintype.equivOfCardEq (Fintype.card_fin _)).symm
    let i₀ : ι := e.symm ⟨Fintype.card ι - 1, h1lt⟩
    let w₀ : ι → ℂ := ⇑(hH.eigenvectorBasis i₀)
    let a₁ : ℂ := star w₀ ⬝ᵥ v₁
    let a₂ : ℂ := star w₀ ⬝ᵥ v₂
    let u : ι → ℂ := if a₁ = 0 then v₁ else a₂ • v₁ - a₁ • v₂
    have hu_ne : u ≠ 0 := by
      dsimp only [u]; split_ifs with ha₁
      · intro hz; have := congrFun hz s0; simp [v₁] at this
      · intro hz
        have hs1 := congrFun hz s1
        simp [v₁, v₂, hs01.symm] at hs1
        exact ha₁ hs1
    have hu_ker : H *ᵥ u = 0 := by
      dsimp only [u]; split_ifs with ha₁
      · exact hH₁
      · rw [Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul, hH₁, hH₂,
          smul_zero, smul_zero, sub_self]
    have hu_orth : star w₀ ⬝ᵥ u = 0 := by
      dsimp only [u]; split_ifs with ha₁
      · exact ha₁
      · simp only [dotProduct_sub, dotProduct_smul, smul_eq_mul]; dsimp only [a₁, a₂]; ring
    let uE : EuclideanSpace ℂ ι := WithLp.toLp 2 u
    have huE_ne : uE ≠ 0 := fun hz => hu_ne (by
      ext σ; exact congrArg (fun x : EuclideanSpace ℂ ι => x σ) hz)
    have hcomp_zero : ∀ j : ι, inner ℂ (hH.eigenvectorBasis j) uE = 0 := by
      intro j
      by_cases hj : j = i₀
      · subst hj
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
        exact hu_orth
      · have hj_idx : e j ≠ ⟨Fintype.card ι - 1, h1lt⟩ := fun heq =>
          hj (e.injective (by simp [i₀, heq]))
        have hj_le : e j ≤ ⟨Fintype.card ι - 2, h2lt⟩ := by
          have hlt' : (e j).val < Fintype.card ι := (e j).isLt
          have hne' : (e j).val ≠ Fintype.card ι - 1 := fun h => hj_idx (Fin.ext h)
          change (e j).val ≤ Fintype.card ι - 2; omega
        have hlam_pos : 0 < hH.eigenvalues j := by
          have hge := hH.eigenvalues₀_antitone hj_le
          change hH.eigenvalues₀ ⟨Fintype.card ι - 2, h2lt⟩ ≤ hH.eigenvalues j at hge
          linarith
        exact ker_inner_eigenvector_zero hH hu_ker j (ne_of_gt hlam_pos)
    have huE_eq := (hH.eigenvectorBasis.sum_repr' uE).symm
    have hsum0 : ∑ j : ι, inner ℂ (hH.eigenvectorBasis j) uE • hH.eigenvectorBasis j = 0 :=
      Finset.sum_eq_zero (fun j _ => by rw [hcomp_zero j, zero_smul])
    exact huE_ne (by rw [huE_eq, hsum0])
  have h0_eq : hH.eigenvalues₀ ⟨Fintype.card ι - 1, h1lt⟩ = 0 :=
    le_antisymm (le_trans hle htop_le) (hnn _)
  have h1_eq : hH.eigenvalues₀ ⟨Fintype.card ι - 2, h2lt⟩ = 0 :=
    le_antisymm htop_le (hnn _)
  linarith

/-! ### Part 3: Concrete Classical Ferromagnetic Ising Counterexample -/

private theorem ising_ringHamiltonian_eq_diagonal (n : ℕ) (hn0 : 0 < n) :
    ringHamiltonian classicalIsingFerromagnet n hn0
      (OnSiteSymmetry.one classicalIsingFerromagnet) =
    Matrix.diagonal (fun σ : Fin n → Fin 2 =>
      ((Finset.univ.filter (fun x : Fin n =>
        σ x ≠ σ (ringSite n hn0 x 1))).card : ℂ)) := by
  have htwist : ∀ x : Fin n,
      twistTerm classicalIsingFerromagnet n x (OnSiteSymmetry.one classicalIsingFerromagnet) =
        classicalIsingP := by
    intro x
    have hu : twistUnitary 2 n x (1 : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
      ext a b
      by_cases h : a = b
      · subst h; simp [twistUnitary]
      · simp only [twistUnitary, Matrix.one_apply, h, ↓reduceIte]
        obtain ⟨j, hj⟩ := Function.ne_iff.mp h
        exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])
    change twistUnitary 2 n x (1 : Matrix (Fin 2) (Fin 2) ℂ) * classicalIsingP *
        (twistUnitary 2 n x (1 : Matrix (Fin 2) (Fin 2) ℂ))ᴴ = classicalIsingP
    rw [hu]; simp
  have hgoal :
      (∑ x : Fin n, embedOnRing hn0 x
        (twistTerm classicalIsingFerromagnet n x (OnSiteSymmetry.one classicalIsingFerromagnet)) :
        Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) =
      Matrix.diagonal (fun σ : Fin n → Fin 2 =>
        ((Finset.univ.filter (fun x : Fin n => σ x ≠ σ (ringSite n hn0 x 1))).card : ℂ)) := by
    ext σ τ
    rw [Matrix.sum_apply, Matrix.diagonal_apply]
    by_cases hστ : σ = τ
    · subst hστ; simp only [↓reduceIte]
      have hterm : ∀ x : Fin n,
          embedOnRing hn0 x
            (twistTerm classicalIsingFerromagnet n x (OnSiteSymmetry.one classicalIsingFerromagnet))
            σ σ =
          if σ x ≠ σ (ringSite n hn0 x 1) then (1 : ℂ) else 0 := by
        intro x; rw [htwist x]
        have h0 : ringSite n hn0 x 0 = x := by ext; simp [ringSite, Nat.mod_eq_of_lt x.isLt]
        change (if ∀ k : Fin n, (∀ j : Fin 2, ringSite n hn0 x j.val ≠ k) → σ k = σ k then
          classicalIsingP (fun j => σ (ringSite n hn0 x j.val))
            (fun j => σ (ringSite n hn0 x j.val)) else 0) = _
        simp only [implies_true, ↓reduceIte, classicalIsingP, true_and, Fin.val_zero, h0, Fin.val_one]
      calc
        ∑ x : Fin n,
            embedOnRing hn0 x
              (twistTerm classicalIsingFerromagnet n x (OnSiteSymmetry.one classicalIsingFerromagnet))
              σ σ
            = ∑ x : Fin n, if σ x ≠ σ (ringSite n hn0 x 1) then (1 : ℂ) else 0 :=
              Finset.sum_congr rfl (fun x _ => hterm x)
        _ = _ := Finset.sum_boole _ _
    · simp only [hστ, ↓reduceIte]
      refine Finset.sum_eq_zero (fun x _ => ?_)
      rw [htwist x]
      unfold embedOnRing classicalIsingP
      split_ifs with h1 h2
      · exfalso; apply hστ; funext k
        by_cases hk : ∃ j : Fin 2, ringSite n hn0 x j.val = k
        · obtain ⟨j, rfl⟩ := hk; exact congrFun h2.1 j
        · push Not at hk; exact h1 k hk
      · rfl
      · rfl
  exact hgoal

theorem classicalIsing_ringUntwistedGap_zero (n : ℕ) (hn : 2 ≤ n) :
    ringUntwistedGap classicalIsingFerromagnet n (Nat.le_trans (Nat.le_succ 1) hn) = 0 := by
  have hn1 : 1 ≤ n := Nat.le_trans (Nat.le_succ 1) hn
  have hn0 : 0 < n := Nat.lt_of_lt_of_le Nat.zero_lt_one hn1
  have hdiag : ringHamiltonian classicalIsingFerromagnet n hn0
      (OnSiteSymmetry.one classicalIsingFerromagnet) =
      Matrix.diagonal (fun σ : Fin n → Fin 2 =>
        (((Finset.univ.filter (fun x : Fin n =>
          σ x ≠ σ (ringSite n hn0 x 1))).card : ℝ) : ℂ)) := by
    simpa using ising_ringHamiltonian_eq_diagonal n hn0
  have hs01 : (fun _ : Fin n => (0 : Fin 2)) ≠ (fun _ : Fin n => (1 : Fin 2)) := fun h =>
    absurd (congrFun h ⟨0, hn0⟩) (by decide)
  exact diagonal_gap_zero_of_two_zeros
    (ringHamiltonian_isHermitian classicalIsingFerromagnet n hn0 _)
    hdiag (fun _ => Nat.cast_nonneg _) (two_le_card_ringConfig classicalIsingFerromagnet n hn1)
    hs01 (by simp) (by simp) _ _

/-- Constant product state `|c c c ...⟩` on the infinite line (`d = 2`). -/
private def constProductState (c : Fin 2) : InfiniteLineState 2 where
  eval := fun _ _ X => X (fun _ => c) (fun _ => c)
  map_add := fun _ _ _ _ => rfl
  map_smul := fun _ _ _ _ => rfl
  map_one := fun _ _ => by simp
  map_conjTranspose := fun _ _ X => by simp [Matrix.conjTranspose_apply]
  map_pos := fun _ m X => by
    have hmul : (Xᴴ * X) (fun _ => c) (fun _ => c) =
        ∑ σ : Fin m → Fin 2, star (X σ (fun _ => c)) * X σ (fun _ => c) := by
      simp [Matrix.mul_apply, Matrix.conjTranspose_apply]
    rw [hmul]
    constructor
    · simp only [Complex.im_sum]
      exact Finset.sum_eq_zero (fun σ _ => by rw [Complex.star_def, Complex.conj_mul']; norm_cast)
    · simp only [Complex.re_sum]
      exact Finset.sum_nonneg (fun σ _ => by
        rw [Complex.star_def, Complex.conj_mul']; norm_cast; positivity)
  map_shiftEmbed := fun _ leftPad m rightPad X => by simp [shiftEmbed]

private theorem ising_meetingHam_diag (m' : ℕ) :
    ∀ (σ τ : Fin (1 + (m' + 1) + 1) → Fin 2),
      meetingHam classicalIsingFerromagnet (m' + 1) σ τ =
      if σ = τ then
        ((Finset.univ.filter (fun j : Fin (m' + 2) =>
          σ ⟨j.val, by omega⟩ ≠ σ ⟨j.val + 1, by omega⟩)).card : ℂ)
      else 0 := by
  intro σ τ
  have hm_eq : meetingHam classicalIsingFerromagnet (m' + 1) =
      ∑ j : Fin (m' + 2),
        embedSubinterval j.val (meetingHam_bound (r := 2) (by omega) j) classicalIsingP := rfl
  rw [hm_eq, Matrix.sum_apply]
  by_cases hστ : σ = τ
  · subst hστ; simp only [↓reduceIte]
    have hterm : ∀ j : Fin (m' + 2),
        embedSubinterval j.val (meetingHam_bound (r := 2) (by omega) j) classicalIsingP σ σ =
        if σ ⟨j.val, by omega⟩ ≠ σ ⟨j.val + 1, by omega⟩ then (1 : ℂ) else 0 := by
      intro j
      change (if ∀ k : Fin (1 + (m' + 1) + 1), (k.val < j.val ∨ j.val + 2 ≤ k.val) → σ k = σ k then
        classicalIsingP
          (fun i => σ ⟨j.val + i.val, _⟩) (fun i => σ ⟨j.val + i.val, _⟩) else 0) = _
      simp only [implies_true, ↓reduceIte, classicalIsingP, true_and, Fin.val_zero, add_zero,
        Fin.val_one]
    simp_rw [hterm]; rw [Finset.sum_boole]
  · simp only [hστ, ↓reduceIte]
    refine Finset.sum_eq_zero (fun j _ => ?_)
    unfold embedSubinterval classicalIsingP
    split_ifs with h1 h2
    · exfalso; apply hστ; funext k
      by_cases hk : k.val < j.val ∨ j.val + 2 ≤ k.val
      · exact h1 k hk
      · push Not at hk
        have hk' : k.val - j.val < 2 := by omega
        have hstep := congrFun h2.1 ⟨k.val - j.val, hk'⟩
        have hidx : (⟨j.val + (k.val - j.val),
            Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk' j.val)
              (meetingHam_bound (r := 2) (by omega) j)⟩ : Fin (1 + (m' + 1) + 1)) = k := by
          ext; dsimp; omega
        simpa [hidx] using hstep
    · rfl
    · rfl

private theorem two_domain_walls {m' : ℕ} {c : Fin 2} {σ : Fin (1 + (m' + 1) + 1) → Fin 2}
    (hleft : σ ⟨0, by omega⟩ = c) (hright : σ ⟨m' + 2, by omega⟩ = c)
    (hne : σ ≠ fun _ => c) :
    2 ≤ (Finset.univ.filter (fun j : Fin (m' + 2) =>
      σ ⟨j.val, by omega⟩ ≠ σ ⟨j.val + 1, by omega⟩)).card := by
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hne
  have hk_lt_all : k.val < 1 + (m' + 1) + 1 := k.isLt
  have hk_pos : 0 < k.val := by
    by_contra h0
    have hk0 : k = ⟨0, by omega⟩ := Fin.ext (by change k.val = 0; omega)
    rw [hk0] at hk; exact hk hleft
  have hk_lt : k.val < m' + 2 := by
    by_contra hhi
    have hkm : k = ⟨m' + 2, by omega⟩ := Fin.ext (by change k.val = m' + 2; omega)
    rw [hkm] at hk; exact hk hright
  have hleft_wall : ∃ j₁ : Fin (m' + 2), j₁.val < k.val ∧
      σ ⟨j₁.val, by omega⟩ ≠ σ ⟨j₁.val + 1, by omega⟩ := by
    have haux : ∀ t : ℕ, (ht : t < 1 + (m' + 1) + 1) → σ ⟨t, ht⟩ ≠ c →
        ∃ j : ℕ, ∃ _ : j < t, σ ⟨j, by omega⟩ ≠ σ ⟨j + 1, by omega⟩ := by
      intro t
      induction t with
      | zero => intro _ h0; exact absurd hleft h0
      | succ t ih =>
        intro ht hst
        by_cases hprev : σ ⟨t, by omega⟩ = c
        · exact ⟨t, Nat.lt_succ_self t, by rw [hprev]; exact hst.symm⟩
        · obtain ⟨j, hj, hjump⟩ := ih (by omega) hprev
          exact ⟨j, Nat.lt_succ_of_lt hj, hjump⟩
    obtain ⟨j, hj, hjump⟩ := haux k.val hk_lt_all hk
    exact ⟨⟨j, by omega⟩, hj, hjump⟩
  have hright_wall : ∃ j₂ : Fin (m' + 2), k.val ≤ j₂.val ∧
      σ ⟨j₂.val, by omega⟩ ≠ σ ⟨j₂.val + 1, by omega⟩ := by
    have haux : ∀ d : ℕ, ∀ t : ℕ, t + d = m' + 2 → (ht : t < 1 + (m' + 1) + 1) → σ ⟨t, ht⟩ ≠ c →
        ∃ j : ℕ, ∃ _ : t ≤ j, ∃ _ : j < m' + 2, σ ⟨j, by omega⟩ ≠ σ ⟨j + 1, by omega⟩ := by
      intro d
      induction d with
      | zero =>
        intro t htd _ hst
        have htm : (⟨t, by omega⟩ : Fin (1 + (m' + 1) + 1)) = ⟨m' + 2, by omega⟩ :=
          Fin.ext (by change t = m' + 2; omega)
        rw [htm] at hst; exact absurd hright hst
      | succ d ih =>
        intro t htd ht hst
        by_cases hnext : σ ⟨t + 1, by omega⟩ = c
        · exact ⟨t, le_rfl, by omega, by rw [hnext]; exact hst⟩
        · obtain ⟨j, hj1, hj2, hjump⟩ := ih (t + 1) (by omega) (by omega) hnext
          exact ⟨j, by omega, hj2, hjump⟩
    obtain ⟨j, hj1, hj2, hjump⟩ := haux (m' + 2 - k.val) k.val (by omega) hk_lt_all hk
    exact ⟨⟨j, hj2⟩, hj1, hjump⟩
  obtain ⟨j₁, hj₁_lt, hj₁_wall⟩ := hleft_wall
  obtain ⟨j₂, hj₂_ge, hj₂_wall⟩ := hright_wall
  have hj12 : j₁ ≠ j₂ := fun heq => by rw [heq] at hj₁_lt; omega
  have hsub : ({j₁, j₂} : Finset (Fin (m' + 2))) ⊆
      Finset.univ.filter (fun j : Fin (m' + 2) =>
        σ ⟨j.val, by omega⟩ ≠ σ ⟨j.val + 1, by omega⟩) := by
    intro j hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj₁_wall⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj₂_wall⟩
  calc
    2 = ({j₁, j₂} : Finset (Fin (m' + 2))).card := (Finset.card_pair hj12).symm
    _ ≤ _ := Finset.card_le_card hsub

private theorem constProductState_ising_ground_and_gap (c : Fin 2) :
    IsGroundState classicalIsingFerromagnet (constProductState c) ∧
    2 ≤ bulkGap classicalIsingFerromagnet (constProductState c) := by
  have henergy : ∀ (a : ℤ) (m : ℕ) (X : LocalObs 2 m),
      (localEnergy classicalIsingFerromagnet (constProductState c) a m X).im = 0 ∧
      0 ≤ (localEnergy classicalIsingFerromagnet (constProductState c) a m X).re ∧
      2 * localVariance (constProductState c) a m X ≤
        (localEnergy classicalIsingFerromagnet (constProductState c) a m X).re := by
    intro a m X
    unfold localEnergy localCommutator localVariance constProductState
    dsimp only
    cases m with
    | zero =>
      have hvar0 : ((Xᴴ * X) (fun _ => c) (fun _ => c)).re - ‖X (fun _ => c) (fun _ => c)‖ ^ 2 = 0 := by
        have hmul : (Xᴴ * X) (fun _ => c) (fun _ => c) =
            star (X (fun _ => c) (fun _ => c)) * X (fun _ => c) (fun _ => c) := by
          simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
          rw [Finset.sum_eq_single (fun _ => c)]
          · intro σ _ hσ; exact absurd (Subsingleton.elim σ (fun _ => c)) hσ
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hmul, Complex.star_def, Complex.conj_mul']
        norm_cast; ring
      have h0e : ((shiftEmbed 1 0 1 X)ᴴ * ((0 : LocalObs 2 (1 + 0 + 1)) * shiftEmbed 1 0 1 X -
          shiftEmbed 1 0 1 X * (0 : LocalObs 2 (1 + 0 + 1)))) (fun _ => c) (fun _ => c) = 0 := by
        simp
      change (((shiftEmbed 1 0 1 X)ᴴ * ((0 : LocalObs 2 (1 + 0 + 1)) * shiftEmbed 1 0 1 X -
          shiftEmbed 1 0 1 X * (0 : LocalObs 2 (1 + 0 + 1)))) (fun _ => c) (fun _ => c)).im = 0 ∧
        0 ≤ (((shiftEmbed 1 0 1 X)ᴴ * ((0 : LocalObs 2 (1 + 0 + 1)) * shiftEmbed 1 0 1 X -
          shiftEmbed 1 0 1 X * (0 : LocalObs 2 (1 + 0 + 1)))) (fun _ => c) (fun _ => c)).re ∧
        2 * (((Xᴴ * X) (fun _ => c) (fun _ => c)).re - ‖X (fun _ => c) (fun _ => c)‖ ^ 2) ≤
          (((shiftEmbed 1 0 1 X)ᴴ * ((0 : LocalObs 2 (1 + 0 + 1)) * shiftEmbed 1 0 1 X -
          shiftEmbed 1 0 1 X * (0 : LocalObs 2 (1 + 0 + 1)))) (fun _ => c) (fun _ => c)).re
      rw [h0e, hvar0]; norm_num
    | succ m' =>
      set H : LocalObs 2 (1 + (m' + 1) + 1) := meetingHam classicalIsingFerromagnet (m' + 1)
      set Xe : LocalObs 2 (1 + (m' + 1) + 1) := shiftEmbed 1 (m' + 1) 1 X
      set σc : Fin (1 + (m' + 1) + 1) → Fin 2 := fun _ => c
      let E : (Fin (1 + (m' + 1) + 1) → Fin 2) → ℝ := fun σ =>
        ((Finset.univ.filter (fun j : Fin (m' + 2) =>
          σ ⟨j.val, by omega⟩ ≠ σ ⟨j.val + 1, by omega⟩)).card : ℝ)
      have hH_diag : ∀ σ τ, H σ τ = if σ = τ then (E σ : ℂ) else 0 := ising_meetingHam_diag m'
      have hE_c : E σc = 0 := by simp [E, σc]
      have hval : (Xeᴴ * (H * Xe - Xe * H)) σc σc =
          ∑ σ : Fin (1 + (m' + 1) + 1) → Fin 2, (E σ : ℂ) * (star (Xe σ σc) * Xe σ σc) := by
        rw [Matrix.mul_apply]
        refine Finset.sum_congr rfl (fun σ _ => ?_)
        rw [Matrix.conjTranspose_apply, Matrix.sub_apply]
        have h1 : (H * Xe) σ σc = (E σ : ℂ) * Xe σ σc := by
          rw [Matrix.mul_apply]
          rw [Finset.sum_eq_single σ]
          · rw [hH_diag σ σ]; simp
          · intro τ _ hτσ; rw [hH_diag σ τ]; simp [Ne.symm hτσ]
          · intro h; exact absurd (Finset.mem_univ σ) h
        have h2 : (Xe * H) σ σc = 0 := by
          rw [Matrix.mul_apply]
          refine Finset.sum_eq_zero (fun τ _ => ?_)
          rw [hH_diag τ σc]
          split_ifs with h
          · subst h; rw [hE_c]; simp
          · simp
        rw [h1, h2, sub_zero]; ring
      change ((Xeᴴ * (H * Xe - Xe * H)) σc σc).im = 0 ∧
        0 ≤ ((Xeᴴ * (H * Xe - Xe * H)) σc σc).re ∧
        2 * (((Xᴴ * X) (fun _ => c) (fun _ => c)).re - ‖X (fun _ => c) (fun _ => c)‖ ^ 2) ≤
          ((Xeᴴ * (H * Xe - Xe * H)) σc σc).re
      rw [hval]
      have hre_eq : (∑ σ : Fin (1 + (m' + 1) + 1) → Fin 2, (E σ : ℂ) * (star (Xe σ σc) * Xe σ σc)).re =
          ∑ σ : Fin (1 + (m' + 1) + 1) → Fin 2, E σ * ‖Xe σ σc‖ ^ 2 := by
        simp only [Complex.re_sum]
        refine Finset.sum_congr rfl (fun σ _ => by rw [Complex.star_def, Complex.conj_mul']; norm_cast)
      have him_eq : (∑ σ : Fin (1 + (m' + 1) + 1) → Fin 2, (E σ : ℂ) * (star (Xe σ σc) * Xe σ σc)).im = 0 := by
        simp only [Complex.im_sum]
        refine Finset.sum_eq_zero (fun σ _ => by rw [Complex.star_def, Complex.conj_mul']; norm_cast)
      have hsum_norm : ∑ σ : Fin (1 + (m' + 1) + 1) → Fin 2, ‖Xe σ σc‖ ^ 2 =
          ((Xᴴ * X) (fun _ => c) (fun _ => c)).re := by
        have h1 : (Xeᴴ * Xe) σc σc = (Xᴴ * X) (fun _ => c) (fun _ => c) := by
          simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Xe]
          let emb : (Fin (m' + 1) → Fin 2) → (Fin (1 + (m' + 1) + 1) → Fin 2) := fun μ k =>
            if hk : 1 ≤ k.val ∧ k.val < 1 + (m' + 1) then μ ⟨k.val - 1, by omega⟩ else c
          rw [← Finset.sum_subset (s₁ := Finset.univ.image emb) (Finset.subset_univ _)]
          · rw [Finset.sum_image]
            · refine Finset.sum_congr rfl (fun μ _ => ?_)
              have h1' : ∀ k : Fin (1 + (m' + 1) + 1), (k.val < 1 ∨ 1 + (m' + 1) ≤ k.val) → emb μ k = σc k := by
                intro k hk; dsimp only [emb, σc]; simp [show ¬ (1 ≤ k.val ∧ k.val < 1 + (m' + 1)) by omega]
              have hμeq : (fun j : Fin (m' + 1) => emb μ ⟨1 + j.val,
                  Nat.lt_of_lt_of_le (Nat.add_lt_add_left j.isLt 1) (Nat.le_add_right _ _)⟩) = μ := by
                ext j; dsimp only [emb]
                have hcond : 1 ≤ 1 + j.val ∧ 1 + j.val < 1 + (m' + 1) := ⟨by omega, by omega⟩
                simp only [hcond, and_self, ↓reduceDIte]
                have hfin : (⟨1 + j.val - 1, by omega⟩ : Fin (m' + 1)) = j := Fin.ext (by dsimp; omega)
                rw [hfin]
              have hsh : shiftEmbed 1 (m' + 1) 1 X (emb μ) σc = X μ (fun _ => c) := by
                change (if ∀ k : Fin (1 + (m' + 1) + 1), (k.val < 1 ∨ 1 + (m' + 1) ≤ k.val) → emb μ k = σc k then
                  X (fun j => emb μ ⟨1 + j.val, Nat.lt_of_lt_of_le (Nat.add_lt_add_left j.isLt 1) (Nat.le_add_right _ _)⟩)
                    (fun j => σc ⟨1 + j.val, Nat.lt_of_lt_of_le (Nat.add_lt_add_left j.isLt 1) (Nat.le_add_right _ _)⟩)
                else 0) = X μ (fun _ => c)
                rw [ite_eq_left_of_eq_true _ _ (eq_true h1'), hμeq]
              rw [hsh]
            · intro μ₁ _ μ₂ _ hEq; funext j
              have hval := congrFun hEq ⟨1 + j.val, by omega⟩
              dsimp only [emb] at hval
              have hcond : 1 ≤ 1 + j.val ∧ 1 + j.val < 1 + (m' + 1) := ⟨by omega, by omega⟩
              simp only [hcond, and_self, ↓reduceDIte] at hval
              have hfin : (⟨1 + j.val - 1, by omega⟩ : Fin (m' + 1)) = j := Fin.ext (by dsimp; omega)
              rw [hfin] at hval
              exact hval
          · intro μ _ hnot
            have hfail : ¬ (∀ k : Fin (1 + (m' + 1) + 1), (k.val < 1 ∨ 1 + (m' + 1) ≤ k.val) → μ k = σc k) := by
              intro hall; apply hnot
              refine Finset.mem_image.mpr ⟨fun j => μ ⟨1 + j.val, by omega⟩, Finset.mem_univ _, ?_⟩
              funext k; dsimp only [emb]; split_ifs with hk
              · congr 1; exact Fin.ext (by dsimp; omega)
              · exact (hall k (by omega)).symm
            have hsh0 : shiftEmbed 1 (m' + 1) 1 X μ σc = 0 := by
              change (if ∀ k : Fin (1 + (m' + 1) + 1), (k.val < 1 ∨ 1 + (m' + 1) ≤ k.val) → μ k = σc k then _ else 0) = 0
              rw [ite_eq_right (fun h => absurd h hfail)]
            rw [hsh0, star_zero, zero_mul]
        rw [← h1]
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum]
        refine Finset.sum_congr rfl (fun σ _ => by rw [Complex.star_def, Complex.conj_mul']; norm_cast)
      have hXesc : Xe σc σc = X (fun _ => c) (fun _ => c) := by simp [Xe, shiftEmbed, σc]
      refine ⟨him_eq, ?_, ?_⟩
      · rw [hre_eq]
        exact Finset.sum_nonneg (fun σ _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
      · rw [hre_eq, ← hsum_norm, ← hXesc]
        have hsplit : ∑ σ : Fin (1 + (m' + 1) + 1) → Fin 2, ‖Xe σ σc‖ ^ 2 =
            ‖Xe σc σc‖ ^ 2 + ∑ σ ∈ Finset.univ.erase σc, ‖Xe σ σc‖ ^ 2 :=
          (Finset.add_sum_erase Finset.univ (fun σ => ‖Xe σ σc‖ ^ 2) (Finset.mem_univ σc)).symm
        rw [hsplit, add_sub_cancel_left, Finset.mul_sum]
        have hsplitE : ∑ σ : Fin (1 + (m' + 1) + 1) → Fin 2, E σ * ‖Xe σ σc‖ ^ 2 =
            E σc * ‖Xe σc σc‖ ^ 2 + ∑ σ ∈ Finset.univ.erase σc, E σ * ‖Xe σ σc‖ ^ 2 :=
          (Finset.add_sum_erase Finset.univ (fun σ => E σ * ‖Xe σ σc‖ ^ 2) (Finset.mem_univ σc)).symm
        rw [hsplitE, hE_c, zero_mul, zero_add]
        refine Finset.sum_le_sum (fun σ hσ => ?_)
        have hne : σ ≠ σc := (Finset.mem_erase.mp hσ).1
        by_cases hXe0 : Xe σ σc = 0
        · simp [hXe0]
        · have hend : ∀ k : Fin (1 + (m' + 1) + 1), (k.val < 1 ∨ 1 + (m' + 1) ≤ k.val) → σ k = c := by
            by_contra hnot; apply hXe0
            change (if ∀ k : Fin (1 + (m' + 1) + 1), (k.val < 1 ∨ 1 + (m' + 1) ≤ k.val) → σ k = c then _ else 0) = 0
            rw [ite_eq_right (fun h => absurd h hnot)]
          have hleft : σ ⟨0, by omega⟩ = c := hend ⟨0, by omega⟩ (Or.inl Nat.zero_lt_one)
          have hright : σ ⟨m' + 2, by omega⟩ = c := hend ⟨m' + 2, by omega⟩ (Or.inr (by change 1 + (m' + 1) ≤ m' + 2; omega))
          have h2 : (2 : ℝ) ≤ E σ := by
            dsimp only [E]
            exact_mod_cast two_domain_walls hleft hright hne
          exact mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
  refine ⟨fun a m X => ⟨(henergy a m X).1, (henergy a m X).2.1⟩, ?_⟩
  unfold bulkGap
  let c' : Fin 2 := if c = 0 then 1 else 0
  have hcc' : c' ≠ c := by fin_cases c <;> decide
  let X₀ : LocalObs 2 1 := Matrix.single (fun _ => c') (fun _ => c) 1
  have hvar0_pos : 0 < localVariance (constProductState c) 0 1 X₀ := by
    have hX0 : X₀ (fun _ => c) (fun _ => c) = 0 := by
      have hneq : (fun _ : Fin 1 => c') ≠ (fun _ : Fin 1 => c) := fun h => hcc' (congrFun h 0)
      simp [X₀, hneq]
    have hX0sq : (X₀ᴴ * X₀) (fun _ => c) (fun _ => c) = 1 := by
      rw [Matrix.mul_apply]
      rw [Finset.sum_eq_single (fun _ => c')]
      · simp [X₀, Matrix.conjTranspose_apply]
      · intro σ _ hσ; simp [X₀, Matrix.conjTranspose_apply, Ne.symm hσ]
      · intro h; exact absurd (Finset.mem_univ _) h
    change ((X₀ᴴ * X₀) (fun _ => c) (fun _ => c)).re - ‖X₀ (fun _ => c) (fun _ => c)‖ ^ 2 > 0
    rw [hX0, hX0sq]; norm_num
  refine le_csInf ⟨_, 0, 1, X₀, hvar0_pos, rfl⟩ ?_
  rintro v ⟨a, m, X, hvar, rfl⟩
  exact (le_div_iff₀ hvar).mpr (henergy a m X).2.2

theorem classicalIsing_two_distinct_gapped_groundStates :
    ∃ ω₀ ω₁ : InfiniteLineState 2,
      ω₀ ≠ ω₁ ∧
      (∀ a a' m X, ω₀.eval a m X = ω₀.eval a' m X ∧ ω₁.eval a m X = ω₁.eval a' m X) ∧
      IsGroundState classicalIsingFerromagnet ω₀ ∧
      IsGroundState classicalIsingFerromagnet ω₁ ∧
      2 ≤ bulkGap classicalIsingFerromagnet ω₀ ∧
      2 ≤ bulkGap classicalIsingFerromagnet ω₁ := by
  have h0 := constProductState_ising_ground_and_gap 0
  have h1 := constProductState_ising_ground_and_gap 1
  have hne : constProductState 0 ≠ constProductState 1 := by
    intro heq
    have hval := congrArg (fun ω : InfiniteLineState 2 =>
      ω.eval 0 1 (Matrix.single (fun _ => 0) (fun _ => 0) 1)) heq
    simp [constProductState, Matrix.single_apply] at hval
    exact absurd (congrFun hval 0) (by decide)
  exact ⟨constProductState 0, constProductState 1, hne, fun _ _ _ _ => ⟨rfl, rfl⟩, h0.1, h1.1, h0.2, h1.2⟩

theorem classicalIsing_not_unique_groundState :
    ¬ HasUniqueGroundState classicalIsingFerromagnet := by
  obtain ⟨ω₀, ω₁, hne, _, h0, h1, _, _⟩ := classicalIsing_two_distinct_gapped_groundStates
  rintro ⟨ω, _, huniq⟩
  exact hne ((huniq ω₀ h0).trans (huniq ω₁ h1).symm)

end UniqueGroundState1DSpectralGap
