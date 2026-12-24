-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import UniqueGroundState1DSpectralGap.Joining.Defs
public import UniqueGroundState1DSpectralGap.Joining.RingBasics
public import UniqueGroundState1DSpectralGap.Proofs.Sec7_UCPAdmissibility

@[expose] public section

namespace UniqueGroundState1DSpectralGap

open scoped BigOperators Matrix ComplexOrder Kronecker
open Filter Topology

/-! # Windows of near-ground vectors of long rings -/

namespace Nearground

/-- Bounds on matrix units control a linear functional by the sum of the entry norms. -/
theorem norm_linearMap_le_entrySum {ι κ : Type*}
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (f : Matrix ι κ ℂ →ₗ[ℂ] ℂ) (τ : ℝ)
    (hf : ∀ i j, ‖f (Matrix.single i j 1)‖ ≤ τ)
    (A : Matrix ι κ ℂ) :
    ‖f A‖ ≤ τ * entrySum A := by
  classical
  have hA : A = ∑ i, ∑ j, A i j • Matrix.single i j (1 : ℂ) := by
    ext i j
    simp [Matrix.single, Matrix.sum_apply, Matrix.smul_apply, Pi.single_apply,
      smul_eq_mul, mul_ite]
    symm
    rw [Finset.sum_eq_single i]
    · simp
    · intro a ha hai
      simp [hai]
    · simp
  calc
    ‖f A‖ = ‖∑ i, ∑ j, A i j * f (Matrix.single i j 1)‖ := by
      conv_lhs => rw [hA]
      simp only [map_sum, map_smul, smul_eq_mul]
    _ ≤ ∑ i, ∑ j, ‖A i j * f (Matrix.single i j 1)‖ := by
      refine (norm_sum_le _ _).trans ?_
      exact Finset.sum_le_sum (fun i _ => norm_sum_le _ _)
    _ ≤ ∑ i, ∑ j, ‖A i j‖ * τ := by
      apply Finset.sum_le_sum
      intro i hi
      apply Finset.sum_le_sum
      intro j hj
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hf i j) (norm_nonneg _)
    _ = τ * entrySum A := by
      simp only [entrySum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      exact mul_comm _ _

private theorem applyUCPChoi_add_choi {ι κ : Type} [Fintype ι]
    (C D : ChoiMatrix ι κ) (A : Matrix ι ι ℂ) :
    applyUCPChoi (C + D) A = applyUCPChoi C A + applyUCPChoi D A := by
  ext i j
  simp only [applyUCPChoi, Matrix.add_apply, add_mul, Finset.sum_add_distrib]

private theorem embedRingWindow_offset_eq {d len n : ℕ}
    (a b : ℕ) (ha : a + len ≤ n) (hb : b + len ≤ n)
    (hab : a = b) (A : LocalObs d len) :
    embedRingWindow a ha A = embedRingWindow b hb A := by
  subst b
  rfl

private theorem mul_mulVec_assoc {ι : Type*} [Fintype ι]
    (A B : Matrix ι ι ℂ) (v : ι → ℂ) :
    (A * B) *ᵥ v = A *ᵥ (B *ᵥ v) := by
  classical
  funext i
  simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  apply Finset.sum_congr rfl
  intro k hk
  exact mul_assoc _ _ _

private theorem adjoint_mulVec {ι : Type*} [Fintype ι]
    (B : Matrix ι ι ℂ) (u v : ι → ℂ) :
    star u ⬝ᵥ (Bᴴ *ᵥ v) = star (B *ᵥ u) ⬝ᵥ v := by
  classical
  simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply,
    Pi.star_apply, star_sum, star_mul, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  ring

private theorem expectation_pullback {ι : Type*} [Fintype ι]
    (B H : Matrix ι ι ℂ) (ψ : ι → ℂ) :
    star ψ ⬝ᵥ ((Bᴴ * H * B) *ᵥ ψ) =
      star (B *ᵥ ψ) ⬝ᵥ (H *ᵥ (B *ᵥ ψ)) := by
  rw [mul_mulVec_assoc, mul_mulVec_assoc, adjoint_mulVec]

private theorem expectation_sum {ι η : Type*} [Fintype ι]
    (s : Finset η) (A : η → Matrix ι ι ℂ) (ψ : ι → ℂ) :
    star ψ ⬝ᵥ ((∑ k ∈ s, A k) *ᵥ ψ) =
      ∑ k ∈ s, star ψ ⬝ᵥ (A k *ᵥ ψ) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp [Matrix.mulVec, dotProduct]
  | @insert a s ha ih =>
      simp only [Finset.sum_insert ha, Matrix.add_mulVec, dotProduct_add, ih]

/-- A vector compression duplicated on the two diagonal output entries. -/
def scalarCompressionChoi {d len n : ℕ} (off : ℕ) (hbound : off + len ≤ n)
    (ψ : (Fin n → Fin d) → ℂ) :
    ChoiMatrix (Fin len → Fin d) (Fin 2) :=
  twoVecCompressionChoi off hbound
      (fun i : Fin 2 => if i = 0 then ψ else 0) +
    twoVecCompressionChoi off hbound
      (fun i : Fin 2 => if i = 1 then ψ else 0)

/-- Both diagonal entries of the scalar compression are the same vector expectation. -/
theorem applyUCPChoi_scalarCompressionChoi {d len n : ℕ}
    (off : ℕ) (hbound : off + len ≤ n)
    (ψ : (Fin n → Fin d) → ℂ) (A : LocalObs d len) (i j : Fin 2) :
    applyUCPChoi (scalarCompressionChoi off hbound ψ) A i j =
      if i = j then
        star ψ ⬝ᵥ (embedRingWindow off hbound A *ᵥ ψ)
      else 0 := by
  classical
  simp only [scalarCompressionChoi, applyUCPChoi_add_choi, Matrix.add_apply,
    applyUCPChoi_twoVecCompressionChoi]
  fin_cases i <;> fin_cases j <;> simp [dotProduct, Matrix.mulVec]

/-- A unit vector gives a unital completely positive scalar compression. -/
theorem scalarCompressionChoi_isUCPChoi {d len n : ℕ}
    (off : ℕ) (hbound : off + len ≤ n)
    {ψ : (Fin n → Fin d) → ℂ} (hψ : star ψ ⬝ᵥ ψ = 1) :
    IsUCPChoi (scalarCompressionChoi off hbound ψ) := by
  classical
  have hpos (v : Fin 2 → (Fin n → Fin d) → ℂ) :
      (twoVecCompressionChoi off hbound v).PosSemidef := by
    unfold twoVecCompressionChoi
    exact krausChoi_posSemidef _
  refine (isUCPChoi_iff_applyUCPChoi_one _).2 ⟨?_, ?_⟩
  · unfold scalarCompressionChoi
    exact (hpos _).add (hpos _)
  · ext i j
    rw [applyUCPChoi_scalarCompressionChoi]
    simp only [← embedSubinterval_eq_embedRingWindow, embedSubinterval_one,
      Matrix.one_mulVec, hψ, Matrix.one_apply]

/-- A unital local channel preserves the lower bound given by the ground energy. -/
private theorem ringGroundEnergy_le_channel
    (spec : SpinChainSpec) (n : ℕ) (hn : 1 ≤ n)
    (g : OnSiteSymmetry spec)
    {sub : ℕ} {η : Type*} [Fintype η]
    (off : ℕ) (hbound : off + sub ≤ n)
    (L : η → LocalObs spec.d sub)
    (hunital : ∑ s : η, (L s)ᴴ * L s = 1)
    (ψ : (Fin n → Fin spec.d) → ℂ)
    (hψ : star ψ ⬝ᵥ ψ = 1) :
    ringGroundEnergy spec n hn g ≤
      (star ψ ⬝ᵥ
        (applyChannelOnWindow off hbound L
          (ringHamiltonian spec n
            (Nat.lt_of_lt_of_le Nat.zero_lt_one hn) g) *ᵥ ψ)).re := by
  classical
  let B : η → LocalObs spec.d n :=
    fun s => embedRingWindow off hbound (L s)
  let H : LocalObs spec.d n :=
    ringHamiltonian spec n (Nat.lt_of_lt_of_le Nat.zero_lt_one hn) g
  have hB : ∑ s : η, (B s)ᴴ * B s = 1 := by
    have hu := applyChannelOnWindow_one off hbound hunital
    simpa only [applyChannelOnWindow, Matrix.mul_one, B] using hu
  have hsum :
      (∑ s : η, star (B s *ᵥ ψ) ⬝ᵥ (B s *ᵥ ψ)) = (1 : ℂ) := by
    calc
      _ = ∑ s : η, star ψ ⬝ᵥ (((B s)ᴴ * B s) *ᵥ ψ) := by
        apply Finset.sum_congr rfl
        intro s hs
        rw [mul_mulVec_assoc, adjoint_mulVec]
      _ = star ψ ⬝ᵥ ((∑ s : η, (B s)ᴴ * B s) *ᵥ ψ) :=
        (expectation_sum Finset.univ (fun s => (B s)ᴴ * B s) ψ).symm
      _ = 1 := by
        rw [hB, Matrix.one_mulVec, hψ]
  have hnorm :
      (∑ s : η, (star (B s *ᵥ ψ) ⬝ᵥ (B s *ᵥ ψ)).re) = 1 := by
    simpa using congrArg Complex.re hsum
  have hchan :
      (star ψ ⬝ᵥ (applyChannelOnWindow off hbound L H *ᵥ ψ)).re =
        ∑ s : η,
          (star (B s *ᵥ ψ) ⬝ᵥ (H *ᵥ (B s *ᵥ ψ))).re := by
    have hc :
        star ψ ⬝ᵥ (applyChannelOnWindow off hbound L H *ᵥ ψ) =
          ∑ s : η, star (B s *ᵥ ψ) ⬝ᵥ (H *ᵥ (B s *ᵥ ψ)) := by
      change
        star ψ ⬝ᵥ ((∑ s : η, (B s)ᴴ * H * B s) *ᵥ ψ) = _
      rw [expectation_sum]
      exact Finset.sum_congr rfl (fun s _ => expectation_pullback (B s) H ψ)
    simpa using congrArg Complex.re hc
  change ringGroundEnergy spec n hn g ≤
    (star ψ ⬝ᵥ (applyChannelOnWindow off hbound L H *ᵥ ψ)).re
  rw [hchan]
  calc
    ringGroundEnergy spec n hn g =
        ∑ s : η,
          ringGroundEnergy spec n hn g *
            (star (B s *ᵥ ψ) ⬝ᵥ (B s *ᵥ ψ)).re := by
      rw [← Finset.mul_sum, hnorm, mul_one]
    _ ≤ ∑ s : η,
        (star (B s *ᵥ ψ) ⬝ᵥ (H *ᵥ (B s *ᵥ ψ))).re := by
      apply Finset.sum_le_sum
      intro s hs
      exact ringGroundEnergy_mul_le spec n hn g (B s *ᵥ ψ)

private theorem applyChannelOnWindow_fintype_sum
    {d sub n : ℕ} {η ζ : Type*} [Fintype η] [Fintype ζ]
    (off : ℕ) (hbound : off + sub ≤ n)
    (L : η → LocalObs d sub) (A : ζ → LocalObs d n) :
    applyChannelOnWindow off hbound L (∑ x : ζ, A x) =
      ∑ x : ζ, applyChannelOnWindow off hbound L (A x) := by
  classical
  simp only [applyChannelOnWindow, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]

/-- A term not crossing the cut has no symmetry twist. -/
private theorem twistTerm_noWrap
    (spec : SpinChainSpec) (n : ℕ) (x : Fin n)
    (hbound : x.val + spec.r ≤ n) (g : OnSiteSymmetry spec) :
    twistTerm spec n x g = spec.p := by
  classical
  have hno (j : Fin spec.r) : ¬ n ≤ x.val + j.val := by
    have hj := j.isLt
    omega
  have hu : twistUnitary spec.r n x g.U = 1 := by
    ext σ τ
    by_cases hστ : σ = τ
    · subst τ
      simp [twistUnitary, hno]
    · simp only [twistUnitary, hno, ↓reduceIte, Matrix.one_apply, hστ]
      obtain ⟨j, hj⟩ := Function.ne_iff.mp hστ
      exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])
  simp [twistTerm, hu]

/-- A non-wrapping ring embedding is the usual interval embedding. -/
private theorem embedOnRing_noWrap
    {d r n : ℕ} (hn : 0 < n) (x : Fin n)
    (hbound : x.val + r ≤ n) (A : LocalObs d r) :
    embedOnRing hn x A = embedRingWindow x.val hbound A := by
  classical
  have hsite (j : Fin r) :
      ringSite n hn x j.val =
        (⟨x.val + j.val, by have hj := j.isLt; omega⟩ : Fin n) := by
    apply Fin.ext
    exact Nat.mod_eq_of_lt (by have hj := j.isLt; omega)
  have hout (k : Fin n) :
      (∀ j : Fin r, ringSite n hn x j.val ≠ k) ↔
        k.val < x.val ∨ x.val + r ≤ k.val := by
    constructor
    · intro hk
      by_contra hnot
      have hstart : x.val ≤ k.val := by omega
      let j : Fin r := ⟨k.val - x.val, by omega⟩
      apply hk j
      rw [hsite]
      apply Fin.ext
      dsimp only [j]
      omega
    · intro hk j hj
      have hv := congrArg Fin.val hj
      rw [hsite] at hv
      have hjlt := j.isLt
      dsimp only at hv
      omega
  ext σ τ
  rw [← embedSubinterval_eq_embedRingWindow]
  simp only [embedOnRing, embedSubinterval, hout]
  simp only [hsite]

/-- Only interaction terms meeting the channel window contribute to its energy change. -/
private theorem channel_ringHamiltonian_sub
    (spec : SpinChainSpec) (m : ℕ) (hrm : spec.r ≤ m)
    (n : ℕ) (hn : 1 ≤ n)
    (off : ℕ) (hI : off + (m + (2 * m + 1) + m) ≤ n)
    (hleft : spec.r ≤ off)
    (hright : off + (m + (2 * m + 1) + m) + spec.r ≤ n)
    (g : OnSiteSymmetry spec)
    {η : Type*} [Fintype η]
    (L : η → LocalObs spec.d (2 * m + 1))
    (hunital : ∑ s : η, (L s)ᴴ * L s = 1) :
    applyChannelOnWindow (off + m) (by omega) L
        (ringHamiltonian spec n (Nat.lt_of_lt_of_le Nat.zero_lt_one hn) g) -
      ringHamiltonian spec n (Nat.lt_of_lt_of_le Nat.zero_lt_one hn) g =
    embedRingWindow off hI
      (extendChannelId (krausChoi L)
          (meetingHamOnI spec.d spec.r m spec.hr hrm spec.p) -
        meetingHamOnI spec.d spec.r m spec.hr hrm spec.p) := by
  classical
  have hn0 : 0 < n := Nat.lt_of_lt_of_le Nat.zero_lt_one hn
  have hsr : 1 ≤ spec.r := spec.hr
  have hrn : spec.r ≤ n := by omega
  let start : ℕ := off + (m - (spec.r - 1))
  let xj : Fin (2 * m + spec.r) → Fin n := fun j =>
    ⟨start + j.val, by
      have hj := j.isLt
      dsimp only [start]
      omega⟩
  let T : Fin n → LocalObs spec.d n := fun x =>
    embedOnRing hn0 x (twistTerm spec n x g)
  let D : Fin n → LocalObs spec.d n := fun x =>
    applyChannelOnWindow (off + m) (by omega) L (T x) - T x

  have hxj_inj : Function.Injective xj := by
    intro a b hab
    apply Fin.ext
    have hv := congrArg Fin.val hab
    dsimp only [xj] at hv
    omega

  have hxj_nowrap (j : Fin (2 * m + spec.r)) :
      (xj j).val + spec.r ≤ n := by
    have hj := j.isLt
    dsimp only [xj, start]
    omega

  have hterm (j : Fin (2 * m + spec.r)) :
      T (xj j) =
        embedRingWindow off hI
          (embedSubinterval (m - (spec.r - 1) + j.val)
            (commOnI_bound spec.hr hrm j) spec.p) := by
    dsimp only [T]
    rw [twistTerm_noWrap spec n (xj j) (hxj_nowrap j) g,
      embedOnRing_noWrap hn0 (xj j) (hxj_nowrap j)]
    have hoff :
        (xj j).val = off + (m - (spec.r - 1) + j.val) := by
      dsimp only [xj, start]
      omega
    simp only [← embedSubinterval_eq_embedRingWindow, embedSubinterval_comp]
    ext σ τ
    simp only [embedSubinterval, hoff]

  have hinside :
      (∑ j : Fin (2 * m + spec.r), T (xj j)) =
        embedRingWindow off hI
          (meetingHamOnI spec.d spec.r m spec.hr hrm spec.p) := by
    rw [meetingHamOnI, embedRingWindow_sum]
    exact Finset.sum_congr rfl (fun j _ => hterm j)

  have hdisj (x : Fin n) (hx : x ∉ Finset.univ.image xj) :
      ∀ (j : Fin spec.r) (i : Fin (2 * m + 1)),
        (ringSite n hn0 x j.val).val ≠ off + m + i.val := by
    intro j i heq
    have hxlt := x.isLt
    have hjlt := j.isLt
    have hilt := i.isLt
    change (x.val + j.val) % n = off + m + i.val at heq
    by_cases hwrap : x.val + j.val < n
    · rw [Nat.mod_eq_of_lt hwrap] at heq
      have hstart : start ≤ x.val := by
        dsimp only [start]
        omega
      have hstop : x.val < start + (2 * m + spec.r) := by
        dsimp only [start]
        omega
      apply hx
      refine Finset.mem_image.2
        ⟨⟨x.val - start, by omega⟩, Finset.mem_univ _, ?_⟩
      apply Fin.ext
      dsimp only [xj]
      omega
    · have hmod :
          (x.val + j.val) % n = x.val + j.val - n := by
        have hlt_sub : x.val + j.val - n < n := by omega
        calc
          (x.val + j.val) % n =
              ((x.val + j.val - n) + n) % n := by
            congr 1
            omega
          _ = (x.val + j.val - n) % n := Nat.add_mod_right _ _
          _ = x.val + j.val - n := Nat.mod_eq_of_lt hlt_sub
      rw [hmod] at heq
      omega

  have hD_zero (x : Fin n) (hx : x ∉ Finset.univ.image xj) :
      D x = 0 := by
    change applyChannelOnWindow (off + m) (by omega) L (T x) - T x = 0
    apply sub_eq_zero.mpr
    apply applyChannelOnWindow_eq_self_of_comm (off + m) (by omega) hunital
    intro s
    exact embedOnRing_comm_embedRingWindow_of_disjoint hn0 x
      (off + m) (by omega) (hdisj x hx) (twistTerm spec n x g) (L s)

  have hsum :
      (∑ x : Fin n, D x) =
        ∑ j : Fin (2 * m + spec.r), D (xj j) := by
    calc
      _ = ∑ x ∈ Finset.univ.image xj, D x := by
        symm
        apply Finset.sum_subset (Finset.subset_univ _)
        intro x hx hxnot
        exact hD_zero x hxnot
      _ = ∑ j : Fin (2 * m + spec.r), D (xj j) := by
        rw [Finset.sum_image]
        intro a ha b hb hab
        exact hxj_inj hab

  calc
    _ = ∑ x : Fin n, D x := by
      change
        applyChannelOnWindow (off + m) (by omega) L (∑ x : Fin n, T x) -
          (∑ x : Fin n, T x) = _
      simp only [D, applyChannelOnWindow_fintype_sum, Finset.sum_sub_distrib]
    _ = ∑ j : Fin (2 * m + spec.r), D (xj j) := hsum
    _ =
        applyChannelOnWindow (off + m) (by omega) L
            (∑ j : Fin (2 * m + spec.r), T (xj j)) -
          (∑ j : Fin (2 * m + spec.r), T (xj j)) := by
      simp only [D, applyChannelOnWindow_fintype_sum, Finset.sum_sub_distrib]
    _ =
        applyChannelOnWindow (off + m) (by omega) L
            (embedRingWindow off hI
              (meetingHamOnI spec.d spec.r m spec.hr hrm spec.p)) -
          embedRingWindow off hI
            (meetingHamOnI spec.d spec.r m spec.hr hrm spec.p) := by
      rw [hinside]
    _ = _ := by
      rw [applyChannelOnWindow_embedRingWindow_inner, embedRingWindow_sub]

/-- A local channel can lower the energy of a near-ground vector by at most its
excess above the ground energy. -/
theorem scalarCompressionChoi_admissible
    (spec : SpinChainSpec) (m : ℕ) (hrm : spec.r ≤ m)
    (n : ℕ) (hn : 1 ≤ n)
    (off : ℕ) (hI : off + (m + (2 * m + 1) + m) ≤ n)
    (hleft : spec.r ≤ off)
    (hright : off + (m + (2 * m + 1) + m) + spec.r ≤ n)
    (g : OnSiteSymmetry spec) (ψ : (Fin n → Fin spec.d) → ℂ)
    (hψ : star ψ ⬝ᵥ ψ = 1)
    (henergy :
      (star ψ ⬝ᵥ
        (ringHamiltonian spec n (Nat.lt_of_lt_of_le Nat.zero_lt_one hn) g *ᵥ ψ)).re ≤
          ringGroundEnergy spec n hn g + 1 / (m : ℝ)) :
    AdmissibleNu spec.d spec.r m spec.hr hrm spec.p 1
      (scalarCompressionChoi off hI ψ) := by
  classical
  refine ⟨scalarCompressionChoi_isUCPChoi off hI hψ, ?_⟩
  intro i C_T hC_T
  obtain ⟨L, hL, hunital, _⟩ := exists_kraus_of_isUCPChoi hC_T
  rw [applyUCPChoi_scalarCompressionChoi, if_pos rfl]
  have hchange :=
    channel_ringHamiltonian_sub spec m hrm n hn off hI hleft hright g L hunital
  rw [hL] at hchange
  rw [← hchange, Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re]
  have hlower :=
    ringGroundEnergy_le_channel spec n hn g
      (off + m) (by omega) L hunital ψ hψ
  linarith

/-- Uniform local approximation tested only on matrix units. -/
theorem nearGround_window_matrixUnits
    (spec : SpinChainSpec) (ω : InfiniteLineState spec.d) (hω : IsGroundState spec ω)
    (huniq : HasUniqueGroundState spec) (K : ℕ) (τ : ℝ) (hτ : 0 < τ) :
    ∃ M : ℕ, 0 < M ∧
      ∀ (n : ℕ) (hn : 1 ≤ n) (o : ℕ) (h : o + (2 * K + 1) ≤ n),
        M ≤ o → o + (2 * K + 1) + M ≤ n →
        ∀ (g : OnSiteSymmetry spec) (ψ : (Fin n → Fin spec.d) → ℂ),
          star ψ ⬝ᵥ ψ = 1 →
          (star ψ ⬝ᵥ
            (ringHamiltonian spec n (Nat.lt_of_lt_of_le Nat.zero_lt_one hn) g *ᵥ ψ)).re ≤
              ringGroundEnergy spec n hn g + 1 / (M : ℝ) →
          ∀ σ σ' : Fin (2 * K + 1) → Fin spec.d,
            ‖star ψ ⬝ᵥ
                (embedRingWindow o h (Matrix.single σ σ' 1) *ᵥ ψ) -
              ω.eval (-(K : ℤ)) (2 * K + 1) (Matrix.single σ σ' 1)‖ ≤ τ := by
  classical
  by_contra hneg
  push_neg at hneg
  let m : ℕ → ℕ := fun k => k + spec.r + K + 1
  let M : ℕ → ℕ := fun k => 4 * m k + 2 * spec.r + 1
  have hfail := fun k : ℕ => hneg (M k) (by dsimp only [M]; omega)
  choose n hn o h hleft hright g ψ hψ henergy σ σ' hbad using hfail

  have hm_ge (k : ℕ) : spec.r ≤ m k := by
    dsimp only [m]
    omega
  have hmK (k : ℕ) : K ≤ m k := by
    dsimp only [m]
    omega
  have hm_top : Tendsto m atTop atTop := by
    refine tendsto_atTop.2 ?_
    intro b
    refine Filter.eventually_atTop.2 ⟨b, ?_⟩
    intro k hk
    dsimp only [m]
    omega

  let off : ℕ → ℕ := fun k => o k + K - 2 * m k
  have hleftI (k : ℕ) : spec.r ≤ off k := by
    have hL := hleft k
    dsimp only [M] at hL
    dsimp only [off]
    omega
  have hrightI (k : ℕ) :
      off k + (m k + (2 * m k + 1) + m k) + spec.r ≤ n k := by
    have hL := hleft k
    have hR := hright k
    dsimp only [M] at hL hR
    dsimp only [off]
    omega
  have hI (k : ℕ) :
      off k + (m k + (2 * m k + 1) + m k) ≤ n k := by
    have hR := hrightI k
    omega
  have henergy' (k : ℕ) :
      (star (ψ k) ⬝ᵥ
        (ringHamiltonian spec (n k)
          (Nat.lt_of_lt_of_le Nat.zero_lt_one (hn k)) (g k) *ᵥ ψ k)).re ≤
        ringGroundEnergy spec (n k) (hn k) (g k) + 1 / (m k : ℝ) := by
    have hm_pos_nat : 0 < m k := by
      have hge := hm_ge k
      have hr := spec.hr
      omega
    have hm_pos : (0 : ℝ) < (m k : ℝ) := by
      exact_mod_cast hm_pos_nat
    have hmM_nat : m k ≤ M k := by
      dsimp only [M]
      omega
    have hmM : (m k : ℝ) ≤ (M k : ℝ) := by
      exact_mod_cast hmM_nat
    have hdiv : 1 / (M k : ℝ) ≤ 1 / (m k : ℝ) :=
      one_div_le_one_div_of_le hm_pos hmM
    linarith [henergy k]

  let νSeq :
      ∀ k, ChoiMatrix (Fin (m k + (2 * m k + 1) + m k) → Fin spec.d) (Fin 2) :=
    fun k => scalarCompressionChoi (off k) (hI k) (ψ k)
  have hν_adm (k : ℕ) :
      AdmissibleNu spec.d spec.r (m k) spec.hr (hm_ge k) spec.p 1 (νSeq k) := by
    exact scalarCompressionChoi_admissible spec (m k) (hm_ge k)
      (n k) (hn k) (off k) (hI k) (hleftI k) (hrightI k)
      (g k) (ψ k) (hψ k) (henergy' k)

  obtain ⟨φ, ν_inf, _, hlimit, hgs0, _⟩ :=
    nu_limit_diagonals_groundState spec 1 m hm_ge hm_top
      (fun _ => spec.p) tendsto_const_nhds νSeq hν_adm
  have hdiag : ν_inf.diagState 0 = ω := by
    obtain ⟨ω₀, _, h_unique⟩ := huniq
    exact (h_unique _ hgs0).trans (h_unique _ hω).symm

  have hcompression (k : ℕ) (B : LocalObs spec.d (2 * K + 1)) :
      applyUCPChoi (νSeq k)
          (embedSubinterval (2 * m k - K) (by have := hmK k; omega) B) 0 0 =
        star (ψ k) ⬝ᵥ (embedRingWindow (o k) (h k) B *ᵥ ψ k) := by
    change
      applyUCPChoi (scalarCompressionChoi (off k) (hI k) (ψ k))
          (embedSubinterval (2 * m k - K) (by have := hmK k; omega) B) 0 0 = _
    rw [applyUCPChoi_scalarCompressionChoi]
    simp only [ite_true]
    have hoff : off k + (2 * m k - K) = o k := by
      have hL := hleft k
      have hK := hmK k
      dsimp only [M] at hL
      dsimp only [off]
      omega
    have hemb :=
      embedRingWindow_offset_eq
        (off k + (2 * m k - K)) (o k)
        (by have := hI k; have := hmK k; omega)
        (h k) hoff B
    rw [← embedSubinterval_eq_embedRingWindow, embedSubinterval_comp]
    simp only [embedSubinterval_eq_embedRingWindow]
    rw [hemb]

  have heval (B : LocalObs spec.d (2 * K + 1)) :
      Tendsto
        (fun k =>
          star (ψ (φ k)) ⬝ᵥ
            (embedRingWindow (o (φ k)) (h (φ k)) B *ᵥ ψ (φ k)))
        atTop (nhds (ω.eval (-(K : ℤ)) (2 * K + 1) B)) := by
    have hlim := hlimit K B
    have hlim0 := (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hlim 0)) 0
    have hvalue :
        ν_inf.eval (-(K : ℤ)) (2 * K + 1) B 0 0 =
          ω.eval (-(K : ℤ)) (2 * K + 1) B := by
      rw [← MatrixValuedLineMap.diagState_eval, hdiag]
    rw [hvalue] at hlim0
    convert hlim0 using 1
    funext k
    rw [dif_pos (hmK (φ k))]
    exact (hcompression (φ k) B).symm

  have hsmall (a b : Fin (2 * K + 1) → Fin spec.d) :
      ∀ᶠ k : ℕ in atTop,
        ‖star (ψ (φ k)) ⬝ᵥ
              (embedRingWindow (o (φ k)) (h (φ k)) (Matrix.single a b 1) *ᵥ
                ψ (φ k)) -
            ω.eval (-(K : ℤ)) (2 * K + 1) (Matrix.single a b 1)‖ < τ := by
    simpa only [dist_eq_norm] using
      (Metric.tendsto_nhds.1 (heval (Matrix.single a b 1))) τ hτ
  have hall :
      ∀ᶠ k : ℕ in atTop,
        ∀ a b : Fin (2 * K + 1) → Fin spec.d,
          ‖star (ψ (φ k)) ⬝ᵥ
                (embedRingWindow (o (φ k)) (h (φ k)) (Matrix.single a b 1) *ᵥ
                  ψ (φ k)) -
              ω.eval (-(K : ℤ)) (2 * K + 1) (Matrix.single a b 1)‖ < τ :=
    Filter.eventually_all.2
      (fun a => Filter.eventually_all.2 (fun b => hsmall a b))
  obtain ⟨k, hk⟩ := hall.exists
  exact lt_asymm (hbad (φ k)) (hk (σ (φ k)) (σ' (φ k)))

end Nearground

/-- A vector of a long ring whose energy is close to the ground energy looks like `ω` in every window far from the twist. -/
theorem nearGround_window (spec : SpinChainSpec) (ω : InfiniteLineState spec.d) (hω : IsGroundState spec ω)
    (huniq : HasUniqueGroundState spec) (K : ℕ) (τ : ℝ) (hτ : 0 < τ) :
    ∃ M : ℕ, 0 < M ∧ ∀ (n : ℕ) (hn : 1 ≤ n) (o : ℕ) (h : o + (2 * K + 1) ≤ n), M ≤ o → o + (2 * K + 1) + M ≤ n →
      ∀ (g : OnSiteSymmetry spec) (ψ : (Fin n → Fin spec.d) → ℂ), star ψ ⬝ᵥ ψ = 1 →
        (star ψ ⬝ᵥ (ringHamiltonian spec n (Nat.lt_of_lt_of_le Nat.zero_lt_one hn) g *ᵥ ψ)).re ≤
          ringGroundEnergy spec n hn g + 1 / (M : ℝ) →
        ∀ A : LocalObs spec.d (2 * K + 1),
          ‖star ψ ⬝ᵥ (embedRingWindow o h A *ᵥ ψ) - ω.eval (-(K : ℤ)) (2 * K + 1) A‖ ≤ τ * entrySum A := by
  classical
  obtain ⟨M, hM, hwindow⟩ :=
    Nearground.nearGround_window_matrixUnits spec ω hω huniq K τ hτ
  refine ⟨M, hM, ?_⟩
  intro n hn o h hleft hright g ψ hψ henergy A
  let C := twoVecCompressionChoi o h (fun _ : Fin 2 => ψ)
  let F : LocalObs spec.d (2 * K + 1) →ₗ[ℂ] ℂ :=
    { toFun := fun B =>
        applyUCPChoi C B 0 0 - ω.eval (-(K : ℤ)) (2 * K + 1) B
      map_add' := by
        intro B D
        rw [applyUCPChoi_add, ω.map_add]
        change
          (applyUCPChoi C B 0 0 + applyUCPChoi C D 0 0) -
              (ω.eval (-(K : ℤ)) (2 * K + 1) B +
                ω.eval (-(K : ℤ)) (2 * K + 1) D) =
            (applyUCPChoi C B 0 0 - ω.eval (-(K : ℤ)) (2 * K + 1) B) +
              (applyUCPChoi C D 0 0 - ω.eval (-(K : ℤ)) (2 * K + 1) D)
        ring
      map_smul' := by
        intro c B
        rw [applyUCPChoi_smul, ω.map_smul]
        change
          c * applyUCPChoi C B 0 0 -
              c * ω.eval (-(K : ℤ)) (2 * K + 1) B =
            c * (applyUCPChoi C B 0 0 -
              ω.eval (-(K : ℤ)) (2 * K + 1) B)
        ring }
  have hF (B : LocalObs spec.d (2 * K + 1)) :
      F B =
        star ψ ⬝ᵥ (embedRingWindow o h B *ᵥ ψ) -
          ω.eval (-(K : ℤ)) (2 * K + 1) B := by
    change
      applyUCPChoi (twoVecCompressionChoi o h (fun _ : Fin 2 => ψ)) B 0 0 -
          ω.eval (-(K : ℤ)) (2 * K + 1) B = _
    rw [applyUCPChoi_twoVecCompressionChoi]
  have hunit (σ σ' : Fin (2 * K + 1) → Fin spec.d) :
      ‖F (Matrix.single σ σ' 1)‖ ≤ τ := by
    rw [hF]
    exact hwindow n hn o h hleft hright g ψ hψ henergy σ σ'
  have hbound := Nearground.norm_linearMap_le_entrySum F τ hunit A
  rw [hF] at hbound
  exact hbound

end UniqueGroundState1DSpectralGap
