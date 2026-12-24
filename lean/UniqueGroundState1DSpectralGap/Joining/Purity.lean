-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import UniqueGroundState1DSpectralGap.Joining.AdBound
public import UniqueGroundState1DSpectralGap.Joining.CarriedCore
public import UniqueGroundState1DSpectralGap.Joining.PolyApprox
public import UniqueGroundState1DSpectralGap.Joining.ProductState
public import UniqueGroundState1DSpectralGap.Joining.RingBasics
public import UniqueGroundState1DSpectralGap.Joining.SpectralCut
public import UniqueGroundState1DSpectralGap.Joining.Transfer
public import UniqueGroundState1DSpectralGap.Proofs.Sec3_ReconnectionMath
public import UniqueGroundState1DSpectralGap.Proofs.Sec7_UCPAdmissibility
public import Mathlib.Analysis.CStarAlgebra.Matrix

@[expose] public section

namespace UniqueGroundState1DSpectralGap

open scoped BigOperators Matrix ComplexOrder Kronecker
open Filter Topology

/-! # The unique gapped ground state is pure -/

namespace Purity2

/-! ### Iterated commutators applied to an eigenvector -/

section Algebra
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The commutator with a fixed matrix. -/
def comm (H B : Matrix ι ι ℂ) : Matrix ι ι ℂ := H * B - B * H

theorem iterate_comm_mulVec {H : Matrix ι ι ℂ} (X : Matrix ι ι ℂ) {E : ℝ} {ψ : ι → ℂ}
    (hψ : H *ᵥ ψ = (E : ℂ) • ψ) (i : ℕ) :
    ((comm H)^[i] X) *ᵥ ψ = (H - (E : ℂ) • (1 : Matrix ι ι ℂ)) ^ i *ᵥ (X *ᵥ ψ) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply', pow_succ', ← Matrix.mulVec_mulVec, ← ih]
    simp only [comm, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, hψ, Matrix.mulVec_smul, Matrix.smul_mulVec,
      Matrix.one_mulVec]

theorem iterate_comm_conjTranspose_mulVec {H : Matrix ι ι ℂ} (hH : Hᴴ = H) (X : Matrix ι ι ℂ) {E : ℝ} {ψ : ι → ℂ}
    (hψ : H *ᵥ ψ = (E : ℂ) • ψ) (i : ℕ) :
    ((comm H)^[i] X)ᴴ *ᵥ ψ = (-(H - (E : ℂ) • (1 : Matrix ι ι ℂ))) ^ i *ᵥ (Xᴴ *ᵥ ψ) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply', pow_succ', ← Matrix.mulVec_mulVec, ← ih]
    simp only [comm, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, hH, Matrix.sub_mulVec, Matrix.neg_mulVec,
      ← Matrix.mulVec_mulVec, hψ, Matrix.mulVec_smul, Matrix.smul_mulVec, Matrix.one_mulVec, neg_sub]

theorem aeval_mulVec (A : Matrix ι ι ℂ) (P : Polynomial ℝ) (v : ι → ℂ) :
    Polynomial.aeval A P *ᵥ v = ∑ i : Fin (P.natDegree + 1), ((P.coeff i.val : ℝ) : ℂ) • (A ^ i.val *ᵥ v) := by
  rw [Polynomial.aeval_eq_sum_range, Finset.sum_range, Matrix.sum_mulVec]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Matrix.smul_mulVec]
  congr 1

theorem vecNorm_neg_pow_mulVec (A : Matrix ι ι ℂ) (i : ℕ) (v : ι → ℂ) :
    vecNorm ((-A) ^ i *ᵥ v) = vecNorm (A ^ i *ᵥ v) := by
  rcases neg_one_pow_eq_or (Matrix ι ι ℂ) i with h | h
  · rw [neg_pow, h, one_mul]
  · rw [neg_pow, h, neg_one_mul, Matrix.neg_mulVec]
    exact norm_neg (WithLp.toLp 2 (A ^ i *ᵥ v) : EuclideanSpace ℂ ι)

end Algebra

/-! ### The operator norm -/

section Norm
open scoped Matrix.Norms.L2Operator

theorem vecNorm_mulVec_le_norm {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) (v : ι → ℂ) :
    vecNorm (A *ᵥ v) ≤ ‖A‖ * vecNorm v :=
  Matrix.l2_opNorm_mulVec A (WithLp.toLp 2 v)

theorem norm_le_of_vecNorm {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) (c : ℝ) (hc : 0 ≤ c)
    (h : ∀ v, vecNorm (A *ᵥ v) ≤ c * vecNorm v) : ‖A‖ ≤ c := by
  rw [Matrix.l2_opNorm_def]
  exact ContinuousLinearMap.opNorm_le_bound _ hc fun v => h v.ofLp

theorem norm_siteOp_le {d : ℕ} {U V : Type*} [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V] {f : U → V}
    (hf : Function.Injective f) (A : Matrix (U → Fin d) (U → Fin d) ℂ) : ‖siteOp f A‖ ≤ entrySum A :=
  norm_le_of_vecNorm _ _ (entrySum_nonneg A)
    (vecNorm_siteOp_mulVec_le hf A fun u => vecNorm_mulVec_le_entrySum A u)

theorem embedRingWindow_eq_siteOp {d len n : ℕ} (o : ℕ) (h : o + len ≤ n) (A : LocalObs d len) :
    embedRingWindow o h A = siteOp (Joinring.shift o h) A := by
  rw [← embedSubinterval_eq_embedRingWindow, Joinring.embedSubinterval_eq]

theorem norm_embedRingWindow_le {d len n : ℕ} (o : ℕ) (h : o + len ≤ n) (A : LocalObs d len) :
    ‖embedRingWindow o h A‖ ≤ entrySum A := by
  rw [embedRingWindow_eq_siteOp]
  exact norm_siteOp_le (Joinring.shift_injective o h) A

/-! ### The terms of the Hamiltonian of a ring -/

theorem ringSite_inj_right {r n : ℕ} (hn : 0 < n) (hr : r ≤ n) (x : Fin n) :
    Function.Injective fun j : Fin r => ringSite n hn x j.val := by
  intro i j hij
  have h1 : (x.val + i.val) % n = (x.val + j.val) % n := congrArg Fin.val hij
  have h2 : i.val ≡ j.val [MOD n] := Nat.ModEq.add_left_cancel' x.val h1
  exact Fin.ext (Nat.ModEq.eq_of_lt_of_lt h2 (by omega) (by omega))

theorem ringSite_inj_left {n : ℕ} (hn : 0 < n) (j : ℕ) : Function.Injective fun x : Fin n => ringSite n hn x j := by
  intro x y hxy
  have h1 : (x.val + j) % n = (y.val + j) % n := congrArg Fin.val hxy
  have h2 : x.val ≡ y.val [MOD n] := Nat.ModEq.add_right_cancel' j h1
  exact Fin.ext (Nat.ModEq.eq_of_lt_of_lt h2 x.isLt y.isLt)

theorem ringHamiltonian_one (spec : SpinChainSpec) (n : ℕ) (hn : 0 < n) :
    ringHamiltonian spec n hn (OnSiteSymmetry.one spec) = ∑ x : Fin n, embedOnRing hn x spec.p := by
  unfold ringHamiltonian
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Joinring.twistTerm_eq_p spec _ x fun _ _ => rfl]

/-- The sites of the term that starts at `x`. -/
def arc (r n : ℕ) (hn : 0 < n) (x : Fin n) : Finset (Fin n) :=
  Finset.univ.image fun j : Fin r => ringSite n hn x j.val

theorem mem_arc {r n : ℕ} {hn : 0 < n} {x s : Fin n} : s ∈ arc r n hn x ↔ ∃ j : Fin r, ringSite n hn x j.val = s := by
  simp [arc]

theorem arc_card_le (r n : ℕ) (hn : 0 < n) (x : Fin n) : (arc r n hn x).card ≤ r :=
  Finset.card_image_le.trans (by simp)

theorem arc_degree_le (r n : ℕ) (hn : 0 < n) (s : Fin n) :
    (Finset.univ.filter fun x => s ∈ arc r n hn x).card ≤ r := by
  have hsub : (Finset.univ.filter fun x => s ∈ arc r n hn x) ⊆
      Finset.univ.biUnion fun j : Fin r => Finset.univ.filter fun x => ringSite n hn x j.val = s := by
    intro x hx
    obtain ⟨j, hj⟩ := mem_arc.mp (Finset.mem_filter.mp hx).2
    exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
  refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
  refine (Finset.sum_le_sum (g := fun _ => 1) fun j _ => ?_).trans (by simp)
  refine Finset.card_le_one.mpr fun x hx y hy => ?_
  exact ringSite_inj_left hn j.val ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm)

theorem range_ringSite (r n : ℕ) (hn : 0 < n) (x : Fin n) :
    Set.range (fun j : Fin r => ringSite n hn x j.val) = (arc r n hn x : Set (Fin n)) := by
  ext s
  simp [arc]

/-- The iterated commutators of the Hamiltonian of a ring with a local operator grow at most like `C c^i i!`, with
constants that do not depend on the ring. -/
theorem norm_iterate_ring_comm_le (spec : SpinChainSpec) (n : ℕ) (hn : 0 < n) (hr : spec.r ≤ n) {m : ℕ} (o : ℕ)
    (h : o + m ≤ n) (x : LocalObs spec.d m) (i : ℕ) :
    ‖(comm (ringHamiltonian spec n hn (OnSiteSymmetry.one spec)))^[i] (embedRingWindow o h x)‖ ≤
      entrySum x * 2 ^ m * (4 * entrySum spec.p * (spec.r : ℝ) ^ 2) ^ i * (i.factorial : ℝ) := by
  have h1 := norm_iterate_commutator_le (fun z : Fin n => embedOnRing hn z spec.p) (arc spec.r n hn) spec.r
    (entrySum spec.p) (entrySum_nonneg _)
    (fun z => by
      rw [Joinring.embedOnRing_eq]
      exact norm_siteOp_le (ringSite_inj_right hn hr z) _)
    (arc_card_le _ _ hn) (arc_degree_le _ _ hn)
    (fun z w hzw => by
      change _ * _ = _ * _
      rw [Joinring.embedOnRing_eq, Joinring.embedOnRing_eq]
      refine Joinring.siteOp_comm_of_disjoint ?_ _ _
      rw [range_ringSite, range_ringSite]
      exact Finset.disjoint_coe.mpr hzw)
    (embedRingWindow o h x) (Finset.univ.image (Joinring.shift o h))
    (fun z hz => by
      change _ * _ = _ * _
      rw [Joinring.embedOnRing_eq, embedRingWindow_eq_siteOp]
      refine Joinring.siteOp_comm_of_disjoint ?_ _ _
      have h2 : Set.range (Joinring.shift o h) = ((Finset.univ.image (Joinring.shift o h) : Finset (Fin n)) : Set (Fin n)) := by
        simp
      rw [range_ringSite, h2]
      exact Finset.disjoint_coe.mpr hz) i
  have hcard : (Finset.univ.image (Joinring.shift o h) : Finset (Fin n)).card = m := by
    rw [Finset.card_image_of_injective _ (Joinring.shift_injective o h), Finset.card_univ, Fintype.card_fin]
  rw [hcard] at h1
  rw [ringHamiltonian_one]
  refine h1.trans ?_
  have h3 := prod_commutator_bound_le (entrySum spec.p) (entrySum_nonneg _) spec.r m spec.hr i
  refine (mul_le_mul (norm_embedRingWindow_le o h x) h3 ?_ (entrySum_nonneg x)).trans (le_of_eq (by ring))
  exact Finset.prod_nonneg fun j _ => by have := entrySum_nonneg spec.p; positivity

end Norm

/-! ### Iterated commutators on the line -/

section Line
variable (spec : SpinChainSpec) {m : ℕ}

/-- The length of the window of the `i`-th commutator. -/
def lenIt (m : ℕ) : ℕ → ℕ
  | 0 => m
  | i + 1 => (spec.r - 1) + lenIt m i + (spec.r - 1)

/-- The `i`-fold commutator of the Hamiltonian of the line with a local operator. -/
def adIt (x : LocalObs spec.d m) : (i : ℕ) → LocalObs spec.d (lenIt spec m i)
  | 0 => x
  | i + 1 => localCommutator spec (lenIt spec m i) (adIt x i)

theorem lenIt_eq (m i : ℕ) : lenIt spec m i = i * (spec.r - 1) + m + i * (spec.r - 1) := by
  induction i with
  | zero => simp [lenIt]
  | succ i ih =>
    rw [lenIt, ih, Nat.succ_mul]
    omega

theorem embedRingWindow_congr {d len n o o' : ℕ} (h : o = o') (h₁ : o + len ≤ n) (h₂ : o' + len ≤ n)
    (A : LocalObs d len) : embedRingWindow o h₁ A = embedRingWindow o' h₂ A := by
  subst h
  rfl

theorem embedRingWindow_sub_window {d len₁ len₂ n : ℕ} (o₁ o₂ : ℕ) (h₁ : o₁ + len₁ ≤ n) (h₂ : o₂ + len₂ ≤ len₁)
    (h₃ : o₁ + o₂ + len₂ ≤ n) (A : LocalObs d len₂) :
    embedRingWindow o₁ h₁ (embedSubinterval o₂ h₂ A) = embedRingWindow (o₁ + o₂) h₃ A := by
  rw [← embedSubinterval_eq_embedRingWindow, embedSubinterval_comp, embedSubinterval_eq_embedRingWindow]

/-- On a ring the local commutators are the commutators with the Hamiltonian of the ring. -/
theorem embedRingWindow_adIt (x : LocalObs spec.d m) (n : ℕ) (hn : 0 < n) (g : OnSiteSymmetry spec) (i : ℕ) :
    ∀ (off : ℕ) (h : off + lenIt spec m i ≤ n) (h' : off + i * (spec.r - 1) + m ≤ n), spec.r ≤ off →
      off + lenIt spec m i + spec.r ≤ n →
      embedRingWindow off h (adIt spec x i) =
        (comm (ringHamiltonian spec n hn g))^[i] (embedRingWindow (off + i * (spec.r - 1)) h' x) := by
  induction i with
  | zero =>
    intro off h h' _ _
    exact embedRingWindow_congr (by simp) _ _ x
  | succ i ih =>
    intro off h h' h1 h2
    have hlen : lenIt spec m (i + 1) = (spec.r - 1) + lenIt spec m i + (spec.r - 1) := rfl
    have hle := lenIt_eq spec m i
    have hmul : (i + 1) * (spec.r - 1) = i * (spec.r - 1) + (spec.r - 1) := Nat.succ_mul _ _
    have key := embedRingWindow_localCommutator spec (lenIt spec m i) off n hn h1 (by omega) g (adIt spec x i)
    have h3 : off + (spec.r - 1) + i * (spec.r - 1) + m ≤ n := by omega
    have h4 := ih (off + (spec.r - 1)) (by omega) h3 (by omega) (by omega)
    rw [Function.iterate_succ_apply', embedRingWindow_congr (by omega : off + (i + 1) * (spec.r - 1) =
      off + (spec.r - 1) + i * (spec.r - 1)) h' h3 x, ← h4]
    dsimp only at key
    rw [shiftEmbed_eq_embedSubinterval, embedRingWindow_sub_window _ _ _ _ (by omega)] at key
    exact key.symm

theorem polyObs_bound (m D i : ℕ) (hi : i < D + 1) :
    D * (spec.r - 1) - i * (spec.r - 1) + lenIt spec m i ≤ D * (spec.r - 1) + m + D * (spec.r - 1) := by
  have h1 : i * (spec.r - 1) ≤ D * (spec.r - 1) := Nat.mul_le_mul_right _ (by omega)
  rw [lenIt_eq]
  omega

/-- The polynomial `P` of the commutator with the Hamiltonian, applied to a local operator. -/
noncomputable def polyObs (x : LocalObs spec.d m) (P : Polynomial ℝ) :
    LocalObs spec.d (P.natDegree * (spec.r - 1) + m + P.natDegree * (spec.r - 1)) :=
  ∑ i : Fin (P.natDegree + 1), ((P.coeff i.val : ℝ) : ℂ) •
    embedSubinterval (P.natDegree * (spec.r - 1) - i.val * (spec.r - 1)) (polyObs_bound spec m P.natDegree i.val i.isLt)
      (adIt spec x i.val)

theorem embedRingWindow_polyObs (x : LocalObs spec.d m) (P : Polynomial ℝ) (n : ℕ) (hn : 0 < n) (g : OnSiteSymmetry spec)
    (off : ℕ) (h : off + (P.natDegree * (spec.r - 1) + m + P.natDegree * (spec.r - 1)) ≤ n)
    (h' : off + P.natDegree * (spec.r - 1) + m ≤ n) (h1 : spec.r ≤ off)
    (h2 : off + (P.natDegree * (spec.r - 1) + m + P.natDegree * (spec.r - 1)) + spec.r ≤ n) :
    embedRingWindow off h (polyObs spec x P) =
      ∑ i : Fin (P.natDegree + 1), ((P.coeff i.val : ℝ) : ℂ) •
        (comm (ringHamiltonian spec n hn g))^[i.val] (embedRingWindow (off + P.natDegree * (spec.r - 1)) h' x) := by
  unfold polyObs
  rw [← embedSubinterval_eq_embedRingWindow, embedSubinterval_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi : i.val * (spec.r - 1) ≤ P.natDegree * (spec.r - 1) := Nat.mul_le_mul_right _ (by omega)
  have hle := lenIt_eq spec m i.val
  rw [embedSubinterval_smul, embedSubinterval_eq_embedRingWindow, embedRingWindow_sub_window _ _ _ _ (by omega),
    embedRingWindow_adIt spec x n hn g i.val _ _ (by omega) (by omega) (by omega)]
  congr 2
  exact embedRingWindow_congr (by omega) _ _ x

end Line

/-! ### The estimates on a ring -/

theorem posSemidef_shift (spec : SpinChainSpec) (n : ℕ) (hn : 1 ≤ n) (g : OnSiteSymmetry spec) :
    (ringHamiltonian spec n (Nat.lt_of_lt_of_le Nat.zero_lt_one hn) g -
      (ringGroundEnergy spec n hn g : ℂ) • (1 : LocalObs spec.d n)).PosSemidef := by
  have hh : (ringHamiltonian spec n (Nat.lt_of_lt_of_le Nat.zero_lt_one hn) g -
      (ringGroundEnergy spec n hn g : ℂ) • (1 : LocalObs spec.d n)).IsHermitian := by
    refine (ringHamiltonian_isHermitian spec n (Nat.lt_of_lt_of_le Nat.zero_lt_one hn) g).sub ?_
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Complex.star_def, Complex.conj_ofReal]
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨hh, fun v => ?_⟩
  rw [Complex.nonneg_iff]
  refine ⟨?_, (hh.im_star_dotProduct_mulVec_self v).symm⟩
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul,
    Complex.sub_re, Complex.re_ofReal_mul]
  have := ringGroundEnergy_mul_le spec n hn g v
  linarith

section Ring
variable (spec : SpinChainSpec) {m : ℕ} (x : LocalObs spec.d m)

open scoped Matrix.Norms.L2Operator in
/-- On a ground vector of a ring the polynomial of the commutator almost kills in one direction and removes the part of high
energy in the other direction, uniformly in the length of the ring. -/
theorem ring_estimates (a e γ : ℝ) (ha : 0 < a) (hac : 8 * a * (4 * entrySum spec.p * (spec.r : ℝ) ^ 2) ≤ 1)
    (he : 0 ≤ e) (hγ : 0 ≤ γ) (F : ℝ → ℝ) (hF₀ : ∀ t ≤ 0, F t = 0) (hF₁ : ∀ t, γ / 2 ≤ t → F t = 1)
    (P : Polynomial ℝ) (hP : ∀ t, |F t - P.eval t| ≤ e * Real.exp (a * |t|)) (n : ℕ) (hn : 1 ≤ n) (off : ℕ)
    (h : off + (P.natDegree * (spec.r - 1) + m + P.natDegree * (spec.r - 1)) ≤ n) (h1 : spec.r ≤ off)
    (h2 : off + (P.natDegree * (spec.r - 1) + m + P.natDegree * (spec.r - 1)) + spec.r ≤ n)
    (ψ : (Fin n → Fin spec.d) → ℂ) (hψ1 : star ψ ⬝ᵥ ψ = 1)
    (hψ : ringHamiltonian spec n (Nat.lt_of_lt_of_le Nat.zero_lt_one hn) (OnSiteSymmetry.one spec) *ᵥ ψ =
      (ringGroundEnergy spec n hn (OnSiteSymmetry.one spec) : ℂ) • ψ) :
    vecNorm (embedRingWindow off h (polyObs spec x P)ᴴ *ᵥ ψ) ≤ 2 * (entrySum x * 2 ^ m) * e ∧
      let w := embedRingWindow off h
        (shiftEmbed (P.natDegree * (spec.r - 1)) m (P.natDegree * (spec.r - 1)) x - polyObs spec x P) *ᵥ ψ
      (star w ⬝ᵥ (ringHamiltonian spec n (Nat.lt_of_lt_of_le Nat.zero_lt_one hn) (OnSiteSymmetry.one spec) *ᵥ w -
        (ringGroundEnergy spec n hn (OnSiteSymmetry.one spec) : ℂ) • w)).re ≤
        γ / 2 * vecNorm w ^ 2 + 2 * (entrySum x * 2 ^ m) ^ 2 * e ^ 2 / a := by
  have hn0 : 0 < n := Nat.lt_of_lt_of_le Nat.zero_lt_one hn
  have h' : off + P.natDegree * (spec.r - 1) + m ≤ n := by omega
  have hh := posSemidef_shift spec n hn (OnSiteSymmetry.one spec)
  have hH := (ringHamiltonian_isHermitian spec n hn0 (OnSiteSymmetry.one spec)).eq
  have hgrow := norm_iterate_ring_comm_le spec n hn0 (by omega) (off + P.natDegree * (spec.r - 1)) h' x
  have hY := embedRingWindow_polyObs spec x P n hn0 (OnSiteSymmetry.one spec) off h h' h1 h2
  have hC : 0 ≤ entrySum x * 2 ^ m := mul_nonneg (entrySum_nonneg x) (by positivity)
  have hc : 0 ≤ 4 * entrySum spec.p * (spec.r : ℝ) ^ 2 := by have := entrySum_nonneg spec.p; positivity
  have hψn : vecNorm ψ = 1 := vecNorm_of_unit hψ1
  set H := ringHamiltonian spec n (Nat.lt_of_lt_of_le Nat.zero_lt_one hn) (OnSiteSymmetry.one spec) with hHdef
  set E := ringGroundEnergy spec n hn (OnSiteSymmetry.one spec) with hEdef
  set X := embedRingWindow (off + P.natDegree * (spec.r - 1)) h' x with hX
  have hv1 : ∀ i : ℕ, vecNorm ((H - (E : ℂ) • (1 : LocalObs spec.d n)) ^ i *ᵥ (Xᴴ *ᵥ ψ)) ≤
      entrySum x * 2 ^ m * (4 * entrySum spec.p * (spec.r : ℝ) ^ 2) ^ i * (i.factorial : ℝ) := by
    intro i
    rw [← vecNorm_neg_pow_mulVec, ← iterate_comm_conjTranspose_mulVec hH X hψ i]
    refine (vecNorm_mulVec_le_norm _ _).trans ?_
    rw [hψn, mul_one, Matrix.l2_opNorm_conjTranspose]
    exact hgrow i
  have hv2 : ∀ i : ℕ, vecNorm ((H - (E : ℂ) • (1 : LocalObs spec.d n)) ^ i *ᵥ (X *ᵥ ψ)) ≤
      entrySum x * 2 ^ m * (4 * entrySum spec.p * (spec.r : ℝ) ^ 2) ^ i * (i.factorial : ℝ) := by
    intro i
    rw [← iterate_comm_mulVec X hψ i]
    refine (vecNorm_mulVec_le_norm _ _).trans ?_
    rw [hψn, mul_one]
    exact hgrow i
  have cut1 := (spectral_cut _ hh (Xᴴ *ᵥ ψ) _ _ a e γ hC hc ha hac he hγ hv1 F hF₀ hF₁ P hP).1
  have cut2 := (spectral_cut _ hh (X *ᵥ ψ) _ _ a e γ hC hc ha hac he hγ hv2 F hF₀ hF₁ P hP).2
  constructor
  · rw [← embedRingWindow_conjTranspose, hY]
    have h3 : (∑ i : Fin (P.natDegree + 1), ((P.coeff i.val : ℝ) : ℂ) • (comm H)^[i.val] X)ᴴ *ᵥ ψ =
        Polynomial.aeval (-(H - (E : ℂ) • (1 : LocalObs spec.d n))) P *ᵥ (Xᴴ *ᵥ ψ) := by
      rw [aeval_mulVec, Matrix.conjTranspose_sum, Matrix.sum_mulVec]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, Matrix.smul_mulVec,
        iterate_comm_conjTranspose_mulVec hH X hψ]
    rw [h3]
    exact cut1
  · intro w
    have h3 : (∑ i : Fin (P.natDegree + 1), ((P.coeff i.val : ℝ) : ℂ) • (comm H)^[i.val] X) *ᵥ ψ =
        Polynomial.aeval (H - (E : ℂ) • (1 : LocalObs spec.d n)) P *ᵥ (X *ᵥ ψ) := by
      rw [aeval_mulVec, Matrix.sum_mulVec]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Matrix.smul_mulVec, iterate_comm_mulVec X hψ]
    have hw : w = X *ᵥ ψ - Polynomial.aeval (H - (E : ℂ) • (1 : LocalObs spec.d n)) P *ᵥ (X *ᵥ ψ) := by
      rw [← h3, ← hY, ← Matrix.sub_mulVec, hX]
      change embedRingWindow off h _ *ᵥ ψ = _
      rw [embedRingWindow_sub, shiftEmbed_eq_embedSubinterval, embedRingWindow_sub_window _ _ _ _ h']
    have h4 : H *ᵥ w - (E : ℂ) • w = (H - (E : ℂ) • (1 : LocalObs spec.d n)) *ᵥ w := by
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
    rw [h4, hw]
    exact cut2

end Ring

/-! ### The estimates on the line -/

theorem norm_entry_le_entrySum {ι κ : Type*} [Fintype ι] [Fintype κ] (A : Matrix ι κ ℂ) (i : ι) (j : κ) :
    ‖A i j‖ ≤ entrySum A :=
  (Finset.single_le_sum (f := fun j => ‖A i j‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ j)).trans
    (Finset.single_le_sum (f := fun i => ∑ j, ‖A i j‖) (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)
      (Finset.mem_univ i))

theorem abs_re_sub_le {a b : ℂ} {δ : ℝ} (h : ‖a - b‖ ≤ δ) : a.re ≤ b.re + δ ∧ b.re ≤ a.re + δ := by
  have h1 := abs_le.mp ((Complex.abs_re_le_norm _).trans h)
  rw [Complex.sub_re] at h1
  constructor <;> linarith [h1.1, h1.2]

theorem line_estimates (spec : SpinChainSpec) (ω : InfiniteLineState spec.d) (hω : IsGroundState spec ω)
    (huniq : HasUniqueGroundState spec) {m : ℕ} (x : LocalObs spec.d m)
    (a e γ : ℝ) (ha : 0 < a) (hac : 8 * a * (4 * entrySum spec.p * (spec.r : ℝ) ^ 2) ≤ 1)
    (he : 0 ≤ e) (hγ : 0 ≤ γ) (F : ℝ → ℝ) (hF₀ : ∀ t ≤ 0, F t = 0) (hF₁ : ∀ t, γ / 2 ≤ t → F t = 1)
    (P : Polynomial ℝ) (hP : ∀ t, |F t - P.eval t| ≤ e * Real.exp (a * |t|))
    (y z : LocalObs spec.d (P.natDegree * (spec.r - 1) + m + P.natDegree * (spec.r - 1))) (hy : y = polyObs spec x P)
    (hz : z = shiftEmbed (P.natDegree * (spec.r - 1)) m (P.natDegree * (spec.r - 1)) x - y) :
    (ω.eval 0 _ (y * yᴴ)).re ≤ (2 * (entrySum x * 2 ^ m) * e) ^ 2 ∧
      (localEnergy spec ω 0 _ z).re ≤
        γ / 2 * (ω.eval 0 _ (zᴴ * z)).re + 2 * (entrySum x * 2 ^ m) ^ 2 * e ^ 2 / a := by
  have main : ∀ δ : ℝ, 0 < δ → (ω.eval 0 _ (y * yᴴ)).re ≤ (2 * (entrySum x * 2 ^ m) * e) ^ 2 + δ ∧
      (localEnergy spec ω 0 _ z).re ≤
        γ / 2 * (ω.eval 0 _ (zᴴ * z)).re + 2 * (entrySum x * 2 ^ m) ^ 2 * e ^ 2 / a + (γ / 2 + 1) * δ := by
    intro δ hδ
    have hr := spec.hr
    obtain ⟨M, hM⟩ := ring_to_line spec ω hω huniq _ (entrySum y + entrySum z) 0 δ
      (add_nonneg (entrySum_nonneg _) (entrySum_nonneg _)) le_rfl hδ
    have hN : 1 ≤ (M + spec.r) + (P.natDegree * (spec.r - 1) + m + P.natDegree * (spec.r - 1)) + (M + spec.r) := by omega
    have hw : (M + spec.r) + (P.natDegree * (spec.r - 1) + m + P.natDegree * (spec.r - 1)) ≤
        (M + spec.r) + (P.natDegree * (spec.r - 1) + m + P.natDegree * (spec.r - 1)) + (M + spec.r) := by omega
    obtain ⟨ψ, hψ1, hψ⟩ := exists_ring_ground_vector spec _ hN (OnSiteSymmetry.one spec)
    have key := hM _ hN (M + spec.r) hw (by omega) (by omega) _ ψ hψ1 hψ
    obtain ⟨r1, r2⟩ := ring_estimates spec x a e γ ha hac he hγ F hF₀ hF₁ P hP _ hN (M + spec.r) hw (by omega) (by omega)
      ψ hψ1 hψ
    rw [← hy] at r1 r2
    rw [← hz] at r2
    have k1 := (key yᴴ fun σ τ => by
      rw [Matrix.conjTranspose_apply, norm_star]
      exact (norm_entry_le_entrySum y τ σ).trans (le_add_of_nonneg_right (entrySum_nonneg _))).1
    have k2 := key z fun σ τ => (norm_entry_le_entrySum z σ τ).trans (le_add_of_nonneg_left (entrySum_nonneg _))
    obtain ⟨k3, -, k4, -⟩ := k2
    dsimp only at k1 k3 k4 r2
    have q1 := (abs_re_sub_le k1).1
    have q3 := (abs_re_sub_le k3).2
    have q4 := (abs_re_sub_le k4).1
    rw [Matrix.conjTranspose_conjTranspose, ← vecNorm_sq] at q1
    rw [← vecNorm_sq] at q3
    constructor
    · have := pow_le_pow_left₀ (vecNorm_nonneg _) r1 2
      linarith
    · have := mul_le_mul_of_nonneg_left q3 (by positivity : 0 ≤ γ / 2)
      linarith
  constructor
  · exact le_of_forall_pos_le_add fun δ hδ => (main δ hδ).1
  · refine le_of_forall_pos_le_add fun δ hδ => ?_
    have hpos : 0 < γ / 2 + 1 := by linarith
    have h1 := (main (δ / (γ / 2 + 1)) (div_pos hδ hpos)).2
    rwa [mul_div_cancel₀ _ hpos.ne'] at h1

/-! ### Small facts on states -/

section State
variable {d : ℕ}

theorem eval_sub (ω : InfiniteLineState d) (a : ℤ) (m : ℕ) (X Y : LocalObs d m) :
    ω.eval a m (X - Y) = ω.eval a m X - ω.eval a m Y := by
  have h : X - Y = X + (-1 : ℂ) • Y := by rw [neg_one_smul, sub_eq_add_neg]
  rw [h, ω.map_add, ω.map_smul]
  ring

theorem norm_eval_sq_le (ω : InfiniteLineState d) (a : ℤ) (m : ℕ) (X : LocalObs d m) :
    ‖ω.eval a m X‖ ^ 2 ≤ (ω.eval a m (Xᴴ * X)).re :=
  sub_nonneg.mp (localVariance_nonneg ω a m X)

theorem norm_eval_sq_le' (ω : InfiniteLineState d) (a : ℤ) (m : ℕ) (X : LocalObs d m) :
    ‖ω.eval a m X‖ ^ 2 ≤ (ω.eval a m (X * Xᴴ)).re := by
  have h := norm_eval_sq_le ω a m Xᴴ
  rwa [Matrix.conjTranspose_conjTranspose, ω.map_conjTranspose, norm_star] at h

theorem eval_translate {spec : SpinChainSpec} {ω : InfiniteLineState spec.d} (hω : IsGroundState spec ω)
    (huniq : HasUniqueGroundState spec) (a b : ℤ) (m : ℕ) (A : LocalObs spec.d m) : ω.eval a m A = ω.eval b m A := by
  rw [← densityEval_stateDensityMatrix, unique_groundState_translationInvariant spec ω hω huniq a b m,
    densityEval_stateDensityMatrix]

theorem state_ext {μ ω : InfiniteLineState d} (h : ∀ a m A, μ.eval a m A = ω.eval a m A) : μ = ω := by
  have h' : μ.eval = ω.eval := funext fun a => funext fun m => funext fun A => h a m A
  cases μ
  cases ω
  cases h'
  rfl

end State

/-- The gap inequality for an arbitrary local operator. -/
theorem gap_mul_variance_le (spec : SpinChainSpec) (ω : InfiniteLineState spec.d) (hω : IsGroundState spec ω)
    (a : ℤ) (m : ℕ) (X : LocalObs spec.d m) :
    bulkGap spec ω * localVariance ω a m X ≤ (localEnergy spec ω a m X).re := by
  rcases (localVariance_nonneg ω a m X).eq_or_lt with h | h
  · rw [← h, mul_zero]
    exact (hω a m X).2
  · have hle : bulkGap spec ω ≤ (localEnergy spec ω a m X).re / localVariance ω a m X := by
      refine csInf_le ⟨0, ?_⟩ ⟨a, m, X, h, rfl⟩
      rintro v ⟨a', m', X', hpos, rfl⟩
      exact div_nonneg (hω a' m' X').2 hpos.le
    exact (le_div_iff₀ h).mp hle

/-- The cut function: `0` on the negative axis, `1` from `γ / 2` on, linear in between. -/
noncomputable def cut (γ t : ℝ) : ℝ := max 0 (min 1 (2 * t / γ))

theorem cut_continuous (γ : ℝ) : Continuous (cut γ) := by
  unfold cut
  fun_prop

theorem cut_abs_le (γ t : ℝ) : |cut γ t| ≤ 1 := by
  rw [abs_of_nonneg (le_max_left _ _)]
  exact max_le zero_le_one (min_le_left _ _)

theorem cut_zero {γ : ℝ} (hγ : 0 < γ) (t : ℝ) (ht : t ≤ 0) : cut γ t = 0 :=
  max_eq_left ((min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg (by linarith) hγ.le))

theorem cut_one {γ : ℝ} (hγ : 0 < γ) (t : ℝ) (ht : γ / 2 ≤ t) : cut γ t = 1 := by
  have h : 1 ≤ 2 * t / γ := by rw [le_div_iff₀ hγ]; linarith
  unfold cut
  rw [min_eq_left h, max_eq_right zero_le_one]

/-- The final arithmetic: the gap inequality against the energy bound. -/
theorem gap_arith {γ a C e S V T En : ℝ} (hγ : 0 < γ) (ha : 0 < a) (hV : V ≤ T) (hT : T ≤ (2 * C * e) ^ 2)
    (h1 : γ * (S - V) ≤ En) (h2 : En ≤ γ / 2 * S + 2 * C ^ 2 * e ^ 2 / a) :
    S ≤ (4 * C ^ 2 / (a * γ) + 8 * C ^ 2) * e ^ 2 := by
  have h3 : γ * V ≤ γ * (2 * C * e) ^ 2 := mul_le_mul_of_nonneg_left (hV.trans hT) hγ.le
  have h4 : (4 * C ^ 2 / (a * γ) + 8 * C ^ 2) * e ^ 2 * (γ / 2) = 2 * C ^ 2 * e ^ 2 / a + γ * (2 * C * e) ^ 2 := by
    field_simp
    ring
  refine le_of_mul_le_mul_right ?_ (half_pos hγ)
  rw [h4]
  linarith

theorem exists_small {B θ : ℝ} (hB : 0 ≤ B) (hθ : 0 < θ) : ∃ e : ℝ, 0 < e ∧ B * e ^ 2 ≤ θ := by
  refine ⟨Real.sqrt (θ / (B + 1)), Real.sqrt_pos.mpr (by positivity), ?_⟩
  rw [Real.sq_sqrt (by positivity), mul_div_assoc', div_le_iff₀ (by positivity)]
  nlinarith

end Purity2

/-- For a local `x` with `ω(x) = 0` there is a local `y` such that `y* Ω` and `(x - y) Ω` are small. -/
theorem exists_one_sided_part (spec : SpinChainSpec) (ω : InfiniteLineState spec.d) (hω : IsGroundState spec ω)
    (huniq : HasUniqueGroundState spec) (hgap : 0 < bulkGap spec ω) (K : ℕ) (x : LocalObs spec.d (2 * K + 1))
    (hx : ω.eval (-(K : ℤ)) (2 * K + 1) x = 0) (θ : ℝ) (hθ : 0 < θ) :
    ∃ (j : ℕ) (y : LocalObs spec.d (j + (2 * K + 1) + j)),
      (ω.eval (-(K : ℤ) - j) (j + (2 * K + 1) + j) (y * yᴴ)).re ≤ θ ∧
      (ω.eval (-(K : ℤ) - j) (j + (2 * K + 1) + j)
        ((shiftEmbed j (2 * K + 1) j x - y)ᴴ * (shiftEmbed j (2 * K + 1) j x - y))).re ≤ θ := by
  classical
  set γ := bulkGap spec ω with hγ
  set C := entrySum x * 2 ^ (2 * K + 1) with hC
  set c := 4 * entrySum spec.p * (spec.r : ℝ) ^ 2 with hc
  have hc0 : 0 ≤ c := by have := entrySum_nonneg spec.p; positivity
  have ha : 0 < 1 / (8 * (c + 1)) := by positivity
  have hac : 8 * (1 / (8 * (c + 1))) * c ≤ 1 := by
    rw [show 8 * (1 / (8 * (c + 1))) * c = c / (c + 1) by field_simp, div_le_one (by positivity)]
    linarith
  set a := 1 / (8 * (c + 1)) with haa
  have hB1 : 0 ≤ 4 * C ^ 2 := by positivity
  have hB2 : 0 ≤ 4 * C ^ 2 / (a * γ) + 8 * C ^ 2 := by positivity
  obtain ⟨e, he, heB⟩ := Purity2.exists_small (add_nonneg hB1 hB2) hθ
  obtain ⟨P, hP⟩ := exists_polynomial_exp_weight (Purity2.cut γ) (Purity2.cut_continuous γ) 1 (Purity2.cut_abs_le γ) a ha e he
  obtain ⟨e1, e2⟩ := Purity2.line_estimates spec ω hω huniq x a e γ ha hac he.le hgap.le (Purity2.cut γ)
    (Purity2.cut_zero hgap) (Purity2.cut_one hgap) P hP (Purity2.polyObs spec x P) _ rfl rfl
  refine ⟨P.natDegree * (spec.r - 1), Purity2.polyObs spec x P, ?_, ?_⟩
  · rw [Purity2.eval_translate hω huniq _ 0]
    refine e1.trans (le_trans ?_ heB)
    nlinarith [mul_nonneg hB2 (sq_nonneg e)]
  · rw [Purity2.eval_translate hω huniq _ 0]
    set y := Purity2.polyObs spec x P with hy
    set z := shiftEmbed (P.natDegree * (spec.r - 1)) (2 * K + 1) (P.natDegree * (spec.r - 1)) x - y with hz
    have hzy : ω.eval 0 _ z = - ω.eval 0 _ y := by
      rw [hz, Purity2.eval_sub, Purity2.eval_translate hω huniq 0 (-(K : ℤ) - ((P.natDegree * (spec.r - 1) : ℕ) : ℤ)),
        ω.map_shiftEmbed, hx, zero_sub]
    have hV : ‖ω.eval 0 _ z‖ ^ 2 ≤ (ω.eval 0 _ (y * yᴴ)).re := by
      rw [hzy, norm_neg]
      exact Purity2.norm_eval_sq_le' ω 0 _ y
    have h1 := Purity2.gap_mul_variance_le spec ω hω 0 _ z
    refine (Purity2.gap_arith hgap ha hV e1 h1 e2).trans (le_trans ?_ heB)
    nlinarith [mul_nonneg hB1 (sq_nonneg e)]

theorem pure_of_unique_gapped (spec : SpinChainSpec) (ω : InfiniteLineState spec.d) (hω : IsGroundState spec ω)
    (huniq : HasUniqueGroundState spec) (hgap : 0 < bulkGap spec ω) : IsPureLineState ω := by
  intro μ c hc hμ
  refine Purity2.state_ext fun a m A => ?_
  have hfit : Joinoperator.Fits (a.natAbs + m) a m := by constructor <;> omega
  set K := a.natAbs + m with hK
  set x : LocalObs spec.d (2 * K + 1) := Joinoperator.place K a m hfit A - ω.eval a m A • (1 : LocalObs spec.d (2 * K + 1))
    with hxdef
  have hval : ∀ ν : InfiniteLineState spec.d, ν.eval (-(K : ℤ)) (2 * K + 1) x = ν.eval a m A - ω.eval a m A := by
    intro ν
    rw [hxdef, Purity2.eval_sub, Joinoperator.eval_place, ν.map_smul, ν.map_one, mul_one]
  have hx : ω.eval (-(K : ℤ)) (2 * K + 1) x = 0 := by rw [hval, sub_self]
  clear_value x
  have hsmall : ∀ θ : ℝ, 0 < θ → ‖μ.eval (-(K : ℤ)) (2 * K + 1) x‖ ≤ 2 * Real.sqrt (c * θ) := by
    intro θ hθ
    obtain ⟨j, y, h1, h2⟩ := exists_one_sided_part spec ω hω huniq hgap K x hx θ hθ
    set z := shiftEmbed j (2 * K + 1) j x - y with hz
    have hsplit : μ.eval (-(K : ℤ)) (2 * K + 1) x = μ.eval (-(K : ℤ) - j) _ y + μ.eval (-(K : ℤ) - j) _ z := by
      rw [hz, Purity2.eval_sub, μ.map_shiftEmbed]
      ring
    have hy1 : ‖μ.eval (-(K : ℤ) - j) _ y‖ ≤ Real.sqrt (c * θ) := by
      refine Real.le_sqrt_of_sq_le ((Purity2.norm_eval_sq_le' μ _ _ y).trans ?_)
      exact (hμ _ _ _ (Matrix.posSemidef_self_mul_conjTranspose y)).trans (mul_le_mul_of_nonneg_left h1 hc.le)
    have hz1 : ‖μ.eval (-(K : ℤ) - j) _ z‖ ≤ Real.sqrt (c * θ) := by
      refine Real.le_sqrt_of_sq_le ((Purity2.norm_eval_sq_le μ _ _ z).trans ?_)
      exact (hμ _ _ _ (Matrix.posSemidef_conjTranspose_mul_self z)).trans (mul_le_mul_of_nonneg_left h2 hc.le)
    rw [hsplit]
    exact (norm_add_le _ _).trans (by linarith)
  have hzero : ‖μ.eval (-(K : ℤ)) (2 * K + 1) x‖ ≤ 0 := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have h := hsmall (ε ^ 2 / (4 * c)) (by positivity)
    rw [show c * (ε ^ 2 / (4 * c)) = (ε / 2) ^ 2 by field_simp; norm_num, Real.sqrt_sq (by positivity)] at h
    linarith
  have h0 := norm_le_zero_iff.mp hzero
  rw [hval] at h0
  exact sub_eq_zero.mp h0

end UniqueGroundState1DSpectralGap
