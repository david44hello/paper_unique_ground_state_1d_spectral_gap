-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import UniqueGroundState1DSpectralGap.Defs.CertificatesAndAlgorithms
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle

@[expose] public section

namespace UniqueGroundState1DSpectralGap

open scoped BigOperators Matrix ComplexOrder

/-! ## Section 4 (Part 1): Spectral operator norm, Weyl clock-and-shift 1-design, and Eq. (6) twirling

Proves completely from first principles (zero Haar measure, pure finite sums):
1. Spectral / induced `L²` operator norm `opNorm A` on finite-dimensional `Matrix ι ι ℂ`,
   unitary invariance, and `opNorm A ≤ M` from `± A ≤ M • 1`.
2. Explicit Weyl–Heisenberg clock-and-shift unitary 1-design `U_{a,b} = X^a Z^b` of size `d²`
   on `Fin d`, proving the exact finite-sum averaging identity
   `(1 / d²) ∑_{a,b} U_{a,b} A U_{a,b}ᴴ = traceOutSite y A`.
3. Equation (6) twirling bound `opNorm (A - partialTraceOutside X A) ≤ ∑ y ∈ Xᶜ, siteCommNorm y A`
   and commutator bound `opNorm (A * T - T * A) ≤ 2 * opNorm T * ∑ y ∈ Z, siteCommNorm y A`.
-/

/-! ### Part 1: Spectral operator norm on `Matrix ι ι ℂ` -/

/-- Spectral / induced Euclidean `L²` operator norm on `Matrix ι ι ℂ`. -/
noncomputable def opNorm {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) : ℝ :=
  ‖(Matrix.toEuclideanLin A).toContinuousLinearMap‖

theorem opNorm_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) :
    0 ≤ opNorm A :=
  norm_nonneg _

theorem opNorm_zero {ι : Type*} [Fintype ι] [DecidableEq ι] :
    opNorm (0 : Matrix ι ι ℂ) = 0 := by
  simp [opNorm]

theorem opNorm_neg {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) :
    opNorm (-A) = opNorm A := by
  simp [opNorm]

theorem opNorm_add_le {ι : Type*} [Fintype ι] [DecidableEq ι] (A B : Matrix ι ι ℂ) :
    opNorm (A + B) ≤ opNorm A + opNorm B := by
  unfold opNorm
  have h : (Matrix.toEuclideanLin (A + B)).toContinuousLinearMap =
      (Matrix.toEuclideanLin A).toContinuousLinearMap +
      (Matrix.toEuclideanLin B).toContinuousLinearMap := by
    ext v i; simp [map_add]
  rw [h]
  exact norm_add_le _ _

theorem opNorm_sub_le {ι : Type*} [Fintype ι] [DecidableEq ι] (A B : Matrix ι ι ℂ) :
    opNorm (A - B) ≤ opNorm A + opNorm B := by
  rw [sub_eq_add_neg]
  simpa [opNorm_neg] using opNorm_add_le A (-B)

theorem opNorm_smul {ι : Type*} [Fintype ι] [DecidableEq ι] (c : ℂ) (A : Matrix ι ι ℂ) :
    opNorm (c • A) = ‖c‖ * opNorm A := by
  unfold opNorm
  have h : (Matrix.toEuclideanLin (c • A)).toContinuousLinearMap =
      c • (Matrix.toEuclideanLin A).toContinuousLinearMap := by
    ext v i; simp [map_smul]
  rw [h, norm_smul]

theorem opNorm_sum_le {ι α : Type*} [Fintype ι] [DecidableEq ι]
    (s : Finset α) (f : α → Matrix ι ι ℂ) :
    opNorm (∑ a ∈ s, f a) ≤ ∑ a ∈ s, opNorm (f a) := by
  classical
  induction s using Finset.induction with
  | empty => simp [opNorm_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact le_trans (opNorm_add_le _ _) (add_le_add le_rfl ih)

theorem toEuclideanLin_ofLp {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (v : EuclideanSpace ℂ ι) :
    (Matrix.toEuclideanLin A v).ofLp = A *ᵥ v.ofLp := by
  rfl

theorem opNorm_mul_le {ι : Type*} [Fintype ι] [DecidableEq ι] (A B : Matrix ι ι ℂ) :
    opNorm (A * B) ≤ opNorm A * opNorm B := by
  unfold opNorm
  have h : (Matrix.toEuclideanLin (A * B)).toContinuousLinearMap =
      (Matrix.toEuclideanLin A).toContinuousLinearMap.comp
      (Matrix.toEuclideanLin B).toContinuousLinearMap := by
    ext v i
    change ((Matrix.toEuclideanLin (A * B) v).ofLp) i =
      ((Matrix.toEuclideanLin A (Matrix.toEuclideanLin B v)).ofLp) i
    rw [toEuclideanLin_ofLp, toEuclideanLin_ofLp, toEuclideanLin_ofLp, Matrix.mulVec_mulVec]
  rw [h]
  exact ContinuousLinearMap.opNorm_comp_le _ _

theorem euclidean_norm_sq_eq {ι : Type*} [Fintype ι] (v : EuclideanSpace ℂ ι) :
    ‖v‖ ^ 2 = ∑ i : ι, ‖v.ofLp i‖ ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _))]

theorem unitary_preserves_euclidean_norm {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (hU2 : Uᴴ * U = 1) (v : EuclideanSpace ℂ ι) :
    ‖Matrix.toEuclideanLin U v‖ = ‖v‖ := by
  have hsq : ‖Matrix.toEuclideanLin U v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [euclidean_norm_sq_eq, euclidean_norm_sq_eq]
    have h1 : ((∑ i : ι, ‖(Matrix.toEuclideanLin U v).ofLp i‖ ^ 2 : ℝ) : ℂ) =
        star (U *ᵥ v.ofLp) ⬝ᵥ (U *ᵥ v.ofLp) := by
      rw [toEuclideanLin_ofLp]
      simp only [dotProduct, Pi.star_apply, Complex.ofReal_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow]
    have h2 : star (U *ᵥ v.ofLp) ⬝ᵥ (U *ᵥ v.ofLp) = star v.ofLp ⬝ᵥ v.ofLp := by
      calc star (U *ᵥ v.ofLp) ⬝ᵥ (U *ᵥ v.ofLp)
          = (star v.ofLp ᵥ* Uᴴ) ⬝ᵥ (U *ᵥ v.ofLp) := by rw [Matrix.star_mulVec]
        _ = star v.ofLp ⬝ᵥ (Uᴴ *ᵥ (U *ᵥ v.ofLp)) := (Matrix.dotProduct_mulVec _ _ _).symm
        _ = star v.ofLp ⬝ᵥ ((Uᴴ * U) *ᵥ v.ofLp) := by rw [Matrix.mulVec_mulVec]
        _ = star v.ofLp ⬝ᵥ v.ofLp := by rw [hU2, Matrix.one_mulVec]
    have h3 : ((∑ i : ι, ‖v.ofLp i‖ ^ 2 : ℝ) : ℂ) = star v.ofLp ⬝ᵥ v.ofLp := by
      simp only [dotProduct, Pi.star_apply, Complex.ofReal_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow]
    exact_mod_cast (h1.trans (h2.trans h3.symm))
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

theorem opNorm_unitary_le_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (hU2 : Uᴴ * U = 1) : opNorm U ≤ 1 := by
  unfold opNorm
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun v => ?_)
  simpa using le_of_eq (unitary_preserves_euclidean_norm hU2 v)

theorem opNorm_mul_unitary_left {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (hU1 : U * Uᴴ = 1) (hU2 : Uᴴ * U = 1) (A : Matrix ι ι ℂ) :
    opNorm (U * A) = opNorm A := by
  apply le_antisymm
  · calc opNorm (U * A) ≤ opNorm U * opNorm A := opNorm_mul_le U A
      _ ≤ 1 * opNorm A := mul_le_mul_of_nonneg_right (opNorm_unitary_le_one hU2) (opNorm_nonneg A)
      _ = opNorm A := one_mul _
  · have hUstar2 : (Uᴴ)ᴴ * Uᴴ = 1 := by rwa [Matrix.conjTranspose_conjTranspose]
    calc opNorm A = opNorm (Uᴴ * (U * A)) := by rw [← Matrix.mul_assoc, hU2, Matrix.one_mul]
      _ ≤ opNorm Uᴴ * opNorm (U * A) := opNorm_mul_le Uᴴ (U * A)
      _ ≤ 1 * opNorm (U * A) :=
          mul_le_mul_of_nonneg_right (opNorm_unitary_le_one hUstar2) (opNorm_nonneg _)
      _ = opNorm (U * A) := one_mul _

theorem opNorm_mul_unitary_right {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (hU1 : U * Uᴴ = 1) (hU2 : Uᴴ * U = 1) (A : Matrix ι ι ℂ) :
    opNorm (A * U) = opNorm A := by
  apply le_antisymm
  · calc opNorm (A * U) ≤ opNorm A * opNorm U := opNorm_mul_le A U
      _ ≤ opNorm A * 1 := mul_le_mul_of_nonneg_left (opNorm_unitary_le_one hU2) (opNorm_nonneg A)
      _ = opNorm A := mul_one _
  · have hUstar2 : (Uᴴ)ᴴ * Uᴴ = 1 := by rwa [Matrix.conjTranspose_conjTranspose]
    calc opNorm A = opNorm ((A * U) * Uᴴ) := by rw [Matrix.mul_assoc, hU1, Matrix.mul_one]
      _ ≤ opNorm (A * U) * opNorm Uᴴ := opNorm_mul_le (A * U) Uᴴ
      _ ≤ opNorm (A * U) * 1 :=
          mul_le_mul_of_nonneg_left (opNorm_unitary_le_one hUstar2) (opNorm_nonneg _)
      _ = opNorm (A * U) := mul_one _

theorem opNorm_conj_unitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (hU1 : U * Uᴴ = 1) (hU2 : Uᴴ * U = 1) (A : Matrix ι ι ℂ) :
    opNorm (U * A * Uᴴ) = opNorm A := by
  have hUstar1 : Uᴴ * (Uᴴ)ᴴ = 1 := by rwa [Matrix.conjTranspose_conjTranspose]
  have hUstar2 : (Uᴴ)ᴴ * Uᴴ = 1 := by rwa [Matrix.conjTranspose_conjTranspose]
  rw [opNorm_mul_unitary_right hUstar1 hUstar2, opNorm_mul_unitary_left hU1 hU2]

/-! ### Part 2: Finite Weyl clock-and-shift unitary 1-design on `Fin d` (`1 ≤ d`) -/

/-- Primitive `d`-th root of unity `exp(2πi / d)`. -/
noncomputable def rootOfUnity (d : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / (d : ℂ))

/-- Weyl–Heisenberg clock-and-shift unitary `U_{a,b} = X^a Z^b` on `Fin d`. -/
noncomputable def weylUnitary (d : ℕ) (a b : Fin d) : Matrix (Fin d) (Fin d) ℂ :=
  fun j k =>
    if j.val = (k.val + a.val) % d then rootOfUnity d ^ (b.val * k.val) else 0

theorem norm_rootOfUnity_pow (d m : ℕ) : ‖rootOfUnity d ^ m‖ = 1 := by
  rw [norm_pow]
  have h1 : ‖rootOfUnity d‖ = 1 := by
    unfold rootOfUnity
    have hre : (2 * Real.pi * Complex.I / (d : ℂ)).re = 0 := by
      have : 2 * Real.pi * Complex.I / (d : ℂ) = (((2 * Real.pi / (d : ℝ)) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [this]; simp
    rw [Complex.norm_exp, hre, Real.exp_zero]
  rw [h1, one_pow]

theorem rootOfUnity_pow_mul_star (d m : ℕ) :
    rootOfUnity d ^ m * star (rootOfUnity d ^ m) = 1 := by
  rw [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, norm_rootOfUnity_pow]
  simp

theorem star_mul_rootOfUnity_pow (d m : ℕ) :
    star (rootOfUnity d ^ m) * rootOfUnity d ^ m = 1 := by
  rw [mul_comm, rootOfUnity_pow_mul_star]

theorem rootOfUnity_pow_eq_exp (d m : ℕ) :
    rootOfUnity d ^ m = Complex.exp ((m : ℂ) * (2 * Real.pi * Complex.I / (d : ℂ))) := by
  unfold rootOfUnity
  rw [← Complex.exp_nat_mul]

/-- Orthogonality of characters on `Fin d`:
`∑ b : Fin d, ζ^(b * j) * star (ζ^(b * k)) = if j = k then d else 0`. -/
theorem sum_rootOfUnity_ortho {d : ℕ} (hd : 0 < d) (j k : Fin d) :
    ∑ b : Fin d, rootOfUnity d ^ (b.val * j.val) * star (rootOfUnity d ^ (b.val * k.val)) =
      if j = k then (d : ℂ) else 0 := by
  let w : ℂ := rootOfUnity d ^ j.val * star (rootOfUnity d ^ k.val)
  have hterm : ∀ b : Fin d,
      rootOfUnity d ^ (b.val * j.val) * star (rootOfUnity d ^ (b.val * k.val)) = w ^ b.val := by
    intro b
    dsimp only [w]
    rw [mul_pow, ← star_pow, ← pow_mul, ← pow_mul, mul_comm j.val b.val, mul_comm k.val b.val]
  simp_rw [hterm]
  by_cases hjk : j = k
  · subst hjk
    have hw1 : w = 1 := rootOfUnity_pow_mul_star d j.val
    simp [hw1]
  · rw [if_neg hjk]
    have hw_exp : w = Complex.exp ((((j.val : ℤ) - (k.val : ℤ)) : ℂ) * (2 * Real.pi * Complex.I / (d : ℂ))) := by
      dsimp only [w]
      rw [rootOfUnity_pow_eq_exp, rootOfUnity_pow_eq_exp, Complex.star_def, ← Complex.exp_conj]
      have hconj : starRingEnd ℂ ((k.val : ℂ) * (2 * Real.pi * Complex.I / (d : ℂ))) =
          -((k.val : ℂ) * (2 * Real.pi * Complex.I / (d : ℂ))) := by
        simp [map_mul, map_div₀, map_ofNat]
        ring
      rw [hconj, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    have hwd : w ^ d = 1 := by
      rw [hw_exp, ← Complex.exp_nat_mul]
      have hdC : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hd)
      have harg : (d : ℂ) * ((((j.val : ℤ) - (k.val : ℤ)) : ℂ) * (2 * Real.pi * Complex.I / (d : ℂ))) =
          ((((j.val : ℤ) - (k.val : ℤ)) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast; field_simp [hdC]
      rw [harg]
      exact Complex.exp_int_mul_two_pi_mul_I ((j.val : ℤ) - (k.val : ℤ))
    have hw_ne1 : w ≠ 1 := by
      intro h1
      rw [hw_exp, Complex.exp_eq_one_iff] at h1
      rcases h1 with ⟨n, hn⟩
      have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hdC : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hd)
      have hdiv : ((((j.val : ℤ) - (k.val : ℤ)) : ℂ) / (d : ℂ)) * (2 * Real.pi * Complex.I) =
          (n : ℂ) * (2 * Real.pi * Complex.I) := by
        calc ((((j.val : ℤ) - (k.val : ℤ)) : ℂ) / (d : ℂ)) * (2 * Real.pi * Complex.I)
            = (((j.val : ℤ) - (k.val : ℤ)) : ℂ) * (2 * Real.pi * Complex.I / (d : ℂ)) := by ring
          _ = (n : ℂ) * (2 * Real.pi * Complex.I) := hn
      have heqC : (((j.val : ℤ) - (k.val : ℤ)) : ℂ) / (d : ℂ) = (n : ℂ) :=
        mul_right_cancel₀ hpi hdiv
      have heqC2 : (((j.val : ℤ) - (k.val : ℤ)) : ℂ) = (n : ℂ) * (d : ℂ) :=
        (div_eq_iff hdC).mp heqC
      have heqZ : (j.val : ℤ) - (k.val : ℤ) = n * (d : ℤ) := by exact_mod_cast heqC2
      have hlt_j : (j.val : ℤ) < (d : ℤ) := by exact_mod_cast j.isLt
      have hlt_k : (k.val : ℤ) < (d : ℤ) := by exact_mod_cast k.isLt
      have hne_jk : (j.val : ℤ) ≠ (k.val : ℤ) := fun h => hjk (Fin.ext (by exact_mod_cast h))
      have hn0 : n = 0 := by
        by_contra hn_ne
        rcases lt_or_gt_of_ne hn_ne with hneg | hpos
        · have : n ≤ -1 := by omega
          nlinarith
        · have : 1 ≤ n := by omega
          nlinarith
      rw [hn0, zero_mul] at heqZ
      exact hne_jk (sub_eq_zero.mp heqZ)
    have hsum_range : ∑ b : Fin d, w ^ b.val = ∑ b ∈ Finset.range d, w ^ b :=
      Fin.sum_univ_eq_sum_range (fun b => w ^ b) d
    rw [hsum_range, geom_sum_eq hw_ne1, hwd, sub_self, zero_div]

theorem weylUnitary_mul_conj {d : ℕ} (a b : Fin d) :
    weylUnitary d a b * (weylUnitary d a b)ᴴ = 1 := by
  have hd : 0 < d := Fin.pos a
  ext j l
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, weylUnitary, Matrix.one_apply]
  let k₀ : Fin d := ⟨(j.val + d - a.val) % d, Nat.mod_lt _ hd⟩
  have hk₀_eq : (k₀.val + a.val) % d = j.val := by
    dsimp only [k₀]
    rw [Nat.mod_add_mod]
    have : j.val + d - a.val + a.val = j.val + d := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
  rw [Finset.sum_eq_single k₀]
  · rw [if_pos hk₀_eq.symm]
    by_cases hjl : j = l
    · subst hjl
      rw [if_pos hk₀_eq.symm, if_pos rfl]
      exact rootOfUnity_pow_mul_star d (b.val * k₀.val)
    · have hne : l.val ≠ (k₀.val + a.val) % d := by
        rw [hk₀_eq]; exact fun h => hjl (Fin.ext h.symm)
      rw [if_neg hne, if_neg hjl, star_zero, mul_zero]
  · intro k _ hk
    have hne : j.val ≠ (k.val + a.val) % d := by
      intro heq
      apply hk
      ext
      dsimp only [k₀]
      have hmod : (k.val + a.val) % d = if k.val + a.val < d then k.val + a.val else k.val + a.val - d := by
        split_ifs with hlt
        · exact Nat.mod_eq_of_lt hlt
        · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      have hmod2 : (j.val + d - a.val) % d = if a.val ≤ j.val then j.val - a.val else j.val + d - a.val := by
        split_ifs with hle
        · have : j.val + d - a.val = (j.val - a.val) + d := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        · exact Nat.mod_eq_of_lt (by omega)
      rw [hmod] at heq
      rw [hmod2]
      split_ifs at heq ⊢ <;> omega
    simp [hne]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

theorem weylUnitary_conj_mul {d : ℕ} (a b : Fin d) :
    (weylUnitary d a b)ᴴ * weylUnitary d a b = 1 := by
  have hd : 0 < d := Fin.pos a
  ext j l
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, weylUnitary, Matrix.one_apply]
  let i₀ : Fin d := ⟨(j.val + a.val) % d, Nat.mod_lt _ hd⟩
  rw [Finset.sum_eq_single i₀]
  · rw [if_pos rfl]
    by_cases hjl : j = l
    · subst hjl
      rw [if_pos rfl, if_pos rfl]
      exact star_mul_rootOfUnity_pow d (b.val * j.val)
    · have hne : i₀.val ≠ (l.val + a.val) % d := by
        intro heq
        apply hjl
        ext
        dsimp only [i₀] at heq
        have h1 : (j.val + a.val) % d = if j.val + a.val < d then j.val + a.val else j.val + a.val - d := by
          split_ifs with hlt
          · exact Nat.mod_eq_of_lt hlt
          · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        have h2 : (l.val + a.val) % d = if l.val + a.val < d then l.val + a.val else l.val + a.val - d := by
          split_ifs with hlt
          · exact Nat.mod_eq_of_lt hlt
          · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [h1, h2] at heq
        split_ifs at heq <;> omega
      rw [if_neg hne, if_neg hjl, mul_zero]
  · intro i _ hi
    have hne : i.val ≠ (j.val + a.val) % d := fun heq => hi (Fin.ext heq)
    simp [hne]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-! ### Part 3: One-site embedding, commutator seminorm, partial trace, and Eq. (6) twirling -/

/-- Embed a single-site operator `u` at site `y` on a ring with varying site dimensions `D`. -/
def embedSiteGeneral {L : ℕ} (D : Fin L → ℕ) (y : Fin L)
    (u : Matrix (Fin (D y)) (Fin (D y)) ℂ) :
    Matrix ((x : Fin L) → Fin (D x)) ((x : Fin L) → Fin (D x)) ℂ :=
  fun σ τ => if ∀ z : Fin L, z ≠ y → σ z = τ z then u (σ y) (τ y) else 0

/-- Normalized partial trace over site `y`, tensored with identity at `y`: `E_{{y}ᶜ}(A)`. -/
noncomputable def traceOutSite {L : ℕ} (D : Fin L → ℕ) (y : Fin L)
    (A : Matrix ((x : Fin L) → Fin (D x)) ((x : Fin L) → Fin (D x)) ℂ) :
    Matrix ((x : Fin L) → Fin (D x)) ((x : Fin L) → Fin (D x)) ℂ :=
  fun σ τ =>
    if σ y = τ y then
      ((D y : ℂ)⁻¹) * ∑ α : Fin (D y), A (Function.update σ y α) (Function.update τ y α)
    else 0

/-- One-site unitary commutator seminorm `c_y(A) = sup_{u_y unitary} ‖[A, u_y]‖`. -/
noncomputable def siteCommNorm {L : ℕ} (D : Fin L → ℕ) (y : Fin L)
    (A : Matrix ((x : Fin L) → Fin (D x)) ((x : Fin L) → Fin (D x)) ℂ) : ℝ :=
  sSup { r : ℝ | ∃ u : Matrix (Fin (D y)) (Fin (D y)) ℂ,
    u * uᴴ = 1 ∧ uᴴ * u = 1 ∧
    r = opNorm (A * embedSiteGeneral D y u - embedSiteGeneral D y u * A) }

theorem embedSiteGeneral_unitary {L : ℕ} (D : Fin L → ℕ) (y : Fin L)
    {u : Matrix (Fin (D y)) (Fin (D y)) ℂ} (hu1 : u * uᴴ = 1) (hu2 : uᴴ * u = 1) :
    embedSiteGeneral D y u * (embedSiteGeneral D y u)ᴴ = 1 ∧
    (embedSiteGeneral D y u)ᴴ * embedSiteGeneral D y u = 1 := by
  constructor
  · ext σ τ
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, embedSiteGeneral, Matrix.one_apply]
    by_cases hout : ∀ z : Fin L, z ≠ y → σ z = τ z
    · have hsum : ∑ ρ : (x : Fin L) → Fin (D x),
          (if ∀ z, z ≠ y → σ z = ρ z then u (σ y) (ρ y) else 0) *
          star (if ∀ z, z ≠ y → τ z = ρ z then u (τ y) (ρ y) else 0) =
          ∑ α : Fin (D y), u (σ y) α * star (u (τ y) α) := by
        rw [← Finset.sum_subset (s₁ := Finset.univ.image (fun α : Fin (D y) => Function.update σ y α))
          (Finset.subset_univ _)]
        · rw [Finset.sum_image (fun α₁ _ α₂ _ h => by
            have := congrFun h y; simpa using this)]
          refine Finset.sum_congr rfl (fun α _ => ?_)
          have h1 : ∀ z : Fin L, z ≠ y → σ z = Function.update σ y α z := fun z hz => by
            simp [Function.update_of_ne hz]
          have h2 : ∀ z : Fin L, z ≠ y → τ z = Function.update σ y α z := fun z hz => by
            rw [← hout z hz, Function.update_of_ne hz]
          rw [if_pos h1, if_pos h2, Function.update_self]
        · intro ρ _ hnot
          have hne : ¬ (∀ z : Fin L, z ≠ y → σ z = ρ z) := by
            intro hall
            apply hnot
            rw [Finset.mem_image]
            refine ⟨ρ y, Finset.mem_univ _, ?_⟩
            funext z
            by_cases hz : z = y
            · rw [hz, Function.update_self]
            · rw [Function.update_of_ne hz, hall z hz]
          simp [hne]
      rw [hsum]
      have huE := congrFun (congrFun hu1 (σ y)) (τ y)
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at huE
      rw [huE]
      have heq : σ = τ ↔ σ y = τ y := by
        refine ⟨fun h => by rw [h], fun h => ?_⟩
        funext z
        by_cases hz : z = y
        · rw [hz]; exact h
        · exact hout z hz
      by_cases h : σ = τ
      · simp [h, heq.mp h]
      · simp [h, mt heq.mpr h]
    · have hne : σ ≠ τ := fun h => hout (fun z _ => by rw [h])
      rw [if_neg hne]
      refine Finset.sum_eq_zero (fun ρ _ => ?_)
      by_cases h1 : ∀ z : Fin L, z ≠ y → σ z = ρ z
      · have h2 : ¬ (∀ z : Fin L, z ≠ y → τ z = ρ z) := fun h2 =>
          hout (fun z hz => (h1 z hz).trans (h2 z hz).symm)
        simp [h2]
      · simp [h1]
  · ext σ τ
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, embedSiteGeneral, Matrix.one_apply]
    by_cases hout : ∀ z : Fin L, z ≠ y → σ z = τ z
    · have hsum : ∑ ρ : (x : Fin L) → Fin (D x),
          star (if ∀ z, z ≠ y → ρ z = σ z then u (ρ y) (σ y) else 0) *
          (if ∀ z, z ≠ y → ρ z = τ z then u (ρ y) (τ y) else 0) =
          ∑ α : Fin (D y), star (u α (σ y)) * u α (τ y) := by
        rw [← Finset.sum_subset (s₁ := Finset.univ.image (fun α : Fin (D y) => Function.update σ y α))
          (Finset.subset_univ _)]
        · rw [Finset.sum_image (fun α₁ _ α₂ _ h => by
            have := congrFun h y; simpa using this)]
          refine Finset.sum_congr rfl (fun α _ => ?_)
          have h1 : ∀ z : Fin L, z ≠ y → Function.update σ y α z = σ z := fun z hz => by
            simp [Function.update_of_ne hz]
          have h2 : ∀ z : Fin L, z ≠ y → Function.update σ y α z = τ z := fun z hz => by
            rw [Function.update_of_ne hz, hout z hz]
          rw [if_pos h1, if_pos h2, Function.update_self]
        · intro ρ _ hnot
          have hne : ¬ (∀ z : Fin L, z ≠ y → ρ z = σ z) := by
            intro hall
            apply hnot
            rw [Finset.mem_image]
            refine ⟨ρ y, Finset.mem_univ _, ?_⟩
            funext z
            by_cases hz : z = y
            · rw [hz, Function.update_self]
            · rw [Function.update_of_ne hz, (hall z hz).symm]
          simp [hne]
      rw [hsum]
      have huE := congrFun (congrFun hu2 (σ y)) (τ y)
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at huE
      rw [huE]
      have heq : σ = τ ↔ σ y = τ y := by
        refine ⟨fun h => by rw [h], fun h => ?_⟩
        funext z
        by_cases hz : z = y
        · rw [hz]; exact h
        · exact hout z hz
      by_cases h : σ = τ
      · simp [h, heq.mp h]
      · simp [h, mt heq.mpr h]
    · have hne : σ ≠ τ := fun h => hout (fun z _ => by rw [h])
      rw [if_neg hne]
      refine Finset.sum_eq_zero (fun ρ _ => ?_)
      by_cases h1 : ∀ z : Fin L, z ≠ y → ρ z = σ z
      · have h2 : ¬ (∀ z : Fin L, z ≠ y → ρ z = τ z) := fun h2 =>
          hout (fun z hz => (h1 z hz).symm.trans (h2 z hz))
        simp [h2]
      · simp [h1]

theorem siteCommNorm_le_two_opNorm {L : ℕ} (D : Fin L → ℕ) (y : Fin L)
    (A : Matrix ((x : Fin L) → Fin (D x)) ((x : Fin L) → Fin (D x)) ℂ) :
    siteCommNorm D y A ≤ 2 * opNorm A := by
  unfold siteCommNorm
  apply csSup_le
  · refine ⟨0, 1, by simp, by simp, ?_⟩
    have h1 : embedSiteGeneral D y (1 : Matrix (Fin (D y)) (Fin (D y)) ℂ) = 1 := by
      ext σ τ; dsimp only [embedSiteGeneral]; simp only [Matrix.one_apply]
      by_cases h : σ = τ
      · subst h; simp
      · rw [if_neg h]
        split_ifs with hout heq
        · exfalso
          apply h
          funext z
          by_cases hz : z = y
          · rw [hz]; exact heq
          · exact hout z hz
        · rfl
        · rfl
    rw [h1, Matrix.mul_one, Matrix.one_mul, sub_self, opNorm_zero]
  · rintro r ⟨u, hu1, hu2, rfl⟩
    have hEU := embedSiteGeneral_unitary D y hu1 hu2
    calc opNorm (A * embedSiteGeneral D y u - embedSiteGeneral D y u * A)
        ≤ opNorm (A * embedSiteGeneral D y u) + opNorm (embedSiteGeneral D y u * A) := opNorm_sub_le _ _
      _ = opNorm A + opNorm A := by
          rw [opNorm_mul_unitary_right hEU.1 hEU.2, opNorm_mul_unitary_left hEU.1 hEU.2]
      _ = 2 * opNorm A := by ring

theorem le_siteCommNorm {L : ℕ} (D : Fin L → ℕ) (y : Fin L)
    (A : Matrix ((x : Fin L) → Fin (D x)) ((x : Fin L) → Fin (D x)) ℂ)
    {u : Matrix (Fin (D y)) (Fin (D y)) ℂ} (hu1 : u * uᴴ = 1) (hu2 : uᴴ * u = 1) :
    opNorm (A * embedSiteGeneral D y u - embedSiteGeneral D y u * A) ≤ siteCommNorm D y A := by
  unfold siteCommNorm
  apply le_csSup
  · refine ⟨2 * opNorm A, ?_⟩
    rintro r ⟨v, hv1, hv2, rfl⟩
    have hEV := embedSiteGeneral_unitary D y hv1 hv2
    calc opNorm (A * embedSiteGeneral D y v - embedSiteGeneral D y v * A)
        ≤ opNorm (A * embedSiteGeneral D y v) + opNorm (embedSiteGeneral D y v * A) := opNorm_sub_le _ _
      _ = 2 * opNorm A := by
          rw [opNorm_mul_unitary_right hEV.1 hEV.2, opNorm_mul_unitary_left hEV.1 hEV.2]; ring
  · exact ⟨u, hu1, hu2, rfl⟩

/-- **Exact finite Weyl clock-and-shift 1-design averaging identity:**
`(1 / (D y)²) ∑_{a, b : Fin (D y)} U_{a,b} A U_{a,b}ᴴ = traceOutSite D y A`. -/
theorem traceOutSite_eq_weyl_avg {L : ℕ} (D : Fin L → ℕ) (y : Fin L) (hDy : 0 < D y)
    (A : Matrix ((x : Fin L) → Fin (D x)) ((x : Fin L) → Fin (D x)) ℂ) :
    (((D y : ℂ) ^ 2)⁻¹) •
      ∑ a : Fin (D y), ∑ b : Fin (D y),
        embedSiteGeneral D y (weylUnitary (D y) a b) * A *
        (embedSiteGeneral D y (weylUnitary (D y) a b))ᴴ =
    traceOutSite D y A := by
  ext σ τ
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply, traceOutSite]
  -- Evaluate `(U_{a,b} * A * U_{a,b}ᴴ) σ τ` explicitly!
  have hconj : ∀ (a b : Fin (D y)),
      (embedSiteGeneral D y (weylUnitary (D y) a b) * A *
        (embedSiteGeneral D y (weylUnitary (D y) a b))ᴴ) σ τ =
      let kσ : Fin (D y) := ⟨((σ y).val + D y - a.val) % D y, Nat.mod_lt _ hDy⟩
      let kτ : Fin (D y) := ⟨((τ y).val + D y - a.val) % D y, Nat.mod_lt _ hDy⟩
      (rootOfUnity (D y) ^ (b.val * kσ.val) * star (rootOfUnity (D y) ^ (b.val * kτ.val))) *
        A (Function.update σ y kσ) (Function.update τ y kτ) := by
    intro a b
    dsimp only
    let kσ : Fin (D y) := ⟨((σ y).val + D y - a.val) % D y, Nat.mod_lt _ hDy⟩
    let kτ : Fin (D y) := ⟨((τ y).val + D y - a.val) % D y, Nat.mod_lt _ hDy⟩
    have hkσ_eq : (kσ.val + a.val) % D y = (σ y).val := by
      dsimp only [kσ]; rw [Nat.mod_add_mod]
      have : (σ y).val + D y - a.val + a.val = (σ y).val + D y := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (σ y).isLt]
    have hkτ_eq : (kτ.val + a.val) % D y = (τ y).val := by
      dsimp only [kτ]; rw [Nat.mod_add_mod]
      have : (τ y).val + D y - a.val + a.val = (τ y).val + D y := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (τ y).isLt]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
    rw [Finset.sum_eq_single (Function.update τ y kτ)]
    · rw [Finset.sum_eq_single (Function.update σ y kσ)]
      · have h1 : embedSiteGeneral D y (weylUnitary (D y) a b) σ (Function.update σ y kσ) =
            rootOfUnity (D y) ^ (b.val * kσ.val) := by
          dsimp only [embedSiteGeneral, weylUnitary]
          rw [if_pos (fun z hz => by simp [Function.update_of_ne hz]),
            Function.update_self, if_pos hkσ_eq.symm]
        have h2 : embedSiteGeneral D y (weylUnitary (D y) a b) τ (Function.update τ y kτ) =
            rootOfUnity (D y) ^ (b.val * kτ.val) := by
          dsimp only [embedSiteGeneral, weylUnitary]
          rw [if_pos (fun z hz => by simp [Function.update_of_ne hz]),
            Function.update_self, if_pos hkτ_eq.symm]
        rw [h1, h2]; ring
      · intro ρ _ hρ
        have hzero : embedSiteGeneral D y (weylUnitary (D y) a b) σ ρ = 0 := by
          dsimp only [embedSiteGeneral, weylUnitary]
          split_ifs with hout hmod
          · exfalso; apply hρ; funext z
            by_cases hz : z = y
            · rw [hz, Function.update_self]
              ext
              dsimp only [kσ]
              have h1 : ((ρ y).val + a.val) % D y =
                  if (ρ y).val + a.val < D y then (ρ y).val + a.val else (ρ y).val + a.val - D y := by
                split_ifs with hlt
                · exact Nat.mod_eq_of_lt hlt
                · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
              have h2 : ((σ y).val + D y - a.val) % D y =
                  if a.val ≤ (σ y).val then (σ y).val - a.val else (σ y).val + D y - a.val := by
                split_ifs with hle
                · have : (σ y).val + D y - a.val = ((σ y).val - a.val) + D y := by omega
                  rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
                · exact Nat.mod_eq_of_lt (by omega)
              rw [h1] at hmod; rw [h2]; split_ifs at hmod ⊢ <;> omega
            · rw [Function.update_of_ne hz, (hout z hz).symm]
          · rfl
          · rfl
        rw [hzero, zero_mul]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · intro ρ _ hρ
      have hzero : embedSiteGeneral D y (weylUnitary (D y) a b) τ ρ = 0 := by
        dsimp only [embedSiteGeneral, weylUnitary]
        split_ifs with hout hmod
        · exfalso; apply hρ; funext z
          by_cases hz : z = y
          · rw [hz, Function.update_self]
            ext
            dsimp only [kτ]
            have h1 : ((ρ y).val + a.val) % D y =
                if (ρ y).val + a.val < D y then (ρ y).val + a.val else (ρ y).val + a.val - D y := by
              split_ifs with hlt
              · exact Nat.mod_eq_of_lt hlt
              · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
            have h2 : ((τ y).val + D y - a.val) % D y =
                if a.val ≤ (τ y).val then (τ y).val - a.val else (τ y).val + D y - a.val := by
              split_ifs with hle
              · have : (τ y).val + D y - a.val = ((τ y).val - a.val) + D y := by omega
                rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
              · exact Nat.mod_eq_of_lt (by omega)
            rw [h1] at hmod; rw [h2]; split_ifs at hmod ⊢ <;> omega
          · rw [Function.update_of_ne hz, (hout z hz).symm]
        · rfl
        · rfl
      rw [hzero, star_zero, mul_zero]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  simp_rw [hconj, ← Finset.sum_mul]
  have hortho : ∀ a : Fin (D y),
      ∑ b : Fin (D y),
        rootOfUnity (D y) ^ (b.val * (((σ y).val + D y - a.val) % D y)) *
          star (rootOfUnity (D y) ^ (b.val * (((τ y).val + D y - a.val) % D y))) =
      if (⟨((σ y).val + D y - a.val) % D y, Nat.mod_lt _ hDy⟩ : Fin (D y)) =
          ⟨((τ y).val + D y - a.val) % D y, Nat.mod_lt _ hDy⟩ then (D y : ℂ) else 0 := fun a =>
    sum_rootOfUnity_ortho hDy
      ⟨((σ y).val + D y - a.val) % D y, Nat.mod_lt _ hDy⟩
      ⟨((τ y).val + D y - a.val) % D y, Nat.mod_lt _ hDy⟩
  simp_rw [hortho]
  by_cases hστ : σ y = τ y
  · rw [if_pos hστ]
    have hkeq : ∀ a : Fin (D y),
        (⟨((σ y).val + D y - a.val) % D y, Nat.mod_lt _ hDy⟩ : Fin (D y)) =
        ⟨((τ y).val + D y - a.val) % D y, Nat.mod_lt _ hDy⟩ := fun a => by rw [hστ]
    have hsum_a : ∑ a : Fin (D y),
        (if (⟨((σ y).val + D y - a.val) % D y, Nat.mod_lt _ hDy⟩ : Fin (D y)) =
            ⟨((τ y).val + D y - a.val) % D y, Nat.mod_lt _ hDy⟩ then (D y : ℂ) else 0) *
        A (Function.update σ y ⟨((σ y).val + D y - a.val) % D y, Nat.mod_lt _ hDy⟩)
          (Function.update τ y ⟨((τ y).val + D y - a.val) % D y, Nat.mod_lt _ hDy⟩) =
        (D y : ℂ) * ∑ α : Fin (D y), A (Function.update σ y α) (Function.update τ y α) := by
      have hterm : ∀ a : Fin (D y),
          (if (⟨((σ y).val + D y - a.val) % D y, Nat.mod_lt _ hDy⟩ : Fin (D y)) =
              ⟨((τ y).val + D y - a.val) % D y, Nat.mod_lt _ hDy⟩ then (D y : ℂ) else 0) *
          A (Function.update σ y ⟨((σ y).val + D y - a.val) % D y, Nat.mod_lt _ hDy⟩)
            (Function.update τ y ⟨((τ y).val + D y - a.val) % D y, Nat.mod_lt _ hDy⟩) =
          (D y : ℂ) * A (Function.update σ y ⟨((σ y).val + D y - a.val) % D y, Nat.mod_lt _ hDy⟩)
            (Function.update τ y ⟨((σ y).val + D y - a.val) % D y, Nat.mod_lt _ hDy⟩) := by
        intro a; rw [if_pos (hkeq a), hkeq a]
      simp_rw [hterm, ← Finset.mul_sum]
      congr 1
      let e : Fin (D y) → Fin (D y) :=
        fun a => ⟨((σ y).val + D y - a.val) % D y, Nat.mod_lt _ hDy⟩
      have he_bij : Function.Bijective e := by
        refine Finite.injective_iff_bijective.mp (fun a₁ a₂ ha => ?_)
        have hval := congrArg Fin.val ha
        dsimp only [e] at hval
        have h1 : ((σ y).val + D y - a₁.val) % D y =
            if a₁.val ≤ (σ y).val then (σ y).val - a₁.val else (σ y).val + D y - a₁.val := by
          split_ifs with hle
          · have : (σ y).val + D y - a₁.val = ((σ y).val - a₁.val) + D y := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          · exact Nat.mod_eq_of_lt (by omega)
        have h2 : ((σ y).val + D y - a₂.val) % D y =
            if a₂.val ≤ (σ y).val then (σ y).val - a₂.val else (σ y).val + D y - a₂.val := by
          split_ifs with hle
          · have : (σ y).val + D y - a₂.val = ((σ y).val - a₂.val) + D y := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          · exact Nat.mod_eq_of_lt (by omega)
        rw [h1, h2] at hval
        ext; split_ifs at hval <;> omega
      exact Fintype.sum_bijective e he_bij
        (fun a => A (Function.update σ y (e a)) (Function.update τ y (e a)))
        (fun α => A (Function.update σ y α) (Function.update τ y α)) (fun _ => rfl)
    rw [hsum_a]
    have hDyC : (D y : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hDy)
    field_simp [hDyC]
  · rw [if_neg hστ]
    have hzero : ∀ a : Fin (D y),
        (⟨((σ y).val + D y - a.val) % D y, Nat.mod_lt _ hDy⟩ : Fin (D y)) ≠
        ⟨((τ y).val + D y - a.val) % D y, Nat.mod_lt _ hDy⟩ := by
      intro a heq
      apply hστ
      have hval : ((σ y).val + D y - a.val) % D y = ((τ y).val + D y - a.val) % D y :=
        congrArg Fin.val heq
      have h1 : ((σ y).val + D y - a.val) % D y =
          if a.val ≤ (σ y).val then (σ y).val - a.val else (σ y).val + D y - a.val := by
        split_ifs with hle
        · have : (σ y).val + D y - a.val = ((σ y).val - a.val) + D y := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        · exact Nat.mod_eq_of_lt (by omega)
      have h2 : ((τ y).val + D y - a.val) % D y =
          if a.val ≤ (τ y).val then (τ y).val - a.val else (τ y).val + D y - a.val := by
        split_ifs with hle
        · have : (τ y).val + D y - a.val = ((τ y).val - a.val) + D y := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        · exact Nat.mod_eq_of_lt (by omega)
      rw [h1, h2] at hval
      ext; split_ifs at hval <;> omega
    have hsum0 : ∑ a : Fin (D y),
        (if (⟨((σ y).val + D y - a.val) % D y, Nat.mod_lt _ hDy⟩ : Fin (D y)) =
            ⟨((τ y).val + D y - a.val) % D y, Nat.mod_lt _ hDy⟩ then (D y : ℂ) else 0) *
        A (Function.update σ y ⟨((σ y).val + D y - a.val) % D y, Nat.mod_lt _ hDy⟩)
          (Function.update τ y ⟨((τ y).val + D y - a.val) % D y, Nat.mod_lt _ hDy⟩) = 0 :=
      Finset.sum_eq_zero (fun a _ => by rw [if_neg (hzero a), zero_mul])
    rw [hsum0, mul_zero]

/-- Single-site twirling bound: `opNorm (A - traceOutSite D y A) ≤ siteCommNorm D y A`. -/
theorem opNorm_sub_traceOutSite_le {L : ℕ} (D : Fin L → ℕ) (y : Fin L) (hDy : 0 < D y)
    (A : Matrix ((x : Fin L) → Fin (D x)) ((x : Fin L) → Fin (D x)) ℂ) :
    opNorm (A - traceOutSite D y A) ≤ siteCommNorm D y A := by
  have hDyC : (D y : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hDy)
  have hDy2C : ((D y : ℂ) ^ 2) ≠ 0 := pow_ne_zero 2 hDyC
  have hdiff : A - traceOutSite D y A =
      (((D y : ℂ) ^ 2)⁻¹) • ∑ a : Fin (D y), ∑ b : Fin (D y),
        (A * embedSiteGeneral D y (weylUnitary (D y) a b) -
          embedSiteGeneral D y (weylUnitary (D y) a b) * A) *
        (embedSiteGeneral D y (weylUnitary (D y) a b))ᴴ := by
    rw [← traceOutSite_eq_weyl_avg D y hDy A]
    have hterm : ∀ a b : Fin (D y),
        (A * embedSiteGeneral D y (weylUnitary (D y) a b) -
          embedSiteGeneral D y (weylUnitary (D y) a b) * A) *
        (embedSiteGeneral D y (weylUnitary (D y) a b))ᴴ =
        A - embedSiteGeneral D y (weylUnitary (D y) a b) * A *
          (embedSiteGeneral D y (weylUnitary (D y) a b))ᴴ := by
      intro a b
      have hU := embedSiteGeneral_unitary D y (weylUnitary_mul_conj a b) (weylUnitary_conj_mul a b)
      rw [Matrix.sub_mul, Matrix.mul_assoc, hU.1, Matrix.mul_one]
    simp_rw [hterm, Finset.sum_sub_distrib, smul_sub]
    congr 1
    ext σ τ
    rw [Matrix.smul_apply, Matrix.sum_apply]
    simp_rw [Matrix.sum_apply]
    simp only [smul_eq_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hmul : A σ τ = ((D y : ℂ) ^ 2)⁻¹ * ((D y : ℂ) * ((D y : ℂ) * A σ τ)) := by
      field_simp [hDyC]
    exact hmul
  rw [hdiff, opNorm_smul]
  have hnorm_inv : ‖(((D y : ℂ) ^ 2)⁻¹)‖ = ((D y : ℝ) ^ 2)⁻¹ := by
    rw [norm_inv, norm_pow, Complex.norm_natCast]
  rw [hnorm_inv]
  have hsum_le :
      opNorm (∑ a : Fin (D y), ∑ b : Fin (D y),
        (A * embedSiteGeneral D y (weylUnitary (D y) a b) -
          embedSiteGeneral D y (weylUnitary (D y) a b) * A) *
        (embedSiteGeneral D y (weylUnitary (D y) a b))ᴴ) ≤
      ∑ _a : Fin (D y), ∑ _b : Fin (D y), siteCommNorm D y A := by
    refine le_trans (opNorm_sum_le _ _) (Finset.sum_le_sum (fun a _ => ?_))
    refine le_trans (opNorm_sum_le _ _) (Finset.sum_le_sum (fun b _ => ?_))
    have hU := embedSiteGeneral_unitary D y (weylUnitary_mul_conj a b) (weylUnitary_conj_mul a b)
    have hUstar1 : (embedSiteGeneral D y (weylUnitary (D y) a b))ᴴ *
        ((embedSiteGeneral D y (weylUnitary (D y) a b))ᴴ)ᴴ = 1 := by
      simpa [Matrix.conjTranspose_conjTranspose] using hU.2
    have hUstar2 : ((embedSiteGeneral D y (weylUnitary (D y) a b))ᴴ)ᴴ *
        (embedSiteGeneral D y (weylUnitary (D y) a b))ᴴ = 1 := by
      simpa [Matrix.conjTranspose_conjTranspose] using hU.1
    rw [opNorm_mul_unitary_right hUstar1 hUstar2]
    exact le_siteCommNorm D y A (weylUnitary_mul_conj a b) (weylUnitary_conj_mul a b)
  have hconst : ∑ _a : Fin (D y), ∑ _b : Fin (D y), siteCommNorm D y A =
      ((D y : ℝ) ^ 2) * siteCommNorm D y A := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hDyR : (0 : ℝ) < (D y : ℝ) := by exact_mod_cast hDy
  calc ((D y : ℝ) ^ 2)⁻¹ * opNorm _
      ≤ ((D y : ℝ) ^ 2)⁻¹ * (((D y : ℝ) ^ 2) * siteCommNorm D y A) := by
        rw [← hconst]; exact mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ = siteCommNorm D y A := by field_simp [ne_of_gt hDyR]

/-- `traceOutSite D y` is a contraction in operator norm. -/
theorem opNorm_traceOutSite_le {L : ℕ} (D : Fin L → ℕ) (y : Fin L) (hDy : 0 < D y)
    (A : Matrix ((x : Fin L) → Fin (D x)) ((x : Fin L) → Fin (D x)) ℂ) :
    opNorm (traceOutSite D y A) ≤ opNorm A := by
  rw [← traceOutSite_eq_weyl_avg D y hDy A, opNorm_smul]
  have hnorm_inv : ‖(((D y : ℂ) ^ 2)⁻¹)‖ = ((D y : ℝ) ^ 2)⁻¹ := by
    rw [norm_inv, norm_pow, Complex.norm_natCast]
  rw [hnorm_inv]
  have hsum_le :
      opNorm (∑ a : Fin (D y), ∑ b : Fin (D y),
        embedSiteGeneral D y (weylUnitary (D y) a b) * A *
        (embedSiteGeneral D y (weylUnitary (D y) a b))ᴴ) ≤
      ∑ _a : Fin (D y), ∑ _b : Fin (D y), opNorm A := by
    refine le_trans (opNorm_sum_le _ _) (Finset.sum_le_sum (fun a _ => ?_))
    refine le_trans (opNorm_sum_le _ _) (Finset.sum_le_sum (fun b _ => ?_))
    have hU := embedSiteGeneral_unitary D y (weylUnitary_mul_conj a b) (weylUnitary_conj_mul a b)
    rw [opNorm_conj_unitary hU.1 hU.2]
  have hconst : ∑ _a : Fin (D y), ∑ _b : Fin (D y), opNorm A = ((D y : ℝ) ^ 2) * opNorm A := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hDyR : (0 : ℝ) < (D y : ℝ) := by exact_mod_cast hDy
  calc ((D y : ℝ) ^ 2)⁻¹ * opNorm _
      ≤ ((D y : ℝ) ^ 2)⁻¹ * (((D y : ℝ) ^ 2) * opNorm A) := by
        rw [← hconst]; exact mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ = opNorm A := by field_simp [ne_of_gt hDyR]

/-- Single-site operators on distinct sites `y ≠ z` commute. -/
theorem embedSiteGeneral_comm {L : ℕ} (D : Fin L → ℕ) {y z : Fin L} (hyz : y ≠ z)
    (u : Matrix (Fin (D y)) (Fin (D y)) ℂ) (v : Matrix (Fin (D z)) (Fin (D z)) ℂ) :
    embedSiteGeneral D y u * embedSiteGeneral D z v =
    embedSiteGeneral D z v * embedSiteGeneral D y u := by
  ext σ τ
  simp only [Matrix.mul_apply, embedSiteGeneral]
  have hLHS : ∑ ρ : (x : Fin L) → Fin (D x),
      (if ∀ w, w ≠ y → σ w = ρ w then u (σ y) (ρ y) else 0) *
      (if ∀ w, w ≠ z → ρ w = τ w then v (ρ z) (τ z) else 0) =
      if ∀ w, w ≠ y → w ≠ z → σ w = τ w then u (σ y) (τ y) * v (σ z) (τ z) else 0 := by
    let ρ₀ : (x : Fin L) → Fin (D x) := Function.update σ y (τ y)
    rw [Finset.sum_eq_single ρ₀]
    · by_cases hout : ∀ w, w ≠ y → w ≠ z → σ w = τ w
      · rw [if_pos hout]
        have h1 : ∀ w, w ≠ y → σ w = ρ₀ w := fun w hw => by simp [ρ₀, Function.update_of_ne hw]
        have h2 : ∀ w, w ≠ z → ρ₀ w = τ w := fun w hw => by
          by_cases hwy : w = y
          · rw [hwy]; simp [ρ₀]
          · simp [ρ₀, Function.update_of_ne hwy, hout w hwy hw]
        have hρy : ρ₀ y = τ y := by simp [ρ₀]
        have hρz : ρ₀ z = σ z := by simp [ρ₀, Function.update_of_ne hyz.symm]
        rw [if_pos h1, if_pos h2, hρy, hρz]
      · rw [if_neg hout]
        split_ifs with h1 h2
        · exfalso; exact hout (fun w hwy hwz => (h1 w hwy).trans (h2 w hwz))
        · simp
        · simp
        · simp
    · intro ρ _ hρ
      split_ifs with h1 h2
      · exfalso; apply hρ; funext w
        dsimp only [ρ₀]
        by_cases hwy : w = y
        · rw [hwy, Function.update_self]; exact h2 y hyz
        · rw [Function.update_of_ne hwy]; exact (h1 w hwy).symm
      · simp
      · simp
      · simp
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  have hRHS : ∑ ρ : (x : Fin L) → Fin (D x),
      (if ∀ w, w ≠ z → σ w = ρ w then v (σ z) (ρ z) else 0) *
      (if ∀ w, w ≠ y → ρ w = τ w then u (ρ y) (τ y) else 0) =
      if ∀ w, w ≠ y → w ≠ z → σ w = τ w then u (σ y) (τ y) * v (σ z) (τ z) else 0 := by
    let ρ₁ : (x : Fin L) → Fin (D x) := Function.update σ z (τ z)
    rw [Finset.sum_eq_single ρ₁]
    · by_cases hout : ∀ w, w ≠ y → w ≠ z → σ w = τ w
      · rw [if_pos hout]
        have h1 : ∀ w, w ≠ z → σ w = ρ₁ w := fun w hw => by simp [ρ₁, Function.update_of_ne hw]
        have h2 : ∀ w, w ≠ y → ρ₁ w = τ w := fun w hw => by
          by_cases hwz : w = z
          · rw [hwz]; simp [ρ₁]
          · simp [ρ₁, Function.update_of_ne hwz, hout w hw hwz]
        have hρz : ρ₁ z = τ z := by simp [ρ₁]
        have hρy : ρ₁ y = σ y := by simp [ρ₁, Function.update_of_ne hyz]
        rw [if_pos h1, if_pos h2, hρy, hρz, mul_comm]
      · rw [if_neg hout]
        split_ifs with h1 h2
        · exfalso; exact hout (fun w hwy hwz => (h1 w hwz).trans (h2 w hwy))
        · simp
        · simp
        · simp
    · intro ρ _ hρ
      split_ifs with h1 h2
      · exfalso; apply hρ; funext w
        dsimp only [ρ₁]
        by_cases hwz : w = z
        · rw [hwz, Function.update_self]; exact h2 z hyz.symm
        · rw [Function.update_of_ne hwz]; exact (h1 w hwz).symm
      · simp
      · simp
      · simp
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  rw [hLHS, hRHS]

/-- Tracing out site `y` does not increase `siteCommNorm D z` for any `z ≠ y`. -/
theorem siteCommNorm_traceOutSite_le {L : ℕ} (D : Fin L → ℕ) {y z : Fin L} (hyz : y ≠ z)
    (hDy : 0 < D y)
    (A : Matrix ((x : Fin L) → Fin (D x)) ((x : Fin L) → Fin (D x)) ℂ) :
    siteCommNorm D z (traceOutSite D y A) ≤ siteCommNorm D z A := by
  unfold siteCommNorm
  apply csSup_le
  · refine ⟨0, 1, by simp, by simp, ?_⟩
    have h1 : embedSiteGeneral D z (1 : Matrix (Fin (D z)) (Fin (D z)) ℂ) = 1 := by
      ext σ τ; dsimp only [embedSiteGeneral]; simp only [Matrix.one_apply]
      by_cases h : σ = τ
      · subst h; simp
      · rw [if_neg h]
        split_ifs with hout heq
        · exfalso
          apply h
          funext w
          by_cases hw : w = z
          · rw [hw]; exact heq
          · exact hout w hw
        · rfl
        · rfl
    rw [h1, Matrix.mul_one, Matrix.one_mul, sub_self, opNorm_zero]
  · rintro r ⟨v, hv1, hv2, rfl⟩
    have hcomm : traceOutSite D y A * embedSiteGeneral D z v -
        embedSiteGeneral D z v * traceOutSite D y A =
        traceOutSite D y (A * embedSiteGeneral D z v - embedSiteGeneral D z v * A) := by
      rw [← traceOutSite_eq_weyl_avg D y hDy A, ← traceOutSite_eq_weyl_avg D y hDy]
      rw [Matrix.smul_mul, Matrix.mul_smul, ← smul_sub, Finset.sum_mul, Finset.mul_sum]
      congr 1
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun b _ => ?_)
      have hc1 := embedSiteGeneral_comm D hyz (weylUnitary (D y) a b) v
      have hc2 := embedSiteGeneral_comm D hyz (weylUnitary (D y) a b)ᴴ v
      have hH : (embedSiteGeneral D y (weylUnitary (D y) a b))ᴴ =
          embedSiteGeneral D y (weylUnitary (D y) a b)ᴴ := by
        ext σ τ; simp only [Matrix.conjTranspose_apply, embedSiteGeneral]
        split_ifs with h1 h2 h2
        · rfl
        · exact absurd (fun w hw => (h1 w hw).symm) h2
        · exact absurd (fun w hw => (h2 w hw).symm) h1
        · exact star_zero ℂ
      rw [hH]
      have hL1 : embedSiteGeneral D y (weylUnitary (D y) a b) * A *
            embedSiteGeneral D y (weylUnitary (D y) a b)ᴴ * embedSiteGeneral D z v =
          embedSiteGeneral D y (weylUnitary (D y) a b) * (A * embedSiteGeneral D z v) *
            embedSiteGeneral D y (weylUnitary (D y) a b)ᴴ := by
        calc _ = embedSiteGeneral D y (weylUnitary (D y) a b) * A *
              (embedSiteGeneral D y (weylUnitary (D y) a b)ᴴ * embedSiteGeneral D z v) := by
              rw [Matrix.mul_assoc]
          _ = embedSiteGeneral D y (weylUnitary (D y) a b) * A *
              (embedSiteGeneral D z v * embedSiteGeneral D y (weylUnitary (D y) a b)ᴴ) := by
              rw [hc2]
          _ = _ := by simp only [Matrix.mul_assoc]
      have hR1 : embedSiteGeneral D z v *
            (embedSiteGeneral D y (weylUnitary (D y) a b) * A *
              embedSiteGeneral D y (weylUnitary (D y) a b)ᴴ) =
          embedSiteGeneral D y (weylUnitary (D y) a b) * (embedSiteGeneral D z v * A) *
            embedSiteGeneral D y (weylUnitary (D y) a b)ᴴ := by
        calc _ = (embedSiteGeneral D z v * embedSiteGeneral D y (weylUnitary (D y) a b)) *
              (A * embedSiteGeneral D y (weylUnitary (D y) a b)ᴴ) := by
              simp only [Matrix.mul_assoc]
          _ = (embedSiteGeneral D y (weylUnitary (D y) a b) * embedSiteGeneral D z v) *
              (A * embedSiteGeneral D y (weylUnitary (D y) a b)ᴴ) := by
              rw [← hc1]
          _ = _ := by simp only [Matrix.mul_assoc]
      rw [hL1, hR1, ← Matrix.sub_mul, ← Matrix.mul_sub]
    rw [hcomm]
    exact le_trans (opNorm_traceOutSite_le D y hDy _) (le_siteCommNorm D z A hv1 hv2)

/-- Iterated normalized partial trace over a list of sites `ys`. -/
noncomputable def traceOutList {L : ℕ} (D : Fin L → ℕ) (ys : List (Fin L))
    (A : Matrix ((x : Fin L) → Fin (D x)) ((x : Fin L) → Fin (D x)) ℂ) :
    Matrix ((x : Fin L) → Fin (D x)) ((x : Fin L) → Fin (D x)) ℂ :=
  ys.foldl (fun acc y => traceOutSite D y acc) A

/-- **Equation (6) twirling bound:** telescoping `traceOutList` over any nodup list `ys` gives
`opNorm (A - traceOutList D ys A) ≤ ∑ y ∈ ys.toFinset, siteCommNorm D y A`. -/
theorem opNorm_sub_traceOutList_le {L : ℕ} (D : Fin L → ℕ) (hD : ∀ x, 0 < D x)
    (ys : List (Fin L)) (hnodup : ys.Nodup)
    (A : Matrix ((x : Fin L) → Fin (D x)) ((x : Fin L) → Fin (D x)) ℂ) :
    opNorm (A - traceOutList D ys A) ≤ (ys.map (fun y => siteCommNorm D y A)).sum := by
  induction ys generalizing A with
  | nil => simp [traceOutList, opNorm_zero]
  | cons y tl ih =>
    rcases List.nodup_cons.mp hnodup with ⟨hnotmem, hnodup_tl⟩
    simp only [traceOutList, List.foldl_cons, List.map_cons, List.sum_cons]
    have htri : opNorm (A - traceOutList D tl (traceOutSite D y A)) ≤
        opNorm (A - traceOutSite D y A) + opNorm (traceOutSite D y A - traceOutList D tl (traceOutSite D y A)) := by
      have : A - traceOutList D tl (traceOutSite D y A) =
          (A - traceOutSite D y A) + (traceOutSite D y A - traceOutList D tl (traceOutSite D y A)) := by
        abel
      rw [this]
      exact opNorm_add_le _ _
    have hstep1 := opNorm_sub_traceOutSite_le D y (hD y) A
    have hstep2 := ih hnodup_tl (traceOutSite D y A)
    have htail : ∀ (l : List (Fin L)), y ∉ l →
        (l.map (fun z => siteCommNorm D z (traceOutSite D y A))).sum ≤
        (l.map (fun z => siteCommNorm D z A)).sum := by
      intro l
      induction l with
      | nil => intro _; simp
      | cons z rest ihr =>
        intro hnot
        simp only [List.map_cons, List.sum_cons]
        have hyz : y ≠ z := fun h => hnot (h ▸ List.mem_cons_self)
        have hnot' : y ∉ rest := fun h => hnot (List.mem_cons_of_mem z h)
        exact add_le_add (siteCommNorm_traceOutSite_le D hyz (hD y) A) (ihr hnot')
    have htail_tl := htail tl hnotmem
    change opNorm (A - traceOutList D tl (traceOutSite D y A)) ≤ _
    linarith

end UniqueGroundState1DSpectralGap
