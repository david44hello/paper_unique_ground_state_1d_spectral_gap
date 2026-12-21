-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import UniqueGroundState1DSpectralGap.Proofs.Eq14_Compactness

@[expose] public section

namespace UniqueGroundState1DSpectralGap

open scoped BigOperators Matrix ComplexOrder

/-! ## Section 2 Operator-Level Excess-Energy Bound (TeX Eq. (3))

Proves **100% unconditionally in pure Mathlib** (zero external inputs, no translation-invariance
assumption on the competing ground state `σ`) that for ANY translation-invariant finite-range
spin chain `spec`, ANY infinite-line ground state `σ : InfiniteLineState spec.d`, ANY translated
interval `[a, a + n)` of length `n > 2 * spec.r`, and ANY Hermitian operator-norm bound `M_p ≥ 0`
for `spec.p` (`M_p I ± spec.p ≥ 0`):
```
  0 ≤ σ_{[a, a+n)}(H_n) - E_n ≤ 6 * (spec.r - 1) * M_p
```
using the exact Section 2 Kraus replacement channel `R(X) = ∑_i A_i^* X A_i` with
`A_i = |ψ_n⟩⟨i|` (`ψ_n` a unit ground eigenvector of the untwisted ring Hamiltonian `H_n`). -/

/-! ### Part 1: Hermitian operator-norm bounds, `PosSemidef` transport, and `H_n ≥ E_n` -/

/-- Every Hermitian matrix `A` on a finite type admits an explicit nonnegative operator-norm bound
`M ≥ 0` with `M • 1 - A ≥ 0` and `M • 1 + A ≥ 0`. -/
theorem exists_hermitian_opNorm_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    ∃ M : ℝ, 0 ≤ M ∧
      ((M : ℂ) • (1 : Matrix ι ι ℂ) - A).PosSemidef ∧
      ((M : ℂ) • (1 : Matrix ι ι ℂ) + A).PosSemidef := by
  let M : ℝ := ∑ j : ι, |hA.eigenvalues j|
  have hM_nn : 0 ≤ M := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have hle_M : ∀ j : ι, |hA.eigenvalues j| ≤ M := fun j =>
    Finset.single_le_sum (f := fun i => |hA.eigenvalues i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
  have hquad_spec : ∀ v : ι → ℂ,
      (star v ⬝ᵥ (A *ᵥ v)).im = 0 ∧
      (star v ⬝ᵥ (A *ᵥ v)).re =
        ∑ j : ι, hA.eigenvalues j * ‖inner ℂ (hA.eigenvectorBasis j) (WithLp.toLp 2 v)‖ ^ 2 ∧
      (star v ⬝ᵥ v).re =
        ∑ j : ι, ‖inner ℂ (hA.eigenvectorBasis j) (WithLp.toLp 2 v)‖ ^ 2 := by
    intro v
    let vE : EuclideanSpace ℂ ι := WithLp.toLp 2 v
    have hrepr : v = ∑ j : ι, inner ℂ (hA.eigenvectorBasis j) vE • ⇑(hA.eigenvectorBasis j) := by
      ext σ
      have h := congrArg (fun x : EuclideanSpace ℂ ι => x σ) (hA.eigenvectorBasis.sum_repr' vE).symm
      simpa [vE, Finset.sum_apply] using h
    have hAv : A *ᵥ v = ∑ j : ι, (hA.eigenvalues j : ℂ) •
        (inner ℂ (hA.eigenvectorBasis j) vE • ⇑(hA.eigenvectorBasis j)) := by
      conv_lhs => rw [hrepr]
      rw [Matrix.mulVec_sum]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      have h1 := hA.mulVec_eigenvectorBasis j
      rw [Matrix.mulVec_smul, h1, RCLike.real_smul_eq_coe_smul (K := ℂ), smul_comm]; rfl
    have hdot_b : ∀ j, star v ⬝ᵥ ⇑(hA.eigenvectorBasis j) =
        star (inner ℂ (hA.eigenvectorBasis j) vE) := by
      intro j
      have h := inner_conj_symm (𝕜 := ℂ) (hA.eigenvectorBasis j) vE
      rw [← h, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
      exact (star_star (⇑(hA.eigenvectorBasis j) ⬝ᵥ star v)).symm
    have hqC : star v ⬝ᵥ (A *ᵥ v) =
        ((∑ j : ι, hA.eigenvalues j * ‖inner ℂ (hA.eigenvectorBasis j) vE‖ ^ 2 : ℝ) : ℂ) := by
      rw [hAv, dotProduct_sum, Complex.ofReal_sum]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, hdot_b j]
      have hmul : (hA.eigenvalues j : ℂ) *
          (inner ℂ (hA.eigenvectorBasis j) vE * star (inner ℂ (hA.eigenvectorBasis j) vE)) =
          (hA.eigenvalues j : ℂ) *
            (starRingEnd ℂ (inner ℂ (hA.eigenvectorBasis j) vE) * inner ℂ (hA.eigenvectorBasis j) vE) := by
        rw [Complex.star_def]; ring
      rw [hmul, Complex.conj_mul']; norm_cast
    have hvC : star v ⬝ᵥ v =
        ((∑ j : ι, ‖inner ℂ (hA.eigenvectorBasis j) vE‖ ^ 2 : ℝ) : ℂ) := by
      conv_lhs => rhs; rw [hrepr]
      rw [dotProduct_sum, Complex.ofReal_sum]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [dotProduct_smul, smul_eq_mul, hdot_b j, mul_comm, Complex.star_def, Complex.conj_mul']
      norm_cast
    exact ⟨by rw [hqC, Complex.ofReal_im], by rw [hqC, Complex.ofReal_re], by rw [hvC, Complex.ofReal_re]⟩
  have h1H : ((M : ℂ) • (1 : Matrix ι ι ℂ)).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
      Complex.star_def, Complex.conj_ofReal]
  have hv_im : ∀ v : ι → ℂ, (star v ⬝ᵥ v).im = 0 := fun v => by
    simp only [dotProduct, Pi.star_apply, Complex.im_sum]
    refine Finset.sum_eq_zero (fun j _ => ?_)
    rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_im]
  refine ⟨M, hM_nn, ?_, ?_⟩
  · rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨h1H.sub hA, fun v => ?_⟩
    obtain ⟨him, hre, hvre⟩ := hquad_spec v
    rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_smul, smul_eq_mul, Complex.le_def]
    simp only [Complex.zero_re, Complex.zero_im, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, add_zero, hv_im v, him, mul_zero]
    refine ⟨?_, trivial⟩
    rw [hre, hvre, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_nonneg (fun j _ => ?_)
    have hj := (abs_le.mp (hle_M j)).2
    nlinarith [sq_nonneg ‖inner ℂ (hA.eigenvectorBasis j) (WithLp.toLp 2 v)‖]
  · rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨h1H.add hA, fun v => ?_⟩
    obtain ⟨him, hre, hvre⟩ := hquad_spec v
    rw [Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_smul, smul_eq_mul, Complex.le_def]
    simp only [Complex.zero_re, Complex.zero_im, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, add_zero, hv_im v, him, mul_zero]
    refine ⟨?_, trivial⟩
    rw [hre, hvre, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_nonneg (fun j _ => ?_)
    have hj := (abs_le.mp (hle_M j)).1
    nlinarith [sq_nonneg ‖inner ℂ (hA.eigenvectorBasis j) (WithLp.toLp 2 v)‖]

private theorem embedSubinterval_posSemidef' {d len r : ℕ} (off : ℕ) (hoff : off + r ≤ len)
    {A : LocalObs d r} (hA : A.PosSemidef) :
    (embedSubinterval off hoff A).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨by rw [Matrix.IsHermitian, embedSubinterval_conjTranspose, hA.isHermitian.eq], fun ψ => ?_⟩
  let lift (env : { k : Fin len // k.val < off ∨ off + r ≤ k.val } → Fin d)
      (c : Fin r → Fin d) : Fin len → Fin d := fun k =>
    if hk : off ≤ k.val ∧ k.val < off + r then c ⟨k.val - off, by omega⟩
    else env ⟨k, by omega⟩
  let e : ({ k : Fin len // k.val < off ∨ off + r ≤ k.val } → Fin d) × (Fin r → Fin d) ≃
      (Fin len → Fin d) :=
    { toFun := fun p => lift p.1 p.2
      invFun := fun σ => (fun k => σ k.val, fun j => σ ⟨off + j.val, by have := j.isLt; omega⟩)
      left_inv := fun ⟨env, c⟩ => by
        apply Prod.ext
        · funext k; have hnot : ¬ (off ≤ k.val.val ∧ k.val.val < off + r) := by have := k.property; omega
          simp [lift, hnot]
        · funext j; have hc : off ≤ off + j.val ∧ off + j.val < off + r :=
            ⟨Nat.le_add_right _ _, Nat.add_lt_add_left j.isLt off⟩
          simp [lift, hc]
      right_inv := fun σ => by
        funext k; dsimp only [lift]; split_ifs with hk
        · congr 1; exact Fin.ext (Nat.add_sub_of_le hk.1)
        · rfl }
  have hdot : star ψ ⬝ᵥ (embedSubinterval off hoff A *ᵥ ψ) =
      ∑ env : { k : Fin len // k.val < off ∨ off + r ≤ k.val } → Fin d,
        star (fun c => ψ (lift env c)) ⬝ᵥ (A *ᵥ (fun c => ψ (lift env c))) := by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
    rw [← e.sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun env _ => Finset.sum_congr rfl (fun c₁ _ => ?_))
    rw [← e.sum_comp, Fintype.sum_prod_type, Finset.sum_eq_single env]
    · refine Finset.sum_congr rfl (fun c₂ _ => ?_)
      have hout : ∀ k : Fin len, (k.val < off ∨ off + r ≤ k.val) → lift env c₁ k = lift env c₂ k := by
        intro k hk; have hnot : ¬ (off ≤ k.val ∧ k.val < off + r) := by omega
        dsimp only [lift]; rw [dif_neg hnot, dif_neg hnot]
      have h1 : (fun j : Fin r => lift env c₁ ⟨off + j.val, by have := j.isLt; omega⟩) = c₁ := by
        funext j; have hc : off ≤ off + j.val ∧ off + j.val < off + r :=
          ⟨Nat.le_add_right _ _, Nat.add_lt_add_left j.isLt off⟩
        simp [lift, hc]
      have h2 : (fun j : Fin r => lift env c₂ ⟨off + j.val, by have := j.isLt; omega⟩) = c₂ := by
        funext j; have hc : off ≤ off + j.val ∧ off + j.val < off + r :=
          ⟨Nat.le_add_right _ _, Nat.add_lt_add_left j.isLt off⟩
        simp [lift, hc]
      change star (ψ (lift env c₁)) * (embedSubinterval off hoff A (lift env c₁) (lift env c₂) * ψ (lift env c₂)) = _
      unfold embedSubinterval
      rw [if_pos hout, h1, h2]
    · intro env' _ hne
      refine Finset.sum_eq_zero (fun c₂ _ => ?_)
      have hnot : ¬ ∀ k : Fin len, (k.val < off ∨ off + r ≤ k.val) → lift env c₁ k = lift env' c₂ k := by
        intro hall; apply hne; funext k
        have hk := hall k.val k.property
        have hnf : ¬ (off ≤ k.val.val ∧ k.val.val < off + r) := by have := k.property; omega
        simpa [lift, hnf] using hk.symm
      change star (ψ (lift env c₁)) * (embedSubinterval off hoff A (lift env c₁) (lift env' c₂) * ψ (lift env' c₂)) = 0
      unfold embedSubinterval; rw [if_neg hnot, zero_mul, mul_zero]
    · intro h; exact absurd (Finset.mem_univ env) h
  rw [hdot]
  exact Finset.sum_nonneg (fun env _ => (Matrix.posSemidef_iff_dotProduct_mulVec.mp hA).2 _)

private theorem embedOnRing_posSemidef' {d r n : ℕ} (hn0 : 0 < n) (hrn : r < n) (x : Fin n)
    {A : LocalObs d r} (hA : A.PosSemidef) :
    (embedOnRing hn0 x A).PosSemidef := by
  have hinj : ∀ a b : Fin r, ringSite n hn0 x a.val = ringSite n hn0 x b.val → a = b := by
    intro a b hab
    have hval := congrArg Fin.val hab
    dsimp only [ringSite] at hval
    have ha := a.isLt; have hb := b.isLt; have hx := x.isLt
    have h1 : (x.val + a.val) % n = if x.val + a.val < n then x.val + a.val else x.val + a.val - n := by
      split_ifs with hlt
      · exact Nat.mod_eq_of_lt hlt
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    have h2 : (x.val + b.val) % n = if x.val + b.val < n then x.val + b.val else x.val + b.val - n := by
      split_ifs with hlt
      · exact Nat.mod_eq_of_lt hlt
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [h1, h2] at hval
    apply Fin.ext
    split_ifs at hval <;> omega
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨embedOnRing_isHermitian hn0 x hA.isHermitian, fun ψ => ?_⟩
  let inSupp (k : Fin n) : Prop := ∃ j : Fin r, ringSite n hn0 x j.val = k
  classical
  let combine (e : { k : Fin n // ¬ inSupp k } → Fin d) (u : Fin r → Fin d) : Fin n → Fin d :=
    fun k => if hk : inSupp k then u (Classical.choose hk) else e ⟨k, hk⟩
  have hc_in : ∀ e u (j : Fin r), combine e u (ringSite n hn0 x j.val) = u j := by
    intro e u j
    have hk : inSupp (ringSite n hn0 x j.val) := ⟨j, rfl⟩
    simp only [combine, hk, ↓reduceDIte]
    exact congrArg u (hinj _ _ (Classical.choose_spec hk))
  have hc_out : ∀ e u (k : Fin n) (hk : ¬ inSupp k), combine e u k = e ⟨k, hk⟩ :=
    fun e u k hk => by simp [combine, hk]
  let eqCfg : ({ k : Fin n // ¬ inSupp k } → Fin d) × (Fin r → Fin d) ≃ (Fin n → Fin d) :=
    { toFun := fun p => combine p.1 p.2
      invFun := fun σ => (fun k => σ k.val, fun j => σ (ringSite n hn0 x j.val))
      left_inv := fun ⟨e, u⟩ => by
        apply Prod.ext
        · funext k; exact hc_out e u k.val k.property
        · funext j; exact hc_in e u j
      right_inv := fun σ => by
        funext k
        by_cases hk : inSupp k
        · rcases hk with ⟨j, rfl⟩; exact hc_in _ _ j
        · exact hc_out _ _ k hk }
  have hdot : star ψ ⬝ᵥ (embedOnRing hn0 x A *ᵥ ψ) =
      ∑ e : { k : Fin n // ¬ inSupp k } → Fin d,
        star (fun u => ψ (combine e u)) ⬝ᵥ (A *ᵥ (fun u => ψ (combine e u))) := by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
    rw [← eqCfg.sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun e _ => Finset.sum_congr rfl (fun u _ => ?_))
    rw [← eqCfg.sum_comp, Fintype.sum_prod_type, Finset.sum_eq_single e]
    · refine Finset.sum_congr rfl (fun v _ => ?_)
      have hout : ∀ k : Fin n, (∀ j : Fin r, ringSite n hn0 x j.val ≠ k) → combine e u k = combine e v k := by
        intro k hk; have hnot : ¬ inSupp k := fun ⟨j, hj⟩ => hk j hj
        rw [hc_out e u k hnot, hc_out e v k hnot]
      change star (ψ (combine e u)) * (embedOnRing hn0 x A (combine e u) (combine e v) * ψ (combine e v)) = _
      unfold embedOnRing
      rw [if_pos hout]
      have hu : (fun j : Fin r => combine e u (ringSite n hn0 x j.val)) = u := funext (hc_in e u)
      have hv : (fun j : Fin r => combine e v (ringSite n hn0 x j.val)) = v := funext (hc_in e v)
      rw [hu, hv]
    · intro e' _ hne
      refine Finset.sum_eq_zero (fun v _ => ?_)
      have ⟨⟨k, hk⟩, hneq⟩ : ∃ k : { k : Fin n // ¬ inSupp k }, e k ≠ e' k := Function.ne_iff.mp hne.symm
      have hnot : ¬ ∀ k' : Fin n, (∀ j : Fin r, ringSite n hn0 x j.val ≠ k') → combine e u k' = combine e' v k' := by
        intro hall; have := hall k (fun j hj => hk ⟨j, hj⟩)
        rw [hc_out e u k hk, hc_out e' v k hk] at this; exact hneq this
      change star (ψ (combine e u)) * (embedOnRing hn0 x A (combine e u) (combine e' v) * ψ (combine e' v)) = 0
      unfold embedOnRing; rw [if_neg hnot, zero_mul, mul_zero]
    · intro h; exact absurd (Finset.mem_univ e) h
  rw [hdot]
  exact Finset.sum_nonneg (fun e _ => (Matrix.posSemidef_iff_dotProduct_mulVec.mp hA).2 _)

private theorem embedOnRing_one' {d r n : ℕ} (hn0 : 0 < n) (x : Fin n) :
    embedOnRing hn0 x (1 : LocalObs d r) = (1 : LocalObs d n) := by
  ext σ τ
  unfold embedOnRing
  by_cases hστ : σ = τ
  · subst hστ; simp
  · rw [Matrix.one_apply_ne hστ]
    split_ifs with hout
    · have ⟨k, hk⟩ : ∃ k, σ k ≠ τ k := Function.ne_iff.mp hστ
      have ⟨j, hj⟩ : ∃ j : Fin r, ringSite n hn0 x j.val = k := by
        by_contra hnone; push Not at hnone; exact hk (hout k hnone)
      have hne : (fun j : Fin r => σ (ringSite n hn0 x j.val)) ≠
          (fun j : Fin r => τ (ringSite n hn0 x j.val)) := by
        intro heq; exact hk (by simpa [hj] using congrFun heq j)
      exact Matrix.one_apply_ne hne
    · rfl

private theorem densityEval_posSemidef_nonneg {d n : ℕ} {ρ A : LocalObs d n}
    (hρ : ρ.PosSemidef) (hA : A.PosSemidef) : 0 ≤ (densityEval ρ A).re := by
  let hH := hρ.isHermitian
  let U := (hH.eigenvectorUnitary : LocalObs d n)
  have hst : ρ = U * Matrix.diagonal (fun k => ((hH.eigenvalues k : ℝ) : ℂ)) * Uᴴ := by
    simpa [U, Unitary.conjStarAlgAut_apply, Function.comp_def, Matrix.star_eq_conjTranspose]
      using hH.spectral_theorem
  have htr : densityEval ρ A =
      ∑ k, ((hH.eigenvalues k : ℝ) : ℂ) * (star (fun σ => U σ k) ⬝ᵥ (A *ᵥ (fun σ => U σ k))) := by
    unfold densityEval
    conv_lhs => rw [hst]
    rw [Matrix.mul_assoc, Matrix.trace_mul_cycle]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.diagonal_apply,
      Matrix.conjTranspose_apply, dotProduct, Matrix.mulVec, Pi.star_apply]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [Finset.sum_eq_single k]
    · simp only [↓reduceIte, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun σ _ => Finset.sum_congr rfl (fun τ _ => by ring))
    · intro j _ hjk; simp [hjk]
    · intro h; exact absurd (Finset.mem_univ k) h
  rw [htr, Complex.re_sum]
  refine Finset.sum_nonneg (fun k _ => ?_)
  have hq := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hA).2 (fun σ => U σ k)
  rw [Complex.le_def] at hq
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  exact mul_nonneg (hρ.eigenvalues_nonneg k) hq.1

private theorem meetingHam_eq_sum_of_pos (spec : SpinChainSpec) (n : ℕ) (hn : 1 ≤ n) :
    meetingHam spec n = ∑ j : Fin (n - 1 + spec.r),
      embedSubinterval j.val (by have := j.isLt; have := spec.hr; omega :
        j.val + spec.r ≤ (spec.r - 1) + n + (spec.r - 1)) spec.p := by
  cases n with
  | zero => omega
  | succ k => rfl

private theorem densityEval_ringHamiltonian_ge_groundEnergy (spec : SpinChainSpec)
    (n : ℕ) (hn1 : 1 ≤ n) (g : OnSiteSymmetry spec)
    {ρ : LocalObs spec.d n} (hρ : IsDensityMatrix ρ) :
    ringGroundEnergy spec n hn1 g ≤
      (densityEval ρ (ringHamiltonian spec n (Nat.lt_of_lt_of_le Nat.zero_lt_one hn1) g)).re := by
  have hn0 : 0 < n := Nat.lt_of_lt_of_le Nat.zero_lt_one hn1
  let H := ringHamiltonian spec n hn0 g
  have hH : H.IsHermitian := ringHamiltonian_isHermitian spec n hn0 g
  let E0 := ringGroundEnergy spec n hn1 g
  have hshift : (H - (E0 : ℂ) • (1 : LocalObs spec.d n)).PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    have h1H : ((E0 : ℂ) • (1 : LocalObs spec.d n)).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
        Complex.star_def, Complex.conj_ofReal]
    refine ⟨hH.sub h1H, fun v => ?_⟩
    let ι := Fin n → Fin spec.d
    let vE : EuclideanSpace ℂ ι := WithLp.toLp 2 v
    have hrepr : v = ∑ j : ι, inner ℂ (hH.eigenvectorBasis j) vE • ⇑(hH.eigenvectorBasis j) := by
      ext σ
      have h := congrArg (fun x : EuclideanSpace ℂ ι => x σ) (hH.eigenvectorBasis.sum_repr' vE).symm
      simpa [vE, Finset.sum_apply] using h
    have hHv : H *ᵥ v = ∑ j : ι, (hH.eigenvalues j : ℂ) •
        (inner ℂ (hH.eigenvectorBasis j) vE • ⇑(hH.eigenvectorBasis j)) := by
      conv_lhs => rw [hrepr]
      rw [Matrix.mulVec_sum]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      have h1 := hH.mulVec_eigenvectorBasis j
      rw [Matrix.mulVec_smul, h1, RCLike.real_smul_eq_coe_smul (K := ℂ), smul_comm]; rfl
    have hdot_b : ∀ j, star v ⬝ᵥ ⇑(hH.eigenvectorBasis j) =
        star (inner ℂ (hH.eigenvectorBasis j) vE) := by
      intro j
      have h := inner_conj_symm (𝕜 := ℂ) (hH.eigenvectorBasis j) vE
      rw [← h, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
      exact (star_star (⇑(hH.eigenvectorBasis j) ⬝ᵥ star v)).symm
    have hqC : star v ⬝ᵥ (H *ᵥ v) =
        ((∑ j : ι, hH.eigenvalues j * ‖inner ℂ (hH.eigenvectorBasis j) vE‖ ^ 2 : ℝ) : ℂ) := by
      rw [hHv, dotProduct_sum, Complex.ofReal_sum]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, hdot_b j]
      have hmul : (hH.eigenvalues j : ℂ) *
          (inner ℂ (hH.eigenvectorBasis j) vE * star (inner ℂ (hH.eigenvectorBasis j) vE)) =
          (hH.eigenvalues j : ℂ) *
            (starRingEnd ℂ (inner ℂ (hH.eigenvectorBasis j) vE) * inner ℂ (hH.eigenvectorBasis j) vE) := by
        rw [Complex.star_def]; ring
      rw [hmul, Complex.conj_mul']; norm_cast
    have hvC : star v ⬝ᵥ v =
        ((∑ j : ι, ‖inner ℂ (hH.eigenvectorBasis j) vE‖ ^ 2 : ℝ) : ℂ) := by
      conv_lhs => rhs; rw [hrepr]
      rw [dotProduct_sum, Complex.ofReal_sum]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [dotProduct_smul, smul_eq_mul, hdot_b j, mul_comm, Complex.star_def, Complex.conj_mul']
      norm_cast
    rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_smul, smul_eq_mul, hqC, hvC, ← Complex.ofReal_mul, ← Complex.ofReal_sub, Complex.le_def]
    simp only [Complex.zero_re, Complex.zero_im, Complex.ofReal_re, Complex.ofReal_im]
    refine ⟨?_, trivial⟩
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_nonneg (fun j _ => ?_)
    have heig_ge : E0 ≤ hH.eigenvalues j := by
      dsimp only [E0, ringGroundEnergy]
      let e : ι ≃ Fin (Fintype.card ι) := (Fintype.equivOfCardEq (Fintype.card_fin _)).symm
      change hH.eigenvalues₀ ⟨Fintype.card ι - 1, _⟩ ≤ hH.eigenvalues₀ (e j)
      exact hH.eigenvalues₀_antitone (Nat.le_sub_one_of_lt (e j).isLt)
    nlinarith [sq_nonneg ‖inner ℂ (hH.eigenvectorBasis j) vE‖]
  have hpos := densityEval_posSemidef_nonneg hρ.1 hshift
  have hsub : densityEval ρ (H - (E0 : ℂ) • 1) = densityEval ρ H - (E0 : ℂ) := by
    rw [sub_eq_add_neg, densityEval_add, show -((E0 : ℂ) • (1 : LocalObs spec.d n)) = (-(E0 : ℂ)) • 1 by
      ext σ τ; simp, densityEval_smul, densityEval_one hρ, mul_one]; ring
  rw [hsub, Complex.sub_re, Complex.ofReal_re] at hpos
  linarith

/-! ### Part 2: Operator-Level Section 2 Eq. (3) Excess-Energy Bound on Arbitrary Translated Intervals -/

/-- **Section 2 Eq. (3) Operator-Level Uniform Excess-Energy Bound (100% pure Mathlib):**
For ANY spin chain `spec`, ANY (possibly non-translation-invariant) infinite-line ground state
`σ : InfiniteLineState spec.d`, ANY translated interval `[a, a + n)` with `2 * spec.r < n`,
and ANY operator-norm bound `M_p ≥ 0` on `spec.p` (`M_p I ± spec.p ≥ 0`), the reduced state
`ρ_a = stateDensityMatrix σ a n` satisfies:
```
  0 ≤ (densityEval ρ_a (ringHamiltonian spec n hn0 1)).re - ringGroundEnergy spec n hn1 1
    ≤ 6 * (spec.r - 1) * M_p
```
proved directly via the exact Section 2 Kraus replacement `A_i = |ψ_n⟩⟨i|`! -/
theorem sec2_excess_energy_bound_translated (spec : SpinChainSpec)
    (σ : InfiniteLineState spec.d) (hσ : IsGroundState spec σ)
    (a : ℤ) (n : ℕ) (hn : 2 * spec.r < n)
    (M_p : ℝ) (hMp_nn : 0 ≤ M_p)
    (hMp_up : ((M_p : ℂ) • (1 : LocalObs spec.d spec.r) - spec.p).PosSemidef)
    (hMp_lo : ((M_p : ℂ) • (1 : LocalObs spec.d spec.r) + spec.p).PosSemidef) :
    have hn1 : 1 ≤ n := by have := spec.hr; omega
    have hn0 : 0 < n := Nat.lt_of_lt_of_le Nat.zero_lt_one hn1
    let ρ := stateDensityMatrix σ a n
    let Hn := ringHamiltonian spec n hn0 (OnSiteSymmetry.one spec)
    let En := ringGroundEnergy spec n hn1 (OnSiteSymmetry.one spec)
    0 ≤ (densityEval ρ Hn).re - En ∧
    (densityEval ρ Hn).re - En ≤ 6 * ((spec.r - 1 : ℕ) : ℝ) * M_p := by
  intro hn1 hn0 ρ Hn En
  have hr := spec.hr
  have hρ_dens : IsDensityMatrix ρ := stateDensityMatrix_isDensityMatrix σ a n
  refine ⟨sub_nonneg.mpr (densityEval_ringHamiltonian_ge_groundEnergy spec n hn1 (OnSiteSymmetry.one spec) hρ_dens), ?_⟩
  -- Pick a unit ground eigenvector `ψ` of `Hn`.
  have hHn : Hn.IsHermitian := ringHamiltonian_isHermitian spec n hn0 (OnSiteSymmetry.one spec)
  let ι := Fin n → Fin spec.d
  have hcard1 : 1 ≤ Fintype.card ι := one_le_card_ringConfig spec n hn1
  let e : ι ≃ Fin (Fintype.card ι) := (Fintype.equivOfCardEq (Fintype.card_fin _)).symm
  let i₀ : ι := e.symm ⟨Fintype.card ι - 1, by omega⟩
  let ψ : ι → ℂ := ⇑(hHn.eigenvectorBasis i₀)
  have hψ_unit : star ψ ⬝ᵥ ψ = 1 := by
    have hnorm := hHn.eigenvectorBasis.orthonormal.1 i₀
    have h1 := EuclideanSpace.inner_eq_star_dotProduct (hHn.eigenvectorBasis i₀) (hHn.eigenvectorBasis i₀)
    have h2 : inner ℂ (hHn.eigenvectorBasis i₀) (hHn.eigenvectorBasis i₀) = (1 : ℂ) := by
      rw [inner_self_eq_norm_sq_to_K, hnorm]; simp
    rw [h2, dotProduct_comm] at h1
    exact h1.symm
  have hψ_eig : Hn *ᵥ ψ = (En : ℂ) • ψ := by
    have hmul := hHn.mulVec_eigenvectorBasis i₀
    have hval : hHn.eigenvalues i₀ = En := by
      change hHn.eigenvalues₀ (e i₀) = _
      have hei : e i₀ = ⟨Fintype.card ι - 1, by omega⟩ := by simp [i₀]
      rw [hei]; rfl
    rw [hval] at hmul
    simpa [ψ, RCLike.real_smul_eq_coe_smul] using hmul
  have hEn_quad : (star ψ ⬝ᵥ (Hn *ᵥ ψ)).re = En := by
    rw [hψ_eig, dotProduct_smul, hψ_unit, smul_eq_mul, mul_one, Complex.ofReal_re]
  -- Simplify `twistTerm spec n x 1 = spec.p`.
  have htw1 : ∀ x : Fin n, twistTerm spec n x (OnSiteSymmetry.one spec) = spec.p := by
    intro x
    unfold twistTerm OnSiteSymmetry.one
    have hu1 : twistUnitary spec.r n x (1 : Matrix (Fin spec.d) (Fin spec.d) ℂ) = 1 := by
      ext u v
      unfold twistUnitary
      by_cases huv : u = v
      · subst huv
        simp only [Matrix.one_apply_eq]
        refine Finset.prod_eq_one (fun j _ => by split_ifs <;> simp)
      · rw [Matrix.one_apply_ne huv]
        obtain ⟨j, hj⟩ := Function.ne_iff.mp huv
        exact Finset.prod_eq_zero (Finset.mem_univ j) (by split_ifs <;> simp [hj])
    rw [hu1]; simp
  -- Decompose `Hn = I_n + W_n` into interior (`x.val < n - (r - 1)`) and wrap (`n - (r - 1) ≤ x.val`) terms.
  let intRing : Finset (Fin n) := Finset.univ.filter (fun x : Fin n => x.val < n - (spec.r - 1))
  let wrapRing : Finset (Fin n) := Finset.univ.filter (fun x : Fin n => ¬ x.val < n - (spec.r - 1))
  let I_n : LocalObs spec.d n := ∑ x ∈ intRing, embedOnRing hn0 x spec.p
  let W_n : LocalObs spec.d n := ∑ x ∈ wrapRing, embedOnRing hn0 x spec.p
  have hHn_split : Hn = I_n + W_n := by
    dsimp only [Hn, ringHamiltonian, I_n, W_n, intRing, wrapRing]
    simp_rw [htw1]
    exact (Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun x : Fin n => x.val < n - (spec.r - 1)) (fun x => embedOnRing hn0 x spec.p)).symm
  -- Count `wrapRing.card = spec.r - 1`.
  have hwrap_card : wrapRing.card = spec.r - 1 := by
    let fWrap : Fin (spec.r - 1) ↪ Fin n :=
      ⟨fun k => ⟨n - (spec.r - 1) + k.val, by have := k.isLt; omega⟩,
       fun k₁ k₂ h => by
         injection h with hv
         exact Fin.ext (by omega)⟩
    have hbij : wrapRing = (Finset.univ : Finset (Fin (spec.r - 1))).map fWrap := by
      ext x
      simp only [wrapRing, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, fWrap,
        Function.Embedding.coeFn_mk]
      constructor
      · intro hx
        refine ⟨⟨x.val - (n - (spec.r - 1)), by have := x.isLt; omega⟩, ?_⟩
        apply Fin.ext
        change n - (spec.r - 1) + (x.val - (n - (spec.r - 1))) = x.val
        omega
      · rintro ⟨k, hk⟩
        rw [← hk]
        change ¬ (n - (spec.r - 1) + k.val < n - (spec.r - 1))
        omega
    rw [hbij, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  -- Bound `W_n` on both `ρ` and `ψ`: `|(densityEval ρ W_n).re| ≤ (r - 1) M_p` and `|(star ψ ⬝ᵥ (W_n *ᵥ ψ)).re| ≤ (r - 1) M_p`.
  have hterm_ring_bound : ∀ x : Fin n,
      (densityEval ρ (embedOnRing hn0 x spec.p)).re ≤ M_p ∧
      -M_p ≤ (star ψ ⬝ᵥ (embedOnRing hn0 x spec.p *ᵥ ψ)).re := by
    intro x
    have hup := embedOnRing_posSemidef' hn0 (by omega) x hMp_up
    have hlo := embedOnRing_posSemidef' hn0 (by omega) x hMp_lo
    have hup_eq : embedOnRing hn0 x ((M_p : ℂ) • 1 - spec.p) =
        (M_p : ℂ) • (1 : LocalObs spec.d n) - embedOnRing hn0 x spec.p := by
      ext u v; simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, ← embedOnRing_one' hn0 x (d := spec.d) (r := spec.r)]
      unfold embedOnRing; split_ifs <;> simp
    have hlo_eq : embedOnRing hn0 x ((M_p : ℂ) • 1 + spec.p) =
        (M_p : ℂ) • (1 : LocalObs spec.d n) + embedOnRing hn0 x spec.p := by
      ext u v; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, ← embedOnRing_one' hn0 x (d := spec.d) (r := spec.r)]
      unfold embedOnRing; split_ifs <;> simp
    rw [hup_eq] at hup; rw [hlo_eq] at hlo
    constructor
    · have hp := densityEval_posSemidef_nonneg hρ_dens.1 hup
      have hs : densityEval ρ ((M_p : ℂ) • 1 - embedOnRing hn0 x spec.p) =
          (M_p : ℂ) - densityEval ρ (embedOnRing hn0 x spec.p) := by
        rw [sub_eq_add_neg, densityEval_add, densityEval_smul, densityEval_one hρ_dens, mul_one]
        have hneg : densityEval ρ (-embedOnRing hn0 x spec.p) = -densityEval ρ (embedOnRing hn0 x spec.p) := by
          unfold densityEval; rw [Matrix.mul_neg, Matrix.trace_neg]
        rw [hneg]; ring
      rw [hs, Complex.sub_re, Complex.ofReal_re] at hp; linarith
    · have hp := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hlo).2 ψ
      rw [Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, Matrix.one_mulVec,
        dotProduct_smul, hψ_unit, smul_eq_mul, mul_one, Complex.le_def] at hp
      simp only [Complex.zero_re, Complex.add_re, Complex.ofReal_re] at hp
      linarith
  have hW_rho : (densityEval ρ W_n).re ≤ ((spec.r - 1 : ℕ) : ℝ) * M_p := by
    dsimp only [W_n]
    have hsum : densityEval ρ (∑ x ∈ wrapRing, embedOnRing hn0 x spec.p) =
        ∑ x ∈ wrapRing, densityEval ρ (embedOnRing hn0 x spec.p) := by
      unfold densityEval; rw [Matrix.mul_sum, Matrix.trace_sum]
    rw [hsum, Complex.re_sum]
    calc ∑ x ∈ wrapRing, (densityEval ρ (embedOnRing hn0 x spec.p)).re
        ≤ ∑ _x ∈ wrapRing, M_p := Finset.sum_le_sum (fun x _ => (hterm_ring_bound x).1)
      _ = ((spec.r - 1 : ℕ) : ℝ) * M_p := by rw [Finset.sum_const, hwrap_card, nsmul_eq_mul]
  have hW_psi : -(((spec.r - 1 : ℕ) : ℝ) * M_p) ≤ (star ψ ⬝ᵥ (W_n *ᵥ ψ)).re := by
    dsimp only [W_n]
    rw [Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum]
    have h1 : ∑ _x ∈ wrapRing, (-M_p) ≤ ∑ x ∈ wrapRing, (star ψ ⬝ᵥ (embedOnRing hn0 x spec.p *ᵥ ψ)).re :=
      Finset.sum_le_sum (fun x _ => (hterm_ring_bound x).2)
    rw [Finset.sum_const, hwrap_card, nsmul_eq_mul] at h1
    linarith
  -- Now construct the Kraus replacement operators `A_i = |ψ⟩⟨i|` on `n` sites and embed into `L_big = (r-1) + n + (r-1)`.
  let A : ι → LocalObs spec.d n := fun i u v => ψ u * (if v = i then 1 else 0)
  let Xe : ι → LocalObs spec.d ((spec.r - 1) + n + (spec.r - 1)) :=
    fun i => shiftEmbed (spec.r - 1) n (spec.r - 1) (A i)
  have hAA_sum : ∑ i : ι, (A i)ᴴ * A i = (1 : LocalObs spec.d n) := by
    ext u v
    rw [Matrix.sum_apply, Matrix.one_apply]
    have hterm : ∀ i : ι, ((A i)ᴴ * A i) u v = if u = i ∧ v = i then star ψ ⬝ᵥ ψ else 0 := by
      intro i
      rw [Matrix.mul_apply]
      by_cases hu : u = i
      · by_cases hv : v = i
        · rw [if_pos ⟨hu, hv⟩, dotProduct]
          refine Finset.sum_congr rfl (fun w _ => ?_)
          rw [Matrix.conjTranspose_apply]; simp [A, hu, hv]
        · rw [if_neg (fun h => hv h.2)]
          exact Finset.sum_eq_zero (fun w _ => by rw [Matrix.conjTranspose_apply]; simp [A, hv])
      · rw [if_neg (fun h => hu h.1)]
        exact Finset.sum_eq_zero (fun w _ => by rw [Matrix.conjTranspose_apply]; simp [A, hu])
    simp_rw [hterm]
    rw [Finset.sum_eq_single u]
    · by_cases huv : u = v
      · subst huv; simp [hψ_unit]
      · rw [if_neg (fun h => huv h.2.symm), if_neg huv]
    · intro i _ hi; rw [if_neg (fun h => hi h.1.symm)]
    · intro h; exact absurd (Finset.mem_univ u) h
  have hXeXe_sum : ∑ i : ι, (Xe i)ᴴ * Xe i = (1 : LocalObs spec.d ((spec.r - 1) + n + (spec.r - 1))) := by
    have h1 : ∑ i : ι, (Xe i)ᴴ * Xe i = shiftEmbed (spec.r - 1) n (spec.r - 1) (∑ i : ι, (A i)ᴴ * A i) := by
      rw [shiftEmbed_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      dsimp only [Xe]; rw [shiftEmbed_mul, shiftEmbed_conjTranspose]
    rw [h1, hAA_sum, shiftEmbed_eq_embedSubinterval, embedSubinterval_one]
  have hAYA_sum : ∀ Y : LocalObs spec.d n,
      ∑ i : ι, (A i)ᴴ * Y * A i = (star ψ ⬝ᵥ (Y *ᵥ ψ)) • (1 : LocalObs spec.d n) := by
    intro Y; ext u v
    rw [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
    have hterm : ∀ i : ι, ((A i)ᴴ * Y * A i) u v = if u = i ∧ v = i then star ψ ⬝ᵥ (Y *ᵥ ψ) else 0 := by
      intro i
      rw [Matrix.mul_apply]
      by_cases hu : u = i
      · by_cases hv : v = i
        · rw [if_pos ⟨hu, hv⟩]
          have h1 : ∀ w₂ : ι, ((A i)ᴴ * Y) u w₂ * A i w₂ v =
              (∑ w₁ : ι, star (ψ w₁) * Y w₁ w₂) * ψ w₂ := by
            intro w₂; rw [Matrix.mul_apply]; congr 1
            · refine Finset.sum_congr rfl (fun w₁ _ => ?_)
              rw [Matrix.conjTranspose_apply]; simp [A, hu]
            · simp [A, hv]
          simp_rw [h1, Finset.sum_mul]
          rw [Finset.sum_comm]
          simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl (fun w₁ _ => Finset.sum_congr rfl (fun w₂ _ => by ring))
        · rw [if_neg (fun h => hv h.2)]
          exact Finset.sum_eq_zero (fun w₂ _ => by simp [A, hv])
      · rw [if_neg (fun h => hu h.1)]
        refine Finset.sum_eq_zero (fun w₂ _ => ?_)
        have h0 : ((A i)ᴴ * Y) u w₂ = 0 := by
          rw [Matrix.mul_apply]
          exact Finset.sum_eq_zero (fun w₁ _ => by rw [Matrix.conjTranspose_apply]; simp [A, hu])
        rw [h0, zero_mul]
    simp_rw [hterm]
    rw [Finset.sum_eq_single u]
    · by_cases huv : u = v
      · subst huv; simp
      · rw [if_neg (fun h => huv h.2.symm), if_neg huv, mul_zero]
    · intro i _ hi; rw [if_neg (fun h => hi h.1.symm)]
    · intro h; exact absurd (Finset.mem_univ u) h
  -- Split `meetingHam spec n` into `shiftEmbed (r-1) n (r-1) I_n + B_n` where `B_n` is the sum of `2*(r-1)` boundary terms!
  let n' := n - 1
  have hmHam_eq : meetingHam spec n = ∑ j : Fin (n' + spec.r),
      embedSubinterval j.val (by have := j.isLt; dsimp only [n']; omega :
        j.val + spec.r ≤ (spec.r - 1) + n + (spec.r - 1)) spec.p :=
    meetingHam_eq_sum_of_pos spec n hn1
  let mHam : LocalObs spec.d ((spec.r - 1) + n + (spec.r - 1)) := meetingHam spec n
  let intJ : Finset (Fin (n' + spec.r)) :=
    Finset.univ.filter (fun j : Fin (n' + spec.r) => spec.r - 1 ≤ j.val ∧ j.val < n)
  let bdryJ : Finset (Fin (n' + spec.r)) :=
    Finset.univ.filter (fun j : Fin (n' + spec.r) => ¬ (spec.r - 1 ≤ j.val ∧ j.val < n))
  have hint_eq : ∑ j ∈ intJ, embedSubinterval j.val
      (by have := j.isLt; dsimp only [n']; omega : j.val + spec.r ≤ (spec.r - 1) + n + (spec.r - 1)) spec.p =
      shiftEmbed (spec.r - 1) n (spec.r - 1) I_n := by
    dsimp only [I_n]
    rw [shiftEmbed_sum]
    refine Finset.sum_bij (fun j hj => ⟨j.val - (spec.r - 1), by
        have := (Finset.mem_filter.mp hj).2; omega⟩)
      (fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        have hjb := (Finset.mem_filter.mp hj).2; dsimp only; omega⟩) ?_ ?_ ?_
    · intro j₁ hj₁ j₂ hj₂ heq
      have h1 := (Finset.mem_filter.mp hj₁).2
      have h2 := (Finset.mem_filter.mp hj₂).2
      have hv := congrArg Fin.val heq; dsimp only at hv
      exact Fin.ext (by omega)
    · intro x hx
      have hxlt := (Finset.mem_filter.mp hx).2
      refine ⟨⟨(spec.r - 1) + x.val, by dsimp only [n']; omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩, ?_⟩
      apply Fin.ext; dsimp only; omega
    · intro j hj
      have hj_bounds := (Finset.mem_filter.mp hj).2
      let x : Fin n := ⟨j.val - (spec.r - 1), by omega⟩
      have hring_sub : embedOnRing hn0 x spec.p =
          embedSubinterval x.val (by dsimp only [x]; omega : x.val + spec.r ≤ n) spec.p := by
        ext u v
        unfold embedOnRing embedSubinterval
        have hsite : ∀ l : Fin spec.r, ringSite n hn0 x l.val =
            ⟨x.val + l.val, by have := l.isLt; dsimp only [x]; omega⟩ := by
          intro l; apply Fin.ext; dsimp only [ringSite, x]
          exact Nat.mod_eq_of_lt (by have := l.isLt; omega)
        have hcond : (∀ k : Fin n, (∀ l : Fin spec.r, ringSite n hn0 x l.val ≠ k) → u k = v k) ↔
            (∀ k : Fin n, (k.val < x.val ∨ x.val + spec.r ≤ k.val) → u k = v k) := by
          constructor
          · intro h k hk
            exact h k (fun l heq => by rw [hsite l] at heq; have := congrArg Fin.val heq; dsimp only at this; omega)
          · intro h k hk
            apply h k; by_contra hc; push Not at hc
            have hcontra := hk ⟨k.val - x.val, by omega⟩
            apply hcontra; rw [hsite]; apply Fin.ext; dsimp only; omega
        by_cases h1 : ∀ k : Fin n, (∀ l : Fin spec.r, ringSite n hn0 x l.val ≠ k) → u k = v k
        · rw [if_pos h1, if_pos (hcond.mp h1)]
          congr 1 <;> (funext l; rw [hsite l])
        · rw [if_neg h1, if_neg (fun h => h1 (hcond.mpr h))]
      rw [hring_sub, shiftEmbed_eq_embedSubinterval, embedSubinterval_comp]
      exact embedSubinterval_congr (by dsimp only [x]; omega) _ _ spec.p
  have hbdry_card : bdryJ.card = 2 * (spec.r - 1) := by
    have hcard_int : intJ.card = n - (spec.r - 1) := by
      let fInt : Fin (n - (spec.r - 1)) ↪ Fin (n' + spec.r) :=
        ⟨fun k => ⟨(spec.r - 1) + k.val, by have := k.isLt; dsimp only [n']; omega⟩,
         fun k₁ k₂ h => by
           injection h with hv
           exact Fin.ext (by omega)⟩
      have hbij : intJ = (Finset.univ : Finset (Fin (n - (spec.r - 1)))).map fInt := by
        ext j
        simp only [intJ, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, fInt,
          Function.Embedding.coeFn_mk]
        constructor
        · intro hj
          refine ⟨⟨j.val - (spec.r - 1), by omega⟩, ?_⟩
          apply Fin.ext
          change (spec.r - 1) + (j.val - (spec.r - 1)) = j.val
          omega
        · rintro ⟨k, hk⟩
          rw [← hk]
          change spec.r - 1 ≤ (spec.r - 1) + k.val ∧ (spec.r - 1) + k.val < n
          have := k.isLt; omega
      rw [hbij, Finset.card_map, Finset.card_univ, Fintype.card_fin]
    have htot : intJ.card + bdryJ.card = (Finset.univ : Finset (Fin (n' + spec.r))).card := by
      dsimp only [intJ, bdryJ]
      exact Finset.card_filter_add_card_filter_not (fun j : Fin (n' + spec.r) => spec.r - 1 ≤ j.val ∧ j.val < n)
    rw [hcard_int, Finset.card_univ, Fintype.card_fin] at htot
    dsimp only [n'] at htot
    omega
  -- Sum the ground-state condition `0 ≤ (localEnergy spec σ a n (A i)).re` over all `i : ι`!
  have hsum_gs : 0 ≤ ∑ i : ι, (localEnergy spec σ a n (A i)).re :=
    Finset.sum_nonneg (fun i _ => (hσ a n (A i)).2)
  have hsum_eval : ∑ i : ι, localEnergy spec σ a n (A i) =
      σ.eval (a - ↑(spec.r - 1)) ((spec.r - 1) + n + (spec.r - 1))
        (∑ i : ι, (Xe i)ᴴ * (mHam * Xe i - Xe i * mHam)) := by
    have hlin : ∀ (s : Finset ι) (f : ι → LocalObs spec.d ((spec.r - 1) + n + (spec.r - 1))),
        ∑ i ∈ s, σ.eval (a - ↑(spec.r - 1)) ((spec.r - 1) + n + (spec.r - 1)) (f i) =
        σ.eval (a - ↑(spec.r - 1)) ((spec.r - 1) + n + (spec.r - 1)) (∑ i ∈ s, f i) := by
      intro s f; classical
      induction s using Finset.induction with
      | empty =>
        have hz : σ.eval (a - ↑(spec.r - 1)) ((spec.r - 1) + n + (spec.r - 1)) 0 = 0 := by
          have := σ.map_smul (a - ↑(spec.r - 1)) ((spec.r - 1) + n + (spec.r - 1)) 0 0
          simpa using this
        simpa [hz]
      | insert x s hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, σ.map_add, ih]
    rw [← hlin]
    rfl
  -- Simplify `∑ i, Xe_iᴴ * (mHam * Xe_i - Xe_i * mHam)`!
  let Φ (X : LocalObs spec.d ((spec.r - 1) + n + (spec.r - 1))) :
      LocalObs spec.d ((spec.r - 1) + n + (spec.r - 1)) :=
    ∑ i : ι, (Xe i)ᴴ * X * Xe i
  have hΦ_one : Φ 1 = 1 := by
    dsimp only [Φ]; simp_rw [Matrix.mul_one]; exact hXeXe_sum
  have hΦ_psd : ∀ {X : LocalObs spec.d ((spec.r - 1) + n + (spec.r - 1))}, X.PosSemidef → (Φ X).PosSemidef := by
    intro X hX
    have hterm : ∀ i : ι, ((Xe i)ᴴ * X * Xe i).PosSemidef := fun i =>
      hX.conjTranspose_mul_mul_same (Xe i)
    have hsum : ∀ s : Finset ι, (∑ i ∈ s, (Xe i)ᴴ * X * Xe i).PosSemidef := by
      intro s; classical
      induction s using Finset.induction with
      | empty => simpa using Matrix.PosSemidef.zero
      | insert i s hi ih => rw [Finset.sum_insert hi]; exact (hterm i).add ih
    exact hsum Finset.univ
  have hcomm_sum : ∑ i : ι, (Xe i)ᴴ * (mHam * Xe i - Xe i * mHam) = Φ mHam - mHam := by
    dsimp only [Φ]
    simp_rw [Matrix.mul_sub, Finset.sum_sub_distrib, ← Matrix.mul_assoc, ← Finset.sum_mul, hXeXe_sum, Matrix.one_mul]
  let B_n : LocalObs spec.d ((spec.r - 1) + n + (spec.r - 1)) :=
    ∑ j ∈ bdryJ, embedSubinterval j.val
      (by have := j.isLt; dsimp only [n']; omega : j.val + spec.r ≤ (spec.r - 1) + n + (spec.r - 1)) spec.p
  have hmHam_split : mHam = shiftEmbed (spec.r - 1) n (spec.r - 1) I_n + B_n := by
    dsimp only [mHam]
    rw [hmHam_eq, ← hint_eq]
    dsimp only [intJ, bdryJ, B_n]
    exact (Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun j : Fin (n' + spec.r) => spec.r - 1 ≤ j.val ∧ j.val < n)
      (fun j => embedSubinterval j.val (by have := j.isLt; dsimp only [n']; omega) spec.p)).symm
  have hΦ_add : ∀ X Y, Φ (X + Y) = Φ X + Φ Y := fun X Y => by
    dsimp only [Φ]; simp_rw [Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]
  have hΦ_In : Φ (shiftEmbed (spec.r - 1) n (spec.r - 1) I_n) =
      (star ψ ⬝ᵥ (I_n *ᵥ ψ)) • (1 : LocalObs spec.d ((spec.r - 1) + n + (spec.r - 1))) := by
    have h1 : Φ (shiftEmbed (spec.r - 1) n (spec.r - 1) I_n) =
        shiftEmbed (spec.r - 1) n (spec.r - 1) (∑ i : ι, (A i)ᴴ * I_n * A i) := by
      change ∑ i : ι, (Xe i)ᴴ * shiftEmbed (spec.r - 1) n (spec.r - 1) I_n * Xe i = _
      conv_rhs => rw [shiftEmbed_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      change (shiftEmbed (spec.r - 1) n (spec.r - 1) (A i))ᴴ *
          shiftEmbed (spec.r - 1) n (spec.r - 1) I_n *
          shiftEmbed (spec.r - 1) n (spec.r - 1) (A i) = _
      rw [shiftEmbed_mul, shiftEmbed_mul, shiftEmbed_conjTranspose]
    rw [h1, hAYA_sum, shiftEmbed_eq_embedSubinterval, embedSubinterval_smul, embedSubinterval_one]
  -- Evaluate `σ` on `Φ mHam - mHam`!
  let ρBig := stateDensityMatrix σ (a - ↑(spec.r - 1)) ((spec.r - 1) + n + (spec.r - 1))
  have hρBig_dens : IsDensityMatrix ρBig := stateDensityMatrix_isDensityMatrix σ _ _
  have hB_bound : (σ.eval (a - ↑(spec.r - 1)) ((spec.r - 1) + n + (spec.r - 1)) (Φ B_n - B_n)).re ≤
      4 * ((spec.r - 1 : ℕ) : ℝ) * M_p := by
    have hΦ_sum : Φ B_n = ∑ j ∈ bdryJ, Φ (embedSubinterval j.val
        (by have := j.isLt; dsimp only [n']; omega) spec.p) := by
      dsimp only [Φ, B_n]
      simp_rw [Matrix.mul_sum, Matrix.sum_mul]
      rw [Finset.sum_comm]
    rw [hΦ_sum, ← Finset.sum_sub_distrib, ← densityEval_stateDensityMatrix]
    have hlin : densityEval ρBig (∑ j ∈ bdryJ,
        (Φ (embedSubinterval j.val (by have := j.isLt; dsimp only [n']; omega) spec.p) -
          embedSubinterval j.val (by have := j.isLt; dsimp only [n']; omega) spec.p)) =
        ∑ j ∈ bdryJ, densityEval ρBig
          (Φ (embedSubinterval j.val (by have := j.isLt; dsimp only [n']; omega) spec.p) -
            embedSubinterval j.val (by have := j.isLt; dsimp only [n']; omega) spec.p) := by
      unfold densityEval; rw [Matrix.mul_sum, Matrix.trace_sum]
    rw [hlin, Complex.re_sum]
    have hterm_le : ∀ j ∈ bdryJ,
        (densityEval ρBig
          (Φ (embedSubinterval j.val (by have := j.isLt; dsimp only [n']; omega) spec.p) -
            embedSubinterval j.val (by have := j.isLt; dsimp only [n']; omega) spec.p)).re ≤ 2 * M_p := by
      intro j _
      let hjb : j.val + spec.r ≤ (spec.r - 1) + n + (spec.r - 1) := by
        have := j.isLt; dsimp only [n']; omega
      let Pj := embedSubinterval j.val hjb spec.p
      have hPj_up : ((M_p : ℂ) • 1 - Pj).PosSemidef := by
        have h := embedSubinterval_posSemidef' j.val hjb hMp_up
        rwa [embedSubinterval_sub, embedSubinterval_smul, embedSubinterval_one] at h
      have hPj_lo : ((M_p : ℂ) • 1 + Pj).PosSemidef := by
        have h := embedSubinterval_posSemidef' j.val hjb hMp_lo
        rwa [embedSubinterval_add, embedSubinterval_smul, embedSubinterval_one] at h
      have hΦPj_up : ((M_p : ℂ) • 1 - Φ Pj).PosSemidef := by
        have h := hΦ_psd hPj_up
        have heq : Φ ((M_p : ℂ) • 1 - Pj) = (M_p : ℂ) • 1 - Φ Pj := by
          dsimp only [Φ]
          simp_rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
            Finset.sum_sub_distrib, ← Finset.smul_sum]
          change (M_p : ℂ) • Φ 1 - Φ Pj = _
          rw [hΦ_one]
        rwa [heq] at h
      have hsum_psd : (((2 * M_p : ℝ) : ℂ) • 1 - (Φ Pj - Pj)).PosSemidef := by
        have heq : ((2 * M_p : ℝ) : ℂ) • (1 : LocalObs spec.d ((spec.r - 1) + n + (spec.r - 1))) - (Φ Pj - Pj) =
            ((M_p : ℂ) • 1 - Φ Pj) + ((M_p : ℂ) • 1 + Pj) := by
          ext u v; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
            Complex.ofReal_mul, Complex.ofReal_ofNat]; ring
        rw [heq]; exact hΦPj_up.add hPj_lo
      have hp := densityEval_posSemidef_nonneg hρBig_dens.1 hsum_psd
      have hs : densityEval ρBig (((2 * M_p : ℝ) : ℂ) • 1 - (Φ Pj - Pj)) =
          ((2 * M_p : ℝ) : ℂ) - densityEval ρBig (Φ Pj - Pj) := by
        rw [sub_eq_add_neg, densityEval_add, densityEval_smul, densityEval_one hρBig_dens, mul_one]
        have hneg : densityEval ρBig (-(Φ Pj - Pj)) = -densityEval ρBig (Φ Pj - Pj) := by
          unfold densityEval; rw [Matrix.mul_neg, Matrix.trace_neg]
        rw [hneg]; ring
      rw [hs, Complex.sub_re, Complex.ofReal_re] at hp; linarith
    calc ∑ j ∈ bdryJ, (densityEval ρBig
          (Φ (embedSubinterval j.val (by have := j.isLt; dsimp only [n']; omega) spec.p) -
            embedSubinterval j.val (by have := j.isLt; dsimp only [n']; omega) spec.p)).re
        ≤ ∑ _j ∈ bdryJ, (2 * M_p) := Finset.sum_le_sum hterm_le
      _ = 4 * ((spec.r - 1 : ℕ) : ℝ) * M_p := by
          rw [Finset.sum_const, hbdry_card, nsmul_eq_mul]; push_cast; ring
  -- Combine everything!
  have hdiff_eq : Φ mHam - mHam =
      (star ψ ⬝ᵥ (I_n *ᵥ ψ)) • (1 : LocalObs spec.d ((spec.r - 1) + n + (spec.r - 1))) -
      shiftEmbed (spec.r - 1) n (spec.r - 1) I_n + (Φ B_n - B_n) := by
    rw [hmHam_split, hΦ_add, hΦ_In]; abel
  have hmain_ge : 0 ≤ (star ψ ⬝ᵥ (I_n *ᵥ ψ)).re - (densityEval ρ I_n).re +
      (σ.eval (a - ↑(spec.r - 1)) ((spec.r - 1) + n + (spec.r - 1)) (Φ B_n - B_n)).re := by
    have hre_sum : (∑ i : ι, localEnergy spec σ a n (A i)).re = ∑ i : ι, (localEnergy spec σ a n (A i)).re :=
      Complex.re_sum _ _
    rw [← hre_sum, hsum_eval, hcomm_sum, hdiff_eq, σ.map_add] at hsum_gs
    have hsub_add : (star ψ ⬝ᵥ (I_n *ᵥ ψ)) • (1 : LocalObs spec.d ((spec.r - 1) + n + (spec.r - 1))) -
        shiftEmbed (spec.r - 1) n (spec.r - 1) I_n =
        (star ψ ⬝ᵥ (I_n *ᵥ ψ)) • 1 + (-shiftEmbed (spec.r - 1) n (spec.r - 1) I_n) := sub_eq_add_neg _ _
    rw [hsub_add, σ.map_add, σ.map_smul, σ.map_one, mul_one] at hsum_gs
    have hneg_eval : σ.eval (a - ↑(spec.r - 1)) ((spec.r - 1) + n + (spec.r - 1))
        (-shiftEmbed (spec.r - 1) n (spec.r - 1) I_n) = -densityEval ρ I_n := by
      have hneg1 : -shiftEmbed (spec.r - 1) n (spec.r - 1) I_n =
          (-1 : ℂ) • shiftEmbed (spec.r - 1) n (spec.r - 1) I_n := by ext u v; simp
      rw [hneg1, σ.map_smul, σ.map_shiftEmbed, densityEval_stateDensityMatrix]; ring
    rw [hneg_eval] at hsum_gs
    simpa [Complex.add_re, Complex.neg_re, sub_eq_add_neg] using hsum_gs
  have hHn_rho : (densityEval ρ Hn).re = (densityEval ρ I_n).re + (densityEval ρ W_n).re := by
    rw [hHn_split, densityEval_add, Complex.add_re]
  have hHn_psi : En = (star ψ ⬝ᵥ (I_n *ᵥ ψ)).re + (star ψ ⬝ᵥ (W_n *ᵥ ψ)).re := by
    rw [← hEn_quad, hHn_split, Matrix.add_mulVec, dotProduct_add, Complex.add_re]
  linarith

end UniqueGroundState1DSpectralGap
