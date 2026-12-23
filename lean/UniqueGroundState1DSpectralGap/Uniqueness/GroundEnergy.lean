-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import UniqueGroundState1DSpectralGap.Uniqueness.DefectBound
public import UniqueGroundState1DSpectralGap.Uniqueness.EndTerms

@[expose] public section

namespace UniqueGroundState1DSpectralGap

open scoped BigOperators Matrix ComplexOrder

/-! # The ground state of the line cannot lower its energy in the coordinates of the disentangler -/

namespace Groundenergy

/-- Vacuum replacement conjugated back to the physical coordinates has conjugated Kraus operators. -/
private theorem vacReplace_pullback_eq_sum {D L : ℕ}
    (z : Fin D) (J : Finset (Fin L)) (T A : LocalObs D L) :
    (∑ i : Fin L → Fin D,
      (Tᴴ * vacKraus z J i * T)ᴴ * A * (Tᴴ * vacKraus z J i * T)) =
      Tᴴ * vacReplace z J (T * A * Tᴴ) * T := by
  classical
  rw [vacReplace_eq_sum, Matrix.mul_sum, Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.mul_assoc]

private theorem vacReplace_pullback_unital {D L : ℕ}
    (z : Fin D) (J : Finset (Fin L)) (T : LocalObs D L)
    (hT_mul : T * Tᴴ = 1) (hT_conj : Tᴴ * T = 1) :
    (∑ i : Fin L → Fin D,
      (Tᴴ * vacKraus z J i * T)ᴴ * (Tᴴ * vacKraus z J i * T)) = 1 := by
  classical
  have h := vacReplace_pullback_eq_sum z J T (1 : LocalObs D L)
  simpa only [Matrix.mul_one, hT_mul, vacReplace_one, hT_conj] using h

private theorem undo_unitary_conj {D L : ℕ}
    (T : LocalObs D L) (hT_conj : Tᴴ * T = 1) (A : LocalObs D L) :
    Tᴴ * (T * A * Tᴴ) * T = A := by
  calc
    Tᴴ * (T * A * Tᴴ) * T = (Tᴴ * T) * A * (Tᴴ * T) := by
      simp only [Matrix.mul_assoc]
    _ = A := by rw [hT_conj, Matrix.one_mul, Matrix.mul_one]

/-- The error of the pulled-back channel is the unitary conjugate of the replacement error. -/
private theorem vacReplace_pullback_sub {D L : ℕ}
    (z : Fin D) (J : Finset (Fin L)) (T : LocalObs D L)
    (hT_conj : Tᴴ * T = 1) (A : LocalObs D L) :
    A - (∑ i : Fin L → Fin D,
      (Tᴴ * vacKraus z J i * T)ᴴ * A * (Tᴴ * vacKraus z J i * T)) =
      Tᴴ * (T * A * Tᴴ - vacReplace z J (T * A * Tᴴ)) * T := by
  classical
  rw [vacReplace_pullback_eq_sum, Matrix.mul_sub, Matrix.sub_mul,
    undo_unitary_conj T hT_conj A]

private theorem opNorm_unitary_pullback {D L : ℕ}
    (T : LocalObs D L) (hT_mul : T * Tᴴ = 1) (hT_conj : Tᴴ * T = 1)
    (A : LocalObs D L) :
    opNorm (Tᴴ * A * T) = opNorm A := by
  have hU_mul : Tᴴ * (Tᴴ)ᴴ = 1 := by
    simpa only [Matrix.conjTranspose_conjTranspose] using hT_conj
  have hU_conj : (Tᴴ)ᴴ * Tᴴ = 1 := by
    simpa only [Matrix.conjTranspose_conjTranspose] using hT_mul
  simpa only [Matrix.conjTranspose_conjTranspose] using
    (opNorm_conj_unitary hU_mul hU_conj A)

/-- Moving a conjugation of the density matrix onto the observable uses cyclicity of trace. -/
private theorem densityEval_conj_left {D L : ℕ}
    (T ρ A : LocalObs D L) :
    densityEval (T * ρ * Tᴴ) A = densityEval ρ (Tᴴ * A * T) := by
  unfold densityEval
  calc
    Matrix.trace ((T * ρ * Tᴴ) * A) =
        Matrix.trace (T * (ρ * (Tᴴ * A))) := by
      simp only [Matrix.mul_assoc]
    _ = Matrix.trace ((ρ * (Tᴴ * A)) * T) := Matrix.trace_mul_comm _ _
    _ = Matrix.trace (ρ * (Tᴴ * A * T)) := by
      simp only [Matrix.mul_assoc]

/-- The part of a matrix on the doubled ring with a fixed configuration `s` of the second copy. -/
def slice {d L : ℕ} (K : Matrix (Fin L → Fin (d * d)) (Fin L → Fin d) ℂ) (s : Fin L → Fin d) : LocalObs d L :=
  fun r t => K ((doubledRingConfigEquiv d L).symm (r, s)) t

theorem sandwich_firstCopy {d L : ℕ} (K : Matrix (Fin L → Fin (d * d)) (Fin L → Fin d) ℂ) (h : LocalObs d L) :
    Kᴴ * firstCopy h * K = ∑ s, (slice K s)ᴴ * h * slice K s := by
  have hact : ∀ r s t, (firstCopy h * K) ((doubledRingConfigEquiv d L).symm (r, s)) t = (h * slice K s) r t := by
    intro r s t
    rw [Matrix.mul_apply, Matrix.mul_apply, ← Equiv.sum_comp (doubledRingConfigEquiv d L).symm, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun r' _ => ?_
    unfold firstCopy slice
    simp only [Equiv.apply_symm_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  ext t t'
  rw [Matrix.mul_assoc, Matrix.mul_apply, ← Equiv.sum_comp (doubledRingConfigEquiv d L).symm, Fintype.sum_prod_type_right, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Matrix.mul_assoc, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [hact]
  rfl

theorem firstCopy_one {d L : ℕ} : firstCopy (1 : LocalObs d L) = 1 := by
  ext σ τ
  unfold firstCopy
  by_cases h : σ = τ
  · subst h
    simp
  · rw [Matrix.one_apply_ne h]
    by_cases h2 : (doubledRingConfigEquiv d L σ).2 = (doubledRingConfigEquiv d L τ).2
    · rw [if_pos h2]
      exact Matrix.one_apply_ne fun h1 => h ((doubledRingConfigEquiv d L).injective (Prod.ext h1 h2))
    · rw [if_neg h2]

theorem vecNormSq_cast {τ : Type*} [Fintype τ] (w : τ → ℂ) : ((vecNormSq w : ℝ) : ℂ) = star w ⬝ᵥ w := by
  unfold vecNormSq dotProduct
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Pi.star_apply, RCLike.star_def, Complex.conj_mul']

theorem opNorm_compress_le {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {V : Matrix ι κ ℂ} (hV : Vᴴ * V = 1)
    (X : Matrix ι ι ℂ) : opNorm (Vᴴ * X * V) ≤ opNorm X := by
  have hnorm : ∀ u : κ → ℂ, vecNormSq (V *ᵥ u) = vecNormSq u := by
    intro u
    have h : star (V *ᵥ u) ⬝ᵥ (V *ᵥ u) = star u ⬝ᵥ u := by
      rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hV, Matrix.vecMul_one]
    exact Complex.ofReal_injective ((vecNormSq_cast (V *ᵥ u)).trans (h.trans (vecNormSq_cast u).symm))
  refine opNorm_le_of_bilinear_bound _ (opNorm_nonneg X) fun u v => ?_
  have h : star u ⬝ᵥ ((Vᴴ * X * V) *ᵥ v) = star (V *ᵥ u) ⬝ᵥ (X *ᵥ (V *ᵥ v)) := by
    rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  rw [h, ← hnorm u, ← hnorm v]
  exact norm_star_dotProduct_mulVec_le X _ _

/-- The Hamiltonian of the second copy, less its ground energy. -/
noncomputable def secondPart (spec : SpinChainSpec) (L : ℕ) (hL : 1 ≤ L) : LocalObs (spec.d * spec.d) L :=
  doubledRingHamiltonian spec L hL - firstCopy (ringHamiltonian spec L hL (OnSiteSymmetry.one spec)) -
    (ringGroundEnergy spec L hL (OnSiteSymmetry.one spec) : ℂ) • 1

theorem secondPart_posSemidef (spec : SpinChainSpec) (L : ℕ) (hL : 1 ≤ L) : (secondPart spec L hL).PosSemidef := by
  obtain ⟨W, hW⟩ := Joinoperator.exists_eq_conjTranspose_mul_self
    (Purity2.posSemidef_shift spec L hL (OnSiteSymmetry.one spec)).transpose
  let R : LocalObs (spec.d * spec.d) L := fun σ τ =>
    if (doubledRingConfigEquiv spec.d L σ).1 = (doubledRingConfigEquiv spec.d L τ).1 then
      W (doubledRingConfigEquiv spec.d L σ).2 (doubledRingConfigEquiv spec.d L τ).2 else 0
  have hentry : ∀ (σ τ : Fin L → Fin (spec.d * spec.d)) (r s : Fin L → Fin spec.d),
      Rᴴ σ ((doubledRingConfigEquiv spec.d L).symm (r, s)) * R ((doubledRingConfigEquiv spec.d L).symm (r, s)) τ =
        star (if r = (doubledRingConfigEquiv spec.d L σ).1 then W s (doubledRingConfigEquiv spec.d L σ).2 else 0) *
          (if r = (doubledRingConfigEquiv spec.d L τ).1 then W s (doubledRingConfigEquiv spec.d L τ).2 else 0) := by
    intro σ τ r s
    rw [Matrix.conjTranspose_apply]
    simp only [R, Equiv.apply_symm_apply]
  have hR : secondPart spec L hL = Rᴴ * R := by
    ext σ τ
    have hleft : secondPart spec L hL σ τ = if (doubledRingConfigEquiv spec.d L σ).1 = (doubledRingConfigEquiv spec.d L τ).1 then
        ((ringHamiltonian spec L hL (OnSiteSymmetry.one spec) - (ringGroundEnergy spec L hL (OnSiteSymmetry.one spec) : ℂ) • 1)ᵀ)
          (doubledRingConfigEquiv spec.d L σ).2 (doubledRingConfigEquiv spec.d L τ).2 else 0 := by
      have h := doubledRingHamiltonian_eq_tensor_sum spec L hL σ τ
      dsimp only at h
      unfold secondPart
      rw [Matrix.sub_apply, Matrix.sub_apply, h]
      unfold firstCopy
      rw [add_sub_cancel_left, Matrix.smul_apply, Matrix.transpose_apply, Matrix.transpose_apply, Matrix.sub_apply, Matrix.smul_apply]
      by_cases h1 : (doubledRingConfigEquiv spec.d L σ).1 = (doubledRingConfigEquiv spec.d L τ).1
      · rw [if_pos h1, if_pos h1]
        congr 2
        by_cases h2 : (doubledRingConfigEquiv spec.d L σ).2 = (doubledRingConfigEquiv spec.d L τ).2
        · have : σ = τ := (doubledRingConfigEquiv spec.d L).injective (Prod.ext h1 h2)
          subst this
          simp
        · rw [Matrix.one_apply_ne (fun h => h2 (by rw [h])), Matrix.one_apply_ne (fun h => h2 h.symm)]
      · rw [if_neg h1, if_neg h1, Matrix.one_apply_ne (fun h => h1 (by rw [h])), smul_zero, sub_zero]
    have hright : (Rᴴ * R) σ τ = if (doubledRingConfigEquiv spec.d L σ).1 = (doubledRingConfigEquiv spec.d L τ).1 then
        (Wᴴ * W) (doubledRingConfigEquiv spec.d L σ).2 (doubledRingConfigEquiv spec.d L τ).2 else 0 := by
      rw [Matrix.mul_apply, ← Equiv.sum_comp (doubledRingConfigEquiv spec.d L).symm, Fintype.sum_prod_type]
      simp only [hentry]
      rw [Finset.sum_eq_single (doubledRingConfigEquiv spec.d L τ).1]
      · by_cases h1 : (doubledRingConfigEquiv spec.d L σ).1 = (doubledRingConfigEquiv spec.d L τ).1
        · rw [if_pos h1, Matrix.mul_apply]
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [if_pos h1.symm, if_pos rfl, Matrix.conjTranspose_apply]
        · rw [if_neg h1]
          refine Finset.sum_eq_zero fun s _ => ?_
          rw [if_neg (fun h : (doubledRingConfigEquiv spec.d L τ).1 = (doubledRingConfigEquiv spec.d L σ).1 => h1 h.symm), star_zero, zero_mul]
      · intro r _ hr
        refine Finset.sum_eq_zero fun s _ => ?_
        rw [if_neg hr, mul_zero]
      · intro h
        exact absurd (Finset.mem_univ _) h
    rw [hleft, hright, hW]
  rw [hR]
  exact Matrix.posSemidef_conjTranspose_mul_self R

theorem secondPart_mul_isometry (spec : SpinChainSpec) (L : ℕ) (hL : 1 ≤ L) (ψ : (Fin L → Fin spec.d) → ℂ)
    (hψ : ringHamiltonian spec L hL (OnSiteSymmetry.one spec) *ᵥ ψ = (ringGroundEnergy spec L hL (OnSiteSymmetry.one spec) : ℂ) • ψ) :
    secondPart spec L hL * doubledGroundIsometry ψ = 0 := by
  have h := doubledRingHamiltonian_mul_isometry spec L hL ψ hψ
  dsimp only at h
  unfold secondPart
  rw [Matrix.sub_mul, Matrix.sub_mul, h, firstCopy_mul_isometry, Matrix.mul_add, add_sub_cancel_left, Matrix.mul_smul, Matrix.mul_one,
    Matrix.smul_mul, Matrix.one_mul, sub_self]

/-- A unital map in Kraus form can lower the doubled energy only through its action on the operators near the two ends. -/
theorem energy_le_unital_kraus (spec : SpinChainSpec) :
    ∃ G : ℝ, 0 < G ∧
      ∀ (σ : InfiniteLineState spec.d), IsGroundState spec σ →
      ∀ (a : ℤ) (L : ℕ) (hL : 1 ≤ L), 2 * spec.r < L →
      ∀ ψ : (Fin L → Fin spec.d) → ℂ, star ψ ⬝ᵥ ψ = 1 →
        ringHamiltonian spec L hL (OnSiteSymmetry.one spec) *ᵥ ψ =
          (ringGroundEnergy spec L hL (OnSiteSymmetry.one spec) : ℂ) • ψ →
      ∀ (ι : Type) [Fintype ι] (B : ι → LocalObs (spec.d * spec.d) L),
        (∑ i : ι, (B i)ᴴ * B i) = 1 →
      ∀ (e₀ : ℝ), 0 ≤ e₀ →
        (∀ A : LocalObs (spec.d * spec.d) L,
          ActsOn (siteInterval L 0 spec.r ∪ siteInterval L (L - spec.r) L) A →
            opNorm (A - ∑ i : ι, (B i)ᴴ * A * B i) ≤ e₀ * opNorm A) →
        let θ := doubledGroundIsometry ψ * stateDensityMatrix σ a L *
          (doubledGroundIsometry ψ)ᴴ
        (densityEval θ (doubledRingHamiltonian spec L hL)).re ≤
          (densityEval θ
            (∑ i : ι, (B i)ᴴ * doubledRingHamiltonian spec L hL * B i)).re +
            G * e₀ := by
  have hp0 : 0 ≤ entrySum spec.p := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
  refine ⟨3 * (spec.r : ℝ) * entrySum spec.p + 1, by positivity, ?_⟩
  intro σ hσ a L hL hrL ψ hψ heig ι _ B hB e₀ he₀ hlocal θ
  set V := doubledGroundIsometry ψ with hVdef
  set ρ := stateDensityMatrix σ a L with hρdef
  set H := ringHamiltonian spec L hL (OnSiteSymmetry.one spec) with hHdef
  set E := ringGroundEnergy spec L hL (OnSiteSymmetry.one spec) with hEdef
  have hV : Vᴴ * V = 1 := doubledGroundIsometry_isometry ψ hψ
  have hθ : IsDensityMatrix θ := doubledGroundState_isDensityMatrix ψ hψ (stateDensityMatrix_isDensityMatrix σ a L)
  let C : ι × (Fin L → Fin spec.d) → LocalObs spec.d L := fun q => slice (B q.1 * V) q.2
  have hmove : ∀ X : LocalObs (spec.d * spec.d) L, densityEval θ X = densityEval ρ (Vᴴ * X * V) := by
    intro X
    simp only [θ, densityEval]
    rw [Matrix.mul_assoc (V * ρ), Matrix.mul_assoc V, Matrix.trace_mul_comm, Matrix.mul_assoc ρ]
  have hkraus : ∀ h : LocalObs spec.d L, Vᴴ * (∑ i, (B i)ᴴ * firstCopy h * B i) * V = ∑ q, (C q)ᴴ * h * C q := by
    intro h
    rw [Fintype.sum_prod_type, Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    change _ = ∑ y, (slice (B i * V) y)ᴴ * h * slice (B i * V) y
    rw [← sandwich_firstCopy, Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  have hcompress : ∀ h : LocalObs spec.d L, Vᴴ * firstCopy h * V = h := by
    intro h
    rw [Matrix.mul_assoc, firstCopy_mul_isometry, ← Matrix.mul_assoc, hV, Matrix.one_mul]
  have hchange : ∀ h : LocalObs spec.d L, EndTerms.change C h = Vᴴ * (∑ i, (B i)ᴴ * firstCopy h * B i - firstCopy h) * V := by
    intro h
    rw [Matrix.mul_sub, Matrix.sub_mul, hkraus, hcompress]
    rfl
  have hunit : ∑ q, (C q)ᴴ * C q = 1 := by
    have h1 := hkraus 1
    rw [firstCopy_one] at h1
    simp only [Matrix.mul_one] at h1
    rw [← h1, hB, Matrix.mul_one, hV]
  have hring := EndTerms.ring_energy spec σ hσ a L hL hrL C hunit he₀ (by
    intro h c hc hends hvec
    rw [hchange]
    refine (opNorm_compress_le hV _).trans ?_
    rw [← opNorm_neg, neg_sub]
    exact (hlocal _ (firstCopy_actsOn hends)).trans (mul_le_mul_of_nonneg_left (opNorm_firstCopy_le hc hvec) he₀))
  set N := secondPart spec L hL with hNdef
  have hNpos : N.PosSemidef := secondPart_posSemidef spec L hL
  have hNV : N * V = 0 := secondPart_mul_isometry spec L hL ψ heig
  have hsplit : doubledRingHamiltonian spec L hL = firstCopy H + N + (E : ℂ) • 1 := by
    rw [hNdef]
    unfold secondPart
    abel
  have hN0 : densityEval θ N = 0 := by
    rw [hmove, Matrix.mul_assoc, hNV, Matrix.mul_zero]
    simp [densityEval]
  have hN1 : 0 ≤ (densityEval θ (∑ i, (B i)ᴴ * N * B i)).re := by
    rw [EndTerms.densityEval_sum', Complex.re_sum]
    exact Finset.sum_nonneg fun i _ => Defectbound.eval_re_nonneg hθ (hNpos.conjTranspose_mul_mul_same (B i))
  have hadd : ∀ X Y : LocalObs (spec.d * spec.d) L, densityEval θ (X + Y) = densityEval θ X + densityEval θ Y := by
    intro X Y
    simp only [densityEval, Matrix.mul_add, Matrix.trace_add]
  have hsub : ∀ X Y : LocalObs (spec.d * spec.d) L, densityEval θ (X - Y) = densityEval θ X - densityEval θ Y := by
    intro X Y
    simp only [densityEval, Matrix.mul_sub, Matrix.trace_sub]
  have hsum : ∑ i, (B i)ᴴ * doubledRingHamiltonian spec L hL * B i =
      ∑ i, (B i)ᴴ * firstCopy H * B i + ∑ i, (B i)ᴴ * N * B i + (E : ℂ) • 1 := by
    rw [← hB, Finset.smul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hsplit, Matrix.mul_add, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
  have hfirst : (densityEval ρ (EndTerms.change C H)).re =
      (densityEval θ (∑ i, (B i)ᴴ * firstCopy H * B i)).re - (densityEval θ (firstCopy H)).re := by
    rw [hchange, ← hmove, hsub, Complex.sub_re]
  rw [hfirst] at hring
  rw [hsum, hsplit, hadd, hadd, hadd, hadd, hN0]
  simp only [Complex.add_re, Complex.zero_re, add_zero]
  linarith

end Groundenergy

/-- **Ground condition.** `η` is the state of `L` sites of the line, paired with the conjugate ground vector of the ring, in the
coordinates of the unitary `T`. Replacing the sites `J` by the vacuum lowers its energy only by the change of the few interaction terms at
the two ends of the interval, where the line is cut and the ring is closed. The constant depends only on the chain. -/
theorem energy_le_vacReplace (spec : SpinChainSpec) :
    ∃ G : ℝ, 0 < G ∧ ∀ (σ : InfiniteLineState spec.d), IsGroundState spec σ → ∀ (a : ℤ) (L : ℕ) (hL : 1 ≤ L), 2 * spec.r < L →
      ∀ ψ : (Fin L → Fin spec.d) → ℂ, star ψ ⬝ᵥ ψ = 1 →
        ringHamiltonian spec L hL (OnSiteSymmetry.one spec) *ᵥ ψ = (ringGroundEnergy spec L hL (OnSiteSymmetry.one spec) : ℂ) • ψ →
      ∀ T : LocalObs (spec.d * spec.d) L, T * Tᴴ = 1 → Tᴴ * T = 1 → ∀ (J : Finset (Fin L)) (e₀ : ℝ), 0 ≤ e₀ →
        (∀ A : LocalObs (spec.d * spec.d) L, ActsOn (siteInterval L 0 spec.r ∪ siteInterval L (L - spec.r) L) A →
          opNorm (T * A * Tᴴ - vacReplace (dblVac spec) J (T * A * Tᴴ)) ≤ e₀ * opNorm A) →
        let η := T * (doubledGroundIsometry ψ * stateDensityMatrix σ a L * (doubledGroundIsometry ψ)ᴴ) * Tᴴ
        let K := T * doubledRingHamiltonian spec L hL * Tᴴ
        (densityEval η K).re ≤ (densityEval η (vacReplace (dblVac spec) J K)).re + G * e₀ := by
  classical
  obtain ⟨G, hG, hcore⟩ := Groundenergy.energy_le_unital_kraus spec
  refine ⟨G, hG, ?_⟩
  intro σ hσ a L hL hL_gt ψ hψ_unit hψ_eig T hT_mul hT_conj J e₀ he₀ hlocal
  let θ : LocalObs (spec.d * spec.d) L :=
    doubledGroundIsometry ψ * stateDensityMatrix σ a L *
      (doubledGroundIsometry ψ)ᴴ
  let H : LocalObs (spec.d * spec.d) L :=
    doubledRingHamiltonian spec L hL
  let B : (Fin L → Fin (spec.d * spec.d)) →
      LocalObs (spec.d * spec.d) L :=
    fun i => Tᴴ * vacKraus (dblVac spec) J i * T
  have hB_unital :
      (∑ i : Fin L → Fin (spec.d * spec.d), (B i)ᴴ * B i) = 1 := by
    dsimp only [B]
    exact Groundenergy.vacReplace_pullback_unital
      (dblVac spec) J T hT_mul hT_conj
  have hB_local :
      ∀ A : LocalObs (spec.d * spec.d) L,
        ActsOn (siteInterval L 0 spec.r ∪ siteInterval L (L - spec.r) L) A →
          opNorm
            (A - ∑ i : Fin L → Fin (spec.d * spec.d), (B i)ᴴ * A * B i) ≤
            e₀ * opNorm A := by
    intro A hA
    dsimp only [B]
    rw [Groundenergy.vacReplace_pullback_sub
      (dblVac spec) J T hT_conj A]
    rw [Groundenergy.opNorm_unitary_pullback T hT_mul hT_conj]
    exact hlocal A hA
  have henergy :
      (densityEval θ H).re ≤
        (densityEval θ
          (∑ i : Fin L → Fin (spec.d * spec.d), (B i)ᴴ * H * B i)).re +
          G * e₀ :=
    hcore σ hσ a L hL hL_gt ψ hψ_unit hψ_eig
      (Fin L → Fin (spec.d * spec.d)) B hB_unital e₀ he₀ hB_local
  have hsum :
      (∑ i : Fin L → Fin (spec.d * spec.d), (B i)ᴴ * H * B i) =
        Tᴴ * vacReplace (dblVac spec) J (T * H * Tᴴ) * T := by
    dsimp only [B]
    exact Groundenergy.vacReplace_pullback_eq_sum (dblVac spec) J T H
  rw [hsum] at henergy
  change
    (densityEval (T * θ * Tᴴ) (T * H * Tᴴ)).re ≤
      (densityEval (T * θ * Tᴴ)
        (vacReplace (dblVac spec) J (T * H * Tᴴ))).re + G * e₀
  rw [Groundenergy.densityEval_conj_left T θ (T * H * Tᴴ),
    Groundenergy.densityEval_conj_left T θ
      (vacReplace (dblVac spec) J (T * H * Tᴴ)),
    Groundenergy.undo_unitary_conj T hT_conj H]
  exact henergy

end UniqueGroundState1DSpectralGap
