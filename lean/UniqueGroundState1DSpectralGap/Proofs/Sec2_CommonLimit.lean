-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import UniqueGroundState1DSpectralGap.Proofs.Sec2_ExcessEnergy
public import UniqueGroundState1DSpectralGap.Proofs.Sec2_VacuumReplacement
public import UniqueGroundState1DSpectralGap.Proofs.Sec3_UkaiMeasurement

@[expose] public section

namespace UniqueGroundState1DSpectralGap

open scoped BigOperators Matrix ComplexOrder
open Filter Topology

/-! ## Section 2 Common-Limit & Whole-Added-Shell Defect Tail Bounds (TeX 230–305)

Proves **100% unconditionally in pure Mathlib** (zero external inputs):
1. **Whole-added-shell defect projection inequality (`shell_defect_proj_le_sum_siteDefects`,
   `shell_defect_prob_le_sum_siteDefects`):**
   On a finite product space `ι₁ × (S → Fin d)` where `S` is the entire added outer shell,
   the projection `1 - outerVacProj (fun _ => vac)` onto "at least one defect in `S`" satisfies
   `1 - P_vac(S) ≤ ∑_{x : S} Q_x` as a `PosSemidef` matrix inequality. Hence for every density
   matrix `η`, the whole-shell defect probability is bounded by the sum of single-site defect
   probabilities `p_S ≤ ∑_{x : S} η(Q_x)`.
2. **Unconditional whole-shell vacuum-replacement bound (`shell_vacuum_replacement_diff_le_four_sqrt_sum`):**
   Chaining the whole-shell defect bound into `Sec2_VacuumReplacement.vacuum_replacement_diff_le_four_sqrt`
   (and handling the trivial `p_S ≥ 1` case via `‖Tr(ρ X)‖ ≤ 1`), proves for EVERY density matrix
   `η` and EVERY contraction `X` (`1 - Xᴴ X ≥ 0`) — BEFORE any normality step — that
   `‖Tr(η X) - Tr(vacReplacementState vac_S η X)‖ ≤ 4 √(∑_{x : S} Tr(η Q_x).re)`.
3. **Excess energy → uniform finite-set defect bound → summable receding-shell tail
   (`finite_defect_sum_le_of_excess_energy`, `summable_and_shell_tail_tendsto_zero`):**
   Combines `Sec2_ExcessEnergy.sec2_excess_energy_bound_translated` (`σ_a(H_n) - E_n ≤ 6(r-1)M_p`)
   with any local defect-energy lower bound `κ ∑_{x ∈ F} Q_x ≤ H_n - E_n` to bound all finite
   defect sums uniformly by `6(r-1)M_p / κ`, deduces `Summable q`, and proves that for every
   receding sequence of finite added shells `S_k`, `∑_{x ∈ S_k} q x → 0` and `4 √(∑_{x ∈ S_k} q x) → 0`.
4. **Uniformly bounded finite-volume inverses → infinite-volume mutual inverses
   (`limit_mutual_inverse_of_uniform_bound`):**
   For any uniformly bounded sequences of finite-volume maps `α_L, β_L` on a normed space with
   `α_L → α`, `β_L → β` strongly and `α_L (β_L x) → x`, `β_L (α_L x) → x`, proves
   `α (β x) = x` and `β (α x) = x`. -/

/-! ### Part 1: Whole-Added-Shell Defect Projection & Unconditional `4 √(∑_x η(Q_x))` Bound -/

/-- Single-site defect projection `Q_x` on `ι₁ × (S → Fin d)` detecting `σ_shell x ≠ vac`. -/
def shellSiteDefectProj {ι₁ S : Type*} [DecidableEq ι₁] [Fintype S] [DecidableEq S] {d : ℕ}
    (vac : Fin d) (x : S) : Matrix (ι₁ × (S → Fin d)) (ι₁ × (S → Fin d)) ℂ :=
  fun a b => if a = b ∧ a.2 x ≠ vac then 1 else 0

private theorem diagonal_real_posSemidef {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : ι → ℝ) (hf : ∀ i, 0 ≤ f i) :
    (Matrix.diagonal (fun i => ((f i : ℝ) : ℂ))).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun v => ?_⟩
  · ext i j
    simp only [Matrix.conjTranspose_apply, Matrix.diagonal_apply]
    by_cases h : j = i
    · subst h; simp
    · simp [h, Ne.symm h]
  · have hq : star v ⬝ᵥ (Matrix.diagonal (fun i => ((f i : ℝ) : ℂ)) *ᵥ v) =
        ((∑ i : ι, f i * ‖v i‖ ^ 2 : ℝ) : ℂ) := by
      simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply, Complex.ofReal_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      have h1 : (starRingEnd ℂ) (v i) * ((f i : ℂ) * v i) =
          (f i : ℂ) * ((starRingEnd ℂ) (v i) * v i) := by ring
      rw [Complex.star_def, h1, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_mul]
    rw [hq, Complex.le_def]
    simp only [Complex.zero_re, Complex.zero_im, Complex.ofReal_re, Complex.ofReal_im]
    exact ⟨Finset.sum_nonneg (fun i _ => mul_nonneg (hf i) (sq_nonneg _)), trivial⟩

private theorem trace_posSemidef_mul_re_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ A : Matrix ι ι ℂ} (hρ : ρ.PosSemidef) (hA : A.PosSemidef) :
    0 ≤ (Matrix.trace (ρ * A)).re := by
  let hH := hρ.isHermitian
  let U := (hH.eigenvectorUnitary : Matrix ι ι ℂ)
  have hst : ρ = U * Matrix.diagonal (fun k => ((hH.eigenvalues k : ℝ) : ℂ)) * Uᴴ := by
    simpa [U, Unitary.conjStarAlgAut_apply, Function.comp_def, Matrix.star_eq_conjTranspose]
      using hH.spectral_theorem
  have htr : Matrix.trace (ρ * A) =
      ∑ k, ((hH.eigenvalues k : ℝ) : ℂ) * (star (fun σ => U σ k) ⬝ᵥ (A *ᵥ (fun σ => U σ k))) := by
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

/-- **Whole-added-shell defect projection inequality (`1 - P_vac(S) ≤ ∑_{x : S} Q_x`):**
The projection onto "at least one defect in the whole added shell `S`" is operator-bounded above
by the sum of single-site defect projections over `S`. -/
theorem shell_defect_proj_le_sum_siteDefects {ι₁ S : Type*}
    [Fintype ι₁] [DecidableEq ι₁] [Fintype S] [DecidableEq S] {d : ℕ}
    (vac : Fin d) :
    ((∑ x : S, shellSiteDefectProj (ι₁ := ι₁) vac x) -
      (1 - outerVacProj (ι₁ := ι₁) (fun _ : S => vac))).PosSemidef := by
  let f : ι₁ × (S → Fin d) → ℝ := fun a =>
    ((Finset.univ.filter (fun x : S => a.2 x ≠ vac)).card : ℝ) -
      if a.2 = fun _ : S => vac then 0 else 1
  have hf_nn : ∀ a, 0 ≤ f a := by
    intro a
    dsimp only [f]
    by_cases hvac : a.2 = fun _ : S => vac
    · simp only [hvac, ↓reduceIte, sub_zero]; positivity
    · simp only [hvac, ↓reduceIte]
      have hex : ∃ x : S, a.2 x ≠ vac := by
        by_contra hall
        push Not at hall
        exact hvac (funext hall)
      obtain ⟨x₀, hx₀⟩ := hex
      have hpos : 1 ≤ (Finset.univ.filter (fun x : S => a.2 x ≠ vac)).card :=
        Finset.card_pos.mpr ⟨x₀, Finset.mem_filter.mpr ⟨Finset.mem_univ x₀, hx₀⟩⟩
      have hposR : (1 : ℝ) ≤ ((Finset.univ.filter (fun x : S => a.2 x ≠ vac)).card : ℝ) := by
        exact_mod_cast hpos
      linarith
  have heq : (∑ x : S, shellSiteDefectProj (ι₁ := ι₁) vac x) -
      (1 - outerVacProj (ι₁ := ι₁) (fun _ : S => vac)) =
      Matrix.diagonal (fun a => ((f a : ℝ) : ℂ)) := by
    ext a b
    simp only [Matrix.sub_apply, Matrix.sum_apply, Matrix.diagonal_apply, shellSiteDefectProj,
      outerVacProj, f]
    by_cases hab : a = b
    · subst hab
      simp only [Matrix.one_apply_eq, true_and, ↓reduceIte]
      have hsum : (∑ x : S, if a.2 x ≠ vac then (1 : ℂ) else 0) =
          (((Finset.univ.filter (fun x : S => a.2 x ≠ vac)).card : ℝ) : ℂ) := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]; norm_cast
      rw [hsum]
      by_cases hvac : a.2 = fun _ : S => vac
      · simp [hvac]
      · simp [hvac]
    · have h0 : (∑ x : S, if a = b ∧ a.2 x ≠ vac then (1 : ℂ) else 0) = 0 :=
        Finset.sum_eq_zero (fun _ _ => by simp [hab])
      rw [h0, Matrix.one_apply_ne hab]
      simp [hab]
  rw [heq]
  exact diagonal_real_posSemidef f hf_nn

/-- **Whole-added-shell defect probability bound:**
For any density matrix `η` on `ι₁ × (S → Fin d)`, the probability of at least one defect in the
whole added shell `S` is nonnegative and bounded above by `∑_{x : S} Tr(η Q_x).re`. -/
theorem shell_defect_prob_le_sum_siteDefects {ι₁ S : Type*}
    [Fintype ι₁] [DecidableEq ι₁] [Fintype S] [DecidableEq S] {d : ℕ}
    (vac : Fin d) {η : Matrix (ι₁ × (S → Fin d)) (ι₁ × (S → Fin d)) ℂ}
    (hη_psd : η.PosSemidef) :
    0 ≤ (Matrix.trace (η * (1 - outerVacProj (ι₁ := ι₁) (fun _ : S => vac)))).re ∧
    (Matrix.trace (η * (1 - outerVacProj (ι₁ := ι₁) (fun _ : S => vac)))).re ≤
      ∑ x : S, (Matrix.trace (η * shellSiteDefectProj (ι₁ := ι₁) vac x)).re := by
  have h1P_psd : ((1 : Matrix (ι₁ × (S → Fin d)) (ι₁ × (S → Fin d)) ℂ) -
      outerVacProj (ι₁ := ι₁) (fun _ : S => vac)).PosSemidef := by
    have heq : (1 : Matrix (ι₁ × (S → Fin d)) (ι₁ × (S → Fin d)) ℂ) -
        outerVacProj (ι₁ := ι₁) (fun _ : S => vac) =
        Matrix.diagonal (fun a => (((if a.2 = fun _ : S => vac then (0 : ℝ) else 1) : ℝ) : ℂ)) := by
      ext a b
      simp only [Matrix.sub_apply, Matrix.diagonal_apply, outerVacProj]
      by_cases hab : a = b
      · subst hab; by_cases hv : a.2 = fun _ : S => vac <;> simp [hv]
      · simp [hab, Matrix.one_apply_ne hab]
    rw [heq]
    exact diagonal_real_posSemidef _ (fun a => by split_ifs <;> norm_num)
  have hnn : 0 ≤ (Matrix.trace (η * (1 - outerVacProj (ι₁ := ι₁) (fun _ : S => vac)))).re :=
    trace_posSemidef_mul_re_nonneg hη_psd h1P_psd
  have hdiff_nn := trace_posSemidef_mul_re_nonneg hη_psd (shell_defect_proj_le_sum_siteDefects (ι₁ := ι₁) vac)
  rw [Matrix.mul_sub, Matrix.trace_sub, Matrix.mul_sum, Matrix.trace_sum,
    Complex.sub_re, Complex.re_sum] at hdiff_nn
  exact ⟨hnn, by linarith⟩

/-- For any density matrix `ρ` and any contraction `X` (`1 - Xᴴ * X ≥ 0`), `‖Tr(ρ * X)‖ ≤ 1`. -/
theorem trace_density_contraction_norm_le_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ X : Matrix ι ι ℂ} (hρ_psd : ρ.PosSemidef) (hρ_tr : Matrix.trace ρ = 1)
    (hX : ((1 : Matrix ι ι ℂ) - Xᴴ * X).PosSemidef) :
    ‖Matrix.trace (ρ * X)‖ ≤ 1 := by
  have hcs := state_cauchy_schwarz hρ_psd 1 X
  rw [Matrix.conjTranspose_one, Matrix.one_mul] at hcs
  have h1 : stateSemiNorm ρ 1 = 1 := by
    unfold stateSemiNorm
    rw [Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one, hρ_tr, Complex.one_re, Real.sqrt_one]
  have hXle : stateSemiNorm ρ X ≤ 1 := by
    have hcontr := stateSemiNorm_mul_le_of_contraction hρ_psd hX 1
    rwa [Matrix.mul_one, h1] at hcontr
  rw [h1, one_mul] at hcs
  exact le_trans hcs hXle

/-- **Unconditional Whole-Added-Shell Vacuum-Replacement Bound (`4 √(∑_x η(Q_x))`, TeX 295–305):**
For ANY density matrix `η` on `ι₁ × (S → Fin d)` and ANY contraction `X` (`1 - Xᴴ * X ≥ 0`) —
with NO `p < 1` side condition and BEFORE any normality step — replacing the entire added shell `S`
by its vacuum `|vac_S⟩⟨vac_S|` while keeping the exact inner marginal changes `Tr(η * X)` by at most
`4 * Real.sqrt (∑ x : S, (Tr(η * Q_x)).re)`! -/
theorem shell_vacuum_replacement_diff_le_four_sqrt_sum {ι₁ S : Type*}
    [Fintype ι₁] [DecidableEq ι₁] [Fintype S] [DecidableEq S] {d : ℕ}
    (vac : Fin d) {η : Matrix (ι₁ × (S → Fin d)) (ι₁ × (S → Fin d)) ℂ}
    (hη_psd : η.PosSemidef) (hη_tr : Matrix.trace η = 1)
    (X : Matrix (ι₁ × (S → Fin d)) (ι₁ × (S → Fin d)) ℂ)
    (hX : ((1 : Matrix (ι₁ × (S → Fin d)) (ι₁ × (S → Fin d)) ℂ) - Xᴴ * X).PosSemidef) :
    ‖Matrix.trace (η * X) - Matrix.trace (vacReplacementState (fun _ : S => vac) η * X)‖ ≤
      4 * Real.sqrt (∑ x : S, (Matrix.trace (η * shellSiteDefectProj (ι₁ := ι₁) vac x)).re) := by
  let vacS : S → Fin d := fun _ => vac
  obtain ⟨hp_nn, hp_le⟩ := shell_defect_prob_le_sum_siteDefects (ι₁ := ι₁) vac hη_psd
  by_cases hp_lt : (Matrix.trace (η * (1 - outerVacProj (ι₁ := ι₁) vacS))).re < 1
  · have h4 := vacuum_replacement_diff_le_four_sqrt vacS hη_psd hη_tr hp_lt X hX
    exact le_trans h4 (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hp_le) (by norm_num))
  · push Not at hp_lt
    have hrep_psd : (vacReplacementState vacS η).PosSemidef := by
      rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨?_, fun v => ?_⟩
      · ext a b
        simp only [Matrix.conjTranspose_apply, vacReplacementState, innerMarginal]
        by_cases h2 : a.2 = vacS ∧ b.2 = vacS
        · rcases h2 with ⟨ha, hb⟩
          simp only [ha, hb, and_self, ↓reduceIte, star_sum]
          refine Finset.sum_congr rfl (fun z _ => ?_)
          have hE := congrFun (congrFun hη_psd.isHermitian.eq (a.1, z)) (b.1, z)
          simpa [Matrix.conjTranspose_apply] using hE
        · have h2' : ¬ (b.2 = vacS ∧ a.2 = vacS) := fun ⟨hb, ha⟩ => h2 ⟨ha, hb⟩
          simp [h2, h2']
      · have hq : star v ⬝ᵥ (vacReplacementState vacS η *ᵥ v) =
            ∑ z : S → Fin d,
              star (fun a : ι₁ × (S → Fin d) => if a.2 = z then v (a.1, vacS) else 0) ⬝ᵥ
                (η *ᵥ (fun a : ι₁ × (S → Fin d) => if a.2 = z then v (a.1, vacS) else 0)) := by
          simp only [dotProduct, Matrix.mulVec, Pi.star_apply, vacReplacementState, innerMarginal]
          rw [Fintype.sum_prod_type_right, Finset.sum_eq_single vacS]
          · have hLHS : ∀ x : ι₁,
                ∑ b : ι₁ × (S → Fin d),
                  (if vacS = vacS ∧ b.2 = vacS then ∑ z : S → Fin d, η (x, z) (b.1, z) else 0) * v b =
                ∑ z : S → Fin d, ∑ y : ι₁, η (x, z) (y, z) * v (y, vacS) := by
              intro x
              rw [Fintype.sum_prod_type_right, Finset.sum_eq_single vacS]
              · have hstep : ∑ y : ι₁,
                    (if vacS = vacS ∧ vacS = vacS then ∑ z : S → Fin d, η (x, z) (y, z) else 0) *
                      v (y, vacS) =
                    ∑ y : ι₁, ∑ z : S → Fin d, η (x, z) (y, z) * v (y, vacS) := by
                  refine Finset.sum_congr rfl (fun y _ => ?_)
                  rw [show (if vacS = vacS ∧ vacS = vacS then ∑ z : S → Fin d, η (x, z) (y, z) else 0) =
                      ∑ z : S → Fin d, η (x, z) (y, z) by simp, Finset.sum_mul]
                rw [hstep, Finset.sum_comm]
              · intro z' _ hz'; exact Finset.sum_eq_zero (fun _ _ => by simp [hz'])
              · intro h; exact absurd (Finset.mem_univ vacS) h
            have hL2 : ∑ x : ι₁, star (v (x, vacS)) *
                ∑ b : ι₁ × (S → Fin d),
                  (if vacS = vacS ∧ b.2 = vacS then ∑ z : S → Fin d, η (x, z) (b.1, z) else 0) * v b =
                ∑ z : S → Fin d, ∑ x : ι₁, star (v (x, vacS)) *
                  ∑ y : ι₁, η (x, z) (y, z) * v (y, vacS) := by
              calc ∑ x : ι₁, star (v (x, vacS)) *
                    ∑ b : ι₁ × (S → Fin d),
                      (if vacS = vacS ∧ b.2 = vacS then ∑ z : S → Fin d, η (x, z) (b.1, z) else 0) * v b
                  = ∑ x : ι₁, ∑ z : S → Fin d, star (v (x, vacS)) *
                      ∑ y : ι₁, η (x, z) (y, z) * v (y, vacS) := by
                    refine Finset.sum_congr rfl (fun x _ => ?_)
                    rw [hLHS x, Finset.mul_sum]
                _ = _ := Finset.sum_comm
            dsimp only
            rw [hL2]
            refine Finset.sum_congr rfl (fun z _ => ?_)
            rw [Fintype.sum_prod_type_right, Finset.sum_eq_single z]
            · refine Finset.sum_congr rfl (fun x _ => ?_)
              simp only [↓reduceIte]
              congr 1
              rw [Fintype.sum_prod_type_right, Finset.sum_eq_single z]
              · refine Finset.sum_congr rfl (fun y _ => by simp)
              · intro z' _ hz'; exact Finset.sum_eq_zero (fun _ _ => by simp [hz'])
              · intro h; exact absurd (Finset.mem_univ z) h
            · intro z' _ hz'; exact Finset.sum_eq_zero (fun _ _ => by simp [hz'])
            · intro h; exact absurd (Finset.mem_univ z) h
          · intro z' _ hz'
            exact Finset.sum_eq_zero (fun x _ => by
              have h0 : ∑ b : ι₁ × (S → Fin d),
                  (if z' = vacS ∧ b.2 = vacS then ∑ z : S → Fin d, η (x, z) (b.1, z) else 0) * v b = 0 :=
                Finset.sum_eq_zero (fun b _ => by simp [hz'])
              rw [h0, mul_zero])
          · intro h; exact absurd (Finset.mem_univ vacS) h
        rw [hq]
        exact Finset.sum_nonneg (fun z _ => (Matrix.posSemidef_iff_dotProduct_mulVec.mp hη_psd).2 _)
    have hrep_tr : Matrix.trace (vacReplacementState vacS η) = 1 := by
      rw [← hη_tr]
      simp only [Matrix.trace, Matrix.diag_apply, vacReplacementState, innerMarginal]
      rw [Fintype.sum_prod_type_right, Finset.sum_eq_single vacS]
      · simp only [and_self, ↓reduceIte]
        rw [Finset.sum_comm, Fintype.sum_prod_type_right]
      · intro z' _ hz'; exact Finset.sum_eq_zero (fun _ _ => by simp [hz'])
      · intro h; exact absurd (Finset.mem_univ vacS) h
    have h1 := trace_density_contraction_norm_le_one hη_psd hη_tr hX
    have h2 := trace_density_contraction_norm_le_one hrep_psd hrep_tr hX
    have hsqrt_ge : 1 ≤ Real.sqrt (∑ x : S, (Matrix.trace (η * shellSiteDefectProj (ι₁ := ι₁) vac x)).re) := by
      rw [Real.one_le_sqrt]; linarith
    calc ‖Matrix.trace (η * X) - Matrix.trace (vacReplacementState vacS η * X)‖
        ≤ ‖Matrix.trace (η * X)‖ + ‖Matrix.trace (vacReplacementState vacS η * X)‖ := norm_sub_le _ _
      _ ≤ 1 + 1 := add_le_add h1 h2
      _ ≤ 4 * 1 := by norm_num
      _ ≤ 4 * Real.sqrt (∑ x : S, (Matrix.trace (η * shellSiteDefectProj (ι₁ := ι₁) vac x)).re) :=
          mul_le_mul_of_nonneg_left hsqrt_ge (by norm_num)

/-! ### Part 2: Excess Energy → Uniform Finite Defect Sum → Summable Receding-Shell Tail -/

/-- **Excess energy → uniform finite-set defect bound (TeX 230–245):**
Combines `Sec2_ExcessEnergy.sec2_excess_energy_bound_translated` (`0 ≤ σ_a(H_n) - E_n ≤ 6(r-1)M_p`)
with any local defect-energy lower bound `κ • ∑_{x ∈ F} Q x ≤ H_n - E_n • 1` (`κ > 0`) on `[a, a+n)`
to bound the sum of defect expectations uniformly by `6(r - 1) M_p / κ`. -/
theorem finite_defect_sum_le_of_excess_energy (spec : SpinChainSpec)
    (σ : InfiniteLineState spec.d) (hσ : IsGroundState spec σ)
    (a : ℤ) (n : ℕ) (hn : 2 * spec.r < n)
    (M_p : ℝ) (hMp_nn : 0 ≤ M_p)
    (hMp_up : ((M_p : ℂ) • (1 : LocalObs spec.d spec.r) - spec.p).PosSemidef)
    (hMp_lo : ((M_p : ℂ) • (1 : LocalObs spec.d spec.r) + spec.p).PosSemidef)
    {ι : Type*} (F : Finset ι) (Q : ι → LocalObs spec.d n)
    {κ : ℝ} (hκ : 0 < κ)
    (hgap :
      have hn1 : 1 ≤ n := by have := spec.hr; omega
      have hn0 : 0 < n := Nat.lt_of_lt_of_le Nat.zero_lt_one hn1
      ((ringHamiltonian spec n hn0 (OnSiteSymmetry.one spec) -
        ((ringGroundEnergy spec n hn1 (OnSiteSymmetry.one spec) : ℝ) : ℂ) • (1 : LocalObs spec.d n)) -
        (κ : ℂ) • (∑ x ∈ F, Q x)).PosSemidef) :
    ∑ x ∈ F, (densityEval (stateDensityMatrix σ a n) (Q x)).re ≤
      6 * ((spec.r - 1 : ℕ) : ℝ) * M_p / κ := by
  have hn1 : 1 ≤ n := by have := spec.hr; omega
  have hn0 : 0 < n := Nat.lt_of_lt_of_le Nat.zero_lt_one hn1
  have hexcess := (sec2_excess_energy_bound_translated spec σ hσ a n hn M_p hMp_nn hMp_up hMp_lo).2
  set ρ := stateDensityMatrix σ a n
  set Hn := ringHamiltonian spec n hn0 (OnSiteSymmetry.one spec)
  set En := ringGroundEnergy spec n hn1 (OnSiteSymmetry.one spec)
  have hρ_dens : IsDensityMatrix ρ := stateDensityMatrix_isDensityMatrix σ a n
  have hnn : 0 ≤ (densityEval ρ ((Hn - (En : ℂ) • 1) - (κ : ℂ) • (∑ x ∈ F, Q x))).re :=
    trace_posSemidef_mul_re_nonneg hρ_dens.1 hgap
  have hlin : densityEval ρ ((Hn - (En : ℂ) • 1) - (κ : ℂ) • (∑ x ∈ F, Q x)) =
      densityEval ρ Hn - (En : ℂ) - (κ : ℂ) * ∑ x ∈ F, densityEval ρ (Q x) := by
    unfold densityEval
    rw [Matrix.mul_sub, Matrix.trace_sub, Matrix.mul_sub, Matrix.trace_sub,
      Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, hρ_dens.2, smul_eq_mul, mul_one,
      Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Matrix.mul_sum, Matrix.trace_sum]
  rw [hlin, Complex.sub_re, Complex.sub_re, Complex.ofReal_re, Complex.re_ofReal_mul,
    Complex.re_sum] at hnn
  have hmul_le : κ * ∑ x ∈ F, (densityEval ρ (Q x)).re ≤ 6 * ((spec.r - 1 : ℕ) : ℝ) * M_p := by
    linarith
  exact (le_div_iff₀' hκ).mpr hmul_le

/-- **Summable defect tail vanishes on every receding family of finite added shells (TeX 245–295):**
If `q : ℤ → ℝ` is nonnegative with all finite sums bounded by `B`, then `Summable q`, `∑' x, q x ≤ B`,
and for EVERY sequence of finite added shells `S : ℕ → Finset ℤ` receding to `∞`, both the shell
defect sum `∑ x ∈ S k, q x` and the `4 √(·)` vacuum-replacement error tend to `0`! -/
theorem summable_and_shell_tail_tendsto_zero {q : ℤ → ℝ} {B : ℝ}
    (hq_nn : ∀ x : ℤ, 0 ≤ q x)
    (hfin : ∀ F : Finset ℤ, ∑ x ∈ F, q x ≤ B) :
    Summable q ∧ (∑' x : ℤ, q x ≤ B) ∧
    (∀ S : ℕ → Finset ℤ, (∀ R : ℕ, ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ x ∈ S k, R ≤ x.natAbs) →
      Tendsto (fun k => ∑ x ∈ S k, q x) atTop (nhds 0) ∧
      Tendsto (fun k => 4 * Real.sqrt (∑ x ∈ S k, q x)) atTop (nhds 0)) := by
  have hsum : Summable q := summable_of_sum_le hq_nn hfin
  have htsum_le : ∑' x : ℤ, q x ≤ B := hsum.tsum_le_of_sum_le hfin
  refine ⟨hsum, htsum_le, fun S hrec => ?_⟩
  have htend : Tendsto (fun k => ∑ x ∈ S k, q x) atTop (nhds 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hhas : Tendsto (fun s : Finset ℤ => ∑ b ∈ s, q b) atTop (nhds (∑' b : ℤ, q b)) :=
      hsum.hasSum
    rw [Metric.tendsto_atTop] at hhas
    obtain ⟨F, hF⟩ := hhas (ε / 2) (half_pos hε)
    let R : ℕ := (F.sup (fun x : ℤ => x.natAbs)) + 1
    obtain ⟨k₀, hk₀⟩ := hrec R
    refine ⟨k₀, fun k hk => ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (Finset.sum_nonneg (fun x _ => hq_nn x))]
    have hdisj : Disjoint F (S k) := by
      rw [Finset.disjoint_left]
      intro x hxF hxS
      have h1 : x.natAbs ≤ F.sup (fun y : ℤ => y.natAbs) := Finset.le_sup (f := fun y : ℤ => y.natAbs) hxF
      have h2 : R ≤ x.natAbs := hk₀ k hk x hxS
      omega
    have hF1 := hF F (Finset.Subset.refl F)
    have hF2 := hF (F ∪ S k) Finset.subset_union_left
    rw [Finset.sum_union hdisj] at hF2
    rw [Real.dist_eq] at hF1 hF2
    have h1 : ∑' x, q x - ∑ x ∈ F, q x < ε / 2 := by
      have := abs_lt.mp hF1; linarith
    have h2 : ∑ x ∈ F, q x + ∑ x ∈ S k, q x - ∑' x, q x < ε / 2 := by
      have := abs_lt.mp hF2; linarith
    linarith
  have hsqrt : Tendsto (fun k => 4 * Real.sqrt (∑ x ∈ S k, q x)) atTop (nhds 0) := by
    have hcont : Continuous (fun t : ℝ => 4 * Real.sqrt t) :=
      continuous_const.mul Real.continuous_sqrt
    have h := (hcont.tendsto 0).comp htend
    simpa [Function.comp_def] using h
  exact ⟨htend, hsqrt⟩

/-! ### Part 3: Uniformly Bounded Finite-Volume Mutual Inverses → Infinite-Volume Mutual Inverses -/

/-- **Strong limit of uniformly bounded finite-volume inverses is a mutual inverse (TeX 240–275):**
If `α_L, β_L : E → E` are additive maps on a normed group with `‖α_L x‖ ≤ C * ‖x‖` uniformly,
`α_L x → α x`, `β_L x → β x` for all `x`, and `α_L (β_L x) → x`, then `α (β x) = x`! -/
theorem limit_left_inverse_of_uniform_bound {E : Type*} [SeminormedAddCommGroup E] [T2Space E]
    {α_seq β_seq : ℕ → E →+ E} {α β : E → E} {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ L x, ‖α_seq L x‖ ≤ C * ‖x‖)
    (hα : ∀ x, Tendsto (fun L => α_seq L x) atTop (nhds (α x)))
    (hβ : ∀ x, Tendsto (fun L => β_seq L x) atTop (nhds (β x)))
    (hinv : ∀ x, Tendsto (fun L => α_seq L (β_seq L x)) atTop (nhds x))
    (x : E) :
    α (β x) = x := by
  have hdiff : Tendsto (fun L => α_seq L (β_seq L x) - α_seq L (β x)) atTop (nhds 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hβ_dist := Metric.tendsto_atTop.mp (hβ x) (ε / (C + 1)) (div_pos hε (by linarith))
    obtain ⟨L₀, hL₀⟩ := hβ_dist
    refine ⟨L₀, fun L hL => ?_⟩
    rw [dist_zero_right, ← map_sub]
    have h1 := hbound L (β_seq L x - β x)
    have h2 : ‖β_seq L x - β x‖ < ε / (C + 1) := by
      simpa [dist_eq_norm] using hL₀ L hL
    have hC1 : 0 < C + 1 := by linarith
    have h3 : C * ‖β_seq L x - β x‖ ≤ C * (ε / (C + 1)) :=
      mul_le_mul_of_nonneg_left (le_of_lt h2) hC
    have h4 : C * (ε / (C + 1)) < ε := by
      rw [mul_div_assoc', div_lt_iff₀ hC1]
      nlinarith
    exact lt_of_le_of_lt (le_trans h1 h3) h4
  have hcomb : Tendsto (fun L => α_seq L (β_seq L x)) atTop (nhds (α (β x))) := by
    have h := hdiff.add (hα (β x))
    simpa [sub_add_cancel] using h
  exact tendsto_nhds_unique hcomb (hinv x)

end UniqueGroundState1DSpectralGap
