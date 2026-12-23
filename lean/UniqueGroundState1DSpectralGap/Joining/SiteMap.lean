-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import UniqueGroundState1DSpectralGap.Joining.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section

namespace UniqueGroundState1DSpectralGap

open scoped BigOperators Matrix ComplexOrder Kronecker
open Filter Topology

/-! # Local matrices placed along a map of sites -/

/-- The Euclidean norm of a vector. -/
noncomputable def vecNorm {ι : Type*} [Fintype ι] (v : ι → ℂ) : ℝ :=
  ‖(WithLp.toLp 2 v : EuclideanSpace ℂ ι)‖

theorem vecNorm_sq {ι : Type*} [Fintype ι] (v : ι → ℂ) : vecNorm v ^ 2 = (star v ⬝ᵥ v).re := by
  unfold vecNorm
  rw [EuclideanSpace.norm_sq_eq]
  simp only [dotProduct, Complex.re_sum, Pi.star_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [RCLike.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]

theorem Joinring.vecNorm_nonneg {ι : Type*} [Fintype ι] (v : ι → ℂ) : 0 ≤ vecNorm v :=
  norm_nonneg _

theorem Joinring.vecNorm_sq_eq_sum {ι : Type*} [Fintype ι] (v : ι → ℂ) : vecNorm v ^ 2 = ∑ i, ‖v i‖ ^ 2 := by
  unfold vecNorm
  rw [EuclideanSpace.norm_sq_eq]

theorem Joinring.norm_apply_le_vecNorm {ι : Type*} [Fintype ι] (v : ι → ℂ) (i : ι) : ‖v i‖ ≤ vecNorm v :=
  PiLp.norm_apply_le (WithLp.toLp 2 v : EuclideanSpace ℂ ι) i

theorem Joinring.vecNorm_le_sum {ι : Type*} [Fintype ι] (v : ι → ℂ) : vecNorm v ≤ ∑ i, ‖v i‖ := by
  refine (pow_le_pow_iff_left₀ (Joinring.vecNorm_nonneg v) (Finset.sum_nonneg fun _ _ => norm_nonneg _)
    two_ne_zero).mp ?_
  rw [Joinring.vecNorm_sq_eq_sum]
  exact Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => norm_nonneg _

theorem vecNorm_mulVec_le_entrySum {ι κ : Type*} [Fintype ι] [Fintype κ] (A : Matrix ι κ ℂ) (v : κ → ℂ) :
    vecNorm (A *ᵥ v) ≤ entrySum A * vecNorm v := by
  refine (Joinring.vecNorm_le_sum _).trans ?_
  unfold entrySum
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (Joinring.norm_apply_le_vecNorm v j) (norm_nonneg _)

open Classical in
/-- The matrix `A` on the sites `U`, placed along `f : U → V`, and the identity on all sites outside the range of `f`. -/
noncomputable def siteOp {d : ℕ} {U V : Type*} (f : U → V) (A : Matrix (U → Fin d) (U → Fin d) ℂ) :
    Matrix (V → Fin d) (V → Fin d) ℂ :=
  fun σ τ => if ∀ v, v ∉ Set.range f → σ v = τ v then A (σ ∘ f) (τ ∘ f) else 0

theorem Joinring.siteOp_pos {d : ℕ} {U V : Type*} {f : U → V} {A : Matrix (U → Fin d) (U → Fin d) ℂ} {σ τ : V → Fin d}
    (h : ∀ v, v ∉ Set.range f → σ v = τ v) : siteOp f A σ τ = A (σ ∘ f) (τ ∘ f) := by
  unfold siteOp
  rw [ite_eq_left h]

theorem Joinring.siteOp_neg {d : ℕ} {U V : Type*} {f : U → V} {A : Matrix (U → Fin d) (U → Fin d) ℂ} {σ τ : V → Fin d}
    (h : ¬ ∀ v, v ∉ Set.range f → σ v = τ v) : siteOp f A σ τ = 0 := by
  unfold siteOp
  rw [ite_eq_right h]

section
variable {d : ℕ} {U V W : Type*} [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

theorem siteOp_one (f : U → V) : siteOp f (1 : Matrix (U → Fin d) (U → Fin d) ℂ) = 1 := by
  ext σ τ
  by_cases h : σ = τ
  · subst h
    rw [Joinring.siteOp_pos fun _ _ => rfl, Matrix.one_apply_eq, Matrix.one_apply_eq]
  · rw [Matrix.one_apply_ne h]
    by_cases h' : ∀ v, v ∉ Set.range f → σ v = τ v
    · rw [Joinring.siteOp_pos h', Matrix.one_apply_ne]
      intro h''
      refine h (funext fun v => ?_)
      by_cases hv : v ∈ Set.range f
      · obtain ⟨u, rfl⟩ := hv
        exact congrFun h'' u
      · exact h' v hv
    · exact Joinring.siteOp_neg h'

theorem siteOp_mul {f : U → V} (hf : Function.Injective f) (A B : Matrix (U → Fin d) (U → Fin d) ℂ) :
    siteOp f (A * B) = siteOp f A * siteOp f B := by
  ext σ τ
  rw [Matrix.mul_apply]
  by_cases h : ∀ v, v ∉ Set.range f → σ v = τ v
  · rw [Joinring.siteOp_pos h, Matrix.mul_apply]
    refine Fintype.sum_of_injective (fun ρ : U → Fin d => Function.extend f ρ σ) ?_ _ _ ?_ ?_
    · intro ρ₁ ρ₂ h12
      funext u
      have := congrFun h12 (f u)
      simpa [hf.extend_apply] using this
    · intro ρ hρ
      rw [Joinring.siteOp_neg, zero_mul]
      intro hc
      refine hρ ⟨ρ ∘ f, funext fun v => ?_⟩
      by_cases hv : v ∈ Set.range f
      · obtain ⟨u, rfl⟩ := hv
        simp [hf.extend_apply]
      · exact (Function.extend_apply' _ _ _ hv).trans (hc v hv)
    · intro ρ
      have hcomp : Function.extend f ρ σ ∘ f = ρ := funext fun u => hf.extend_apply _ _ _
      have h1 : ∀ v, v ∉ Set.range f → σ v = Function.extend f ρ σ v := fun v hv =>
        (Function.extend_apply' _ _ _ hv).symm
      rw [Joinring.siteOp_pos h1, Joinring.siteOp_pos fun v hv => (h1 v hv).symm.trans (h v hv), hcomp]
  · rw [Joinring.siteOp_neg h]
    symm
    refine Finset.sum_eq_zero fun ρ _ => ?_
    by_cases h1 : ∀ v, v ∉ Set.range f → σ v = ρ v
    · rw [Joinring.siteOp_neg (σ := ρ) fun h2 => h fun v hv => (h1 v hv).trans (h2 v hv), mul_zero]
    · rw [Joinring.siteOp_neg h1, zero_mul]

omit [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V] in
theorem siteOp_add (f : U → V) (A B : Matrix (U → Fin d) (U → Fin d) ℂ) :
    siteOp f (A + B) = siteOp f A + siteOp f B := by
  ext σ τ
  by_cases h : ∀ v, v ∉ Set.range f → σ v = τ v
  · simp [Joinring.siteOp_pos h]
  · simp [Joinring.siteOp_neg h]

omit [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V] in
theorem siteOp_sub (f : U → V) (A B : Matrix (U → Fin d) (U → Fin d) ℂ) :
    siteOp f (A - B) = siteOp f A - siteOp f B := by
  ext σ τ
  by_cases h : ∀ v, v ∉ Set.range f → σ v = τ v
  · simp [Joinring.siteOp_pos h]
  · simp [Joinring.siteOp_neg h]

omit [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V] in
theorem siteOp_smul (f : U → V) (c : ℂ) (A : Matrix (U → Fin d) (U → Fin d) ℂ) :
    siteOp f (c • A) = c • siteOp f A := by
  ext σ τ
  by_cases h : ∀ v, v ∉ Set.range f → σ v = τ v
  · simp [Joinring.siteOp_pos h]
  · simp [Joinring.siteOp_neg h]

omit [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V] in
theorem siteOp_sum {ι : Type*} (s : Finset ι) (f : U → V) (A : ι → Matrix (U → Fin d) (U → Fin d) ℂ) :
    siteOp f (∑ i ∈ s, A i) = ∑ i ∈ s, siteOp f (A i) := by
  ext σ τ
  by_cases h : ∀ v, v ∉ Set.range f → σ v = τ v
  · simp [Joinring.siteOp_pos h, Matrix.sum_apply]
  · simp [Joinring.siteOp_neg h, Matrix.sum_apply]

omit [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V] in
theorem siteOp_conjTranspose (f : U → V) (A : Matrix (U → Fin d) (U → Fin d) ℂ) :
    (siteOp f A)ᴴ = siteOp f Aᴴ := by
  ext σ τ
  rw [Matrix.conjTranspose_apply]
  by_cases h : ∀ v, v ∉ Set.range f → σ v = τ v
  · rw [Joinring.siteOp_pos h, Joinring.siteOp_pos fun v hv => (h v hv).symm, Matrix.conjTranspose_apply]
  · rw [Joinring.siteOp_neg h, Joinring.siteOp_neg fun h' => h fun v hv => (h' v hv).symm, star_zero]

omit [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] in
/-- Placing along `f` and then along `g` is placing along `g ∘ f`. -/
theorem siteOp_comp (f : U → V) {g : V → W} (hg : Function.Injective g) (A : Matrix (U → Fin d) (U → Fin d) ℂ) :
    siteOp g (siteOp f A) = siteOp (g ∘ f) A := by
  ext σ τ
  by_cases h : ∀ w, w ∉ Set.range (g ∘ f) → σ w = τ w
  · have h1 : ∀ w, w ∉ Set.range g → σ w = τ w := fun w hw => h w fun ⟨u, hu⟩ => hw ⟨f u, hu⟩
    have h2 : ∀ v, v ∉ Set.range f → (σ ∘ g) v = (τ ∘ g) v := fun v hv =>
      h (g v) fun ⟨u, hu⟩ => hv ⟨u, hg hu⟩
    rw [Joinring.siteOp_pos h, Joinring.siteOp_pos h1, Joinring.siteOp_pos h2]
    rfl
  · rw [Joinring.siteOp_neg h]
    by_cases h1 : ∀ w, w ∉ Set.range g → σ w = τ w
    · rw [Joinring.siteOp_pos h1, Joinring.siteOp_neg]
      intro h2
      refine h fun w hw => ?_
      by_cases hwg : w ∈ Set.range g
      · obtain ⟨v, rfl⟩ := hwg
        exact h2 v fun ⟨u, hu⟩ => hw ⟨u, congrArg g hu⟩
      · exact h1 w hwg
    · exact Joinring.siteOp_neg h1

open Classical in
/-- The entries of a product of two operators on disjoint sets of sites. -/
theorem Joinring.siteOp_mul_siteOp_apply {f : U → V} {g : W → V}
    (hdisj : Disjoint (Set.range f) (Set.range g)) (A : Matrix (U → Fin d) (U → Fin d) ℂ)
    (B : Matrix (W → Fin d) (W → Fin d) ℂ) (σ τ : V → Fin d) :
    (siteOp f A * siteOp g B) σ τ =
      if ∀ v, v ∉ Set.range f → v ∉ Set.range g → σ v = τ v then
        A (σ ∘ f) (τ ∘ f) * B (σ ∘ g) (τ ∘ g) else 0 := by
  rw [Matrix.mul_apply]
  have hgf : ∀ w, g w ∉ Set.range f := fun w hw => Set.disjoint_left.mp hdisj hw ⟨w, rfl⟩
  have hfg : ∀ u, f u ∉ Set.range g := fun u hu => Set.disjoint_left.mp hdisj ⟨u, rfl⟩ hu
  rw [Finset.sum_eq_single (fun v => if v ∈ Set.range f then τ v else σ v)]
  · have h1 : ∀ v, v ∉ Set.range f → σ v = (fun v => if v ∈ Set.range f then τ v else σ v) v :=
      fun v hv => (ite_eq_right hv).symm
    have hcf : (fun v => if v ∈ Set.range f then τ v else σ v) ∘ f = τ ∘ f :=
      funext fun u => ite_eq_left ⟨u, rfl⟩
    have hcg : (fun v => if v ∈ Set.range f then τ v else σ v) ∘ g = σ ∘ g :=
      funext fun w => ite_eq_right (hgf w)
    rw [Joinring.siteOp_pos h1, hcf]
    by_cases h : ∀ v, v ∉ Set.range f → v ∉ Set.range g → σ v = τ v
    · rw [ite_eq_left h, Joinring.siteOp_pos, hcg]
      intro v hv
      by_cases hvf : v ∈ Set.range f
      · exact ite_eq_left hvf
      · exact (ite_eq_right hvf).trans (h v hvf hv)
    · rw [ite_eq_right h, Joinring.siteOp_neg, mul_zero]
      intro h2
      exact h fun v hvf hvg => (h1 v hvf).trans (h2 v hvg)
  · intro ρ _ hρ
    by_cases h1 : ∀ v, v ∉ Set.range f → σ v = ρ v
    · rw [Joinring.siteOp_neg (σ := ρ), mul_zero]
      intro h2
      refine hρ (funext fun v => ?_)
      by_cases hvf : v ∈ Set.range f
      · rw [ite_eq_left hvf]
        obtain ⟨u, rfl⟩ := hvf
        exact h2 _ (hfg u)
      · rw [ite_eq_right hvf]
        exact (h1 v hvf).symm
    · rw [Joinring.siteOp_neg h1, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- Operators on disjoint sets of sites commute. -/
theorem Joinring.siteOp_comm_of_disjoint {f : U → V} {g : W → V}
    (hdisj : Disjoint (Set.range f) (Set.range g)) (A : Matrix (U → Fin d) (U → Fin d) ℂ)
    (B : Matrix (W → Fin d) (W → Fin d) ℂ) :
    siteOp f A * siteOp g B = siteOp g B * siteOp f A := by
  ext σ τ
  rw [Joinring.siteOp_mul_siteOp_apply hdisj, Joinring.siteOp_mul_siteOp_apply hdisj.symm, mul_comm (A _ _)]
  exact if_congr ⟨fun h v h1 h2 => h v h2 h1, fun h v h1 h2 => h v h2 h1⟩ rfl rfl

/-- Operators on disjoint sets of sites commute. -/
theorem siteOp_comm {f : U → V} (hf : Function.Injective f) {g : W → V} (hg : Function.Injective g)
    (hdisj : Disjoint (Set.range f) (Set.range g)) (A : Matrix (U → Fin d) (U → Fin d) ℂ)
    (B : Matrix (W → Fin d) (W → Fin d) ℂ) :
    siteOp f A * siteOp g B = siteOp g B * siteOp f A := by
  exact Joinring.siteOp_comm_of_disjoint hdisj A B

omit [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] in
/-- The entries at configurations with renamed sites. -/
theorem Joinring.siteOp_comp_equiv_apply (e : V ≃ W) (f : U → V) (A : Matrix (U → Fin d) (U → Fin d) ℂ)
    (σ τ : W → Fin d) : siteOp f A (σ ∘ e) (τ ∘ e) = siteOp (e ∘ f) A σ τ := by
  have hiff : (∀ v, v ∉ Set.range f → (σ ∘ e) v = (τ ∘ e) v) ↔ ∀ w, w ∉ Set.range (e ∘ f) → σ w = τ w := by
    constructor
    · intro h w hw
      have := h (e.symm w) fun ⟨u, hu⟩ => hw ⟨u, by simp [hu]⟩
      simpa using this
    · intro h v hv
      exact h (e v) fun ⟨u, hu⟩ => hv ⟨u, e.injective hu⟩
  by_cases h : ∀ v, v ∉ Set.range f → (σ ∘ e) v = (τ ∘ e) v
  · rw [Joinring.siteOp_pos h, Joinring.siteOp_pos (hiff.mp h)]
    rfl
  · rw [Joinring.siteOp_neg h, Joinring.siteOp_neg fun h' => h (hiff.mpr h')]

/-- The unitary matrix that permutes the sites. -/
def sitePerm (d : ℕ) (π : Equiv.Perm V) : Matrix (V → Fin d) (V → Fin d) ℂ :=
  fun σ τ => if σ ∘ π = τ then 1 else 0

theorem Joinring.sitePerm_conj_apply (π : Equiv.Perm V) (M : Matrix (V → Fin d) (V → Fin d) ℂ) (σ τ : V → Fin d) :
    (sitePerm d π * M * (sitePerm d π)ᴴ) σ τ = M (σ ∘ π) (τ ∘ π) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (τ ∘ π)]
  · rw [Matrix.mul_apply, Finset.sum_eq_single (σ ∘ π)]
    · simp [sitePerm]
    · intro ρ _ hρ
      simp [sitePerm, Ne.symm hρ]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · intro ρ _ hρ
    simp [sitePerm, Ne.symm hρ]
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem sitePerm_mul_conjTranspose (π : Equiv.Perm V) : sitePerm d π * (sitePerm d π)ᴴ = 1 := by
  have h := fun σ τ => Joinring.sitePerm_conj_apply (d := d) π 1 σ τ
  simp only [Matrix.mul_one] at h
  ext σ τ
  rw [h, Matrix.one_apply, Matrix.one_apply]
  refine if_congr ⟨fun h' => funext fun v => ?_, fun h' => h' ▸ rfl⟩ rfl rfl
  have := congrFun h' (π.symm v)
  simpa using this

/-- Conjugation with a permutation of sites. -/
theorem sitePerm_conj (π : Equiv.Perm V) (f : U → V) (A : Matrix (U → Fin d) (U → Fin d) ℂ) :
    sitePerm d π * siteOp f A * (sitePerm d π)ᴴ = siteOp (π ∘ f) A := by
  ext σ τ
  rw [Joinring.sitePerm_conj_apply]
  exact Joinring.siteOp_comp_equiv_apply π f A σ τ

open Classical in
/-- A configuration is a pair of a configuration on the range of `f` and one on the other sites. -/
noncomputable def Joinring.splitConfig (d : ℕ) {f : U → V} (hf : Function.Injective f) :
    (V → Fin d) ≃ ({v // v ∉ Set.range f} → Fin d) × (U → Fin d) where
  toFun σ := (fun v => σ v.1, σ ∘ f)
  invFun c := fun v => if h : v ∈ Set.range f then c.2 h.choose else c.1 ⟨v, h⟩
  left_inv σ := by
    funext v
    by_cases h : v ∈ Set.range f
    · simp only [dite_eq_left h, Function.comp_apply]
      rw [h.choose_spec]
    · simp only [dite_eq_right h]
  right_inv c := by
    refine Prod.ext (funext fun v => ?_) (funext fun u => ?_)
    · simp only [dite_eq_right v.2]
    · have h : f u ∈ Set.range f := ⟨u, rfl⟩
      simp only [Function.comp_apply, dite_eq_left h]
      rw [hf h.choose_spec]

/-- `siteOp f A` acts on each slice with fixed configuration outside the range of `f` as `A`. -/
theorem Joinring.siteOp_mulVec_splitConfig {f : U → V} (hf : Function.Injective f)
    (A : Matrix (U → Fin d) (U → Fin d) ℂ) (v : (V → Fin d) → ℂ) (c : {v // v ∉ Set.range f} → Fin d) (ρ : U → Fin d) :
    (siteOp f A *ᵥ v) ((Joinring.splitConfig d hf).symm (c, ρ)) =
      (A *ᵥ fun ρ' => v ((Joinring.splitConfig d hf).symm (c, ρ'))) ρ := by
  classical
  have hcomp : ∀ ρ', (Joinring.splitConfig d hf).symm (c, ρ') ∘ f = ρ' := fun ρ' =>
    congrArg Prod.snd ((Joinring.splitConfig d hf).apply_symm_apply (c, ρ'))
  have hoff : ∀ ρ' x (hx : x ∉ Set.range f), (Joinring.splitConfig d hf).symm (c, ρ') x = c ⟨x, hx⟩ := fun ρ' x hx =>
    congrFun (congrArg Prod.fst ((Joinring.splitConfig d hf).apply_symm_apply (c, ρ'))) ⟨x, hx⟩
  symm
  refine Fintype.sum_of_injective (fun ρ' => (Joinring.splitConfig d hf).symm (c, ρ')) ?_ _ _ ?_ ?_
  · intro ρ₁ ρ₂ h12
    exact congrArg Prod.snd ((Joinring.splitConfig d hf).symm.injective h12)
  · intro τ hτ
    dsimp only
    rw [Joinring.siteOp_neg, zero_mul]
    intro h
    refine hτ ⟨τ ∘ f, ?_⟩
    dsimp only
    rw [Equiv.symm_apply_eq]
    refine Prod.ext (funext fun x => ?_) rfl
    exact (hoff ρ x.1 x.2).symm.trans (h x.1 x.2)
  · intro ρ'
    dsimp only
    rw [Joinring.siteOp_pos fun x hx => (hoff ρ x hx).trans (hoff ρ' x hx).symm, hcomp, hcomp]

theorem Joinring.vecNorm_sq_splitConfig {f : U → V} (hf : Function.Injective f) (v : (V → Fin d) → ℂ) :
    vecNorm v ^ 2 = ∑ c, vecNorm (fun ρ => v ((Joinring.splitConfig d hf).symm (c, ρ))) ^ 2 := by
  classical
  simp only [Joinring.vecNorm_sq_eq_sum]
  rw [← Fintype.sum_prod_type', ← Equiv.sum_comp (Joinring.splitConfig d hf).symm]

/-- Placing a matrix does not enlarge its norm. -/
theorem vecNorm_siteOp_mulVec_le {f : U → V} (hf : Function.Injective f) (A : Matrix (U → Fin d) (U → Fin d) ℂ)
    {c : ℝ} (hA : ∀ u, vecNorm (A *ᵥ u) ≤ c * vecNorm u) (v : (V → Fin d) → ℂ) :
    vecNorm (siteOp f A *ᵥ v) ≤ c * vecNorm v := by
  classical
  have hsq : vecNorm (siteOp f A *ᵥ v) ^ 2 ≤ (c * vecNorm v) ^ 2 := by
    rw [mul_pow, Joinring.vecNorm_sq_splitConfig hf v, Joinring.vecNorm_sq_splitConfig hf, Finset.mul_sum]
    refine Finset.sum_le_sum fun w _ => ?_
    simp only [Joinring.siteOp_mulVec_splitConfig hf]
    rw [← mul_pow]
    exact pow_le_pow_left₀ (Joinring.vecNorm_nonneg _) (hA _) 2
  refine (pow_le_pow_iff_left₀ (Joinring.vecNorm_nonneg _) ?_ two_ne_zero).mp hsq
  rcases isEmpty_or_nonempty (V → Fin d) with hE | ⟨⟨σ⟩⟩
  · have : vecNorm v = 0 := by
      have h0 := Joinring.vecNorm_sq_eq_sum v
      rw [Finset.univ_eq_empty, Finset.sum_empty] at h0
      exact pow_eq_zero_iff two_ne_zero |>.mp h0
    rw [this, mul_zero]
  · refine mul_nonneg ?_ (Joinring.vecNorm_nonneg _)
    have h1 : 0 < vecNorm (fun _ : U → Fin d => (1 : ℂ)) := by
      refine lt_of_lt_of_le ?_ (Joinring.norm_apply_le_vecNorm _ (σ ∘ f))
      simp
    have h2 := (Joinring.vecNorm_nonneg _).trans (hA fun _ => 1)
    exact nonneg_of_mul_nonneg_left h2 h1
end

end UniqueGroundState1DSpectralGap
