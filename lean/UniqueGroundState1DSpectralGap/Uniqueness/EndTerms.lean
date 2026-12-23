-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import UniqueGroundState1DSpectralGap.Uniqueness.FirstCopy

@[expose] public section

namespace UniqueGroundState1DSpectralGap

open scoped BigOperators Matrix ComplexOrder

/-! # A unital map in Kraus form cannot lower the energy of a ground state of the line

`Φ X = ∑ (C i)ᴴ X (C i)` with `∑ (C i)ᴴ C i = 1` on a window of `L` sites. The ground condition is linear in the terms of the
Hamiltonian. The terms inside the window are the terms of the ring that do not cross the seam. Only the terms that cross an end of the
window, and the terms of the ring that cross the seam, are left over; they see the window only through its first and last `r` sites. -/

namespace EndTerms

/-- The first `r` and the last `r` sites. -/
def ends (L r : ℕ) : Finset (Fin L) := siteInterval L 0 r ∪ siteInterval L (L - r) L

theorem mem_ends {L r : ℕ} (x : Fin L) : x ∈ ends L r ↔ x.val < r ∨ L - r ≤ x.val := by
  have := x.isLt
  simp only [ends, siteInterval, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
  omega

variable {d : ℕ}

theorem actsOn_siteOp {U : Type*} {L : ℕ} (f : U → Fin L) (A : Matrix (U → Fin d) (U → Fin d) ℂ) (S : Finset (Fin L)) (hf : ∀ u, f u ∈ S) :
    ActsOn S (siteOp f A) := by
  constructor
  · rintro σ τ ⟨x, hx, hne⟩
    refine Joinring.siteOp_neg fun h => hne (h x ?_)
    rintro ⟨u, rfl⟩
    exact hx (hf u)
  · intro σ τ σ' τ' h₁ h₂ h₃
    have hiff : (∀ v, v ∉ Set.range f → σ v = τ v) ↔ ∀ v, v ∉ Set.range f → σ' v = τ' v := by
      refine forall_congr' fun v => forall_congr' fun _ => ?_
      by_cases hv : v ∈ S
      · rw [(h₃ v hv).1, (h₃ v hv).2]
      · exact iff_of_true (h₁ v hv) (h₂ v hv)
    by_cases h : ∀ v, v ∉ Set.range f → σ v = τ v
    · rw [Joinring.siteOp_pos h, Joinring.siteOp_pos (hiff.mp h)]
      have h4 : σ ∘ f = σ' ∘ f := funext fun u => (h₃ _ (hf u)).1
      have h5 : τ ∘ f = τ' ∘ f := funext fun u => (h₃ _ (hf u)).2
      rw [h4, h5]
    · rw [Joinring.siteOp_neg h, Joinring.siteOp_neg fun h' => h (hiff.mpr h')]

theorem opNorm_siteOp_le {U : Type*} [Fintype U] [DecidableEq U] {L : ℕ} {f : U → Fin L} (hf : Function.Injective f)
    {A : Matrix (U → Fin d) (U → Fin d) ℂ} {c : ℝ} (hc : 0 ≤ c) (hA : ∀ u, vecNorm (A *ᵥ u) ≤ c * vecNorm u) : opNorm (siteOp f A) ≤ c :=
  opNorm_le_of_vecNorm hc (vecNorm_siteOp_mulVec_le hf A hA)

theorem vecNorm_mulVec_le_opNorm {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) (v : ι → ℂ) :
    vecNorm (A *ᵥ v) ≤ opNorm A * vecNorm v :=
  (Matrix.toEuclideanLin A).toContinuousLinearMap.le_opNorm (WithLp.toLp 2 v)

theorem entrySum_single {ι : Type*} [Fintype ι] [DecidableEq ι] (u v : ι) : entrySum (Matrix.single u v (1 : ℂ)) = 1 := by
  unfold entrySum
  rw [Finset.sum_eq_single u, Finset.sum_eq_single v]
  · simp
  · intro j _ hj
    simp [Matrix.single_apply, hj.symm]
  · intro h
    exact absurd (Finset.mem_univ _) h
  · intro i _ hi
    refine Finset.sum_eq_zero fun j _ => ?_
    simp [Matrix.single_apply, hi.symm]
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem vecNorm_single_le {ι : Type*} [Fintype ι] [DecidableEq ι] (u v : ι) (w : ι → ℂ) :
    vecNorm (Matrix.single u v (1 : ℂ) *ᵥ w) ≤ 1 * vecNorm w := by
  have := vecNorm_mulVec_le_entrySum (Matrix.single u v (1 : ℂ)) w
  rwa [entrySum_single] at this

/-- A matrix unit on sites is the product of its parts on a set of the sites and on the rest. -/
theorem siteOp_single_split {U : Type*} [Fintype U] [DecidableEq U] {N : ℕ} {f : U → Fin N} (hf : Function.Injective f)
    (S : U → Prop) [DecidablePred S] (u v : U → Fin d) :
    siteOp f (Matrix.single u v (1 : ℂ)) =
      siteOp (fun i : {i // ¬ S i} => f i.1) (Matrix.single (fun i => u i.1) (fun i => v i.1) (1 : ℂ)) *
        siteOp (fun i : {i // S i} => f i.1) (Matrix.single (fun i => u i.1) (fun i => v i.1) (1 : ℂ)) := by
  have hdisj : Disjoint (Set.range fun i : {i // ¬ S i} => f i.1) (Set.range fun i : {i // S i} => f i.1) := by
    rw [Set.disjoint_left]
    rintro _ ⟨i, rfl⟩ ⟨j, hj⟩
    exact i.2 (hf hj ▸ j.2)
  ext σ τ
  rw [Joinring.siteOp_mul_siteOp_apply hdisj]
  have hiff : (∀ x, x ∉ Set.range f → σ x = τ x) ↔
      ∀ x, x ∉ Set.range (fun i : {i // ¬ S i} => f i.1) → x ∉ Set.range (fun i : {i // S i} => f i.1) → σ x = τ x := by
    refine forall_congr' fun x => ⟨fun h h₁ h₂ => h ?_, fun h hx => h ?_ ?_⟩
    · rintro ⟨i, rfl⟩
      by_cases hi : S i
      · exact h₂ ⟨⟨i, hi⟩, rfl⟩
      · exact h₁ ⟨⟨i, hi⟩, rfl⟩
    · rintro ⟨i, rfl⟩
      exact hx ⟨i.1, rfl⟩
    · rintro ⟨i, rfl⟩
      exact hx ⟨i.1, rfl⟩
  by_cases h : ∀ x, x ∉ Set.range f → σ x = τ x
  · rw [Joinring.siteOp_pos h, if_pos (hiff.mp h)]
    have hsplit : ∀ w ρ : U → Fin d, w = ρ ↔ (fun i : {i // ¬ S i} => w i.1) = (fun i => ρ i.1) ∧
        (fun i : {i // S i} => w i.1) = fun i => ρ i.1 := by
      intro w ρ
      constructor
      · rintro rfl
        exact ⟨rfl, rfl⟩
      · rintro ⟨h₁, h₂⟩
        funext i
        by_cases hi : S i
        · exact congrFun h₂ ⟨i, hi⟩
        · exact congrFun h₁ ⟨i, hi⟩
    simp only [Matrix.single_apply]
    rw [mul_ite, mul_one, mul_zero, ← ite_and]
    refine if_congr ?_ rfl rfl
    rw [hsplit u, hsplit v]
    tauto
  · rw [Joinring.siteOp_neg h, if_neg fun h' => h (hiff.mpr h')]

/-! ### The change of an operator under the map -/

variable {ι : Type*} [Fintype ι]

/-- `Φ X - X`. -/
def change {n : ℕ} (C : ι → LocalObs d n) (X : LocalObs d n) : LocalObs d n := ∑ i, (C i)ᴴ * X * C i - X

theorem change_sum {n : ℕ} (C : ι → LocalObs d n) {κ : Type*} (s : Finset κ) (X : κ → LocalObs d n) :
    change C (∑ k ∈ s, X k) = ∑ k ∈ s, change C (X k) := by
  unfold change
  rw [Finset.sum_sub_distrib, Finset.sum_comm]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum, Finset.sum_mul]

theorem change_smul {n : ℕ} (C : ι → LocalObs d n) (c : ℂ) (X : LocalObs d n) : change C (c • X) = c • change C X := by
  unfold change
  rw [smul_sub, Finset.smul_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by rw [Matrix.mul_smul, Matrix.smul_mul]

/-- An operator of a window, seen in the window with `r - 1` more sites on both sides. -/
def pad (r : ℕ) {L : ℕ} (X : LocalObs d L) : LocalObs d ((r - 1) + L + (r - 1)) := embedSubinterval (r - 1) (by omega) X

theorem change_pad (r : ℕ) {L : ℕ} (C : ι → LocalObs d L) (X : LocalObs d L) :
    change (fun i => pad r (C i)) (pad r X) = pad r (change C X) := by
  unfold change pad
  rw [embedSubinterval_sub, embedSubinterval_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by rw [embedSubinterval_mul, embedSubinterval_mul, embedSubinterval_conjTranspose]

theorem opNorm_pad_le (r : ℕ) {L : ℕ} (X : LocalObs d L) : opNorm (pad r X) ≤ opNorm X := by
  unfold pad
  rw [Blocking.embedSubinterval_eq_siteOp]
  refine opNorm_siteOp_le (fun i j h => ?_) (opNorm_nonneg X) (vecNorm_mulVec_le_opNorm X)
  have := congrArg Fin.val h
  simp only at this
  exact Fin.ext (by omega)

theorem densityEval_sum' {n : ℕ} (ρ : LocalObs d n) {κ : Type*} (s : Finset κ) (X : κ → LocalObs d n) :
    densityEval ρ (∑ k ∈ s, X k) = ∑ k ∈ s, densityEval ρ (X k) := by
  simp only [densityEval, Matrix.mul_sum, Matrix.trace_sum]

theorem densityEval_smul' {n : ℕ} (ρ : LocalObs d n) (c : ℂ) (X : LocalObs d n) : densityEval ρ (c • X) = c * densityEval ρ X := by
  simp only [densityEval, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]

/-- A term that crosses an end of the window. -/
theorem crossing_term {r L : ℕ} (C : ι → LocalObs d L) {e₀ : ℝ}
    (he : ∀ h : LocalObs d L, ActsOn (ends L r) h → (∀ u, vecNorm (h *ᵥ u) ≤ 1 * vecNorm u) → opNorm (change C h) ≤ e₀)
    {ρ : LocalObs d ((r - 1) + L + (r - 1))} (hρ : IsDensityMatrix ρ) (p : LocalObs d r) (j : ℕ) (hj : j + r ≤ (r - 1) + L + (r - 1))
    (hcross : j < r - 1 ∨ L ≤ j) :
    ‖densityEval ρ (change (fun i => pad r (C i)) (embedSubinterval j hj p))‖ ≤ entrySum p * e₀ := by
  let f : Fin r → Fin ((r - 1) + L + (r - 1)) := fun i => ⟨j + i.val, by omega⟩
  have hf : Function.Injective f := fun i i' h => Fin.ext (by have := congrArg Fin.val h; simp only [f] at this; omega)
  have hsum : embedSubinterval j hj p = ∑ u, ∑ v, p u v • siteOp f (Matrix.single u v (1 : ℂ)) := by
    rw [Blocking.embedSubinterval_eq_siteOp]
    conv_lhs => rw [Matrix.matrix_eq_sum_single p]
    rw [siteOp_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [siteOp_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← siteOp_smul, Matrix.smul_single, smul_eq_mul, mul_one]
  have hunit : ∀ u v : Fin r → Fin d, ‖densityEval ρ (change (fun i => pad r (C i)) (siteOp f (Matrix.single u v (1 : ℂ))))‖ ≤ e₀ := by
    intro u v
    let S : Fin r → Prop := fun i => r - 1 ≤ j + i.val ∧ j + i.val < r - 1 + L
    let f' : {i // S i} → Fin L := fun i => ⟨j + i.1.val - (r - 1), by have := i.2; simp only [S] at this; omega⟩
    have hf' : Function.Injective f' := fun i i' h => Subtype.ext (Fin.ext (by
      have := congrArg Fin.val h
      have h1 := i.2
      have h2 := i'.2
      simp only [f', S] at this h1 h2
      omega))
    let h : LocalObs d L := siteOp f' (Matrix.single (fun i => u i.1) (fun i => v i.1) (1 : ℂ))
    let O : LocalObs d ((r - 1) + L + (r - 1)) :=
      siteOp (fun i : {i // ¬ S i} => f i.1) (Matrix.single (fun i => u i.1) (fun i => v i.1) (1 : ℂ))
    have hends : ActsOn (ends L r) h := by
      refine actsOn_siteOp f' _ _ fun i => (mem_ends _).mpr ?_
      have h1 := i.2
      have h2 := i.1.isLt
      simp only [f', S] at h1 ⊢
      omega
    have hinj : Function.Injective fun x : Fin L => (⟨(r - 1) + x.val, by omega⟩ : Fin ((r - 1) + L + (r - 1))) := fun x y hxy =>
      Fin.ext (by have := congrArg Fin.val hxy; simp only at this; omega)
    have hsplit : siteOp f (Matrix.single u v (1 : ℂ)) = O * pad r h := by
      rw [siteOp_single_split hf S u v]
      congr 1
      unfold pad
      rw [Blocking.embedSubinterval_eq_siteOp, siteOp_comp _ hinj]
      congr 1
      funext i
      have h1 := i.2
      simp only [S] at h1
      refine Fin.ext ?_
      simp only [f, f', Function.comp_apply]
      omega
    have hcomm : ∀ X : LocalObs d L, O * pad r X = pad r X * O := by
      intro X
      unfold pad
      rw [Blocking.embedSubinterval_eq_siteOp]
      refine siteOp_comm (fun i i' hii => Subtype.ext (hf hii)) hinj ?_ _ _
      rw [Set.disjoint_left]
      rintro _ ⟨i, rfl⟩ ⟨x, hx⟩
      have h1 := congrArg Fin.val hx
      have h2 := i.2
      have h3 := x.isLt
      simp only [f, S] at h1 h2
      omega
    have hchange : change (fun i => pad r (C i)) (O * pad r h) = O * pad r (change C h) := by
      rw [← change_pad]
      unfold change
      rw [Matrix.mul_sub, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      have hstar : (pad r (C i))ᴴ = pad r (C i)ᴴ := by unfold pad; rw [embedSubinterval_conjTranspose]
      rw [hstar, ← Matrix.mul_assoc, ← hcomm, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc]
    rw [hsplit, hchange]
    calc ‖densityEval ρ (O * pad r (change C h))‖ ≤ opNorm (O * pad r (change C h)) := norm_densityEval_le hρ _
      _ ≤ opNorm O * opNorm (pad r (change C h)) := opNorm_mul_le _ _
      _ ≤ 1 * opNorm (change C h) := mul_le_mul
          (opNorm_siteOp_le (fun i i' hii => Subtype.ext (hf hii)) zero_le_one (vecNorm_single_le _ _)) (opNorm_pad_le r _) (opNorm_nonneg _)
          zero_le_one
      _ ≤ e₀ := by
          rw [one_mul]
          exact he h hends fun w => vecNorm_siteOp_mulVec_le hf' _ (vecNorm_single_le _ _) w
  rw [hsum, change_sum, densityEval_sum']
  unfold entrySum
  rw [Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun u _ => ?_)
  rw [change_sum, densityEval_sum', Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun v _ => ?_)
  rw [change_smul, densityEval_smul', norm_mul]
  exact mul_le_mul_of_nonneg_left (hunit u v) (norm_nonneg _)

/-- **The energy of the ring cannot drop by more than the end terms.** -/
theorem ring_energy (spec : SpinChainSpec) (σ : InfiniteLineState spec.d) (hσ : IsGroundState spec σ) (a : ℤ) (L : ℕ) (hL : 0 < L)
    (hrL : 2 * spec.r < L) (C : ι → LocalObs spec.d L) (hunit : ∑ i, (C i)ᴴ * C i = 1) {e₀ : ℝ} (he₀ : 0 ≤ e₀)
    (he : ∀ (h : LocalObs spec.d L) (c : ℝ), 0 ≤ c → ActsOn (ends L spec.r) h → (∀ u, vecNorm (h *ᵥ u) ≤ c * vecNorm u) →
      opNorm (change C h) ≤ e₀ * c) :
    -(3 * (spec.r : ℝ) * (entrySum spec.p * e₀)) ≤
      (densityEval (stateDensityMatrix σ a L) (change C (ringHamiltonian spec L hL (OnSiteSymmetry.one spec)))).re := by
  have hr := spec.hr
  set r := spec.r with hrdef
  set ρ := stateDensityMatrix σ a L with hρdef
  let ρw := stateDensityMatrix σ (a - ((r - 1 : ℕ) : ℤ)) ((r - 1) + L + (r - 1))
  have hρ : IsDensityMatrix ρ := stateDensityMatrix_isDensityMatrix σ a L
  have hρw : IsDensityMatrix ρw := stateDensityMatrix_isDensityMatrix σ _ _
  let S : ℝ := entrySum spec.p * e₀
  have hS : 0 ≤ S := mul_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) he₀
  let gl : ℕ → ℝ := fun j => if h : j + r ≤ (r - 1) + L + (r - 1) then
    (densityEval ρw (change (fun i => pad r (C i)) (embedSubinterval j h spec.p))).re else 0
  let fr : ℕ → ℝ := fun x => if h : x < L then (densityEval ρ (change C (embedOnRing hL ⟨x, h⟩ spec.p))).re else 0
  have hring : (densityEval ρ (change C (ringHamiltonian spec L hL (OnSiteSymmetry.one spec)))).re = ∑ x ∈ Finset.range L, fr x := by
    rw [ringHamiltonian_one_eq_sum, change_sum, densityEval_sum', Complex.re_sum, Finset.sum_range]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [fr]
    rw [dif_pos x.isLt]
  have hground : 0 ≤ ∑ j ∈ Finset.range ((r - 1) + L), gl j := by
    obtain ⟨L', rfl⟩ : ∃ L', L = L' + 1 := ⟨L - 1, by omega⟩
    have hpos : 0 ≤ ∑ i, (localEnergy spec σ a (L' + 1) (C i)).re := Finset.sum_nonneg fun i _ => (hσ a (L' + 1) (C i)).2
    have hham : meetingHam spec (L' + 1) = ∑ j : Fin (L' + r), embedSubinterval j.val (meetingHam_bound spec.hr j) spec.p := rfl
    have hunit' : ∑ i, (pad r (C i))ᴴ * pad r (C i) = 1 := by
      have h1 : ∑ i, (pad r (C i))ᴴ * pad r (C i) = pad r (∑ i, (C i)ᴴ * C i) := by
        unfold pad
        rw [embedSubinterval_sum]
        exact Finset.sum_congr rfl fun i _ => by rw [embedSubinterval_mul, embedSubinterval_conjTranspose]
      rw [h1, hunit]
      unfold pad
      rw [Blocking.embedSubinterval_eq_siteOp, siteOp_one]
    have hlocal : ∀ i, localEnergy spec σ a (L' + 1) (C i) =
        densityEval ρw ((pad r (C i))ᴴ * meetingHam spec (L' + 1) * pad r (C i) - (pad r (C i))ᴴ * pad r (C i) * meetingHam spec (L' + 1)) := by
      intro i
      rw [densityEval_stateDensityMatrix]
      change σ.eval _ _ ((shiftEmbed (spec.r - 1) (L' + 1) (spec.r - 1) (C i))ᴴ * (meetingHam spec (L' + 1) *
        shiftEmbed (spec.r - 1) (L' + 1) (spec.r - 1) (C i) - shiftEmbed (spec.r - 1) (L' + 1) (spec.r - 1) (C i) * meetingHam spec (L' + 1))) = _
      rw [Matrix.mul_sub, ← Matrix.mul_assoc, ← Matrix.mul_assoc, shiftEmbed_eq_embedSubinterval]
      rfl
    have htotal : ∑ i, (localEnergy spec σ a (L' + 1) (C i)).re =
        (densityEval ρw (change (fun i => pad r (C i)) (meetingHam spec (L' + 1)))).re := by
      rw [← Complex.re_sum, Finset.sum_congr rfl fun i _ => hlocal i, ← densityEval_sum', Finset.sum_sub_distrib, ← Finset.sum_mul, hunit',
        Matrix.one_mul]
      rfl
    rw [htotal, hham, change_sum, densityEval_sum', Complex.re_sum] at hpos
    have hsize : (r - 1) + (L' + 1) = L' + r := by omega
    rw [hsize, Finset.sum_range]
    refine hpos.trans_eq (Finset.sum_congr rfl fun j _ => ?_)
    simp only [gl]
    rw [dif_pos (meetingHam_bound spec.hr j)]
  have hinterior : ∀ x, x + r ≤ L → gl ((r - 1) + x) = fr x := by
    intro x hx
    simp only [gl, fr]
    rw [dif_pos (by omega : (r - 1) + x + r ≤ (r - 1) + L + (r - 1)), dif_pos (by omega : x < L)]
    have h1 : embedSubinterval ((r - 1) + x) (by omega : (r - 1) + x + r ≤ (r - 1) + L + (r - 1)) spec.p =
        pad r (embedSubinterval x hx spec.p) := by
      unfold pad
      rw [embedSubinterval_comp]
    have h2 : embedOnRing hL ⟨x, by omega⟩ spec.p = embedSubinterval x hx spec.p := by
      rw [Blocking.embedOnRing_eq_siteOp, Blocking.embedSubinterval_eq_siteOp]
      congr 1
      funext i
      exact Fin.ext (Nat.mod_eq_of_lt (by have := i.isLt; simp only; omega))
    rw [h1, h2, change_pad, densityEval_stateDensityMatrix, densityEval_stateDensityMatrix]
    congr 1
    exact Joinoperator.eval_embedSubinterval σ _ _ _ _ (by ring) _
  have hcrossing : ∀ j, j < r - 1 ∨ L ≤ j → |gl j| ≤ S := by
    intro j hj
    simp only [gl]
    by_cases h : j + r ≤ (r - 1) + L + (r - 1)
    · rw [dif_pos h]
      refine (Complex.abs_re_le_norm _).trans (crossing_term C (fun h' hends hvec => ?_) hρw spec.p j h hj)
      simpa using he h' 1 zero_le_one hends hvec
    · rw [dif_neg h, abs_zero]
      exact hS
  have hseam : ∀ x, L < x + r → |fr x| ≤ S := by
    intro x hx
    simp only [fr]
    by_cases h : x < L
    · rw [dif_pos h]
      refine (Complex.abs_re_le_norm _).trans ((norm_densityEval_le hρ _).trans ?_)
      refine (he _ (entrySum spec.p) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) ?_ ?_).trans_eq (mul_comm _ _)
      · rw [Blocking.embedOnRing_eq_siteOp]
        refine actsOn_siteOp _ _ _ fun i => (mem_ends _).mpr ?_
        have hi := i.isLt
        simp only [ringSite]
        by_cases hwrap : x + i.val < L
        · rw [Nat.mod_eq_of_lt hwrap]
          omega
        · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
          omega
      · rw [Blocking.embedOnRing_eq_siteOp]
        exact vecNorm_siteOp_mulVec_le (Blocking.ringSite_injective hL (by omega) _) _ (vecNorm_mulVec_le_entrySum _)
    · rw [dif_neg h, abs_zero]
      exact hS
  have hpoint : ∀ x ∈ Finset.range L, gl ((r - 1) + x) ≤ fr x + if L < x + r then 2 * S else 0 := by
    intro x _
    by_cases hx : L < x + r
    · rw [if_pos hx]
      have h1 := (abs_le.mp (hcrossing ((r - 1) + x) (Or.inr (by omega)))).2
      have h2 := (abs_le.mp (hseam x hx)).1
      linarith
    · rw [if_neg hx, add_zero, hinterior x (by omega)]
  have hcount : ∑ x ∈ Finset.range L, (if L < x + r then 2 * S else 0) ≤ (r : ℝ) * (2 * S) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (by linarith)
    have hsub : (Finset.range L).filter (fun x => L < x + r) ⊆ Finset.Ico (L - r) L := by
      intro x hx
      rw [Finset.mem_filter, Finset.mem_range] at hx
      rw [Finset.mem_Ico]
      omega
    have hcard := Finset.card_le_card hsub
    rw [Nat.card_Ico] at hcard
    exact_mod_cast hcard.trans (by omega : L - (L - r) ≤ r)
  have hfirst : ∑ j ∈ Finset.range (r - 1), gl j ≤ (r : ℝ) * S := by
    have h1 : ∑ j ∈ Finset.range (r - 1), gl j ≤ ∑ _j ∈ Finset.range (r - 1), S :=
      Finset.sum_le_sum fun j hj => (abs_le.mp (hcrossing j (Or.inl (Finset.mem_range.mp hj)))).2
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h1
    have h2 : ((r - 1 : ℕ) : ℝ) ≤ r := by exact_mod_cast Nat.sub_le r 1
    exact h1.trans (mul_le_mul_of_nonneg_right h2 hS)
  rw [hring]
  rw [Finset.sum_range_add] at hground
  have hsum := Finset.sum_le_sum hpoint
  rw [Finset.sum_add_distrib] at hsum
  change -(3 * (r : ℝ) * S) ≤ _
  linarith

end EndTerms

end UniqueGroundState1DSpectralGap
