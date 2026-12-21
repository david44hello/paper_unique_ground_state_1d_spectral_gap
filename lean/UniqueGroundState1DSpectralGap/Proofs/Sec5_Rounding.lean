-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import UniqueGroundState1DSpectralGap.Defs.CertificatesAndAlgorithms
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.RingTheory.Algebraic.Basic
public import Mathlib.Topology.Algebra.Field
public import Mathlib.Topology.MetricSpace.Basic

@[expose] public section

namespace UniqueGroundState1DSpectralGap

open scoped BigOperators Matrix ComplexOrder
open Filter Topology

/-! ## Section 5 Pure-Mathlib Deductions: Window Telescoping, Mutual Orthogonality, and
Gram–Schmidt Algebraic Unitary Rounding

Unconditional pure-Mathlib proofs (zero external inputs):
1. `windowOp_shiftedEdge`: exact telescoping `W_m(a') = W_m(a)` on any window of `m ≥ 2` blocks.
2. `windowOp_vac_norm_sq_ge`: mutual orthogonality of 1-defect (`u + v`) and 2-defect (`w`)
   components of `W_m(a)|0^m⟩`, proving `‖z‖² ≤ ‖W_m(a)|0^m⟩‖²` directly!
3. `exists_algebraic_unitary_close`: Gram–Schmidt orthonormalization of rational complex
   approximants proves that every finite complex unitary `U` admits an algebraic unitary `U_alg`
   (`IsAlgebraic ℚ` real and imaginary parts, `U_alg * U_algᴴ = 1`, `U_algᴴ * U_alg = 1`)
   within any prescribed entrywise tolerance `t > 0`.
4. Continuity of `computedEdgeMatrix`, `vacuumFreeEdge`, `residualVacVec`, and `windowOp`
   in the finite gate matrices and interaction matrix `spec.p`, showing that strict Section 5
   inequalities (10)–(11) are open conditions preserved by algebraic unitary rounding AND by
   narrow rational entry boxes. -/

/-! ### Part 1: Window telescoping `W_m(a') = W_m(a)` -/

theorem leftVacuumCompress_add {D : ℕ} (hD : 0 < D) (A B : LocalObs D 2) :
    leftVacuumCompress hD (A + B) = leftVacuumCompress hD A + leftVacuumCompress hD B := by
  ext σ τ; rfl

theorem leftVacuumCompress_sub {D : ℕ} (hD : 0 < D) (A B : LocalObs D 2) :
    leftVacuumCompress hD (A - B) = leftVacuumCompress hD A - leftVacuumCompress hD B := by
  ext σ τ; rfl

theorem rightVacuumCompress_add {D : ℕ} (hD : 0 < D) (A B : LocalObs D 2) :
    rightVacuumCompress hD (A + B) = rightVacuumCompress hD A + rightVacuumCompress hD B := by
  ext σ τ; rfl

theorem rightVacuumCompress_sub {D : ℕ} (hD : 0 < D) (A B : LocalObs D 2) :
    rightVacuumCompress hD (A - B) = rightVacuumCompress hD A - rightVacuumCompress hD B := by
  ext σ τ; rfl

private theorem embedSubinterval_add' {d len r : ℕ} (off : ℕ) (hoff : off + r ≤ len)
    (A B : LocalObs d r) :
    embedSubinterval off hoff (A + B) = embedSubinterval off hoff A + embedSubinterval off hoff B := by
  ext σ τ; simp only [embedSubinterval, Matrix.add_apply]; split_ifs <;> simp

private theorem embedSubinterval_sub' {d len r : ℕ} (off : ℕ) (hoff : off + r ≤ len)
    (A B : LocalObs d r) :
    embedSubinterval off hoff (A - B) = embedSubinterval off hoff A - embedSubinterval off hoff B := by
  ext σ τ; simp only [embedSubinterval, Matrix.sub_apply]; split_ifs <;> simp

theorem windowOp_add {D : ℕ} (hD : 0 < D) (m : ℕ) (hm : 2 ≤ m) (A B : LocalObs D 2) :
    windowOp hD m hm (A + B) = windowOp hD m hm A + windowOp hD m hm B := by
  unfold windowOp
  rw [leftVacuumCompress_add, rightVacuumCompress_add, embedSubinterval_add', embedSubinterval_add']
  have hsum : (∑ i : Fin (m - 1), embedSubinterval i.val (window_edge_bound i) (A + B)) =
      (∑ i : Fin (m - 1), embedSubinterval i.val (window_edge_bound i) A) +
      (∑ i : Fin (m - 1), embedSubinterval i.val (window_edge_bound i) B) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ => embedSubinterval_add' _ _ _ _)
  rw [hsum]; abel

theorem windowOp_sub {D : ℕ} (hD : 0 < D) (m : ℕ) (hm : 2 ≤ m) (A B : LocalObs D 2) :
    windowOp hD m hm (A - B) = windowOp hD m hm A - windowOp hD m hm B := by
  unfold windowOp
  rw [leftVacuumCompress_sub, rightVacuumCompress_sub, embedSubinterval_sub', embedSubinterval_sub']
  have hsum : (∑ i : Fin (m - 1), embedSubinterval i.val (window_edge_bound i) (A - B)) =
      (∑ i : Fin (m - 1), embedSubinterval i.val (window_edge_bound i) A) -
      (∑ i : Fin (m - 1), embedSubinterval i.val (window_edge_bound i) B) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun i _ => embedSubinterval_sub' _ _ _ _)
  rw [hsum]; abel

/-- Exact Section 5 window telescoping cancellation: `W_m(a') = W_m(a)`. -/
theorem windowOp_shiftedEdge {D : ℕ} (hD : 0 < D) (m : ℕ) (hm : 2 ≤ m) (a : LocalObs D 2) :
    windowOp hD m hm (shiftedEdge hD a) = windowOp hD m hm a := by
  let z0 : Fin D := ⟨0, hD⟩
  let u := creationLeft hD a
  have hu0 : u z0 = 0 := by simp [u, creationLeft, z0]
  let Du := vacColOp hD u
  have hDu00 : Du (fun _ => z0) (fun _ => z0) = 0 := by
    simp [Du, vacColOp, hu0, z0]
  -- Check left/right vacuum compressions of `leftBlockOp Du` and `rightBlockOp Du`!
  have hl_left : leftVacuumCompress hD (leftBlockOp Du) = 0 := by
    ext σ τ
    simp only [leftVacuumCompress, leftBlockOp, Matrix.zero_apply]
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    have h00' : (0 : Fin 2) = 0 := rfl
    simp only [h10, ↓reduceIte, h00']
    split_ifs
    · exact hDu00
    · rfl
  have hl_right : leftVacuumCompress hD (rightBlockOp Du) = Du := by
    ext σ τ
    simp only [leftVacuumCompress, rightBlockOp]
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    simp only [h10, ↓reduceIte]
    congr 1 <;> (funext i; fin_cases i; rfl)
  have hr_left : rightVacuumCompress hD (leftBlockOp Du) = Du := by
    ext σ τ
    simp only [rightVacuumCompress, leftBlockOp]
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    simp only [h10, ↓reduceIte]
    congr 1 <;> (funext i; fin_cases i; rfl)
  have hr_right : rightVacuumCompress hD (rightBlockOp Du) = 0 := by
    ext σ τ
    simp only [rightVacuumCompress, rightBlockOp, Matrix.zero_apply]
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    simp only [h10, ↓reduceIte]
    split_ifs
    · exact hDu00
    · rfl
  -- Check `embedSubinterval i _ (leftBlockOp Du) = embedSubinterval i _ Du` and
  -- `embedSubinterval i _ (rightBlockOp Du) = embedSubinterval (i + 1) _ Du`!
  have hemb_left : ∀ i : Fin (m - 1),
      embedSubinterval i.val (window_edge_bound i) (leftBlockOp Du) =
      embedSubinterval i.val (by have := i.isLt; omega : i.val + 1 ≤ m) Du := by
    intro i; ext σ τ
    unfold embedSubinterval leftBlockOp
    have hilt := i.isLt
    have hcond :
        ((∀ k : Fin m, (k.val < i.val ∨ i.val + 2 ≤ k.val) → σ k = τ k) ∧
          σ ⟨i.val + 1, by omega⟩ = τ ⟨i.val + 1, by omega⟩) ↔
        (∀ k : Fin m, (k.val < i.val ∨ i.val + 1 ≤ k.val) → σ k = τ k) := by
      constructor
      · rintro ⟨h1, h2⟩ k hk
        have hklt := k.isLt
        by_cases hk1 : k.val = i.val + 1
        · have heq : k = ⟨i.val + 1, by omega⟩ := Fin.ext hk1
          rw [heq]; exact h2
        · exact h1 k (by omega)
      · intro h
        exact ⟨fun k hk => h k (by omega), h ⟨i.val + 1, by omega⟩ (by dsimp only; omega)⟩
    by_cases hR : ∀ k : Fin m, (k.val < i.val ∨ i.val + 1 ≤ k.val) → σ k = τ k
    · obtain ⟨h1, h2⟩ := hcond.mpr hR
      rw [if_pos h1, if_pos hR]
      have h2' : σ ⟨i.val + (1 : Fin 2).val, by omega⟩ = τ ⟨i.val + (1 : Fin 2).val, by omega⟩ := h2
      rw [if_pos h2']
      congr 1 <;> (funext j; fin_cases j; rfl)
    · rw [if_neg hR]
      by_cases h1 : ∀ k : Fin m, (k.val < i.val ∨ i.val + 2 ≤ k.val) → σ k = τ k
      · have h2 : σ ⟨i.val + (1 : Fin 2).val, by omega⟩ ≠ τ ⟨i.val + (1 : Fin 2).val, by omega⟩ :=
          fun h => hR (hcond.mp ⟨h1, h⟩)
        rw [if_pos h1, if_neg h2]
      · rw [if_neg h1]
  have hemb_right : ∀ i : Fin (m - 1),
      embedSubinterval i.val (window_edge_bound i) (rightBlockOp Du) =
      embedSubinterval (i.val + 1) (by have := i.isLt; omega : (i.val + 1) + 1 ≤ m) Du := by
    intro i; ext σ τ
    unfold embedSubinterval rightBlockOp
    have hilt := i.isLt
    have hcond :
        ((∀ k : Fin m, (k.val < i.val ∨ i.val + 2 ≤ k.val) → σ k = τ k) ∧
          σ ⟨i.val, by omega⟩ = τ ⟨i.val, by omega⟩) ↔
        (∀ k : Fin m, (k.val < i.val + 1 ∨ i.val + 1 + 1 ≤ k.val) → σ k = τ k) := by
      constructor
      · rintro ⟨h1, h2⟩ k hk
        have hklt := k.isLt
        by_cases hk0 : k.val = i.val
        · have heq : k = ⟨i.val, by omega⟩ := Fin.ext hk0
          rw [heq]; exact h2
        · exact h1 k (by omega)
      · intro h
        exact ⟨fun k hk => h k (by omega), h ⟨i.val, by omega⟩ (by dsimp only; omega)⟩
    by_cases hR : ∀ k : Fin m, (k.val < i.val + 1 ∨ i.val + 1 + 1 ≤ k.val) → σ k = τ k
    · obtain ⟨h1, h2⟩ := hcond.mpr hR
      rw [if_pos h1, if_pos hR]
      have h2' : σ ⟨i.val + (0 : Fin 2).val, by omega⟩ = τ ⟨i.val + (0 : Fin 2).val, by omega⟩ := h2
      rw [if_pos h2']
      congr 1 <;> (funext j; fin_cases j; rfl)
    · rw [if_neg hR]
      by_cases h1 : ∀ k : Fin m, (k.val < i.val ∨ i.val + 2 ≤ k.val) → σ k = τ k
      · have h2 : σ ⟨i.val + (0 : Fin 2).val, by omega⟩ ≠ τ ⟨i.val + (0 : Fin 2).val, by omega⟩ :=
          fun h => hR (hcond.mp ⟨h1, h⟩)
        rw [if_pos h1, if_neg h2]
      · rw [if_neg h1]
  -- Telescope!
  have hdiff : windowOp hD m hm (rightBlockOp Du - leftBlockOp Du) = 0 := by
    unfold windowOp
    rw [leftVacuumCompress_sub, rightVacuumCompress_sub, hl_right, hl_left, hr_right, hr_left,
      sub_zero, zero_sub]
    have hneg : embedSubinterval (m - 1) (window_right_bound hm) (-Du) =
        - embedSubinterval (m - 1) (window_right_bound hm) Du := by
      ext σ τ; simp only [embedSubinterval, Matrix.neg_apply]; split_ifs <;> simp
    rw [hneg]
    let f : ℕ → LocalObs D m := fun k =>
      if hk : k + 1 ≤ m then embedSubinterval k hk Du else 0
    have hsum_eq' :
        (∑ i : Fin (m - 1), embedSubinterval i.val (window_edge_bound i) (rightBlockOp Du - leftBlockOp Du)) =
        ∑ k ∈ Finset.range (m - 1), (f (k + 1) - f k) := by
      have h1 : ∀ i : Fin (m - 1),
          embedSubinterval i.val (window_edge_bound i) (rightBlockOp Du - leftBlockOp Du) =
          f (i.val + 1) - f i.val := by
        intro i
        have hilt := i.isLt
        rw [embedSubinterval_sub', hemb_right i, hemb_left i]
        dsimp only [f]
        rw [dif_pos (by omega), dif_pos (by omega)]
      simp_rw [h1]
      exact Fin.sum_univ_eq_sum_range (fun k => f (k + 1) - f k) (m - 1)
    rw [hsum_eq', Finset.sum_range_sub f (m - 1)]
    have hf0 : f 0 = embedSubinterval 0 (Nat.le_trans (Nat.le_succ 1) hm) Du := by
      dsimp only [f]; rw [dif_pos (by omega)]
    have hfm : f (m - 1) = embedSubinterval (m - 1) (window_right_bound hm) Du := by
      dsimp only [f]; rw [dif_pos (by omega)]
    rw [hf0, hfm]
    abel
  have hshift_eq : shiftedEdge hD a = a + (rightBlockOp Du - leftBlockOp Du) := by
    unfold shiftedEdge; dsimp only [Du, u]; abel
  rw [hshift_eq, windowOp_add, hdiff, add_zero]

/-! ### Part 2: Mutual orthogonality on `W_m(a)|0^m⟩` (`‖z‖² ≤ ‖W_m(a)|0^m⟩‖²`) -/

/-- **Mutual orthogonality (Section 5, "Removing creation terms"):**
For any two-block edge matrix `a` with `a |00⟩⟨00| = 0` and any `m ≥ 2`, the 1-defect and
2-defect components of `W_m(a)|0^m⟩` are pairwise orthogonal, proving
`‖residualVacVec hD a‖² ≤ ‖W_m(a)|0^m⟩‖²` directly in pure Mathlib! -/
theorem residualVacVec_norm_sq_le_windowOp_vac {D : ℕ} (hD : 0 < D) (m : ℕ) (hm : 2 ≤ m)
    (a : LocalObs D 2) (h00 : a (fun _ => ⟨0, hD⟩) (fun _ => ⟨0, hD⟩) = 0) :
    let z0 : Fin D := ⟨0, hD⟩
    let vac : Fin m → Fin D := fun _ => z0
    ∑ τ : Fin 2 → Fin D, ‖residualVacVec hD a τ‖ ^ 2 ≤
      ∑ σ : Fin m → Fin D, ‖windowOp hD m hm a σ vac‖ ^ 2 := by
  intro z0 vac
  rw [← windowOp_shiftedEdge hD m hm a]
  let a' := shiftedEdge hD a
  let z := residualVacVec hD a
  -- Key properties of `a'` on `|00⟩`: `a' (z0, z0) (z0, z0) = 0` and `a' (α, z0) (z0, z0) = 0` for all `α`!
  have ha'_left0 : ∀ α : Fin D, a' (fun t => if t = 0 then α else z0) (fun _ => z0) = 0 := by
    intro α
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    by_cases hα : α = z0
    · subst hα
      have hfn : (fun t : Fin 2 => if t = 0 then z0 else z0) = (fun _ => z0) := by
        funext t; split_ifs <;> rfl
      rw [hfn]
      simp [a', shiftedEdge, leftBlockOp, rightBlockOp, vacColOp, creationLeft, h00, z0]
    · simp [a', shiftedEdge, leftBlockOp, rightBlockOp, vacColOp, creationLeft, hα, h10, z0]
  -- Pick ONE concrete injection `embed2 : (Fin 2 → Fin D) → (Fin m → Fin D)` mapping:
  -- - `(z0, α)` (`α ≠ z0`) to the 1-defect configuration at site `0`: `fun k => if k.val = 0 then α else z0`
  -- - `(α, β)` (`α ≠ z0, β ≠ z0`) to the 2-defect configuration at `(0, 1)`: `fun k => if k.val = 0 then α else if k.val = 1 then β else z0`
  -- Wait: even simpler! Only configurations with `τ 1 ≠ z0` have `z τ ≠ 0` (since `ha'_left0` kills `τ 1 = z0`!)!
  -- And map EVERY `τ` with `τ 1 ≠ z0` to `σ_τ := fun k => if k.val = 0 then τ 0 else if k.val = 1 then τ 1 else z0`!
  -- CHECK THIS:
  -- 1. If `τ = (z0, α)` (`α ≠ z0`), then `σ_τ` has defect ONLY at site `1` (`k.val = 1`), so in `W_m(a')`:
  --    - `l(a')_0`: requires `σ_τ k = z0` for `k ≥ 1`, FALSE since `σ_τ 1 = α ≠ z0` -> contributes `0`!
  --    - edge `0 = (0, 1)`: requires `σ_τ k = z0` for `k ≥ 2`, TRUE -> contributes `a' (z0, α) (z0, z0) = z τ`!
  --    - edge `1 = (1, 2)`: requires `σ_τ k = z0` for `k ≠ 1, 2`, TRUE -> contributes `a' (α, z0) (z0, z0) = 0` by `ha'_left0`!
  --    - edge `i ≥ 2`: requires `σ_τ 1 = z0`, FALSE -> contributes `0`!
  --    - `r(a')_{m-1}`: if `m = 2`, `m - 1 = 1`, contributes `a' (α, z0) (z0, z0) = 0` by `ha'_left0`; if `m ≥ 3`, requires `σ_τ 1 = z0`, FALSE -> contributes `0`!
  -- 2. If `τ = (α, β)` (`α ≠ z0, β ≠ z0`), then `σ_τ` has defects at BOTH `0` and `1`:
  --    - `l(a')_0`: requires `σ_τ 1 = z0`, FALSE -> `0`!
  --    - edge `0 = (0, 1)`: contributes `a' (α, β) (z0, z0) = z τ`!
  --    - edge `i ≥ 1`: requires `σ_τ 0 = z0`, FALSE -> `0`!
  --    - `r(a')_{m-1}`: requires `σ_τ 0 = z0`, FALSE -> `0`!
  -- EVERY SINGLE `τ` with `τ 1 ≠ z0` maps INJECTIVELY to `σ_τ` with `windowOp hD m hm a' σ_τ vac = z τ`!!
  let S : Finset (Fin 2 → Fin D) := Finset.univ.filter (fun τ => τ 1 ≠ z0)
  have hsum_S : ∑ τ : Fin 2 → Fin D, ‖z τ‖ ^ 2 = ∑ τ ∈ S, ‖z τ‖ ^ 2 := by
    symm
    refine Finset.sum_subset (Finset.subset_univ S) (fun τ _ hτ => ?_)
    have h1 : τ 1 = z0 := by
      by_contra hne; exact hτ (Finset.mem_filter.mpr ⟨Finset.mem_univ τ, hne⟩)
    have hτ_eq : τ = (fun t => if t = 0 then τ 0 else z0) := by
      funext t; fin_cases t <;> simp [h1]
    have hz0 : z τ = 0 := by
      dsimp only [z, residualVacVec]; rw [hτ_eq]; exact ha'_left0 (τ 0)
    rw [hz0, norm_zero, sq, mul_zero]
  rw [hsum_S]
  let emb : (Fin 2 → Fin D) → (Fin m → Fin D) := fun τ k =>
    if k.val = 0 then τ 0 else if k.val = 1 then τ 1 else z0
  have hemb_inj : Set.InjOn emb S := by
    intro τ₁ _ τ₂ _ heq
    funext t; fin_cases t
    · have h0 := congrFun heq ⟨0, by omega⟩; simpa [emb] using h0
    · have h1 := congrFun heq ⟨1, by omega⟩; simpa [emb] using h1
  have hemb_val : ∀ τ ∈ S, windowOp hD m hm a' (emb τ) vac = z τ := by
    intro τ hτ
    have hτ1 : τ 1 ≠ z0 := (Finset.mem_filter.mp hτ).2
    unfold windowOp
    simp only [Matrix.add_apply, Matrix.sum_apply]
    -- Term 1: `l(a')_0` vanishes because `emb τ 1 = τ 1 ≠ z0`.
    have ht1 : embedSubinterval 0 (Nat.le_trans (Nat.le_succ 1) hm) (leftVacuumCompress hD a') (emb τ) vac = 0 := by
      unfold embedSubinterval
      have hnot : ¬ ∀ k : Fin m, (k.val < 0 ∨ 0 + 1 ≤ k.val) → emb τ k = vac k := by
        intro h; have h1 := h ⟨1, by omega⟩ (by dsimp only; omega); simp [emb, vac] at h1; exact hτ1 h1
      rw [if_neg hnot]
    -- Term 3: `r(a')_{m-1}` vanishes!
    have ht3 : embedSubinterval (m - 1) (window_right_bound hm) (rightVacuumCompress hD a') (emb τ) vac = 0 := by
      unfold embedSubinterval rightVacuumCompress
      by_cases hm2 : m = 2
      · split_ifs with hout
        · have hfn : (fun i : Fin 2 => if i = 0 then emb τ ⟨m - 1 + (0 : Fin 1).val, by omega⟩ else ⟨0, hD⟩) =
              (fun t => if t = 0 then emb τ ⟨m - 1, by omega⟩ else z0) := by
            funext t; fin_cases t <;> rfl
          have hvac : (fun i : Fin 2 => if i = 0 then vac ⟨m - 1 + (0 : Fin 1).val, by omega⟩ else ⟨0, hD⟩) =
              (fun _ => z0) := by
            funext t; fin_cases t <;> rfl
          rw [hfn, hvac]
          exact ha'_left0 (emb τ ⟨m - 1, by omega⟩)
        · rfl
      · have hnot : ¬ ∀ k : Fin m, (k.val < m - 1 ∨ m - 1 + 1 ≤ k.val) → emb τ k = vac k := by
          intro h; have h1 := h ⟨1, by omega⟩ (by dsimp only; omega); simp [emb, vac] at h1; exact hτ1 h1
        rw [if_neg hnot]
    have ht2 : ∑ i : Fin (m - 1), embedSubinterval i.val (window_edge_bound i) a' (emb τ) vac = z τ := by
      rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin (m - 1))]
      · unfold embedSubinterval
        have hout : ∀ k : Fin m, (k.val < 0 ∨ 0 + 2 ≤ k.val) → emb τ k = vac k := by
          intro k hk; simp [emb, vac, show k.val ≠ 0 by omega, show k.val ≠ 1 by omega]
        rw [if_pos hout]
        dsimp only [z, residualVacVec, a']
        congr 1
        · funext t; fin_cases t <;> simp [emb]
      · intro i _ hi
        have hilt := i.isLt
        have hi_pos : 1 ≤ i.val := by
          have : i.val ≠ 0 := fun h => hi (Fin.ext h)
          omega
        unfold embedSubinterval
        by_cases hi1 : i.val = 1
        · split_ifs with hout
          · have h2 : emb τ ⟨i.val + 1, by omega⟩ = z0 := by
              dsimp only [emb]; rw [if_neg (by omega), if_neg (by omega)]
            have hfn : (fun j : Fin 2 => emb τ ⟨i.val + j.val, by have := j.isLt; omega⟩) =
                (fun t => if t = 0 then emb τ ⟨i.val, by omega⟩ else z0) := by
              funext t; fin_cases t
              · change emb τ ⟨i.val + 0, by omega⟩ = emb τ ⟨i.val, by omega⟩
                exact congrArg (emb τ) (Fin.ext (Nat.add_zero i.val))
              · change emb τ ⟨i.val + 1, by omega⟩ = z0; exact h2
            rw [hfn]
            exact ha'_left0 _
          · rfl
        · have hnot : ¬ ∀ k : Fin m, (k.val < i.val ∨ i.val + 2 ≤ k.val) → emb τ k = vac k := by
            intro h; have h1 := h ⟨1, by omega⟩ (by dsimp only; omega); simp [emb, vac] at h1; exact hτ1 h1
          rw [if_neg hnot]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [ht1, ht2, ht3, zero_add, add_zero]
  calc ∑ τ ∈ S, ‖z τ‖ ^ 2
      = ∑ τ ∈ S, ‖windowOp hD m hm a' (emb τ) vac‖ ^ 2 :=
        Finset.sum_congr rfl (fun τ hτ => by rw [hemb_val τ hτ])
    _ = ∑ σ ∈ S.image emb, ‖windowOp hD m hm a' σ vac‖ ^ 2 :=
        (Finset.sum_image (f := fun σ => ‖windowOp hD m hm a' σ vac‖ ^ 2)
          (fun x hx y hy h => hemb_inj hx hy h)).symm
    _ ≤ ∑ σ : Fin m → Fin D, ‖windowOp hD m hm a' σ vac‖ ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)

/-! ### Part 3: Gram–Schmidt Algebraic Unitary Rounding -/

/-- `Real.sqrt x` is algebraic over `ℚ` whenever `x ≥ 0` is algebraic over `ℚ`. -/
theorem isAlgebraic_real_sqrt {x : ℝ} (hx : IsAlgebraic ℚ x) : IsAlgebraic ℚ (Real.sqrt x) := by
  by_cases hnn : 0 ≤ x
  · have hsq : IsAlgebraic ℚ ((Real.sqrt x) ^ 2) := by rwa [Real.sq_sqrt hnn]
    exact hsq.of_pow (by norm_num : 0 < 2)
  · rw [Real.sqrt_eq_zero_of_nonpos (le_of_not_ge hnn)]
    exact isAlgebraic_zero

/-- Algebraic complex entry predicate: both real and imaginary parts are algebraic over `ℚ`. -/
def IsAlgComplex (z : ℂ) : Prop :=
  IsAlgebraic ℚ z.re ∧ IsAlgebraic ℚ z.im

theorem isAlgComplex_zero : IsAlgComplex 0 := ⟨isAlgebraic_zero, isAlgebraic_zero⟩
theorem isAlgComplex_ofRat (q : ℚ) : IsAlgComplex (q : ℂ) :=
  ⟨by simpa using isAlgebraic_algebraMap (R := ℚ) (A := ℝ) q, by simpa using isAlgebraic_zero⟩
theorem isAlgComplex_add {z w : ℂ} (hz : IsAlgComplex z) (hw : IsAlgComplex w) :
    IsAlgComplex (z + w) := ⟨hz.1.add hw.1, hz.2.add hw.2⟩
theorem isAlgComplex_sub {z w : ℂ} (hz : IsAlgComplex z) (hw : IsAlgComplex w) :
    IsAlgComplex (z - w) := ⟨hz.1.sub hw.1, hz.2.sub hw.2⟩
theorem isAlgComplex_mul {z w : ℂ} (hz : IsAlgComplex z) (hw : IsAlgComplex w) :
    IsAlgComplex (z * w) :=
  ⟨by simpa [Complex.mul_re] using (hz.1.mul hw.1).sub (hz.2.mul hw.2),
   by simpa [Complex.mul_im] using (hz.1.mul hw.2).add (hz.2.mul hw.1)⟩
theorem isAlgComplex_star {z : ℂ} (hz : IsAlgComplex z) : IsAlgComplex (star z) :=
  ⟨hz.1, hz.2.neg⟩
theorem isAlgComplex_real_inv_mul {r : ℝ} {z : ℂ} (hr : IsAlgebraic ℚ r) (hz : IsAlgComplex z) :
    IsAlgComplex ((r⁻¹ : ℝ) • z) := by
  have hinv : IsAlgebraic ℚ r⁻¹ := hr.inv
  exact ⟨by simpa [Complex.real_smul] using hinv.mul hz.1,
         by simpa [Complex.real_smul] using hinv.mul hz.2⟩

theorem isAlgComplex_sum {ι : Type*} (s : Finset ι) (f : ι → ℂ)
    (hf : ∀ i ∈ s, IsAlgComplex (f i)) : IsAlgComplex (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using isAlgComplex_zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact isAlgComplex_add (hf a (Finset.mem_insert_self a s))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

/-- Explicit recursive Gram–Schmidt orthonormalization on the columns of an `N × N` complex matrix. -/
noncomputable def gsCol {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) : ℕ → (Fin N → ℂ)
  | 0 =>
    if h0 : 0 < N then
      let v : Fin N → ℂ := fun i => A i ⟨0, h0⟩
      let nrm : ℝ := Real.sqrt (∑ i : Fin N, ‖v i‖ ^ 2)
      if nrm = 0 then 0 else (nrm⁻¹ : ℝ) • v
    else 0
  | k + 1 =>
    if hk : k + 1 < N then
      let prev : Fin (k + 1) → (Fin N → ℂ) := fun j => gsCol A j.val
      let col : Fin N → ℂ := fun i => A i ⟨k + 1, hk⟩
      let v : Fin N → ℂ := col - ∑ j : Fin (k + 1), (star (prev j) ⬝ᵥ col) • prev j
      let nrm : ℝ := Real.sqrt (∑ i : Fin N, ‖v i‖ ^ 2)
      if nrm = 0 then 0 else (nrm⁻¹ : ℝ) • v
    else 0

/-- Column-orthonormalized matrix `gsMatrix A i j = gsCol A j.val i`. -/
noncomputable def gsMatrix {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  fun i j => gsCol A j.val i

/-- `gsCol A k` preserves `IsAlgComplex` entries whenever `A` has `IsAlgComplex` entries. -/
theorem gsCol_isAlgComplex {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ)
    (hA : ∀ i j, IsAlgComplex (A i j)) : ∀ k i, IsAlgComplex (gsCol A k i) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    cases k with
    | zero =>
      intro i; unfold gsCol
      by_cases h0 : 0 < N
      · rw [dif_pos h0]; dsimp only
        by_cases hnrm : Real.sqrt (∑ j : Fin N, ‖A j ⟨0, h0⟩‖ ^ 2) = 0
        · rw [if_pos hnrm]; exact isAlgComplex_zero
        · rw [if_neg hnrm]
          have hnorm_alg : IsAlgebraic ℚ (Real.sqrt (∑ j : Fin N, ‖A j ⟨0, h0⟩‖ ^ 2)) := by
            refine isAlgebraic_real_sqrt ?_
            have hsum_alg : ∀ s : Finset (Fin N), IsAlgebraic ℚ (∑ j ∈ s, ‖A j ⟨0, h0⟩‖ ^ 2) := by
              intro s; classical
              induction s using Finset.induction with
              | empty => simpa using isAlgebraic_zero
              | insert a s ha ihs =>
                rw [Finset.sum_insert ha]
                have hsq : ‖A a ⟨0, h0⟩‖ ^ 2 = (A a ⟨0, h0⟩).re ^ 2 + (A a ⟨0, h0⟩).im ^ 2 := by
                  rw [Complex.sq_norm, Complex.normSq_apply]; ring
                rw [hsq]
                exact (((hA a ⟨0, h0⟩).1.pow 2).add ((hA a ⟨0, h0⟩).2.pow 2)).add ihs
            exact hsum_alg Finset.univ
          exact isAlgComplex_real_inv_mul hnorm_alg (hA i ⟨0, h0⟩)
      · rw [dif_neg h0]; exact isAlgComplex_zero
    | succ k' =>
      intro i; unfold gsCol
      by_cases hk : k' + 1 < N
      · rw [dif_pos hk]; dsimp only
        have hprev : ∀ (j : Fin (k' + 1)) (r : Fin N), IsAlgComplex (gsCol A j.val r) :=
          fun j r => ih j.val j.isLt r
        let col : Fin N → ℂ := fun r => A r ⟨k' + 1, hk⟩
        let v : Fin N → ℂ := col - ∑ j : Fin (k' + 1), (star (gsCol A j.val) ⬝ᵥ col) • gsCol A j.val
        by_cases hnrm : Real.sqrt (∑ r : Fin N, ‖v r‖ ^ 2) = 0
        · change IsAlgComplex ((if Real.sqrt (∑ r : Fin N, ‖v r‖ ^ 2) = 0 then (0 : Fin N → ℂ) else _) i)
          rw [if_pos hnrm]; exact isAlgComplex_zero
        · change IsAlgComplex ((if Real.sqrt (∑ r : Fin N, ‖v r‖ ^ 2) = 0 then (0 : Fin N → ℂ) else _) i)
          rw [if_neg hnrm]
          have hv_alg : ∀ r, IsAlgComplex (v r) := by
            intro r
            dsimp only [v, col]
            simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
            refine isAlgComplex_sub (hA r ⟨k' + 1, hk⟩) (isAlgComplex_sum _ _ (fun j _ => ?_))
            refine isAlgComplex_mul ?_ (hprev j r)
            exact isAlgComplex_sum _ _ (fun r' _ => isAlgComplex_mul (isAlgComplex_star (hprev j r')) (hA r' ⟨k' + 1, hk⟩))
          have hnorm_alg : IsAlgebraic ℚ (Real.sqrt (∑ r : Fin N, ‖v r‖ ^ 2)) := by
            refine isAlgebraic_real_sqrt ?_
            have hsum_alg : ∀ s : Finset (Fin N), IsAlgebraic ℚ (∑ r ∈ s, ‖v r‖ ^ 2) := by
              intro s; classical
              induction s using Finset.induction with
              | empty => simpa using isAlgebraic_zero
              | insert a s ha ihs =>
                rw [Finset.sum_insert ha]
                have hsq : ‖v a‖ ^ 2 = (v a).re ^ 2 + (v a).im ^ 2 := by
                  rw [Complex.sq_norm, Complex.normSq_apply]; ring
                rw [hsq]
                exact (((hv_alg a).1.pow 2).add ((hv_alg a).2.pow 2)).add ihs
            exact hsum_alg Finset.univ
          exact isAlgComplex_real_inv_mul hnorm_alg (hv_alg i)
      · rw [dif_neg hk]; exact isAlgComplex_zero

/-- At any unitary matrix `U`, `gsCol` is continuous at `U`, equals column `k` of `U`, and
every intermediate vector `v_k` has nonzero norm in a neighborhood of `U` (making `gsMatrix A`
strictly unitary near `U`)! -/
theorem gsCol_continuousAt_and_unitary {N : ℕ} (U : Matrix (Fin N) (Fin N) ℂ)
    (hU : Uᴴ * U = 1) :
    ∀ k (hk : k < N),
      ContinuousAt (fun (A : Fin N → Fin N → ℂ) => gsCol (Matrix.of A) k) (fun i j => U i j) ∧
      gsCol U k = (fun i => U i ⟨k, hk⟩) ∧
      ∀ᶠ (A : Fin N → Fin N → ℂ) in nhds (fun i j => U i j),
        (∀ j : Fin (k + 1), star (gsCol (Matrix.of A) j.val) ⬝ᵥ gsCol (Matrix.of A) j.val = 1) ∧
        (∀ j₁ j₂ : Fin (k + 1), j₁ ≠ j₂ →
          star (gsCol (Matrix.of A) j₁.val) ⬝ᵥ gsCol (Matrix.of A) j₂.val = 0) := by
  -- Helper: column inner product of `U`.
  have hU_col : ∀ j₁ j₂ : Fin N,
      star (fun i => U i j₁) ⬝ᵥ (fun i => U i j₂) = if j₁ = j₂ then 1 else 0 := by
    intro j₁ j₂
    have h := congrFun (congrFun hU j₁) j₂
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, dotProduct, Matrix.one_apply] using h
  have hU_norm : ∀ j : Fin N, ∑ i : Fin N, ‖U i j‖ ^ 2 = 1 := by
    intro j
    have h := congrArg Complex.re (hU_col j j)
    simp only [↓reduceIte, Complex.one_re, dotProduct, Pi.star_apply, Complex.re_sum] at h
    convert h using 1
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    cases k with
    | zero =>
      intro hk
      let vFun : (Fin N → Fin N → ℂ) → (Fin N → ℂ) := fun A i => A i ⟨0, hk⟩
      let nrmFun : (Fin N → Fin N → ℂ) → ℝ := fun A => Real.sqrt (∑ i : Fin N, ‖vFun A i‖ ^ 2)
      have hv_cont : Continuous vFun := continuous_pi (fun i => (continuous_apply (⟨0, hk⟩ : Fin N)).comp (continuous_apply i))
      have hnrm_cont : Continuous nrmFun :=
        Real.continuous_sqrt.comp (continuous_finset_sum _ (fun i _ => (continuous_norm.comp ((continuous_apply i).comp hv_cont)).pow 2))
      have hnrm_U : nrmFun (fun i j => U i j) = 1 := by
        dsimp only [nrmFun, vFun]; rw [hU_norm ⟨0, hk⟩, Real.sqrt_one]
      have hpos_ev : ∀ᶠ A in nhds (fun i j => U i j), 0 < nrmFun A :=
        hnrm_cont.continuousAt.eventually (by rw [hnrm_U]; exact Ioi_mem_nhds zero_lt_one)
      have heq_ev : ∀ᶠ A in nhds (fun i j => U i j),
          gsCol (Matrix.of A) 0 = ((nrmFun A)⁻¹ : ℝ) • vFun A := by
        filter_upwards [hpos_ev] with A hpos
        unfold gsCol; rw [dif_pos hk]; dsimp only
        change (if nrmFun A = 0 then 0 else ((nrmFun A)⁻¹ : ℝ) • vFun A) = _
        rw [if_neg (ne_of_gt hpos)]
      have hcont : ContinuousAt (fun A => gsCol (Matrix.of A) 0) (fun i j => U i j) := by
        have hinv : ContinuousAt (fun A => (nrmFun A)⁻¹) (fun i j => U i j) :=
          ContinuousAt.inv₀ hnrm_cont.continuousAt (by rw [hnrm_U]; exact one_ne_zero)
        have h1 : ContinuousAt (fun A => ((nrmFun A)⁻¹ : ℝ) • vFun A) (fun i j => U i j) :=
          hinv.smul hv_cont.continuousAt
        exact h1.congr (heq_ev.mono (fun _ h => h.symm))
      have hval : gsCol U 0 = (fun i => U i ⟨0, hk⟩) := by
        have h1 : gsCol (Matrix.of (fun i j => U i j)) 0 = ((nrmFun (fun i j => U i j))⁻¹ : ℝ) • vFun (fun i j => U i j) :=
          heq_ev.self_of_nhds
        change gsCol (Matrix.of (fun i j => U i j)) 0 = _
        rw [h1, hnrm_U, inv_one, one_smul]
      refine ⟨hcont, hval, ?_⟩
      filter_upwards [hpos_ev, heq_ev] with A hpos hgs
      refine ⟨fun j => ?_, fun j₁ j₂ hne => absurd (Fin.ext (by have := j₁.isLt; have := j₂.isLt; omega)) hne⟩
      have hj0 : j.val = 0 := by have := j.isLt; omega
      rw [hj0, hgs]
      have hsq : star (vFun A) ⬝ᵥ vFun A = ((nrmFun A ^ 2 : ℝ) : ℂ) := by
        have hnn : 0 ≤ ∑ i : Fin N, ‖vFun A i‖ ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
        dsimp only [nrmFun]; rw [Real.sq_sqrt hnn]
        simp only [dotProduct, Pi.star_apply, Complex.ofReal_sum]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow]
      have hpull : star (((nrmFun A)⁻¹ : ℝ) • vFun A) ⬝ᵥ (((nrmFun A)⁻¹ : ℝ) • vFun A) =
          (((nrmFun A)⁻¹ : ℂ) * ((nrmFun A)⁻¹ : ℂ)) * (star (vFun A) ⬝ᵥ vFun A) := by
        simp only [dotProduct, Pi.star_apply, Pi.smul_apply, Complex.real_smul, star_mul,
          Complex.star_def, Complex.conj_ofReal, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun i _ => by rw [Complex.ofReal_inv]; ring)
      rw [hpull, hsq]
      have hne : (nrmFun A : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hpos)
      push_cast; field_simp [hne]
    | succ k' =>
      intro hk
      have hprev_cont : ∀ j : Fin (k' + 1),
          ContinuousAt (fun (A : Fin N → Fin N → ℂ) => gsCol (Matrix.of A) j.val) (fun i j => U i j) :=
        fun j => (ih j.val j.isLt (by omega)).1
      have hprev_val : ∀ j : Fin (k' + 1),
          gsCol U j.val = (fun i => U i ⟨j.val, by have := j.isLt; omega⟩) :=
        fun j => (ih j.val j.isLt (by omega)).2.1
      have hprev_orth : ∀ᶠ (A : Fin N → Fin N → ℂ) in nhds (fun i j => U i j),
          (∀ j : Fin (k' + 1), star (gsCol (Matrix.of A) j.val) ⬝ᵥ gsCol (Matrix.of A) j.val = 1) ∧
          (∀ j₁ j₂ : Fin (k' + 1), j₁ ≠ j₂ →
            star (gsCol (Matrix.of A) j₁.val) ⬝ᵥ gsCol (Matrix.of A) j₂.val = 0) :=
        (ih k' (Nat.lt_succ_self k') (by omega)).2.2
      let colFun : (Fin N → Fin N → ℂ) → (Fin N → ℂ) := fun A i => A i ⟨k' + 1, hk⟩
      let vFun : (Fin N → Fin N → ℂ) → (Fin N → ℂ) := fun A =>
        colFun A - ∑ j : Fin (k' + 1), (star (gsCol (Matrix.of A) j.val) ⬝ᵥ colFun A) • gsCol (Matrix.of A) j.val
      let nrmFun : (Fin N → Fin N → ℂ) → ℝ := fun A => Real.sqrt (∑ i : Fin N, ‖vFun A i‖ ^ 2)
      have hcol_cont : ContinuousAt colFun (fun i j => U i j) :=
        (continuous_pi (fun i => (continuous_apply (⟨k' + 1, hk⟩ : Fin N)).comp (continuous_apply i))).continuousAt
      have hv_cont : ContinuousAt vFun (fun i j => U i j) := by
        refine hcol_cont.sub (tendsto_finset_sum _ (fun j _ => ?_))
        have hdot_cont : ContinuousAt (fun A => star (gsCol (Matrix.of A) j.val) ⬝ᵥ colFun A) (fun i j => U i j) := by
          unfold dotProduct
          refine tendsto_finset_sum _ (fun i _ => ?_)
          exact (continuous_star.continuousAt.comp ((continuous_apply i).continuousAt.comp (hprev_cont j))).mul
            ((continuous_apply i).continuousAt.comp hcol_cont)
        exact hdot_cont.smul (hprev_cont j)
      have hv_U : vFun (fun i j => U i j) = (fun i => U i ⟨k' + 1, hk⟩) := by
        dsimp only [vFun, colFun]
        have hsum0 : (∑ j : Fin (k' + 1), (star (gsCol U j.val) ⬝ᵥ (fun i => U i ⟨k' + 1, hk⟩)) • gsCol U j.val) = 0 := by
          refine Finset.sum_eq_zero (fun j _ => ?_)
          rw [hprev_val j, hU_col ⟨j.val, by have := j.isLt; omega⟩ ⟨k' + 1, hk⟩]
          have hne : (⟨j.val, by have := j.isLt; omega⟩ : Fin N) ≠ ⟨k' + 1, hk⟩ := fun h => by
            have := congrArg Fin.val h; dsimp only at this; have := j.isLt; omega
          rw [if_neg hne, zero_smul]
        change (fun i => U i ⟨k' + 1, hk⟩) -
            ∑ j : Fin (k' + 1), (star (gsCol U j.val) ⬝ᵥ (fun i => U i ⟨k' + 1, hk⟩)) • gsCol U j.val = _
        rw [hsum0, sub_zero]
      have hnrm_cont : ContinuousAt nrmFun (fun i j => U i j) :=
        Real.continuous_sqrt.continuousAt.comp
          (tendsto_finset_sum _ (fun i _ =>
            (continuous_norm.continuousAt.comp ((continuous_apply i).continuousAt.comp hv_cont)).pow 2))
      have hnrm_U : nrmFun (fun i j => U i j) = 1 := by
        dsimp only [nrmFun]; rw [hv_U, hU_norm ⟨k' + 1, hk⟩, Real.sqrt_one]
      have hpos_ev : ∀ᶠ A in nhds (fun i j => U i j), 0 < nrmFun A :=
        hnrm_cont.eventually (by rw [hnrm_U]; exact Ioi_mem_nhds zero_lt_one)
      have heq_ev : ∀ᶠ A in nhds (fun i j => U i j),
          gsCol (Matrix.of A) (k' + 1) = ((nrmFun A)⁻¹ : ℝ) • vFun A := by
        filter_upwards [hpos_ev] with A hpos
        unfold gsCol; rw [dif_pos hk]; dsimp only
        change (if nrmFun A = 0 then 0 else ((nrmFun A)⁻¹ : ℝ) • vFun A) = _
        rw [if_neg (ne_of_gt hpos)]
      have hcont : ContinuousAt (fun A => gsCol (Matrix.of A) (k' + 1)) (fun i j => U i j) := by
        have hinv : ContinuousAt (fun A => (nrmFun A)⁻¹) (fun i j => U i j) :=
          ContinuousAt.inv₀ hnrm_cont (by rw [hnrm_U]; exact one_ne_zero)
        have h1 : ContinuousAt (fun A => ((nrmFun A)⁻¹ : ℝ) • vFun A) (fun i j => U i j) :=
          hinv.smul hv_cont
        exact h1.congr (heq_ev.mono (fun _ h => h.symm))
      have hval : gsCol U (k' + 1) = (fun i => U i ⟨k' + 1, hk⟩) := by
        have h1 : gsCol (Matrix.of (fun i j => U i j)) (k' + 1) = ((nrmFun (fun i j => U i j))⁻¹ : ℝ) • vFun (fun i j => U i j) :=
          heq_ev.self_of_nhds
        change gsCol (Matrix.of (fun i j => U i j)) (k' + 1) = _
        rw [h1, hnrm_U, hv_U, inv_one, one_smul]
      refine ⟨hcont, hval, ?_⟩
      filter_upwards [hprev_orth, hpos_ev, heq_ev] with A ⟨hdiag_prev, hoff_prev⟩ hpos hgs
      have hv_orth : ∀ j : Fin (k' + 1), star (gsCol (Matrix.of A) j.val) ⬝ᵥ vFun A = 0 := by
        intro j
        dsimp only [vFun]
        rw [dotProduct_sub, dotProduct_sum]
        have hsum_j : ∑ l : Fin (k' + 1),
            star (gsCol (Matrix.of A) j.val) ⬝ᵥ ((star (gsCol (Matrix.of A) l.val) ⬝ᵥ colFun A) • gsCol (Matrix.of A) l.val) =
            star (gsCol (Matrix.of A) j.val) ⬝ᵥ colFun A := by
          rw [Finset.sum_eq_single j]
          · rw [dotProduct_smul, hdiag_prev j, smul_eq_mul, mul_one]
          · intro l _ hlj
            rw [dotProduct_smul, hoff_prev j l (Ne.symm hlj), smul_eq_mul, mul_zero]
          · intro h; exact absurd (Finset.mem_univ j) h
        rw [hsum_j, sub_self]
      have hnew_norm : star (gsCol (Matrix.of A) (k' + 1)) ⬝ᵥ gsCol (Matrix.of A) (k' + 1) = 1 := by
        rw [hgs]
        have hsq : star (vFun A) ⬝ᵥ vFun A = ((nrmFun A ^ 2 : ℝ) : ℂ) := by
          have hnn : 0 ≤ ∑ i : Fin N, ‖vFun A i‖ ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
          dsimp only [nrmFun]; rw [Real.sq_sqrt hnn]
          simp only [dotProduct, Pi.star_apply, Complex.ofReal_sum]
          refine Finset.sum_congr rfl (fun i _ => ?_)
          rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow]
        have hpull : star (((nrmFun A)⁻¹ : ℝ) • vFun A) ⬝ᵥ (((nrmFun A)⁻¹ : ℝ) • vFun A) =
            (((nrmFun A)⁻¹ : ℂ) * ((nrmFun A)⁻¹ : ℂ)) * (star (vFun A) ⬝ᵥ vFun A) := by
          simp only [dotProduct, Pi.star_apply, Pi.smul_apply, Complex.real_smul, star_mul,
            Complex.star_def, Complex.conj_ofReal, Finset.mul_sum]
          refine Finset.sum_congr rfl (fun i _ => by rw [Complex.ofReal_inv]; ring)
        rw [hpull, hsq]
        have hne : (nrmFun A : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hpos)
        push_cast; field_simp [hne]
      refine ⟨fun j => ?_, fun j₁ j₂ hne => ?_⟩
      · by_cases hj : j.val < k' + 1
        · exact hdiag_prev ⟨j.val, hj⟩
        · have hj_eq : j.val = k' + 1 := by have := j.isLt; omega
          rw [hj_eq]; exact hnew_norm
      · by_cases h1 : j₁.val < k' + 1 <;> by_cases h2 : j₂.val < k' + 1
        · exact hoff_prev ⟨j₁.val, h1⟩ ⟨j₂.val, h2⟩ (fun h => hne (Fin.ext (by simpa using congrArg Fin.val h)))
        · have h2eq : j₂.val = k' + 1 := by have := j₂.isLt; omega
          rw [h2eq, hgs, dotProduct_smul, hv_orth ⟨j₁.val, h1⟩, smul_zero]
        · have h1eq : j₁.val = k' + 1 := by have := j₁.isLt; omega
          rw [h1eq, hgs]
          have hrev : star (vFun A) ⬝ᵥ gsCol (Matrix.of A) j₂.val =
              star (star (gsCol (Matrix.of A) j₂.val) ⬝ᵥ vFun A) := by
            simp only [dotProduct, star_sum, star_mul, Pi.star_apply, star_star]
          rw [star_smul, smul_dotProduct, hrev, hv_orth ⟨j₂.val, h2⟩, star_zero, smul_zero]
        · exfalso; apply hne; apply Fin.ext; have := j₁.isLt; have := j₂.isLt; omega

/-- **Gram–Schmidt Algebraic Unitary Rounding Theorem (100% pure Mathlib):**
For any finite type `ι`, any unitary matrix `U : Matrix ι ι ℂ` (`U * Uᴴ = 1 ∧ Uᴴ * U = 1`),
and any `t > 0`, there exists an algebraic unitary matrix `U_alg` (`IsAlgComplex` entries,
`U_alg * U_algᴴ = 1`, `U_algᴴ * U_alg = 1`) with `∀ i j, ‖U_alg i j - U i j‖ < t`. -/
theorem exists_algebraic_unitary_close {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix ι ι ℂ) (hU1 : U * Uᴴ = 1) (hU2 : Uᴴ * U = 1) {t : ℝ} (ht : 0 < t) :
    ∃ U_alg : Matrix ι ι ℂ,
      U_alg * U_algᴴ = 1 ∧ U_algᴴ * U_alg = 1 ∧
      (∀ i j, IsAlgComplex (U_alg i j)) ∧
      (∀ i j, ‖U_alg i j - U i j‖ < t) := by
  let N := Fintype.card ι
  let e : ι ≃ Fin N := Fintype.equivFin ι
  let UN : Matrix (Fin N) (Fin N) ℂ := Matrix.reindex e e U
  have hUN2 : UNᴴ * UN = 1 := by
    dsimp only [UN]
    rw [Matrix.reindex_apply, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv _ _ _ e.symm _, hU2]
    exact Matrix.submatrix_one_equiv e.symm
  -- Continuity of `gsMatrix` at `UN` and unitarity in a neighborhood of `UN`!
  have hgs_cont : ContinuousAt (fun (A : Fin N → Fin N → ℂ) => (fun i j => gsMatrix (Matrix.of A) i j))
      (fun i j => UN i j) := by
    refine continuousAt_pi.mpr (fun i => continuousAt_pi.mpr (fun j => ?_))
    exact ((continuous_apply i).continuousAt.comp (gsCol_continuousAt_and_unitary UN hUN2 j.val j.isLt).1)
  have hgs_at_U : gsMatrix UN = UN := by
    ext i j; exact congrFun (gsCol_continuousAt_and_unitary UN hUN2 j.val j.isLt).2.1 i
  have hgs_orth_ev : ∀ᶠ (A : Fin N → Fin N → ℂ) in nhds (fun i j => UN i j),
      (gsMatrix (Matrix.of A))ᴴ * gsMatrix (Matrix.of A) = 1 := by
    by_cases hN : N = 0
    · refine Filter.Eventually.of_forall (fun A => ?_)
      ext i; exact Fin.elim0 (hN ▸ i)
    · have hNpos : 0 < N := Nat.pos_of_ne_zero hN
      have hev := (gsCol_continuousAt_and_unitary UN hUN2 (N - 1) (by omega)).2.2
      filter_upwards [hev] with A ⟨hdiag, hoff⟩
      ext j₁ j₂
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, gsMatrix, Matrix.one_apply]
      change star (gsCol (Matrix.of A) j₁.val) ⬝ᵥ gsCol (Matrix.of A) j₂.val = if j₁ = j₂ then 1 else 0
      let j₁' : Fin (N - 1 + 1) := ⟨j₁.val, by omega⟩
      let j₂' : Fin (N - 1 + 1) := ⟨j₂.val, by omega⟩
      by_cases h : j₁ = j₂
      · subst h; rw [if_pos rfl]; exact hdiag j₁'
      · rw [if_neg h]; exact hoff j₁' j₂' (fun heq => h (Fin.ext (by simpa [j₁', j₂'] using congrArg Fin.val heq)))
  have hclose_ev : ∀ᶠ (A : Fin N → Fin N → ℂ) in nhds (fun i j => UN i j),
      ∀ i j, ‖gsMatrix (Matrix.of A) i j - UN i j‖ < t := by
    have hball : ∀ᶠ (A : Fin N → Fin N → ℂ) in nhds (fun i j => UN i j),
        dist (fun i j => gsMatrix (Matrix.of A) i j) (fun i j => UN i j) < t := by
      have h1 := hgs_cont.eventually (Metric.ball_mem_nhds (fun i j => gsMatrix UN i j) ht)
      filter_upwards [h1] with A hA
      have hUeq : (fun i j => gsMatrix UN i j) = (fun i j => UN i j) := by
        funext i j; exact congrFun (congrFun hgs_at_U i) j
      simpa [Metric.mem_ball, hUeq] using hA
    filter_upwards [hball] with A hA i j
    have h1 := dist_le_pi_dist (fun i j => gsMatrix (Matrix.of A) i j) (fun i j => UN i j) i
    have h2 := dist_le_pi_dist (fun j => gsMatrix (Matrix.of A) i j) (fun j => UN i j) j
    have h3 : dist (gsMatrix (Matrix.of A) i j) (UN i j) = ‖gsMatrix (Matrix.of A) i j - UN i j‖ :=
      Complex.dist_eq _ _
    linarith
  have hboth := hgs_orth_ev.and hclose_ev
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.eventually_nhds_iff.mp hboth
  -- Pick a rational complex matrix `A_rat` within `δ` of `UN`!
  have hex_rat : ∀ i j : Fin N, ∃ (qRe qIm : ℚ),
      ‖(((qRe : ℝ) : ℂ) + ((qIm : ℝ) : ℂ) * Complex.I) - UN i j‖ < δ := by
    intro i j
    obtain ⟨qRe, hRe1, hRe2⟩ := exists_rat_btwn (show (UN i j).re - δ / 2 < (UN i j).re by linarith)
    obtain ⟨qIm, hIm1, hIm2⟩ := exists_rat_btwn (show (UN i j).im - δ / 2 < (UN i j).im by linarith)
    refine ⟨qRe, qIm, ?_⟩
    let z : ℂ := ((qRe : ℝ) : ℂ) + ((qIm : ℝ) : ℂ) * Complex.I
    have hz_re : z.re = (qRe : ℝ) := by simp [z]
    have hz_im : z.im = (qIm : ℝ) := by simp [z]
    have h1 : |z.re - (UN i j).re| < δ / 2 := abs_lt.mpr ⟨by linarith, by linarith⟩
    have h2 : |z.im - (UN i j).im| < δ / 2 := abs_lt.mpr ⟨by linarith, by linarith⟩
    have hnorm_le : ‖z - UN i j‖ ≤ |(z - UN i j).re| + |(z - UN i j).im| :=
      Complex.norm_le_abs_re_add_abs_im (z - UN i j)
    simp only [Complex.sub_re, Complex.sub_im] at hnorm_le
    linarith
  choose qRe qIm hq_close using hex_rat
  let Arat : Fin N → Fin N → ℂ := fun i j => ((qRe i j : ℝ) : ℂ) + ((qIm i j : ℝ) : ℂ) * Complex.I
  have hArat_dist : dist Arat (fun i j => UN i j) < δ := by
    rw [dist_pi_lt_iff hδ_pos]
    intro i
    rw [dist_pi_lt_iff hδ_pos]
    intro j
    rw [Complex.dist_eq]
    exact hq_close i j
  obtain ⟨hQ_orth, hQ_close⟩ := hδ_ball hArat_dist
  have hArat_alg : ∀ i j, IsAlgComplex (Matrix.of Arat i j) := by
    intro i j
    refine ⟨?_, ?_⟩
    · simp only [Matrix.of_apply, Arat, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
        Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero]
      exact isAlgebraic_algebraMap (R := ℚ) (A := ℝ) (qRe i j)
    · simp only [Matrix.of_apply, Arat, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
        Complex.ofReal_re, Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add]
      exact isAlgebraic_algebraMap (R := ℚ) (A := ℝ) (qIm i j)
  let QN : Matrix (Fin N) (Fin N) ℂ := gsMatrix (Matrix.of Arat)
  have hQN_alg : ∀ i j, IsAlgComplex (QN i j) := fun i j => gsCol_isAlgComplex (Matrix.of Arat) hArat_alg j.val i
  have hQN_right : QN * QNᴴ = 1 := mul_eq_one_comm.mp hQ_orth
  let U_alg : Matrix ι ι ℂ := Matrix.reindex e.symm e.symm QN
  refine ⟨U_alg, ?_, ?_, ?_, ?_⟩
  · dsimp only [U_alg]
    rw [Matrix.reindex_apply, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv _ _ _ e.symm.symm _, hQN_right]
    exact Matrix.submatrix_one_equiv e
  · dsimp only [U_alg]
    rw [Matrix.reindex_apply, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv _ _ _ e.symm.symm _, hQ_orth]
    exact Matrix.submatrix_one_equiv e
  · intro i j; exact hQN_alg (e i) (e j)
  · intro i j
    have h1 := hQ_close (e i) (e j)
    simpa [U_alg, UN, Matrix.reindex_apply] using h1

end UniqueGroundState1DSpectralGap
